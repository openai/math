module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmoothAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Local existence for wave systems

Deduce local existence with prescribed Cauchy data from the periodic
perturbation theorem by rescaling.

We encode the data as the 1-jet of a function `a` of spacetime. We look
for solutions `u` with
`u(b + r • y) = a(b + r • y) + r • v(y)`
for a small scale `r`, with `v` vanishing to first order initially.
Then `v` satisfies a wave system with small RHS (a factor of `r`).
So the zero function is a good approximate solution for this transformed
system, which we arrange to have periodic parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω} {x : V 4}

namespace Blowup
open SmoothBranching.Extensions

/-! ## Producing small solutions -/

lemma zero_data {v : V 4 → E} (hv : slice v 0 = 0) (hd : slice (pd 0 v) 0 = 0)
    {y : V 4} (cd : DifferentiableAt ℝ v y) (hy : y 0 = 0) :
    v y = 0 ∧ grad v y = 0 := by
  obtain ⟨z, rfl⟩ : ∃ z : V 3, tx 0 z = y := ⟨sp y, by rw [← hy, tx_sp]⟩
  refine ⟨congrFun hv z, ?_⟩
  funext i
  cases i using Fin.cases with
  | zero => exact congrFun hd z
  | succ j =>
    have h : pd j (slice v 0) z = pd j.succ v (tx 0 z) := pd_tx_right cd j
    rw [grad, ← h, hv]
    exact pd_const _

lemma le_inf (hn : n ≤ ∞) : n + 10 ≤ ∞ :=
  add_le_add_left hn 10

-- Pointwise capstone for a solution with zero data at time 0.

def SolvesZero (W : Wave P E) (n : ℕ∞ω) (p : P) (v : V 4 → E) (y : V 4) : Prop :=
  ContDiffAt ℝ n v y ∧
  (p, v y) ∈ W.dom ∧
  wavePrincipal (W.g (p, v y))⁻¹ v y = W.F ((p, v y), grad v y) ∧
  (y 0 = 0 → v y = 0 ∧ grad v y = 0)

-- The scale and center (r,b) tending to (0,x), and their joint limit
-- with y tending to zero; the corresponding spacetime point is dil i y.

abbrev Idx := ℝ × V 4
abbrev lim (x : V 4) := 𝓝 ((0, x) : Idx)
abbrev joint (x : V 4) := lim x ×ˢ 𝓝 (0 : V 4)

def dil (i : Idx) (y : V 4) : V 4 := i.2 + i.1 • y

lemma cd_dil (i : Idx) : ContDiff ℝ n (dil i) :=
  contDiff_const.add (contDiff_const.fun_smul contDiff_id)

lemma tends_dil (y : V 4) : TendsCAt n (lim x) dil (fun _ => x) y := by
  have hr : Tendsto Prod.fst (lim x) (𝓝 0) := continuous_fst.continuousAt
  have hb : Tendsto Prod.snd (lim x) (𝓝 x) := continuous_snd.continuousAt
  have h : TendsCAt n (lim x) dil (fun z => x + (0 : ℝ) • z) y :=
    (tendsCAt_const hb).add ((tendsCAt_const hr).smul tendsCAt_id)
  simpa only [zero_smul, add_zero] using h

lemma tendsto_dil : Tendsto (fun z => dil z.1 z.2) (joint x) (𝓝 x) :=
  (tends_dil (n := 0) 0).tendsto

section
variable [WaveSmoothAPI] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

-- Produce solutions vanishing at time 0 (also to first order) near 0,
-- converging to zero, if periodic parameters converge to constants
-- admitting the zero solution.

lemma solve_periodic (W : Wave P E) (hn : 10 ≤ n) (hn' : n ≤ ∞)
    {ι : Type} {l : Filter ι} {p : ι → V 4 → P} {p₀ : P}
    (hp : ∀ i, ContDiff ℝ n (p i)) (per : ∀ i, PerOn univ (p i))
    (hc : TendsCOn (n + 10) l p (fun _ => p₀) univ)
    (hd : (p₀, 0) ∈ W.dom) (hF : W.F ((p₀, 0), 0) = 0) :
    ∃ v, TendsCAt n l v 0 0 ∧
      ∀ᶠ z in l ×ˢ 𝓝 0, SolvesZero W n (p z.1 z.2) (v z.1) z.2 := by
  -- The residual of the zero function goes to zero.
  have hzero : TendsCOn (n + 10) l
      (fun i => (1 : ℝ)⁻¹ • (0 - W.resid (p i) 0)) 0 univ := by
    have cd := (W.smooth_F.contDiffAt ((W.open_dom.prod isOpen_univ).mem_nhds
      (show ((p₀, 0), 0) ∈ _ from ⟨hd, trivial⟩))).of_le (le_inf hn')
    have e (i) : -W.resid (p i) 0 = fun y => W.F ((p i y, 0), 0) := by
      funext y
      simp only [Pi.neg_apply, resid, Pi.zero_def, wavePrincipal_const, grad_const, zero_sub,
        neg_neg]
    simp only [inv_one, one_smul, zero_sub, e]
    intro y hy
    simpa only [hF] using! (((hc y hy).prodMk tendsCAt_fixed).prodMk tendsCAt_fixed).post cd
  have hτ : (0 : ℝ) ∈ Ioo (-1) 1 := ⟨neg_one_lt_zero, zero_lt_one⟩
  have per0 : PerOn univ (0 : V 4 → E) := fun _ _ => isPeriodic_const 0
  have s : TendsCOn (n + 10) l (fun _ => (1 : ℝ)⁻¹ • (0 - 0)) (0 : V 3 → E) univ := by
    simp only [sub_self, smul_zero]
    exact fun _ _ => tendsCAt_fixed
  have dp : pd 0 (0 : V 4 → E) = 0 := funext fun _ => pd_const _
  obtain ⟨v, hv, ev⟩ := WaveSmoothAPI.solve W hn hn' (.inr rfl) isOpen_univ (subset_univ _) hτ hc
    (t := fun _ => 1) (v := fun _ => 0) (v₀ := 0) (d := fun _ => 0) (e := fun _ => 0)
    (r := fun _ => 0) (fun _ _ => tendsCAt_fixed) (fun _ _ => hd)
    (.of_forall fun _ => ⟨one_ne_zero, le_rfl⟩) s (by rw [dp]; exact s) hzero
    (.of_forall fun i => ⟨per i, per0, per0, isPeriodic_const _, isPeriodic_const _,
      (hp i).contDiffOn, contDiffOn_const, contDiff_const, contDiff_const⟩)
  simp only [inv_one, one_smul, sub_zero] at hv
  have hS : (0 : V 4) ∈ slab (Ioo (-1) 1) := hτ
  refine ⟨v, hv _ hS, ?_⟩
  filter_upwards [tendsto_fst.eventually ev,
    tendsto_snd.eventually ((isOpen_slab isOpen_Ioo).eventually_mem hS)] with z hz hy
  obtain ⟨-, cd, hdom, hdata, hpd, he⟩ := hz
  have cd' := cd.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hy)
  exact ⟨cd', hdom _ hy, sub_eq_zero.mp (he hy),
    zero_data hdata hpd (cd'.differentiableAt (ne_of_gt (lt_of_lt_of_le (by decide) hn)))⟩

-- Apply with parameters obtained by composing with dil and appending r.

lemma solve_dil (W : Wave (ℝ × P) E) (hn : 10 ≤ n) (hn' : n ≤ ∞)
    {p : V 4 → P} (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 10) p y)
    (hd : ((0, p x), 0) ∈ W.dom) (hF : W.F (((0, p x), 0), 0) = 0) :
    ∃ v, TendsCAt n (lim x) v 0 0 ∧
      ∀ᶠ z in joint x, SolvesZero W n (z.1.1, p (dil z.1 z.2)) (v z.1) z.2 := by
  -- Extend p via g (for regularity), and wrap the input via f (for periodicity).
  obtain ⟨g, -, hg, hgp, eg⟩ := exists_contDiff_periodic_local_id4 hp
  obtain ⟨f, per, hf, -, ef⟩ :=
    exists_contDiff_periodic_local_id4 (Filter.univ_mem (f := 𝓝 (0 : V 4)))
  have cd : ContDiff ℝ (n + 10) (p ∘ g) :=
    contDiff_iff_contDiffAt.mpr fun y => (hgp y).comp y (hg.of_le (le_inf hn')).contDiffAt
  have hr : Tendsto Prod.fst (lim x) (𝓝 0) := continuous_fst.continuousAt
  let q (i : Idx) (y : V 4) := (i.1, p (g (dil i (f y))))
  have hq (i) : ContDiff ℝ n (q i) :=
    (contDiff_const.prodMk (cd.comp ((cd_dil i).comp (hf.of_le (le_inf hn'))))).of_le le_self_add
  have hc : TendsCOn (n + 10) (lim x) q (fun _ => (0, p x)) univ := by
    intro y _
    suffices h : TendsCAt (n + 10) (lim x) q (fun _ => (0, p (g x))) y by
      rwa [eg.eq_of_nhds] at h
    exact (tendsCAt_const hr).prodMk (((hf.of_le (le_inf hn')).contDiffAt.tendsCAt.andThen
      (tends_dil _)).post cd.contDiffAt)
  obtain ⟨v, hv, ev⟩ := solve_periodic W hn hn' hq
    (fun i => per.comp (fun y => (i.1, p (g (dil i y))))) hc hd hF
  refine ⟨v, hv, ?_⟩
  filter_upwards [ev, tendsto_snd.eventually ef, tendsto_dil.eventually eg] with z h hf hg
  simpa only [q, hf, id_eq, hg] using h

end

/-! ## Rescaling the equation -/

abbrev Params (P E : Type) := (P × E) × (Fin 4 → E) × (Fin 4 → Fin 4 → E)
abbrev State (P E : Type) := (ℝ × Params P E) × E

def params (p : V 4 → P) (a : V 4 → E) (x : V 4) : Params P E :=
  ((p x, a x), grad a x, fun i j => pd i (pd j a) x)

lemma cd_params {p : V 4 → P} {a : V 4 → E} (hp : ContDiffAt ℝ (n + 10) p x)
    (ha : ContDiffAt ℝ (n + 12) a x) : ContDiffAt ℝ (n + 10) (params p a) x := by
  have h : n + 10 + 1 + 1 ≤ n + 12 := by rw [add_assoc, add_assoc]; exact le_rfl
  have h' := le_self_add.trans h
  exact (hp.prodMk (ha.of_le (le_self_add.trans h'))).prodMk ((ha.grad h').prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (ha.pd j h).pd i le_rfl))

-- Read the original state (p,u), where u = a + r • v.

def decode (s : State P E) : P × E :=
  (s.1.2.1.1, s.1.2.1.2 + s.1.1 • s.2)

lemma cd_decode : ContDiff ℝ ∞ (decode (P := P) (E := E)) :=
  contDiff_fst.snd.fst.fst.prodMk (contDiff_fst.snd.fst.snd.add
    (contDiff_fst.fst.fun_smul contDiff_snd))

-- Equation for v in the dilated coordinates:
-- g⁻¹ D²v = r • (F(p,u, Da + Dv) - g⁻¹ D²a). Here z = (((r,params),v),Dv).

def rescale (W : Wave P E) : Wave (ℝ × Params P E) E where
  dom := decode ⁻¹' W.dom
  g := W.g ∘ decode
  F z := z.1.1.1 •
    (W.F (decode z.1, z.1.1.2.2.1 + z.2) -
      ∑ i, ∑ j, (W.g (decode z.1))⁻¹ i j • z.1.1.2.2.2 i j)
  open_dom := W.open_dom.preimage cd_decode.continuous
  sliced _ hs := W.sliced _ hs
  smooth_g := W.smooth_g.comp cd_decode.contDiffOn (fun _ => id)
  smooth_F := by
    let S : Set (State P E × (Fin 4 → E)) := (decode ⁻¹' W.dom) ×ˢ univ
    have h : ContDiffOn ℝ ∞ Prod.fst S := contDiffOn_fst
    have hd := cd_decode.comp_contDiffOn h
    refine h.fst.fst.fun_smul (ContDiffOn.sub ?_ ?_)
    · exact W.smooth_F.comp (hd.prodMk (h.fst.snd.snd.fst.add contDiffOn_snd))
        (fun _ hz => ⟨hz.1, trivial⟩)
    · have hg := (W.smooth_g.matrix_inv (fun _ hz => (W.sliced _ hz).toLorentz.det_ne)).comp hd
        (fun _ hz => hz.1)
      exact .sum fun i _ => .sum fun j _ => (contDiffOn_matrix.mp hg i j).fun_smul
        (contDiffOn_pi.mp (contDiffOn_pi.mp h.fst.snd.snd.snd i) j)

/-! ### Returning to the original variables -/

def undil (i : Idx) (x : V 4) : V 4 := i.1⁻¹ • (x - i.2)

def corr (i : Idx) (v : V 4 → E) (x : V 4) : E :=
  i.1 • v (undil i x)

def restore (i : Idx) (a v : V 4 → E) (x : V 4) : E :=
  a x + corr i v x

variable {i : Idx}

lemma grad_undil (i : Idx) (v : V 4 → E) :
    grad (fun y => v (undil i y)) x = i.1⁻¹ • grad v (undil i x) := by
  funext j
  unfold undil grad pd
  rw [fderiv_comp_sub i.2 (f := fun z => v (i.1⁻¹ • z)), fderiv_comp_smul]
  rfl

lemma grad_corr (hi : i.1 ≠ 0) (v : V 4 → E) :
    grad (corr i v) x = grad v (undil i x) := by
  unfold corr
  rw [grad_const_smul, grad_undil, smul_inv_smul₀ hi]

lemma wave_corr (hi : i.1 ≠ 0) (v : V 4 → E) (g : Mat 4 4) :
    wavePrincipal g (corr i v) x = i.1⁻¹ • wavePrincipal g v (undil i x) := by
  have h : grad (corr i v) =ᶠ[𝓝 x] fun y j => pd j v (undil i y) :=
    .of_forall fun _ => grad_corr hi v
  rw [wavePrincipal_eq_of_grad g h]
  simp only [grad_undil, Pi.smul_apply, smul_comm _ i.1⁻¹, wavePrincipal, Finset.smul_sum]
  rfl

variable {p : V 4 → P} {a : V 4 → E} {U : Set (V 4 × E × (Fin 4 → E))}

def Good (W : Wave P E) (n : ℕ∞ω) (p : V 4 → P) (a : V 4 → E)
    (U : Set (V 4 × E × (Fin 4 → E))) (τ : ℝ) (u : V 4 → E) (x : V 4) : Prop :=
  ContDiffAt ℝ n u x ∧ (p x, u x) ∈ W.dom ∧ W.resid p u x = 0 ∧
    (x, u x, grad u x) ∈ U ∧ (x 0 = τ → u x = a x ∧ grad u x = grad a x)

-- If v solves rescale W at undil i x, restore i a v solves W at x;
-- zero data (time 0) become data prescribed by a (time b₀).

lemma good_restore (W : Wave P E) (hn : 2 ≤ n) (hi : i.1 ≠ 0)
    (ha : ContDiffAt ℝ n a x) {v : V 4 → E}
    (hv : SolvesZero (rescale W) n (i.1, params p a x) v (undil i x))
    (hU : (x, restore i a v x, grad a x + grad v (undil i x)) ∈ U) :
    Good W n p a U (i.2 0) (restore i a v) x := by
  obtain ⟨cd, hd, he, hdata⟩ := hv
  have hc : ContDiffAt ℝ n (corr i v) x :=
    contDiffAt_const.fun_smul (cd.comp x (contDiffAt_const.fun_smul
      (contDiffAt_id.sub contDiffAt_const)))
  have hn' : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide) hn)
  have hg : grad (restore i a v) x = grad a x + grad v (undil i x) := by
    rw [← grad_corr hi v]
    exact grad_add (ha.differentiableAt hn') (hc.differentiableAt hn')
  refine ⟨ha.add hc, hd, ?_, by rwa [hg], ?_⟩
  · let g := (W.metric p (restore i a v) x)⁻¹
    change wavePrincipal g v _ = i.1 •
      (W.F ((p x, restore i a v x), grad a x + grad v (undil i x)) -
        wavePrincipal g a x) at he
    have ha' : wavePrincipal g (restore i a v) x = _ :=
      wavePrincipal_add g (ha.of_le hn) (hc.of_le hn)
    rw [resid, sub_eq_zero, hg, ha', wave_corr hi, he, inv_smul_smul₀ hi,
      add_sub_cancel]
  · intro hx
    obtain ⟨h1, h2⟩ := hdata (by simp [undil, hx])
    rw [hg, h2, add_zero, restore, corr, h1, smul_zero, add_zero]
    exact ⟨rfl, rfl⟩

/-! ## End of proof -/

lemma grad_limit {v : Idx → V 4 → E} (hv : TendsCAt n (lim x) v 0 0) (hn : 1 ≤ n) :
    Tendsto (fun z => grad (v z.1) z.2) (joint x) (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have hd := hv.tendsto_fderiv hn
  rw [fderiv_zero] at hd
  exact (ContinuousLinearMap.apply ℝ E (Pi.single j 1)).continuous.continuousAt.tendsto.comp hd

lemma good_joint [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [WaveSmoothAPI]
    (W : Wave P E) (hn : 10 ≤ n) (hn' : n ≤ ∞)
    (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 10) p y)
    (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 12) a y)
    (hd : (p x, a x) ∈ W.dom) (hU : U ∈ 𝓝 (x, a x, grad a x)) :
    ∃ u : Idx → V 4 → E, ∀ᶠ z in joint x, z.1.1 ≠ 0 →
      Good W n p a U (z.1.2 0) (u z.1) (dil z.1 z.2) := by
  have hd' : ((0, params p a x), 0) ∈ (rescale W).dom := by
    change (p x, a x + (0 : ℝ) • 0) ∈ W.dom
    rwa [zero_smul, add_zero]
  obtain ⟨v, hv, ev⟩ := solve_dil (rescale W) hn hn'
    ((hp.and ha).mono fun _ hy => cd_params hy.1 hy.2) hd' (zero_smul ℝ _)
  have hr : Tendsto (fun z => z.1.1) (joint x) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_fst
  have hx := ha.self_of_nhds
  have hg : ContDiffAt ℝ n (grad a) x := hx.grad (add_le_add_right (by decide) n)
  have ht : Tendsto (fun z =>
      (dil z.1 z.2, a (dil z.1 z.2) + z.1.1 • v z.1 z.2,
        grad a (dil z.1 z.2) + grad (v z.1) z.2))
      (joint x) (𝓝 (x, a x, grad a x)) := by
    simpa only [zero_smul, add_zero] using!
      tendsto_dil.prodMk_nhds (((hx.continuousAt.tendsto.comp tendsto_dil).add
        (hr.smul hv.tendsto)).prodMk_nhds ((hg.continuousAt.tendsto.comp tendsto_dil).add
          (grad_limit hv (le_trans (by decide) hn))))
  refine ⟨fun i => restore i a (v i), ?_⟩
  filter_upwards [ev, ht.eventually (eventually_mem_set.mpr hU), tendsto_dil.eventually ha]
    with z hv hz ha' hr'
  have e : undil z.1 (dil z.1 z.2) = z.2 := by
    rw [undil, dil, add_sub_cancel_left, inv_smul_smul₀ hr']
  exact good_restore W ((by decide : (2 : ℕ∞ω) ≤ 10).trans hn) hr'
    (ha'.of_le le_self_add) (by rwa [e]) (by rwa [restore, corr, e])

-- Freeze r small nonzero, vary b = tx τ (sp x), return to original coordinates.

lemma fix_scale {R : Idx → V 4 → Prop}
    (h : ∀ᶠ z in joint x, z.1.1 ≠ 0 → R z.1 (dil z.1 z.2)) :
    ∃ r, ∀ᶠ z in 𝓝 (x 0) ×ˢ 𝓝 x, R (r, tx z.1 (sp x)) z.2 := by
  obtain ⟨I, hI, Y, hY, hR⟩ := eventually_prod_iff.mp h
  rw [lim, nhds_prod_eq] at hI
  obtain ⟨A, hA, B, hB, hI⟩ := eventually_prod_iff.mp hI
  have hne : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨r, hr, hrA⟩ := (hne.and (eventually_nhdsWithin_of_eventually_nhds hA)).exists
  refine ⟨r, ?_⟩
  have ht : Tendsto (fun t => tx t (sp x)) (𝓝 (x 0)) (𝓝 x) := by
    simpa only [tx_sp] using ((continuous_id'.tx (continuous_const (y := sp x))).tendsto (x 0))
  let l := 𝓝 (x 0) ×ˢ 𝓝 x
  have hb : Tendsto (fun z => tx z.1 (sp x)) l (𝓝 x) := ht.comp tendsto_fst
  have hy : Tendsto (fun z => r⁻¹ • (z.2 - tx z.1 (sp x))) l (𝓝 0) := by
    simpa only [sub_self, smul_zero] using (tendsto_snd.sub hb).const_smul r⁻¹
  filter_upwards [hb.eventually hB, hy.eventually hY] with z hb hy
  simpa only [dil, smul_inv_smul₀ hr, add_sub_cancel] using hR (hI hrA hb) hy hr

end Blowup

open Blowup

variable {p : V 4 → P} {a : V 4 → E} {U : Set (V 4 × E × (Fin 4 → E))}

/-- Local Cauchy solutions for all nearby initial times, on a uniform
neighborhood (the conclusion uses the product filter). The neighborhood `U`
can be used to keep an open condition on the solution's first jet. -/
public theorem solve_local [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [WaveSmoothAPI]
    (W : Wave P E) (hn : 10 ≤ n) (hn' : n ≤ ∞)
    (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 10) p y)
    (ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 12) a y)
    (hd : (p x, a x) ∈ W.dom) (hU : U ∈ 𝓝 (x, a x, grad a x)) :
    ∃ u : ℝ → V 4 → E, ∀ᶠ z in 𝓝 (x 0) ×ˢ 𝓝 x,
      let v := u z.1
      let y := z.2
      ContDiffAt ℝ n v y ∧ (p y, v y) ∈ W.dom ∧ W.resid p v y = 0 ∧
        (y, v y, grad v y) ∈ U ∧ (y 0 = z.1 → v y = a y ∧ grad v y = grad a y) := by
  obtain ⟨u, hu⟩ := good_joint W hn hn' hp ha hd hU
  obtain ⟨r, hr⟩ := fix_scale (R := fun i => Good W n p a U (i.2 0) (u i)) hu
  exact ⟨fun t => u (r, tx t (sp x)), hr⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave
