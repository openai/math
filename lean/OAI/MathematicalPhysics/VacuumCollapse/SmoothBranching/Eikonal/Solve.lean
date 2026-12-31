module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManCornerDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Optical functions via characteristics

Proof of the interface in `Lor.Eikonal.API`.

* Contact (`contact`) immediately gives the optical solution when
  position as a function of launch point can be locally inverted.
  Indeed it computes the derivative of the label composed with
  that inverse, identifying it with the propagated covector.
* By solving for this inverse with the implicit function theorem
  (see `param`) we can handle convergence in the same argument.
* Conversely, given an optical function we follow its generators.
  The bicharacteristic computation for this is `Trail.fires`.
  In particular we may perturb an existing optical function; this
  also allows changing its initial trace.
* The uniqueness argument uses monotonicity along the generators,
  convenient for one-sided data.
* Lastly, the propagation from just a single null level: see below
  (`Surface propagation`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions

open Bichar _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {g : Met} {a : ℝ} {A : V 3 → ℝ} {x : V 4} {z : V 3}

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

lemma inv_inj {L : E →L[ℝ] E} (h : ∀ v, L v = 0 → v = 0) : L.IsInvertible :=
  have hi : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr h
  ⟨ContinuousLinearEquiv.ofBijective L hi (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hi))), rfl⟩

lemma map_left {p : E → H} {q : H → E} {u : E}
    (hp : ContDiffAt ℝ 1 p u) (hq : DifferentiableAt ℝ q (p u))
    (he : q ∘ p =ᶠ[𝓝 u] id)
    (dim : Module.finrank ℝ E = Module.finrank ℝ H) :
    map p (𝓝 u) = 𝓝 (p u) := by
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u hq hp.differentiableAt_one, fderiv_id] at h
  refine (hp.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp ?_))
  exact Function.LeftInverse.injective (g := fderiv ℝ q (p u)) (DFunLike.congr_fun h)
end

def launch (g : Met) (a : ℝ) (A : V 3 → ℝ) (p : ℝ × V 3) :=
  tx p.1 (position g a A p.1 p.2)

variable {t : ℝ} {k : ℕ∞ω} {B : V 4 → V 3}

lemma cd_pos (hk : 1 ≤ k) (hk' : k ≠ ω)
    (h : Lives g a (z, grad A z) t) (hA : ContDiffAt ℝ (k + 1) A z)
    (hg : Along g a (z, grad A z) t (ContDiffAt ℝ (k + 1) g)) :
    ContDiffAt ℝ k (Function.uncurry (position g a A)) (t, z) :=
  ((h.cd hk hk' hg).comp (t, z) (f := fun q => (a, (q.2, grad A q.2), q.1))
    (contDiffAt_const.prodMk ((contDiffAt_snd.prodMk
      ((hA.grad le_rfl).comp (t, z) (f := Prod.snd) contDiffAt_snd)).prodMk contDiffAt_fst))).fst

lemma cdpos (h : Lives g a (z, grad A z) t) (hA : ContDiffAt ℝ 2 A z) :
    ContDiffAt ℝ 1 (Function.uncurry (position g a A)) (t, z) :=
  cd_pos le_rfl (by simp) h hA (fun _ hs => (h.sub hs).finish.1.cd)

lemma contact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} {b : E → V 3} {u : E}
    (ht : DifferentiableAt ℝ t u) (hb : DifferentiableAt ℝ b u)
    (h : Lives g a (b u, grad A (b u)) (t u)) (hA : ContDiffAt ℝ 2 A (b u)) (v : E) :
    cov g (t u) (ray g a (b u, grad A (b u)) (t u)) ⬝ᵥ
      fderiv ℝ (fun y => launch g a A (t y, b y)) u v =
    fderiv ℝ A (b u) (fderiv ℝ b u v) := by
  have ha := (hA.grad le_rfl).differentiableAt_one.comp u hb
  refine (Lives.contact_comp h (differentiableAt_const a) (hb.prodMk ha) ht v).trans ?_
  rw [fderiv_const_apply, zero_apply, dot_tx_zero, cov, sp_wav,
    hb.fderiv_prodMk ha]
  exact grad_dot A _ _

lemma tangent
    (cd : ContDiffAt ℝ 2 A z)
    (lives : Lives g a (z, grad A z) (x 0))
    (eq : position g a A (x 0) z = sp x)
    (inj : ∀ v, fderiv ℝ A z v = 0 → fderiv ℝ (position g a A (x 0)) z v = 0 → v = 0) :
    Shot g a A z x := by
  refine ⟨cd, lives, eq, inv_inj (fun v hv => inj v ?_ hv)⟩
  have hc := contact (t := fun _ => x 0) (b := id) (u := z)
    (differentiableAt_const _) differentiableAt_id lives cd v
  have hp : DifferentiableAt ℝ (position g a A (x 0)) z :=
    (cdpos lives cd).differentiableAt_one.comp z ((differentiableAt_const _).prodMk differentiableAt_id)
  change _ ⬝ᵥ fderiv ℝ (tx (x 0) ∘ position g a A (x 0)) z v = _ at hc
  have hd : DifferentiableAt ℝ (tx (x 0)) (position g a A (x 0) z) :=
    (txCLE 3).differentiableAt.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  rw [fderiv_comp z hd hp] at hc
  simpa [hv] using hc.symm

lemma direction_eq {u : V 4 → ℝ} {p : V 3} (hs : Sliced (g x)) (hp : p ≠ 0)
    (h : grad u x = wav (g x) p) : direction g u x = tang (g x) p := by
  simpa [direction, h, raise_wav hs hp, tang] using
    inv_smul_smul₀ (aff_neg hs hp).ne (tang (g x) p)

/-- It suffices to check local right inversion. -/
lemma foot_of_right
    (h : Lives g a (B x, grad A (B x)) (x 0)) (hA : ContDiffAt ℝ 2 A (B x))
    (hB : ContDiffAt ℝ 1 B x)
    (he : ∀ᶠ y in 𝓝 x, position g a A (y 0) (B y) = sp y) :
    Foot g a A B x := by
  have he' : (fun y => launch g a A (y 0, B y)) =ᶠ[𝓝 x] id :=
    he.mono fun _ hy => by simp [launch, hy]
  have ex : tx (x 0) (ray g a (B x, grad A (B x)) (x 0)).1 = x :=
    he'.eq_of_nhds
  have hp := (cdpos h hA).differentiableAt_one
  have hl : ∀ᶠ p in 𝓝 (x 0, B x), B (launch g a A p) = p.2 := by
    rw [← map_left (q := launch g a A) ((contDiffAt_apply ..).prodMk hB)
      ((txCLE 3).differentiableAt.comp _ (differentiableAt_fst.prodMk hp))
      he' (txCLE 3).symm.toLinearEquiv.finrank_eq]
    exact eventually_map.mpr (he'.mono fun _ hy => congrArg B hy)
  have hs := h.finish.1.sliced
  rw [ex] at hs
  have eqc : grad (A ∘ B) x = cov g (x 0) (ray g a (B x, grad A (B x)) (x 0)) := by
    ext i
    have hc := contact (differentiableAt_apply ..) hB.differentiableAt_one h hA (Pi.single i 1)
    rw [he'.fderiv_eq, fderiv_id] at hc
    have he := grad_dot (A ∘ B) x (Pi.single i 1)
    rw [fderiv_comp _ (hA.differentiableAt (by decide)) hB.differentiableAt_one,
      ContinuousLinearMap.comp_apply, ←hc] at he
    simpa using he
  have eqw := eqc
  rw [cov, ex] at eqw
  refine ⟨⟨hA, h, he.self_of_nhds, inv_inj ?_⟩, hB, hl, ?_, ?_, eqc, ?_⟩
  · have hi : (B ∘ tx (x 0)) ∘ position g a A (x 0) =ᶠ[𝓝 (B x)] id :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hl
    have hd : DifferentiableAt ℝ (B ∘ tx (x 0)) (position g a A (x 0) (B x)) :=
      DifferentiableAt.comp _
        (by rw [he.self_of_nhds, tx_sp]; exact hB.differentiableAt_one)
        ((txCLE 3).differentiableAt.comp _ ((differentiableAt_const _).prodMk differentiableAt_id))
    intro v hv
    have hi' := hi.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hd (hp.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)),
      fderiv_id] at hi'
    simpa [hv] using DFunLike.congr_fun hi'.symm v
  · rintro rfl; simpa [position] using he.self_of_nhds
  · rw [Optical, eqw]
    exact ⟨(wav_spec hs h.finish.2).null, (wav_spec hs h.finish.2).neg⟩
  · rw [direction_eq hs h.finish.2 eqw]
    have hd := h.base_deriv
    rw [ex] at hd
    have hdb := (show DifferentiableAt ℝ B
      (tx (x 0) (ray g a (B x, grad A (B x)) (x 0)).1) from
      ex.symm ▸ hB.differentiableAt_one).hasFDerivAt.comp_hasDerivAt _ hd
    rw [ex] at hdb
    refine hdb.unique ((hasDerivAt_const _ (B x)).congr_of_eventuallyEq ?_)
    exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hl

lemma nearest {ι : Type} {l : Filter ι} {P : ι → V 3 → Prop} {b f : ι → V 3}
    (hb : Tendsto b l (𝓝 z)) (hf : Tendsto f l (𝓝 z))
    (hp : ∀ᶠ i in l, P i (f i))
    (hu : ∀ᶠ p in l ×ˢ 𝓝 z, P p.1 p.2 → p.2 = f p.1) :
    ∀ᶠ i in l, (Classical.epsilon fun w => P i w ∧
      ∀ y, P i y → dist w (b i) ≤ dist y (b i)) = f i := by
  obtain ⟨s, hs, t, ht, hu⟩ := eventually_prod_iff.mp hu
  obtain ⟨r, hr, hb'⟩ := Metric.mem_nhds_iff.mp ht
  have h : ∀ᶠ i in l, dist (f i) (b i) + dist (b i) z < r :=
    ((hf.dist hb).add (hb.dist tendsto_const_nhds)).eventually
      (gt_mem_nhds (by simpa using hr))
  filter_upwards [hp, hs, h] with i hp hi hh
  have hy (y) (py : P i y) (dy : dist y (b i) ≤ dist (f i) (b i)) : y = f i :=
    hu hi (hb' (((dist_triangle y (b i) z).trans (add_le_add_left dy _)).trans_lt hh)) py
  obtain ⟨pw, dw⟩ := Classical.epsilon_spec (p := fun w => P i w ∧
    ∀ y, P i y → dist w (b i) ≤ dist y (b i))
    ⟨_, hp, fun y py => le_of_not_gt fun h => h.ne (by rw [hy y py h.le])⟩
  exact hy _ pw (dw _ hp)

variable {ι : Type} {l : Filter ι} {b : V 4 → V 3}

/-! ## Construction around a nonfocal shot

We allow an auxiliary real parameter. Take converging data, and
solve `R ((r, x), z) = 0` for z, where

    R = position reached at time of x from z - spatial part of x.

To ensure coherence, our solutions were defined using an initial
guess and choosing nearest to the guess. The lemma `nearest` helps
transfer implicit function conclusions to this choice.
-/

lemma param
    {gi : ι → ℝ → Met} {Ai : ι → ℝ → V 3 → ℝ}
    {g : ℝ → Met} {A : ℝ → V 3 → ℝ} {r : ℝ}
    (hk : 1 ≤ k) (hk' : k ≠ ω) (h : Shot (g r) a (A r) z x)
    (hb : Tendsto b (𝓝 x) (𝓝 z))
    (hA : TendsCAt (k + 1) l (fun i p => Ai i p.1 p.2) (fun p => A p.1 p.2) (r, z))
    (hg : Along (g r) a (z, grad (A r) z) (x 0)
      (fun y => PlotAt (k + 1) l gi g (r, y))) :
    TendsCAt k l (fun i p => foot (gi i p.1) a (Ai i p.1) b p.2)
      (fun p => foot (g p.1) a (A p.1) b p.2) (r, x) ∧
    (∀ᶠ p in l ×ˢ 𝓝 (r, x),
      Foot (gi p.1 p.2.1) a (Ai p.1 p.2.1) (foot (gi p.1 p.2.1) a (Ai p.1 p.2.1) b) p.2.2) ∧
    foot (g r) a (A r) b x = z := by
  have hgA : TendsCAt k l (fun i p => grad (Ai i p.1) p.2)
      (fun p => grad (A p.1) p.2) (r, z) :=
    TendsCAt.pi fun j => (hA.fderiv2 le_rfl).clm_apply (tendsCAt_fixed (c := Pi.single j 1))
  let pre (A : ℝ → V 3 → ℝ) (q : (ℝ × V 4) × V 3) :=
    (q.1.1, a, (q.2, grad (A q.1.1) q.2), q.1.2 0)
  have hpre : TendsCAt k l (fun i => pre (Ai i)) (pre A) ((r, x), z) :=
    tendsCAt_fst.fst.prodMk (tendsCAt_fixed.prodMk ((tendsCAt_snd.prodMk
      (((tendsCAt_fst (p := ((r, x), z))).fst.prodMk tendsCAt_snd).andThen hgA)).prodMk
      (tendsCAt_fst.snd.andThen (contDiffAt_apply _ _ (0 : Fin 4) _).tendsCAt)))
  obtain ⟨ht, hl, -⟩ := h.lives.tends_param hk hk' hg
  let pos (G : ℝ → Met) (A : ℝ → V 3 → ℝ) (p : ℝ × V 4) :=
    position (G p.1) a (A p.1) (p.2 0)
  let R := fun G A (q : (ℝ × V 4) × V 3) => pos G A q.1 q.2 - sp q.1.2
  have hR : TendsCAt k l (fun i => R (gi i) (Ai i)) (R g A) ((r, x), z) :=
    (hpre.andThen ht).fst.sub (tendsCAt_fst.snd.andThen
      (txCLE 3).symm.contDiff.contDiffAt.tendsCAt).snd
  obtain ⟨f, f₀, hf, hz, hp, hp₀, hu, hu₀⟩ := hR.exists_implicit hk (sub_eq_zero.mpr h.eq) (by
    dsimp [R, pos]; rw [fderiv_sub_const]; exact h.inv)
  simp only [R, sub_eq_zero] at hp hp₀ hu hu₀
  have htf := hf.tendsto; rw [hz] at htf
  let ft (G : ℝ → Met) (A : ℝ → V 3 → ℝ) (p : ℝ × V 4) := foot (G p.1) a (A p.1) b p.2
  have he : ∀ᶠ p in l ×ˢ 𝓝 (r, x), ft (gi p.1) (Ai p.1) p.2 = f p.1 p.2 :=
    nearest (l := l ×ˢ 𝓝 (r, x)) (f := fun p => f p.1 p.2) (b := fun p => b p.2.2)
      (P := fun p y => pos (gi p.1) (Ai p.1) p.2 y = sp p.2.2)
      (hb.comp ((continuous_snd.tendsto _).comp tendsto_snd)) htf hp
      (((tendsto_fst.comp tendsto_fst).prodMk
        ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)).eventually hu)
  have he₀ : ft g A =ᶠ[𝓝 (r, x)] f₀ :=
    nearest (b := fun p => b p.2) (P := fun p y => pos g A p y = sp p.2) (hb.comp (continuous_snd.tendsto _))
      (by simpa only [hz] using hf.contDiffAt.continuousAt.tendsto) hp₀ (by rwa [← nhds_prod_eq])
  have hf' := hf.congr (g := fun i => ft (gi i) (Ai i)) (he.mono fun _ hp => hp.symm) he₀.symm
  refine ⟨hf', ?_, he₀.eq_of_nhds.trans hz⟩
  have hr : ∀ᶠ p in l ×ˢ 𝓝 (r, x),
      pos (gi p.1) (Ai p.1) p.2 (ft (gi p.1) (Ai p.1) p.2) = sp p.2.2 := by
    filter_upwards [hp, he] with p hp he; rwa [he]
  have htf' := hf'.tendsto
  rw [he₀.eq_of_nhds, hz] at htf'
  have hj : Tendsto (fun p => (p.1, p.2, ft (gi p.1) (Ai p.1) p.2))
      (l ×ˢ 𝓝 (r, x)) (l ×ˢ 𝓝 ((r, x), z)) := tendsto_fst.prodMk (tendsto_snd.prodMk_nhds htf')
  have hj' := tendsto_fst.prodMk (tendsto_snd.fst_nhds.prodMk_nhds htf')
  filter_upwards [hr.eventually_snd, ((tendsto_fst.prodMk hpre.tendsto).comp hj).eventually hl,
    hj'.eventually (hA.eventually_contDiffAt (k := 2) (by simpa only [one_add_one_eq_two] using add_le_add_left hk 1) (by simp)),
    hf'.eventually_contDiffAt hk (by simp)] with p hr hl ha hb
  refine foot_of_right ?_
    (ha.comp _ (f := Prod.mk p.2.1) (contDiffAt_const.prodMk contDiffAt_id))
    (hb.comp p.2.2 (f := Prod.mk p.2.1) (contDiffAt_const.prodMk contDiffAt_id))
    ?_
  · exact hl
  exact ((tendsto_const_nhds (x := p.2.1)).prodMk_nhds tendsto_id).eventually hr

variable {gi : ι → Met} {Ai : ι → V 3 → ℝ}

lemma param_const
    (hk : 1 ≤ k) (hk' : k ≠ ω)
    (h : Shot g a A z x) (hb : Tendsto b (𝓝 x) (𝓝 z))
    (hA : TendsCAt (k + 1) l Ai A z)
    (hg : Along g a (z, grad A z) (x 0) (TendsCAt (k + 1) l gi g))
    (hr : Along g a (z, grad A z) (x 0)
      (fun y => ∀ᶠ p in l ×ˢ 𝓝 y, Regular (gi p.1) p.2)) :
    foot g a A b x = z ∧
    TendsCAt k l (fun i => foot (gi i) a (Ai i) b) (foot g a A b) x ∧
    ∀ᶠ p in l ×ˢ 𝓝 x, Foot (gi p.1) a (Ai p.1) (foot (gi p.1) a (Ai p.1) b) p.2 := by
  obtain ⟨hB, hf, he⟩ := param (g := fun _ => g) (gi := fun i _ => gi i)
    (A := fun _ => A) (Ai := fun i _ => Ai i) (r := 0) hk hk' h hb
    (tendsCAt_snd.andThen hA)
    (fun t ht => plotAt_dummy (hg t ht) (h.lives.sub ht).finish.1 (hr t ht) 0)
  exact ⟨he, ((tendsCAt_fixed (c := 0)).prodMk tendsCAt_id).andThen hB,
    (tendsto_fst.prodMk ((tendsto_const_nhds (x := 0)).prodMk_nhds tendsto_snd)).eventually hf⟩

lemma solve {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {z : V 3} {x : V 4} {b : V 4 → V 3}
    (h : Shot g a A z x) (hb : b x = z) (hc : ContinuousAt b x)
    (hA : ContDiffAt ℝ (k + 1) A z)
    (hg : ∀ t ∈ uIcc a (x 0), ContDiffAt ℝ (k + 1) g (tx t (position g a A t z))) :
    foot g a A b x = z ∧ ContDiffAt ℝ k (foot g a A b) x ∧
      ∀ᶠ y in 𝓝 x, Foot g a A (foot g a A b) y := by
  have hb' : Tendsto b (𝓝 x) (𝓝 z) := hb ▸ hc.tendsto
  obtain ⟨he, hB, hf⟩ := param_const (gi := fun _ => g) (l := 𝓝 ()) hk
    (ne_top_of_le_ne_top (by simp) hk') h hb' hA.tendsCAt
    (fun t ht => (hg t ht).tendsCAt)
    (fun _ ht => tendsto_snd.eventually (h.lives.sub ht).finish.1.eventually)
  exact ⟨he, hB.contDiffAt,
    ((tendsto_const_nhds (x := ())).prodMk tendsto_id).eventually hf⟩

lemma cd {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {x : V 4} {B : V 4 → V 3}
    (h : Foot g a A B x) (hA : ContDiffAt ℝ (k + 1) A (B x))
    (hg : ∀ t ∈ uIcc a (x 0), ContDiffAt ℝ (k + 1) g (tx t (position g a A t (B x)))) :
    ContDiffAt ℝ k B x := by
  obtain ⟨he, hf, hf'⟩ := solve hk hk' h.toShot rfl h.cd.continuousAt hA hg
  apply hf.congr_of_eventuallyEq
  have ht := hf.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [hf', (((continuous_apply _).tendsto x).prodMk_nhds ht).eventually h.left]
    with y hy he
  change B (tx (y 0) (position g a A (y 0) (foot g a A B y))) = _ at he
  rwa [hy.eq, tx_sp] at he

lemma stable {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {Ai : ι → V 3 → ℝ}
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {z : V 3} {x : V 4} {b : V 4 → V 3}
    (h : Shot g a A z x) (hb : b x = z) (hc : ContinuousAt b x)
    (hA : TendsCAt (k + 1) l Ai A z)
    (hg : ∀ t ∈ uIcc a (x 0), TendsCAt (k + 1) l gi g (tx t (position g a A t z)))
    (hs : ∀ t ∈ uIcc a (x 0),
      ∀ᶠ p in l ×ˢ 𝓝 (tx t (position g a A t z)), Sliced (gi p.1 p.2)) :
    TendsFoot k l a gi Ai (fun i => foot (gi i) a (Ai i) b) (foot g a A b)
      (A ∘ foot g a A b) z x (fun t => tx t (position g a A t z)) := by
  have hk'' := ne_top_of_le_ne_top (by simp) hk'
  have hr (t) (ht : t ∈ uIcc a (x 0)) :
      ∀ᶠ p in l ×ˢ 𝓝 (tx t (position g a A t z)), Regular (gi p.1) p.2 := by
    filter_upwards [(hg t ht).eventually_contDiffAt (k := 2) (by simpa only [one_add_one_eq_two] using add_le_add_left hk 1) (by simp),
      (hs t ht).eventually_snd] with p hp hs
    exact ⟨hp, hs⟩
  obtain ⟨he, hB, hf⟩ := param_const hk hk'' h (hb ▸ hc.tendsto) hA hg hr
  refine ⟨he, hB, hB.andThen (by rw [he]; exact hA.of_le le_self_add), hf, ?_⟩
  intro m hm hm' hma hmg
  let Z (p : ι × V 4) := foot (gi p.1) a (Ai p.1) b p.2
  let e (p : ι × V 4) := (Z p, grad (Ai p.1) (Z p))
  have hz : Tendsto Z (l ×ˢ 𝓝 x) (𝓝 z) := he ▸ hB.tendsto
  have htg : TendsCAt k l (fun i => grad (Ai i)) (grad A) z :=
    TendsCAt.pi fun j => (hA.fderiv_right le_rfl).clm_apply (tendsCAt_fixed (c := Pi.single j 1))
  have he : Tendsto e (l ×ˢ 𝓝 x) (𝓝 (z, grad A z)) :=
    hz.prodMk_nhds (htg.tendsto.comp (tendsto_fst.prodMk hz))
  have ht : ∀ᶠ p in l ×ˢ 𝓝 x, Through (gi p.1)
      {y | ContDiffAt ℝ (m+1) (gi p.1) y} a (e p) (p.2 0) := by
    refine eventually_through (g := g) (e := (z, grad A z))
      tendsto_const_nhds (((continuous_apply _).tendsto x).comp tendsto_snd)
      (hf.mono (fun _ hp => hp.lives)) ?_ (fun t ht => ?_)
    · intro t ht
      obtain ⟨hr, -⟩ := (h.lives.sub ht).tends hk hk''
        (fun _ hu => hg _ (uIcc_subset_uIcc_left ht hu))
        (fun _ hu => hr _ (uIcc_subset_uIcc_left ht hu))
      have hp : Tendsto (fun p => (p.1.1, a, e p.1, p.2)) ((l ×ˢ 𝓝 x) ×ˢ 𝓝 t)
          (l ×ˢ 𝓝 (a, (z, grad A z), t)) :=
        (tendsto_fst.comp tendsto_fst).prodMk
          (tendsto_const_nhds.prodMk_nhds ((he.comp tendsto_fst).prodMk_nhds tendsto_snd))
      have hh := hr.tendsto.comp hp
      simp only [Function.comp_def, inputs] at hh; exact hh
    · exact ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd).eventually (hmg t ht)
  filter_upwards [ht, hf, (tendsto_fst.prodMk hz).eventually hma] with p ht hf ha
  have hc := cd hm hm' hf ha ht.mem
  exact ⟨hc, (ha.of_le le_self_add).comp p.2 hc⟩

lemma initial (hA : ContDiffAt ℝ 2 A z) (hne : grad A z ≠ 0)
    (hg : ContDiffAt ℝ 2 g (tx a z))
    (hs : ∀ᶠ y in 𝓝 (tx a z), Sliced (g y)) : Shot g a A z (tx a z) := by
  have : position g a A a = id := by ext; simp [position]
  refine ⟨hA, lives_refl ⟨⟨hg, hs⟩, hne⟩, by simp [position], inv_inj ?_⟩
  simp [this]

lemma localFoot_germ {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {z : V 3}
    (hA : ContDiffAt ℝ (k + 1) A z) (hne : grad A z ≠ 0)
    (hg : ContDiffAt ℝ (k + 1) g (tx a z))
    (hs : ∀ᶠ y in 𝓝 (tx a z), Sliced (g y)) :
    localFoot g a A (tx a z) = z ∧ ContDiffAt ℝ k (localFoot g a A) (tx a z) ∧
      ∀ᶠ y in 𝓝 (tx a z), Foot g a A (localFoot g a A) y := by
  refine solve hk hk' (initial (hA.of_le ((by simpa only [one_add_one_eq_two] using add_le_add_left hk 1))) hne
    (hg.of_le ((by simpa only [one_add_one_eq_two] using add_le_add_left hk 1))) hs) (by simp)
    (((txCLE 3).symm.continuous.snd).continuousAt) hA ?_
  simpa [position] using hg

lemma localFoot_param {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {ι : Type} {l : Filter ι}
    {gi : ι → ℝ → Met} {Ai : ι → ℝ → V 3 → ℝ}
    {g : ℝ → Met} {a : ℝ} {A : ℝ → V 3 → ℝ} {z : V 3} {r : ℝ}
    (hne : grad (A r) z ≠ 0)
    (hA : TendsCAt (k + 1) l (fun i p => Ai i p.1 p.2) (fun p => A p.1 p.2) (r, z))
    (hg : TendsCAt (k + 1) l (fun i p => gi i p.1 p.2) (fun p => g p.1 p.2) (r, tx a z))
    (hs : ∀ᶠ p in 𝓝 (r, tx a z), Sliced (g p.1 p.2))
    (hsi : ∀ᶠ p in l ×ˢ 𝓝 (r, tx a z), Sliced (gi p.1 p.2.1 p.2.2)) :
    TendsCAt k l (fun i p => localFoot (gi i p.1) a (Ai i p.1) p.2)
      (fun p => localFoot (g p.1) a (A p.1) p.2) (r, tx a z) ∧
    ∀ᶠ p in l ×ˢ 𝓝 (r, tx a z),
      Foot (gi p.1 p.2.1) a (Ai p.1 p.2.1) (localFoot (gi p.1 p.2.1) a (Ai p.1 p.2.1)) p.2.2 := by
  have hd : ContDiffAt ℝ 2 (A r) z :=
    (hA.contDiffAt.of_le ((by simpa only [one_add_one_eq_two] using add_le_add_left hk 1))).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hp := plotAt_of_sliced (gi := gi) (g := g) hg ((by simpa only [one_add_one_eq_two] using add_le_add_left hk 1)) hs hsi
  have hr := hp.regular.self_of_nhds
  obtain ⟨ht, hf, -⟩ := param hk (ne_top_of_le_ne_top (by simp) hk')
    (initial hd hne hr.cd hr.sliced_near) (b := sp)
    (by simpa using! ((txCLE 3).symm.continuous.snd.tendsto (tx a z))) hA
    (by simpa [Along, event] using hp)
  exact ⟨ht, hf⟩

lemma retarget
    {Bi : ι → V 4 → V 3} {B' : V 4 → V 3}
    {u u' : V 4 → ℝ} {γ γ' : ℝ → V 4}
    (h : TendsFoot k l a gi Ai Bi B u z x γ)
    (hB : B =ᶠ[𝓝 x] B') (hu : u =ᶠ[𝓝 x] u')
    (he : ∀ t ∈ uIcc a (x 0), γ t = γ' t) :
    TendsFoot k l a gi Ai Bi B' u' z x γ' :=
  ⟨hB.eq_of_nhds ▸ h.value,
    h.tends.congr (.of_forall fun _ => rfl) hB,
    h.tends_u.congr (.of_forall fun _ => rfl) hu, h.eventually_foot,
    fun hm hm' hma hmg => h.upgrade hm hm' hma (fun t ht => he t ht ▸ hmg t ht)⟩

lemma localFoot_tends {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {Ai : ι → V 3 → ℝ}
    {g : Met} {a : ℝ} {A : V 3 → ℝ} {z : V 3}
    (hne : grad A z ≠ 0)
    (hA : TendsCAt (k + 1) l Ai A z) (hg : TendsCAt (k + 1) l gi g (tx a z))
    (hs : ∀ᶠ y in 𝓝 (tx a z), Sliced (g y))
    (hsi : ∀ᶠ p in l ×ˢ 𝓝 (tx a z), Sliced (gi p.1 p.2)) :
    TendsFoot k l a gi Ai (fun i => localFoot (gi i) a (Ai i)) (localFoot g a A)
      (A ∘ localFoot g a A) z (tx a z) (fun _ => tx a z) := by
  have h := initial (hA.contDiffAt.of_le ((by simpa only [one_add_one_eq_two] using add_le_add_left hk 1))) hne
    (hg.contDiffAt.of_le ((by simpa only [one_add_one_eq_two] using add_le_add_left hk 1))) hs
  exact retarget (stable hk hk' h (b := sp) (by simp)
    ((txCLE 3).symm.continuous.snd.continuousAt) hA
    (by simpa [position] using hg) (by simpa [position] using hsi))
    .rfl .rfl (by simp [position])

/-! ## Following characteristics -/

variable {u : V 4 → ℝ}

def mom (u : V 4 → ℝ) (x : V 4) := sp (grad u x)
def dir (g : Met) (u : V 4 → ℝ) (x : V 4) := tang (g x) (mom u x)
def walk (g : Met) (u : V 4 → ℝ) := odeC (fun p : ℝ × V 3 => sp (dir g u (tx p.1 p.2)))
def track (g : Met) (u : V 4 → ℝ) (x : V 4) (s : ℝ) :=
  tx s ((walk g u).flow (x 0) (sp x) s)
def Walk (g : Met) (u : V 4 → ℝ) (x : V 4) (a : ℝ) :=
  (walk g u).Lives (x 0) (sp x) a

lemma wel (g : Met) (u : V 4 → ℝ) : (walk g u).Good := odeC_good _

@[simp] lemma track_self (g : Met) (u : V 4 → ℝ) (x : V 4) :
    track g u x (x 0) = x := by simp [track, Evolution.flow_self]

lemma Walk.deriv (h : Walk g u x a) :
    HasDerivAt (track g u x) (dir g u (track g u x a)) a := by
  have b := wel g u
  unfold walk odeC at b
  rw [← tx_sp (dir _ _ _)]
  exact (hasDerivAt_id' a).tx (b.hasDerivAt h)

lemma Walk.sub (h : Walk g u x a) (ht : t ∈ uIcc a (x 0)) : Walk g u x t :=
  (wel g u).uIcc_life h (by rwa [uIcc_comm])

lemma Walk.near (h : Walk g u x a) {Z : Set (V 4)} {P : V 4 → Prop}
    (hz : Z ∈ 𝓝 (track g u x a))
    (hp : ∀ s ∈ uIcc a (x 0), ∀ᶠ y in 𝓝 (track g u x s), P y) :
    ∀ᶠ y in 𝓝 x, Walk g u y a ∧ track g u y a ∈ Z ∧
      ∀ s ∈ uIcc a (y 0), P (track g u y s) := by
  have hq : Tendsto (fun y : V 4 => (y 0, sp y, a)) (𝓝 x) (𝓝 (x 0, sp x, a)) :=
    ((continuous_apply _).prodMk (continuous_sp.prodMk continuous_const)).continuousAt
  have he := (wel g u).eventually_segment h (A := {p | P (tx p.1 p.2)}) (fun s hs =>
    (txCLE 3).continuous.continuousAt (hp s (by rwa [uIcc_comm])))
  have hc : ContinuousAt (fun y => track g u y a) x :=
    continuousAt_const.tx (((wel g u).continuousAt_flowMap h).comp hq)
  filter_upwards [hq.eventually ((wel g u).isOpen_flowSet.eventually_mem h),
    hc.eventually hz, hq.eventually he] with y hw hz he
  exact ⟨hw, hz, fun s hs => he s (by rwa [uIcc_comm])⟩

structure Core (g : Met) (u : V 4 → ℝ) (x : V 4) : Prop where
  reg : Regular g x
  cd : ContDiffAt ℝ 2 u x
  ne : mom u x ≠ 0

lemma Core.cm (h : Core g u x) : ContDiffAt ℝ 1 (mom u) x := (h.cd.grad le_rfl).sp

lemma Core.near (h : Core g u x) : ∀ᶠ y in 𝓝 x, Core g u y := by
  filter_upwards [h.reg.eventually, h.cd.eventually (by decide),
    h.cm.continuousAt.eventually_ne h.ne] using fun _ => Core.mk

lemma Core.domain (h : Core g u x) : (x 0, sp x) ∈ (walk g u).domain := by
  have hd : ContDiffAt ℝ 1 (dir g u) x :=
    (cd_tang h.reg.sliced h.ne).comp x (f := fun y => (g y, mom u y))
      ((h.reg.cd.of_le (by decide)).prodMk h.cm)
  rw [← tx_sp x] at hd
  exact (hd.comp (x 0, sp x) (f := fun p => tx p.1 p.2) (contDiffAt_fst.tx contDiffAt_snd)).sp

lemma Core.walk (h : Core g u x) : Walk g u x (x 0) := (wel g u).lives_refl h.domain

lemma Core.chain (h : Core g u x) : fderiv ℝ u x (dir g u x) = defect g u x := by
  rw [← grad_dot, dir, tang, dot_tx, mul_one]
  exact congrArg (_ + ·) (dot_vel h.reg.sliced h.ne)

lemma Core.dir_eq (h : Core g u x) (ho : Optical g u x) :
    direction g u x = dir g u x :=
  direction_eq h.reg.sliced h.ne ((Wav.mk ho.1 ho.2).eq h.reg.sliced)

/-- Allows working either with an optical function or a single null level.
In the latter case we will have `v = 0`. -/
structure Factor (g : Met) (u κ : V 4 → ℝ) (v : ℝ) (W : Set (V 4)) (x : V 4) :
    Prop extends Core g u x where
  mem : x ∈ W
  smooth : ContDiffWithinAt ℝ 1 κ W x
  eqn : ∀ᶠ y in 𝓝 x, y ∈ W → defect g u y = (u y - v) * κ y ∧
    (u y = v → ∀ a, fderiv ℝ (defect g u) y a = fderiv ℝ u y a • κ y)

variable {κ : V 4 → ℝ} {v : ℝ} {W : Set (V 4)}

lemma Factor.near (h : Factor g u κ v W x) :
    ∀ᶠ y in 𝓝 x, y ∈ W → Factor g u κ v W y := by
  filter_upwards [h.toCore.near, eventually_nhdsWithin_iff.mp (h.smooth.eventually (by decide)),
    h.eqn.eventually_nhds] with y c s e m
  exact ⟨c, m, s (Or.inr m), e⟩

lemma Factor.at_point (h : Factor g u κ v W x) :
    defect g u x = (u x - v) * κ x := (h.eqn.self_of_nhds h.mem).1

lemma Factor.opt (h : Factor g u κ v W x) (e : u x = v) : Optical g u x :=
  (optical_iff h.reg.sliced).mpr ⟨by simp [h.at_point, e], h.ne⟩

lemma Solution.factor (h : Solution g u x) (v : ℝ) :
    Factor g u (fun _ => 0) v univ x := by
  have d := (optical_iff h.regular.sliced).mp h.optical_near.self_of_nhds
  refine ⟨⟨h.regular, h.cd, d.2⟩, mem_univ _, contDiffWithinAt_const, ?_⟩
  have e : defect g u =ᶠ[𝓝 x] fun _ => 0 :=
    (h.regular.sliced_near.and h.optical_near).mono fun _ hy =>
      ((optical_iff hy.1).mp hy.2).1
  filter_upwards [e.eventuallyEq_nhds] with y e _
  exact ⟨e.eq_of_nhds.trans (mul_zero _).symm, fun _ a => by rw [e.fderiv_eq]; simp⟩

lemma Factor.drift (h : Factor g u κ v W x) (e : u x = v) :
    fderiv ℝ (mom u) x (dir g u x) = force g x (mom u x) + κ x • mom u x := by
  refine (force_defect h.reg h.cd h.ne).trans (congrArg (force g x (mom u x) + ·) ?_)
  funext i
  exact ((h.eqn.self_of_nhds h.mem).2 e _).trans (mul_comm ..)

lemma ends {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (h : ∀ s ∈ uIcc a t, HasDerivAt f 0 s) : f a = f t := by
  have d := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (h s hs).hasDerivWithinAt) (fun _ _ => (norm_zero (E := E)).le)
    right_mem_uIcc left_mem_uIcc
  simpa [sub_eq_zero] using d

set_option backward.isDefEq.respectTransparency.types false in
lemma weight {k : ℝ → ℝ} (hk : ContinuousOn k (uIcc a t)) (b r : ℝ) (hr : 0 < r) :
    ∃ w : ℝ → ℝ, w b = r ∧ (∀ s, 0 < w s) ∧
      ∀ s ∈ uIcc a t, HasDerivAt w (w s * -k s) s := by
  let K := (uIcc a t).domRestrict k ∘ projIcc _ _ inf_le_sup
  have hK : Continuous K := hk.domRestrict.comp continuous_projIcc
  refine ⟨fun s => r * Real.exp (-(∫ x in b..s, K x)), by simp, fun s => by positivity, fun s hs => ?_⟩
  have h := intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable b s)
    (hK.stronglyMeasurableAtFilter _ _) hK.continuousAt
  rw [show K s = k s by simp [K, projIcc_of_mem _ hs]] at h
  simpa only [mul_assoc] using! h.neg.exp.const_mul r

variable {c : ℝ → V 4}

structure Trail (g : Met) (u κ : V 4 → ℝ) (v : ℝ) (W : Set (V 4)) (I : Set ℝ)
    (c : ℝ → V 4) : Prop where
  fact : ∀ t ∈ I, Factor g u κ v W (c t)
  time : ∀ t ∈ I, c t 0 = t
  deriv : ∀ t ∈ I, HasDerivAt c (dir g u (c t)) t

lemma Trail.ck (h : Trail g u κ v W (uIcc a t) c) : ContinuousOn (κ ∘ c) (uIcc a t) :=
  fun s hs => (h.fact s hs).smooth.continuousWithinAt.comp
    (h.deriv s hs).continuousAt.continuousWithinAt (fun t ht => (h.fact t ht).mem)

lemma Trail.fixed (h : Trail g u κ v W (uIcc a t) c)
    (he : u (c t) = v) {s : ℝ} (hs : s ∈ uIcc a t) : u (c s) = v := by
  obtain ⟨w, -, hw, hd⟩ := weight h.ck t 1 one_pos
  have d := ends (a := s) (t := t) (f := fun r => w r * (u (c r) - v)) (fun r hr => by
    have hr := uIcc_subset_uIcc hs right_mem_uIcc hr
    have hu := ((h.fact r hr).cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt r
      (h.deriv r hr)
    rw [(h.fact r hr).chain, (h.fact r hr).at_point] at hu
    have h' := (hd r hr).mul (hu.sub_const v)
    simp only [Function.comp_apply] at h'
    ring_nf at h'
    exact h')
  rw [he, sub_self, mul_zero] at d
  exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (hw s).ne')

/-- A trail projects the bicharacteristic. The spatial momentum is
the spatial gradient times a weight; the weight takes care of the fact
that we sometimes have only a single null level. -/
lemma Trail.fires (h : Trail g u κ v W (uIcc a t) c) (he : u (c t) = v)
    {s : ℝ} (hs : s ∈ uIcc a t) {p : V 3} {r : ℝ} (hr : 0 < r) (hp : p = r • mom u (c s)) :
    ∀ b ∈ uIcc a t, Lives g s (sp (c s), p) b ∧
      tx b (ray g s (sp (c s), p) b).1 = c b ∧
      ∃ d : ℝ, 0 < d ∧ (ray g s (sp (c s), p) b).2 = d • mom u (c b) := by
  obtain ⟨w, ws, hw, hd⟩ := weight h.ck s r hr
  let pair := fun b => (sp (c b), w b • mom u (c b))
  have et b (hb : b ∈ uIcc a t) : tx b (sp (c b)) = c b := by
    nth_rw 1 [← h.time b hb]
    exact tx_sp _
  have sol : (rays g).Sol pair (uIcc a t) := by
    intro b hb
    have hc := h.deriv b hb
    have f := h.fact b hb
    constructor
    · exact ⟨(et b hb).symm ▸ f.reg, smul_ne_zero (hw b).ne' f.ne⟩
    · apply HasDerivAt.hasDerivWithinAt
      dsimp only [Bichar.field, pair]
      rw [et b hb, vel_smul _ _ (hw b), force_smul _ _ _ (hw b).le]
      apply HasDerivAt.prodMk
      · simpa only [dir, sp_tang] using hc.sp
      · have m := f.cm.differentiableAt_one.hasFDerivAt.comp_hasDerivAt b hc
        rw [f.drift (h.fixed he hb)] at m
        have d := (hd b hb).smul m
        rw [smul_add, mul_neg, neg_smul, mul_smul, Function.comp_apply, Function.comp_apply,
          add_neg_cancel_right] at d
        exact d
  intro b hb
  rw [show (sp (c s), p) = pair s by simp [pair, ws, hp]]
  refine ⟨(good g).lives_of_sol isPreconnected_uIcc sol hs hb, ?_⟩
  rw [show ray g s (pair s) b = pair b from (good g).eq_of_sol isPreconnected_uIcc sol hs hb]
  exact ⟨et b hb, w b, hw b, rfl⟩

lemma Trail.back (h : Trail g u κ v W (uIcc a (x 0)) c) (hx : c (x 0) = x) (he : u x = v) :
    back g u a x = sp (c a) ∧ ContDiffAt ℝ 1 (back g u a) x := by
  obtain ⟨hl, ha, -⟩ := h.fires (hx.symm ▸ he) right_mem_uIcc one_pos
    (one_smul ℝ _).symm _ left_mem_uIcc
  have hm := (h.fact _ right_mem_uIcc).cm
  rw [hx] at hl ha hm
  refine ⟨?_, (hl.cd1.comp x (f := fun y => (y 0, (sp y, mom u y), a))
    ((contDiff_apply _ _ _).contDiffAt.prodMk
      ((contDiffAt_id.sp.prodMk hm).prodMk contDiffAt_const))).fst⟩
  rw [← ha, sp_tx]
  rfl

lemma oneWay {s : Set ℝ} (hs : IsClosed s) (ht : t ∈ s)
    (step : ∀ y ∈ s, y ∈ uIcc a t → y ≠ a → ∀ᶠ z in 𝓝 y, z ∈ uIcc a y → z ∈ s) :
    uIcc a t ⊆ s := by
  intro b hb
  obtain ⟨y, ⟨hy, hys⟩, hm⟩ := (isCompact_uIcc.inter_right hs).exists_isMinOn
    (show (uIcc b t ∩ s).Nonempty from ⟨t, right_mem_uIcc, ht⟩)
    (continuous_id.dist continuous_const (g := fun _ => b)).continuousOn
  by_contra h
  have hne : y ≠ b := by rintro rfl; contradiction
  have ba : b ∈ uIcc a y := by grind [mem_uIcc]
  have ya : y ≠ a := by grind [mem_uIcc]
  have yf : ∃ᶠ z in 𝓝 y, z ∈ uIoo y b := by
    rw [← mem_closure_iff_frequently, closure_uIoo hne]
    exact left_mem_uIcc
  obtain ⟨z, hz, hzz⟩ := (yf.and_eventually
    (step y hys (uIcc_subset_uIcc hb right_mem_uIcc hy) ya)).exists
  have hz' := uIoo_subset_uIcc_self hz
  have m := hm (show z ∈ uIcc b t ∩ s from
    ⟨uIcc_subset_uIcc hy left_mem_uIcc hz',
     hzz (uIcc_subset_uIcc right_mem_uIcc ba hz')⟩)
  dsimp at m
  rw [Real.dist_eq, Real.dist_eq] at m
  clear * - m hz
  grind [uIoo, abs_eq_max_neg]

lemma Walk.seal (h : Walk g u x t) (hf : Factor g u κ v W (track g u x t))
    (he : u (track g u x t) = v)
    (stay : ∀ᶠ s in 𝓝 t, s ∈ uIcc a t → track g u x s ∈ W) :
    ∀ᶠ s in 𝓝 t, s ∈ uIcc a t → Walk g u x s ∧ u (track g u x s) = v := by
  have hw : ∀ᶠ s in 𝓝 t, Walk g u x s := ((wel g u).isOpen_life _ _).mem_nhds h
  have hp : ∀ᶠ s in 𝓝 t, s ∈ uIcc a t → Factor g u κ v W (track g u x s) :=
    ((h.deriv.continuousAt.eventually hf.near).and stay).mono fun _ h hs => h.1 (h.2 hs)
  obtain ⟨l, r, ht, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hw.and hp)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs hs'
  have hh := fun b (hb : b ∈ uIcc s t) => hi (ordConnected_Ioo.uIcc_subset hs ht hb)
  have tl : Trail g u κ v W (uIcc s t) (track g u x) :=
    ⟨fun b hb => (hh b hb).2 (uIcc_subset_uIcc hs' right_mem_uIcc hb),
      fun _ _ => rfl, fun b hb => (hh b hb).1.deriv⟩
  exact ⟨(hi hs).1, tl.fixed he left_mem_uIcc⟩

lemma persist {K : Set (V 4)}
    (hK : IsCompact K) (hx : x ∈ K) (he : u x = v)
    (hf : ∀ y ∈ K, Factor g u κ v W y)
    (stay : ∀ y ∈ K, y 0 ∈ uIcc a (x 0) → y 0 ≠ a → u y = v →
      ∀ c : ℝ → V 4, c (y 0) = y → HasDerivAt c (direction g u y) (y 0) →
      ∀ᶠ t in 𝓝 (y 0), t ∈ uIcc a (y 0) → c t 0 = t →
        c t ∈ W ∧ (u (c t) = v → c t ∈ K)) :
    ∀ t ∈ uIcc a (x 0), Walk g u x t ∧ track g u x t ∈ K ∧ u (track g u x t) = v := by
  let P := {t | Walk g u x t ∧ track g u x t ∈ K ∧ u (track g u x t) = v}
  have b : x 0 ∈ P := ⟨(hf _ hx).toCore.walk, by rw [track_self]; exact ⟨hx, he⟩⟩
  suffices uIcc a (x 0) ⊆ P by exact fun _ ht => this ht
  refine oneWay ?_ b ?_
  · refine isClosed_iff_frequently.mpr fun t ht => ?_
    let l := 𝓝[P] t
    have : l.NeBot := frequently_mem_iff_neBot.mp ht
    have ev : ∀ᶠ s in l, s ∈ P := self_mem_nhdsWithin
    have hw : Walk g u x t :=
      (wel g u).lives_of_frequently_isCompact_graph (ev.mono fun _ h => h.1)
        (show Tendsto id l (𝓝 t) from nhdsWithin_le_nhds)
        (hK.image (txCLE 3).symm.continuous)
        (by rintro _ ⟨z, hz, rfl⟩; exact (hf _ hz).domain)
        (ev.mono fun s h => ⟨_, h.2.1, Prod.ext rfl (sp_tx s _)⟩).frequently
    have hc := hw.deriv.continuousAt.mono_left (show l ≤ _ from nhdsWithin_le_nhds)
    have ky := hK.isClosed.mem_of_tendsto hc (ev.mono fun _ h => h.2.1)
    exact ⟨hw, ky, tendsto_nhds_unique ((hf _ ky).cd.continuousAt.tendsto.comp hc)
      (tendsto_const_nhds.congr' (ev.mono fun _ h => h.2.2.symm))⟩
  · rintro s ⟨hs, hk, hv⟩ ht hn
    have f := hf _ hk
    have d := hs.deriv
    rw [← f.dir_eq (f.opt hv)] at d
    have hm := stay _ hk ht hn hv _ rfl d
    filter_upwards [hs.seal f hv (hm.mono fun _ H hz => (H hz rfl).1), hm] with z hz hm hz'
    exact ⟨(hz hz').1, (hm hz' rfl).2 (hz hz').2, (hz hz').2⟩

/-! ## Existing solutions -/

lemma Solution.opt (h : Solution g u x) : Optical g u x := h.optical_near.self_of_nhds
lemma Solution.core (h : Solution g u x) : Core g u x := (h.factor 0).toCore

lemma Solution.near (h : Solution g u x) : ∀ᶠ y in 𝓝 x, Solution g u y := by
  filter_upwards [h.core.near, h.optical_near.eventually_nhds]
    using fun _ c o => ⟨c.reg, c.cd, o⟩

lemma Walk.reach (w : Walk g u x a)
    (h : ∀ t ∈ uIcc a (x 0), Solution g u (track g u x t)) :
    Reach g u a x (track g u x) :=
  ⟨track_self .., h, fun _ _ => rfl, fun t ht => by
    rw [(h t ht).core.dir_eq (h t ht).opt]
    exact (w.sub ht).deriv⟩

lemma reach {g : Met} {u : V 4 → ℝ} {K : Set (V 4)} {x : V 4} {a : ℝ}
    (hK : IsCompact K) (hx : x ∈ K) (hs : ∀ y ∈ K, Solution g u y)
    (stay : ∀ y ∈ K, y 0 ∈ uIcc a (x 0) → y 0 ≠ a → u y = u x →
      ∀ c : ℝ → V 4, c (y 0) = y → HasDerivAt c (direction g u y) (y 0) →
      ∀ᶠ t in 𝓝 (y 0), t ∈ uIcc a (y 0) → c t 0 = t → u (c t) = u y → c t ∈ K) :
    ∃ γ, Reach g u a x γ ∧ ∀ t ∈ uIcc a (x 0), γ t ∈ K ∧ u (γ t) = u x := by
  have p := persist hK hx rfl (fun y hy => (hs y hy).factor _) (a := a)
    (fun y hy ht hn he c hc hd =>
      (stay y hy ht hn he c hc hd).mono fun _ h ht ht' =>
        ⟨mem_univ _, fun hu => h ht ht' (hu.trans he.symm)⟩)
  exact ⟨_, (p _ left_mem_uIcc).1.reach (fun t ht => hs _ (p t ht).2.1), fun t ht => (p t ht).2⟩

lemma Reach.track_eq (h : Reach g u a x c) :
    Walk g u x a ∧ ∀ t ∈ uIcc a (x 0), track g u x t = c t := by
  have sol : (walk g u).Sol (fun t => sp (c t)) (uIcc a (x 0)) := by
    intro t ht
    have core := (h.solution t ht).core
    refine ⟨by simpa only [h.time t ht] using! core.domain, ?_⟩
    apply HasDerivAt.hasDerivWithinAt
    dsimp only
    rw [show tx t (sp (c t)) = c t by simpa only [h.time t ht] using tx_sp (c t),
      ← core.dir_eq (h.solution t ht).opt]
    exact (h.deriv t ht).sp
  constructor
  · simpa only [Walk, h.here] using
      (wel g u).lives_of_sol isPreconnected_uIcc sol right_mem_uIcc left_mem_uIcc
  intro t ht
  have e := (wel g u).eq_of_sol isPreconnected_uIcc sol right_mem_uIcc ht
  rw [h.here] at e
  rw [track, e]
  simpa only [h.time t ht] using tx_sp (c t)

lemma reach_eventually {g : Met} {u : V 4 → ℝ} {a : ℝ} {x : V 4} {γ : ℝ → V 4}
    (h : Reach g u a x γ)
    {S Z : Set (V 4)} (hS : ∀ t ∈ uIcc a (x 0), S ∈ 𝓝 (γ t)) (hZ : Z ∈ 𝓝 (γ a)) :
    ∀ᶠ y in 𝓝 x, ∃ η, Reach g u a y η ∧ η a ∈ Z ∧ ∀ t ∈ uIcc a (y 0), η t ∈ S := by
  obtain ⟨w, e⟩ := h.track_eq
  rw [← e _ left_mem_uIcc] at hZ
  have p := w.near hZ (P := fun y => Solution g u y ∧ y ∈ S)
    (fun s hs => by rw [e s hs]; exact (h.solution s hs).near.and (hS s hs))
  exact p.mono fun _ ⟨w, z, h⟩ => ⟨_, w.reach fun s hs => (h s hs).1, z, fun s hs => (h s hs).2⟩

lemma grad_slice (d : DifferentiableAt ℝ u (tx a z)) :
    grad (u ∘ tx a) z = mom u (tx a z) :=
  funext fun i => pd_tx_right d i

lemma Reach.launch (h : Reach g u a x c) (e : u ∘ tx a =ᶠ[𝓝 (sp (c a))] A) :
    back g u a x = sp (c a) ∧ ContDiffAt ℝ 1 (back g u a) x ∧
    ContDiffAt ℝ 2 A (back g u a x) ∧ A (back g u a x) = u x ∧
    Lives g a (back g u a x, grad A (back g u a x)) (x 0) ∧
    ∀ t ∈ uIcc a (x 0), launch g a A (t, back g u a x) = c t := by
  have tr : Trail g u (fun _ => 0) (u x) univ (uIcc a (x 0)) c :=
    ⟨fun t ht => (h.solution t ht).factor _, h.time, fun t ht => by
      rw [← (h.solution t ht).core.dir_eq (h.solution t ht).opt]; exact h.deriv t ht⟩
  obtain ⟨b, cb⟩ := tr.back h.here rfl
  have ta : tx a (sp (c a)) = c a := by
    simpa only [h.time _ left_mem_uIcc] using tx_sp (c a)
  have d : ContDiffAt ℝ 2 u (tx a (sp (c a))) := ta.symm ▸ (h.solution _ left_mem_uIcc).cd
  have gp : grad A (sp (c a)) = (1:ℝ) • mom u (c a) := by
    calc
      _ = grad (u ∘ tx a) (sp (c a)) := funext fun i => e.symm.pd_eq
      _ = _ := by rw [grad_slice (d.differentiableAt (by decide)), ta, one_smul]
  have he := congrArg u h.here
  have f := tr.fires he left_mem_uIcc one_pos gp
  rw [b]
  refine ⟨rfl, cb, ContDiffAt.congr_of_eventuallyEq
    (d.comp _ (contDiffAt_const.tx contDiffAt_id)) e.symm, ?_,
    (f _ right_mem_uIcc).1, fun t ht => (f t ht).2.1⟩
  rw [← e.eq_of_nhds, Function.comp_apply, ta, tr.fixed he left_mem_uIcc]

lemma back_info {g : Met} {u : V 4 → ℝ} {a : ℝ} {x : V 4} {γ : ℝ → V 4} {A : V 3 → ℝ}
    (h : Reach g u a x γ) (he : u ∘ tx a =ᶠ[𝓝 (sp (γ a))] A) :
    back g u a x = sp (γ a) ∧ Foot g a A (back g u a) x ∧
    A ∘ back g u a =ᶠ[𝓝 x] u ∧
    ∀ t ∈ uIcc a (x 0), tx t (position g a A t (sp (γ a))) = γ t := by
  obtain ⟨b, cb, d, -, hl, f⟩ := h.launch he
  have hp : ∀ᶠ y in 𝓝 x, (A ∘ back g u a) y = u y ∧
      position g a A (y 0) (back g u a y) = sp y := by
    have hz := continuous_sp.continuousAt.eventually he.eventuallyEq_nhds
    filter_upwards [reach_eventually h (fun _ _ => univ_mem) hz] with y hy
    obtain ⟨η, h, e, -⟩ := hy
    obtain ⟨-, -, -, val, -, f⟩ := h.launch e
    exact ⟨val, by simpa [launch] using congrArg sp ((f _ right_mem_uIcc).trans h.here)⟩
  rw [b] at f
  exact ⟨b, foot_of_right hl d cb (hp.mono fun _ => And.right),
    hp.mono fun _ => And.left, f⟩

lemma at_guess (e : position g a A (x 0) (B x) = sp x) :
    foot g a A B x = B x := by
  unfold foot
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  simpa using (Classical.epsilon_spec
    (p := fun z => position g a A (x 0) z = sp x ∧
      ∀ w, position g a A (x 0) w = sp x → dist z (B x) ≤ dist w (B x))
    ⟨_, e, fun w _ => by simp⟩).2 _ e

lemma perturb {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {ι : Type} {l : Filter ι} {gi : ι → Met} {Ai : ι → V 3 → ℝ}
    {g : Met} {u : V 4 → ℝ} {a : ℝ} {x : V 4} {γ : ℝ → V 4} {A : V 3 → ℝ}
    (h : Reach g u a x γ) (he : u ∘ tx a =ᶠ[𝓝 (sp (γ a))] A)
    (hA : TendsCAt (k + 1) l Ai A (sp (γ a)))
    (hg : ∀ t ∈ uIcc a (x 0), TendsCAt (k + 1) l gi g (γ t))
    (hs : ∀ t ∈ uIcc a (x 0), ∀ᶠ p in l ×ˢ 𝓝 (γ t), Sliced (gi p.1 p.2)) :
    TendsFoot k l a gi Ai (fun i => foot (gi i) a (Ai i) (back g u a))
      (back g u a) u (sp (γ a)) x γ := by
  obtain ⟨b, f, ee, d⟩ := back_info h he
  have face : foot g a A (back g u a) =ᶠ[𝓝 x] back g u a := by
    have hz := continuous_sp.continuousAt.eventually he.eventuallyEq_nhds
    filter_upwards [reach_eventually h (fun _ _ => univ_mem) hz] with y hy
    obtain ⟨η, h, e, -⟩ := hy
    exact at_guess (back_info h e).2.1.eq
  have sh : Shot g a A (sp (γ a)) x := b ▸ f.toShot
  exact retarget (stable hk hk' sh b f.cd.continuousAt hA
    (fun t ht => d t ht ▸ hg t ht) (fun t ht => d t ht ▸ hs t ht))
    face ((face.fun_comp A).trans ee) d

/-! ## Uniqueness -/

lemma Core.localTracks (h : Core g u (tx a z)) {P : V 4 → Prop}
    (hp : ∀ᶠ y in 𝓝 (tx a z), P y) :
    ∀ᶠ x in 𝓝 (tx a z), Walk g u x a ∧ ∀ t ∈ uIcc a (x 0), P (track g u x t) := by
  have ew := h.walk.near (Z := univ) univ_mem (P := P) (by simpa [track, Evolution.flow_self] using hp)
  exact ew.mono fun _ e => ⟨e.1, e.2.2⟩

lemma trace {P : V 4 → Prop} (h : ∀ᶠ y in 𝓝 z, P (tx a y)) :
    ∀ᶠ x in 𝓝 (tx a z), x 0 = a → P x := by
  have hc : Tendsto sp (𝓝 (tx a z)) (𝓝 z) := by
    simpa using continuous_sp.tendsto (tx a z)
  filter_upwards [hc.eventually h] with x hx he
  rwa [← he, tx_sp] at hx

lemma compare {w : V 4 → ℝ} {I : Set ℝ}
    (hi : I.OrdConnected) (ha : a ∈ I)
    (hu : Core g u (tx a z)) (hw : Core g w (tx a z))
    (ho : ∀ᶠ y in 𝓝 (tx a z), y 0 ∈ I → Optical g u y)
    (hp : ∀ᶠ y in 𝓝 (tx a z), y 0 ∈ I → Optical g w y)
    (he : u ∘ tx a =ᶠ[𝓝 z] w ∘ tx a) :
    ∀ᶠ x in 𝓝 (tx a z), x 0 ∈ I →
      (a ≤ x 0 → u x ≤ w x) ∧ (x 0 ≤ a → w x ≤ u x) := by
  have ht := trace (P := fun x => u x = w x) he
  filter_upwards [hu.localTracks ((((hu.near.and hw.near).and ho).and hp).and ht)]
    with x hx hm
  let c := track g u x
  let f t := w (c t) - u (c t)
  have hd (t) (ht' : t ∈ uIcc a (x 0)) :
      DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t := by
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := hx.2 t ht'
    have dt := (hx.1.sub ht').deriv
    have d := ((h2.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dt).sub
      ((h1.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t dt)
    have ht := hi.uIcc_subset ha hm ht'
    change HasDerivAt f _ t at d
    refine ⟨d.differentiableAt, ?_⟩
    rw [d.deriv, h1.chain, ((optical_iff h1.reg.sliced).mp (h3 ht)).1, sub_zero, ← grad_dot]
    exact (Wav.mk (h4 ht).1 (h4 ht).2).mono h2.reg.sliced _ (tang_causal h1.reg.sliced h1.ne)
  have mo : MonotoneOn f (uIcc a (x 0)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht => (hd t (interior_subset ht)).2)
  have fa : f a = 0 := sub_eq_zero.mpr ((hx.2 _ left_mem_uIcc).2 rfl).symm
  have fx : f (x 0) = w x - u x := by simp [f, c]
  exact ⟨fun h => sub_nonneg.mp (fx ▸ fa ▸ mo left_mem_uIcc right_mem_uIcc h),
    fun h => sub_nonpos.mp (fx ▸ fa ▸ mo right_mem_uIcc left_mem_uIcc h)⟩

lemma same {w : V 4 → ℝ} {I : Set ℝ}
    (hi : I.OrdConnected) (ha : a ∈ I)
    (hu : Core g u (tx a z)) (hw : Core g w (tx a z))
    (ho : ∀ᶠ y in 𝓝 (tx a z), y 0 ∈ I → Optical g u y)
    (hp : ∀ᶠ y in 𝓝 (tx a z), y 0 ∈ I → Optical g w y)
    (he : u ∘ tx a =ᶠ[𝓝 z] w ∘ tx a) :
    ∀ᶠ x in 𝓝 (tx a z), x 0 ∈ I → u x = w x := by
  filter_upwards [compare hi ha hu hw ho hp he, compare hi ha hw hu hp ho he.symm]
    with x h h' hx
  rcases le_total a (x 0) with hle | hle
  · exact le_antisymm ((h hx).1 hle) ((h' hx).1 hle)
  · exact le_antisymm ((h' hx).2 hle) ((h hx).2 hle)

lemma unique {g : Met} {u v : V 4 → ℝ} {a : ℝ} {z : V 3}
    (hu : Solution g u (tx a z)) (hv : Solution g v (tx a z))
    (he : u ∘ tx a =ᶠ[𝓝 z] v ∘ tx a) :
    u =ᶠ[𝓝 (tx a z)] v := by
  exact (same ordConnected_univ (mem_univ _) hu.core hv.core
    (hu.optical_near.mono fun _ h _ => h) (hv.optical_near.mono fun _ h _ => h) he).mono
    fun _ h => h (mem_univ _)

lemma unique_transport {g : Met} {u : V 4 → ℝ} {a : ℝ} {z : V 3}
    (hu : Solution g u (tx a z))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b c : V 4 → E}
    (hb : ∀ᶠ y in 𝓝 (tx a z), DifferentiableAt ℝ b y ∧ fderiv ℝ b y (direction g u y) = 0)
    (hc : ∀ᶠ y in 𝓝 (tx a z), DifferentiableAt ℝ c y ∧ fderiv ℝ c y (direction g u y) = 0)
    (he : b ∘ tx a =ᶠ[𝓝 z] c ∘ tx a) :
    b =ᶠ[𝓝 (tx a z)] c := by
  filter_upwards [hu.core.localTracks (((hu.near.and hb).and hc).and
    (trace (P := fun x => b x = c x) he))] with x hx
  have e := ends (a := a) (t := x 0) (f := fun t => b (track g u x t) - c (track g u x t))
    (fun t ht => by
      obtain ⟨⟨⟨s, hb⟩, hc⟩, -⟩ := hx.2 t ht
      have d := (hx.1.sub ht).deriv
      rw [← s.core.dir_eq s.opt] at d
      have H := (hb.1.hasFDerivAt.comp_hasDerivAt t d).sub (hc.1.hasFDerivAt.comp_hasDerivAt t d)
      rw [hb.2, hc.2, sub_self] at H
      exact H)
  simpa [(hx.2 _ left_mem_uIcc).2 rfl, sub_eq_zero] using e.symm

/-! ## One-sided extension -/

lemma left_edge {f : V 4 → ℝ} (h : ContDiffAt ℝ 1 f x)
    (e : ∀ᶠ y in 𝓝 x, y 0 < x 0 → f y = 0) :
    ∀ᶠ y in 𝓝 x, y 0 ≤ x 0 → f y = 0 := by
  filter_upwards [h.eventually (by decide), e.eventually_nhds] with y hy he ht
  have ht' : Tendsto (fun t => tx t (sp y)) (𝓝[<] (y 0)) (𝓝 y) := by
    simpa using ((continuous_id.tx continuous_const).continuousAt
      (x := y 0) (f := fun t => tx t (sp y))).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hy.continuousAt.tendsto.comp ht') (tendsto_const_nhds.congr' ?_)
  filter_upwards [ht'.eventually he, self_mem_nhdsWithin] with t he (ht' : t < _)
    using (he (ht'.trans_le ht)).symm

lemma oriented {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {u : V 4 → ℝ} {x : V 4}
    (hg : ContDiffAt ℝ (k + 1) g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hu : ContDiffAt ℝ (k + 1) u x) (hne : grad u x ≠ 0)
    (ht : ((g x)⁻¹ *ᵥ grad u x) 0 ≤ 0)
    (ho : ∀ᶠ y in 𝓝 x, y 0 < x 0 → bil (g y)⁻¹ (grad u y) (grad u y) = 0) :
    ∃ v, ContDiffAt ℝ k v x ∧ ∀ᶠ y in 𝓝 x,
      bil (g y)⁻¹ (grad v y) (grad v y) = 0 ∧ (y 0 < x 0 → v y = u y) := by
  obtain ⟨a, z, rfl⟩ : ∃ a z, tx a z = x := ⟨_, _, tx_sp _⟩
  have s := hs.self_of_nhds
  have hk1 : 1 ≤ k := (by decide : (1 : ℕ∞ω) ≤ 2).trans hk
  have hi := (hg.matrix_inv s.det_ne).of_le (hk1.trans le_self_add)
  have d := (hu.grad le_rfl).of_le hk1
  have n := left_edge (hi.bil d d) ho
  have n₀ := n.self_of_nhds le_rfl
  have p := s.sp_ne_zero_of_null n₀ hne
  have neg := (wav_spec s p).neg
  rw [wav_eq, s.minCov_sp_of_null n₀ ht] at neg
  have e := (contDiffAt_pi.mp (hi.matrix_mulVec d) 0).continuousAt.eventually
    (gt_mem_nhds neg)
  have op : ∀ᶠ y in 𝓝 (tx a z), y 0 ∈ Iic a → Optical g u y :=
    (n.and e).mono fun y h hy => ⟨h.1 hy, h.2⟩
  let A := u ∘ tx a
  have c : Core g u (tx a z) := ⟨⟨hg.of_le (hk.trans le_self_add), hs⟩,
    hu.of_le (hk.trans le_self_add), p⟩
  have ha : ContDiffAt ℝ (k + 1) A z :=
    hu.comp _ (contDiffAt_const.tx contDiffAt_id)
  have ne : grad A z ≠ 0 :=
    (grad_slice (c.cd.differentiableAt (by decide))).trans_ne p
  obtain ⟨eq, cb, f⟩ := localFoot_germ hk1 hk' ha ne hg hs
  let w := A ∘ localFoot g a A
  have cw : ContDiffAt ℝ k w (tx a z) :=
    (show ContDiffAt ℝ k A _ from eq.symm ▸ ha.of_le le_self_add).comp _ cb
  have sw : Solution g w (tx a z) := ⟨c.reg, cw.of_le hk, f.mono fun _ h => h.optical⟩
  have tr : u ∘ tx a =ᶠ[𝓝 z] w ∘ tx a := by
    filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually f] with y hy
    change A y = A (localFoot g a A _)
    dsimp only [id] at hy
    rw [hy.trace rfl, sp_tx]
  have eqw := same ordConnected_Iic self_mem_Iic c sw.core op
    (sw.optical_near.mono fun _ h _ => h) tr
  exact ⟨w, cw, (sw.optical_near.and eqw).mono fun y h =>
    ⟨h.1.1, fun ht => (h.2 ht.le).symm⟩⟩

lemma gradMinus : grad (-u) x = - grad u x := funext fun _ => pd_neg

lemma flip : bil (g x)⁻¹ (grad (-u) x) (grad (-u) x) = bil (g x)⁻¹ (grad u x) (grad u x) := by
  rw [gradMinus, bil_neg_left, bil_neg_right, neg_neg]

lemma extend_optical {k : ℕ∞ω} (hk : 2 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {u : V 4 → ℝ} {x : V 4}
    (hg : ContDiffAt ℝ (k + 1) g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hu : ContDiffAt ℝ (k + 1) u x) (hne : grad u x ≠ 0)
    (ho : ∀ᶠ y in 𝓝 x, y 0 < x 0 → bil (g y)⁻¹ (grad u y) (grad u y) = 0) :
    ∃ v, ContDiffAt ℝ k v x ∧ ∀ᶠ y in 𝓝 x,
      bil (g y)⁻¹ (grad v y) (grad v y) = 0 ∧ (y 0 < x 0 → v y = u y) := by
  rcases le_total (((g x)⁻¹ *ᵥ grad u x) 0) 0 with ht | ht
  · exact oriented hk hk' hg hs hu hne ht ho
  obtain ⟨w, c, h⟩ := oriented hk hk' hg hs (u := -u) hu.neg
    (by rwa [gradMinus, neg_ne_zero]) (by simpa [gradMinus, Matrix.mulVec_neg] using ht)
    (ho.mono fun _ hy ht => flip.trans (hy ht))
  exact ⟨-w, c.neg, h.mono fun y hy =>
    ⟨flip.trans hy.1, fun ht => neg_eq_iff_eq_neg.mpr (hy.2 ht)⟩⟩

/-! ## Surface propagation

We also solve with just a single existing null level `F = 0`.
Its defect is locally divisible by F. This puts us in the
`Factor` situation: on this level we still follow bicharacteristics,
though for momentum we have to use an integrating factor.

There is still no focal point. Indeed on `F = 0` we get a local right
inverse to position, taking values in `A = 0` on the slice.
This implies injectivity in tangent directions by equal dimensions;
contact then does the rest (`tangent` above).
-/

lemma tangent_linear {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (M N : E →ₗ[ℝ] ℝ) (P Q : E →ₗ[ℝ] E)
    (hm : M ≠ 0) (hn : N ≠ 0)
    (hr : ∀ w, M w = 0 → P (Q w) = w)
    (hq : ∀ w, M w = 0 → N (Q w) = 0)
    (v : E) (hv : N v = 0) (hp : P v = 0) : v = 0 := by
  have hd : Module.finrank ℝ M.ker = Module.finrank ℝ N.ker := by
    have dm := M.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hm)] at dm
    have dn := N.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hn)] at dn
    exact Nat.add_left_cancel (dm.trans dn.symm)
  let R : M.ker →ₗ[ℝ] N.ker := Q.restrict hq
  have hi : Function.Injective R := by
    rintro ⟨w, hw⟩ ⟨z, hz⟩ h
    exact Subtype.ext ((hr w hw).symm.trans ((congrArg (P ∘ Subtype.val) h).trans (hr z hz)))
  obtain ⟨⟨w, hw⟩, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi ⟨v, hv⟩
  obtain rfl : Q w = v := congrArg Subtype.val e
  rw [hr w hw] at hp
  rw [hp, map_zero]

lemma df_ne {n : ℕ} {f : V n → ℝ} {x : V n}
    (h : grad f x ≠ 0) : fderiv ℝ f x ≠ 0 := by
  intro e
  exact h (funext fun i => by simp [grad, pd, e])

variable {F : V 4 → ℝ}

lemma Core.full (h : Core g F x) : fderiv ℝ F x ≠ 0 :=
  df_ne (fun e => h.ne (by rw [mom, e, sp_zero]))

lemma Core.slice (h : Core g F (tx a z)) : fderiv ℝ (F ∘ tx a) z ≠ 0 :=
  df_ne ((grad_slice (h.cd.differentiableAt (by decide))).trans_ne h.ne)

lemma ker_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : Core g F (tx t z)) (hz : F (tx t z) = 0)
    (hx : tx t z ∈ W) (hw : Division.Corner 1 F W (tx t z))
    (B : V 4 → E) (cb : ContDiffAt ℝ 1 B (tx t z))
    (hb : ∀ᶠ y in 𝓝 (tx t z), y ∈ W → F y = 0 → B y = 0)
    (w : V 3) (hv : fderiv ℝ (F ∘ tx t) z w = 0) :
    fderiv ℝ (B ∘ tx t) z w = 0 := by
  have ht : ContDiffAt ℝ 1 (tx t) z := contDiffAt_const.tx contDiffAt_id
  rw [fderiv_comp _ (h.cd.differentiableAt (by decide)) ht.differentiableAt_one,
    ContinuousLinearMap.comp_apply] at hv
  rw [fderiv_comp _ cb.differentiableAt_one ht.differentiableAt_one,
    ContinuousLinearMap.comp_apply, hw.fderiv_eq hx (h.cd.of_le (by decide))
      hz h.full cb hb, hv, zero_smul]

lemma shot_surface {b : V 4 → V 3} (h : Core g F x) (hz : F x = 0)
    (ca : ContDiffAt ℝ 2 A (b x)) (na : grad A (b x) ≠ 0)
    (cb : ContDiffAt ℝ 1 b x)
    (hl : Lives g a (b x, grad A (b x)) (x 0))
    (hx : x ∈ W) (hw : Division.Corner 1 F W x)
    (hr : ∀ᶠ y in 𝓝 x, y ∈ W → F y = 0 →
      position g a A (y 0) (b y) = sp y ∧ A (b y) = 0) :
    Shot g a A (b x) x := by
  obtain ⟨t, z, rfl⟩ : ∃ t z, tx t z = x := ⟨_, _, tx_sp _⟩
  have ht : ContDiffAt ℝ 1 (tx t) z := contDiffAt_const.tx contDiffAt_id
  let p := position g a A t
  let q := b ∘ tx t
  have dq := (cb.comp z ht).differentiableAt_one
  have dp : DifferentiableAt ℝ p (q z) :=
    (cdpos hl ca).differentiableAt_one.comp (q z)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  refine tangent ca hl (hr.self_of_nhds hx hz).1 (tangent_linear
    (fderiv ℝ (F ∘ tx t) z).toLinearMap (fderiv ℝ A (q z)).toLinearMap
    (fderiv ℝ p (q z)).toLinearMap (fderiv ℝ q z).toLinearMap
    (fun e => h.slice (by have e' := DFunLike.congr_fun e; exact ContinuousLinearMap.ext e'))
    (fun e => df_ne na (by have e' := DFunLike.congr_fun e; exact ContinuousLinearMap.ext e')) ?_ ?_)
  · intro w hv
    let B := fun y => position g a A (y 0) (b y) - sp y
    have hc := ker_slice h hz hx hw B
      (((cdpos hl ca).comp (tx t z) (f := fun y => (y 0, b y))
        ((contDiffAt_apply ..).prodMk cb)).sub contDiffAt_id.sp)
      (hr.mono fun _ hr hy e => sub_eq_zero.mpr (hr hy e).1) w hv
    rw [show B ∘ tx t = p ∘ q - id by ext y; simp [B, p, q],
      fderiv_sub (dp.comp z dq) differentiableAt_id, fderiv_comp _ dp dq, fderiv_id,
      _root_.sub_apply] at hc
    exact sub_eq_zero.mp hc
  · intro w hv
    have hc := ker_slice h hz hx hw (A ∘ b) ((ca.of_le (by decide)).comp _ cb)
      (hr.mono fun _ hr hy e => (hr hy e).2) w hv
    change fderiv ℝ (A ∘ q) z w = 0 at hc
    rw [fderiv_comp z (f := q) (ca.differentiableAt (by decide)) dq] at hc
    exact hc

structure Seed (F : V 4 → ℝ) (a : ℝ) (A : V 3 → ℝ) (z : V 3) : Prop where
  cd : ContDiffAt ℝ 2 A z
  ne : grad A z ≠ 0
  sign : ∀ᶠ y in 𝓝 z, ∃ c : ℝ, 0 < c ∧ A y = c * F (tx a y)

lemma Seed.near (h : Seed F a A z) : ∀ᶠ y in 𝓝 z, Seed F a A y := by
  filter_upwards [h.cd.eventually (by decide),
    (h.cd.grad (k := 1) le_rfl).continuousAt.eventually_ne h.ne,
    h.sign.eventually_nhds] using fun _ => Seed.mk

lemma Seed.fire (h : Seed F a A z) (hc : Core g F (tx a z)) (he : F (tx a z) = 0) :
    A z = 0 ∧ ∃ r : ℝ, 0 < r ∧ grad A z = r • mom F (tx a z) := by
  have hz : ∀ᶠ y in 𝓝 z, (F ∘ tx a) y = 0 → A y = 0 :=
    h.sign.mono fun y hy ey => by
      obtain ⟨c, -, e⟩ := hy
      exact e.trans ((congrArg (c * ·) ey).trans (mul_zero _))
  have fc := hc.cd.of_le (show 1 ≤ _ by decide)
  have cd : ContDiffAt ℝ 1 (F ∘ tx a) z := fc.comp _ (contDiffAt_const.tx contDiffAt_id)
  have ac := h.cd.of_le (show 1 ≤ _ by decide)
  refine ⟨hz.self_of_nhds he, _, Division.quot_pos cd ac hc.slice (df_ne h.ne) he h.sign, ?_⟩
  rw [← grad_slice fc.differentiableAt_one]
  have e := DFunLike.congr_fun
    (Division.fderiv_eq_quot_smul cd he hc.slice ac.differentiableAt_one hz)
  exact funext fun i => e _

def anchor (g : Met) (F : V 4 → ℝ) (x : V 4) (a : ℝ) := sp (track g F x a)

@[simp] lemma anchored : tx a (anchor g F x a) = track g F x a :=
  tx_sp (track g F x a)

/-- For W = univ these are open conditions; starting point need not be on the zero set. -/
structure SurfaceRun (g : Met) (F κ : V 4 → ℝ) (W : Set (V 4))
    (a : ℝ) (A : V 3 → ℝ) (x : V 4) :
    Prop where
  walks : Walk g F x a
  fact : ∀ t ∈ uIcc a (x 0), Factor g F κ 0 W (track g F x t)
  seed : Seed F a A (anchor g F x a)

lemma SurfaceRun.near (h : SurfaceRun g F κ univ a A x) :
    ∀ᶠ y in 𝓝 x, SurfaceRun g F κ univ a A y :=
  (h.walks.near (Z := {z | Seed F a A (sp z)}) (continuous_sp.continuousAt h.seed.near)
   (fun t ht => (h.fact t ht).near.mono fun _ h => h (mem_univ _))).mono fun _ hy =>
    ⟨hy.1, hy.2.2, hy.2.1⟩

structure Return (g : Met) (F : V 4 → ℝ) (a : ℝ) (A : V 3 → ℝ) (x : V 4) : Prop where
  eq : back g F a x = anchor g F x a
  cd : ContDiffAt ℝ 1 (back g F a) x
  lives : Lives g a (back g F a x, grad A (back g F a x)) (x 0)
  zero : A (back g F a x) = 0
  path : ∀ t ∈ uIcc a (x 0), tx t (position g a A t (back g F a x)) = track g F x t

lemma SurfaceRun.ret (h : SurfaceRun g F κ W a A x) (he : F x = 0) : Return g F a A x := by
  have tr : Trail g F κ 0 W (uIcc a (x 0)) (track g F x) :=
    ⟨h.fact, fun _ _ => rfl, fun _ ht => (h.walks.sub ht).deriv⟩
  obtain ⟨e, d⟩ := tr.back (track_self ..) he
  have eh : F (track g F x (x 0)) = 0 := by rwa [track_self]
  obtain ⟨z, r, hr, er⟩ := h.seed.fire
    (g := g) (by rw [anchored]; exact (h.fact _ left_mem_uIcc).toCore)
    (by rw [anchored]; exact tr.fixed eh left_mem_uIcc)
  rw [anchored] at er
  have f := tr.fires eh left_mem_uIcc hr er
  exact ⟨e, d, by rw [e]; exact (f _ right_mem_uIcc).1, by rw [e]; exact z,
    fun t ht => by rw [e]; exact (f t ht).2.1⟩

lemma Return.pos (r : Return g F a A x) :
    position g a A (x 0) (back g F a x) = sp x := by
  simpa using congrArg sp (r.path _ right_mem_uIcc)

lemma μ_pos (hc : Core g F x) (he : F x = 0) (o : Optical g F x)
    (hu : Solution g u x)
    (hx : x ∈ W) (hw : Division.Corner 1 F W x)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ W → F y = 0 → u y = 0) :
    0 < Division.quot F u x ∧ grad u x = Division.quot F u x • grad F x := by
  have grad_eq : grad u x = Division.quot F u x • grad F x := by
    have e := hw.fderiv_eq hx (hc.cd.of_le (by decide)) he hc.full
      (hu.cd.of_le (by decide)) hz
    exact funext fun i => (e _).trans (mul_comm ..)
  have n := hu.opt.2
  rw [grad_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at n
  exact ⟨pos_of_mul_neg_left n o.2.le, grad_eq⟩

def damping (g : Met) (F : V 4 → ℝ) := Division.quot F (defect g F)

lemma has_factor
    (hg : Regular g x) (hc : ContDiffAt ℝ 3 F x) (he : F x = 0)
    (hx : x ∈ W) (hw : Division.Corner 2 F W x)
    (ho : ∀ᶠ y in 𝓝 x, y ∈ W → F y = 0 → Optical g F y) :
    Factor g F (damping g F) 0 W x := by
  have e := ((optical_iff hg.sliced).mp (ho.self_of_nhds hx he))
  have c : Core g F x := ⟨hg, hc.of_le (by decide), e.2⟩
  have d : ContDiffAt ℝ 2 (defect g F) x :=
    (contDiffAt_pi.mp (hc.grad le_rfl) 0).add ((cd_ham hg.sliced e.2).comp x
      (f := fun y => (g y, sp (grad F y))) (hg.cd.prodMk (hc.grad le_rfl).sp))
  have hd : ∀ᶠ y in 𝓝 x, y ∈ W → F y = 0 → defect g F y = 0 :=
    (ho.and hg.sliced_near).mono fun _ h hy e => ((optical_iff h.2).mp (h.1 hy e)).1
  obtain ⟨cd, eq⟩ := hw.divide (k := 1) (by decide) hx c.cd he c.full d hd
  refine ⟨c, hx, cd, ?_⟩
  filter_upwards [hd, eq] with y h e hy
  rw [sub_zero]
  exact ⟨(Division.smul_quot (h hy)).symm, e hy⟩

/-- Solving around a compact part K of a null surface F=0. Near K the null condition
is imposed in W. Either W is everything, or we take K to be locally *all* of the
surface in W and allow W to have a transverse boundary (see `Division.Corner`). -/
public theorem surface_corner {k : ℕ∞ω} (hk : 1 ≤ k) (hk' : k ≤ ∞)
    {g : Met} {F : V 4 → ℝ} {a : ℝ} {K : Set (V 4)} {A : V 3 → ℝ}
    (hK : IsCompact K) (h0 : ∀ x ∈ K, F x = 0)
    (hg : ∀ x ∈ K, ContDiffAt ℝ (k + 2) g x)
    (hs : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hc : ∀ x ∈ K, ContDiffAt ℝ (k + 2) F x)
    (hW : K ⊆ W) (corner : ∀ x ∈ K, Division.Corner (k + 1) F W x)
    (all : W = univ ∨ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ W → F y = 0 → y ∈ K)
    (ho : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ W → F y = 0 → Optical g F y)
    (stay : ∀ y ∈ K, y 0 ≠ a →
      ∀ c : ℝ → V 4, c (y 0) = y → HasDerivAt c (direction g F y) (y 0) →
      ∀ᶠ t in 𝓝 (y 0), t ∈ uIcc a (y 0) → c t 0 = t →
        c t ∈ W ∧ (F (c t) = 0 → c t ∈ K))
    (slice : ∀ z, tx a z ∈ K → ContDiffAt ℝ (k + 2) A z ∧ grad A z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, ∃ c : ℝ, 0 < c ∧ A y = c * F (tx a y)) :
    ∃ u μ : V 4 → ℝ, (∀ x ∈ K, Solution g u x ∧ ContDiffAt ℝ (k + 1) u x ∧
        ContDiffWithinAt ℝ k μ W x ∧ (0 < μ x ∧ grad u x = μ x • grad F x) ∧
        u =ᶠ[𝓝[W] x] μ * F) ∧
      ∀ z, tx a z ∈ K → u ∘ tx a =ᶠ[𝓝 z] A := by
  let B := foot g a A (back g F a)
  let w := A ∘ B
  let μ := Division.quot F w
  have hk3 : 3 ≤ k + 2 := add_le_add_left hk 2
  have hk2 : 2 ≤ k + 2 := (by decide : (2 : ℕ∞ω) ≤ 3).trans hk3
  have hf x (hx : x ∈ K) := has_factor
    ⟨(hg x hx).of_le hk2, hs x hx⟩ ((hc x hx).of_le hk3) (h0 x hx) (hW hx)
    ((corner x hx).of_le (add_le_add_left hk 1)) (ho x hx)
  have persists x (hx : x ∈ K) := persist (a := a) hK hx (h0 x hx) hf
    (fun y hy _ hn _ => stay y hy hn)
  have seed x (hx : x ∈ K) := slice (anchor g F x a) (by
    rw [anchored]; exact (persists x hx _ left_mem_uIcc).2.1)
  have run x (hx : x ∈ K) : SurfaceRun g F (damping g F) W a A x :=
    ⟨(persists x hx _ left_mem_uIcc).1, fun t ht => hf _ (persists x hx t ht).2.1,
      (seed x hx).1.of_le hk2, (seed x hx).2.1, (seed x hx).2.2⟩
  have point x (hx : x ∈ K) : (∀ᶠ y in 𝓝 x, Foot g a A B y) ∧
      Solution g w x ∧ ContDiffAt ℝ (k + 1) w x ∧
      ContDiffWithinAt ℝ k μ W x ∧ (0 < μ x ∧ grad w x = μ x • grad F x) ∧
      w =ᶠ[𝓝[W] x] μ * F := by
    have ex := h0 x hx
    have hxw := hW hx
    have hw := (corner x hx).of_le (hk.trans le_self_add)
    have p := persists x hx
    obtain ⟨ca, ne, -⟩ := seed x hx
    have r := (run x hx).ret ex
    have near : ∀ᶠ y in 𝓝 x, y ∈ W → F y = 0 → Return g F a A y := by
      rcases all with rfl | loc
      · exact (run x hx).near.mono fun _ s _ e => s.ret e
      · exact (loc x hx).mono fun _ h hy e => (run _ (h hy e)).ret e
    rw [← r.eq] at ca ne
    have c := (hf x hx).toCore
    have sh := shot_surface c ex (ca.of_le hk2) ne r.cd r.lives hxw hw
      (near.mono fun _ h hy e => ⟨(h hy e).pos, (h hy e).zero⟩)
    rw [show k + 2 = k + 1+1 by rw [add_assoc]; rfl] at ca hg
    obtain ⟨eq, cb, f⟩ := solve (hk.trans le_self_add) (by simpa using add_le_add_left hk' 1)
      sh rfl r.cd.continuousAt ca (fun t ht => by rw [r.path _ ht]; exact hg _ (p t ht).2.1)
    rw [← eq] at ca
    have cw : ContDiffAt ℝ (k + 1) w x := (ca.of_le le_self_add).comp _ cb
    have s : Solution g w x :=
      ⟨c.reg, cw.of_le (add_le_add_left hk 1), f.mono fun _ h => h.optical⟩
    have zero : ∀ᶠ y in 𝓝 x, y ∈ W → F y = 0 → w y = 0 :=
      near.mono fun _ h hy e =>
        (congrArg A (at_guess (h hy e).pos)).trans (h hy e).zero
    exact ⟨f, s, cw, ((corner x hx).divide hk' hxw
      ((hc x hx).of_le (add_le_add_right (by decide) k)) ex c.full cw zero).1,
      μ_pos c ex ((ho _ hx).self_of_nhds hxw ex) s hxw hw zero,
      eventually_nhdsWithin_iff.mpr
        (zero.mono fun _ h hy => (Division.quot_mul (h hy)).symm)⟩
  refine ⟨w, μ, fun x hx => (point x hx).2, fun z hz => ?_⟩
  exact ((continuous_const.tx continuous_id).continuousAt.eventually
    (point _ hz).1).mono fun _ h =>
      congrArg A ((h.trace rfl).trans (sp_tx _ _))

public theorem provider : API where
  shot_of_tangent := tangent
  solve := solve
  localFoot_germ := localFoot_germ
  cd := cd
  stable := stable
  localFoot_param := localFoot_param
  localFoot_tends := localFoot_tends
  back_info := back_info
  perturb := perturb
  reach := reach
  unique := unique
  unique_transport := unique_transport
  extend_optical := extend_optical
  reach_eventually := reach_eventually
  surface hk hk' _ _ _ _ _ hK h0 hg hs hc ho stay slice := by
    obtain ⟨u, μ, h, e⟩ :=
      surface_corner hk hk' hK h0 hg hs hc (subset_univ _)
        (fun _ _ => Or.inl univ_mem) (.inl rfl)
        (fun x hx => (ho x hx).mono fun _ h _ => h)
        (fun y hy hn c e d => (stay y hy hn c e d).mono fun _ h ht et =>
          ⟨mem_univ _, h ht et⟩)
        slice
    simp only [contDiffWithinAt_univ, nhdsWithin_univ] at h
    refine ⟨u, μ, fun x hx => ?_, e⟩
    obtain ⟨a, b, c, ⟨d, -⟩, m⟩ := h x hx
    exact ⟨a, b, c, d, m⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Eikonal.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal
