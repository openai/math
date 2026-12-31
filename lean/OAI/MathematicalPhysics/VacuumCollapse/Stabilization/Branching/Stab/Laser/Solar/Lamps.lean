module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Far
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Axis
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar

open scoped Names

open_stabilization_methods

/-!
# Local estimates from profiles

Building blocks for the patch hypotheses, at points of three types:

* at a focusing event, the focus theorem yields burst bounds in a
normal tube (we extract the normal tube from the chart);
* away from such events, phase profiles give smallness through one
derivative; off the spine they also give second-derivative bounds;
* turning parametrices into models, and checking remaining low order
bounds for phase-shift parametrices.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow

section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open SmoothBranching.Ultra Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Ha _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

/-! ## Normal tube around the focus -/

open SmoothBranching.Stab.Laser.Focus

private lemma normal_col (A J K : Mat 4 4) (τ c : ℝ)
    (hj : K * J = 1) (ht : J 0 = tx τ 0)
    (ha : K * A * Kᵀ = c • eta 4) (h0 : A 0 0 = -1)
    (i : Fin 4) :
    J i 0 = τ * (-A 0 i) := by
  have hk : J * K = 1 := mul_eq_one_comm.mp hj
  have he : A = c • (J * eta 4 * Jᵀ) := calc
    A = J * (K * A * Kᵀ) * Jᵀ := by
      rw [mul_assoc, mul_assoc (K * A), ← Matrix.transpose_mul, hk,
        Matrix.transpose_one, mul_one, ← mul_assoc, hk, one_mul]
    _ = _ := by rw [ha, mul_smul_comm, smul_mul_assoc]
  have h (k : Fin 4) : A 0 k = c * -τ * J k 0 := by
    rw [he, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [eta, ht, ← mul_assoc]
  have t0 : J 0 0 = τ := by simp [ht]
  rw [h, t0] at h0
  rw [h]
  linear_combination J i 0 * h0

private lemma axis_of_param (a : V 4 → Mat 4 4) (b : ℝ → V 4) (h : ContDiffAt ℝ ∞ b 0)
    (h' : ∀ᶠ t in 𝓝 0, ∃ τ : ℝ, 0 < τ ∧
      HasDerivAt b (tx τ (fun i => τ * (-a (b t) 0 i.succ))) t) :
    ∃ z, ShockData.Normal a (b 0) z ∧ ∀ᶠ t in 𝓝 0, z (b t 0) = sp (b t) := by
  let s t := b t 0
  have ds : ContDiffAt ℝ ∞ s 0 := contDiffAt_pi.mp h 0
  obtain ⟨τ, p, d⟩ := h'.self_of_nhds
  have d₀ : HasDerivAt s τ 0 := by simpa using hasDerivAt_pi.mp d 0
  have df := d₀.hasFDerivAt_equiv p.ne'
  let it := ds.localInverse df (by decide)
  have i := ds.hasStrictFDerivAt' df (by decide)
  have left : ∀ᶠ t in 𝓝 0, it (s t) = t := i.eventually_left_inverse
  have right : s ∘ it =ᶠ[𝓝 (s 0)] id := i.eventually_right_inverse
  have hn : ContDiffAt ℝ ∞ it (s 0) := ds.to_localInverse df (by decide)
  have hn' : ContDiffAt ℝ 1 it (s 0) := hn.of_le (by decide)
  have he := left.self_of_nhds
  have cont : Tendsto it (𝓝 (s 0)) (𝓝 0) := by simpa only [he] using hn.continuousAt.tendsto
  let z (t : ℝ) := sp (b (it t))
  have hz : ∀ᶠ t in 𝓝 0, z (s t) = sp (b t) := left.mono fun _ e => by unfold z; rw [e]
  refine ⟨z, ⟨hz.self_of_nhds, ?_, ?_⟩, hz⟩
  · exact (show ContDiffAt ℝ ∞ (b ∘ it) (s 0) from
      ContDiffAt.comp _ (by rwa [he]) hn).sp
  · change ∀ᶠ t in 𝓝 (s 0), _
    filter_upwards [hn'.eventually (by decide), cont.eventually h', right.eventually_nhds]
      with t hn'' hn₁ right
    obtain ⟨μ, -, b'⟩ := hn₁
    have e : tx t (z t) = b (it t) := by
      have r : b (it t) 0 = t := right.self_of_nhds
      simpa only [r] using tx_sp (b (it t))
    have d' := hasDerivAt_pi.mp (b'.scomp t (hn''.differentiableAt (by decide)).hasDerivAt)
    have u : HasDerivAt (s ∘ it) (deriv it t * μ) t := by simpa using! d' 0
    have m : deriv it t * μ = 1 :=
      u.unique ((hasDerivAt_id t).congr_of_eventuallyEq right)
    refine hasDerivAt_pi.mpr fun j => ?_
    rw [e]
    simpa only [Pi.smul_apply, tx_succ, smul_eq_mul, ← mul_assoc, m, one_mul] using! d' j.succ
private def vertical (t : ℝ) : V 4 := tx t 0

private lemma vertical_tends : Tendsto vertical (𝓝 0) (𝓝 0) := by
  have h : Continuous vertical := continuous_id.tx continuous_const
  simpa [vertical] using h.tendsto 0

section

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
  {C : Context P I} {a : V 4 → Mat 4 4}

theorem axis (H : C.OK) (ha : ∀ᶠ x in 𝓝 C.node, C.F.a (C.base x) = a x ∧ a x 0 0 = -1) :
    ∃ z, ShockData.Normal a C.node z ∧
      ∀ x : Hy (V 4), Near (𝓝 C.node) x → ‖sp x - z (x 0)‖ ≲ C.radE x := by
  let b (t : ℝ) := C.χ (vertical t)
  have h0 := H.local_chart.self_of_nhds.1
  have e0 : b 0 = C.node := congrArg _ tx_zero_zero
  have hb : ContDiffAt ℝ ∞ b 0 :=
    ContDiffAt.comp _ (by simpa [vertical]) (contDiffAt_id.tx contDiffAt_const)
  have hb' : Tendsto b (𝓝 0) (𝓝 C.node) :=
    h0.continuousAt.tendsto.comp vertical_tends
  obtain ⟨z, zn, zb⟩ := axis_of_param a b hb (by
    filter_upwards [H.time, H.axis,
        hb'.eventually H.euler_chart, hb'.eventually ha,
        vertical_tends.eventually H.local_chart.eventually_nhds] with t ht hc he ha hl
    obtain ⟨τ, p, ht⟩ := ht
    obtain ⟨c, -, hc⟩ := hc
    change _ * C.F.a (C.base (b t)) * _ = _ at hc
    rw [ha.1] at hc
    have d := hl.self_of_nhds.1.differentiableAt (by decide)
    have kj : jacmat C.κ (b t) * jacmat C.χ (vertical t) = 1 := calc
      _ = jacmat (C.κ ∘ C.χ) (vertical t) :=
        (jacmat_comp (he.1.differentiableAt (by decide)) d).symm
      _ = jacmat id (vertical t) := Filter.EventuallyEq.jacmat_eq (hl.mono fun _ h => h.2)
      _ = 1 := jacmat_id
    have ip := normal_col _ _ _ _ _ kj ht hc ha.2
    have dt := hasDerivAt_tx_left d
    refine ⟨τ, p, ?_⟩
    have : pd 0 C.χ (tx t 0) = tx τ (fun i => τ * -a (b t) 0 i.succ) :=
      funext (Fin.cases (by
        simpa [jacmat_apply, ha.2] using! ip 0) (fun _ => ip _))
    rwa [this] at dt)
  rw [e0] at zn
  let d (x : V 4) := sp (C.χ x) - z (C.χ x 0)
  have hd : ContDiffAt ℝ ∞ d 0 :=
    h0.sp.sub (ContDiffAt.fun_comp _ zn.smooth (contDiffAt_pi.mp h0 0))
  obtain ⟨K, s, hs, h⟩ := (hd.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
  have hc : Tendsto C.κ (𝓝 C.node) (𝓝 0) := by
    rw [← H.local_chart.self_of_nhds.2]
    exact H.euler_chart.self_of_nhds.1.continuousAt.tendsto
  refine ⟨z, zn, fun x hx => ?_⟩
  have hκ := hx.map hc
  have t := hκ.map ((continuous_apply 0).tendsto _)
  have u := t.map vertical_tends
  have e : Ev (‖sp x - z (x 0)‖ ≤ (K : ℝ) * C.radE x) := by
    filter_upwards [hx.mem H.euler_chart, hκ.mem hs, u.mem hs, t.mem zb] with _ he hx hy hz
    have hz' : d (vertical (C.κ x 0)) = 0 := sub_eq_zero.mpr hz.symm
    have hl := h.norm_sub_le hx hy
    rw [hz', sub_zero] at hl
    simp only [d, he.2] at hl
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    exact le_aux (C.κ x)
  ugrow [e]
where
  le_aux (x : V 4) : ‖x - vertical (x 0)‖ ≤ radius x := by
    conv_lhs => enter [1, 1]; rw [← tx_sp x]
    rw [vertical, ← tx_sub, norm_tx, sub_self, norm_zero, sub_zero, max_eq_right (norm_nonneg _)]
    exact norm_le_rad _

end

variable {W : Scale} {u₀ : SkyField} {u : Hy SkyField} {p : V 4}

theorem burst_focus [Focus.Theory]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {C : Context P SymIx} {y : Hy (V 4 → P)}
    (H : C.OK) (he : C.baseU = u₀.uncurry)
    (ha : ∀ᶠ x in 𝓝 C.node, C.F.a (C.base x) = Reduced.psym (u₀.uncurry x) ∧
      Reduced.psym (u₀.uncurry x) 0 0 = -1)
    (hp : Packet W C y u.uncurry) :
    Burst W C.node univ u₀ u := by
  obtain ⟨z, hz, r⟩ := axis (a := fun x => Reduced.psym (u₀.uncurry x)) H ha
  refine ⟨z, hz, fun x hx _ => ?_⟩
  have h := (Focus.Theory.bounds H hp hx).2
  rw [he] at h
  constructor
  · ugrow [h.value, W.a_sub]
  · have hr : ShockData.r W.K z x ≲ W.K⁻¹ + C.radE x := by
      have hx₀ : Ev (0 ≤ C.radE x) := .of_forall (rad_nonneg _)
      unfold ShockData.r
      ugrow [r x hx, W.K_pos, hx₀]
    ugrow [hr, h.diff, W.a_sub]

/-! ## Small first jets in regular profiles -/

open SmoothBranching.Stab.Laser.Next Far GlobalK

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {A : Hy ℝ} {x : Hy (V 4)}

theorem norm_j1 {k : ℕ} {f : V 4 → E} {z : V 4} (h : ContDiffAt ℝ k f z) (hk : 1 ≤ k) :
    ‖j1 f z‖ ≤ jnorm k f z := by
  rw [Prod.norm_def]
  exact max_le (norm_le_jnorm k f z)
    ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i =>
      norm_pds_le_jnorm (l := [i]) h hk)

theorem norm_j2 {k : ℕ} {f : V 4 → E} {z : V 4} (h : ContDiffAt ℝ k f z) (hk : 2 ≤ k) :
    ‖j2 f z‖ ≤ jnorm k f z := by
  rw [Prod.norm_def]
  exact max_le (norm_j1 h (by omega))
    ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun j =>
        norm_pds_le_jnorm (l := [i, j]) h hk)

variable {f g : Hy (V 4 → E)}

theorem thin_j1 (gcd : Ev (ContDiffAt ℝ 1 g x)) (h : JetAt b 1 A (f - g) x) (ha : A ≺[b] 1) :
    Thin b (j1 f x) (j1 g x) := by
  have i : Ev (‖j1 f x - j1 g x‖ ≤ jnorm 1 (f - g) x) := by
    filter_upwards [h.cd, gcd] with _ cd gcd
    have fcd : ContDiffAt ℝ 1 f x := by simpa using cd.add gcd
    rw [← j1_sub (fcd.differentiableAt (by decide)) (gcd.differentiableAt (by decide))]
    exact norm_j1 cd le_rfl
  unfold Thin
  ugrow [i, h.bound, ha]

theorem thin_j2 (gcd : Ev (ContDiffAt ℝ 2 g x)) (h : JetAt b 2 A (f - g) x) (ha : A ≺[b] 1) :
    Thin b (j2 f x) (j2 g x) := by
  have i : Ev (‖j2 f x - j2 g x‖ ≤ jnorm 2 (f - g) x) := by
    filter_upwards [h.cd, gcd] with _ cd gcd
    have fcd : ContDiffAt ℝ 2 f x := by simpa using cd.add gcd
    rw [← j2_sub fcd gcd]
    exact norm_j2 cd le_rfl
  unfold Thin
  ugrow [i, h.bound, ha]
end

private lemma comp_one {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (E → F)} {g : Hy (F → G)} {x : Hy E}
    (hf : JetAt W.sub 1 W.K f x) (hg : JetAt W.sub 1 W.a g (f x)) :
    JetAt W.sub 1 (W.K * W.a) (g ∘ f) x where
  cd := (hf.cd.and hg.cd).mono fun ⟨h, h'⟩ => h'.comp _ h
  bound := by
    have i : Ev (|jnorm 1 (g ∘ f) x| ≤ jnorm 1 g (f x) * (1 + jnorm 1 f x)) := by
      filter_upwards [hf.cd, hg.cd] with _ h h'
      rw [abs_of_nonneg (jnorm_nonneg ..)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (show max 1 (jnorm 1 f x) ≤ _ from
        max_le (le_add_of_nonneg_right (jnorm_nonneg ..)) (le_add_of_nonneg_left zero_le_one))
        (jnorm_nonneg ..))
      simpa using jnorm_comp h' h
    ugrow [i, hf.bound, hg.bound, W.K_sub]

variable {k : Key} {r : Hy Rep} {x : Hy (V 4)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : WJ.QForm E SymIx}
  {env : Hy (V 4 → E)} {w : Hy TenField}

private lemma far_jet (n : ℕ) (ck : k.Core) (pk : p ∈ k.zone)
    (h : Far.At k F env w r p x) (hx : Near (𝓝 p) x) (hn : p ∈ spine k → n = 1) :
    JetAt k.ω.sub n k.ω.a (w - k.base) x := by
  have fast : JetAt k.ω.sub n k.ω.a (r.eval k.ω.K - r.g) x := by
    by_cases s : p ∈ spine k
    · obtain rfl := hn s
      have rays₀ : p ∈ rays k 9 := ⟨s.1, by simp [Ray.Fleet.size, s.2]⟩
      have cd := ck.geometry.smooth.phase s.1 (.inl pk)
      have hp' := (h.phase rays₀ 1).mono (B := 1) (by ugrow [k.ω.a_sub])
      have hp : JetAt k.ω.sub 1 1 r.φ x :=
        (hp'.add (JetAt.of_near (cd.of_le (by decide)) hx)).congr
          (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))
      have ha : JetAt k.ω.sub 1 k.ω.K (angle r.φ k.ω.K⁻¹) x :=
        JetAt.prodMk ((JetAt.of_near (f := id) contDiffAt_id hx).mono (by ugrow [k.ω.K_sub]))
          ((hp.const_smul (B := k.ω.K) (c := k.ω.K⁻¹⁻¹) (by ugrow [])).mono (by ugrow []))
      have he := comp_one ha (h.amp _ 1)
      refine (((he.const_smul (B := k.ω.K⁻¹) (c := k.ω.K⁻¹) (by ugrow [])).mono
        (by ugrow [k.ω.K_pos])).congr ?_)
      exact .of_forall (.of_forall fun _ => add_sub_cancel_left _ _)
    · refine JetAt.zero.congr ((h.support s).mono fun h => ?_)
      filter_upwards [h] with _ hv
      simp [Rep.eval, angle, hv]
  have slow := (h.slow n).mono (B := k.ω.a) (by ugrow [k.ω.a_sub])
  have fade : JetAt k.ω.sub n k.ω.a (w - r.eval k.ω.K) x :=
    ⟨(h.eval n).1, by ugrow [(h.eval n).2, k.ω.a_poly]⟩
  exact ((fade.add fast).add slow).congr (.of_forall (.of_forall fun _ => by simp))

theorem far_one (ck : k.Core) (pk : p ∈ k.zone)
    (h : Far.Regular k F env w r p) (hx : Near (𝓝 p) x) :
    Thin k.ω.sub (j1 w x) (j1 k.base x) :=
  thin_j1 (hx.mem (((ck.base_cd pk).of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide)))
    (far_jet 1 ck pk (h x hx) hx (fun _ => rfl)) k.ω.a_sub

theorem far_two (ck : k.Core) (pk : p ∈ k.zone)
    (h : Far.Regular k F env w r p) (hx : Near (𝓝 p) x) (hn : p ∉ spine k) :
    Thin k.ω.sub (j2 w x) (j2 k.base x) :=
  thin_j2 (hx.mem (((ck.base_cd pk).of_le (by decide : 2 ≤ (∞ : ℕ∞ω))).eventually (by decide)))
    (far_jet 2 ck pk (h x hx) hx (fun hs => (hn hs).elim)) k.ω.a_sub

/-! ## Low order bounds at a hyperbolic spot

To be applied after patching first derivative control and hence verifying
hyperbolicity and signal estimates.
-/

abbrev bulb (s : Scene) (u : SkyField) : Phase.Coeff SymIx := (s.lc u).uncurry

theorem bulb_eq (s : Scene) (u : SkyField) (x : V 4) :
    bulb s u x = Reduced.form.lin ((s.env u).uncurry x, j2 u.uncurry x) := by
  rw [← Ground.uncurry_j2]
  rfl

theorem bulb_a (s : Scene) (u : SkyField) (x : V 4) :
    (bulb s u x).a = Reduced.psym (u.uncurry x) := by rw [bulb_eq]; rfl

theorem bulb_b (s : Scene) (u : SkyField) (x : V 4) :
    (bulb s u x).b = Reduced.form.linB ((s.env u).uncurry x, j1 u.uncurry x) := by rw [bulb_eq]; rfl

structure Spot (s : Hy Scene) (u : Hy SkyField) (x : Hy (V 4)) (g : Ten ℝ) : Prop where
  good : Reduced.Good g
  value : Near (𝓝 g) (u.uncurry x)
  high : Ev (ContDiffAt ℝ (Phase.high + 2) u.uncurry x)
  env : ‖(s.env u).uncurry x‖ ≲ 1
  reg : Ev (ContDiffAt ℝ Phase.high (s.env u).uncurry x)

theorem finite_near {V : Type*} [NormedAddCommGroup V] [ProperSpace V] {v : Hy V} (h : ‖v‖ ≲ 1) :
    ∃ w, Near (𝓝 w) v :=
  let ⟨_, hc⟩ := bound_one_iff.mp h
  exists_near_of_norm_le (hc.mono fun hi => (le_abs_self _).trans hi)

variable {s : Hy Scene} {g : Ten ℝ}

namespace Spot

theorem valid (h : Spot s u x g) : Ev (Reduced.Good (u.uncurry x)) :=
  h.value.mem (Reduced.isOpen_good.mem_nhds h.good)

theorem near (h : Spot s u x g) :
    Near (𝓝 (Reduced.psym g)) ((bulb s u x).a) :=
  let hc : ContDiffAt ℝ 1 Reduced.psym g := Reduced.psym_cd contDiffAt_id h.good
  (h.value.map_nhds hc.continuousAt).congr (.of_forall (bulb_a _ _ _).symm)

theorem sound (h : Spot s u x g) : Phase.Sound ((bulb s u x).a) where
  good := h.valid.mono fun v => by rw [bulb_a]; exact v.goodA
  limit := ⟨_, h.good.goodA, h.near⟩

theorem cd (h : Spot s u x g) : Ev (ContDiffAt ℝ Phase.high (bulb s u) x) := by
  filter_upwards [h.high, h.reg, h.valid] with _ hw hr hv
  rw [show bulb s u = _ from funext (bulb_eq s u)]
  exact ContDiffAt.fun_comp _
    ((Form.smoothAt.lin (Reduced.form_smoothAt hv)).of_le (by decide))
    (hr.prodMk (j2_cd hw le_rfl))

theorem substrate (h : Spot s u x g) (hb : ‖j1 u.uncurry x‖ ≲ 1) :
    Phase.Substrate (bulb s u) x := by
  obtain ⟨j, hj⟩ := finite_near hb
  obtain ⟨v, hv⟩ := finite_near h.env
  have hg : Reduced.Good j.1 := (hj.fst.unique h.value).symm ▸ h.good
  refine ⟨h.cd, h.sound, ?_, ?_⟩
  · refine near_norm ((hj.map_nhds
      (Glint.ap_cd (Reduced.psym_cd contDiffAt_id hg)).continuousAt).congr ?_)
    filter_upwards [h.valid, h.high] with _ vg cd
    have he : Phase.principal (bulb s u) = Glint.shine Reduced.psym u :=
      funext (bulb_a s u)
    rw [he]
    have da : ContDiffAt ℝ 1 Reduced.psym (u.uncurry x) := Reduced.psym_cd contDiffAt_id vg
    simpa only [one_smul] using!
      Glint.ap_eq u x 1 (da.differentiableAt (by decide)) (cd.differentiableAt (by decide))
  · exact near_norm (((hv.prodMk hj).map_nhds
      (Form.smoothAt.linB (Reduced.form_smoothAt hg)).continuousAt).congr
        (.of_forall (bulb_b _ _ _).symm))

theorem bounded (h : Spot s u x g) (hb : ‖j2 u.uncurry x‖ ≲ 1) :
    ‖(bulb s u x).c‖ ≲ 1 := by
  obtain ⟨j, hj⟩ := finite_near hb
  obtain ⟨v, hv⟩ := finite_near h.env
  have hg : Reduced.Good j.1.1 := (hj.fst.fst.unique h.value).symm ▸ h.good
  have hh : Near (𝓝 (Reduced.form.lin (v, j))) (bulb s u x) :=
    ((hv.prodMk hj).map_nhds (Form.smoothAt.lin (Reduced.form_smoothAt hg)).continuousAt).congr
      (.of_forall (bulb_eq _ _ _).symm)
  exact near_norm hh.snd.snd

end Spot

/-! ## Illuminated and focused models -/

section

variable {D : Hy (Set (V 4))} {I : Type} [Fintype I]
  {A B : Hy (Phase.Coeff I)} {M : Mat 4 4}

theorem giant_exact (hm : Giant.Model W p M B)
    (he : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D) → Ev (B x = A x)) :
    Giant.Local W p D M A :=
  .inr ⟨_, hm, fun x hx dx => (Thin.of_eq (he x hx dx)).symm.small⟩

private theorem phase_jet (h : Phase.Substrate B x) :
    JetAt .base 1 1 (Phase.principal B) x := by
  refine JetAt.of_pds ?_ ?_ (.const _)
  · exact h.cd.mono fun hc => hc.fst.of_le (by decide)
  · intro l hl
    obtain ⟨_, _, hm⟩ := h.sound.limit
    have i : Ev (‖pds l (Phase.principal B) x‖ ≤
        ‖(B x).a‖ + ‖grad (Phase.principal B) x‖) := hl.mono fun h => by
      rcases h.lt_or_eq with h | h
      · rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)]
        exact le_add_of_nonneg_right (norm_nonneg _)
      · obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp h
        rw [hj]
        exact (norm_le_pi_norm (grad _ _) j).trans
          (le_add_of_nonneg_left (norm_nonneg _))
    ugrow [i, h.grad_a, near_norm hm]

private theorem phase_constant (h : ∀ z : Hy (V 4), Near (𝓝 p) z → Phase.Substrate B z)
    {y : Hy (V 4)} (hx : Near (𝓝 p) x) (hy : Near (𝓝 p) y) :
    Thin .base ((B x).a) ((B y).a) := by
  have e (z : Hy (V 4)) : Near (𝓝 p) z ↔ ‖z - p‖ ≺[Budget.level 0] 1 := by
    rw [near_nhds_iff, Budget.level_zero, Budget.strict_base]
    simp only [dist_eq_norm]
  have t : ‖x - y‖ ≺ 1 := near_zero_iff.mp (by simpa [dist_eq_norm] using hx.dist hy)
  have b : ‖(B x).a - (B y).a‖ ≲[.base] ‖x - y‖ :=
    halo_lipschitz (f := Phase.principal B)
      (fun z hz => phase_jet (h z ((e z).mpr hz))) ((e _).mp hx) ((e _).mp hy)
  unfold Thin
  ugrow [t, b]

/-- Also works at an outer face: compare to a model on a larger halo. -/
theorem local_of_lit [Phase.Theory] {z : Hy (Phase.Glass I)}
    (lit : ∀ x : Hy (V 4), Near (𝓝 p) x → Phase.Lit W B z x)
    (he : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D) → Ev (B x = A x))
    (speed : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (x ∈ D) → Near (𝓝 M) ((A x).a)) :
    Giant.Local W p D M A := by
  by_cases nh : ∃ x : Hy (V 4), Near (𝓝 p) x ∧ Ev (x ∈ D)
  · obtain ⟨y, hy, dy⟩ := nh
    refine giant_exact ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      Phase.Theory.local_parametrix _ _ _ _ lit⟩ he
    · exact (lit x hx).base.cd.mono fun cd => cd.of_le (by decide)
    · exact (lit x hx).base.sound.good.mono fun g => g.1.isSymm
    · have h := (phase_constant (fun x hx => (lit x hx).base) hx hy).near
        ((speed y hy dy).congr ((he y hy dy).mono fun h => by rw [h]))
      simpa only [dist_eq_norm] using near_nhds_iff.mp h
  · exact .inl fun x hx dx => (nh ⟨x, hx, dx⟩).elim

end

theorem halo_germ {F : Type*} {f g : Hy (V 4 → F)}
    (h : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (f x = g x)) (hx : Near (𝓝 p) x) :
    Ev (f =ᶠ[𝓝 x] g) := by
  obtain ⟨s, hs, e⟩ := exists_set_of_near (fun x => f x = g x) h
  filter_upwards [e, hx.mem (eventually_eventually_nhds.mpr hs)] with _ he hx
  exact hx.mono fun y hy => he y hy

variable {D : Hy (Set (V 4))} {B : Hy (Phase.Coeff SymIx)}

theorem local_of_param
    (para : Parametrix W p B)
    (he : ∀ x : Hy (V 4), Near (𝓝 p) x → Ev (B x = bulb s u x))
    (spot : ∀ x : Hy (V 4), Near (𝓝 p) x → Spot s u x g) :
    Giant.Local W p D (Reduced.psym g) (bulb s u) := by
  refine giant_exact ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, para⟩
    (fun x hx _ => he x hx)
  · exact ((halo_germ he hx).and (spot x hx).cd).mono fun ⟨e, h⟩ =>
      (h.of_le (by decide)).congr_of_eventuallyEq e
  · exact ((he x hx).and (spot x hx).sound.good).mono fun ⟨e, h⟩ => by rw [e]; exact h.1.isSymm
  · have h : Near _ ((B x).a) := (spot x hx).near.congr ((he x hx).mono fun h => by rw [h])
    simpa only [dist_eq_norm] using near_nhds_iff.mp h

end

/-!
# Feedback estimates for the laser

Though first derivatives may blow up in patches, they are controlled
at the sensors. This closes estimates for the environment (nonlocal
feedback and allocator data). We also assemble some stability estimates
for the resulting wave coefficients.
-/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Ha SmoothBranching.Ultra Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Set Filter
open SmoothBranching.Ground (Iso)
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

set_option synthInstance.maxSize 2048

/-! ## A wiring estimate

Base scene fixed. We allow a change in allocator inputs.
-/

abbrev allocated (s : Scene) (ξ : Ha.Slots ℝ) : Scene := {s with xi := ξ}

section Feedback

open Ha.Wiring

variable {b : Budget} {P : ℝ} {s : Scene} {u v : Hy SkyField} {ξ : Hy (Ha.Slots ℝ)}

/-- Choose an infinitesimal Taylor parameter normalizing both variations. -/
private theorem normalize {R : Hy (Set (V 4))}
    (cu : Ev (OneNear R u)) (cv : Ev (OneNear R v))
    (h : ∀ x : Hy (V 4), Ev (x ∈ R) →
      Thin b (v.j1.uncurry x) (u.j1.uncurry x))
    (e : ξ ≺₀g[b, slotsGauge] 1) :
    ∃ δ : Hy ℝ, Ev (0 < δ) ∧ δ ≺[b] 1 ∧
      PointTouch b R (δ⁻¹ • (v - u)) 1 ∧
      δ⁻¹ • ξ ≲g[b, slotsGauge] 1 := by
  obtain ⟨r, small, pos, bd⟩ := b.uniform_little (· ∈ R)
    (fun x => ‖v.j1.uncurry x - u.j1.uncurry x‖) (fun _ => 1)
    (fun x hx => (h x hx).small.little)
  simp only [abs_norm, abs_one, mul_one] at bd
  obtain ⟨s, hs, little⟩ := e
  let δ : Hy ℝ := max r s
  have hp : Ev (0 < δ) := pos.mono fun h => h.trans_le (le_max_left ..)
  refine ⟨δ, hp, ?_, ⟨?_, ?_⟩, .of_ball ?_⟩
  · rcases ev_or.mp (show Ev (δ = r ∨ δ = s) from .of_forall (max_choice ..)) with e | e
    · ugrow [small, e]
    · ugrow [little, e]
  · exact (cv.and cu).mono fun h =>
      OneNear.smul (u := v - u) (fun _ x => (h.1 _ x).sub (h.2 _ x)) _
  · intro x hx
    have e : Ev (‖(δ⁻¹ • (v - u)).j1.uncurry x‖ ≤ 1) := by
      filter_upwards [hx, cu, cv, bd, hp] with i hx cu cv bd hp
      rw [Ground.j1_smul]
      change ‖δ⁻¹ • (v - u).j1.uncurry x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp, mul_one,
        Ground.uncurry_j1, show (v - u).uncurry = v.uncurry - u.uncurry from rfl,
        j1_sub ((cv x hx).differentiableAt one_ne_zero) ((cu x hx).differentiableAt one_ne_zero),
        ← Ground.uncurry_j1, ← Ground.uncurry_j1]
      exact (bd x hx).trans (le_max_left ..)
    ugrow [e]
  · filter_upwards [hs, hp] with i hs hp
    refine slotsGauge_valid.mono (slotsGauge_valid.smul _ hs) ?_
    rw [abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp, mul_one]
    exact le_max_right ..

variable [Wiring.API]

theorem feedback_delta {D : Doctrine} (hs : Shape ⊤ s) (hp : s.Periodic P)
    (hu : PointReady D univ s u) (cv : Ev (OneNear (s.region univ) v))
    (h : ∀ x : Hy (V 4), Ev (x ∈ s.region univ) →
      Thin b (v.j1.uncurry x) (u.j1.uncurry x))
    (e : ξ - s.xi ≺₀g[b, slotsGauge] 1) (k : ℕ) :
    D.env (allocated s ξ) v - D.env s u ≺₀g[b, Iso k univ] 1 := by
  obtain ⟨δ, pos, small, t, θ⟩ := normalize hu.cd cv h e
  have mix : Mix b (.unit ∅) k s.setup s :=
    Mix.fixed (.const _) (hs.of_le le_top) hp
  have time : Ev (Time s.setup.span univ) := .of_forall .univ
  have taylor := mix.env_taylor time hu t small (δ⁻¹ • (ξ - s.xi))
  rw [← slotsOn_univ (span := s.setup.span)] at θ
  have linear := mix.denvξ_point time hu t θ
  have valid : EvValid (Iso k univ (E := Reduced.Param)) := .of_forall Ground.Iso_valid
  have l := valid.smul_left small.little linear
  simp only [mul_one] at l
  refine (valid.add (taylor.trans_rel ?_) l).congr ?_
  · ugrow [small]
  · filter_upwards [pos] with i hp
    rw [sub_add_cancel, smul_inv_smul₀ hp.ne', smul_inv_smul₀ hp.ne',
      add_sub_cancel, add_sub_cancel]

/-- Compact readiness when sensor values are finite. -/
theorem feedback_ready {D : Doctrine} (hd : ContDiff ℝ ∞ D.C)
    (hs : Shape ⊤ s) (hp : s.Periodic P) (cu : Ev (OneNear (s.region univ) u))
    (hu : ∀ x : Hy (V 4), Ev (x ∈ s.region univ) → ‖u.j1.uncurry x‖ ≲ 1) :
    PointReady D univ s u := by
  have mix : Mix .base (.unit ∅) 0 s.setup s :=
    Mix.fixed (.const _) (hs.of_le le_top) hp
  have c : CReady D (.unit ∅) univ s (s.region univ) u :=
    CReady.of_smooth hd (.of_forall fun _ => Subset.rfl) mix.envBase_safe
      (fun _ _ x hx => hu x hx)
  obtain ⟨K, hc, hd, h⟩ := c.safe
  exact ⟨cu, K, hc, hd, h.mono fun h => h.vertex (Finset.empty_subset _)⟩

end Feedback

/-! ## Restoring the environment -/

/-- Transaction at a fixed reference scene, with a possible allocator change. -/
structure Rise (W : Scale) (P : ℝ) (K : Set (V 3)) (s : Scene)
    (u₀ : SkyField) (u : Hy SkyField) (ξ : Hy (Ha.Slots ℝ)) : Prop
    extends WakeTrace W P K s.setup u₀ u where
  shape : Shape ⊤ s
  periodic : s.Periodic P
  sensors : s.sensors ⊆ s.setup.locus
  good : ∀ t x, x ∈ K → Reduced.Good (u₀ t x)
  leak : ξ - s.xi ≺₀g[W.sub, slotsGauge] 1

variable {W : Scale} {P : ℝ} {K : Set (V 3)} {s : Scene}
variable {u₀ : SkyField} {u v : Hy SkyField} {ξ : Hy (Ha.Slots ℝ)}
variable {γ : ℕ}

theorem WakeI.trace {west : Setup} {nodes : Set (V 4)} {a : ℕ∞}
    (h : WakeI W P west nodes u₀ u) (e : west.RightI a P) :
    WakeTrace W P ki west u₀ u := by
  obtain ⟨_, _, t⟩ := e.timed
  refine h.trace_of_period e t.isClosed_locus fun n x hx => ?_
  apply (e.periodic.locus n).mp
  simpa [zsmul_eq_mul]

theorem WakeI.rise {west : Setup} {nodes : Set (V 4)}
    (h : WakeI W P west nodes u₀ u) (e : west.RightI ⊤ P)
    (g : ∀ t x, x ∈ ki → Reduced.Good (u₀ t x)) :
    Rise W P ki west.shrink u₀ u west.shrink.xi := by
  refine ⟨h.trace e, e.shape, e.periodic.shrink, ?_, g, ?_⟩
  · rw [Setup.shrink_sensors]
    exact west.sensors_subset
  · simp only [sub_self]
    exact Wiring.slots_ev.zero

theorem WakeE.rise {east : Setup} {r : ℝ} {ξ₀ : Ha.Slots ℝ}
    (h : WakeE W P r u₀ u) (e : StudioE east ξ₀ r u₀ ⊤ P)
    (d : ξ - ξ₀ ≺₀g[W.sub, slotsGauge] 1) :
    Rise W P (ke r) (east.expand ξ₀) u₀ u ξ := by
  refine ⟨h.trace e.setup, e.setup.shape _, e.setup.periodic.expand e.valid, ?_, e.good, d⟩
  rw [Setup.expand_sensors]
  exact east.sensors_subset

theorem Loops.one (h : Loops P u₀) (R : Set (V 4)) : OneNear R u₀ :=
  fun _ _ => (h.cd.of_le (by decide)).contDiffAt

namespace Rise

variable (h : Rise W P K s u₀ u ξ)
include h

theorem region : s.region univ ⊆ s.setup.locus :=
  fun _ hx => h.sensors hx.1

theorem sensors_in (x : V 4) (hx : x ∈ s.setup.sensors) : sp x ∈ K :=
  h.supp (s.setup.sensors_subset hx)

variable [ClipAPI]

theorem eventually_ready : ∀ᶠ γ in atTop, Ready γ K u₀ :=
  ClipAPI.eventually_ready h.cooling.compact h.loops.cd.continuous h.loops.pos
    h.loops.periodic h.good

theorem ready (a : Ready γ K u₀) : Ev (Ready γ K u) :=
  h.cooling.safe fun _ hp => (ClipAPI.isOpen_safe γ).mem_nhds (a _ _ hp.2)

theorem match_ref (a : Ready γ K u₀) : MatchClip γ s u₀ :=
  ClipAPI.match_ready a h.sensors_in

theorem match_actual (a : Ready γ K u₀) : Ev (MatchClip γ (allocated s ξ) u) :=
  (h.ready a).mono fun a => ClipAPI.match_ready a h.sensors_in

variable [Wiring.API]

theorem base_ready (γ : ℕ) : Wiring.PointReady (clip γ) univ s u₀ := by
  apply feedback_ready (ClipAPI.C_cd γ) h.shape h.periodic (.of_forall (h.loops.one _))
  intro x _
  obtain ⟨_, e⟩ := h.base.base.jet x
  exact near_norm e

theorem point_ready (γ : ℕ) : Wiring.PointReady (clip γ) univ s u :=
  feedback_ready (ClipAPI.C_cd γ) h.shape h.periodic
    (h.actual.loops.mono fun l => l.one _)
    (fun x hx => h.finite x (hx.mono fun a => h.region a))

theorem clip_delta (γ k : ℕ) :
    (clip γ).env (allocated s ξ) u - (clip γ).env s u₀ ≺₀g[W.sub, Iso k univ] 1 :=
  feedback_delta h.shape h.periodic (h.base_ready γ) (h.point_ready γ).cd
    (fun x hx => h.touch x (hx.mono fun a => h.region a)) h.leak k

theorem env_delta (k : ℕ) :
    (allocated s ξ).env u - s.env u₀ ≺₀g[W.sub, Iso k univ] 1 := by
  obtain ⟨γ, a⟩ := h.eventually_ready.exists
  exact (h.clip_delta γ k).congr ((h.match_actual a).mono fun m =>
    congrArg₂ (· - ·) m.env (h.match_ref a).env)

end Rise

section Tone

variable {E : Type} [NormedAddCommGroup E]
variable {b : Budget} {f g : Hy (Ground E)}

/-- Two feed terms close in all derivatives of any fixed order. -/
structure Tone (b : Budget) (f g : Hy (Ground E)) : Prop where
  start (k : ℕ) : f ≲g[.base, Iso k univ] 1
  delta (k : ℕ) : g - f ≺₀g[b, Iso k univ] 1

namespace Tone

theorem thin (h : Tone b f g) (x : Hy (V 4)) :
    Thin b (g.uncurry x) (f.uncurry x) := by
  obtain ⟨δ, hv, r⟩ := h.delta 0
  have l : Ev (‖g.uncurry x - f.uncurry x‖ ≤ δ) :=
    hv.mono fun h => Ground.Iso_eval h (mem_univ _) _
  unfold Thin
  ugrow [r, l]

theorem bound₀ (h : Tone b f g) (x : Hy (V 4)) : ‖f.uncurry x‖ ≲ 1 := by
  obtain ⟨δ, hv, r⟩ := h.start 0
  have l : Ev (‖f.uncurry x‖ ≤ δ) :=
    hv.mono fun h => Ground.Iso_eval h (mem_univ _) _
  ugrow [Budget.bound_base.mp r, l]

variable [NormedSpace ℝ E]

theorem iso (h : Tone b f g) (k : ℕ) : g ≲g[.base, Iso k univ] 1 := by
  have valid : EvValid (Iso k univ (E := E)) := .of_forall Ground.Iso_valid
  exact (valid.add ((h.delta k).little_mono b.base_le).bound (h.start k)).congr
    (.of_forall (sub_add_cancel ..))

theorem symm (h : Tone b f g) : Tone b g f := by
  refine ⟨h.iso, fun k => ?_⟩
  have valid : EvValid (Iso k univ (E := E)) := .of_forall Ground.Iso_valid
  exact (valid.neg (h.delta k)).congr (.of_forall (neg_sub ..))

theorem bound (h : Tone b f g) (x : Hy (V 4)) : ‖g.uncurry x‖ ≲ 1 := h.symm.bound₀ x

theorem cd [CompleteSpace E] (h : Tone b f g) (k : ℕ) :
    Ev (ContDiff ℝ k g.uncurry) := by
  obtain ⟨_, hv, _⟩ := h.iso (k + 1)
  exact hv.mono fun e => contDiff_iff_contDiffAt.mpr fun _ =>
    (Ground.Iso_class e isOpen_univ).at (mem_univ _)

end Tone

end Tone

namespace Rise

variable (h : Rise W P K s u₀ u ξ)
include h

theorem base_iso (D : Doctrine) (k : ℕ) : D.env s u₀ ≲g[.base, Iso k univ] 1 := by
  obtain ⟨r, hr⟩ := ((h.shape.of_le le_top).env D u₀).iso (k := k)
    (h.periodic.env D h.loops.periodic) h.loops.pos
  exact ⟨r, .of_forall hr, Budget.Bound.const _⟩

variable [ClipAPI] [Wiring.API]

theorem clipped (γ : ℕ) :
    Tone W.sub ((clip γ).env s u₀) ((clip γ).env (allocated s ξ) u) :=
  ⟨h.base_iso _, h.clip_delta γ⟩

theorem env : Tone W.sub (s.env u₀) ((allocated s ξ).env u) :=
  ⟨h.base_iso _, h.env_delta⟩

end Rise

attribute [local irreducible] Doctrine.env in
theorem Dimmed.clipped [ClipAPI] [Wiring.API] (d : Dimmed W P reachOrder u v)
    (h : Rise W P K s u₀ u s.xi) (γ : ℕ) :
    Tone W.poly ((clip γ).env s u) ((clip γ).env s v) := by
  refine ⟨(h.clipped γ).iso, fun k => feedback_delta (ξ := s.xi) h.shape h.periodic
    (h.point_ready γ) (d.stop.loops.mono fun l => l.one _) ?_ ?_ k⟩
  · intro x _
    simp only [Ground.uncurry_j1]
    exact d.jet x
  · simp only [sub_self]
    exact Wiring.slots_ev.zero

/-! ## Chamber coefficients -/

variable {p : V 4} {x : Hy (V 4)}

namespace Rise

variable [ClipAPI] [Wiring.API] (h : Rise W P K s u₀ u ξ)
include h

theorem makeSpot {g : Ten ℝ} (hg : Reduced.Good g)
    (hv : Near (𝓝 g) (u.uncurry x)) :
    Spot (allocated s ξ) u x g where
  good := hg
  value := hv
  high := (h.actual.cd (by decide : 100002 < _)).mono fun cd => cd.contDiffAt
  env := h.env.bound x
  reg := (h.env.cd 100000).mono fun cd => cd.contDiffAt

theorem spot (hx : Near (𝓝 p) x) (hk : Ev (sp x ∈ K)) :
    Spot (allocated s ξ) u x (u₀.uncurry p) :=
  h.makeSpot (h.good _ _ (h.cooling.compact.isClosed.mem_of_tendsto
    (hx.map_nhds (spCLM 3).continuous.continuousAt).tendsto hk))
    ((h.value x hk).near (hx.map_nhds h.loops.cd.continuous.continuousAt))

theorem someSpot (hk : Ev (sp x ∈ K)) : ∃ g, Spot (allocated s ξ) u x g := by
  obtain ⟨p, hp, e⟩ := h.cluster x hk
  exact ⟨_, h.makeSpot (h.good _ _ hp.2) e⟩

end Rise

/-! ## Shocks on the torus -/

section Glints

abbrev FrontState := Reduced.Param × Jet1 (Ten ℝ)

def cshine (γ : ℕ) := Reduced.psym ∘ clipValue γ

def cstate (γ : ℕ) (z : FrontState) : FrontState :=
  (z.1, clipValue γ z.2.1, z.2.2)

variable [ClipAPI]

omit [ClipAPI] in
private theorem d3 {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    {f : X × Y × Z → Y} {x : X} {y : Y} {z : Z} (h : DifferentiableAt ℝ f (x, y, z)) (v : Z) :
    fderiv ℝ f (x, y, z) (0, 0, v) = fderiv ℝ (f ∘ (fun t => (x, y, t))) z v := by
  rw [(HasFDerivAt.comp z h.hasFDerivAt ((hasFDerivAt_const ..).prodMk
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _)))).fderiv]
  rfl

theorem clip_linB (z : FrontState) :
    (clip γ).form.linB z = Reduced.form.linB (cstate γ z) := by
  obtain ⟨e, g, d⟩ := z
  have h := (Reduced.form_smoothAt (w := (e, clipValue γ g)) ((ClipAPI.clips γ).good g)).2 d
  have t (v : Fin 4 → Ten ℝ) :
      fderiv ℝ (clip γ).form.rhs (e, g, d) (0, 0, v) =
      fderiv ℝ Reduced.form.rhs (e, clipValue γ g, d) (0, 0, v) :=
    (d3 ((ClipAPI.rhs_cd γ).differentiable (by decide) _) _).trans
      (d3 (h.differentiableAt (by decide)) _).symm
  funext i r s
  exact congrArg (fun x => -x r) (t _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure AffineWire (R : FrontState → E) : Prop where
  cd (z) : Reduced.Good z.2.1 → ContDiffAt ℝ ∞ R z
  affine (e g) : Reduced.Good g → Reduced.IsAffine (fun d => R (e, g, d))

omit [ClipAPI] in
theorem wire_linB [Reduced.ReducedAPI] : AffineWire Reduced.form.linB :=
  ⟨fun _ h => Form.smoothAt.linB (Reduced.form_smoothAt h), Reduced.linB_affine⟩

variable {R : Reduced.Param × Jet1 (Ten ℝ) → E}

theorem AffineWire.smooth (w : AffineWire R) (g : Ten ℝ) :
    Glint.Smooth (cshine γ) (R ∘ cstate γ) g := by
  have c := ClipAPI.clips γ
  refine ⟨Reduced.psym_cd (c.cd.of_le (by decide)).contDiffAt (c.good g), ?_, ?_⟩
  · refine ContDiff.of_le (contDiff_iff_contDiffAt.mpr fun z =>
      (w.cd (cstate γ z) (c.good _)).comp z ?_) (by decide)
    exact (contDiff_fst.prodMk ((c.cd.comp contDiff_snd.fst).prodMk contDiff_snd.snd)).contDiffAt
  · intro e v d r
    let f : (Fin 4 → Ten ℝ) → E := fun d => (R ∘ cstate γ) (e, v, d)
    have a : Reduced.IsAffine f := w.affine e _ (c.good _)
    change f (r • d) = r • f d + (1 - r) • f 0
    rw [a (r • d), a d, map_smul, smul_add, sub_smul, one_smul]
    abel

end Glints

/-- With through-the-mirror estimates. -/
structure Light (W : Scale) (P : ℝ) (K : Set (V 3)) (s : Scene)
    (u₀ : SkyField) (u : Hy SkyField) (ξ : Hy (Ha.Slots ℝ)) : Prop
    extends Rise W P K s u₀ u ξ where
  lit : ∃ bad ⊆ sp ⁻¹' K, Dawn W P bad u₀ u

theorem WakeFullI.light {west : Setup} {nodes : Set (V 4)}
    (h : WakeFullI W P west nodes u₀ u) (e : west.RightI ⊤ P)
    (g : ∀ t x, x ∈ ki → Reduced.Good (u₀ t x)) :
    Light W P ki west.shrink u₀ u west.shrink.xi :=
  ⟨h.rise e g, _, fun _ hp => hp.2.2.le.trans (by norm_num : (0.123 : ℝ) ≤ 0.133), h.dawn⟩

theorem WakeFullE.light {east : Setup} {r : ℝ} {ξ₀ : Ha.Slots ℝ}
    (h : WakeFullE W P r u₀ u) (e : StudioE east ξ₀ r u₀ ⊤ P)
    (d : ξ - ξ₀ ≺₀g[W.sub, slotsGauge] 1) :
    Light W P (ke r) (east.expand ξ₀) u₀ u ξ :=
  ⟨h.rise e d, _, empty_subset _, h.dawn⟩

namespace Light

variable (h : Light W P K s u₀ u ξ)
include h

theorem finite (x : Hy (V 4)) : ‖u.uncurry x‖ ≲ 1 := by
  obtain ⟨_, _, d⟩ := h.lit
  obtain ⟨_, e⟩ := h.base.base.value x
  exact near_norm ((d.thin x).near e)

end Light

abbrev clippedBulb (γ : ℕ) (s : Scene) (u : SkyField) := ((clip γ).lc s u).uncurry

def front (γ : ℕ) (s : Scene) (u : SkyField) (x : V 4) :=
  cstate γ (((clip γ).env s u).uncurry x, u.j1.uncurry x)

theorem clippedBulb_b [ClipAPI] (s : Scene) (u : SkyField) (x : V 4) :
    (clippedBulb γ s u x).b = Reduced.form.linB (front γ s u x) :=
  clip_linB _

namespace Light

variable [ClipAPI] [Wiring.API]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Reduced.Param × Jet1 (Ten ℝ) → E}
variable (h : Light W P K s u₀ u ξ)
include h

theorem shock (w : AffineWire R) (a : Ready γ K u₀) (D) :
    Shock W D (Glint.shine (cshine γ) u₀) (Glint.shine (cshine γ) u)
      (fun x => R (front γ (allocated s ξ) u x) - R (front γ s u₀ x)) := by
  obtain ⟨_, sub, d⟩ := h.lit
  have cd := ((h.shape.of_le (show (0 : ℕ∞) + 1 ≤ _ from le_top)).env
    (clip γ) u₀).cd.continuous
  simp only [front, Ground.uncurry_j1]
  intro p
  exact Glint.glint d (w.smooth _) (fun _ hq =>
    ((ClipAPI.isOpen_safe γ).eventually_mem (a _ _ (sub hq))).mono fun _ hz =>
      congrArg Reduced.psym ((ClipAPI.clips γ).eq _ hz).symm)
    cd.continuousAt (fun x _ => (h.clipped γ).thin x) D

theorem shock_b [Reduced.ReducedAPI] (a : Ready γ K u₀) (D) :
    ShockB W D (clippedBulb γ s u₀) (clippedBulb γ (allocated s ξ) u) := by
  unfold ShockB
  simp only [clippedBulb_b]
  exact h.shock wire_linB a D

end Light

/-! ## The ray convergence -/

theorem Dawn.lite {bad U} (d : Dawn W P bad u₀ u)
    (o : IsOpen U) (sub : U ⊆ patchGood u₀) :
    Bichar.Lite uf (fun i => met (@u i)) (met u₀) U :=
  He.Axis.lite W
    ⟨o, fun z hz => d.baseLimit.regular z (sub hz),
        fun z hz => d.baseLimit.eventually_regular z (sub hz),
        fun z hz => d.baseLimit.metric z (sub hz)⟩ (fun _ => (0 : ℝ))
    (fun _ hz => by simpa only [Reduced.psym_decode] using! d.psym_at (sub hz) U)

theorem Light.lite (h : Light W P K s u₀ u ξ) :
    ∃ U, sp ⁻¹' K ⊆ U ∧ Bichar.Lite uf (fun i => met (@u i)) (met u₀) U := by
  obtain ⟨_, _, d⟩ := h.lit
  exact ⟨_, fun _ hz => h.good _ _ hz, d.lite d.baseLimit.op Subset.rfl⟩

/-! ## Solar patches under extension -/

variable {west : Setup} {nodes : Set (V 4)}

theorem bulb_congr {s₁ s₂ : Scene} {w₁ w₂ : SkyField}
    (hw : w₁.uncurry =ᶠ[𝓝 p] w₂.uncurry)
    (he : (s₁.env w₁).uncurry p = (s₂.env w₂).uncurry p) :
    bulb s₁ w₁ p = bulb s₂ w₂ p := by
  rw [bulb_eq, bulb_eq, j2_congr hw, he]

theorem bulb_chamber {a : ℕ∞} (r : west.RightI a P) {v u : SkyField}
    (he : ∀ t x, x ∈ ki → v t x = u t x) (hp : p ∈ westZone) :
    bulb west.shrink v p = bulb west.shrink u p := by
  apply bulb_congr (chamber_germ he hp)
  have touch : EqOn v.j1.uncurry u.j1.uncurry (west.shrink.region univ) := by
    intro x hx
    have s : x ∈ west.sensors := west.shrink_sensors ▸ hx.1
    have g := chamber_germ he (lt_trans (r.supp (west.sensors_subset s))
      (by norm_num : (0.120 : ℝ) < 0.133))
    simp only [Ground.uncurry_j1, j1_congr g]
  have q : west.shrink.env v = west.shrink.env u :=
    (eqOn_univ ..).mp (r.shape.env_congr .univ _ touch)
  rw [q]

theorem SunnyI.change {a : ℕ∞} (h : SunnyI W P west nodes u₀ u)
    (r : west.RightI a P)
    (he : Ev (∀ t x, x ∈ ki → v t x = u t x)) :
    SunnyI W P west nodes u₀ v := by
  refine ⟨h.fresh.change he, fun p hp => ?_⟩
  exact (h.local_at p hp).transfer fun _ _ hx =>
    ⟨hx, (Thin.of_eq ((he.and hx).mono fun a => bulb_chamber r a.1 a.2)).small⟩

theorem SunnyI.clipped [ClipAPI] (h : SunnyI W P west nodes u₀ u)
    (r : Rise W P ki west.shrink u₀ u west.shrink.xi)
    (a : Ready γ ki u₀) (p : V 4) (hp : p ∈ txProd (Icc 0 P) ki) :
    Giant.Local W p westZone ((clippedBulb γ west.shrink u₀ p).a)
      (clippedBulb γ west.shrink u) := by
  have e : clippedBulb γ west.shrink u₀ p = bulb west.shrink u₀ p :=
    (r.match_ref a).lc (a _ _ hp.2)
  rw [e, bulb_a]
  refine (h.local_at p hp).transfer fun x _ hx => ⟨hx, Thin.small (.of_eq ?_)⟩
  filter_upwards [hx, r.ready a, r.match_actual a] with _ hx b m
  exact m.lc (b _ _ (innerI_sub hx))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar
