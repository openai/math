module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constant exponential twist for wave energy

For the auxiliary expansion (our variant of Ai2.1), we will solve a
modified problem extended to a whole torus. The stress current with
the simple twist here makes it possible to add exterior damping even
if the metric extension has terrible trapping. We prove:

* divergence of the twisted current,
* pure characteristic test unchanged,
* behavior on the kernel of the observable used for damping.

Heuristically, a large positive twist b helps us pretend that all
jets decay at rate b, at the price of terms involving the twisted normal
derivative. On the kernel where that derivative vanishes, the gain of
twice b times the energy density dominates all metric variation.
Off the kernel we can add artificial damping in that one direction.
Of course this is for use outside the core where we have the freedom
to modify the equation!

In the gate/smoothing estimate itself, one can take twist zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

@[expose] public section

noncomputable section

open Extensions

open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The jet of `exp(b t) • u`, with the exponential divided out. -/
def kick (b : ℝ) : Jet1 E →L[ℝ] Jet1 E where
  toFun h := (h.1, fun i => h.2 i + (if i = 0 then b else 0) • h.1)
  map_add' x y := Prod.ext rfl <| funext fun i => by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]
    exact add_add_add_comm ..
  map_smul' c x := Prod.ext rfl <| funext fun i => by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add, RingHom.id_apply]
    rw [smul_comm _ c]
  cont := by fun_prop

theorem kick_apply (b : ℝ) (h : Jet1 E) :
    kick b h = (h.1, fun i => h.2 i + (if i = 0 then b else 0) • h.1) := rfl

theorem kick_of_fst_eq_zero (b : ℝ) {h : Jet1 E} (hh : h.1 = 0) : kick b h = h :=
  Prod.ext rfl <| funext fun i => by simp [kick_apply, hh]

theorem kick_eq_iff (b : ℝ) {h h' : Jet1 E} (hh : h'.1 = 0) : kick b h = h' ↔ h = h' := by
  constructor
  · intro hk
    have h0 : h.1 = 0 := (congrArg Prod.fst hk).trans hh
    rwa [kick_of_fst_eq_zero _ h0] at hk
  · rintro rfl
    exact kick_of_fst_eq_zero _ hh

theorem kick_ne_zero (b : ℝ) {h : Jet1 E} (hh : h ≠ 0) : kick b h ≠ 0 :=
  (kick_eq_iff b rfl).not.mpr hh

/-- Observable defining the artificial damping: twisted normal derivative
(with the past-pointing unnormalized slice normal `g 0`). -/
def damp (b : ℝ) (g : Mat 4 4) : Jet1 E →L[ℝ] E :=
  ∑ i, g 0 i • (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (kick b))

theorem damp_apply (b : ℝ) (g : Mat 4 4) (h : Jet1 E) :
    damp b g h = ∑ i, g 0 i • (kick b h).2 i := by
  simp [damp]

theorem contDiff_damp (b : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (damp (E := E) b) := by
  unfold damp
  fun_prop

/-- Commutator from applying the wave operator to the exponential times u. -/
def kickOffset (b : ℝ) (g : Mat 4 4) (h : Jet1 E) : E :=
  (2 * b) • (∑ i, g 0 i • h.2 i) + (b ^ 2 * g 0 0) • h.1

/-- Twisted bulk. -/
def kickBulk (b : ℝ) (g : Mat 4 4) (dg : Fin 4 → Mat 4 4)
    (B : Fiber E) (dB : Fin 4 → Fiber E) (h : Jet1 E) (source : E) : ℝ :=
  rawbulk g dg B dB (kick b h) (source + kickOffset b g h) -
    2 * b * stress g B (kick b h) 0

theorem continuous_kickBulk {X : Type*} [TopologicalSpace X] (b : ℝ)
    {g : X → Mat 4 4} {dg : X → Fin 4 → Mat 4 4}
    {B : X → Fiber E} {dB : X → Fin 4 → Fiber E} {h : X → Jet1 E} {s : X → E}
    (hg : Continuous g) (hdg : Continuous dg)
    (hB : Continuous B) (hdB : Continuous dB)
    (hh : Continuous h) (hs : Continuous s) :
    Continuous (fun y => kickBulk b (g y) (dg y) (B y) (dB y) (h y) (s y)) := by
  have hk := (kick b).continuous.comp hh
  refine (continuous_rawbulk hg hdg hB hdB hk (hs.add ?_)).sub
    (continuous_const.mul ((continuous_apply _).comp (continuous_stress hg hB hk)))
  unfold kickOffset
  fun_prop

section

variable (b : ℝ) (g : Mat 4 4) (dg : Fin 4 → Mat 4 4)
    (B : Fiber E) (dB : Fin 4 → Fiber E)

theorem kickBulk_smul (r : ℝ) (h : Jet1 E) (source : E) :
    kickBulk b g dg B dB (r • h) (r • source) =
      r ^ 2 * kickBulk b g dg B dB h source := by
  have hsmul : kickOffset b g (r • h) = r • kickOffset b g h := by
    simp only [kickOffset, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      ← smul_comm r, ← Finset.smul_sum, ← smul_add]
  simp only [kickBulk, hsmul, map_smul, ← smul_add, rawbulk_smul, stress_smul,
    Pi.smul_apply, smul_eq_mul, ← mul_left_comm (r ^ 2), ← mul_sub]

theorem kickBulk_add (h : Jet1 E) (source z : E) :
    kickBulk b g dg B dB h (source + z) =
      kickBulk b g dg B dB h source + 2 * B (damp b g h) z := by
  rw [kickBulk, add_right_comm, rawbulk_add, add_sub_right_comm, damp_apply]
  rfl

theorem kickBulk_kernel {h : Jet1 E} (source : E) (hk : damp b g h = 0) :
    kickBulk b g dg B dB h source =
      rawbulk g dg B dB (kick b h) 0 - 2 * b * stress g B (kick b h) 0 := by
  rw [damp_apply] at hk
  simp [kickBulk, rawbulk, hk]

/-- On characteristic pure jets, the offset contribution exactly cancels
the energy multiple in the twisted bulk. Thus one may test strict transport
damping at a pin without any twist dependence. -/
theorem kickBulk_pure [StressAPI] {k : V 4} (hnull : bil g k k = 0)
    (v : E) (source : E) :
    kickBulk b g dg B dB (pureJet k v) source =
      rawbulk g dg B dB (pureJet k v) source := by
  have he : (pureJet k v).1 = 0 := rfl
  have hj : (∑ i, g 0 i • (pureJet k v).2 i) = (g *ᵥ k) 0 • v := by
    simp only [pureJet, smul_smul, ← Finset.sum_smul]
    rfl
  rw [kickBulk, kick_of_fst_eq_zero b he, StressAPI.pure B hnull, rawbulk_add,
    kickOffset, he, hj, smul_zero, add_zero]
  simp only [map_smul, smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem kernel_parallel {h : Jet1 E} (hk : ∑ i, g 0 i • h.2 i = 0) :
    ∃ r : ℝ, stress g B h = r • (g 0) := by
  let s := ∑ i, ∑ j, g i j * B (h.2 i) (h.2 j)
  refine ⟨-(s + B h.1 h.1), ?_⟩
  funext a
  have hz i : ∑ j, g 0 j * B (h.2 i) (h.2 j) = 0 := by
    simpa [map_sum] using congrArg (B (h.2 i)) hk
  rw [stress, Pi.smul_apply, smul_eq_mul, mul_comm _ (g 0 a), mul_neg, mul_add]
  simp only [stressCoeff, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    hz, mul_zero, Finset.sum_neg_distrib, zero_sub, s]
  rw [sub_eq_add_neg, neg_add]

end

/-- On the damping kernel the flux is along the future slice normal. -/
theorem stress_kernel [StressAPI] [FiniteDimensional ℝ E]
    {g : Mat 4 4} {B : Fiber E} (hg : GoodWave g) (hB : PosFiber B)
    {b : ℝ} {h : Jet1 E} (hz : damp b g h = 0)
    {L : V 4 →L[ℝ] ℝ} (hL : 0 ≤ L (g 0)) :
    L (stress g B (kick b h)) ≤ 0 := by
  rw [damp_apply] at hz
  obtain ⟨r, hr⟩ := kernel_parallel g B hz
  rw [hr, map_smul, smul_eq_mul]
  apply mul_nonpos_of_nonpos_of_nonneg _ hL
  have he : 0 ≤ stress g B (kick b h) 0 := by
    rcases eq_or_ne (kick b h) 0 with h0 | hn
    · simp [h0, stress]
    exact (StressAPI.positive hg hB hn).le
  rw [hr, Pi.smul_apply, smul_eq_mul] at he
  exact le_of_not_gt fun hpos => (mul_neg_of_pos_of_neg hpos hg.2).not_ge he

/-! ## Divergence identity

At a point x, consider v = exp(b(t - t₀)) u (centered exponential).
Its wave operator differs from that of u at x by the explicit offset term.
Its stress current is exp(2b(t - t₀)) times the twisted one. Thus the
divergence identity for v yields `kick_divergence` for u.
-/

open _root_.Filter Topology

private def weight (b : ℝ) (x y : V 4) : ℝ :=
  Real.exp (b * y 0 - b * x 0)

private theorem weight_center (b : ℝ) (x : V 4) : weight b x x = 1 := by
  simp [weight]

private theorem weight_smooth (b : ℝ) (x : V 4) {n : ℕ∞ω} :
    ContDiff ℝ n (weight b x) := by
  unfold weight
  fun_prop

private theorem weight_fderiv (b : ℝ) (x y v : V 4) :
    fderiv ℝ (weight b x) y v = weight b x y * (b * v 0) := by
  let L : V 4 →L[ℝ] ℝ := b • ContinuousLinearMap.proj 0
  change fderiv ℝ (fun z => Real.exp (L z - L x)) y v = _
  rw [fderiv_exp (L.differentiableAt.sub_const _), fderiv_sub_const, L.fderiv]
  rfl

private theorem pd_twist (b : ℝ) (x : V 4) {u : V 4 → E} {y : V 4}
    (hu : DifferentiableAt ℝ u y) (i : Fin 4) :
    pd i (fun z => weight b x z • u z) y =
      weight b x y • (pd i u y + (if i = 0 then b else 0) • u y) := by
  rw [pd_fun_smul ((weight_smooth b x).differentiable one_ne_zero y) hu,
    smul_add, add_comm, smul_smul]
  simp only [pd, weight_fderiv, Pi.single_apply, ← eq_comm (a := i) (b := 0),
    mul_ite_zero, mul_one]

private theorem pd_sm {u : V 4 → E} {x : V 4} (hu : ContDiffAt ℝ 2 u x) (i : Fin 4) :
    ContDiffAt ℝ 1 (pd i u) x :=
  (hu.fderiv_right le_rfl).clm_apply contDiffAt_const

private theorem pd2_twist (b : ℝ) {u : V 4 → E} {x : V 4}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin 4) :
    pd i (pd j (fun z => weight b x z • u z)) x =
      pd i (pd j u) x + (if j = 0 then b else 0) • pd i u x +
        (if i = 0 then b else 0) • (pd j u x + (if j = 0 then b else 0) • u x) := by
  let a := if j = 0 then b else 0
  have h : pd j (fun z => weight b x z • u z) =ᶠ[𝓝 x]
      fun y => weight b x y • (pd j u + a • u) y := by
    filter_upwards [hu.eventually (by decide)] with y hy
    exact pd_twist b x (hy.differentiableAt (by decide)) j
  have h₁ := (pd_sm hu j).differentiableAt one_ne_zero
  have h₂ := (hu.differentiableAt (by decide)).const_smul a
  rw [h.pd_eq, pd_twist b x (h₁.add h₂), weight_center, one_smul,
    pd_add h₁ h₂, pd_const_smul]
  rfl

private theorem wave_twist (b : ℝ) {g : Mat 4 4} (hg : g.IsSymm)
    {u : V 4 → E} {x : V 4} (hu : ContDiffAt ℝ 2 u x) :
    wavePrincipal g (fun z => weight b x z • u z) x =
      wavePrincipal g u x + kickOffset b g (u x, grad u x) := by
  simp only [wavePrincipal, pd2_twist b hu, smul_add, Finset.sum_add_distrib]
  simp only [ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq',
    ← Finset.ite_sum_zero, Finset.mem_univ, ite_true]
  simp only [hg.apply 0, ← smul_comm b, ← Finset.smul_sum, kickOffset,
    two_mul, add_smul, sq, mul_smul, grad, add_assoc]

private theorem jet_twist (b : ℝ) (x : V 4) {u : V 4 → E} {y : V 4}
    (hu : DifferentiableAt ℝ u y) :
    (weight b x y • u y, grad (fun z => weight b x z • u z) y) =
      weight b x y • kick b (u y, grad u y) :=
  Prod.ext rfl <| funext fun i => pd_twist b x hu i

private theorem currentDiv_congr {J L : V 4 → V 4} {x : V 4} (h : J =ᶠ[𝓝 x] L) :
    currentDiv J x = currentDiv L x := by
  unfold currentDiv
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (fun y => J y i) =ᶠ[𝓝 x] fun y => L y i := h.mono fun _ e => congrFun e i
  rw [hi.fderiv_eq]

private theorem weight_div (b : ℝ) {J : V 4 → V 4} {x : V 4}
    (h : DifferentiableAt ℝ J x) :
    currentDiv (fun y => weight b x y ^ 2 • J y) x =
      2 * b * J x 0 + currentDiv J x := by
  have hw := (weight_smooth b x).differentiable one_ne_zero x
  simp only [sq]
  rw [currentDiv_smul (hw.fun_mul hw) h, fderiv_fun_mul hw hw]
  simp [weight_center, weight_fderiv, add_mul, two_mul]

theorem kick_stress_smooth (b : ℝ)
    {g : V 4 → Mat 4 4} {B : V 4 → Fiber E} {u : V 4 → E} {x : V 4}
    (hg : ContDiffAt ℝ 1 g x) (hB : ContDiffAt ℝ 1 B x) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (fun y => stress (g y) (B y) (kick b (u y, grad u y))) x :=
  contDiffAt_stress hg hB <| (kick (E := E) b).contDiff.contDiffAt.comp x <|
    (hu.of_le (by decide)).prodMk (contDiffAt_pi.mpr (pd_sm hu))

theorem kick_divergence [StressAPI] (b : ℝ)
    {g : V 4 → Mat 4 4} {B : V 4 → Fiber E} {u : V 4 → E} {x : V 4}
    (hg : ContDiffAt ℝ 1 g x) (hB : ContDiffAt ℝ 1 B x) (hu : ContDiffAt ℝ 2 u x)
    (hgx : GoodWave (g x)) (hBx : PosFiber (B x)) :
    currentDiv (fun y => stress (g y) (B y) (kick b (u y, grad u y))) x =
      kickBulk b (g x) (grad g x) (B x) (grad B x)
        (u x, grad u x) (wavePrincipal (g x) u x) := by
  let v z := weight b x z • u z
  have hv : ContDiffAt ℝ 2 v x := (weight_smooth b x).contDiffAt.smul hu
  rw [kickBulk, eq_sub_iff_add_eq, add_comm,
    ← weight_div b ((kick_stress_smooth b hg hB hu).differentiableAt one_ne_zero)]
  have h := StressAPI.divergence hg hB hv hgx hBx
  dsimp only [v] at h
  rw [wave_twist b hgx.1.isSymm hu, jet_twist b x (hu.differentiableAt (by decide)),
    weight_center, one_smul] at h
  rw [← h]
  refine currentDiv_congr ?_
  filter_upwards [hu.eventually (by decide)] with y hy
  rw [jet_twist b x (hy.differentiableAt (by decide)), stress_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
