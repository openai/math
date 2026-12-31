module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Calculus
public import OAI.MathematicalPhysics.NewtonianGravity.TameGrowth
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Calculus with moderate units; tame inverse function theorem

Scalar and linear units, operations smooth near units, and local inversion.

Over Banach spaces, `TameIso` gives tame local inversion (order at least two).
The inverse theorem does not need radii specified up front. In fact,
for a tiny perturbation of the target, we can do the contraction argument
directly on the scale of that perturbation. With moderate injectivity, this
gives exact inverse identities on both micro tubes. Then the ordinary
pointwise inverse theorem applies, and a bootstrap gives tameness.

For the version with parameters, augment the map by keeping the parameters fixed.
Triangular Jacobian inversion. This gives `TameFamily.implicit`:
compose the parameter-dependent local inverse with tame inputs landing
in the target micro tube, even if the reference (for `inverseNear`)
varies in the micro tube.

We also give the general argument for pulling back tameness by an isomorphism,
and pulling back a small error estimate on the difference (at a cost of
one order, as in the forward rule `Tame.trans_sub`).
-/

public section
noncomputable section
open Filter Topology
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.One

set_option maxSynthPendingDepth 3

variable {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {k : ℕ}
  {E F G H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedAddCommGroup H] [NormedSpace ℝ E]
  [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]

namespace Tame

variable {x : ι → E}

/-- Apply a homogeneous map (smooth away from zero) to a function with moderate unit
value. We need only that the homogeneity factor at the input norm is moderate. -/
theorem homogeneous [FiniteDimensional ℝ F] {u : F → G} {f : ι → E → F}
    (hf : Tame k l a x f)
    (hx : ModUnit l a (fun i => f i (x i)))
    (c : ℝ → ℝ)
    (hc : Moderate l a (fun i => c ‖f i (x i)‖))
    (hhom : ∀ t : ℝ, 0 < t → ∀ z, u (t • z) = c t • u z)
    (hu : ∀ z, z ≠ 0 → ContDiffAt ℝ k u z)
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i y => u (f i y)) := by
  have hb : Moderate l a (fun i => ‖f i (x i)‖⁻¹) := by growth [hx]
  have hn := (const hb).smul hf
  have h := hn.trans (of_compact (isCompact_sphere 0 1) (hx.ne_zero.mono fun i hi => by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi))
    (fun z hz => hu z (by rintro rfl; simp at hz))) hk
  refine ((const hc).smul h).congr ((micro_fst.eventually hx.ne_zero).mono fun p hp => ?_)
  rw [← hhom _ (norm_pos_iff.mpr hp), smul_inv_smul₀ (norm_ne_zero_iff.mpr hp)]

variable {f : ι → E → ℝ}

@[elab_without_expected_type]
theorem inv (hf : Tame k l a x f) (hx : ModUnit l a (fun i => f i (x i)))
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i z => (f i z)⁻¹) :=
  hf.homogeneous (u := Inv.inv) hx Inv.inv (by growth [hx]) (fun _ _ _ => mul_inv _ _)
    (fun _ h => contDiffAt_inv ℝ h) hk

@[elab_without_expected_type]
theorem div {g : ι → E → ℝ} {w : ι → ℝ}
    (hf : Tame k l a x f w) (hg : Tame k l a x g)
    (hx : ModUnit l a (fun i => g i (x i))) (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i z => f i z / g i z) w := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hx hk)

@[elab_without_expected_type]
theorem sqrt (hf : Tame k l a x f) (hx : ModUnit l a (fun i => f i (x i)))
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i z => √(f i z)) :=
  hf.homogeneous (u := Real.sqrt) hx Real.sqrt (by growth [hx])
    (fun _ ht _ => Real.sqrt_mul ht.le _) (fun _ => Real.contDiffAt_sqrt) hk

@[elab_without_expected_type]
theorem abs (hf : Tame k l a x f) (hx : ModUnit l a (fun i => f i (x i)))
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i z => |f i z|) := by
  simpa only [Real.sqrt_sq_eq_abs] using (hf.pow 2).sqrt (by growth [hx]) hk

end Tame

/-! ## Linear units -/

namespace ModIso
open ContinuousLinearMap

variable {A : ι → E →L[ℝ] F} {B : ι → F →L[ℝ] G}

@[elab_without_expected_type]
theorem reindex (h : ModIso l a A) {κ : Type*} {p : κ → ι} {l' : Filter κ}
    (hp : Tendsto p l' l) :
    ModIso l' (a ∘ p) (A ∘ p) :=
  ⟨h.moderate.comp_tendsto hp, hp.eventually h.invertible, h.moderate_inverse.comp_tendsto hp⟩

theorem scale (h : ModIso l a A) (hab : Subscale l a b) : ModIso l b A :=
  ⟨h.moderate.scale hab, h.invertible, h.moderate_inverse.scale hab⟩

theorem congr (h : ModIso l a A) {A' : ι → E →L[ℝ] F} (he : A =ᶠ[l] A') :
    ModIso l a A' :=
  ⟨h.moderate.congr he, (he.and h.invertible).mono fun _ ⟨hi, h⟩ => hi ▸ h,
    h.moderate_inverse.congr (he.fun_comp inverse)⟩

@[elab_without_expected_type]
theorem comp (h : ModIso l a B) (h' : ModIso l a A) :
    ModIso l a (fun i => B i ∘L A i) :=
  ⟨h.moderate.clm_comp h'.moderate,
    (h.invertible.and h'.invertible).mono fun _ ⟨hi, h'i⟩ => hi.comp h'i,
    (h'.moderate_inverse.clm_comp h.moderate_inverse).congr
      (h.invertible.mono fun _ hi => hi.inverse_comp_of_left.symm)⟩

theorem of_inverse {C : ι → F →L[ℝ] E}
    (ha : Moderate l a A) (hc : Moderate l a C)
    (h : ∀ᶠ i in l, C i ∘L A i = .id .. ∧ A i ∘L C i = .id ..) :
    ModIso l a A :=
  ⟨ha, h.mono fun _ hi => .of_inverse hi.2 hi.1,
    hc.congr (h.mono fun _ hi => (inverse_eq hi.2 hi.1).symm)⟩

theorem const {L : E →L[ℝ] F} (h : L.IsInvertible) :
    ModIso l a (fun _ => L) :=
  ⟨.const _, Eventually.of_forall fun _ => h, .const _⟩

theorem id : ModIso l a (fun _ => ContinuousLinearMap.id ℝ E) :=
  const ⟨.refl _ _, rfl⟩

@[elab_without_expected_type]
theorem inverse (h : ModIso l a A) :
    ModIso l a (fun i => (A i).inverse) :=
  ⟨h.moderate_inverse, h.invertible.mono fun _ hi => hi.inverse,
    h.moderate.congr (h.invertible.mono fun _ hi => hi.inverse_inverse.symm)⟩

theorem of_tendsto [CompleteSpace E] {L : E →L[ℝ] F}
    (hA : Tendsto A l (𝓝 L)) (h : L.IsInvertible) :
    ModIso l a A := by
  have hi := (h.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp hA
  exact ⟨by growth [hA], hA.eventually (ContinuousLinearEquiv.isOpen.mem_nhds h),
    by growth [hi]⟩

theorem perturb [CompleteSpace E] (h : ModIso l a A) {A' : ι → E →L[ℝ] F}
    (he : Tiny l a (fun i => A' i - A i)) :
    ModIso l a A' := by
  have h₀ : Tiny l a (fun i =>
      (A i).inverse ∘L A' i - ContinuousLinearMap.id ℝ E) :=
    (h.moderate_inverse.clm_comp_tiny he).congr
      (h.invertible.mono fun _ hi => by beta_reduce; rw [comp_sub, hi.inverse_comp_self])
  refine (h.comp (of_tendsto (tendsto_sub_nhds_zero_iff.mp h₀.tendsto)
    ⟨.refl _ _, rfl⟩)).congr (h.invertible.mono fun _ hi => ?_)
  beta_reduce
  rw [← comp_assoc, hi.self_comp_inverse, id_comp]

theorem lower (h : ModIso l a A) :
    ∃ n : ℕ, ∀ᶠ i in l, ∀ z, ‖z‖ ≤ scaleBar (a i) ^ n * ‖A i z‖ := by
  obtain ⟨n, hn⟩ := moderate_iff.mp h.moderate_inverse
  refine ⟨n, (h.invertible.and hn).mono fun i ⟨hi, hni⟩ z => ?_⟩
  have := (A i).inverse.le_opNorm (A i z)
  rw [hi.inverse_apply_self] at this
  exact this.trans (mul_le_mul_of_nonneg_right hni (norm_nonneg _))

theorem apply (h : ModIso l a A) (x : ι → E) : ModBoth l a (fun i => A i (x i)) x := by
  obtain ⟨n, hn⟩ := h.lower
  exact ⟨by growth [h.moderate], n, hn.mono fun _ hi => hi _⟩

section Finite
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
open Module

private theorem iso {T : E →L[ℝ] F} (hd : finrank ℝ E = finrank ℝ F)
    (hi : Function.Injective T) : T.IsInvertible :=
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := T.toLinearMap)).mp hi
  ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨hi, hsurj⟩).toContinuousLinearEquiv, rfl⟩

theorem of_lower (hd : finrank ℝ E = finrank ℝ F) (ha : Moderate l a A)
    (h : ∃ n : ℕ, ∀ᶠ i in l, ∀ z, ‖z‖ ≤ scaleBar (a i) ^ n * ‖A i z‖) :
    ModIso l a A := by
  obtain ⟨n, hn⟩ := h
  have hinv : ∀ᶠ i in l, (A i).IsInvertible := by
    refine hn.mono fun i hi => iso hd ((injective_iff_map_eq_zero (A i)).mpr fun z hz => ?_)
    have := hi z
    rwa [hz, norm_zero, mul_zero, norm_le_zero_iff] at this
  refine ⟨ha, hinv, moderate_iff.mpr ⟨n, (hn.and hinv).mono fun i ⟨hi, hj⟩ =>
    opNorm_le_bound _ (scaleBar_pow_pos _ _).le fun z => ?_⟩⟩
  have := hi ((A i).inverse z)
  rwa [hj.self_apply_inverse] at this

theorem of_left_inv (hd : finrank ℝ E = finrank ℝ F) {C : ι → F →L[ℝ] E}
    (ha : Moderate l a A) (hc : Moderate l a C)
    (h : ∀ᶠ i in l, C i ∘L A i = .id ..) :
    ModIso l a A := by
  obtain ⟨n, hn⟩ := moderate_iff.mp hc
  refine of_lower hd ha ⟨n, (h.and hn).mono fun i ⟨hi, hni⟩ z => ?_⟩
  have e : C i (A i z) = z := DFunLike.congr_fun hi z
  exact (congrArg norm e.symm).trans_le
    ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hni (norm_nonneg _)))

theorem of_right_inv (hd : finrank ℝ E = finrank ℝ F) {C : ι → F →L[ℝ] E}
    (ha : Moderate l a A) (hc : Moderate l a C)
    (h : ∀ᶠ i in l, A i ∘L C i = .id ..) :
    ModIso l a A := by
  have hk := of_left_inv hd.symm hc ha h
  refine hk.inverse.congr ((hk.invertible.and h).mono fun i ⟨hi, hi'⟩ => ?_)
  beta_reduce
  exact (id_comp _).symm.trans (by rw [← hi', comp_assoc, hi.self_comp_inverse, comp_id])

theorem of_unit (hd : finrank ℝ E = finrank ℝ F) (ha : Moderate l a A)
    (h : ∀ x : ι → E, (∀ i, ‖x i‖ = 1) → ModUnit l a (fun i => A i (x i))) :
    ModIso l a A := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact of_lower hd ha ⟨0, Eventually.of_forall fun i z => by
      rw [Subsingleton.elim z 0, map_zero, norm_zero, norm_zero, mul_zero]⟩
  choose x hx hx' using fun i => (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (A i).continuous.norm.continuousOn
  obtain ⟨n, hn⟩ := (h x (fun i => by simpa using hx i)).2

  refine of_lower hd ha ⟨n, hn.mono fun i hi z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero, norm_zero, norm_zero, mul_zero]
  have hs : ‖z‖⁻¹ • z ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  have hm : 1 ≤ scaleBar (a i) ^ n * ‖A i (‖z‖⁻¹ • z)‖ :=
    (norm_one (α := ℝ)).symm.trans_le (hi.trans
      (mul_le_mul_of_nonneg_left (hx' i hs) (scaleBar_pow_pos _ _).le))
  rwa [map_smul, norm_smul, norm_inv, norm_norm, mul_left_comm,
    le_inv_mul_iff₀ (norm_pos_iff.mpr hz), mul_one] at hm

/-- To prove moderate invertibility in finite dimension, we can test for trivial
kernel in each residue field: exclude unit vectors mapped to tiny vectors. -/
theorem of_ker (hd : finrank ℝ E = finrank ℝ F) (ha : Moderate l a A)
    (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      ∀ x : ι → E, (∀ i, ‖x i‖ = 1) → ¬ Tiny u a (fun i => A i (x i))) :
    ModIso l a A := by
  refine of_unit hd ha fun x hx => modUnit_ultra.mpr fun u hu =>
    ⟨moderate_ultra.mp (by growth [ha, hx]) u hu, ?_⟩
  by_contra hlt
  refine h u hu x hx (tiny_ultra.mpr fun v hv => ?_)
  rw [Ultrafilter.eq_of_le hv]
  exact hlt

end Finite
end ModIso

/-! ## Smooth linear inversion -/

open ContinuousLinearMap

@[elab_without_expected_type]
theorem Tame.clm_inverse [CompleteSpace F] {x : ι → E} {f : ι → E → F →L[ℝ] G}
    (hf : Tame k l a x f)
    (hx : ModIso l a (fun i => f i (x i)))
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a x (fun i z => (f i z).inverse) := by
  let C i := (f i (x i)).inverse
  have hc : Tame k l a x (fun i _ => C i) := Tame.const hx.moderate_inverse
  have ht : Tendsto (fun i => C i ∘L f i (x i)) l (𝓝 (.id ℝ F)) :=
    tendsto_const_nhds.congr' (hx.invertible.mono fun _ hi => hi.inverse_comp_self.symm)
  have hinv : ContDiffAt ℝ k inverse (.id ℝ F) :=
    contDiffAt_map_inverse (.refl ..)
  refine (((hc.clm_comp hf).trans (Tame.of_tendsto ht hinv) hk).clm_comp hc).congr
    ((micro_fst.eventually hx.invertible).mono fun p hp => ?_)
  change ((f _ _).inverse ∘L _).inverse ∘L _ = _
  rw [hp.inverse.inverse_comp_of_left, hp.inverse_inverse, comp_assoc,
    hp.self_comp_inverse, comp_id]

/-! ## Tame local inverse theorem -/

/-- A tame map with moderately invertible derivative at the center.
We include moderateness of the source and order at least two, preparing
for the inverse theorem (needs completeness). -/
structure TameIso (k : ℕ) (l : Filter ι) (a : ι → ℝ)
    (x : ι → E) (f : ι → E → F) : Prop where
  order : 2 ≤ k
  source : Moderate l a x
  tame : Tame k l a x f
  regular : ModIso l a (fun i => fderiv ℝ (f i) (x i))

/-- Selection for a local inverse using a reference point. Totalized as in `rootNear`.
See `TameIso.solve` for the inverse property. -/
@[expose] def inverseNear {X Y : Type*} [PseudoMetricSpace X] [AddGroup Y]
    (f : X → Y) (x : X) (y : Y) : X :=
  rootNear (fun z => f z - y) x

namespace TameIso

variable {x x' : ι → E} {f : ι → E → F}

theorem pos (h : TameIso k l a x f) : 1 ≤ k := one_le_two.trans h.order

@[elab_without_expected_type]
theorem reindex (h : TameIso k l a x f) {κ : Type*} {p : κ → ι} {l' : Filter κ}
    (hp : Tendsto p l' l) :
    TameIso k l' (a ∘ p) (x ∘ p) (f ∘ p) :=
  ⟨h.order, h.source.comp_tendsto hp, h.tame.reindex hp, h.regular.reindex hp⟩

theorem scale (h : TameIso k l a x f) (hab : Subscale l a b) : TameIso k l b x f :=
  ⟨h.order, h.source.scale hab, h.tame.scale hab, h.regular.scale hab⟩

theorem move [CompleteSpace E] (h : TameIso k l a x f)
    (d : Tiny l a (fun i => x' i - x i)) : TameIso k l a x' f :=
  ⟨h.order, by growth [h.source, d], h.tame.move d,
    h.regular.perturb ((h.tame.of_le h.order).fderiv.tiny d)⟩

/-- Distances from the center are preserved to within moderate factors. -/
theorem lips (h : TameIso k l a x f) (d : Tiny l a (fun i => x' i - x i)) :
    ModBoth l a (fun i => f i (x' i) - f i (x i)) (fun i => x' i - x i) := by
  growth [d, h.tame.remainder d h.order, h.regular.apply (fun i => x' i - x i)]

theorem unique (h : TameIso k l a x f) (d : Tiny l a (fun i => x' i - x i))
    (he : ∀ᶠ i in l, f i (x' i) = f i (x i)) : x' =ᶠ[l] x := by
  growth [h.lips d, he]

open Metric

private theorem near_spec {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    [T1Space Y] [Zero Y] {f : X → Y} {x y : X} (h : ContinuousAt f x) (hy : f y = 0) :
    f (rootNear f x) = 0 ∧ dist (rootNear f x) x ≤ 2 * dist y x := by
  have : ∃ z, f z = 0 ∧ ∀ w, f w = 0 → dist z x ≤ 2 * dist w x := by
    rcases eq_or_ne (f x) 0 with h0 | h0
    · exact ⟨x, h0, fun _ _ => (dist_self x).trans_le (mul_nonneg zero_le_two dist_nonneg)⟩
    let s := {w | f w = 0}
    have hs : s.Nonempty := ⟨y, hy⟩
    have hp : 0 < infDist x s :=
      (infDist_pos_iff_notMem_closure hs).mp fun hx =>
        mem_closure_iff_frequently.mp hx (h.eventually_ne h0)
    obtain ⟨z, hz, hz'⟩ := (infDist_lt_iff hs).mp (lt_two_mul_self hp)
    refine ⟨z, hz, fun w hw => ?_⟩
    rw [dist_comm z, dist_comm w]
    exact hz'.le.trans (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hw) zero_le_two)
  rw [rootNear, dite_eq_left this]
  exact ⟨this.choose_spec.1, this.choose_spec.2 y hy⟩

private theorem fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X]
    (x : X) (f : X → X) {r : ℝ} (hx : dist (f x) x = r)
    (h : LipschitzOnWith ⟨1 / 2, by norm_num⟩ f (closedBall x (2 * r))) :
    ∃ y, dist y x ≤ 2 * r ∧ f y = y := by
  have hr : 0 ≤ r := dist_nonneg.trans_eq hx
  have xm := mem_closedBall_self (x := x) (mul_nonneg zero_le_two hr)
  have hm : Set.MapsTo f (closedBall x (2 * r)) (closedBall x (2 * r)) := by
    intro y hy
    have hxy : dist (f y) (f x) ≤ r := (h.dist_le_mul y hy x xm).trans (by
      change 1 / 2 * _ ≤ _
      rw [one_div, inv_mul_le_iff₀ zero_lt_two]
      exact hy)
    rw [mem_closedBall, two_mul]
    exact (dist_triangle _ (f x) _).trans (add_le_add hxy hx.le)
  have hc : ContractingWith ⟨1 / 2, by norm_num⟩ (hm.restrict _ _ _) :=
    ⟨show (1 : ℝ) / 2 < 1 by norm_num, fun u v => h u.2 v.2⟩
  obtain ⟨y, hy, hf, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc xm (edist_ne_top _ _)
  exact ⟨y, hy, hf⟩

variable [CompleteSpace E]

private theorem inverse_local {f : E → F} {x : E} {y : F} {C : F →L[ℝ] E} {r : ℝ}
    (hc : C.IsInvertible) (hr : ‖C (f x - y)‖ = r)
    (h : ∀ z ∈ closedBall x (2 * r), DifferentiableAt ℝ f z ∧
      ‖ContinuousLinearMap.id ℝ E - C ∘L fderiv ℝ f z‖ ≤ 1 / 2) :
    f (inverseNear f x y) = y ∧ dist (inverseNear f x y) x ≤ 2 * (2 * r) := by
  let g z := z - C (f z - y)
  have hg z hz : HasFDerivAt g (ContinuousLinearMap.id ℝ E - C ∘L fderiv ℝ f z) z :=
    (hasFDerivAt_id z).sub (C.hasFDerivAt.comp z ((h z hz).1.hasFDerivAt.sub_const _))
  obtain ⟨z, hz, hgz⟩ := fixed_point x g (r := r) (by
    rw [dist_comm, dist_eq_norm]
    unfold g
    rwa [sub_sub_cancel]) ((convex_closedBall x _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hg z hz).differentiableAt)
      (fun z hz => by rw [(hg z hz).fderiv]; exact (h z hz).2))
  have hz0 : f z - y = 0 := hc.injective (by rw [map_zero]; exact sub_eq_self.mp hgz)
  have hx := h x (mem_closedBall_self (mul_nonneg zero_le_two ((norm_nonneg _).trans_eq hr)))
  have hv := near_spec (hx.1.continuousAt.sub_const y) hz0
  exact ⟨sub_eq_zero.mp hv.1, hv.2.trans (mul_le_mul_of_nonneg_left hz zero_le_two)⟩

/-- Solve with a tiny displacement for targets with tiny residual. A contraction
on the ball scaled by the residual suffices. -/
theorem solve (h : TameIso k l a x f) {y : ι → F}
    (d : Tiny l a (fun i => y i - f i (x i))) :
    Tiny l a (fun i => inverseNear (f i) (x i) (y i) - x i) ∧
    ∀ᶠ i in l, f i (inverseNear (f i) (x i) (y i)) = y i := by
  let C i := (fderiv ℝ (f i) (x i)).inverse
  let r i := ‖C i (f i (x i) - y i)‖
  have hc : Moderate l a C := h.regular.moderate_inverse
  have hr : Tiny l a r := (hc.clm_apply_tiny d.symm).norm
  have hd : Tiny (micro l a x) (fun p => a p.1) (fun p =>
      ContinuousLinearMap.id ℝ E - C p.1 ∘L fderiv ℝ (f p.1) p.2) :=
    ((hc.comp_tendsto micro_fst).clm_comp_tiny
      (((h.tame.of_le h.order).fderiv.reindex micro_fst).tiny tiny_micro).symm).congr
        ((micro_fst.eventually h.regular.invertible).mono fun p hi => by
          simp only [Function.comp_apply, comp_sub, C, hi.inverse_comp_self])
  obtain ⟨n, hn⟩ := eventually_micro.mp ((h.tame.on_micro.diff h.pos).and
    (hd.norm.tendsto.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  have hr' : Tiny l a (fun i => 2 * r i) := by growth [hr]
  have hv : ∀ᶠ i in l, f i (inverseNear (f i) (x i) (y i)) = y i ∧
      dist (inverseNear (f i) (x i) (y i)) (x i) ≤ 2 * (2 * r i) :=
    ((h.regular.invertible.and hn).and (tiny_iff.mp hr' n)).mono fun i ⟨⟨hi, hni⟩, hr'i⟩ =>
      inverse_local hi.inverse rfl fun z hz =>
        hni z (closedBall_subset_closedBall ((le_abs_self _).trans hr'i) hz)
  have hv' := hv.mono fun _ => And.right
  exact ⟨by growth [hr, hv'], hv.mono fun _ => And.left⟩

theorem right (h : TameIso k l a x f) :
    ∀ᶠ p in micro l a (fun i => f i (x i)),
      f p.1 (inverseNear (f p.1) (x p.1) p.2) = p.2 :=
  ((h.reindex (micro_fst (x := fun i => f i (x i)))).solve (y := Prod.snd) tiny_micro).2

theorem back (h : TameIso k l a x f) :
    Tendsto (fun p => (p.1, inverseNear (f p.1) (x p.1) p.2))
      (micro l a (fun i => f i (x i))) (micro l a x) :=
  tendsto_micro.mpr ⟨micro_fst,
    ((h.reindex (micro_fst (x := fun i => f i (x i)))).solve (y := Prod.snd) tiny_micro).1⟩

theorem left_at (h : TameIso k l a x f) (d : Tiny l a (fun i => x' i - x i)) :
    ∀ᶠ i in l, inverseNear (f i) (x i) (f i (x' i)) = x' i :=
  let ⟨hd, he⟩ := h.solve (h.tame.tiny d h.pos)
  (h.move d).unique (hd.trans d.symm) he

theorem left (h : TameIso k l a x f) :
    ∀ᶠ p in micro l a x, inverseNear (f p.1) (x p.1) (f p.1 p.2) = p.2 :=
  (h.reindex micro_fst).left_at tiny_micro

theorem on_micro (h : TameIso k l a x f) :
    TameIso k (micro l a x) (fun p => a p.1) Prod.snd (fun p => f p.1) :=
  (h.reindex micro_fst).move tiny_micro

private theorem local_deriv {f : E → F} {g : F → E} {y : F}
    (hk : 1 ≤ k) (hf : ContDiffAt ℝ k f (g y)) (hi : (fderiv ℝ f (g y)).IsInvertible)
    (hl : ∀ᶠ z in 𝓝 (g y), g (f z) = z) (hy : f (g y) = y) :
    HasFDerivAt g (fderiv ℝ f (g y)).inverse y := by
  obtain ⟨e, he⟩ := hi
  have hd := hf.hasStrictFDerivAt (by exact_mod_cast Nat.ne_zero_of_lt hk)
  rw [← he] at hd
  rw [← he, inverse_equiv, ← hy]
  exact (hd.to_local_left_inverse hl).hasFDerivAt

/-- Tame local inverse theorem. Derivative formula and bootstrap. -/
@[elab_without_expected_type]
theorem inverse (h : TameIso k l a x f) :
    TameIso k l a (fun i => f i (x i)) (fun i => inverseNear (f i) (x i)) := by
  let y i := f i (x i)
  let g i := inverseNear (f i) (x i)
  let μ := micro l a y
  let D i z := (fderiv ℝ (f i) z).inverse
  let p := k - 1
  have hp : p + 1 = k := Nat.sub_add_cancel h.pos
  have hp1 : 1 ≤ p := Nat.le_sub_one_of_lt h.order

  have hd : ∀ᶠ t in μ, HasFDerivAt (g t.1) (D t.1 (g t.1 t.2)) t.2 :=
    ((h.back.eventually ((h.on_micro.tame.cd.and h.on_micro.regular.invertible).and
      (eventually_micro_nhds h.left))).and h.right).mono fun _ ⟨⟨⟨hf, hi⟩, hl⟩, hr⟩ =>
        local_deriv h.pos hf hi hl hr
  have hg : Moderate μ (fun t => a t.1) (fun t => g t.1 t.2) :=
    h.on_micro.source.comp_tendsto h.back
  have hD : Tame p l a x D :=
    (h.tame.of_le hp.le).fderiv.clm_inverse h.regular hp1

  have aux (n : ℕ) (hn : n ≤ k) : Tame n l a y g := by
    induction n with
    | zero =>
      refine Tame.zero_of ?_ hg
      refine (eventually_micro_nhds hd).mono fun _ ht => ?_
      rw [Nat.cast_zero, contDiffAt_zero]
      exact ⟨_, ht, fun _ hh => hh.continuousAt.continuousWithinAt⟩
    | succ n ih =>
      have hn' : n ≤ p := Nat.le_sub_one_of_lt hn
      have comp : Tame n l a y (fun i v => D i (g i v)) :=
        ⟨(ih (Nat.le_of_succ_le hn)).jet_micro.trans
          ((hD.of_le hn').jet_micro.reindex h.back)⟩
      refine Tame.of_fderiv ?_ (hd.mono fun _ hh => hh.differentiableAt)
        (hg.comp_tendsto tendsto_micro_self)
      exact comp.congr (hd.mono fun _ hh => hh.fderiv.symm)
  refine ⟨h.order, h.tame.moderate, aux k le_rfl, ?_⟩
  have hm := h.back.comp tendsto_micro_self
  exact (h.on_micro.regular.inverse.reindex hm).congr
    ((tendsto_micro_self.eventually hd).mono fun _ hh => hh.fderiv.symm)

end TameIso

namespace Tame

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {x : ι → E} {f : ι → E → F} {g : ι → F → E}
open Module

/-- A tame left inverse suffices for regularity. -/
theorem iso_of_left_inv (hf : Tame k l a x f)
    (hg : Tame 1 l a (fun i => f i (x i)) g)
    (hd : finrank ℝ E = finrank ℝ F)
    (hl : ∀ᶠ p in micro l a x, g p.1 (f p.1 p.2) = p.2)
    (hk : 2 ≤ k := by exact Nat.succ_le_succ (Nat.succ_pos _)) :
    TameIso k l a x f := by
  have hp := one_le_two.trans hk
  refine ⟨hk, hg.moderate.congr (tendsto_micro_self.eventually hl), hf,
    .of_left_inv hd (hf.of_le hp).fderiv.moderate hg.fderiv.moderate ?_⟩
  have he : ∀ᶠ i in l, g i ∘ f i =ᶠ[𝓝 (x i)] _root_.id :=
    eventually_micro_center hl
  filter_upwards [hf.diff hp, hg.diff, he] with i hi hgi hei
  rw [← fderiv_comp _ hgi hi, hei.fderiv_eq, fderiv_id]

theorem right_inv_of_left_inv (hf : Tame k l a x f)
    (hg : Tame 1 l a (fun i => f i (x i)) g)
    (hd : finrank ℝ E = finrank ℝ F)
    (hl : ∀ᶠ p in micro l a x, g p.1 (f p.1 p.2) = p.2)
    (hk : 2 ≤ k := by exact Nat.succ_le_succ (Nat.succ_pos _)) :
    ∀ᶠ p in micro l a (fun i => f i (x i)), f p.1 (g p.1 p.2) = p.2 := by
  have h := hf.iso_of_left_inv hg hd hl hk
  filter_upwards [h.right, h.back.eventually hl] with p hr hl'
  rw [hr] at hl'
  rwa [hl']

end Tame

/-! ## Partial derivatives -/

theorem partial_fderiv_left {u : E × F → G} {z : E × F} (h : DifferentiableAt ℝ u z) :
    fderiv ℝ (fun y => u (y, z.2)) z.1 =
      fderiv ℝ u z ∘L inl ℝ E F :=
  (h.hasFDerivAt.comp (f := fun y => (y, z.2)) z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv

theorem partial_fderiv_right {u : E × F → G} {z : E × F} (h : DifferentiableAt ℝ u z) :
    fderiv ℝ (fun y => u (z.1, y)) z.2 =
      fderiv ℝ u z ∘L inr ℝ E F :=
  (h.hasFDerivAt.comp (f := fun y => (z.1, y)) z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv

variable {w : ι → ℝ}
section
variable {p : ι → E × F} {f : ι → E × F → G}

@[elab_without_expected_type]
theorem Tame.section_left (h : Tame k l a p f w) (hp : Moderate l a p)
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a (fun i => (p i).1) (fun i y => f i (y, (p i).2)) w :=
  ((Tame.id hp.fst).prod (Tame.const hp.snd)).trans h hk

@[elab_without_expected_type]
theorem Tame.section_right (h : Tame k l a p f w) (hp : Moderate l a p)
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tame k l a (fun i => (p i).2) (fun i y => f i ((p i).1, y)) w :=
  ((Tame.const hp.fst).prod (Tame.id hp.snd)).trans h hk

@[elab_without_expected_type]
theorem Tame.partial_left (h : Tame (k + 1) l a p f w) :
    Tame k l a p
      (fun i z => fderiv ℝ (fun y => f i (y, z.2)) z.1) w :=
  (h.fderiv.bilin (.compL ℝ E _ _) (.const (.const (.inl ..)))).congr
    (h.on_micro.diff.mono fun _ hz => (partial_fderiv_left hz).symm)

@[elab_without_expected_type]
theorem Tame.partial_right (h : Tame (k + 1) l a p f w) :
    Tame k l a p
      (fun i z => fderiv ℝ (fun y => f i (z.1, y)) z.2) w :=
  (h.fderiv.bilin (.compL ℝ F _ _) (.const (.const (.inr ..)))).congr
    (h.on_micro.diff.mono fun _ hz => (partial_fderiv_right hz).symm)

end

/-! ## Inverse regularity transfer -/

namespace TameIso
variable {x : ι → E} {f : ι → E → F}

@[elab_without_expected_type]
theorem trans {g : ι → F → G} (hf : TameIso k l a x f)
    (hg : TameIso k l a (fun i => f i (x i)) g) :
    TameIso k l a x (fun i z => g i (f i z)) :=
  ⟨hf.order, hf.source, hf.tame.trans hg.tame hf.pos,
    (hg.regular.comp hf.regular).congr
      (((hf.tame.diff hf.pos).and (hg.tame.diff hg.pos)).mono fun i ⟨h, h'⟩ =>
        (fderiv_comp (x i) h' h).symm)⟩

theorem congr {f' : ι → E → F} (hf : TameIso k l a x f)
    (he : ∀ᶠ r in micro l a x, f r.1 r.2 = f' r.1 r.2) :
    TameIso k l a x f' :=
  ⟨hf.order, hf.source, hf.tame.congr he, hf.regular.congr
    ((eventually_micro_center he).mono fun _ h => EventuallyEq.fderiv_eq h)⟩

variable [CompleteSpace E]
variable {p : ι → G} {g : ι → G → E}

/-- Pull back tameness. No regularity on `g` needed besides taking the micro
tube into the micro tube. -/
theorem of_comp (hf : TameIso k l a x f)
    (hg : Tendsto (fun r => (r.1, g r.1 r.2)) (micro l a p) (micro l a x))
    (h : Tame k l a p (fun i z => f i (g i z))) :
    Tame k l a p g := by
  have d := (tendsto_micro.mp (hg.comp tendsto_micro_self)).2
  exact (hf.inverse.tame.comp h (hf.tame.tiny d hf.pos) hf.pos).congr
    (hg.eventually hf.left)

universe u

/-- Pull back a bound on differences. As with the forward rule,
tameness is needed to one more order. -/
theorem of_comp_sub {E F : Type u} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace E]
    {x : ι → E} {f : ι → E → F} {g g' : ι → G → E}
    (hf : TameIso (k + 1) l a x f)
    (mg : Tendsto (fun r => (r.1, g r.1 r.2)) (micro l a p) (micro l a x))
    (mg' : Tendsto (fun r => (r.1, g' r.1 r.2)) (micro l a p) (micro l a x))
    (h : Tame k l a p (fun i z => f i (g i z)))
    (hd : Tame k l a p (fun i z => f i (g' i z) - f i (g i z)) w)
    (hw : Tiny l a w) :
    Tame k l a p (fun i z => g' i z - g i z) w := by
  have d := (tendsto_micro.mp (mg.comp tendsto_micro_self)).2
  have ht := hf.inverse.tame.move (hf.tame.tiny d hf.pos)
  have hu := h.trans_sub ht hd hw (Nat.le_of_succ_le_succ hf.order)
  exact hu.congr (((mg'.eventually hf.left).and (mg.eventually hf.left)).mono
    fun _ ⟨e, e'⟩ => congrArg₂ (· - ·) e e')

end TameIso

theorem Tame.tendsto_of_tiny {p : ι → E} {f : ι → E → F} {x : ι → F}
    (h : Tame k l a p f) (d : Tiny l a (fun i => f i (p i) - x i))
    (hk : 1 ≤ k := by exact Nat.succ_pos _) :
    Tendsto (fun r => (r.1, f r.1 r.2)) (micro l a p) (micro l a x) := by
  rw [← micro_eq d]
  exact h.tendsto hk

/-! ## Triangular inversion -/

@[elab_without_expected_type]
theorem Moderate.clm_prod {A : ι → E →L[ℝ] F} {B : ι → E →L[ℝ] G}
    (ha : Moderate l a A) (hb : Moderate l a B) :
    Moderate l a (fun i => (A i).prod (B i)) :=
  (ha.prod hb).of_bound (.of_forall fun i => (opNorm_prod (A i) (B i)).le)

namespace ModIso

private theorem triangular_inv (A : E →L[ℝ] G) (C : E × F →L[ℝ] H)
    (ha : A.IsInvertible) (hc : (C ∘L inr ℝ E F).IsInvertible) :
    let f := (A ∘L fst ℝ E F).prod C
    let a := A.inverse ∘L fst ℝ G H
    let g := a.prod ((C ∘L inr ℝ E F).inverse ∘L (snd ℝ G H - (C ∘L inl ℝ E F) ∘L a))
    g ∘L f = .id .. ∧ f ∘L g = .id .. := by
  intro f a g
  have key (x : E) (y : F) : C (x, y) - C (x, 0) = (C ∘L inr ℝ E F) y := by
    rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]
    rfl
  constructor
  · apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    change (A.inverse (A x), (C ∘L inr ℝ E F).inverse
      (C (x, y) - C (A.inverse (A x), 0))) = (x, y)
    rw [ha.inverse_apply_self, key, hc.inverse_apply_self]
  · apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    apply Prod.ext (ha.self_apply_inverse x)
    exact sub_left_inj.mp ((key (A.inverse x) _).trans (hc.self_apply_inverse _))

/-- Lower triangular family. -/
@[elab_without_expected_type]
theorem triangular {A : ι → E →L[ℝ] G} {C : ι → E × F →L[ℝ] H}
    (ha : ModIso l a A) (hc : Moderate l a C)
    (hb : ModIso l a (fun i => C i ∘L inr ℝ E F)) :
    ModIso l a (fun i => (A i ∘L fst ℝ E F).prod (C i)) := by
  have hm := (ha.moderate.clm_comp (.const (fst ℝ E F))).clm_prod hc
  have hd := ha.moderate_inverse.clm_comp (.const (fst ℝ G H))
  have hm' := hd.clm_prod (hb.moderate_inverse.clm_comp
    ((Moderate.const (snd ℝ G H)).sub ((hc.clm_comp (.const (inl ℝ E F))).clm_comp hd)))
  exact of_inverse hm hm' ((ha.invertible.and hb.invertible).mono fun i ⟨e, e'⟩ =>
    triangular_inv (A i) (C i) e e')

end ModIso

/-! ## Implicit function theorem -/

/-- A regular tame family. The first argument is the parameter. -/
structure TameFamily (k : ℕ) (l : Filter ι) (a : ι → ℝ)
    (x : ι → E × F) (f : ι → E × F → G) : Prop where
  order : 2 ≤ k
  source : Moderate l a x
  tame : Tame k l a x f
  regular : ModIso l a (fun i => fderiv ℝ (fun z => f i ((x i).1, z)) (x i).2)

namespace TameFamily

variable {x x' : ι → E × F} {f : ι → E × F → G}

theorem pos (h : TameFamily k l a x f) : 1 ≤ k := one_le_two.trans h.order

@[elab_without_expected_type]
theorem reindex (h : TameFamily k l a x f) {κ : Type*} {p : κ → ι} {l' : Filter κ}
    (hp : Tendsto p l' l) :
    TameFamily k l' (a ∘ p) (x ∘ p) (f ∘ p) :=
  ⟨h.order, h.source.comp_tendsto hp, h.tame.reindex hp, h.regular.reindex hp⟩

theorem scale (h : TameFamily k l a x f) (hab : Subscale l a b) :
    TameFamily k l b x f :=
  ⟨h.order, h.source.scale hab, h.tame.scale hab, h.regular.scale hab⟩

@[elab_without_expected_type]
theorem fiber (h : TameFamily k l a x f) :
    TameIso k l a (fun i => (x i).2) (fun i z => f i ((x i).1, z)) :=
  ⟨h.order, h.source.snd, h.tame.section_right h.source h.pos, h.regular⟩

@[elab_without_expected_type]
theorem triangular (h : TameFamily k l a x f) {g : ι → E → H}
    (hg : TameIso k l a (fun i => (x i).1) g) :
    TameIso k l a x (fun i z => (g i z.1, f i z)) := by
  refine ⟨h.order, h.source,
    (((Tame.id h.source).fst.trans hg.tame h.pos).prod h.tame), ?_⟩
  have C := (h.tame.of_le h.order).fderiv.moderate
  have hd := h.tame.diff h.pos
  have hc := hg.regular.triangular C
    (h.regular.congr (hd.mono fun _ hi => partial_fderiv_right hi))
  exact hc.congr (((hg.tame.diff h.pos).and hd).mono fun i ⟨hi, hi'⟩ =>
    ((hi.hasFDerivAt.comp (x i) (fst ℝ E F).hasFDerivAt).prodMk hi'.hasFDerivAt).fderiv.symm)

@[elab_without_expected_type]
theorem augment (h : TameFamily k l a x f) :
    TameIso k l a x (fun i z => (z.1, f i z)) :=
  h.triangular (g := fun _ t => t) ⟨h.order, h.source.fst, .id h.source.fst,
    by simp only [fderiv_fun_id]; exact .id⟩

variable [CompleteSpace F]

theorem move (h : TameFamily k l a x f) (d : Tiny l a (fun i => x' i - x i)) :
    TameFamily k l a x' f :=
  ⟨h.order, by growth [d, h.source], h.tame.move d,
    h.regular.perturb ((h.tame.of_le h.order).partial_right.tiny d)⟩

theorem solve (h : TameFamily k l a x f)
    {y : ι → E × G} {r : ι → F}
    (dy : Tiny l a (fun i => y i - ((x i).1, f i (x i))))
    (dr : Tiny l a (fun i => r i - (x i).2)) :
    let g i := inverseNear (fun z => f i ((y i).1, z)) (r i) (y i).2
    Tiny l a (fun i => g i - (x i).2) ∧ ∀ᶠ i in l, f i ((y i).1, g i) = (y i).2 := by
  have d : Tiny l a (fun i => ((y i).1, r i) - x i) := dy.fst.prod dr
  obtain ⟨hd, he⟩ := (h.move d).fiber.solve (dy.snd.trans (h.tame.tiny d h.pos).symm)
  exact ⟨hd.trans dr, he⟩

variable [CompleteSpace E]

/-- Implicit function theorem, precomposed with any family of tame arguments and
allowing the reference point used to define the solution to vary in the tube.
See `TameFamily.solve` for the eventual equation. -/
@[elab_without_expected_type]
theorem implicit (h : TameFamily k l a x f)
    {p : ι → H} {y : ι → H → E × G} {r : ι → H → F}
    (hy : Tame k l a p y)
    (dy : Tiny l a (fun i => y i (p i) - ((x i).1, f i (x i))))
    (dr : Tiny (micro l a p) (fun t => a t.1) (fun t => r t.1 t.2 - (x t.1).2)) :
    Tame k l a p (fun i v =>
      inverseNear (fun z => f i ((y i v).1, z)) (r i v) (y i v).2) := by
  let g i v := inverseNear (fun z => f i ((y i v).1, z)) (r i v) (y i v).2
  suffices Tame k l a p (fun i v => ((y i v).1, g i v)) from this.snd
  have d := (tendsto_micro.mp (hy.tendsto_of_tiny dy h.pos)).2
  obtain ⟨hd, he⟩ := (h.reindex micro_fst).solve d dr
  apply h.augment.of_comp
  · exact tendsto_micro.mpr ⟨micro_fst, d.fst.prod hd⟩
  · exact hy.congr (he.mono fun _ hi => Prod.ext rfl hi.symm)

end TameFamily
end OAI.MathematicalPhysics.NewtonianGravity.One
