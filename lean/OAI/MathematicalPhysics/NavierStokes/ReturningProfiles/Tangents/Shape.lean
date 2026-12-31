module


public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Tangents.Paths
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Shape of the limit set (Paper V, Corollary 7.8)

The one- or two-parameter orbit in the description as `states` has
spanning discrete stabilizer, hence is a torus. Discreteness follows
immediately from the pose charts. The spanning property expresses
the return condition, twisting the period lattice in the second case
(infinite order).
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Tangents

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology

/-! ## Lattice orbit lemma -/

section
open Module

variable {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [TopologicalSpace X] [T2Space X]

omit [FiniteDimensional ℝ U] [NormedSpace ℝ U] in
private theorem range_homeo {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : U → X} {q : U → T} (hf : Continuous f) (hq : IsQuotientMap q)
    (h : ∀ x y, f x = f y ↔ q x = q y) :
    Nonempty (range f ≃ₜ T) := by
  have : Nonempty X := ⟨f 0⟩
  have hfq : Function.FactorsThrough f q := fun x y => (h x y).mpr
  obtain ⟨g, rfl⟩ := (Function.factorsThrough_iff f).mp hfq
  have hgi : Function.Injective g := by
    intro x y
    obtain ⟨x, rfl⟩ := hq.surjective x
    obtain ⟨y, rfl⟩ := hq.surjective y
    exact (h x y).mp
  rw [range_comp, hq.surjective.range_eq, image_univ]
  exact ⟨((hq.continuous_iff.mpr hf).isClosedEmbedding hgi).isEmbedding.toHomeomorph.symm⟩

-- Coordinates in a Z-basis, read modulo one: identifies the quotient with a torus.
private theorem quotient (L : Submodule ℤ U) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ q : U → Fin (finrank ℝ U) → UnitAddCircle, IsQuotientMap q ∧
      ∀ x y, x - y ∈ L ↔ q x = q y := by
  let b := finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
  let e := b.ofZLatticeBasis ℝ
  let q : (Fin (finrank ℝ U) → ℝ) → _ := Pi.map (fun _ x => (x : UnitAddCircle))
  have hq : IsQuotientMap q :=
    (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)).isQuotientMap
        (continuous_pi fun i => (AddCircle.continuous_mk' _).comp (continuous_apply i))
        (Function.Surjective.piMap fun _ => QuotientAddGroup.mk_surjective)
  refine ⟨q ∘ e.equivFun, hq.comp e.equivFunL.toHomeomorph.isQuotientMap, fun x y => ?_⟩
  have : x - y ∈ L ↔ x - y ∈ Submodule.span ℤ (range e) := by
    rw [show Submodule.span ℤ (range e) = L from b.ofZLatticeBasis_span ℝ]
  rw [this, Basis.mem_span_iff_repr_mem, funext_iff]
  apply forall_congr'; intro i
  change _ ↔ (↑(e.equivFun x i) : UnitAddCircle) = ↑(e.equivFun y i)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

/-- Lattice orbit lemma. The fiber relation of `f` is translation-invariant;
the zero fiber is discrete and contains enough periods to span the space. -/
theorem range_torus {f : U → X} (hf : Continuous f)
    (h : ∀ x y, f x = f y → ∀ z, f (z + x) = f (z + y))
    (hd : ∀ᶠ x in 𝓝 0, f x = f 0 → x = 0)
    (hs : Submodule.span ℝ {x | f x = f 0} = ⊤) :
    Nonempty (range f ≃ₜ (Fin (finrank ℝ U) → UnitAddCircle)) := by
  let S : AddSubgroup U := {
    carrier := {x | f x = f 0}
    zero_mem' := rfl
    add_mem' := by
      intro x y hx hy
      simpa only [mem_ofPred, add_zero, show f x = f 0 from hx] using h _ _ hy x
    neg_mem' := by
      intro x hx
      simpa using (h _ _ hx (-x)).symm }
  let L := AddSubgroup.toIntSubmodule S
  have : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_iff_mem_nhds]
    rintro _ rfl
    filter_upwards [continuous_subtype_val.continuousAt.eventually hd] with x hx
    exact Subtype.ext (hx x.property)
  have : IsZLattice ℝ L := ⟨hs⟩
  obtain ⟨q, hq, hL⟩ := quotient L
  apply range_homeo hf hq
  intro x y
  rw [← hL]; change _ ↔ f (x - y) = f 0
  constructor
  · intro hxy
    simpa [sub_eq_neg_add] using h _ _ hxy (-y)
  · intro hxy
    simpa using h _ _ hxy y

end

/-! ## Powers of a rotation -/

section
open Real

variable {g : O3}

theorem A_finite (h : IsOfFinOrder g) : A g = Subgroup.zpowers g :=
  SetLike.coe_injective <|
    (show ((Subgroup.zpowers g : Set O3)).Finite from
      Set.finite_coe_iff.mp h.finite_zpowers).isClosed.closure_eq

theorem axis (hg : O3.det g = 1) :
    ∃ a : R3, ‖a‖ = 1 ∧ ∃ θ : ℝ, expRot (θ • a) = g := by
  obtain ⟨v, rfl⟩ := exists_expRot hg
  obtain ⟨a, ha, e⟩ := exists_unit_dir v
  exact ⟨a, ha, ‖v‖, congrArg _ e⟩

variable {a : R3} {θ : ℝ}

theorem expRot_full (ha : ‖a‖ = 1) : expRot ((2 * π) • a) = 1 := by
  rw [expRot_smul ha]
  exact LinearIsometryEquiv.ext fun x => by simp [ISynth.turn]

/-- In infinite order the cyclic closure is the full circle subgroup:
pass to angles modulo 2π and use density of irrational rotations. -/
theorem A_axis (ha : ‖a‖ = 1) (hg : expRot (θ • a) = g) (hi : ¬ IsOfFinOrder g) :
    (A g : Set O3) = range (fun t : ℝ => expRot (t • a)) := by
  subst g
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  let m : AddCircle (2 * π) →+ Additive O3 :=
    QuotientAddGroup.lift _
      (.mk' (fun t => Additive.ofMul (expRot (t • a))) (expRot_smul_add a))
      (AddSubgroup.zmultiples_le.mpr (expRot_full ha))
  let f : AddCircle (2 * π) → O3 := m
  have fc : Continuous f :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      (by change Continuous (fun t : ℝ => expRot (t • a)); fun_prop)
  let x : AddCircle (2 * π) := θ
  have hz : addOrderOf x = 0 := by
    have : addOrderOf (m x) = 0 := addOrderOf_eq_zero_iff.mpr hi
    simpa [this] using addOrderOf_map_dvd m x
  have eq : (fun n : ℤ => expRot (θ • a) ^ n) = f ∘ (· • x) :=
    funext fun n => (map_zsmul m n x).symm
  change closure (range (fun n : ℤ => expRot (θ • a) ^ n)) = _
  rw [eq, range_comp, fc.isClosedMap.closure_image_eq_of_continuous fc,
    (AddCircle.denseRange_zsmul_iff.mpr hz).closure_range, image_univ]
  exact (QuotientAddGroup.mk_surjective.range_comp f).symm

end

/-! ## Shape of the limit set -/

section
open PoseGeometry Real Module

variable {f y : E} {T D : ℝ} {z : R3} {g : O3} {P : ProfileClass}
variable [SpaceTheory] [FlowTheory] [PoseGeometry]

omit [SpaceTheory] [FlowTheory] in
private theorem dimension (hy : y ∈ P.poses) (hm : P.Moving) : 4 ≤ dimH P.poses := by
  obtain ⟨_, s, hs, h⟩ := (coord_analytic hy).contDiffAt.exists_lipschitzOnWith
  have h0 : (P.coord y) '' (s ∩ P.poses) ∈ 𝓝 0 := by
    have hc : Tendsto (P.orbit y) (𝓝 0) (𝓝 y) :=
      by simpa only [ContinuousAt, orbit_zero hy] using (orbit_analytic hy).continuousAt
    filter_upwards [hc.eventually hs, coord_orbit hy] with x hx he
    exact ⟨_, ⟨hx, orbit_mem hy x⟩, he⟩
  have : dimH ((P.coord y) '' (s ∩ P.poses)) ≤ dimH P.poses :=
    (h.mono inter_subset_left).dimH_image_le.trans (dimH_mono inter_subset_right)
  rwa [dimH_of_mem_nhds h0, P.finrank_model, ProfileClass.b, ite_eq_left hm,
    Nat.cast_ofNat] at this

variable {V : Submodule ℝ ℝ}

omit [SpaceTheory] [FlowTheory] [PoseGeometry] in
private theorem spans (S : Submodule ℝ (V × ℝ)) (θ : V) (hD : 0 < D)
    (time : (-θ, D) ∈ S) (full : ∀ a : V, a.val = 2 * π → (a, 0) ∈ S) : S = ⊤ := by
  have angle (a : V) : (a, 0) ∈ S := by
    by_cases ha : a.val = 0
    · rw [show a = 0 from Subtype.ext ha]
      exact S.zero_mem
    let c := 2 * π / a.val
    have : c ≠ 0 := div_ne_zero (by positivity) ha
    apply (S.smul_mem_iff this).mp
    rw [Prod.smul_mk, smul_zero]
    exact full _ (div_mul_cancel₀ _ ha)
  apply eq_top_iff.mpr
  rintro ⟨a, t⟩ -
  have : (0, D) ∈ S := by simpa using S.add_mem (angle θ) time
  simpa [hD.ne', Prod.smul_mk] using S.add_mem (angle a) (S.smul_mem (t / D) this)

/-- Use only the angle parameters in `V` (zero subspace or whole
line), so A is represented by angles and the state set by a single orbit
map. The latter, locally, is just an injection J into a pose chart.
This gives both discreteness of periods and a dimension obstruction to
seeing all poses. -/
private theorem shape (hf : Tracks f (T, z, y)) (hy : y ∈ P.poses) (hm : P.Moving)
    (hD : Returns y D g) {a : R3} (ha : ‖a‖ = 1)
    (θ : V) (hg : expRot (θ.val • a) = g)
    (axis : (A g : Set O3) = range (fun t : V => expRot (t.val • a))) :
    states f T z ⊂ P.poses ∧
    Nonempty (limits f T z ≃ₜ (Fin (finrank ℝ V + 1) → UnitAddCircle)) := by
  have h := P.returning hy
  let u (p : V × ℝ) := rotate (expRot (p.1.val • a)) (F p.2 y)
  have uz : u 0 = y := by simp [u]
  have e : states f T z = range u := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨Q, hQ, t, -, rfl⟩ := (mem_states_iff hf hD _).mp hx
      obtain ⟨s, rfl⟩ := axis.subset hQ
      exact ⟨(s, t), rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact mem_states hf hD (axis.symm.subset ⟨_, rfl⟩) _
  let J : V × ℝ →ₗ[ℝ] P.Model :=
    { toFun := fun p => (p.1.val • a, ⟨p.2, by simp [ProfileClass.phase, hm]⟩)
      map_add' := fun _ _ => Prod.ext (add_smul ..) rfl
      map_smul' := fun _ _ => Prod.ext (mul_smul ..) rfl }
  have Jd : ContDiff ℝ 1 J := J.toContinuousLinearMap.contDiff
  have add (p q) : u (q + p) = P.orbit (u p) (J q) := by
    dsimp [u, J, ProfileClass.orbit]
    rw [expRot_smul_add, add_comm q.2, h.F_add, (h.shift _).F_rotate, rotate_rotate]
  have mem (p) : u p ∈ P.poses := orbit_mem hy (J p)
  have ud : ContDiff ℝ 1 u := by
    apply contDiff_iff_contDiffAt.mpr; intro p
    have : ContDiffAt ℝ 1 (P.orbit (u p)) (J (p - p)) := by
      simpa using (orbit_analytic (mem p)).contDiffAt
    convert this.comp p (Jd.comp (contDiff_id.sub contDiff_const)).contDiffAt using 1
    funext q
    change u q = P.orbit (u p) (J (q - p))
    rw [← add, sub_add_cancel]
  constructor
  · rw [e]
    refine ⟨range_subset_iff.mpr mem, fun sub => ?_⟩
    have := (dimension hy hm).trans ((dimH_mono sub).trans (ud.differentiable (by simp)).dimH_range_le)
    have r : finrank ℝ (V × ℝ) ≤ 2 := by simpa using V.finrank_le
    have : 4 ≤ finrank ℝ (V × ℝ) := by exact_mod_cast this
    omega
  suffices home : Nonempty (states f T z ≃ₜ (Fin (finrank ℝ V + 1) → UnitAddCircle)) from
    ⟨(states_homeo hf).some.trans home.some⟩
  rw [e, show finrank ℝ V + 1 = finrank ℝ (V × ℝ) by simp]
  apply range_torus ud.continuous
  · intro p q hp r
    rw [add, add, hp]
  · have tend : Tendsto J (𝓝 0) (𝓝 0) := J.map_zero ▸ Jd.continuous.continuousAt
    filter_upwards [tend.eventually (coord_orbit hy)] with p hp hu
    have hJ : J p = 0 := by
      rw [← hp, show P.orbit y (J p) = y from hu.trans uz, coord_self hy]
    have ha' : a ≠ 0 := by intro e; simp [e] at ha
    exact Prod.ext (Subtype.ext ((smul_eq_zero.mp (congrArg Prod.fst hJ)).resolve_right ha'))
      (congrArg (fun q : P.Model => q.2.val) hJ)
  · apply spans _ θ hD.1
    · refine Submodule.subset_span ?_
      simp [u, neg_smul, expRot_neg, hg, hD.2]
    · intro t ht
      refine Submodule.subset_span ?_
      simp [u, ht, expRot_full ha]

omit [PoseGeometry] in
theorem pure_return (hy : IsReturning y) (hD : Returns y D g) (hg : IsOfFinOrder g) :
    ∃ s > 0, F s y = y := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  exact ⟨n * D, mul_pos (by positivity) hD.1, by simpa [he] using hD.int_mul hy n⟩

/-- Finite-order case. -/
theorem limits_circle (hf : Tracks f (T, z, y)) (hy : y ∈ P.poses) (hm : P.Moving)
    (hD : Returns y D g) (hg : IsOfFinOrder g) :
    states f T z ⊂ P.poses ∧ Nonempty (limits f T z ≃ₜ UnitAddCircle) := by
  obtain ⟨s, hs, he⟩ := pure_return (P.returning hy) hD hg
  have hr : Returns y s 1 := ⟨hs, by simpa⟩
  have axis : (A 1 : Set O3) = range (fun t : (⊥ : Submodule ℝ ℝ) =>
      expRot (t.val • unitVec 0)) := by
    simp [A_finite, range_unique,
      show (default : (⊥ : Submodule ℝ ℝ)) = 0 from Subsingleton.elim ..]
  have := shape hf hy hm hr (by simp) 0 (by simp) axis
  rw [finrank_bot, zero_add] at this
  exact ⟨this.1, ⟨this.2.some.trans (Homeomorph.funUnique ..)⟩⟩

/-- Infinite-order case. -/
theorem limits_torus (hf : Tracks f (T, z, y)) (hy : y ∈ P.poses) (hm : P.Moving)
    (hD : Returns y D g) (hd : O3.det g = 1) (hg : ¬ IsOfFinOrder g) :
    states f T z ⊂ P.poses ∧ Nonempty (limits f T z ≃ₜ UnitAddCircle × UnitAddCircle) := by
  obtain ⟨a, ha, θ, e⟩ := axis hd
  have axis : (A g : Set O3) = range (fun t : (⊤ : Submodule ℝ ℝ) =>
      expRot (t.val • a)) := by
    rw [A_axis ha e hg]
    ext Q; simp [mem_range, Subtype.exists]
  have := shape (V := ⊤) hf hy hm hD ha ⟨θ, trivial⟩ e axis
  rw [finrank_top, finrank_self] at this
  exact ⟨this.1, ⟨this.2.some.trans Homeomorph.finTwoArrow⟩⟩

/-- All return times, even with improper rotations, are commensurate. -/
private theorem periods_all (hy : y ∈ P.poses) (hm : P.Moving) :
    ∃ d > (0 : ℝ), ∀ {t R}, F t y = rotate R y → ∃ k : ℤ, t = k * d := by
  obtain ⟨d, hd, hp⟩ := periods hy hm
  refine ⟨d / 2, by positivity, ?_⟩
  intro t R hr
  have hdet : O3.det (R * R) = 1 := by
    rw [map_mul]; rcases O3.det_sign R with h | h <;> simp [h]
  have h := P.returning hy
  obtain ⟨k, hk⟩ := (hp (t + t)).mp
    ⟨_, hdet, by rw [h.F_add, hr, h.F_rotate, hr, rotate_rotate]⟩
  simp only [zsmul_eq_mul] at hk
  exact ⟨k, by linarith⟩

/-- The shape dichotomy is independent of the return. -/
theorem finite_iff (hy : y ∈ P.poses) (hm : P.Moving) (hD : Returns y D g) :
    IsOfFinOrder g ↔ ∃ s > 0, F s y = y := by
  have h := P.returning hy
  refine ⟨pure_return h hD, ?_⟩
  rintro ⟨s, hs, e⟩
  have hr : Returns y s 1 := ⟨hs, by simpa⟩
  obtain ⟨d, -, hp⟩ := periods_all hy hm
  obtain ⟨j, hj⟩ := hp hD.2
  obtain ⟨k, hk⟩ := hp hr.2
  have h0 : k ≠ 0 := by intro he; simp [he] at hk; exact hs.ne' hk
  by_contra hg
  -- A common multiple k*D = j*s gives g^k in the rotation stabilizer.
  -- If g has infinite order this contradicts finiteness of the stabilizer.
  have hi : Function.Injective (fun n : ℤ => g ^ (n * k)) := fun _ _ e =>
    mul_right_cancel₀ h0 (injective_zpow_iff_not_isOfFinOrder.mpr hg e)
  refine (infinite_range_of_injective hi) ((finite_stabilizer hy).subset ?_)
  rintro _ ⟨n, rfl⟩
  change rotate (g ^ (n * k)) y = y
  have hc : ((n * k : ℤ) : ℝ) * D = ((n * j : ℤ) : ℝ) * s := by
    rw [hj, hk]; push_cast; ring
  rw [← hD.int_mul h, hc, hr.int_mul h, one_zpow, rotate_one]

end

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Tangents
