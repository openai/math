module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorBisector
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Baire.LocallyCompactRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries

/-! # Generic collisions (Beam.4)

* Small null deformations of the legs lift to labels.
* Genericity via Baire in the space of regular collisions.
  The variation argument varies just two legs. Given a third null vector
  pairing nontrivially with both, use a reflection with normal approaching
  the projection of that vector off the pair-plane, up to scale. Thus
  every integer combination with unequal coefficients at the pair has
  an arbitrarily small variation detected by that vector.
* Explicit cubic in center-of-momentum form.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology
local notation "B" => (Mat.bil (mink 3))

/-! ## Regular collisions and lifting -/

namespace Label

/-- A null covector near the label gives a nearby label, with smooth dependence. -/
def steer (L : Label) (x : X 4) : Label :=
  let R := Mat.bisector L.dir (bearing x)
  ⟨R.mv L.dir, -x 0, R.mv L.e₁, R.mv L.e₂⟩

namespace Ok
variable {L : Label} (h : L.Ok)
include h

theorem steer_cov : L.steer L.cov = L := by
  simp [steer, h.bearing_cov, Mat.bisector_self]

theorem steer_diff : DifferentiableAt ℝ (steer L) L.cov := by
  have f : CAt ⊤ (fun p => Mat.bisector p.1 p.2) (L.dir, bearing L.cov) := by
    rw [h.bearing_cov]
    exact Mat.bisector_smooth h.dir_ne_zero h.dir_double
  have r := ContDiffAt.comp L.cov f (contDiffAt_const.prodMk h.smooth_bearing)
  have aux (v : X 3) :
      DifferentiableAt ℝ (fun x => (Mat.bisector L.dir (bearing x)).mv v) L.cov :=
    (CAt.mv r contDiffAt_const).differentiableAt (by simp)
  have z : DifferentiableAt ℝ (fun x : X 4 => -x 0) L.cov := by fun_prop
  exact isometryEquiv.symm.differentiableAt.comp _
    ((aux _).prodMk (z.prodMk ((aux _).prodMk (aux _))))

theorem steer_ok : ∀ᶠ x in 𝓝 L.cov, B x x = 0 → (L.steer x).Ok ∧ (L.steer x).cov = x := by
  have e : Tendsto (fun x => L.dir + bearing x) (𝓝 L.cov) (𝓝 (L.dir + L.dir)) := by
    simpa [h.bearing_cov] using
      (tendsto_const_nhds (x := L.dir)).add h.smooth_bearing.continuousAt.tendsto
  have hx : ∀ᶠ x in 𝓝 L.cov, x 0 < 0 :=
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds (neg_neg_of_pos h.freq_pos))
  filter_upwards [hx, e.eventually_ne h.dir_double] with x hx sep null
  let R := Mat.bisector L.dir (bearing x)
  have rot : R.IsRot := ⟨Mat.bisector_orth .., Mat.bisector_det h.dir_ne_zero sep⟩
  refine ⟨⟨neg_pos.mpr hx, ?_⟩, ?_⟩
  · have : (L.steer x).rows = L.rows.mm R.tp := by
      funext i j
      change _ = L.rows i ⬝ᵥ R j
      rw [dotProduct_comm]
      fin_cases i <;> rfl
    rw [this]; exact h.2.mm rot.tp
  · change X.cons (- -x 0) ((-x 0) • (Mat.bisector _ _).mv L.dir) = _
    rw [Mat.bisector_mv (h.len_dir.trans (len_bearing null hx).symm), bearing,
      smul_inv_smul₀ (neg_pos.mpr hx).ne', neg_neg, X.cons_tail]

end Ok
end Label

namespace Collision

open Far
variable {n : ℕ}

/-- Lift near a regular collision from signed legs to labeled collisions.
Also used in Star (we'll need differentiability for the modulus of continuity). -/
def adjust (P : Collision n) (x : RayId n → X 4) : Collision n :=
  ofLegs (fun i => (P.atLeg i).steer (sgn i • x i))

/-- Open part of regularity. -/
def Apart (P : Collision n) : Prop :=
  (n = 3 ∨ n = 4) ∧ (∀ i, 0 < (P.atLeg i).freq) ∧
    ∀ i j, i ≠ j → (P.atLeg i).dir ≠ (P.atLeg j).dir

theorem open_apart : IsOpen {P : Collision n | P.Apart} := by
  rw [isOpen_iff_mem_nhds]
  intro P h
  change ∀ᶠ Q in 𝓝 P, Q.Apart
  simp only [Apart, eventually_and, eventually_all]
  refine ⟨Eventually.of_forall fun _ => h.1, fun i => ?_, fun i j ne => ?_⟩
  · exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds (h.2.1 i)
  · exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds (h.2.2 i j ne)

private theorem sgn_sgn (i : RayId n) (x : X 4) : sgn i • sgn i • x = x := by
  rcases sgn_cases i with e | e <;> simp [e]

private theorem pull_diff (P : Collision n) (i : RayId n) :
    DifferentiableAt ℝ (fun x => sgn i • x i) P.leg := by
  simp_rw [← Int.cast_smul_eq_zsmul ℝ]
  fun_prop

namespace Ok
variable {P : Collision n} (h : P.Ok)
include h

theorem apart : P.Apart := ⟨h.arity, fun _ => (h.atLeg _).freq_pos, fun _ _ => h.dir_ne⟩

theorem adjust_leg : P.adjust P.leg = P := by
  refine ext_leg fun i => ?_
  rw [adjust, atLeg_ofLegs, leg, sgn_sgn, (h.atLeg i).steer_cov]

theorem adjust_diff : DifferentiableAt ℝ P.adjust P.leg := by
  have one (i) : DifferentiableAt ℝ (fun x => (P.adjust x).atLeg i) P.leg := by
    simp_rw [adjust, atLeg_ofLegs]
    apply DifferentiableAt.comp (g := (P.atLeg i).steer) _ _ (pull_diff P i)
    simpa only [leg, sgn_sgn] using (h.atLeg i).steer_diff
  have hd : DifferentiableAt ℝ (fun x => (P.adjust x).leaf) P.leg :=
    differentiableAt_pi.mpr fun j => one (some j)
  exact isometryEquiv.symm.differentiableAt.comp _ (hd.prodMk (one none))

theorem adjust_ok :
    ∀ᶠ x in 𝓝 P.leg, (∀ i, B (x i) (x i) = 0) → ∑ i, x i = 0 →
      (P.adjust x).Ok ∧ (P.adjust x).leg = x := by
  have ha := h.adjust_diff.continuousAt.eventually (open_apart.mem_nhds
    (show P.adjust P.leg ∈ {Q | Apart Q} from h.adjust_leg.symm ▸ h.apart))
  have hb (i : RayId n) :
      ∀ᶠ x in 𝓝 P.leg, B (x i) (x i) = 0 →
        ((P.adjust x).atLeg i).Ok ∧ (P.adjust x).leg i = x i := by
    have ct := (pull_diff P i).continuousAt.tendsto
    simp only [leg, sgn_sgn] at ct
    filter_upwards [ct.eventually (h.atLeg i).steer_ok] with x hx hn
    have hx' := hx (by rw [← Int.cast_smul_eq_zsmul ℝ, Mat.bil_smul_left, Mat.bil_smul_right,
      hn, smul_zero, smul_zero])
    rw [leg, adjust, atLeg_ofLegs, hx'.2, sgn_sgn]
    exact ⟨hx'.1, rfl⟩
  filter_upwards [ha, eventually_all.mpr hb] with x a b hn hs
  have e := funext (fun i => (b i (hn i)).2)
  exact ⟨ok_iff _ |>.mpr ⟨h.arity, fun i => (b i (hn i)).1, a.2.2, by rw [e, hs]⟩, e⟩
end Ok

theorem locallyClosed : IsLocallyClosed {P : Collision n | P.Ok} := by
  have e : {P : Collision n | P.Ok} =
      {P | Apart P} ∩
      ((⋂ i, {P | (atLeg P i).rows.IsRot}) ∩ {P | ∑ i, leg P i = 0}) := by
    ext P
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨h.apart, fun i => (h.atLeg i).2, h.sum_leg⟩
    · exact fun h => (ok_iff _).mpr
        ⟨h.1.1, fun i => ⟨h.1.2.1 i, h.2.1 i⟩, h.1.2.2, h.2.2⟩
  rw [e]
  refine ⟨_, _, open_apart, ?_, rfl⟩
  refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_eq (by fun_prop) continuous_const)
  exact Mat.IsRot.isClosed.preimage (Label.continuous_rows.comp (continuous_atLeg i))

end Collision

namespace Far
open scoped Entries

/-! ## Two-leg variation -/

theorem mink_comm (x y : X 4) : B x y = B y x := by entries (defs := [mink])

@[fun_prop]
theorem continuous_mink {α : Type*} [TopologicalSpace α] {f g : α → X 4}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => B (f x) (g x)) :=
  have h := Mat.smooth_bil.continuous.comp
    ((continuous_const (y := mink 3)).prodMk (hf.prodMk hg))
  h

namespace Density

/-- Project a null vector off two others. -/
theorem transverse {x y z : X 4} (hx : B x x = 0) (hy : B y y = 0) (hz : B z z = 0)
    (p : B x y ≠ 0) (q : B x z ≠ 0) (r : B y z ≠ 0) :
    ∃ e : X 4, B x e = 0 ∧ B y e = 0 ∧ B z e ≠ 0 ∧ B e e ≠ 0 := by
  let e := B x y • z - B y z • x - B x z • y
  have eq (w) : B e w = B x y * B z w - B y z * B x w - B x z * B y w := by
    simp only [e, Mat.bil_sub_left, Mat.bil_smul_left, smul_eq_mul]
  have a : B x e = 0 := by rw [mink_comm, eq, hx, mink_comm y x, mink_comm z x]; ring
  have b : B y e = 0 := by rw [mink_comm, eq, hy, mink_comm z y]; ring
  have c : B z e = -2 * B x z * B y z := by rw [mink_comm, eq, hz]; ring
  have nz : B z e ≠ 0 := c.trans_ne (mul_ne_zero (mul_ne_zero (by norm_num) q) r)
  refine ⟨e, a, b, nz, ?_⟩
  rw [eq, a, b, mul_zero, mul_zero, sub_zero, sub_zero]
  exact mul_ne_zero p nz

private theorem square {x : X 4} (hx : B x x = 0) (y : X 4) (t : ℝ) :
    B (x + t • y) (x + t • y) = t * (2 * B x y + t * B y y) := by
  simp only [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_smul_left, Mat.bil_smul_right,
    smul_eq_mul, hx, mink_comm y x]
  ring

/-- Vary two legs together by a reflection. The normal is close to e
(transverse projection); the variation is small but detected by z. -/
theorem variation {x y z : X 4} (hx : B x x = 0) (hy : B y y = 0) (hz : B z z = 0)
    (p : B x y ≠ 0) (q : B x z ≠ 0) (r : B y z ≠ 0)
    {c : ℝ} (hc : c ≠ 0)
    {P : X 4 → Prop} (hP : ∀ᶠ d in 𝓝 (0 : X 4), P d) :
    ∃ d, P d ∧ B (x + d) (x + d) = 0 ∧ B (y - d) (y - d) = 0 ∧
      B z (c • d) ≠ 0 ∧ B (z + c • d) (z + c • d) ≠ 0 := by
  obtain ⟨e, a, b, u, v⟩ := transverse hx hy hz p q r
  -- Normal f perpendicular to x+y. Reflection gives variation
  -- s*f for x and -s*f for y.
  let f (t : ℝ) := e + t • (x - y)
  have cf : Continuous f := by unfold f; fun_prop
  have f0 : f 0 = e := by simp [f]
  have cb : Continuous (fun t => B (f t) (f t)) := continuous_mink cf cf
  let s (t : ℝ) := 2 * t * B x y / B (f t) (f t)
  have cs : ContinuousAt s 0 :=
    ContinuousAt.div (by fun_prop) cb.continuousAt (by simpa [f0] using v)
  have cd : Tendsto (fun t => s t • f t) (𝓝 0) (𝓝 0) := by
    simpa [s] using cs.tendsto.smul cf.continuousAt.tendsto
  -- Both z-tests stay nonzero after factoring out c*s (limit is
  -- a nonzero multiple of B z e).
  have nz := (continuous_mink (continuous_const (y := z)) cf).continuousAt (x := 0)
  have nz' : ContinuousAt (fun t => 2 * B z (f t) + c * s t * B (f t) (f t)) 0 :=
    (continuousAt_const.mul nz).add ((continuousAt_const.mul cs).mul cb.continuousAt)
  -- Now choose small nonzero t (prove the goal eventually).
  apply (eventually_const (f := 𝓝[≠] (0 : ℝ))).mp
  rw [eventually_nhdsWithin_iff]
  filter_upwards [cd.eventually hP,
    cb.continuousAt.eventually_ne (by simpa [f0] using v),
    nz.eventually_ne (by simpa [f0] using u),
    nz'.eventually_ne (show _ ≠ 0 by simp [f0, s, u])] with t hPd hf hz₁ hz₂ ht
  have hs : s t ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht) p) hf
  have sf : s t * B (f t) (f t) = 2 * t * B x y := div_mul_cancel₀ _ hf
  refine ⟨s t • f t, hPd, ?_, ?_, ?_, ?_⟩
  · have : B x (f t) = -(t * B x y) := by simp [f, Mat.bil_add_right, Mat.bil_smul_right,
      Mat.bil_sub_right, a, hx]
    rw [square hx, this, sf]; ring
  · have : B y (f t) = t * B x y := by simp [f, Mat.bil_add_right, Mat.bil_smul_right,
      Mat.bil_sub_right, b, hy, mink_comm y x]
    rw [sub_eq_add_neg, ← neg_smul, square hy, this, neg_mul _ (B _ _), sf]; ring
  · rw [Mat.bil_smul_right, Mat.bil_smul_right]
    exact mul_ne_zero hc (mul_ne_zero hs hz₁)
  · rw [smul_smul, square hz]
    exact mul_ne_zero (mul_ne_zero hc hs) hz₂

variable {n : ℕ}

abbrev Space (n : ℕ) := ↥({P : Collision n | P.Ok})

local instance : LocallyCompactSpace (Space n) :=
  Collision.locallyClosed.locallyCompactSpace

/-- Perturb in every open subset of the regular collision space. -/
theorem vary {P : Space n} {U} (hU : U ∈ 𝓝 P)
    {c : RayId n → ℤ} {i j} (hc : c i ≠ c j)
    {z : X 4} (hz : B z z = 0)
    (q : B (P.val.leg i) z ≠ 0) (r : B (P.val.leg j) z ≠ 0) :
    ∃ Q : Space n, Q ∈ U ∧ (∀ k, k ≠ i → k ≠ j → Q.val.leg k = P.val.leg k) ∧
      ∃ d, Q.val.comb c = P.val.comb c + d ∧
        B z d ≠ 0 ∧ B (z + d) (z + d) ≠ 0 := by
  have h : P.val.Ok := P.property
  have ne : i ≠ j := fun e => hc (congrArg c e)
  obtain ⟨V, hV, sub⟩ := (mem_nhds_subtype _ _ _).mp hU
  -- A perturbation transferring d from leg j to leg i; the variation
  -- in total momentum of the combination is (c_i − c_j) times d.
  let f (d : X 4) (k : RayId n) := P.val.leg k + (if k = i then d else 0) -
    (if k = j then d else 0)
  have cf : Tendsto f (𝓝 0) (𝓝 P.val.leg) := by
    have cf : Continuous f := by
      refine continuous_pi fun k => ?_
      unfold f
      split_ifs <;> fun_prop
    have e : f 0 = P.val.leg := by funext; simp [f]
    exact e ▸ cf.continuousAt (x := 0)
  have cq := h.adjust_diff.continuousAt.tendsto
  rw [h.adjust_leg] at cq
  have hn : (c i : ℝ) - c j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hc)
  -- Find the perturbation; ad and hv say we can lift it in the neighborhood.
  obtain ⟨d, ⟨ad, hv⟩, dx, dy, dz, ds⟩ :=
    variation (h.leg_null _) (h.leg_null _) hz (h.leg_pair ne) q r hn
      (cf.eventually (h.adjust_ok.and (cq.eventually hV)))
  have hf (k) : B (f d k) (f d k) = 0 := by
    by_cases ki : k = i
    · simpa [f, ki, ne] using dx
    by_cases kj : k = j
    · simpa [f, kj, ne.symm] using dy
    simp [f, ki, kj, h.leg_null]
  obtain ⟨ho, e⟩ := ad hf (by simp [f, Finset.sum_sub_distrib, Finset.sum_add_distrib, h.sum_leg])
  refine ⟨⟨_, ho⟩, sub hv, ?_, _, ?_, dz, ds⟩
  · intro k ki kj
    simp [e, f, ki, kj]
  · simp only [Collision.comb, e]
    simp only [f, smul_sub, smul_add, smul_ite, smul_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_smul,
      Int.cast_smul_eq_zsmul, add_sub_assoc]

/-! ## Baire

Treat a family of disjoint collisions simultaneously.
On a dense set of families, all Minkowski zeros (of the forms in
`Generic`) are stable. Thus they persist through small variations.
Applying `vary` to just two legs with unequal coefficients away from
the leg of a putative unexpected orthogonality, we rule this out.
This also rules out nullity without a single-harmonic reduction:
now vary with the putative null vector itself in place of the leg.
-/

lemma stable {Y ι : Type} [TopologicalSpace Y] [BaireSpace Y] [Countable ι]
    (s : ι → Set Y) (h : ∀ i, IsClosed (s i)) :
    Dense {y | ∀ i, y ∈ s i → s i ∈ 𝓝 y} := by
  have d : Dense (⋂ i, (frontier (s i))ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
      (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (h i)))
  exact d.mono fun y hy i hi => mem_interior_iff_mem_nhds.mp
    (by rw [← self_sdiff_frontier]; exact ⟨hi, Set.mem_iInter.mp hy i⟩)

variable {I : Type}

/-- Coefficients constant on each row except for one leg `u`.
Equivalently a single harmonic modulo the collision relations. -/
def One (c : I → RayId n → ℤ) (u : I × RayId n) : Prop :=
  ∀ k, ∃ a, ∀ j, (k, j) ≠ u → c k j = a

def leg (P : I → Space n) (u : I × RayId n) := (P u.1).val.leg u.2

variable [Fintype I]

def M (P : I → Space n) (c : I → RayId n → ℤ) := ∑ k, (P k).val.comb (c k)

structure Generic (P : I → Space n) : Prop where
  orth u c : B (leg P u) (M P c) = 0 → One c u
  sq c : B (M P c) (M P c) = 0 → ∃ u, One c u

/-- If the combination doesn't reduce to leg u, some row has two
different coefficients off u. Thus we can use `vary` keeping u fixed. -/
lemma detect {P : I → Space n} {U} (hU : U ∈ 𝓝 P) {c} {u} (hc : ¬ One c u)
    {z} (hz : B z z = 0) (pair : ∀ v ≠ u, B (leg P v) z ≠ 0) :
    ∃ Q ∈ U, leg Q u = leg P u ∧ ∃ d, M Q c = M P c + d ∧
      B z d ≠ 0 ∧ B (z + d) (z + d) ≠ 0 := by
  classical
  unfold One at hc
  push Not at hc
  obtain ⟨k, hc⟩ := hc
  obtain ⟨j, hj, _⟩ := hc 0
  obtain ⟨i, hi, ne⟩ := hc (c k j)
  have t : Tendsto (Function.update P k) (𝓝 (P k)) (𝓝 P) := by
    have : Continuous (Function.update P k) := by fun_prop
    simpa using this.continuousAt (x := P k) |>.tendsto
  obtain ⟨R, hR, hl, d, hd, g⟩ := vary (t hU) ne hz (pair (k, i) hi) (pair (k, j) hj)
  refine ⟨Function.update P k R, hR, ?_, d, ?_, g⟩
  · obtain ⟨l, a⟩ := u
    by_cases e : l = k
    · subst l
      simpa [leg] using hl a (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    · simp [leg, e]
  · rw [add_comm _ d, ← sub_eq_iff_eq_add]
    rw [M, M, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · rw [Function.update_self, hd, add_sub_cancel_left]
    · intro l _ e
      rw [Function.update_of_ne e, sub_self]

/-- Joint genericity is dense among families of collisions with
all directions distinct. -/
theorem family [Nonempty I] (P : I → Space n)
    (sep : ∀ k l, k ≠ l → ∀ i j, ((P k).val.atLeg i).dir ≠ ((P l).val.atLeg j).dir)
    {ε} (hε : 0 < ε) :
    ∃ Q : I → Space n, Generic Q ∧ ∀ i, dist (Q i) (P i) < ε := by
  let tests : (I → RayId n → ℤ) × Option (I × RayId n) → Set (I → Space n)
    | (c, some u) => {Q | B (leg Q u) (M Q c) = 0}
    | (c, none) => {Q | B (M Q c) (M Q c) = 0}
  have closed : ∀ i, IsClosed (tests i) := by
    rintro ⟨c, _|u⟩ <;> exact isClosed_eq (by simp only [M, leg]; fun_prop) continuous_const
  have ok (k) : (P k).val.Ok := (P k).property
  have pair : ∀ᶠ Q in 𝓝 P, ∀ u v, u ≠ v → B (leg Q u) (leg Q v) ≠ 0 := by
    simp only [eventually_all]
    rintro ⟨k, i⟩ ⟨l, j⟩ ne
    have ct : Continuous fun Q : I → Space n => B (leg Q (k, i)) (leg Q (l, j)) := by
      unfold leg; fun_prop
    apply ct.continuousAt.eventually_ne
    by_cases e : k = l
    · subst l; exact (ok k).leg_pair (by rintro rfl; contradiction)
    · exact (ok k).leg_pair_of_dir_ne (ok l) (sep k l e i j)
  obtain ⟨Q, h, p, q⟩ := (stable tests closed).inter_nhds_nonempty
    (pair.and (Metric.ball_mem_nhds P hε))
  -- Rule out a bad orthogonality, by stability and detect with z = leg u.
  have orth (u c) (e : B (leg Q u) (M Q c) = 0) : One c u := by
    by_contra hc
    have z : B (leg Q u) (leg Q u) = 0 := Collision.Ok.leg_null (Q u.1).property u.2
    obtain ⟨R, hR, hl, d, hd, f, _⟩ := detect (h (c, some u) e) hc z (fun v => p v u)
    change B (leg R u) (M R c) = 0 at hR
    rw [hl, hd, Mat.bil_add_right, e, zero_add] at hR
    exact f hR
  -- Rule out a bad nullity; thanks to orth, detect with z = total momentum.
  refine ⟨Q, ⟨orth, ?_⟩, (dist_pi_lt_iff hε).mp q⟩
  intro c e
  by_contra! hc
  obtain ⟨u⟩ := (inferInstance : Nonempty (I × RayId n))
  obtain ⟨R, hR, _, d, hd, _, f⟩ := detect (h (c, none) e) (hc u) e
    (fun v _ g => hc v (orth v c g))
  rw [← hd] at f
  exact f hR

theorem dense_generic {P : Collision n} (h : P.Ok) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Collision n, Q.Generic ∧ dist Q P < ε := by
  obtain ⟨Q, g, d⟩ := family (n := n) (fun _ : Unit => ⟨P, h⟩) (by simp) hε
  refine ⟨(Q ()).val, ⟨(Q ()).property, ?_, ?_⟩, d ()⟩
  · intro i c
    simpa [One, leg, M] using g.orth ((), i) (fun _ => c)
  · intro c
    simpa [One, M] using g.sq (fun _ => c)

end Density

namespace COM

/-! ## Center-of-momentum cubic

Unit frequencies, two pairs of opposite directions (positive-sign legs,
negative-sign legs). A combination has integer coordinates t (minus the
time component), x and y (spatial coefficients along the two directions).
Irrational cross dot product forces rational and irrational parts of a
vanishing Minkowski test to vanish separately (`sufficient`). Elementary
arithmetic gives the desired conclusions.
-/

def x (c : RayId 3 → ℤ) := c (some 0) - c (some 1)
def y (c : RayId 3 → ℤ) := c none - c (some 2)
def t (c : RayId 3 → ℤ) := c (some 0) + c (some 1) - c (some 2) - c none

lemma split {θ : ℝ} (h : Irrational θ) {a b : ℤ} (e : (a : ℝ) + θ * b = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simpa [hb] using e
  · refine (h.ne_rational (-a) b ?_).elim
    rw [eq_div_iff (by exact_mod_cast hb), Int.cast_neg]
    entries [e]

/-- If (t,x,y) lies along the given leg. -/
lemma one {c : RayId 3 → ℤ} (i : RayId 3) :
    (match i with
      | none => x c = 0 ∧ y c = - t c
      | some 0 => y c = 0 ∧ x c = t c
      | some 1 => y c = 0 ∧ x c = - t c
      | some 2 => x c = 0 ∧ y c = t c) →
    (∃ a, ∀ j ≠ i, c j = a) := by
  intro h
  refine ⟨if i = none then c (some 0) else c none, ?_⟩
  intro j
  fin_cases i <;> simp [x, y, t] at h
  all_goals fin_cases j <;> simp <;> omega

theorem sufficient (P : Collision 3) (h : P.Ok)
    (zero : ∀ c d, B (P.comb c) (P.comb d) = 0 →
      x c * x d + y c * y d - t c * t d = 0 ∧ x c * y d + y c * x d = 0) :
    P.Generic := by
  refine ⟨h, ?_, ?_⟩
  · intro i c e
    let w (j) : ℤ := if i = j then 1 else 0
    have f : P.comb w = P.leg i := by
      simp only [Collision.comb, w, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have g := zero w c (by rwa [f])
    apply one
    fin_cases i <;> simp [x, y, t, w] at g ⊢ <;> omega
  · intro c e
    -- Null test forces x*y=0. Thus the point is on one of the leg lines.
    obtain ⟨a, b⟩ := zero _ _ e
    rw [mul_comm (y c), ← two_mul, mul_eq_zero] at b
    rcases mul_eq_zero.mp (b.resolve_left (by decide)) with X | Y
    · rw [X, zero_mul, zero_add, sub_eq_zero] at a
      rcases mul_self_eq_mul_self_iff.mp a with H | H
      · exact ⟨some 2, one _ ⟨X, H⟩⟩
      · exact ⟨none, one _ ⟨X, H⟩⟩
    · rw [Y, zero_mul, add_zero, sub_eq_zero] at a
      rcases mul_self_eq_mul_self_iff.mp a with H | H
      · exact ⟨some 0, one _ ⟨Y, H⟩⟩
      · exact ⟨some 1, one _ ⟨Y, H⟩⟩

theorem generic (P : Collision 3) (h : P.Ok)
    (freq : ∀ i, (P.atLeg i).freq = 1)
    (leaves : (P.leaf 1).dir = -(P.leaf 0).dir)
    (out : P.out.dir = -(P.leaf 2).dir)
    (irr : Irrational ((P.leaf 0).dir ⬝ᵥ (P.leaf 2).dir)) : P.Generic := by
  have C (c) : P.comb c = X.cons (-(t c : ℝ))
      ((x c : ℝ) • (P.leaf 0).dir + (y c : ℝ) • (P.leaf 2).dir) := by
    have s0 : sgn (some (0 : Fin 3)) = 1 := rfl
    have s1 : sgn (some (1 : Fin 3)) = 1 := rfl
    have s2 : sgn (some (2 : Fin 3)) = -1 := rfl
    have so : sgn (none : RayId 3) = -1 := rfl
    simp only [Collision.comb, Fintype.sum_option, Fin.sum_univ_three,
      Collision.leg, Label.cov, freq, s0, s1, s2, so, x, y, t, ← Int.cast_smul_eq_zsmul ℝ]
    simp only [Collision.atLeg_none, Collision.atLeg_some, leaves, out]
    push_cast
    entries
  refine sufficient P h fun c d e => split irr ?_
  rw [C, C] at e
  push_cast
  calc
    _ = B _ _ := ?_
    _ = _ := e
  entries (defs := [mink]) [(h.leaf 0).dir_dot_dir, (h.leaf 2).dir_dot_dir]

end COM
end Far

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
