module

public import OAI.AlgebraicTopology.Cohomology.Rational.First
public import OAI.AlgebraicTopology.Winding.Family
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# First cohomology, winding numbers and the dual space

We calculate H¹ for a space with the independent winding numbers structure
of Corollary 17.4. This includes an elementary proof of the general
identification by loop integrals.
-/

open OAI.AlgebraicTopology.Homotopy

noncomputable section

/-!
## H¹ and the dual space

Given winding data (`Complete`, as established for the basin),
we identify H¹ with the dual of locally constant functions. By the elementary
H¹ calculation we need only rationalize π₁.
-/

namespace OAI.AlgebraicTopology.Winding

open Module Cohomology.Rational

section

variable {G V : Type*} [AddGroup G] [AddCommGroup V] [Module ℚ V]

def restrict (f : G →+ V) : Dual ℚ V →ₗ[ℚ] (G →+ ℚ) where
  toFun a := a.toAddMonoidHom.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rationalize (f : G →+ V)
    (clearDenom : ∀ v, ∃ (n : ℤ) (x : G), n ≠ 0 ∧ f x = n • v)
    (torsion : ∀ x, f x = 0 → IsOfFinAddOrder x) :
    Function.Bijective (restrict f) := by
  constructor
  · intro a b hab
    ext v
    obtain ⟨n, x, hn, hx⟩ := clearDenom v
    have he : a (f x) = b (f x) := DFunLike.congr_fun hab x
    rw [hx, map_zsmul, map_zsmul] at he
    exact smul_right_injective ℚ hn he
  intro g
  have van (x) (h : f x = 0) : g x = 0 := by
    obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (torsion x h)
    exact smul_right_injective ℚ hn.ne' (by beta_reduce; rw [← map_nsmul, he, map_zero, smul_zero])
  have lift (v : V) : ∃ r : ℚ, ∀ m : ℤ, ∀ y, f y = m • v → m • r = g y := by
    obtain ⟨n, x, hn, hx⟩ := clearDenom v
    refine ⟨g x / n, fun m y hy ↦ smul_right_injective ℚ hn ?_⟩
    beta_reduce
    rw [smul_comm, show n • (g x / n) = g x by simp [mul_div_cancel₀, hn],
      ← map_zsmul, ← map_zsmul, ← sub_eq_zero, ← map_sub]
    apply van
    rw [map_sub, map_zsmul, map_zsmul, hx, hy, smul_comm, sub_self]
  choose l hl using lift
  have add v w : l (v + w) = l v + l w := by
    obtain ⟨n, x, hn, hx⟩ := clearDenom v
    obtain ⟨m, y, hm, hy⟩ := clearDenom w
    have a : f (m • x) = (n * m) • v := by rw [map_zsmul, hx, smul_comm, mul_smul]
    have b : f (n • y) = (n * m) • w := by rw [map_zsmul, hy, mul_smul]
    apply smul_right_injective ℚ (mul_ne_zero hn hm)
    beta_reduce
    rw [smul_add _ (l v), hl v _ _ a, hl w _ _ b, ← map_add]
    exact hl _ _ _ (by rw [map_add, a, b, smul_add])
  refine ⟨(AddMonoidHom.mk' l add).toRatLinearMap, AddMonoidHom.ext fun x ↦ ?_⟩
  exact (one_smul ℤ _).symm.trans (hl _ 1 x (by simp))

end

variable {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
local notation "𝕋" => UnitAddCircle

public section

/-- The vector space of locally constant rational functions. -/
abbrev VSpace (K : Type*) [TopologicalSpace K] := LocallyConstant K ℚ

/-- Inclusion of the locally constant integer functions. -/
def ints : LocallyConstant K ℤ →+ VSpace K :=
  .mk' (fun f ↦ f.map (↑)) fun _ _ ↦ LocallyConstant.ext fun _ ↦ Int.cast_add ..

lemma ints_apply (z : LocallyConstant K ℤ) (k : K) : ints z k = z k := by rfl

lemma ints_injective : Function.Injective (ints (K := K)) := by
  intro z z' h
  ext k
  apply_fun (· k) at h
  simpa [ints_apply] using h

lemma clearDenom [CompactSpace K] (v : VSpace K) :
    ∃ (n : ℤ) (z : LocallyConstant K ℤ), n ≠ 0 ∧ ints z = n • v := by
  let s := v.range_finite.toFinset
  let n : ℤ := ∏ q ∈ s, (q.den : ℤ)
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ by exact_mod_cast q.den_ne_zero
  refine ⟨n, v.map (fun q ↦ (n / q.den) * q.num), hn, ?_⟩
  ext k
  let q := v k
  have h : (q.den : ℤ) ∣ n :=
    Finset.dvd_prod_of_mem _ (v.range_finite.mem_toFinset.mpr (Set.mem_range_self k))
  change ((n / q.den * q.num : ℤ) : ℚ) = n • q
  rw [Int.cast_mul, ← q.den_mul_eq_num, ← mul_assoc,
    show (q.den : ℚ) = ((q.den : ℤ) : ℚ) by simp, ← Int.cast_mul, Int.ediv_mul_cancel h, zsmul_eq_mul]

end

open scoped Topology
open _root_.HomotopyGroup

namespace Complete

variable [CompactSpace K]
variable {f : K → C(X, 𝕋)} (h : Complete f)

def rat (x : X) : Dual ℚ (VSpace K) ≃ₗ[ℚ] (Additive (π_ 1 X x) →+ ℚ) :=
  LinearEquiv.ofBijective (restrict (ints.comp (h.numbers (x := x))))
    (rationalize _ (fun v ↦ by
      obtain ⟨n, z, hn, hz⟩ := clearDenom v
      obtain ⟨g, rfl⟩ := h.surjective (x := x) z
      exact ⟨n, g, hn, hz⟩)
      (fun g hg ↦ h.torsion g (ints_injective (hg.trans (map_zero _).symm))))

/-- Identification by winding numbers. -/
public def dual : H X 1 ≃ₗ[ℚ] Dual ℚ (VSpace K) :=
  have := h.paths
  (first (Classical.arbitrary X)).trans (h.rat _).symm

/-- The identification pairs correctly at every basepoint. -/
public lemma dual_apply (a : H X 1) {x : X} (b : π_ 1 X x) :
    h.dual a (ints (h.numbers (.ofMul b))) = pair b a := by
  have := h.paths
  let y := Classical.arbitrary X
  let p := PathConnectedSpace.somePath x y
  rw [← h.numbers_change p b, ← pair_change p b, ← first_apply]
  exact DFunLike.congr_fun ((h.rat y).apply_symm_apply (first y a)) _

/-- Testing at one point suffices. -/
public lemma dual_unique (a : H X 1) (g : Dual ℚ (VSpace K)) (x : X)
    (hg : ∀ b : π_ 1 X x, pair b a = g (ints (h.numbers (.ofMul b)))) :
    h.dual a = g :=
  (h.rat x).injective (AddMonoidHom.ext fun b ↦ (h.dual_apply a b.toMul).trans (hg _))

end Complete

def windRat : Additive (π_ 1 𝕋 0) →+ ℚ :=
  .mk' (fun b ↦ (wind b.toMul).toAdd) fun b c ↦ by simp

/-- Circle generator, normalized to read winding number. -/
public def generator : H 𝕋 1 := (first 0).symm windRat

public lemma pair_generator {x : 𝕋} (b : π_ 1 𝕋 x) :
    pair b generator = (number (.id _) b).toAdd := by
  let p := PathConnectedSpace.somePath x 0
  rw [← number_change _ p b, ← pair_change p b, ← first_apply, number_id,
    generator, LinearEquiv.apply_symm_apply]
  rfl

public lemma pair_generator_turn :
    pair (HomotopyGroup.loop (turns 1)) generator = 1 := by
  rw [pair_generator, number_id, wind_turns]; simp

public lemma generator_nonzero : generator ≠ 0 :=
  fun h ↦ one_ne_zero (pair_generator_turn.symm.trans (by rw [h, map_zero]))

lemma circle_ext {a c : H 𝕋 1}
    (h : pair (HomotopyGroup.loop (turns 1)) a = pair (HomotopyGroup.loop (turns 1)) c) :
    a = c := by
  apply (first 0).injective
  rw [← first_apply, ← first_apply] at h
  apply AddMonoidHom.ext
  intro b
  let n := (wind b.toMul).toAdd
  have e : HomotopyGroup.loop (turns 1) ^ n = b.toMul := wind.injective (by
    rw [map_zpow, wind_turns, ← ofAdd_zsmul, zsmul_one]; rfl)
  have : n • (Additive.ofMul (HomotopyGroup.loop (turns 1))) = b := congrArg Additive.ofMul e
  rw [← this, map_zsmul, map_zsmul, h]

public section

lemma eq_smul_generator (a : H 𝕋 1) : a = pair (HomotopyGroup.loop (turns 1)) a • generator :=
  circle_ext (by rw [map_smul, pair_generator_turn, smul_eq_mul, mul_one])

/-- Evaluation class: pull back the circle generator under the corresponding phase. -/
@[expose] def evaluation (f : K → C(X, 𝕋)) (k : K) : H X 1 :=
  pullback (f k) generator

lemma Complete.dual_evaluation [CompactSpace K] {f : K → C(X, 𝕋)}
    (h : Complete f) (k : K) :
    h.dual (evaluation f k) = LocallyConstant.evalₗ ℚ k := by
  have := h.paths
  refine h.dual_unique _ _ (Classical.arbitrary X) fun b ↦ ?_
  rw [evaluation, pair_pullback _ rfl, pair_generator, number_map]
  rfl

end

end OAI.AlgebraicTopology.Winding
