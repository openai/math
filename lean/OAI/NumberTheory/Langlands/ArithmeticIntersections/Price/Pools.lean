module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Blocks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.OrbitBounds

/-!
# Pooling

Contacts and the overlap integral for subfield profiles on a Galois field,
i.e., profiles constant on the pools (= label fibers).
See also `PoolFormula` for the contact computation via uniformizer differences.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

section

variable {G : Type} [Group G] {S : Subgroup G} {g h i : G}

lemma mem_pool : g ∈ pool S h ↔ g * h⁻¹ ∈ S := Iff.rfl

@[simp] lemma mem_pool_self (S : Subgroup G) (g : G) : g ∈ pool S g := by
  simp [mem_pool]

lemma mem_pool_symm (ha : g ∈ pool S h) : h ∈ pool S g := by
  simpa [mem_pool] using S.inv_mem (mem_pool.mp ha)

lemma mem_pool_trans (ha : g ∈ pool S h) (hb : h ∈ pool S i) : g ∈ pool S i := by
  simpa [mem_pool] using S.mul_mem (mem_pool.mp ha) (mem_pool.mp hb)

lemma pool_eq (hm : g ∈ pool S h) : pool S g = pool S h :=
  Set.ext fun _ => ⟨fun ha => mem_pool_trans ha hm, fun ha => mem_pool_trans ha (mem_pool_symm hm)⟩

lemma disjoint_pool (hm : g ∉ pool S h) : Disjoint (pool S g) (pool S h) :=
  disjoint_left.mpr fun _ ha hb => hm (mem_pool_trans (mem_pool_symm ha) hb)

@[simp] lemma pool_bot (g : G) : pool ⊥ g = {g} := by
  ext; simp [mem_pool, mul_inv_eq_one]

def poolEquiv (S : Subgroup G) (g : G) : S ≃ pool S g where
  toFun s := ⟨s * g, by simp [mem_pool]⟩
  invFun h := ⟨h * g⁻¹, h.2⟩
  left_inv _ := Subtype.ext (mul_inv_cancel_right ..)
  right_inv _ := Subtype.ext (inv_mul_cancel_right ..)

lemma card_pool (S : Subgroup G) (g : G) : Nat.card (pool S g) = Nat.card S :=
  Nat.card_congr (poolEquiv S g).symm

variable {A : Finset G}

lemma mem_pools : g ∈ pools S A ↔ ∃ a ∈ A, g ∈ pool S a := by simp [pools]

lemma PoolReps.disjoint (hA : PoolReps S A) : (A : Set G).PairwiseDisjoint (pool S) :=
  fun _ ha _ hb hne => disjoint_pool fun hm => hne (hA.2 _ ha _ hb hm)

/-- Enumerating the labels in each pool. -/
def PoolReps.equiv (hA : PoolReps S A) : (Σ g : A, pool S g) ≃ pools S A :=
  Equiv.ofBijective
    (fun p => ⟨p.2, mem_pools.mpr ⟨p.1, p.1.2, p.2.2⟩⟩)
    ⟨by
      rintro ⟨g, h, hh⟩ ⟨g', h', hh'⟩ e
      obtain rfl : h = h' := congrArg Subtype.val e
      obtain rfl : g = g' :=
        Subtype.ext (hA.2 _ g.2 _ g'.2 (mem_pool_trans (mem_pool_symm hh) hh'))
      rfl,
    fun ⟨h, hh⟩ =>
      let ⟨g, hg, hm⟩ := mem_pools.mp hh
      ⟨⟨⟨g, hg⟩, h, hm⟩, rfl⟩⟩

lemma PoolReps.card [Finite G] (hA : PoolReps S A) :
    Nat.card (pools S A) = A.card * Nat.card S := by
  rw [← Nat.card_congr hA.equiv, Nat.card_sigma]
  simp only [card_pool]
  simp

lemma poolCoeff_eq (c : ℤ → G → G → ℝ) (S : Subgroup G) (j : ℤ) (g h : G) :
    poolCoeff c S j g h = ∑' s : S, c j g (s * h) :=
  ((poolEquiv S h).tsum_eq (fun i => c j g i)).symm

@[simp] lemma poolCoeff_bot (c : ℤ → G → G → ℝ) (j : ℤ) (g h : G) :
    poolCoeff c ⊥ j g h = c j g h := by
  rw [poolCoeff, pool_bot, tsum_singleton]

end

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (v : FinPlace K) (S : Subgroup Gal(K/ℚ))
local notation "G" => Gal(K/ℚ)

lemma poolCoeff_nonneg (j : ℤ) (g h : G) :
    0 ≤ poolCoeff (coeff v) S j g h :=
  tsum_nonneg fun _ => coeff_nonneg ..

lemma poolCoeff_zero_of_unmatched {j : ℤ} {g h : G}
    (hm : ¬∃ b ∈ pool S h, Matched v j g b) :
    poolCoeff (coeff v) S j g h = 0 :=
  (tsum_congr (fun b : pool S h => coeff_off (fun hb => hm ⟨b, b.2, hb⟩))).trans tsum_zero

lemma coeff_mul_left (j : ℤ) (g h k : G) :
    coeff v j (k * g) h = coeff v j g (k⁻¹ * h) := by
  have e : Matched v j (k * g) h ↔ Matched v j g (k⁻¹ * h) := by simp [Matched, mul_assoc]
  rw [coeff, coeff]
  by_cases h : Matched v j (k * g) h
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]
    simp [mul_assoc]
  · rw [ite_eq_right h, ite_eq_right (mt e.mpr h)]

lemma poolCoeff_swap (j : ℤ) (g h : G) :
    poolCoeff (coeff v) S j g h =
      Real.exp (j * logPrime v.p) * poolCoeff (coeff v) S (-j) h g := by
  rw [poolCoeff_eq, poolCoeff_eq, ← tsum_mul_left]
  refine (tsum_congr ?_).trans ((Equiv.inv S).tsum_eq _)
  intro s
  rw [coeff_swap, coeff_mul_left]
  rfl

omit [IsGalois ℚ K] in
lemma poolCoeff_congr_right (c : ℤ → G → G → ℝ) (j : ℤ) (g : G) {h h' : G}
    (hh : h ∈ pool S h') :
    poolCoeff c S j g h = poolCoeff c S j g h' := by
  unfold poolCoeff
  rw [pool_eq hh]

lemma poolCoeff_congr (j : ℤ) {g h g' h' : G} (hg : g ∈ pool S g') (hh : h ∈ pool S h') :
    poolCoeff (coeff v) S j g h = poolCoeff (coeff v) S j g' h' := by
  rw [poolCoeff_congr_right S _ _ _ hh, poolCoeff_swap, poolCoeff_swap v S j g',
    poolCoeff_congr_right S _ _ _ hg]

/-- Contact on pools, with diagonal pool-pair values as placeholders
(they needn't be zero). In the aperture formula for disjoint profiles
constant on pools the diagonal terms have a zero multiplier. -/
def poolContact (x y : TimeGroup G) : ℝ :=
  ∑' s : S, contact v x (y.1, s * y.2)

lemma poolContact_off (x y : TimeGroup G)
    (hm : ¬∃ i ∈ pool S y.2, Orbit v x (y.1, i)) :
    poolContact v S x y = 0 := by
  rw [poolContact]
  refine (tsum_congr ?_).trans tsum_zero
  intro s
  exact contact_off (fun h => hm ⟨_, (poolEquiv S _ s).2, h⟩)

lemma poolContact_eq {x y : TimeGroup G} {j : ℤ}
    (he : y.1.toAdd = x.1.toAdd + j * logPrime v.p) :
    poolContact v S x y = Real.exp x.1.toAdd * poolCoeff (coeff v) S j x.2 y.2 := by
  rw [poolContact, poolCoeff_eq, ← tsum_mul_left]
  exact tsum_congr fun _ => contact_eq he

lemma hasSum_potential (x : TimeGroup G) (b : Profile G) :
    HasSum (fun y => b y * contact v x y) (potential v b x) := by
  obtain ⟨_, h⟩ := orbit_cover v b
  obtain ⟨s, -, hs⟩ := h x
  rw [potential_eq_sum hs]
  apply hasSum_sum_of_ne_finset_zero
  intro y hy
  by_cases hb : b y = 0
  · rw [hb, zero_mul]
  · rw [contact_off (fun ho => hy (hs y ho hb)), mul_zero]

lemma hasSum_poolContact (x : TimeGroup G) (b : Profile G)
    (hb : ∀ t, ∀ g h, g ∈ pool S h → b (t, g) = b (t, h)) :
    HasSum (fun y => b y * poolContact v S x y / Nat.card S) (potential v b x) := by
  let := Fintype.ofFinite S
  have h (s : S) : HasSum (fun y => b y * contact v x (y.1, s * y.2)) (potential v b x) := by
    let e : TimeGroup G ≃ TimeGroup G :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft (s : G))
    refine (e.hasSum_iff.mpr (hasSum_potential v x b)).congr_fun ?_
    rintro ⟨t, y⟩
    change _ = b (t, s * y) * _
    rw [hb _ (s * y) y (poolEquiv S y s).2]
    rfl
  have he := (hasSum_sum (fun s (_ : s ∈ Finset.univ) => h s)).div_const (Fintype.card S)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)] at he
  simpa only [poolContact, tsum_fintype, Finset.mul_sum, Nat.card_eq_fintype_card] using he

/-- The aperture overlap integral with pooled contacts. For `a,b` constant on
pools and disjoint support, this is the integral in `toric:aperturevalue`,
counting each target pool by a sum over all labels divided by `Nat.card S`;
the contacts use `poolCoeff` with the pooling formula of `PoolFormula`. -/
lemma overlap_poolContact (a b : Profile G)
    (hb : ∀ t, ∀ g h, g ∈ pool S h → b (t, g) = b (t, h)) :
    overlap v a b = ∫ x, a x * (∑' y, b y * poolContact v S x y / Nat.card S)
      ∂TimeGroup.kappa G := by
  simp_rw [(hasSum_poolContact v S _ b hb).tsum_eq]
  rfl

lemma poolContact_congr {x y x' y' : TimeGroup G}
    (hx : x.1 = x'.1) (hy : y.1 = y'.1)
    (hg : x.2 ∈ pool S x'.2) (hh : y.2 ∈ pool S y'.2) :
    poolContact v S x y = poolContact v S x' y' := by
  by_cases he : ∃ j : ℤ, y.1.toAdd = x.1.toAdd + j * logPrime v.p
  · obtain ⟨j, hj⟩ := he
    rw [poolContact_eq v S hj, poolCoeff_congr v S j hg hh, hx]
    rw [hx, hy] at hj
    exact (poolContact_eq v S hj).symm
  rw [poolContact_off, poolContact_off]
  · rw [hx, hy] at he
    exact fun ⟨_,_,j,hj,_⟩ => he ⟨j,hj⟩
  · exact fun ⟨_,_,j,hj,_⟩ => he ⟨j,hj⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
