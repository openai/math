module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Soule.Roots
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Conj

/-!
# A single circular orbit

Products over the two levels, with Gaussian and Tate signs. The same integral exponents
work in the Fourier transforms of logarithms and of Kummer classes.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass

open NumberField BSD.Common

variable (p : Nat.Primes)

open Finset Soule

section Root
variable {n : ℕ} [NeZero n]

@[expose] def root (t : (ZMod n)ˣ) : Ω := bettiRoot n ^ t.val.val

theorem root_primitive (t : (ZMod n)ˣ) : IsPrimitiveRoot (root t) n :=
  (bettiRoot_primitive (NeZero.ne n)).pow_of_coprime _ (ZMod.val_coe_unit_coprime t)

theorem root_level (t : (ZMod n)ˣ) : root t ∈ level n :=
  (level_iff (NeZero.pos n)).mpr (root_primitive t)

theorem root_cyc (g : GalAbs ℚ) : root (cycMod ℚ n g) = g (bettiRoot n) :=
  (cycMod_spec g (bettiRoot_primitive (NeZero.ne n)).pow_eq_one).symm

theorem label_root (t : (ZMod n)ˣ) : cycMod ℚ n (label n (root t)) = t :=
  Units.ext <| (cycMod_unique _ (bettiRoot_primitive (NeZero.ne n)) _).mpr
    (labelled (NeZero.pos n) (root_level t))

theorem g_root (g : GalAbs ℚ) (t : (ZMod n)ˣ) : g (root t) = root (cycMod ℚ n g * t) := by
  have e := root_cyc (n := n) (g * label n (root t))
  rw [map_mul, label_root] at e
  rw [e, AlgEquiv.mul_apply, labelled (NeZero.pos n) (root_level t)]

@[to_additive]
theorem prod_level {A : Type*} [CommMonoid A] (n : ℕ) [NeZero n] (f : Ω → A) :
    ∏ ζ ∈ level n, f ζ = ∏ t : (ZMod n)ˣ, f (root t) := by
  refine (prod_bij' (fun t _ => root t) (fun ζ _ => cycMod ℚ n (label n ζ))
    (fun t _ => root_level t) (fun _ _ => mem_univ _) (fun t _ => label_root t) ?_
    (fun _ _ => rfl)).symm
  intro ζ hζ
  rw [root_cyc, labelled (NeZero.pos n) hζ]

end Root

section Exponents
variable (d : Bool)

private theorem dne : p.val ∣ N p d := dvd_mul_right _ _
private theorem d4 : 4 ∣ N p true := dvd_mul_left _ _

def cap : (ZMod (N p d))ˣ →* G p :=
  match d with
  | false => ZMod.unitsMap (dne p false)
  | true => ZMod.unitsMap (dne p true) *
      (Units.map (Int.castRingHom _).toMonoidHom).comp
        (ZMod.χ₄.toUnitHom.comp (ZMod.unitsMap (d4 p)))

theorem cap_cyc (g : GalAbs ℚ) :
    cap p d (cycMod ℚ (N p d) g) = if d then cut p g else cycMod ℚ p.val g := by
  cases d
  · exact unitsMap_cycMod (dne p false) g
  rw [cap, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    unitsMap_cycMod, unitsMap_cycMod, _root_.ite_eq_left rfl,
    show ZMod.χ₄.toUnitHom (cycMod ℚ 4 g) = gaussChar g from Units.ext (val_gaussChar g).symm,
    cut_apply]
  rcases Int.units_eq_one_or (gaussChar g) with h|h <;> rw [h]
  · simp
  · rw [_root_.ite_eq_right (by decide)]
    ext
    simp

theorem cap_neg_one : cap p d (-1) = if d then 1 else -1 := by
  simpa [cut_conj] using cap_cyc p d qbarConj

/-- Connecting the two levels to one orbit. -/
@[expose] def M (a : G p) (t : (ZMod (N p d))ˣ) : ℤ :=
  (if a = cap p d t then 1 else 0) +
    (if a = -cap p d t then (if d then -1 else 1) else 0)

theorem M_cov (g : GalAbs ℚ) (a : G p) (t : (ZMod (N p d))ˣ) :
    M p d (cut p g * a) (cycMod ℚ (N p d) g * t) = M p d a t := by
  rw [M, M, map_mul, cap_cyc]
  split
  · simp only [← mul_neg, mul_right_inj]
  · rw [cut_apply]
    split
    · simp only [← mul_neg, mul_right_inj]
    · simp only [neg_mul, ← mul_neg, mul_right_inj, neg_eq_iff_eq_neg, neg_neg]
      exact add_comm _ _

theorem sum_M {R : Type*} [CommRing R] (ξ : G p →* R) (t : (ZMod (N p d))ˣ) :
    ∑ a, ξ a * M p d a t = (1 + (if d then -1 else 1) * ξ (-1)) * ξ (cap p d t) := by
  simp only [M, Int.cast_add, apply_ite ((↑) : ℤ → R), Int.cast_one, Int.cast_zero,
    Int.cast_neg, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, _root_.ite_true]
  rw [← neg_one_mul (cap p d t), map_mul]
  split <;> ring

private theorem aug_M (t : (ZMod (N p d))ˣ) :
    ∑ a, M p d a t = if d then 0 else 2 := by
  convert sum_M p d (R := ℤ) 1 t using 1
  · simp
  · split <;> simp

theorem root_good (t : (ZMod (N p d))ˣ) : Good (root t) :=
  good (N_gt p d) (root_level t)

theorem sub_root_ne (t : (ZMod (N p d))ˣ) : 1 - root t ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (root_good p d t).ne_one)

end Exponents

private def b (a : G p) : Ω :=
  ∏ d, ∏ t, (1 - root t) ^ M p d a t

private theorem g_b (g : GalAbs ℚ) (a : G p) : g (b p a) = b p (cut p g * a) := by
  unfold b
  simp only [map_prod, map_zpow₀, map_sub, map_one]
  refine prod_congr rfl fun d _ => Fintype.prod_equiv
    (Equiv.mulLeft (cycMod ℚ (N p d) g)) _ _ fun t => ?_
  simp only [Equiv.coe_mulLeft, M_cov, g_root]

private theorem b_mem (a : G p) : b p a ∈ K p :=
  mem_K.mpr (fun g h => by rw [g_b, h, one_mul])

private theorem b_ne (a : G p) : b p a ≠ 0 :=
  prod_ne_zero_iff.mpr fun d _ => prod_ne_zero_iff.mpr fun t _ =>
    zpow_ne_zero _ (sub_root_ne p d t)

/-- Circular orbit, as field units. -/
def βa (a : G p) : (K p)ˣ :=
  Units.mk0 ⟨b p a, b_mem p a⟩ (fun h => b_ne p a (congrArg Subtype.val h))

def β : (K p)ˣ := βa p 1

theorem βa_one : βa p 1 = β p := by rfl

theorem val_βa (a : G p) :
    ((βa p a : K p) : AlgebraicClosure ℚ) = ∏ d, ∏ t, (1 - root t) ^ M p d a t := by
  rfl

theorem spin_βa (a c : G p) : spin p a (βa p c) = (βa p (a * c) : K p) := by
  obtain ⟨g, rfl⟩ := cut_surjective p a
  apply Subtype.ext
  exact (spin_cut p g _).trans (g_b p g c)

theorem spin_β (a : G p) : spin p a (β p) = (βa p a : K p) := by
  rw [← βa_one, spin_βa, mul_one]

private theorem zp {ι : Type} (s : Finset ι) {x : Ω} (hx : x ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [prod_insert h, sum_insert h, ih, zpow_add₀ hx]

theorem prod_βa : ∏ a, (βa p a : K p) = (p.val : K p) ^ 2 := by
  apply (incl p).injective
  rw [map_pow, map_natCast, map_prod]
  change ∏ a, b p a = _
  unfold b
  rw [prod_comm]
  have ht d : ∏ a, ∏ t, (1 - root t) ^ M p d a t =
      (∏ t : (ZMod (N p d))ˣ, (1 - root t)) ^ (if d then (0 : ℤ) else 2) := by
    rw [prod_comm, ← prod_zpow]
    refine prod_congr rfl fun t _ => ?_
    rw [zp _ (sub_root_ne p d t), aug_M]
  rw [Fintype.prod_bool, ht, ht, _root_.ite_eq_left rfl, _root_.ite_eq_right (by decide), zpow_zero, one_mul,
    ← prod_level (N p false) (fun ζ => 1 - ζ),
    show N p false = p.val by simp [N]]
  have h := prod_first p (RingHom.id Ω) 1
  simp at h
  rw [h]
  rfl

private theorem ratio_int (d : Bool) (s t : (ZMod (N p d))ˣ) :
    IsIntegral ℤ ((1 - root s) / (1 - root t)) := by
  obtain ⟨k, -, h⟩ := (root_primitive t).eq_pow_of_pow_eq_one (root_primitive s).pow_eq_one
  rw [← h, ← geom_sum_mul_neg, mul_div_cancel_right₀ _ (sub_root_ne p d t)]
  refine IsIntegral.sum _ fun i _ => IsIntegral.pow ?_ _
  apply IsIntegral.of_pow (NeZero.pos (N p d))
  rw [(root_primitive t).pow_eq_one]
  exact isIntegral_one

private theorem ratio_int_zpow (d : Bool) (s t : (ZMod (N p d))ˣ) (m : ℤ) :
    IsIntegral ℤ (((1 - root s) / (1 - root t)) ^ m) := by
  cases m with
  | ofNat k =>
    rw [show Int.ofNat k = (k : ℤ) from rfl, zpow_natCast]
    exact (ratio_int p d s t).pow _
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, inv_div]
    exact (ratio_int p d t s).pow _

private theorem int_b (a c : G p) :
    IsIntegral ℤ (b p a / b p c) := by
  obtain ⟨g, hg⟩ := cut_surjective p (a / c)
  rw [← show cut p g * c = a by rw [hg, div_mul_cancel], ← g_b]
  unfold b
  rw [map_prod, ← prod_div_distrib]
  refine IsIntegral.prod _ fun d _ => ?_
  rw [map_prod, ← prod_div_distrib]
  refine IsIntegral.prod _ fun t _ => ?_
  rw [map_zpow₀, map_sub, map_one, g_root, ← div_zpow]
  exact ratio_int_zpow ..

private theorem int_β (a c : G p) :
    IsIntegral ℤ ((βa p a : K p) / (βa p c : K p)) := by
  apply (isIntegral_algHom_iff ((incl p).restrictScalars ℤ) (incl p).injective).mp
  rw [map_div₀]
  exact int_b p a c

private def r (a c : G p) : 𝓞 (K p) :=
  ⟨_, int_β p a c⟩

private theorem rc (a c : G p) : r p a c * r p c a = 1 := by
  apply RingOfIntegers.coe_injective
  rw [map_mul, map_one]
  change ((βa p a : K p) / (βa p c : K p)) * ((βa p c : K p) / (βa p a : K p)) = 1
  rw [div_mul_div_cancel₀ (Units.ne_zero _), div_self (Units.ne_zero _)]

/-- Unit ratios of the circular orbit. -/
def u (a : G p) : (𝓞 (K p))ˣ :=
  ⟨r p a 1, r p 1 a, rc p _ _, rc p _ _⟩

theorem val_u (a : G p) :
    ((u p a : 𝓞 (K p)) : K p) = (βa p a : K p) / (β p : K p) := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Glass
