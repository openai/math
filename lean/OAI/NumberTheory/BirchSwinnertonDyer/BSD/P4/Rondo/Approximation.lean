module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo.NormSequence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded

/-!
# The circle divisor sequence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo

open Common Common.GS CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]

section Local

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

open scoped LocalNorm in
lemma split_over (F : Type) [NontriviallyNormedField F] [LocalFld F] :
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : LocalFld E)
      (_ : NormedAlgebra F E) (_ : IsGalois F E), ∃ i : E, i ^ 2 = -1 := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure F) (n := 2) (by decide)
  let D := FiniteGaloisIntermediateField.adjoin F {i}
  let E := D.toIntermediateField
  have : FiniteDimensional F E := inferInstanceAs (FiniteDimensional F D)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstanceAs (IsGalois F D),
    ⟨i,FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩, Subtype.ext hi⟩

omit [LocalFld F] in
lemma norm_i (i : F) (hi : i ^ 2 = -1) : ‖i‖ = 1 := by
  have : ‖i‖ ^ 2 = 1 := by rw [← norm_pow, hi, norm_neg, norm_one]
  nlinarith [norm_nonneg i]

lemma coord_bounded (i : F) (hi : i ^ 2 = -1) (x : Loop F) :
    x ∈ (C F).bounded ↔ ‖(coord i hi x).toMul.val‖ = 1 := by
  let e := tuning i hi (by norm_num)
  refine Iff.trans ?_ (Gm.mem_bounded_iff (e.hom.onPts F x))
  constructor
  · exact fun hx => (e.hom.bounded ⟨x,hx⟩).property
  intro hx
  have : e.inv.onPts F (e.hom.onPts F x) = x := by
    change (e.hom ≫ e.inv).onPts F x = x
    rw [e.hom_inv_id]
    rfl
  rw [← this]
  exact (e.inv.bounded ⟨_,hx⟩).property

variable {E : Type} [NontriviallyNormedField E] [LocalFld E] [NormedAlgebra F E]

lemma test (i : E) (hi : i ^ 2 = -1) (x : Loop F) :
    x ∈ (C F).bounded ↔
      ‖(coord i hi (turn (algebraMap F E) x)).toMul.val‖ = 1 := by
  rw [← coord_bounded]
  exact ((C F).mem_bounded_baseChange _ (continuous_algebraMap F E) x).symm

lemma split_of_unbounded (x : Loop F) (h : x ∉ (C F).bounded) :
    ∃ i : F, i ^ 2 = -1 := by
  obtain ⟨E,_,_,_,_,i,hi⟩ := split_over F
  have := LocalFld.finiteDimensional F E
  let f := algebraMap F E
  let u := (coord i hi (turn f x)).toMul
  suffices hfix : ∀ σ : Gal(E/F), σ i = i by
    obtain ⟨j,hj⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
    exact ⟨j,(algebraMap F E).injective (by rw [map_pow,hj,hi,map_neg,map_one])⟩
  intro σ
  refine (im_or_neg i hi _ (im_sq _ hi σ.toAlgHom.toRingHom)).resolve_right (fun hσ => ?_)
  have hσ' : σ i = -i := hσ
  have hu : σ u.val = u.inv := by
    unfold u
    rw [coord_val, coord_inv_val]
    simp [f, hσ', sub_eq_add_neg]
  have un : ‖u.inv‖ = ‖u.val‖ := hu ▸ norm_algHom_of_finite σ.toAlgHom _
  have e : ‖u.val‖ * ‖u.inv‖ = 1 := by rw [← norm_mul,u.val_inv,norm_one]
  rw [un] at e
  have : ‖u.val‖ = 1 := by nlinarith [norm_nonneg u.val]
  exact h ((test i hi x).mpr this)

lemma half_integral (x : Loop F) (hx : x ∈ (C F).bounded) :
    ‖2 * (z x).re‖ ≤ 1 ∧ ‖2 * (z x).im‖ ≤ 1 := by
  obtain ⟨E,_,_,_,_,i,hi⟩ := split_over F
  let f := algebraMap F E
  let u := (coord i hi (turn f x)).toMul
  have hu : ‖u.val‖ = 1 := (test i hi x).mp hx
  have hr : f (2 * (z x).re) = u.val + u.inv := by
    rw [map_mul, map_ofNat]
    exact (coords i hi (turn f x)).1.symm
  have hj : i * f (2 * (z x).im) = u.val + -u.inv := by
    rw [map_mul, map_ofNat, ← mul_assoc, mul_comm i, ← sub_eq_add_neg]
    exact (coords i hi (turn f x)).2.symm
  constructor
  · rw [← norm_algebraMap' E,hr]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (by simp [hu])
  · rw [← norm_algebraMap' E, ← one_mul ‖_‖, ← norm_i i hi, ← norm_mul, hj]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (by simp [hu,norm_i i hi])

lemma bounded_of_integral (x : Loop F) (ha : ‖(z x).re‖ ≤ 1) (hb : ‖(z x).im‖ ≤ 1) :
    x ∈ (C F).bounded := by
  by_contra h
  obtain ⟨i,hi⟩ := split_of_unbounded x h
  let u := (coord i hi x).toMul
  have hb' : ‖i * (z x).im‖ ≤ 1 := by rw [norm_mul,norm_i i hi,one_mul]; exact hb
  have hu : ‖u.val‖ ≤ 1 := by
    rw [show _ = _ from coord_val i hi x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb')
  have hv : ‖u.inv‖ ≤ 1 := by
    rw [show _ = _ from coord_inv_val i hi x, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha (by rwa [norm_neg]))
  apply h
  refine (coord_bounded i hi x).mpr (hu.antisymm ?_)
  calc
    1 = ‖u.val‖ * ‖u.inv‖ := by rw [← norm_mul,u.val_inv,norm_one]
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hv

end Local

theorem bounded_two (x : Loop ℚ_[2]) : x ∈ (C ℚ_[2]).bounded := by
  by_contra h
  obtain ⟨i,hi⟩ := split_of_unbounded x h
  let t : ℤ_[2] := ⟨i,(norm_i i hi).le⟩
  have ht : t ^ 2 = -1 := Subtype.ext (by push_cast; exact hi)
  have : ∀ t : ZMod (2^2), t^2 ≠ -1 := by decide
  exact this (PadicInt.toZModPow 2 t) (by rw [← map_pow,ht,map_neg,map_one])

lemma integral_two (x : Loop ℚ_[2]) : ‖(z x).re‖ ≤ 1 ∧ ‖(z x).im‖ ≤ 1 := by
  obtain ⟨hr,hi⟩ := half_integral x (bounded_two x)
  let r : ℤ_[2] := ⟨_,hr⟩
  let t : ℤ_[2] := ⟨_,hi⟩
  have h : r^2 + t^2 = 4 := by
    apply Subtype.ext
    push_cast
    change (2 * _) ^ 2 + (2 * _) ^ 2 = 4
    linear_combination 4 * equation x
  let f := PadicInt.toZModPow (p := 2) 2
  have hd : ∀ a b : ZMod (2^2), a^2+b^2=4 → 2*a=0 ∧ 2*b=0 := by decide
  have ht := hd (f r) (f t) (by rw [← map_pow, ← map_pow, ← map_add, h, map_ofNat])
  have integral (a : ℤ_[2]) (ha : 2 * f a = 0) (b : ℚ_[2]) (hb : a.val = 2 * b) :
      ‖b‖ ≤ 1 := by
    have h : 2 * a ∈ RingHom.ker f := RingHom.mem_ker.mpr (by rw [map_mul,map_ofNat,ha])
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
    obtain ⟨u,hu⟩ := h
    replace hu := congrArg (fun v : ℤ_[2] => (v : ℚ_[2])) hu
    push_cast at hu
    change (2 : ℚ_[2]) * _ = (2 : ℚ_[2])^2 * _ at hu
    rw [hb, ← mul_assoc, ← sq] at hu
    rw [mul_left_cancel₀ (by norm_num) hu]
    exact u.prop
  exact ⟨integral _ ht.1 _ rfl, integral _ ht.2 _ rfl⟩

variable (p : Nat.Primes)

lemma norm_two (hp : p.val ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  simpa using Padic.norm_natCast_eq_one_iff.mpr
    ((Nat.coprime_primes p.prop Nat.prime_two).mpr hp)

theorem bounded_iff (x : Loop ℚ_[p]) :
    x ∈ (C ℚ_[p]).bounded ↔ ‖(z x).re‖ ≤ 1 ∧ ‖(z x).im‖ ≤ 1 := by
  refine ⟨fun hx => ?_, fun h => bounded_of_integral x h.1 h.2⟩
  by_cases hp : p.val = 2
  · obtain rfl : p = ⟨2, Nat.prime_two⟩ := Subtype.ext hp
    exact integral_two x
  simpa only [norm_mul,norm_two p hp,one_mul] using half_integral x hx

lemma include_inj :
    Function.Injective (turn (algebraMap ℤ_[p] ℚ_[p])) := by
  intro x y h
  exact z_inj (QuadraticAlgebra.ext
    (Subtype.ext (congrArg (fun x => (z x).re) h))
    (Subtype.ext (congrArg (fun x => (z x).im) h)))

lemma include_range :
    (turn (algebraMap ℤ_[p] ℚ_[p])).range = (C ℚ_[p]).bounded := by
  ext x
  rw [bounded_iff]
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨(z y).re.prop, (z y).im.prop⟩
  rintro ⟨ha,hb⟩
  exact ⟨loop ⟨⟨_,ha⟩,⟨_,hb⟩⟩ (by
    rw [Plane.norm_formula]
    exact Subtype.ext (equation x)), z_inj rfl⟩

section Gamma

def quarter (R : Type) [CommRing R] : Loop R :=
  loop QuadraticAlgebra.omega (by simp [Plane.norm_formula])

lemma z_quarter : z (quarter R) = QuadraticAlgebra.omega := rfl

lemma turn_quarter (f : R →+* S) : turn f (quarter R) = quarter S :=
  z_inj (by ext <;> simp [z_quarter])

lemma double_quarter : z (2 • quarter R) = -1 := by
  rw [two_smul, z_add, z_quarter, ← sq, Plane.omega_sq]

lemma four_quarter : 4 • quarter R = 0 := by
  apply z_inj
  rw [show (4 : ℕ) = 2 + 2 from rfl, add_smul, z_add, double_quarter, z_zero]
  simp

lemma order_quarter (h : (-1 : R) ≠ 1) : addOrderOf (quarter R) = 4 := by
  have h2 : 2 • quarter R ≠ 0 := by
    intro e
    have := double_quarter (R := R)
    rw [e,z_zero] at this
    exact h (congrArg QuadraticAlgebra.re this.symm)
  exact addOrderOf_eq_prime_pow (p := 2) (n := 1) h2 four_quarter

private lemma square_ge (a : ℚ) (ha : a ≠ 0) (h : ∀ p : Nat.Primes, ‖(a : ℚ_[p])‖ ≤ 1) :
    1 ≤ a ^ 2 := by
  have he : (a.num : ℚ) = a := by
    rw [← Rat.den_eq_one_iff]
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    have : Fact p.Prime := ⟨hp⟩
    have hu := PadicInt.isUnit_den (p := p) a (h ⟨p,hp⟩)
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp.coprime_iff_not_dvd] at hu
    exact hu hd
  rw [← he] at ha ⊢
  norm_cast at *
  exact Int.add_one_le_iff.mpr (sq_pos_of_ne_zero ha)

theorem Gamma : (C ℚ).allBounded = AddSubgroup.zmultiples (quarter ℚ) := by
  refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr ((mem_allBounded _ _).mpr fun p =>
    (bounded_iff p _).mpr (by
      change ‖(z (turn _ _)).re‖ ≤ 1 ∧ ‖(z (turn _ _)).im‖ ≤ 1
      simp [turn_quarter,z_quarter])))
  intro x hx
  have h := equation x
  by_cases hr : (z x).re = 0
  · rw [hr, sq, mul_zero, zero_add, sq_eq_one_iff] at h
    rcases h with hi|hi
    · rw [show x = quarter ℚ from z_inj (by ext <;> simp [z_quarter,hr,hi])]
      exact AddSubgroup.mem_zmultiples _
    · rw [show x = -quarter ℚ from z_inj (by ext <;> simp [z_quarter,hr,hi])]
      exact neg_mem (AddSubgroup.mem_zmultiples _)
  have hs := square_ge _ hr fun p =>
    ((bounded_iff p _).mp ((C ℚ).allBounded_le p hx)).1
  have hi : (z x).im = 0 := by nlinarith
  rw [hi, pow_two (0 : ℚ), mul_zero, add_zero, sq_eq_one_iff] at h
  rcases h with h|h
  · rw [show x = 0 from z_inj (QuadraticAlgebra.ext h hi)]
    exact zero_mem _
  · have e : z x = -1 := QuadraticAlgebra.ext h (hi.trans (neg_zero (G := ℚ)).symm)
    rw [show x = 2 • quarter ℚ from z_inj (by rw [double_quarter,e])]
    exact nsmul_mem (AddSubgroup.mem_zmultiples _) _

lemma gamma_card : Nat.card (C ℚ).allBounded = 4 := by
  rw [Gamma, Nat.card_zmultiples]
  exact order_quarter (by decide)

end Gamma

namespace Divisor

variable (i : ℚ_[p]) (hi : i ^ 2 = -1)

def ord : Loop ℚ_[p] →+ ℤ where
  toFun x := (coord i hi x).toMul.val.valuation
  map_zero' := by simp
  map_add' _ _ := by
    rw [map_add]
    exact Padic.valuation_mul (Units.ne_zero _) (Units.ne_zero _)

lemma bounded_iff_zero (x : Loop ℚ_[p]) :
    x ∈ (C ℚ_[p]).bounded ↔ ord p i hi x = 0 := by
  rw [coord_bounded _ hi]
  simp only [ord, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simpa using (val_eq_iff p (coord i hi x).toMul.ne_zero one_ne_zero).symm

variable (w : Plane ℤ) (hw : w.norm = (p.val : ℤ))

def image (w : Plane ℤ) (K : Type) [Field K] : Plane K := Plane.push (Int.castRingHom K) w

include hw in
lemma image_norm (K : Type) [Field K] : (image w K).norm = (p.val : K) := by
  rw [image, Plane.push_norm, hw, map_natCast]

/-- The global point `w/conj(w)`. -/
def point : Loop ℚ :=
  loop (algebraMap _ _ (p.val : ℚ)⁻¹ * image w ℚ ^ 2) (by
    rw [map_mul,QuadraticAlgebra.norm_algebraMap,map_pow,image_norm p w hw]
    have hp : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    field_simp)

lemma point_over (K : Type) [Field K] [Algebra ℚ K] :
    z (turn (algebraMap ℚ K) (point p w hw)) =
      algebraMap _ _ (p.val : K)⁻¹ * image w K ^ 2 := by
  rw [point,z_turn,z_loop,map_mul,map_pow]
  congr 1
  · ext <;> simp [QuadraticAlgebra.algebraMap_eq]
  · congr 1
    ext <;> simp [image]

lemma bounded_point {q : Nat.Primes} (hq : q ≠ p) :
    point p w hw ∈ (C ℚ).boundedAt q := by
  have h : ‖(p.val : ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes q.prop p.prop).mpr (mt Subtype.ext hq))
  refine (bounded_iff q (turn (algebraMap ℚ ℚ_[q]) _)).mpr ?_
  rw [point_over, image, ← map_pow]
  constructor <;>
    simp [-map_pow, QuadraticAlgebra.algebraMap_eq, norm_mul, h, Padic.norm_int_le_one]

include hi in
lemma valuation_nonneg (w : Plane ℤ) :
    0 ≤ (Plane.read i hi (image w ℚ_[p])).valuation := by
  rw [Plane.read_apply, ← Padic.norm_le_one_iff_val_nonneg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact Padic.norm_int_le_one _
  rw [norm_mul, norm_i i hi, one_mul]
  exact Padic.norm_int_le_one _

lemma point_ord :
    (ord p i hi (turn (algebraMap ℚ ℚ_[p]) (point p w hw))) ^ 2 = 1 := by
  let r := Plane.read i hi
  let a := r (image w ℚ_[p])
  let b := r (image (star w) ℚ_[p])
  have hab : a * b = (p.val : ℚ_[p]) := by
    have e : image (star w) ℚ_[p] = star (image w ℚ_[p]) := by ext <;> simp [image]
    rw [show b = _ from congrArg r e]
    exact (Plane.read_pair hi _).trans (image_norm p w hw _)
  have hp : (p.val : ℚ_[p]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (hab.symm ▸ hp)
  have hav : 0 ≤ a.valuation := valuation_nonneg p i hi w
  have hbv : 0 ≤ b.valuation := valuation_nonneg p i hi (star w)
  have hs : a.valuation + b.valuation = 1 := by
    rw [← Padic.valuation_mul ha hb, hab, Padic.valuation_p]
  change (r (z (turn _ _))).valuation ^ 2 = 1
  rw [point_over,map_mul,map_pow,AlgHom.commutes]
  change ((p.val : ℚ_[p])⁻¹ * a^2).valuation ^ 2 = 1
  rw [Padic.valuation_mul (inv_ne_zero hp) (pow_ne_zero _ ha),
    Padic.valuation_inv, Padic.valuation_p, Padic.valuation_pow]
  rcases show a.valuation = 0 ∨ a.valuation = 1 by omega with h|h <;> rw [h] <;> decide

lemma correct (x : Loop ℚ_[p]) :
    ∃ y, x - turn (algebraMap ℚ ℚ_[p]) y ∈ (C ℚ_[p]).bounded ∧
      ∀ q : Nat.Primes, q ≠ p → y ∈ (C ℚ).boundedAt q := by
  by_cases hx : x ∈ (C ℚ_[p]).bounded
  · exact ⟨0,by simpa, fun _ _ => zero_mem _⟩
  obtain ⟨i,hi⟩ := split_of_unbounded x hx
  have hp : p.val % 4 ≠ 3 := by
    intro h
    simpa [hi,norm_i i hi] using norm_inert p h i 1
  obtain ⟨w,hw⟩ := exists_prime p hp
  let f := turn (algebraMap ℚ ℚ_[p])
  let v := ord p i hi
  let y := point p w hw
  refine ⟨(v x * v (f y)) • y, (bounded_iff_zero p i hi _).mpr ?_,
    fun q hq => zsmul_mem (bounded_point p w hw hq) _⟩
  change v (x - f _) = 0
  have h : v (f y) ^ 2 = 1 := point_ord p i hi w hw
  rw [map_sub,map_zsmul,map_zsmul,smul_eq_mul,mul_assoc,← sq,h,mul_one,sub_self]

end Divisor

theorem divApproximation : (C ℚ).DivApproximation := by
  let f (p : Nat.Primes) := turn (algebraMap ℚ ℚ_[p])
  let B (p : Nat.Primes) := (C ℚ_[p]).bounded
  intro x hx
  have h : {p | x p ∉ B p}.Finite := hx
  let s := h.toFinset
  choose y hy hy' using fun p => Divisor.correct p (x p)
  refine ⟨∑ p ∈ s, y p, fun p => ?_⟩
  change x p - f p (∑ q ∈ s, y q) ∈ B p
  rw [map_sum]
  by_cases hp : p ∈ s
  · rw [← Finset.add_sum_erase _ _ hp, ← sub_sub]
    exact (B p).sub_mem (hy p)
      ((B p).sum_mem fun q hq => hy' q _ (Finset.mem_erase.mp hq).1.symm)
  exact (B p).sub_mem (by simpa [s] using hp)
    ((B p).sum_mem fun q hq => hy' q _ (ne_of_mem_of_not_mem hq hp).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo
