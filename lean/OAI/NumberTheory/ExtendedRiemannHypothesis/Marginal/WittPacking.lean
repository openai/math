module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e : ℕ} [Fact q.Prime]
local notation "W" => TruncatedWittVector q e

section Naturality

variable {R S : Type} [CommRing R] [CommRing S]
open WittVector (truncate truncate_surjective)

private def via (g : WittVector q R →+* S) (f : W R → S)
    (h : ∀ x, f (truncate e x) = g x) : W R →+* S where
  toFun := f
  map_zero' := by rw [← map_zero (truncate e (R := R)), h, map_zero]
  map_one' := by rw [← map_one (truncate e (R := R)), h, map_one]
  map_add' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_add, h, h, h, map_add]
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := truncate_surjective q e R x
    obtain ⟨y, rfl⟩ := truncate_surjective q e R y
    rw [← map_mul, h, h, h, map_mul]

/-- Apply a homomorphism coefficientwise in truncated Witt vectors. -/
public def map (f : R →+* S) : W R →+* W S :=
  via ((truncate e).comp (WittVector.map f))
    (fun x => .mk q (fun i => f (x.coeff i))) (by intro x; ext; simp)

@[simp]
public theorem coeff_map (f : R →+* S) (x : W R) (i) :
    (map f x).coeff i = f (x.coeff i) := by rfl

private theorem pow_zero [CharP R q] : (q : W R) ^ e = 0 := by
  rw [← map_natCast (truncate e), ← map_pow, ← RingHom.mem_ker, WittVector.mem_ker_truncate]
  exact fun _ h => WittVector.coeff_p_pow_eq_zero _ _ h.ne

variable (q e) in
/-- Truncated Teichmüller. -/
public def teich : R →*₀ W R where
  toFun x := truncate e (WittVector.teichmuller q x)
  map_one' := by simp
  map_mul' := by simp
  map_zero' := by simp

@[simp]
public theorem map_teich (f : R →+* S) (x : R) :
    map f (teich q e x) = teich q e (f x) := by
  change map _ (truncate _ (WittVector.teichmuller _ x)) =
    truncate _ (WittVector.teichmuller _ _)
  rw [← WittVector.map_teichmuller]
  ext
  simp only [coeff_map, WittVector.coeff_truncate, WittVector.map_coeff]

end Naturality

/-! ## A basis lifted from characteristic q -/

section Approximation

variable {R ι : Type} [CommRing R] [CharP R q] [PerfectRing R q] [Algebra (ZMod q) R]
variable (b : Module.Basis ι (ZMod q) R)
open WittVector (teichmuller constantCoeff truncate)

/-- Lift one digit of a Witt vector: after correcting by a combination
of basis lifts, the constant coefficient vanishes so we can divide by q. -/
private theorem approxStep [Fintype ι] (x : WittVector q R) :
    ∃ (a : ι → ℕ) (y : WittVector q R), x = (∑ i, a i * teichmuller q (b i)) + q * y := by
  let z := constantCoeff x
  let a i := (b.repr z i).val
  have lift (i) : (a i : R) = algebraMap (ZMod q) R (b.repr z i) := by
    rw [← map_natCast (algebraMap (ZMod q) R)]
    congr 1
    exact ZMod.natCast_zmod_val _
  use a
  have : (q : WittVector q R) ∣ x - ∑ i, a i * teichmuller q (b i) := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_mul, map_natCast, lift]
    change z = ∑ i, _ * b i
    simp_rw [← Algebra.smul_def]
    exact (b.sum_repr z).symm
  obtain ⟨y, hy⟩ := this
  exact ⟨y, sub_eq_iff_eq_add'.mp hy⟩

private theorem approx [Fintype ι] (x : WittVector q R) (d : ℕ) :
    ∃ (a : ι → ℕ) (y : WittVector q R),
      x = (∑ i, a i * teichmuller q (b i)) + (q : WittVector q R) ^ d * y := by
  induction d generalizing x with
  | zero => exact ⟨0, x, by simp⟩
  | succ d ih =>
    obtain ⟨a, y, rfl⟩ := approxStep b x
    obtain ⟨a', z, rfl⟩ := ih y
    refine ⟨fun i => a i + q * a' i, z, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, mul_add, ← add_assoc, ← mul_assoc, pow_succ']

include b in
variable (e) in
/-- The `(ℤ/q^e)^ι` coordinates surject onto the Witt vectors via basis lifts. -/
private theorem exists_pack_surjective [Finite ι] :
    ∃ f : (ι → ZMod (q ^ e)) →+ W R, Function.Surjective f := by
  let := Fintype.ofFinite ι
  let c : ZMod (q ^ e) →+* W R :=
    ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow, pow_zero])) _
  refine ⟨{ toFun := fun a => ∑ i, c (a i) * teich q e (b i)
            map_zero' := by simp
            map_add' := by simp [add_mul, Finset.sum_add_distrib] }, ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective q e R x
  obtain ⟨a, y, rfl⟩ := approx b x e
  refine ⟨fun i => a i, ?_⟩
  change (∑ i, c (a i) * teich q e (b i)) = _
  simp only [map_natCast, map_add, map_sum, map_mul, map_pow, pow_zero, zero_mul, add_zero]
  rfl

end Approximation

variable (q e) in
/-- Pack the prime-power labels bijectively onto a finite Witt grid. -/
public theorem galois_pack {n : ℕ} (hn : n ≠ 0) :
    Nonempty ((Fin n → ZMod (q ^ e)) ≃+ W (GaloisField q n)) := by
  let := Fintype.ofFinite (GaloisField q n)
  obtain ⟨f, hf⟩ := exists_pack_surjective e
    (Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q hn))
  refine ⟨AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hf, ?_⟩)⟩
  rw [TruncatedWittVector.card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ hn, pow_right_comm]

/-! ## The grid seen in a fixed algebraically closed field -/

/-- A Witt grid encoding n-tuples. -/
public structure Grid (q : ℕ) [Fact q.Prime] (e n : ℕ) (F : Type) [Field F] where
  /-- The `q^n`-element scalar grid. -/
  grid : Finset F
  card : grid.card = q ^ n
  unit_pow : ∀ {x y}, x ∈ grid → y ∈ grid → x ≠ y → (x - y) ^ (q ^ n - 1) = 1
  /-- Encode a prime-power n-tuple as one truncated Witt vector. -/
  enc : (Fin n → ZMod (q ^ e)) →+ TruncatedWittVector q e F
  injective : Function.Injective enc
  inside : ∀ x i, (enc x).coeff i ∈ grid
  covers : ∀ y : TruncatedWittVector q e F, (∀ i, y.coeff i ∈ grid) → y ∈ Set.range enc

variable (q e) in
/-- Embed the Galois field in F to construct the grid. -/
public theorem grid_nonempty (F : Type) [Field F] [IsAlgClosed F] [CharP F q] {n : ℕ}
    (hn : n ≠ 0) : Nonempty (Grid q e n F) := by
  classical
  let := Fintype.ofFinite (GaloisField q n)
  have card := GaloisField.card q _ hn
  rw [Nat.card_eq_fintype_card] at card
  let := ZMod.algebra F q
  let f : GaloisField q n →+* F := (IsAlgClosed.lift (R := ZMod q)).toRingHom
  obtain ⟨b⟩ := galois_pack q e hn
  refine ⟨{ grid := Finset.univ.image f
            card := ?_
            unit_pow := ?_
            enc := (map f).toAddMonoidHom.comp b.toAddMonoidHom
            injective := ?_
            inside := ?_
            covers := ?_ }⟩
  · rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, card]
  · intro x y hx hy h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hy
    have : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne f h)
    rw [← map_sub, ← map_pow, ← card, FiniteField.pow_card_sub_one_eq_one _ this, map_one]
  · intro x y h
    change map f (b x) = map f (b y) at h
    apply b.injective
    ext i
    apply f.injective
    rw [← coeff_map, h, coeff_map]
  · intro x i
    change (map f (b x)).coeff i ∈ _
    rw [coeff_map]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    choose x hx using hy
    refine ⟨b.symm (.mk q x), ?_⟩
    change map f (b _) = y
    rw [AddEquiv.apply_symm_apply]
    ext i
    rw [coeff_map, TruncatedWittVector.coeff_mk, hx]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
