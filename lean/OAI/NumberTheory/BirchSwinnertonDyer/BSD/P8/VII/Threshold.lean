module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Door
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol.Polar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt

/-!
# Ramified places: zero H¹ by Cartier self-duality
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open _root_.CategoryTheory CategoryTheory Function Common Common.CRep

variable {K : Type} [Field K] {A : AV K}

namespace SymPol
variable (p : SymPol A)

lemma degree_one [IsIso p.φ] : p.degree = 1 := by
  let f := algebraMap K (AlgebraicClosure K)
  have h : Injective (p.φ.app f) := (GS.isoPt (asIso p.φ) f).injective
  rw [degree, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext (h (Eq.trans x.property y.property.symm))⟩, ⟨0⟩⟩

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

lemma injective_two [CharZero K] (h : Odd p.degree) (i : K →+* Ω) :
    Injective (ntors.map 2 (p.φ.app i)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let G := (p.φ.app i).ker
  let y : G := ⟨x.val, congr($(hx).val)⟩
  have h2 : (2 : ℕ) • y = 0 := Subtype.ext x.property
  have hk := KilledBy.card G y
  rw [p.degree_eq i] at h
  change Odd (Nat.card G) at h
  obtain ⟨k, hk'⟩ := h
  rw [hk', add_smul, mul_comm, mul_smul, h2, smul_zero, one_smul, zero_add] at hk
  exact Subtype.ext congr($(hk).val)


end SymPol

variable [NumberField K] [Places K] (v : Place K)

local notation "k" => algebraMap K v.Completion

private lemma h0 (M : CRep ℤ (GalAbs v.Completion)) (h : ∀ x : M, x ∈ M.invariants → x = 0) :
    Nat.card (M.H 0) = 1 := by
  rw [Nat.card_congr M.h0Equiv.toEquiv, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext ((h _ x.property).trans (h _ y.property).symm)⟩, ⟨0⟩⟩

private lemma silence (p : SymPol A) (hp : Odd p.degree)
    (odd : ‖((2 : ℕ) : v.Completion)‖ = 1)
    (h : ∀ x : (A.bc k).pts v.Completion, (2 : ℕ) • x = 0 → x = 0) :
    Subsingleton (V (A.bc k)).H1 := by
  let X := A.bc k
  let Y := A.dual.bc k
  let f : X.torsGal 2 ⟶ Y.torsGal 2 := Vmap (p.φ.bc k)
  let P : Biext X.toGS Y.toGS := A.poincare.bc k
  let cup := P.torsPair 2
  have nd : cup.map.Nondegenerate := (A.poincare_isDuality.bc k).torsPair_nd 2
  have eq := cup.euler_cup v nd
  have bij : Bijective f := by
    let := Fintype.ofFinite (X.torsGal 2)
    let := Fintype.ofFinite (Y.torsGal 2)
    rw [Fintype.bijective_iff_injective_and_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact ⟨p.injective_two hp ((algebraMap _ _).comp k), (muRep.cycl _).cyclic.card_pair nd⟩
  have x (x : X.torsGal 2) (hx : x ∈ (X.torsGal 2).invariants) := quiet X h x hx
  have y (y : Y.torsGal 2) (hy : y ∈ (Y.torsGal 2).invariants) : y = 0 := by
    obtain ⟨z,rfl⟩ := bij.2 y
    rw [x z, map_zero]
    exact fun σ => bij.1 ((f.comm _ z).trans (hy σ))
  rw [h0 v _ x, h0 v _ y, Nat.card_congr (X.torsGalEquiv 2).toEquiv,
    X.card_ntors, Nat.cast_pow, norm_pow, odd, one_pow, one_pow, one_mul,
    Nat.cast_one, one_mul] at eq
  exact (Nat.card_eq_one_iff_unique.mp (by exact_mod_cast eq.symm)).1

private lemma norm_two {L : Type} [NontriviallyNormedField L] [LocalFld L]
    (oddly : ((2 : ℕ):LocalRes L) ≠ 0) : ‖((2 : ℕ):L)‖ = 1 := by
  have h := LocalInt.isUnit_iff.mp
    ((IsLocalRing.residue_ne_zero_iff_isUnit ((2 : ℕ):LocalInt L)).mp (by rw [map_natCast]; exact oddly))
  exact (congrArg norm (map_natCast (algebraMap (LocalInt L) L) 2)).symm.trans h

variable {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F] [IsGalois K F]
    {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ)

lemma Door.ramified (p : SymPol A) (hp : Odd p.degree) (v : FPlace K)
    (oddly : ((2 : ℕ):LocalRes v.Completion) ≠ 0)
    (h : ∀ x : (A.bc (algebraMap K v.Completion)).pts v.Completion, (2 : ℕ) • x = 0 → x = 0) :
    Subsingleton (V (T.B.bc (algebraMap K v.Completion))).H1 := by
  obtain ⟨e,-⟩ := T.common_V (algebraMap K v.Completion)
  have : Subsingleton (V (A.bc (algebraMap K v.Completion))).H1 :=
    silence (.finite v) p hp (norm_two oddly) h
  exact (h1Congr e).injective.subsingleton

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
