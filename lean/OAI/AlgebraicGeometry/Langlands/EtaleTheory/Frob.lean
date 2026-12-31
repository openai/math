module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Geometric Frobenius and fixed points
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  (p : ℕ) [Fact p.Prime] [CharP Ω p] (n : ℕ)

/-- Geometric Frobenius for cardinality p^n, i.e. inverse to raising
to p^n. -/
def gFrob : Ω ≃+* Ω := (frobeniusEquiv Ω p).symm ^ n

def GFSubfield : Subfield Ω := (gFrob Ω p n).toRingHom.eqLocusField (RingHom.id _)

def spGF : spec Ω ⟶ spec Ω := sp (gFrob Ω p n).toRingHom

variable {Ω} {X Y : Space ℤ}

/-- Fixed by geometric Frobenius. -/
def GFFixed (x : spec Ω ⟶ X) : Prop :=
  spGF Ω p n ≫ x = x


lemma gFrob_symm (x : Ω) :
    (gFrob Ω p n).symm x = x ^ p ^ n := by
  induction n generalizing x with
  | zero => simp [gFrob]; rfl
  | succ n ih =>
    rw [pow_succ, pow_mul, gFrob, pow_succ]
    change ((gFrob Ω p n).symm x)^p = _
    rw [ih]

lemma gFrob_apply_pow (x : Ω) : gFrob Ω p n x ^ p ^ n = x := by
  rw [← gFrob_symm, RingEquiv.symm_apply_apply]

lemma memGF (x : Ω) :
    x ∈ GFSubfield Ω p n ↔ gFrob Ω p n x = x := Iff.rfl

lemma memGF' (x : Ω) : x ∈ GFSubfield Ω p n ↔ x ^ p ^ n = x := by
  rw [memGF, ← gFrob_symm, RingEquiv.symm_apply_eq, eq_comm]

lemma spGF_zero : spGF Ω p 0 = 𝟙 _ := by simp [spGF, gFrob]; rfl

lemma spGF_add (m) : spGF Ω p (n+m) = spGF Ω p n ≫ spGF Ω p m := by
  unfold spGF gFrob
  rw [pow_add, ← sp_comp]; rfl

variable (Ω) in
lemma cardGF (hn : n ≠ 0) : Nat.card (GFSubfield Ω p n) = p^n := by
  let f : Polynomial Ω := Polynomial.X^(p^n) - Polynomial.X
  have hp := (Fact.out (p := p.Prime)).one_lt
  have hf : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hn hp
  have h : (GFSubfield Ω p n : Set Ω) = f.rootSet Ω := by
    ext x
    rw [Polynomial.mem_rootSet_of_ne hf]
    simp [f, sub_eq_zero, memGF']
  change Nat.card ↥(GFSubfield Ω p n : Set Ω) = _
  rw [h, Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree
    (galois_poly_separable p _ (dvd_pow (dvd_refl p) hn)) (IsAlgClosed.splits _)]
  exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hn hp

variable (Ω) in
lemma finiteGF (hn : n ≠ 0) : Finite (GFSubfield Ω p n) :=
  Nat.finite_of_card_ne_zero (by
    rw [cardGF Ω p n hn]
    exact pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)

lemma gfFixed_sp {R : Type} [CommRing R] (x : R →+* Ω) :
    GFFixed p n (sp x) ↔ ∀ r, x r ∈ GFSubfield Ω p n := by
  rw [GFFixed, spGF, ← sp_comp, spec.sp_injective.eq_iff]
  exact ⟨fun h r => DFunLike.congr_fun h r, fun h => RingHom.ext h⟩

lemma gfFixed_subfield : GFFixed p n (sp (GFSubfield Ω p n).subtype) :=
  (gfFixed_sp ..).mpr fun x => x.prop


variable {p n} {x : spec Ω ⟶ X}

lemma GFFixed.comp (h : GFFixed p n x) (f : X ⟶ Y) : GFFixed p n (x ≫ f) := by
  rw [GFFixed, ← Category.assoc, h]

lemma GFFixed.of_comp (f : X ⟶ Y) [Mono f] (h : GFFixed p n (x ≫ f)) :
    GFFixed p n x := by
  rwa [GFFixed, ← cancel_mono f, Category.assoc]

lemma gfFixed_zero (p : ℕ) [Fact p.Prime] [CharP Ω p] (x : spec Ω ⟶ X) :
    GFFixed p 0 x := by
  rw [GFFixed, spGF_zero, Category.id_comp]

lemma GFFixed.mul (h : GFFixed p n x) (m : ℕ) : GFFixed p (n*m) x := by
  induction m with
  | zero => rw [mul_zero]; exact gfFixed_zero _ _
  | succ m ih => rw [GFFixed, Nat.mul_succ, spGF_add, Category.assoc, h, ih]

lemma GFFixed.descend [IsScheme X] (h : GFFixed p n x) :
    ∃ y, sp (GFSubfield Ω p n).subtype ≫ y = x := by
  obtain ⟨R, _, i, v, hi, rfl⟩ := spec.chart_at x
  have := hi.mono
  have hf := (gfFixed_sp p n v).mp (GFFixed.of_comp i h)
  exact ⟨sp (v.codRestrict _ hf) ≫ i, by rw [← Category.assoc, ← sp_comp]; rfl⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
