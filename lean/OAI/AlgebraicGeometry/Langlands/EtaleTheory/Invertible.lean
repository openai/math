module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoeffStalk
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Invertibility of the order -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Spc} {m n : ℕ}

abbrev Site.Pt.F (p : etale.Pt X) : Type :=
  (p.probe : GeoFld)

/-- The order is invertible on X. -/
def InvertibleOn (X : Spc) (n : ℕ) : Prop :=
  ∀ p : etale.Pt X, (n : p.F) ≠ 0

namespace InvertibleOn

lemma pull (h : InvertibleOn X n) (f : Y ⟶ X) : InvertibleOn Y n :=
  fun q => h (q.map f)

lemma one (X : Spc) : InvertibleOn X 1 :=
  fun _ => by rw [Nat.cast_one]; exact one_ne_zero

lemma pow (h : InvertibleOn X n) (a : ℕ) : InvertibleOn X (n^a) :=
  fun p => by rw [Nat.cast_pow]; exact pow_ne_zero _ (h p)

lemma mul (h : InvertibleOn X m) (h' : InvertibleOn X n) : InvertibleOn X (m*n) :=
  fun p => by rw [Nat.cast_mul]; exact mul_ne_zero (h p) (h' p)

lemma of_dvd (h : InvertibleOn X n) (hd : m ∣ n) : InvertibleOn X m :=
  fun p => by
    obtain ⟨k,rfl⟩ := hd
    intro e
    exact h p (by rw [Nat.cast_mul,e,zero_mul])

variable {A : CommAlgCat.{0} ℤ}

lemma onSpec (h : IsUnit (n : A)) : InvertibleOn (Spec A) n := by
  intro p
  let φ : A ⟶ CommAlgCat.of ℤ p.F := p.x.app (𝟙 _)
  rw [← map_natCast φ.hom n]
  exact (h.map φ.hom).ne_zero

lemma _root_.OAI.AlgebraicGeometry.Langlands.EtaleTheory.isUnit_of_geo (a : A)
    (h : ∀ (K : GeoFld) (φ : A ⟶ aff K), φ a ≠ 0) : IsUnit a := by
  by_contra e
  obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _
    (mt Ideal.span_singleton_eq_top.mp e)
  let := Ideal.Quotient.field M
  let K := AlgebraicClosure (A ⧸ M)
  let g := algebraMap (A ⧸ M) K
  let φ : A ⟶ aff K := ofRingMap (g.comp (Ideal.Quotient.mk M))
  apply h (GeoFld.of K) φ
  change g (Ideal.Quotient.mk M a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (Ideal.subset_span rfl)), map_zero]

lemma isUnit_at (h : InvertibleOn X n) (x : X A) : IsUnit (n : A) := by
  refine isUnit_of_geo _ fun K φ => ?_
  simpa [map_natCast] using h ⟨K,ofPoint (X.map φ x)⟩

lemma spec_iff {R : Type} [CommRing R] : InvertibleOn (spec R) n ↔ IsUnit (n : R) :=
  ⟨fun h => h.isUnit_at (𝟙 _), onSpec (A := aff R)⟩

lemma over {R : Type} [CommRing R] (f : X ⟶ spec R) (h : IsUnit (n : R)) :
    InvertibleOn X n :=
  (spec_iff.mpr h).pull f

lemma atField {K : Type} [Field K] (x : spec K ⟶ X) (h : InvertibleOn X n) :
    (n : K) ≠ 0 :=
  (spec_iff.mp (h.pull x)).ne_zero

end InvertibleOn

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
