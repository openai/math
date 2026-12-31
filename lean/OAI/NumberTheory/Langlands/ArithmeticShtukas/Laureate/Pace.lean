module

public import OAI.NumberTheory.Langlands.DG.DMap.DMap
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-!
# Price-preserving maps, allowing zero speed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open Limits

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C]
variable {P : Price A.triCat} {Q : Price B.triCat} {R : Price C.triCat}
  {F F' : Enh A B} {G : Enh B C} {k l : ℝ}

structure Pace (P : Price A.triCat) (Q : Price B.triCat) (k : ℝ) (F : Enh A B) : Prop where
  nonneg : 0 ≤ k
  high ⦃t X⦄ : P.High t X → Q.High t (F.ob X)
  low ⦃t X⦄ : P.Low t X → Q.Low t (F.ob X)
  charge (X) : Q.Z (F.ob X) = k * P.Z X
  mass (X) : Q.mass (F.ob X) = k * P.mass X

namespace Pace

lemma zero (z : ∀ X, IsZero (F.ob X)) : Pace P Q 0 F where
  nonneg := le_rfl
  high _ X _ := Q.high_zero _ (z X)
  low _ X _ := Q.low_zero _ (z X)
  charge X := by rw [Q.Z_zero (z X)]; simp
  mass X := by rw [Q.mass_eq_zero_iff.mpr (z X)]; simp

lemma one : Pace P Q 1 F ↔ P.Display Q F.h := by
  constructor
  · exact fun a => ⟨F.exact, fun X => by simpa using! a.charge X, a.high, a.low⟩
  · exact fun a => ⟨zero_le_one, a.high, a.low, fun X => by simpa using! a.charge X,
      fun X => by simpa using! a.mass X⟩

lemma refl (P : Price A.triCat) : Pace P P 1 A.eta :=
  one.mpr (by rw [A.eta_h]; exact .refl P)

lemma isoObj (a : Pace P Q k F) (e : ∀ X, F.ob X ≅ F'.ob X) : Pace P Q k F' :=
  ⟨a.nonneg, fun _ _ h => Q.high_iso (a.high h) (e _),
    fun _ _ h => Q.low_iso (a.low h) (e _),

    fun X => (Q.Z_iso (e X)).symm.trans (a.charge X),
    fun X => (Q.mass_iso (e X)).symm.trans (a.mass X)⟩

lemma iso (a : Pace P Q k F) (e : F ≅ F') : Pace P Q k F' :=
  a.isoObj ((isoH e).app)

lemma trans (a : Pace P Q k F) (b : Pace Q R l G) : Pace P R (k*l) (G.comp F) where
  nonneg := mul_nonneg a.nonneg b.nonneg
  high _ _ h := b.high (a.high h)
  low _ _ h := b.low (a.low h)
  charge X := (b.charge (F.ob X)).trans (by rw [a.charge,Complex.ofReal_mul]; ring)
  mass X := (b.mass (F.ob X)).trans (by rw [a.mass]; ring)

lemma reflect (b : Pace Q R 1 G) (a : Pace P R k (G.comp F)) : Pace P Q k F :=
  let d := one.mp b
  ⟨a.nonneg, fun _ _ h => d.high_iff.mp (a.high h), fun _ _ h => d.low_iff.mp (a.low h),
    fun X => (d.charge _).symm.trans (a.charge X), fun X => (d.mass _).symm.trans (a.mass X)⟩

lemma zeroObj (a : Pace P Q 0 F) (X) : IsZero (F.ob X) :=
  Q.mass_eq_zero_iff.mp ((a.mass X).trans (zero_mul _))

lemma of_rep_shows {D : A ⟶ B} (h : D.Shows P Q k) : Pace P Q k D.rep :=
  ⟨h.pos.le, h.high, h.low, h.charge, h.mass⟩

lemma of_shows (h : (DMap.mk F).Shows P Q k) : Pace P Q k F :=
  (of_rep_shows h).iso (DMap.mkRepIso _)

lemma shows (a : Pace P Q k F) (pos : 0 < k) : (DMap.mk F).Shows P Q k :=
  let b := a.iso (DMap.mkRepIso _).symm
  ⟨pos, b.charge, b.high, b.low⟩

end Pace

variable {J : Type}

def Speed (p : J → Price A.triCat) (q : J → Price B.triCat) (k : ℝ) (F : Enh A B) : Prop :=
  ∀ i, Pace (p i) (q i) k F

namespace Speed

variable {p : J → Price A.triCat} {q : J → Price B.triCat} {r : J → Price C.triCat}

lemma zero (z : ∀ X, IsZero (F.ob X)) : Speed p q 0 F := fun _ => Pace.zero z

lemma one : Speed p q 1 F ↔ ∀ i, (p i).Display (q i) F.h :=
  forall_congr' fun _ => Pace.one

lemma refl (p : J → Price A.triCat) : Speed p p 1 A.eta := fun _ => Pace.refl _

lemma iso (a : Speed p q k F) (e : F ≅ F') : Speed p q k F' :=
  fun i => (a i).iso e

lemma trans (a : Speed p q k F) (b : Speed q r l G) : Speed p r (k*l) (G.comp F) :=
  fun i => (a i).trans (b i)

lemma pre (a : Speed p q 1 F) (b : Speed q r k G) : Speed p r k (G.comp F) :=
  one_mul k ▸ a.trans b

lemma post (a : Speed p q k F) (b : Speed q r 1 G) : Speed p r k (G.comp F) :=
  mul_one k ▸ a.trans b

lemma reflect (b : Speed q r 1 G) (a : Speed p r k (G.comp F)) : Speed p q k F :=
  fun i => (b i).reflect (a i)

end Speed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
