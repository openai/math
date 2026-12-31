module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
import OAI.NumberTheory.Langlands.ArrayCost
import OAI.NumberTheory.Langlands.CutsGap
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Operations
import OAI.NumberTheory.Langlands.Ctx.ShapeBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace PostHeight
open scoped ENNReal
open ENNReal (ofReal)

structure Data (K : WordKit) where
  atWord : ∀ X, (K.sys X).Height
  rename {X Y : Word} (f : X.Ar Y) (hf : Function.Surjective f) {a} (p : (K.sys X).pred a) :
    atWord Y (K.cyl f p) = atWord X p
  rect_le {X Y a b} (p : (K.sys X).pred a) (q : (K.sys Y).pred b)
      (hp : atWord X p ≠ ∞) (hq : atWord Y q ≠ ∞) :
    atWord (X.pair Y) ((K.sys (X.pair Y)).rect
      (K.cyl (X.inl Y) p) (K.cyl (X.inr Y) q)) ≤
      ofReal ((K.sys X).len p) * atWord Y q +
        ofReal ((K.sys Y).len q) * atWord X p
  corect_le {X Y a b} (p : (K.sys X).pred a) (q : (K.sys Y).pred b)
      (hp : atWord X p ≠ ∞) (hq : atWord Y q ≠ ∞) :
    atWord (X.pair Y) ((K.sys (X.pair Y)).corect
      (K.cyl (X.inl Y) p) (K.cyl (X.inr Y) q)) ≤
      ofReal ((K.sys X).len (⊤ : (K.sys X).pred a) - (K.sys X).len p) * atWord Y q +
        ofReal ((K.sys Y).len (⊤ : (K.sys Y).pred b) - (K.sys Y).len q) * atWord X p

private theorem extend {x y p q r : ℝ≥0∞}
    (hz : x = 0 → r = 0) (hw : y = 0 → r = 0)
    (h : p ≠ ∞ → q ≠ ∞ → r ≤ x * q + y * p) :
    r ≤ x * q + y * p := by
  by_cases hx : x = 0
  · simp [hz hx]
  by_cases hy : y = 0
  · simp [hw hy]
  by_cases hp : p = ∞
  · simp [hp, ENNReal.mul_top hy]
  by_cases hq : q = ∞
  · simp [hq, ENNReal.mul_top hx]
  exact h hp hq

variable {K : WordKit} (D : Data K)
  {X Y : Word} {a b : Mat}

private theorem zero {p : (K.sys X).pred a} (h : ofReal ((K.sys X).len p) = 0) :
    p = ⊥ := by
  symm
  apply (K.sys X).strict.eq_of_le bot_le
  simpa using ENNReal.ofReal_eq_zero.mp h

private theorem rect (p : (K.sys X).pred a) (q : (K.sys Y).pred b) :
    D.atWord (X.pair Y) ((K.sys (X.pair Y)).rect
      (K.cyl (X.inl Y) p) (K.cyl (X.inr Y) q)) ≤
      ofReal ((K.sys X).len p) * D.atWord Y q +
        ofReal ((K.sys Y).len q) * D.atWord X p := by
  refine extend ?_ ?_ (D.rect_le p q)
  · intro h
    simp [zero h]
  · intro h
    simp [zero h]

private theorem full {p : (K.sys X).pred a}
    (h : ofReal ((K.sys X).len (⊤ : (K.sys X).pred a) - (K.sys X).len p) = 0) :
    p = ⊤ :=
  (K.sys X).strict.eq_of_le le_top (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h))

private theorem corect (p : (K.sys X).pred a) (q : (K.sys Y).pred b) :
    D.atWord (X.pair Y) ((K.sys (X.pair Y)).corect
      (K.cyl (X.inl Y) p) (K.cyl (X.inr Y) q)) ≤
      ofReal ((K.sys X).len (⊤ : (K.sys X).pred a) - (K.sys X).len p) * D.atWord Y q +
        ofReal ((K.sys Y).len (⊤ : (K.sys Y).pred b) - (K.sys Y).len q) * D.atWord X p := by
  refine extend ?_ ?_ (D.corect_le p q)
  · intro h
    simp [full h]
  · intro h
    simp [full h]

private theorem cyl_inl (Z : Word) (p : (K.sys X).pred a) :
    D.atWord (X.pair Z) (K.cyl (X.inl Z) p) ≤ D.atWord X p := by
  have h := rect D p (⊤ : (K.sys Z).pred Mat.one)
  have one : Fintype.card (Idx Mat.one) = 1 := by rfl
  rw [RawPP.Hom.app_top, PP.rect_top, RawPP.Height.cols, one, UnitPP.len_one] at h
  simpa using h

private theorem cyl (f : X.Ar Y) (p : (K.sys X).pred a) :
    D.atWord Y (K.cyl f p) ≤ D.atWord X p := by
  induction n : Fintype.card Y.pos - Fintype.card X.pos using Nat.strong_induction_on
      generalizing X with
  | h n' ih =>
    by_cases hf : Function.Surjective f
    · exact (D.rename f hf p).le
    obtain ⟨i, hi⟩ := not_forall.mp hf
    let Z : Word := .leaf (Y.lab i)
    let g : (X.pair Z).Ar Y :=
      f.join (.leaf _ i) (fun k _ eq => hi ⟨k, eq⟩)
    have fg : (X.inl Z).seq g = f := Ctx.Emb.ext (fun _ => rfl)
    rw [← fg, K.cyl_seq]
    refine (ih _ ?_ g _ rfl).trans (cyl_inl D _ _)
    have m := Fintype.card_le_of_injective g g.injective
    have e : Fintype.card (X.pair Z).pos = Fintype.card X.pos + 1 :=
      (Fintype.card_sum (α := X.pos) (β := Z.pos))
    omega

theorem Data.to_height :
    ∃ h : K.Height, h.atWord = D.atWord :=
  ⟨{ atWord := D.atWord
     cyl_le := fun f _ p => cyl D f p
     rect_le := rect D
     corect_le := corect D }, rfl⟩

end PostHeight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
