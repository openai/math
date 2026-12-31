module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDiag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Swatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Matin

/-!
# Reducing the lagged product onto the static axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold

open scoped Ac
open FundamentalCurve LatticeModifications Slot

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]

/-- Fold by an arbitrary relative offset `z` between axes. -/
structure Bolt (L : T.Lock) where
  pin (z : T.Z) : (L.prod (Option Unit)).Spec L.unary
  none_eq {X} (x : L.unary.pred X) (z) : (pin z).sp (L.axis none x) = x
  some_eq {X} (x : L.unary.pred X) (z) : (pin z).sp (L.axis (some ()) x) = L.shift z x

namespace Bolt

open CategoryTheory.Langlands

variable {L : T.Lock} (b : Bolt L)

/-- Landing specialization in the unary system. -/
abbrev tie : (L.prod (Option Unit)).Spec T.unary :=
  L.unarySub.incl.spec.comp (b.pin 1)

/-- Push Swatch rectangles. -/
def Repeats : Prop :=
  ∀ z {X Y} {x : (L.prod (Option Unit)).pred (X ⊗ₒ Y)}, Swatch x → Quilted ((b.pin z).sp x)

variable {p : ℕ} [Fact p.Prime]

section

variable {D : WireSys B.R.N} (F : T.Z) (r : L.unary.Emb D)

/-- Observations at a lag. -/
def cast (k : ℤ) : (L.prod (Option Unit)).Spec D :=
  r.spec.comp (b.pin (F ^ k))

lemma cast_zero (s : T.unary.Emb D) (he : ∀ {X} (x : L.unary.pred X),
      s (L.unarySub.incl x) = r x)
    {X} (x : (L.prod (Option Unit)).pred X) :
    (b.cast F r 0).sp x = s (b.tie.sp x) := by
  simp [cast, tie, he]

end

variable [GenericKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]

/-- The slot activation at one donor. -/
def Warm (g : TFun B.R.N (FB C)) (F : T.Z) (r : Still L.unary g)
    (d : Diary p C) : Prop :=
  ∀ {X} (x : (L.prod (Option Unit)).pred X), Matin d (V := g X) (fun k => (b.cast F r k).sp x)

end Bolt
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
