module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Step
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Law
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Selector
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Coupled
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Selector.StackDefs

/-!
# Grade label at C₀

The label couples both centerings. Also its events admit internal lifts by
grade-wise projectors, explicit on T events.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet MeasureTheory

section
variable [UPTheory] {u : Ultrafilter ℕ}
variable {C D : Sheet}
  [C.Ab] [C.Length] [C.Tensor] [C.Rectangle] [C.ProductLength]
  [D.Ab] [D.Length] [D.Complete] [D.Tensor]
variable {F : (UP u (fun _ => C)).Map D} [F.Sym] {β : Beta}

structure GradeStep (S : Finset TBin) [Nonempty S] (s : ℕ → Sample C β)
    (w : Step F β)
    (L : Label w.l.tgt.End GVal) : Prop where
  coupled : CoupledPlane S w.cen w.unc L

  euler (I : Type) [Fintype I] :
    ∫ x, GVal.q β (∑ j, (x j).g) ∂(L.power I).law =
      Fintype.card I * w.e (β.sq (Pi.single 0 1)) (β.sq (Pi.single 1 1))

  unary_euler (p q) :
    w.e (β.sq p) (β.sq q) = ∫ x, (quadM x.g p * quadM x.g q -
      (β : ℝ) * (p ⬝ᵥ x.g.mulVec q)^2) ∂L.law

  internal (E) : ∃ A : (n : ℕ) → Set (s n).chain.ι,
    w.l.Arr w.l (fun n => ((s n).fil.stack.selector (A n)).arr) (L.proj E)
  sel (E) : w.l.Arr w.l
    (fun n => ((s n).fil.stack.selector
      {a | ((s n).t a).clamp S ∈ E}).arr)
    (L.gradeSel S E).arr

  internal_word (I : Type) [Fintype I] (E) :
    ∃ A : (n : ℕ) → Set (I → (s n).chain.ι),
    (w.l.word I).Arr (w.l.word I) (fun n => (((s n).fil.power I).stack.selector (A n)).arr)
      ((L.power I).proj E)

end

class GradeStepTheorem : Prop where
  exists_label [UPTheory] {u : Ultrafilter ℕ}
      {C D : Sheet}
      [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Length] [D.Complete] [D.ProductLength]
      [C.Linear KB] [D.Linear KB] [D.Linear ℂ]
      {F : (UP u (fun _ => C)).Map D} [F.Total] [F.PP] [F.Sym]
      [F.IsEquiv] [F.LengthPreserving]
      {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β}
      {w : Step F β} :
    (u : Filter ℕ) ≤ Filter.atTop → Sample.ValidSeq u S s → w.Valid s →
    ∃ L, GradeStep S s w L

end OAI.NumberTheory.BSD.RADCOM.C11
