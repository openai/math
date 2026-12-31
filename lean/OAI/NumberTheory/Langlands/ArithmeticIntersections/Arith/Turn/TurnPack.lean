module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ESquare.ESquareBack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.Swing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ResolveLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Packing actual returns via coherent comparison
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace Turn

open scoped Swing
variable {R S R' S' : Arith}


open Stalks Filter

variable {I : Type} {l : Filter I} {κ : Cardinal.{0}}

section

variable {A B : Ac.{0}} [Tensor A] [Tensor B]
  {m : TFun A B} {n : I → TFun B A}
  (e : TI (m ⋙ₜ point n) (constant l A))

theorem ferryNatural {X Y} (f : Mor X Y) :
    ∀ᶠ i in l, (n i).map (m.map f) ≫ₐ Unback.back e Y i = Unback.back e X i ≫ₐ f :=
  Rep.eq ((represents _).seq (shows _))
    ((shows _).seq (represents fun _ => f)) (e.natural f)

theorem ferryMul (X Y) :
    ∀ᶠ i in l, ((n i).mul _ _).hom ≫ₐ
      (n i).map (m.mul X Y).hom ≫ₐ Unback.back e _ i =
        Unback.back e X i ⊗ₐ Unback.back e Y i := by
  let t : TFun B (Fixed l A) := point n
  have h : Rep (t.mul (m X) (m Y)).hom (fun i => ((n i).mul ..).hom) := rfl
  refine Rep.eq (h.seq ((represents _).seq (shows _)))
    ((shows _).tensor (shows _)) ?_
  erw [← Mor.seq_assoc]
  exact (e.mul X Y).trans (Mor.seq_aid _)

theorem ferryUnit :
    ∀ᶠ i in l, (n i).unit.hom ≫ₐ (n i).map m.unit.hom ≫ₐ Unback.back e _ i = aid _ := by
  let t : TFun B (Fixed l A) := point n
  have h : Rep t.unit.hom (fun i => (n i).unit.hom) := rfl
  refine Rep.eq (h.seq ((represents _).seq (shows _))) (idRep _) ?_
  erw [← Mor.seq_assoc]
  exact e.unit

end

variable {n : I → Map S R}

@[instance_reducible]
private def square (l : Filter I) (hn : ∀ i, (n i).Strong) : ESquare l S R where
  c := point fun i => (n i).cT
  g := point fun i => (n i).gT
  fiber := {
    app X := iso fun i => (n i).fiber.app X
    natural f := G.all fun i => (n i).fiber.natural f
    mul X Y := G.all fun i => (n i).fiberTI.mul X Y
    unit := G.all fun i => (n i).fiberTI.unit
  }
  exactC := exact_point fun i => (n i).exactC
  exactG := exact_point fun i => (n i).exactG
  rank P := .of_forall fun i => (n i).rank_eq P
  deg X := .of_forall fun i => (n i).deg_eq X
  bundle X _ := .of_forall fun i => (n i).isBundle (X := X)
  tilt A x := .of_forall fun i _ =>
    (((n i).bundle A).tiltSup_iso (Bundle.of ((n i).c A.obj)) (.refl _) [] x).trans
      (hn i A [] x)

theorem pack [l.NeBot] [CountableInterFilter l] [CardinalInterFilter l κ]
    [IsDense R] [Trimmed R] (m : Map R S) (hn : ∀ i, (n i).Strong)
    (h : R.objT ⋙ₜ point (fun i => (m.seq (n i)).cT) ≋ₜ R.objT ⋙ₜ constant l R.C) :
    Nonempty (ReturnFilter m κ) := by
  let q := square l hn
  have hx : (m.cT ⋙ₜ q.c).Exact := m.exactC.seq q.exactC
  have hc : (constant l R.C).Exact := exact_point fun _ => by intro _ _ _ _ _ h; exact h
  obtain ⟨e⟩ := h
  obtain ⟨j,_⟩ := R.resolves_obj.lift_ti hx.rightExact hc.rightExact e
  obtain ⟨k,hk⟩ := q.backTI j
  let r (i : I) : Return m := {
    toMap := n i
    strong := hn i
    backC X := Unback.back j X i
    backG X := Unback.back k X i
  }
  refine ⟨{
    l := l.map r
    neBot := inferInstance
    inter := inferInstance
    isoC X := Unback.iso j X
    isoG X := Unback.iso k X
    naturalC f := ferryNatural j f
    naturalG f := ferryNatural k f
    mulC X Y := ferryMul j X Y
    mulG X Y := ferryMul k X Y
    unitC := ferryUnit j
    unitG := ferryUnit k
    fiber X := ?_
  }⟩
  rw [eventually_map]
  have u : Rep (q.fiber.app (m.c X)).hom (fun i => ((n i).fiber.app (m.c X)).hom) := rfl
  have v : Rep (q.g.map (m.fiber.app X).hom) (fun i => (n i).g.map _) := rfl
  exact Rep.eq (u.seq (v.seq (shows _))) ((shows _).map fun _ => R.ηT) (hk X)

end Turn

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
