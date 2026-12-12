import OAI.CategoryTheory.BigradedDG.Bar

/-!
Distribute tensor sums over totalized complexes. Moving a length shift past the first tensor factor
introduces a Koszul sign.
-/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section
section
namespace Distributivity

variable {ι : Type} {X Y X' Y' : ι → Cochain}
namespace TensorSumMap
variable (f : (i : ι) → Hom (X i) (X' i)) (g : (i : ι) → Hom (Y i) (Y' i))

def map : Hom (tensorSum X Y) (tensorSum X' Y') := TensorSum.map id X Y X' Y' f g

lemma map_pair (i x y) :
    map f g ((TensorSum.wrap X Y i).e x y) = (TensorSum.wrap X' Y' i).e (f i x) (g i y) :=
 TensorSum.map_wrap id X Y X' Y' f g ..

end TensorSumMap

namespace Totalization
variable (A : ι → DoubleComplex) (B : ι→ Cochain)

namespace Fst

abbrev family (n : ℕ) (i : ι) := (A i).lv n

abbrev lv (n : ℕ) := tensorSum (family A n) B

def next (n : ℕ) : Hom (lv A B (n+1)) (lv A B n) :=
  TensorSumMap.map (fun i => (A i).bd n) (fun i => (B i).id)

@[simp] lemma next_wrap (i n x y) :
    next A B n ((TensorSum.wrap (family A (n+1)) B i).e x y) = (TensorSum.wrap (family A n) B i).e
      ((A i).bd n x) y :=
  TensorSumMap.map_pair (fun _i => _) (fun _i => _) i x y

abbrev levelwiseTensorSum : DoubleComplex where
 lv := lv A B
 bd := next A B
 bd_bd n x := by
   induction x using TensorSum.induction with
   | zero => simp
   | add => simp [*]
   | step => rw [next_wrap,next_wrap,(A _).bd_bd]; simp

def endAct (i : ι) : DoubleComplex.EndAct (A i) (levelwiseTensorSum A B) (B i) where
 layer n := (TensorSum.wrap (family A n) B i)
 horiz n x y := (next_wrap A B i n x y).symm

def into : Hom (tensorSum (fun i => (A i).tot) B) (levelwiseTensorSum A B).tot :=
  TensorSum.cases (fun i => (endAct A B i).onTot)

@[simp] lemma into_wrap (i : ι) (n x y) :
    into A B ((TensorSum.wrap (fun i => (A i).tot) B i).e ((A i).inc n x) y) =
    (levelwiseTensorSum A B).inc n ((TensorSum.wrap (family A n) B i).e x y) :=
 (TensorSum.cases_wrap (fun i => (endAct A B i).onTot) i ((A i).inc n x) y).trans
   ((endAct A B i).onTot_inc n x y)

def outL : (levelwiseTensorSum A B).tot →ₗ[ℂ] tensorSum (fun i => (A i).tot) B :=
 (levelwiseTensorSum A B).caseL fun n => TensorSum.extendL fun i => (TensorSum.wrap
     (fun i => (A i).tot) B i).e.comp ((A i).inc n)

@[simp] lemma outL_inc (i n x y) :
    outL A B ((levelwiseTensorSum A B).inc n ((TensorSum.wrap (family A n) B i).e x y)) =
    (TensorSum.wrap (fun i => (A i).tot) B i).e ((A i).inc n x) y := by
 rw [outL, DoubleComplex.caseL_inc, TensorSum.extendL_apply]; rfl

lemma leftInverse (x) : outL A B (into A B x) = x := by
 induction x using TensorSum.induction with
 | zero => simp
 | add x y a b => simp [*]
 | step i x y=>
    induction x using (A i).induction with
    | _zero => simp
    | _add => simp only [map_add,CochainMap.map_add,LinearMap.add_apply, *]
    | _inc n x => rw [into_wrap,outL_inc]

lemma rightInverse (x) : into A B (outL A B x) = x := by
 induction x using DoubleComplex.induction with
 | _zero => simp
 | _add => simp [*]
 | _inc n x=>
    induction x using TensorSum.induction with
    | zero => simp
    | add => simp only [map_add,CochainMap.map_add, *]
    | step i x y=> rw [outL_inc,into_wrap]

def iso : Iso (tensorSum (fun i => (A i).tot) B).cx (levelwiseTensorSum A B).tot.cx :=
  InverseMaps.iso {
 f := into A B
 g := outL A B
 gf := leftInverse A B
 fg := rightInverse A B }

end Fst

namespace Snd

abbrev lv (n) := tensorSum B (Fst.family A n)

abbrev next (n : ℕ) : Hom (lv A B (n+1)) (lv A B n) :=
  TensorSumMap.map (fun i => (B i).id) (fun i => (A i).bd n)

@[simp] lemma next_wrap (i n x y) :
    next A B n ((TensorSum.wrap B (Fst.family A (n+1)) i).e x y) =
      (TensorSum.wrap B (Fst.family A n) i).e x ((A i).bd n y) :=
  TensorSumMap.map_pair (fun _i => _) (fun _i => _) i x y

abbrev levelwiseTensorSum : DoubleComplex where
 lv := lv A B
 bd := next A B
 bd_bd n x := by
   induction x using TensorSum.induction with
   | zero => simp
   | add => simp [*]
   | step => rw [next_wrap,next_wrap,(A _).bd_bd]; simp

def act (i : ι) : DoubleComplex.Act (B i) (A i) (levelwiseTensorSum A B) where
 p n := (TensorSum.wrap B (Fst.family A n) i)
 horz n x y := next_wrap A B i n x y

def into : Hom (tensorSum B (fun i => (A i).tot)) (levelwiseTensorSum A B).tot :=
 TensorSum.cases (fun i => (act A B i).total)

@[simp] lemma into_wrap {i j x} (p : x ∈ (B i).G j) n y :
    into A B ((TensorSum.wrap B (fun i => (A i).tot) i).e x ((A i).inc n y)) =
      DoubleComplex.braid j n • (levelwiseTensorSum A B).inc n
      ((TensorSum.wrap B (Fst.family A n) i).e x y) :=
 (TensorSum.cases_wrap _ _ _ _).trans ((act A B i).use_total p n y)

open DoubleComplex

def outPart (i n) : B i →ₗ[ℂ] (A i).lv n →ₗ[ℂ] tensorSum B (fun i => (A i).tot) :=
 (B i).cx.sumMaps (fun j => braid j n • ((TensorSum.wrap B (fun i => (A i).tot) i).e.flip.comp
       ((A i).inc n)).flip)

lemma outPart_wrap {i j x} (p : x ∈ (B i).G j) n y :
    outPart A B i n x y = braid j n • (TensorSum.wrap B (fun i => (A i).tot) i).e x
      ((A i).inc n y) := by
 rw [outPart, (B i).cx.sumMaps_apply p]; rfl

def outL : (levelwiseTensorSum A B).tot →ₗ[ℂ] tensorSum B (fun i => (A i).tot) :=
 (levelwiseTensorSum A B).caseL fun n => TensorSum.extendL fun i => outPart A B i n

@[simp] lemma outL_inc {i j x} (p : x ∈ (B i).G j) n y :
    outL A B ((levelwiseTensorSum A B).inc n ((TensorSum.wrap B (Fst.family A n) i).e x y)) =
      braid j n • (TensorSum.wrap B (fun i => (A i).tot) i).e x ((A i).inc n y) := by
 rw [outL, DoubleComplex.caseL_inc, TensorSum.extendL_apply, outPart_wrap A B p]

lemma leftInverse (x) : outL A B (into A B x) = x := by
 induction x using TensorSum.induction with
 | zero => simp
 | add => simp [*]
 | step i x y=>
    induction y using (A i).induction with
    | _zero => simp
    | _add => simp only [map_add,CochainMap.map_add, *]
    | _inc n y =>
       induction x using (B i).cx.toGrading.induction with
       | A => simp only [map_add,CochainMap.map_add,LinearMap.add_apply, *]
       | H j x hx=> rw [into_wrap _ _ hx,map_smul,outL_inc _ _ hx,smul_smul,braid_sq,one_smul]

lemma rightInverse (x) : into A B (outL A B x) = x := by
 induction x using DoubleComplex.induction with
 | _zero => simp
 | _add => simp [*]
 | _inc n x =>
    induction x using TensorSum.induction with
    | zero => simp
    | add => simp only [map_add,CochainMap.map_add, *]
    | step i x y =>
       induction x using (B i).cx.toGrading.induction with
       | A => simp only [map_add,CochainMap.map_add,LinearMap.add_apply, *]
       | H j x hx => rw [outL_inc _ _ hx,CochainMap.map_smul,into_wrap _ _ hx,smul_smul,braid_sq,one_smul]

def iso :
    Algebra.BigradedComplex.Iso (tensorSum B (fun i => (A i).tot)).cx
      (levelwiseTensorSum A B).tot.cx :=
  InverseMaps.iso {
 f := into A B
 g := outL A B
 gf := leftInverse A B
 fg := rightInverse A B }

end Snd
end Totalization
end Distributivity
end
open Distributivity.Totalization

namespace Distributivity.TensorSumMap
variable {ι : Type} {V W A B : ι→ Cochain}
variable (e : ∀ i, Iso (V i).cx (W i).cx) (h : ∀ i, Iso (A i).cx (B i).cx)

def iso : Iso (tensorSum V A).cx (tensorSum W B).cx where
 hom := map (fun i => (e i).hom) (fun i => (h i).hom)
 inv := map (fun i => (e i).inv) (fun i => (h i).inv)
 inv_hom_apply x := by
   induction x using TensorSum.induction with
   | zero => simp
   | add=> simp [*]
   | step i x y=> rw [map_pair,map_pair,(e i).inv_hom_apply,(h i).inv_hom_apply]
 hom_inv_apply x := by
   induction x using TensorSum.induction with
   | zero => simp
   | add => simp [*]
   | step i x y=> rw [map_pair,map_pair,(e i).hom_inv_apply,(h i).hom_inv_apply]

end Distributivity.TensorSumMap

end

end OAI.CategoryTheory.BigradedDG
