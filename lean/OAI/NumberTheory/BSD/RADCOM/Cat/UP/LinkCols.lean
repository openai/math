module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkStack
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols

/-!
# Columns and rows on ultraproduct links
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}

def cols (l : F.UPLink) (J : Type*) [Finite J] : F.UPLink := sum (fun _ : J => l)

variable (J K : Type*) [Finite J] [Finite K]

@[simp, wt] theorem src_cols (l : F.UPLink) :
    (l.cols J).src = fun i => (l.src i).cols J := rfl

@[simp, wt] theorem tgt_cols (l : F.UPLink) : (l.cols J).tgt = l.tgt.cols J := rfl

theorem stacked_cols (l : F.UPLink) :
    Stacked (fun _ => l) (fun i => (l.src i).colsStack J) (l.tgt.colsStack J) (l.cols J) :=
  stacked_sum _

theorem Arr.colsMap (h : l.Arr m f a) :
    (l.cols J).Arr (m.cols J)
      (fun i => (l.src i).colsMap (m.src i) J (f i)) (l.tgt.colsMap m.tgt J a) :=
  (stacked_cols J l).diag (stacked_cols J m) (fun _ => h)

theorem Arr.cols (h : l.Arr m f a) :
    (l.cols J).Arr (m.cols J) (fun i => (f i).cols J) (a.cols J) := by
  rw [Sheet.Arr.cols, h.src, h.tgt]
  exact (h.colsMap J).congr (h.host.mono fun i hi => by rw [Sheet.Arr.cols, hi.src, hi.tgt])

variable [∀ i, (C i).Reg]

section
variable {J K} {k : Type*} [Field k] [∀ i, (C i).Linear k] [D.Linear k] [F.Linear k]

theorem Arr.mtrx (l : F.UPLink) (M : Matrix J K k) :
    (l.cols K).Arr (l.cols J) (fun i => (l.src i).mtrx M) (l.tgt.mtrx M) :=
  (stacked_cols K l).mat (stacked_cols J l) (fun _ _ => Arr.sca l _)

theorem Arr.row (l : F.UPLink) (c : J → k) :
    (l.cols J).Arr l (fun i => (l.src i).row c) (l.tgt.row c) :=
  (stacked_cols J l).desc (fun _ => Arr.sca l _)

theorem Arr.col (l : F.UPLink) (c : J → k) :
    l.Arr (l.cols J) (fun i => (l.src i).col c) (l.tgt.col c) :=
  (stacked_cols J l).lift (fun _ => Arr.sca l _)

end

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [D.Tensor] [F.Sym]

theorem Arr.tensorJoin (l m : F.UPLink) :
    (l.cols J * m.cols K).Arr ((l * m).cols (J × K))
      (fun i => (l.src i).tensorJoin (m.src i) J K) (l.tgt.tensorJoin m.tgt J K) :=
  (stacked_cols (J × K) (l * m)).lift fun x =>
    ((stacked_cols J l).pr x.1).mul ((stacked_cols K m).pr x.2)

theorem Arr.tensorJoinRight (l m : F.UPLink) :
    (l.cols J * m).Arr ((l * m).cols J)
      (fun i => (l.src i).tensorJoinRight (m.src i) J) (l.tgt.tensorJoinRight m.tgt J) :=
  (stacked_cols J (l * m)).lift fun j => ((stacked_cols J l).pr j).mul (Arr.id m)

theorem Arr.tensorJoinLeft (l m : F.UPLink) :
    (l * m.cols J).Arr ((l * m).cols J)
      (fun i => (l.src i).tensorJoinLeft (m.src i) J) (l.tgt.tensorJoinLeft m.tgt J) :=
  (stacked_cols J (l * m)).lift fun j => (Arr.id l).mul ((stacked_cols J m).pr j)

variable {J K}

theorem Cut.rowsTensor [D.Rectangle] [F.PP] [F.Rect]
    (h : (l.cols J).Cut A u) (e : (m.cols K).Cut B v) :
    ((l * m).cols (J × K)).Cut (fun i => (l.src i).rowsTensor (m.src i) J K (A i) (B i))
      (l.tgt.rowsTensor m.tgt J K u v) :=
  (Arr.tensorJoin J K l m).map (h.mul e)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
