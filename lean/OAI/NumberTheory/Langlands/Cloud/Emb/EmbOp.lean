module

public import OAI.NumberTheory.Langlands.Cloud.Emb.EmbExtension
public import OAI.NumberTheory.Langlands.ThroughOp

/-!
Opposite embedding.
Same-width window arrows are compatible without scalar hypotheses on the embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

open Wires
namespace Emb

variable {A B : Cloud} [A.Central] [B.Central] [Abel A.C.op] [Abel B.C.op]
variable (e : A.Emb B)

private lemma flipSquare {C : Ac} {X Y X' Y' : C} (e : IsoA X X') (g : IsoA Y Y')
    {f : Mor X Y} {f' : Mor X' Y'} (h : f ≫ₐ g.hom = e.hom ≫ₐ f') :
    e.inv ≫ₐ f = f' ≫ₐ g.inv := by
  calc
    _ = (e.inv ≫ₐ f ≫ₐ g.hom) ≫ₐ g.inv := by simp
    _ = _ := by rw [h, ← Mor.seq_assoc, e.inv_hom, Mor.aid_seq]

private lemma munop_wr {X Y : A.N.op} (f : A.op.W.Mat X Y) (Z : A.N.op) :
    A.W.munop (A.op.R.active.wr f Z) = A.R.active.wr (A.W.munop f) Z.unop :=
  congrArg Mor.unop (A.R.outOp_wr f Z)

private lemma munop_move {X Y : A.N.op} (f : A.op.W.Mat X Y) (m : A.S.Move) :
    A.W.munop (A.op.R.stored.move m f) = A.R.stored.move m (A.W.munop f) :=
  congrArg Mor.unop (A.R.outOp_move f m)

private lemma munop_inj {X Y : A.N.op} {f g : A.op.W.Mat X Y}
    (h : A.W.munop f = A.W.munop g) : f = g :=
  congrArg A.W.mop h

def op : A.op.Emb B.op where
  F := e.F.op
  mat f := B.W.mop (e.mat (A.W.munop f))
  mat_wire f := congrArg B.W.mop (e.mat_wire (Mor.unop f))
  mat_seq f g := congrArg B.W.mop (e.mat_seq (A.W.munop g) (A.W.munop f))
  mat_add f g := congrArg B.W.mop (e.mat_add (A.W.munop f) (A.W.munop g))
  mat_rk f d := by
    change (len B.C.op).rk (B.W.coeff (e.mat (A.W.munop f)) d).op =
           (len A.C.op).rk (A.W.coeff (A.W.munop f) d).op
    rw [len_rk_op, len_rk_op, mat_rk]
  wr_square {X Y} f Z := by
    apply munop_inj (A := B)
    change A.N.op at X Y Z
    let i := fun x : A.N.op => B.W.wire.iso (e.F.mul x.unop Z.unop)
    change (i Y).inv ≫ₐ B.W.munop (B.op.R.active.wr (B.W.mop (e.mat (A.W.munop f))) _) =
      e.mat (A.W.munop (A.op.R.active.wr f Z)) ≫ₐ (i X).inv
    erw [munop_wr, munop_wr]
    exact flipSquare (i Y) (i X) (e.wr_square (A.W.munop f) Z.unop)

lemma op_F : e.op.F = e.F.op := rfl

variable {X Y : A.N}

lemma op_mat_mop (f : A.W.Mat X Y) :
    e.op.mat (X := Y.op) (Y := X.op) (A.W.mop f) = B.W.mop (e.mat f) := rfl

lemma Central.op {e : A.Emb B} (h : e.Central) : e.op.Central := by
  intro r X
  change A.N.op at X
  exact congrArg B.W.mop (h r X.unop)

lemma Move.op {e : A.Emb B} {a b} (h : e.Move a b) : e.op.Move a b := by
  intro X Y f
  apply munop_inj (A := B)
  erw [munop_move]
  change e.mat (A.W.munop (A.op.R.stored.move a f)) = _
  erw [munop_move]
  exact h _

lemma Carries.op {e : A.Emb B} {r s} (h : e.Carries r s) : e.op.Carries r s := by
  obtain ⟨m,n,u,v,h,k,l,t⟩ := h
  exact ⟨m,n,u,v,h,k,l.op,t.op⟩

variable [ExtensionKit.{0,0}] {d : ℝ}

lemma op_arr_op (f : Mor (A.W.eval d X) (A.W.eval d Y)) :
    e.op.arr (d := d) (c := d) (X := Y.op) (Y := X.op) f.op = (e.arr f).op := by
  obtain ⟨f,rfl⟩ := A.W.X_coeff_surj f
  rw [arr_coeff]
  exact e.op.arr_coeff d (X := Y.op) (Y := X.op) (A.W.mop f)

lemma op_sub_op (p : Sb (A.W.eval d X)) :
    e.op.sub (d := d) (X := X.op) p.op = (e.sub p).op := by
  obtain ⟨Y,f,rfl⟩ := A.W.X_range_surj p
  erw [Sb.op_range, sub_range, Sb.op_range, ← op_arr_op]
  exact e.op.sub_ker _

end Emb
end OAI.NumberTheory.Langlands.Cloud
