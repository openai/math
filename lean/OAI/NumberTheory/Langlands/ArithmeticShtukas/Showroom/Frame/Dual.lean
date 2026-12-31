module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Back
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Compose
public import OAI.NumberTheory.Langlands.Low.Brew
import OAI.NumberTheory.Langlands.Low.BrewFlip

/-! # Frame with both rectangles -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame

open scoped Ac WindowOp
open Low

variable [Wires.ExtensionKit.{0,0}] {A B D : Cloud} [A.Central] [B.Central] [D.Central]
  {R : Stage A} {S : Stage B} {T : Stage D}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {f : I → TFun A.N B.N} {g : J → TFun B.N D.N}

@[expose] def Dual (F : Frame R S U f) : Prop :=
  ∀ {d X Y} (p : Raw S f d X) (q : Raw S f d Y),
    F.stitch (fun i => ((eval S.F d).map ((f i).mul X Y).hom).push
      (dualBox S.F (p i) (q i))) = dualBox R.F (F.stitch p) (F.stitch q)

variable {F : Frame R S U f} {G : Frame S T V g}

lemma Dual.seq (hf : F.Dual) (hg : G.Dual) : (F.seq G).Dual := by
  intro d X Y p q
  change F.stitch _ = dualBox _ (F.stitch _) (F.stitch _)
  rw [← hf]
  refine congrArg F.stitch (funext fun i => ?_)
  rw [← hg, ← G.push]
  refine congrArg G.stitch (funext fun j => ?_)
  rw [← Mor.seq_push, ← AF.map_seq]
  rfl

lemma Dual.restrict {e : A.Emb B} (hg : G.Dual) (he : e.Clear) :
    (G.restrict he).Dual := by
  intro d X Y p q
  change G.stitch _ = dualBox (e.F.seq S.F) (G.stitch p) (G.stitch q)
  let w := (eval S.F d).iso (e.F.mul X Y)
  have t : dualBox (e.F.seq S.F) (G.stitch p) (G.stitch q) =
      w.hom.push (dualBox S.F (G.stitch p) (G.stitch q)) := by
    rw [dualBox,dualBox,w.push_eq_pull,← Mor.ker_seq,← Mor.seq_assoc w.inv]
    rfl
  rw [t, ← hg]
  refine Eq.trans ?_ (G.push (e.F.mul X Y).hom _)
  refine congrArg G.stitch (funext fun j => ?_)
  rw [← Mor.seq_push, ← AF.map_seq]
  rfl

variable (F) (r : R.Back) (s : S.Back) {d : ℝ}

private lemma unop_rect (hd : 0 < d) {X Y : A.N.op}
    (p : r.minus.Cut d X) (q : r.minus.Cut d Y) :
    Sb.unop ((gadget r.minus.F hd).rectangle p q) =
      dualBox R.F (X := X.unop) (Y := Y.unop) (Sb.unop p) (Sb.unop q) := by
  have h := congrArg Sb.unop (Low.flip_box R.F (X := X.unop) (Y := Y.unop)
    (Sb.unop p) (Sb.unop q))
  erw [Sb.op_unop,Sb.op_unop,Sb.unop_op] at h
  exact h

private noncomputable abbrev undo {X : A.N.op} (p : Raw s.minus (fun i => (f i).op) d X) :
    Raw S f d X.unop := fun i => Sb.unop (p i)

private lemma len_op {X : A.N.op} (p : Raw s.minus (fun i => (f i).op) d X) :
    Filter.Tendsto (fun i => (len s.minus.C).sb (p i)) U.f
      (nhds ((len r.minus.C).sb (F.stitch (undo s p)).op)) := by
  erw [len_sb_op]
  have t := F.length (⊤ : Raw S f d X.unop)
  rw [F.top,Length.sb_top] at t
  refine (t.sub (F.length _)).congr (fun i => ?_)
  erw [Length.sb_top,← len_sb_op,Sb.op_unop]
  rfl

private lemma up_minus (X : A.op.N) {a b} (le : a ≤ b) :
    up (r.minus.F X) le = (down (R.F (X : A.N.op).unop) le).op :=
  up_onOp ..

private noncomputable def opp (h : F.Dual) :
    Frame r.minus s.minus U (fun i => (f i).op) where
  stitch p := (F.stitch (undo s p)).op
  onto {d X} u := by
    obtain ⟨p,k⟩ := F.onto (X := (X : A.N.op).unop) (Sb.unop u)
    exact ⟨fun i => (p i).op,
      (congrArg Sb.op ((congrArg F.stitch (funext fun i => Sb.unop_op (p i))).trans k)).trans
        (Sb.op_unop u)⟩
  length := F.len_op r s
  top d X := by
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.bot d (X : A.N.op).unop))) (Sb.op_bot _)
    exact congrArg F.stitch (funext fun _ => Sb.unop_top _)
  bot d X := by
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.top d (X : A.N.op).unop))) (Sb.op_top _)
    exact congrArg F.stitch (funext fun _ => Sb.unop_bot _)
  sup p q := by
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.inf (undo s p) (undo s q)))) (Sb.op_inf ..)
    exact congrArg F.stitch (funext fun _ => Sb.unop_sup ..)
  inf p q := by
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.sup (undo s p) (undo s q)))) (Sb.op_sup ..)
    exact congrArg F.stitch (funext fun _ => Sb.unop_inf ..)
  push g p := by
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.pull (Mor.unop g) (undo s p)))) (Sb.op_pull ..)
    exact congrArg F.stitch (funext fun _ => Sb.unop_push ..)
  pull g p := by
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.push (Mor.unop g) (undo s p)))) (Sb.op_push ..)
    exact congrArg F.stitch (funext fun _ => Sb.unop_pull ..)
  up_push le p := by
    simp only [up_minus]
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.down_pull le (undo s p)))) (Sb.op_pull ..)
    exact congrArg F.stitch (funext fun _ => Sb.unop_push ..)
  down_pull le p := by
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.up_push le (undo s p)))) (Sb.op_push ..)
    exact congrArg F.stitch (funext fun _ => Sb.unop_pull ..)
  down_push le p := by
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.up_pull le (undo s p)))) (Sb.op_pull ..)
    exact congrArg F.stitch (funext fun _ => Sb.unop_push ..)
  up_pull le p := by
    simp only [up_minus]
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (F.down_push le (undo s p)))) (Sb.op_push ..)
    exact congrArg F.stitch (funext fun _ => Sb.unop_pull ..)
  rectangle {d X Y} hd p q := by
    refine Eq.trans (congrArg Sb.op (Eq.trans ?_ (h (undo s p) (undo s q)))) ?_
    · refine congrArg F.stitch (funext fun i => ?_)
      let e := (eval S.F d).iso ((f i).mul (X : A.N.op).unop (Y : A.N.op).unop)
      exact (Sb.unop_push ..).trans ((congrArg e.inv.pull (unop_rect s hd ..)).trans (e.push_eq_pull _).symm)
    · exact (Low.flip_box R.F ..).symm

lemma Dual.back (h : F.Dual) : F.Back r s :=
  ⟨F.opp r s h, fun p => congrArg Sb.op (congrArg F.stitch (funext fun i => Sb.unop_op (p i)))⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame
