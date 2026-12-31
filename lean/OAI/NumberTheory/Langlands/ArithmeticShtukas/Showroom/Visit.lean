module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight
public import OAI.NumberTheory.Langlands.ShowroomMinus
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex

/-! # Visiting an endpoint with or without reindexing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low Display

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
  {R : Stage B}

namespace Scene.Back

variable {A : Rig S a U} {T : Scene A R} (k : T.Back)

def shuttle (g : R.Full) : Shuttle k.raw.minus U where
  ends := k.ends.minus
  frame := k.single.minus
  full := k.raw.full g
  pair {d} hd {X u p} h :=
    k.single_pair hd (X := X.unop) u (fun i => Sb.unop (p i)) (fun i => by
      erw [Sb.op_unop]; exact h i)

def visit (g : R.Full) (h : A.Holds P) (z : a.Ends I) :
    Sight k.act.minus k.raw.minus (.id U) where
  toShuttle := k.shuttle g
  wash := k.ep h z

lemma ep_static (h : A.Holds P) (z : a.Ends I) {X Y} (f : (loft B U).W.Mat X Y) (d) :
    (k.ep h z).s.Rel d (A.actor.op.W.coeff ((k.static h).e.mat f) d)
      ((loft B U).W.coeff f d) :=
  (h.ep_static z ((house B U).W.munop f) d).op (h.ep_scalar z)

end Scene.Back

namespace Theater.Back

variable [U.CI] [W.CI] {T : Theater L R} (k : T.Back)
  (h : L.Valid P) (r : W.Reindex U) (z : a.Ends J)

def sight (h : L.Valid P) (r : W.Reindex U) (z : a.Ends J) :
    Sight (k.scene U).act.minus k.raw.minus r where
  toShuttle := (k.scene W).shuttle T.bright.full
  wash := k.train h r z

variable {X Y : (L.rig U).actor.op.N} {d : ℝ}

lemma train_sp (p : Sb ((L.rig U).actor.op.W.eval d X)) :
    (k.train h r z).s.sp p =
      ((k.scene W).ep (h.holds W) z).s.sp ((k.incl h r).e.sub p) := by
  change ((L.rig U).actor.N.op) at X
  change Sb ((L.rig U).actor.W.eval d X.unop).op at p
  change (((L.rig W).ep z).sp ((L.incl r).sub p.unop)).op =
    (((L.rig W).ep z).sp (Sb.unop ((L.incl r).op.sub (d := d) (X := X) p))).op
  erw [← p.op_unop, (L.incl r).op_sub_op, Sb.unop_op, Sb.unop_op]
  rfl

lemma train_wash {hd : 0 < d} {u : (k.scene U).act.minus.Cut d X}
    (hu : (k.scene U).act.minus.door.On hd u) :
    (k.train h r z).wash hd u =
      ((k.scene W).ep (h.holds W) z).wash hd ((k.incl h r).wash hd u) :=
  (((k.train h r z).pair hu.pair).eq
    (((k.scene W).ep (h.holds W) z).pair ((k.incl h r).pair hu.pair))).mp (k.train_sp h r z _)

lemma train_rel (f : (L.rig U).actor.op.W.Mat X Y) (g) :
    (k.train h r z).s.Rel d ((L.rig U).actor.op.W.coeff f d) g ↔
      ((k.scene W).ep (h.holds W) z).s.Rel d
        ((L.rig W).actor.op.W.coeff ((k.incl h r).e.mat f) d) g := by
  erw [← (k.incl h r).e.arr_coeff, ← ((k.incl h r).e.rel_arr _).then_iff]
  unfold Cloud.Spree.Rel
  rw [k.train_sp]
  rfl

omit [Serre.Available] [Brew] [Blend] in
private lemma extWash {A B : Cloud} [A.Central] [B.Central]
    {S : Stage A} {R : Stage B} {F : TFun A.N B.N}
    {x y : Door.Wash S.door R.door F}
    (h : ∀ {d X} (p : Sb (A.W.eval d X)), x.s.sp p = y.s.sp p) : x = y := by
  rcases x with ⟨⟨s,_,a,_⟩,hs,_⟩
  rcases y with ⟨⟨t,_,b,_⟩,ht,_⟩
  obtain rfl : s = t := hs.trans ht.symm
  obtain rfl : @a = @b := by funext d X p; exact h p
  rfl

lemma train_id (z : a.Ends I) :
    k.train h (.id U) z = (k.scene U).ep (h.holds U) z := by
  have e {X Y} (f : (L.rig U).actor.op.W.Mat X Y) :
      (k.incl h (.id U)).e.mat f = f :=
    congrArg (L.rig U).actor.W.mop (h.incl_id ((L.rig U).actor.W.munop f))
  refine extWash (fun {d X} p => ?_)
  obtain ⟨Y,f,rfl⟩ := (L.rig U).actor.op.W.X_range_surj p
  erw [k.train_sp, Cloud.Emb.sub_range, Cloud.Emb.arr_coeff,e]
  rfl

lemma sight_id (z : a.Ends I) :
    k.sight h (.id U) z = (k.scene U).visit T.bright.full (h.holds U) z :=
  congrArg (Sight.mk _) (k.train_id h z)

end Theater.Back
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
