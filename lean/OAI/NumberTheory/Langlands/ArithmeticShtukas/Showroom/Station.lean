module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Visit
public import OAI.NumberTheory.Langlands.Cloud.Emb.Clear.CenterEmb
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex

/-! # Holding still across all endpoints -/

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

variable {A : Rig S a U} {T : Scene A R} (k : T.Back) (h : A.Holds P)
  {X Y : A.actor.op.N}

def seat (k : T.Back) (h : A.Holds P) {X Y : A.actor.op.N} (f : FloorMid B U X Y) :
    Mid A.actor.op X Y :=
  (k.static h).clear.centerTF.map (send B U X Y f)

lemma seat_wire (u : Mor X Y) :
    k.seat h (fun i => B.op.intoCenter.F.map ((room B U i).map u)) =
      A.actor.op.intoCenter.F.map u := by
  unfold seat
  erw [send_wire]
  exact (k.static h).clear.wire_centerTF _

lemma seat_aid (X : A.actor.op.N) :
    k.seat h (X := X) (Y := X) (fun _ => aid _) = aid _ := by
  rw [← A.actor.op.intoCenter.F.map_aid,← k.seat_wire]
  exact congrArg (k.seat h) (funext fun i => (B.op.intoCenter.F.map_aid _).symm)

lemma seat_seq {Z : A.actor.op.N} (f : FloorMid B U X Y) (g : FloorMid B U Y Z) :
    k.seat h (X := X) (Y := Z) (fun i => f i ≫ₐ g i) = k.seat h f ≫ₐ k.seat h g := by
  unfold seat
  rw [send_seq B U X Y Z f g]
  exact AF.map_seq ..

abbrev FloorIso (B : Cloud) [B.Central] (U : UFrame I) (X Y) :=
  ∀ i, IsoA (B.op.intoCenter.F (room B U i X)) (B.op.intoCenter.F (room B U i Y))

def seatIso (k : T.Back) (h : A.Holds P) {X Y : A.actor.op.N} (f : FloorIso B U X Y) :
    IsoA (A.actor.op.intoCenter.F X) (A.actor.op.intoCenter.F Y) where
  hom := k.seat h fun i => (f i).hom
  inv := k.seat h fun i => (f i).inv
  hom_inv := by
    rw [← seat_seq,← k.seat_aid]
    exact congrArg _ (funext fun i => (f i).hom_inv)
  inv_hom := by
    rw [← seat_seq,← k.seat_aid]
    exact congrArg _ (funext fun i => (f i).inv_hom)

def seated (k : T.Back) (h : A.Holds P) {d} (hd : 0 < d) {X : A.actor.op.N}
    (p : Raw k.raw.minus (room B U) d X) : k.act.minus.Cut d X :=
  (k.static h).wash hd (k.single.minus.stitch p)

end Scene.Back

namespace Theater.Back

variable [U.CI] [W.CI] {T : Theater L R} (k : T.Back)
  (h : L.Valid P) (r : W.Reindex U) (z : a.Ends J)

variable {X Y : (L.rig U).actor.op.N}

lemma train_static (f : (loft B U).W.Mat X Y) (d) :
    (k.train h r z).s.Rel d
      ((L.rig U).actor.op.W.coeff (((k.scene U).static (h.holds U)).e.mat f) d)
      ((loft B W).W.coeff ((k.brook r).e.mat f) d) := by
  have e : (k.incl h r).e.mat (((k.scene U).static (h.holds U)).e.mat f) =
      ((k.scene W).static (h.holds W)).e.mat ((k.brook r).e.mat f) :=
    congrArg (L.rig W).actor.W.mop (h.static_mat r ((house B U).W.munop f))
  erw [k.train_rel,e]
  exact (k.scene W).ep_static (h.holds W) z _ _

lemma match_static (f : FloorMat B U X Y) (d) :
    (k.sight h r z).MatchesMat d
      (((k.scene U).static (h.holds U)).e.mat (sendMat B U X Y f)) (fun j => f (r j)) := by
  have e : (k.brook r).e.mat (sendMat B U X Y f) =
      sendMat B W (route B r X) (route B r Y) (fun j => f (r j)) :=
    congrArg (house B W).W.mop
      (r.brook_bmat (fun _ => B) Y.unop X.unop fun i => B.W.munop (f i))
  have t := k.train_static h r z (sendMat B U X Y f) d
  rw [e] at t
  exact t

lemma match_seat (f : FloorMid B U X Y) (d) :
    (k.sight h r z).MatchesArrow d
      ((k.scene U).seat (h.holds U) f) (fun j => f (r j)) :=
  k.match_static h r z (fun i => midMat (f i)) d

lemma match_seated {d} (hd : 0 < d) (p : Raw k.raw.minus (room B U) d X) :
    (k.sight h r z).Matches hd ((k.scene U).seated (h.holds U) hd p) (fun j => p (r j)) where
  on := ((k.scene U).static (h.holds U)).soap.on
    ((k.scene U).ends.full (T.scene U).full_ends hd _)
  eq := by
    let q : Raw R (passT B U) d X.unop := fun i => Sb.unop (p i)
    have e : p = fun i => (q i).op := funext fun i => (Sb.op_unop _).symm
    change (k.train h r z).wash hd ((k.scene U).seated _ _ _) =
      (k.scene W).single.minus.stitch (X := route B r X) (fun j => p (r j))
    have hu := ((T.scene U).static (h.holds U)).soap.on ((T.scene U).full_ends hd
      ((T.scene U).single.stitch q))
    erw [e, Scene.Back.seated, (k.scene U).single.stitch q, (k.scene U).static_op,
      k.train_op h r z hu, T.train_static, T.brook_stitch]
    exact ((k.scene W).single.stitch (X := (L.incl r).F X.unop) (fun j => q (r j))).symm

end Theater.Back
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
