module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.EP
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex
import OAI.NumberTheory.Langlands.UFrame.BlendWindow

/-! # Washing along reindexing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Filter Topology Low

variable [Wires.ExtensionKit.{0,0}]

open Display

variable [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {P : Pod B D}

omit [B.Central] [Wires.ExtensionKit] [Blend] in
lemma separate (U : UFrame I) {m n} (h : Disjoint (B.S.act m ⊤) (B.S.act n ⊤)) :
    Disjoint ((U.brew fun _ => B).S.act (U.bmove _ (fun _ => m)) ⊤)
      ((U.brew fun _ => B).S.act (U.bmove _ (fun _ => n)) ⊤) :=
  (U.cls_disjoint (fun _ => B.S.act m ⊤) (fun _ => B.S.act n ⊤)).mpr (Eventually.of_forall fun _ => h)

lemma clear_ambient {Dpy : Rig S a U} (h : Dpy.Holds P) : Dpy.ambient.Clear := by
  obtain ⟨m,n,p⟩ := B.S.split
  exact Cloud.Emb.clear_of_twins h.ambient_central (separate U p) (separate U (separate a.g p))
    (h.ambient_move _) (h.ambient_move _)

variable {W : UFrame J} {L : Slide S a}

lemma clear_brook (r : W.Reindex U) :
    (r.brook (fun _ => B)).Clear := by
  obtain ⟨m,n,p⟩ := B.S.split
  exact Cloud.Emb.clear_of_twins (r.brook_central _) (separate U p) (separate W p)
    (r.brook_move _ _) (r.brook_move _ _)

variable [U.CI] [W.CI]

lemma clear_incl (h : L.Valid P) (r : W.Reindex U) : (L.incl r).Clear := by
  obtain ⟨m,n,p⟩ := B.S.split
  exact Cloud.Emb.clear_of_twins (h.incl_central r) (separate U p) (separate W p)
    (h.incl_move r _) (h.incl_move r _)

namespace Theater

variable {R : Stage B} (T : Theater L R) (h : L.Valid P) (r : W.Reindex U)

/-- Tunnel for reindexing at actor. -/
def incl (h : L.Valid P) (r : W.Reindex U) :
    Door.Tunnel (T.scene U).act.door (T.scene W).act.door :=
  ⟨_,clear_incl h r⟩

/-- Tunnel for reindexing at endpoint. -/
def brook (r : W.Reindex U) : Door.Tunnel (T.scene U).ends.door (T.scene W).ends.door :=
  ⟨_,clear_brook r⟩

variable {d : ℝ} (hd : 0 < d) {X : (U.Spool fun _ => B)}

lemma incl_stitch (p : Raw R (fun i : I × D.Pt => passT B U i.1) d X)
    (hp : (T.scene U).act.door.On hd ((T.scene U).double.stitch p)) :
    (T.incl h r).wash hd ((T.scene U).double.stitch p) =
      (T.scene W).double.stitch (fun i => p (r i.1,i.2)) := by
  obtain ⟨q,hq⟩ := hp
  have ha := ((T.scene U).double_pair hd p q).mp hq
  refine (((T.incl h r).pair hq).eq
    (((T.scene W).double_pair hd _ ((L.incl r).sub q)).mpr ?_)).mp rfl
  rw [(h.reindex r).ambient,ha,r.brook_bsub]
  rfl

lemma brook_stitch (p : Raw R (passT B U) d X) :
    (T.brook r).wash hd ((T.scene U).single.stitch p) =
      (T.scene W).single.stitch (fun j => p (r j)) :=
  (((T.brook r).pair ((T.scene U).single_pair hd p)).eq ((T.scene W).single_pair hd _)).mp
    (r.brook_bsub ..)

lemma ep_incl (z : a.Ends I) (u : (T.scene U).act.Cut d X)
    (hu : (T.scene U).act.door.On hd u) :
    ((T.scene W).ep (h.holds W) (fun j => z (r j))).wash hd ((T.incl h r).wash hd u) =
      (T.brook r).wash hd (((T.scene U).ep (h.holds U) z).wash hd u) := by
  obtain ⟨p,hp⟩ := hu
  exact ((((T.scene W).ep (h.holds W) _).pair ((T.incl h r).pair hp)).eq
    ((T.brook r).pair (((T.scene U).ep (h.holds U) z).pair hp))).mp ((h.reindex r).ep z p)

end Theater
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
