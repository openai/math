module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Reindex
import OAI.NumberTheory.Langlands.Propagation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Reindex

/-! # The composite wash along reindex and EP -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater

open scoped Ac
open Low Display

variable [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {P : Pod B D} {W : UFrame J} {L : Slide S a}
  [U.CI] [W.CI] {R : Stage B}
  (T : Theater L R) (h : L.Valid P) (r : W.Reindex U) (z : a.Ends J)

def train (h : L.Valid P) (r : W.Reindex U) (z : a.Ends J) :
    Door.Wash (T.scene U).act.door (T.scene W).ends.door (L.incl r).F where
  s := (L.incl r).spree.seq ((L.rig W).ep z)
  one := by rw [Cloud.Spree.seq_scale,(h.holds W).ep_scale,one_mul]; rfl
  scalar := (T.incl h r).soap.scalar.seq ((T.scene W).ep (h.holds W) z).scalar
  whisk Y := by
    intro d X p
    rw [Cloud.Spree.seq_sp,Cloud.Spree.seq_sp,Cloud.Emb.spree_sp,Cloud.Emb.spree_sp,
      (L.incl r).sub_cyl]
    have hm : ((L.incl r).F.mul X Y).hom = aid _ := rfl
    rw [hm, AF.map_aid,AF.map_aid,Mor.aid_push,Mor.aid_push,(h.holds W).ep_whisk]
    rw [IsoA.refl_hom, AF.map_aid,Mor.aid_push]

  free hp := ((T.scene W).ep (h.holds W) z).free ((T.incl h r).soap.free hp)
  cover p := by
    obtain ⟨f,hf,k⟩ := (h.holds U).generator _ _ p
    exact ⟨f, hf, (h.receives_reindex r z).covers k⟩

variable {d : ℝ} {hd : 0 < d} {X : (L.rig U).actor.N}

lemma train_wash {u : (T.scene U).act.Cut d X} (hu : (T.scene U).act.door.On hd u) :
    (T.train h r z).wash hd u =
      ((T.scene W).ep (h.holds W) z).wash hd ((T.incl h r).wash hd u) :=
  (((T.train h r z).pair hu.pair).eq
    (((T.scene W).ep (h.holds W) z).pair ((T.incl h r).pair hu.pair))).mp rfl

lemma incl_static (hd : 0 < d) (u : (T.scene U).ends.Cut d X) :
    (T.incl h r).wash hd (((T.scene U).static (h.holds U)).wash hd u) =
      ((T.scene W).static (h.holds W)).wash hd ((T.brook r).wash hd u) := by
  obtain ⟨p,hp⟩ := (T.scene U).full_ends hd u
  exact (((T.incl h r).pair (((T.scene U).static (h.holds U)).pair hp)).eq
    (((T.scene W).static (h.holds W)).pair ((T.brook r).pair hp))).mp (h.static_sub r p)

lemma train_static (hd : 0 < d) (u : (T.scene U).ends.Cut d X) :
    (T.train h r z).wash hd (((T.scene U).static (h.holds U)).wash hd u) =
      (T.brook r).wash hd u := by
  have hu := ((T.scene U).static (h.holds U)).soap.on ((T.scene U).full_ends hd u)
  rw [T.train_wash h r z hu, T.incl_static]
  exact (T.scene W).ep_static (h.holds W) z hd _

lemma incl_id {u : (T.scene U).act.Cut d X} (hu : (T.scene U).act.door.On hd u) :
    (T.incl h (.id U)).wash hd u = u := by
  obtain ⟨p,rfl⟩ := (T.scene U).double.onto u
  exact T.incl_stitch h (.id U) hd p hu

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater
