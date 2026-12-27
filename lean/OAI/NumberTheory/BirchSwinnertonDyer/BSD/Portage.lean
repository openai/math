module
public import OAI.NumberTheory.BirchSwinnertonDyer.Unary

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadTransport

/-!
# More transport of representatives

Box moves for goes and sheet restrictions. Iterating transport.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat Skip

namespace P2.RepBy

universe h

variable {P Q : Type*} [Category.{h} P] [Category.{h} Q] [Preadditive P] [Preadditive Q]
variable {X : Obj P} {Y : Obj Q} {x : P}
variable {F : P ⥤ Q} [F.Additive]

lemma Along.eq {r : RepBy X x} {s t : RepBy Y (F.obj x)} {u v : Skip X Y}
    (h : r.Along F s u) (k : r.Along F t v) (e : u = v) : s = t := by
  subst v
  exact RepBy.ext (Iso.ext (h.tight.injective_here (h.square.trans k.square.symm)))

set_option backward.isDefEq.respectTransparency false in
lemma along_id (r : RepBy X x) :
    r.Along (𝟭 P) r (here (𝟙 _)) := by
  refine ⟨show IsIso (𝟙 _) from inferInstance, ?_⟩
  rw [repSkip_id]
  change here (𝟙 X) ≫ₛ r.skip = r.skip ≫ₛ here ((reps P).map (𝟙 x))
  rw [(reps P).map_id, seq_id, id_seq]

end P2.RepBy

namespace P2.Txn

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {F : C ⥤ D} {τ : TMap T U}
variable {X : Sh I T C} {Y : Sh J U D}
variable (S : Txn F τ X Y)

lemma go_skip {x x' y y'} (a : τ x = y) (b : τ x' = y') (l : x ≤ x') (l' : y ≤ y') :
    here ((Γ X).go l) ≫ₛ S.skip b = S.skip a ≫ₛ here ((Γ Y).go l') := by
  subst y; subst y'
  rw [S.skip_rfl, S.skip_rfl]
  exact square_iff.mpr (S.naturality l)

/-- Rid of trivial maps from nil tray. -/
lemma NatRel.skip_id {S S' : Txn F τ X Y} (h : S.NatRel S' (𝟙 _) (𝟙 _))
    {x y} (e : τ x = y) :
    S.skip e = S'.skip e := by
  have hh := h.square_skip e
  rw [Γmap_id, Γmap_id, NatTrans.id_app, NatTrans.id_app, id_seq, seq_id] at hh
  exact hh.symm

end P2.Txn

namespace P4.WX

variable {C : Context} {W V U : WX C}

abbrev Tray.leaf (x : W.Tray) : W.Tray := ⟨x.w, []⟩

variable {g : Glass C.R}

lemma Tray.BlankG.leaf {x : W.Tray} (h : x.BlankG g) : x.leaf.BlankG g :=
  .nil h.valid g

lemma Step.MatchTray.toLeaf {x : W.Tray} {y : V.Tray} {s : W.Step V}
    (e : s.MatchTray x y) : s.MatchTray x.leaf y.leaf :=
  ⟨e.w, .refl _⟩

namespace Step

variable (s : W.Step V) (t : V.Step U)

lemma stepRep_refl {x : W.Box} (hx : x.BlankG g) {a : W.vpG g}
    (r : RepBy (x.secG g) a) :
    (refl W).stepRep hx hx (.refl x) r = r :=
  r.along_id.eq ((refl W).along_step ..) (skip_refl hx).symm |>.symm

section
variable {x : W.Box} {y : V.Box} {z : U.Box}
variable (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
variable (e : s.MatchBox x y) (f : t.MatchBox y z)
variable {a : W.vpG g} (r : RepBy (x.secG g) a)

lemma stepRep_trans :
    t.stepRep hy hz f (s.stepRep hx hy e r) =
      (s.trans t).stepRep hx hz (e.trans f) r :=
  ((s.along_step hx hy e r).trans (t.along_step hy hz f _)).eq
    ((s.trans t).along_step hx hz (e.trans f) r) (s.skip_trans ..)

lemma stepRep_more (k : g.Over) :
    y.moreRep k (s.stepRep hx hy e r) =
      s.stepRep (hx.more k) (hy.more k) e (x.moreRep k r) :=
  ((s.along_step hx hy e r).trans (y.along_more k _)).eq
    ((x.along_more k r).trans (s.along_step (hx.more k) (hy.more k) e _)) (s.skip_more ..)

end

variable {x : W.Tray} {y : V.Tray}
variable (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchTray x y)
variable {d : W.T} {d' : V.T} (ed : s.tm d = d')

lemma go_skip {n : W.T} {n' : V.T} (en : s.tm n = n') (l : d ≤ n) (l' : d' ≤ n') :
    here ((Γ (x.slotG g)).go l) ≫ₛ s.skip hx hy (e.box en) =
      s.skip hx hy (e.box ed) ≫ₛ here ((Γ (y.slotG g)).go l') :=
  (s.slotTxnG hx hy e).go_skip ed en l l'

lemma leaf_skip :
    s.skip hx.leaf hy.leaf (e.toLeaf.box ed) =
      (s.txnToG g hx.valid e.w).skip ed :=
  (Txn.NatRel.skip_id (S := s.txnToG g hx.valid e.w)
    (S' := s.slotTxnG hx.leaf hy.leaf e.toLeaf)
    (s.slotTxnG_π hx.leaf hy.leaf e.toLeaf) ed).symm

lemma π_skip :
    here ((Γmap (x.πG g)).app d) ≫ₛ s.skip hx hy (e.box ed) =
      s.skip hx.leaf hy.leaf (e.toLeaf.box ed) ≫ₛ here ((Γmap (y.πG g)).app d') := by
  rewrite [s.leaf_skip hx hy e]
  exact (s.slotTxnG_π hx hy e).square_skip ed

end Step

namespace Tray

variable (x : W.Tray) (g : Glass C.R) (k : g.Over)

lemma go_more {d n : W.T} (l : d ≤ n) :
    here ((Γ (x.slotG g)).go l) ≫ₛ (x.box n).skip g k =
      (x.box d).skip g k ≫ₛ here ((Γ (x.slotG (g.trans k))).go l) := by
  rewrite [Box.skip_def, Box.skip_def]
  exact (x.moreSlot g k).go_skip rfl rfl l l

lemma leaf_more (d) :
    (x.leaf.box d).skip g k = (W.moreX g k x.w).skip (x := d) rfl := by
  rewrite [Box.skip_def]
  exact (Txn.NatRel.skip_id (S := W.moreX g k x.w) (S' := x.leaf.moreSlot g k)
    (x.leaf.moreSlot_π g k) (x := d) rfl).symm

lemma π_more (d) :
    here ((Γmap (x.πG g)).app d) ≫ₛ (x.box d).skip g k =
      (x.leaf.box d).skip g k ≫ₛ here ((Γmap (x.πG (g.trans k))).app d) := by
  rewrite [x.leaf_more, Box.skip_def]
  exact (x.moreSlot_π g k).square_skip (x := d) rfl

end Tray
end P4.WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
