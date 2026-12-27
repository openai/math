module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BeadLens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Lectern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BeadTag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadTransport

/-!
# Reading VP arrows at bead gauges

Work in a bounded window on a fixed bead leg; `u : Key` = word and
thickness. `vp g u` bead gauge, `record g u v` arrow at nominal
sections. Its formal properties include compatibility with any further
change of coefficients (`push_record`) and with pulling from hub
(`step_record`).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory SharedCat P2 Bead Log

open scoped ObjLinear
variable {C : Context} {W : WX C}

/-- Bounded window, marked axis and bead leg. -/
structure Header (W : WX C) where
  b : W.b.Bounded
  x : W.I
  s : Spec

namespace Header

abbrev main (C : Context) (s : Spec) : (hub C).Header :=
  ⟨hub_bounded C, (), s⟩

abbrev Key := Wrd Unit × ℕ

variable (H : W.Header)

abbrev head := main C H.s
abbrev bead := W.beadAt H.x H.s
abbrev step := W.beadStep H.b.light H.x
abbrev d (_ : W.Header) : W.T := LegTwist.base W.ref
abbrev cut (τ : ℕ) := W.beadCut H.b.light H.x H.s τ
abbrev cuts (τ : ℕ) := [H.cut τ]
lemma ward (τ : ℕ) : W.Ward (H.cuts τ) H.x H.s.hi :=
  W.beadWard H.x H.s τ H.b

abbrev tray (u : Key) := W.beadTray H.b.light H.x H.s u.1 u.2
abbrev box (u : Key) := W.beadBox H.b.light H.x H.s u.1 u.2

variable (g : Glass C.R) (u v w : Key)

include H in
lemma loose : W.Loose g := W.loose_bounded g H.b

abbrev slot := (H.tray u).slotG g
abbrev load := W.beadFun H.b.light H.x g
abbrev vp := W.beadVP H.b.light H.x H.s u.1 g u.2

lemma concrete : (H.vp g u).IsConcrete :=
  W.beadVP_concrete ..

lemma blank : (H.tray u).BlankG g :=
  W.beadTray_blankG _ _ _ _ _ (H.loose g)

abbrev rep : RepBy ((Γ (H.slot g u)).obj H.d) (H.vp g u) :=
  W.beadBoxRep H.b.light H.x H.s u.1 u.2 (H.loose g)

def record (f : H.slot g u ⟶ H.slot g v) : H.vp g u ⟶ H.vp g v :=
  (H.rep g u).send (H.rep g v) ((Γmap f).app H.d)

lemma record_id : H.record g u u (𝟙 _) = 𝟙 _ := by
  rw [record, Γmap_id, NatTrans.id_app, RepBy.send_id]

lemma record_comp (f : H.slot g u ⟶ H.slot g v) (k : H.slot g v ⟶ H.slot g w) :
    H.record g u w (f ≫ k) = H.record g u v f ≫ H.record g v w k := by
  unfold record
  rw [Γmap_comp, NatTrans.comp_app, ← RepBy.send_comp]

lemma record_zero : H.record g u v 0 = 0 := by
  rw [record, Γmap_zero, NatTrans.app_zero, RepBy.send_zero]

lemma record_add (f k : H.slot g u ⟶ H.slot g v) :
    H.record g u v (f + k) = H.record g u v f + H.record g u v k := by
  unfold record
  rw [Γmap_add, NatTrans.app_add, RepBy.send_add]

abbrev recordAdd : (H.slot g u ⟶ H.slot g v) →+ (H.vp g u ⟶ H.vp g v) :=
  ⟨⟨_, H.record_zero g u v⟩, H.record_add g u v⟩

lemma record_sum {ι : Type*} (s : Finset ι) (f : ι → (H.slot g u ⟶ H.slot g v)) :
    H.record g u v (∑ i ∈ s, f i) = ∑ i ∈ s, H.record g u v (f i) :=
  map_sum (H.recordAdd g u v) f s

section Linear
variable (K : Type*) [CommRing K] [Linear K (W.vpG g)]

lemma record_smul (a : K) (f : H.slot g u ⟶ H.slot g v) :
    H.record g u v (a • f) = a • H.record g u v f := by
  unfold record
  rw [Γmap_smul, NatTrans.app_smul, RepBy.send_smul]

def recordAlg : End (H.slot g u) →ₐ[K] End (H.vp g u) where
  toFun f := H.record g u u f.coeHom
  map_one' := H.record_id g u
  map_mul' f k := H.record_comp g u u u k.coeHom f.coeHom
  map_zero' := H.record_zero g u u
  map_add' f k := H.record_add g u u f.coeHom k.coeHom
  commutes' a := (H.record_smul g u u K a (𝟙 _)).trans (congrArg (a • ·) (H.record_id g u))

end Linear

section Col
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [Linear K (W.vpG g)]

abbrev recordCol (c : Columns K E (H.slot g u) (H.slot g v)) :
    Columns K E (H.vp g u) (H.vp g v) :=
  colSec c H.d (H.rep g u) (H.rep g v)

lemma recordCol_col (c : Columns K E (H.slot g u) (H.slot g v)) (e) :
    (H.recordCol g u v c).col e = H.record g u v (c.col e) := rfl

lemma recordCol_row (c : Columns K E (H.slot g u) (H.slot g v)) (l) :
    (H.recordCol g u v c).row l = H.record g v u (c.row l) := rfl
end Col

lemma onRep (k : g.Over) :
    Box.onRep (x := H.box u) (H.rep g u) k = H.rep (g.trans k) u :=
  W.more_beadBoxRep H.b.light H.x H.s u.1 u.2 (H.loose g) k (H.loose _)

lemma along_more (k : g.Over) :
    (H.rep g u).Along (k.pushVP W) (H.rep (g.trans k) u)
      (((H.tray u).moreSlot g k).skip (x := H.d) rfl) := by
  rw [← H.onRep]
  have t := (H.box u).along_more k (H.rep g u)
  rw [Box.skip_def] at t
  exact t

lemma push_record (k : g.Over) {f : H.slot g u ⟶ H.slot g v}
    {f' : H.slot (g.trans k) u ⟶ H.slot (g.trans k) v}
    (h : ((H.tray u).moreSlot g k).NatRel ((H.tray v).moreSlot g k) f f') :
    (k.pushVP W).map (H.record g u v f) = H.record (g.trans k) u v f' :=
  ((H.along_more g u k).rel (H.along_more g v k)
    ((H.rep g u).rel_send (H.rep g v) _) (h.square_skip rfl)).send.symm

lemma matches_key : H.step.MatchBox (H.head.box u) (H.box u) :=
  H.step.match_beadBox (hub_light C) () H.s u.1 H.b.light u.2

abbrev fromHead :=
  H.step.slotTxnG (H.head.blank g u) (H.blank g u) (H.matches_key u).toMatchTray

lemma fromHead_rep :
    H.step.stepRep (H.head.blank g u) (H.blank g u) (H.matches_key u)
      (H.head.rep g u) = H.rep g u :=
  W.fromHub_beadBoxRep H.b.light H.x H.s u.1 u.2 (H.head.loose g) (H.loose g)

lemma along_step :
    (H.head.rep g u).Along (H.step.pullG g) (H.rep g u)
      ((H.fromHead g u).skip (H.matches_key u).d) := by
  rw [← H.fromHead_rep]
  exact H.step.along_step (H.head.blank g u) (H.blank g u) (H.matches_key u) _

lemma step_record {f : H.head.slot g u ⟶ H.head.slot g v} {f' : H.slot g u ⟶ H.slot g v}
    (h : (H.fromHead g u).NatRel (H.fromHead g v) f f') :
    (H.step.pullG g).map (H.head.record g u v f) = H.record g u v f' :=
  ((H.along_step g u).rel (H.along_step g v)
    ((H.head.rep g u).rel_send (H.head.rep g v) _) (h.square_skip (H.matches_key u).d)).send.symm

lemma chamber (τ : ℕ) : W.Chamber (H.cuts τ) H.x H.s.lo H.s.hi τ :=
  W.beadChamber H.x H.s τ H.b

abbrev band := W.bandCut H.b.light H.x H.s.lt.le
lemma cut_one : H.cut 1 = H.band :=
  W.beadCut_one_bandCut ..

variable (V : Primary)

abbrev S (_ : W.Header) (τ : ℕ) : Key := (1, τ)
abbrev D (τ : ℕ) : Key := (plus V H.s.hi, τ)
abbrev L (τ : ℕ) : Key := (plus V H.s.lo, τ)
abbrev N (τ : ℕ) : Key := (minus V H.s.hi, τ)

end Header
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
