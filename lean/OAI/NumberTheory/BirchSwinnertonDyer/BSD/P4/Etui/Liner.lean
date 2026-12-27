module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Segment.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# The shifted-presentation ledger

Fix a window and an index throughout.
Use widths ensuring concentration after subtracting cuts.
We want the short exact sequences from pin and leg shifts,
as split relations between the arithmetic representatives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Etui
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log

variable {C : Context} {W : WX C} {i : W.α}
variable {x y z : W.Box} {X Y Z : Raw C.R.A}

abbrev Loop (i : W.α) (x : W.Box) (X : Raw C.R.A) :=
  Viewer (VP.eval i) x.sec X

lemma loop_exists (i : W.α) (h : x.Sound) :
    ∃ X, Nonempty (Loop i x X) := by
  obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy h.repr
  exact ⟨_,⟨r.change (VP.eval i)⟩⟩

variable (r : Loop i x X) (s : Loop i y Y) (t : Loop i z Z)

abbrev send (e : x.Refines y) := r.peer s e.hom

lemma send_comp (e : x.Refines y) (d : y.Refines z) :
    send r s e ≫ send s t d = send r t (e.trans d) := by
  rw [send,send,← Viewer.peer_comp,e.hom_comp]


def Spans {A : Type*} [Category* A] {X Y : A} (f : X ⟶ Y) : Prop := ∃ g, g ≫ f = 𝟙 _

def Stitched {A : Type*} [Category* A] [Preadditive A] {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ a b, a ≫ f + g ≫ b = 𝟙 _

lemma send_spans {x : W.Box} (e : x.Segment y z)
    (hx : x.Sound) (hy : y.Sound) (hz : z.Sound) :
    Spans (send s t e.snd) := by
  have := (e.ses hx hy.blank hz.blank).epi
  have := Obj.projective hz.repr
  obtain ⟨g,hg⟩ := Projective.factors (𝟙 _) e.snd.hom
  refine ⟨t.peer s g, ?_⟩
  rw [send,← Viewer.peer_comp,hg,Viewer.peer_id]

lemma send_stitched (e : x.Segment y z) (hx : x.Sound) (hy : y.Sound) (hz : z.Sound) :
    Stitched (send r s e.fst) (send s t e.snd) := by
  have u := e.ses hx hy.blank hz.blank
  have := u.epi
  have := Obj.projective hz.repr
  obtain ⟨g,hg⟩ := Projective.factors (𝟙 _) e.snd.hom
  have h : (𝟙 _ - e.snd.hom ≫ g) ≫ e.snd.hom = 0 := by
    rw [Preadditive.sub_comp,Category.assoc,hg,Category.id_comp,Category.comp_id,sub_self]
  refine ⟨s.peer r (u.lift _ h), t.peer s g, ?_⟩
  rw [send, send, ← Viewer.peer_comp, u.lift_f,
    ← Viewer.peer_comp, Viewer.peer_sub, Viewer.peer_id, sub_add_cancel]

lemma send_zero (e : x.Segment y z) (hx : x.Sound) (hy : y.Sound) (hz : z.Sound) :
    send r s e.fst ≫ send s t e.snd = 0 := by
  rw [send,send,← Viewer.peer_comp,(e.ses hx hy.blank hz.blank).zero,Viewer.peer_zero]

abbrev un (x : W.Box) (l : Cut W.T) := x.shift (-l.val)

variable {l m : Cut W.T}

lemma cut_sound (hx : x.Sound) (hu : (un x l).Sound) (h : (x.cut l).Solid) :
    (x.cut l).Sound := by
  refine ⟨h.blank,h.blank.head.concentrated hx.conc ?_⟩
  rw [sub_eq_add_neg]
  exact hu.conc

lemma cut_solid (hl : (x.cut l).Solid) (hm : (x.cut m).Solid) :
    (x.cut (l + m)).Solid := by
  refine ⟨hl.valid,QSlot.regular_cons_add.mpr ⟨hl.reg,hm.reg⟩,fun s => ?_⟩
  change QSlot.Regular _ ((s.tw W.dial).cut (l+m) :: _)
  have h : (s.tw W.dial).cut (l + m) = (s.tw W.dial).cut l + (s.tw W.dial).cut m :=
    (s.tw W.dial).cut.map_add' l m
  rw [h, QSlot.regular_cons_add]
  exact ⟨hl.regSense s,hm.regSense s⟩

structure Deep (x : W.Box) (l m : Cut W.T) : Prop where
  sections : x.Sound
  leg : (un x l).Sound
  band : (un x m).Sound
  both : (un x (l+m)).Sound

structure Spool {A : Type*} [Category* A] [Preadditive A] (E N L : A) where
  /-- Shifted sections. -/
  M : A
  /-- Shifted pin. -/
  S : A
  /-- Cut out by the product of leg and pin ideals. -/
  P : A
  mult : M ⟶ E
  pin : M ⟶ S
  tucked : S ⟶ P
  leg : P ⟶ L
  stamp : E ⟶ P
  band : P ⟶ N
  comm : mult ≫ stamp = pin ≫ tucked
  vanishes : mult ≫ stamp ≫ leg = 0
  tail : Stitched tucked leg
  covers : Spans pin
  whole : Spans stamp
  loose : Spans band

lemma single (x : W.Box) (l : Cut W.T) :
    (un x l).Segment x (x.cut l) := .insert _ _ (.refl _) (.refl _) (.refl _)

lemma roll (x : W.Box) (l m : Cut W.T) :
    ((un x l).cut m).Segment (x.cut (l+m)) (x.cut l) :=
  .shrink x l m (.refl _) (.refl _) (.refl _)

lemma last (x : W.Box) (l m : Cut W.T) :
    (x.cut (l+m)).Refines (x.cut m) := by
  rw [add_comm]
  exact (roll x m l).snd

lemma Deep.load (h : Deep x l m)
    (hl : (x.cut l).Solid) (hm : (x.cut m).Solid)
    (e : Loop i x X) (d : Loop i (x.cut l) Y) (b : Loop i (x.cut m) Z) :
    ∃ a : Spool X Z Y, ∃ p : Loop i (x.cut (l+m)) a.P,
      a.stamp = send e p (single x (l+m)).snd ∧
      a.leg = send p d (roll x l m).snd ∧
      a.band = send p b (last x l m) := by
  have hc : (un (un x l) m).Sound := by
    convert h.both using 1
    refine WX.Box.ext rfl rfl ?_
    change x.d + -l.val + -m.val = x.d + -(l.val + m.val)
    rw [neg_add,add_assoc]
  have hP := cut_sound h.sections h.both (cut_solid hl hm)
  have hL := cut_sound h.sections h.leg hl
  have hN := cut_sound h.sections h.band hm
  have hS := cut_sound h.leg hc hm
  obtain ⟨P,⟨p⟩⟩ := loop_exists i hP
  obtain ⟨M,⟨v⟩⟩ := loop_exists i h.leg
  obtain ⟨S,⟨w⟩⟩ := loop_exists i hS
  refine ⟨{
    P := P
    M := M
    S := S
    mult := send v e (single x l).fst
    pin := send v w (single _ m).snd
    tucked := send w p (roll x l m).fst
    leg := send p d (roll x l m).snd
    stamp := send e p (single ..).snd
    band := send p b (last x l m)
    comm := by rw [send_comp,send_comp]
    vanishes := ?_
    tail := send_stitched w p d (roll x l m) hS hP hL
    covers := send_spans v w (single ..) hc h.leg hS
    whole := send_spans e p (single ..) h.both h.sections hP
    loose := ?_
  }, p,rfl,rfl,rfl⟩
  · rw [send_comp e]
    exact send_zero _ _ _ (single x l) h.leg h.sections hL
  · obtain ⟨g,hg⟩ := send_spans e b (single ..) h.band h.sections hN
    refine ⟨g ≫ send e p (single ..).snd, ?_⟩
    rw [Category.assoc,send_comp]
    exact hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Etui
