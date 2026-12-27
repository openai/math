module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Trophy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Peg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction

/-!
# The slot projection at a step

Given the section-square and the `mu` exact sequence, build the
winner at a step. The projection is forced by compatibility with
the quotient presentation at very high poles.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

namespace Backdrop
open Wide Log

variable {C : Context} (D : Backdrop C) (Y : Primary)
variable {s : Scene} (hs : Here C s.face) (I : Slab)

abbrev Swin (hs : Here C s.face) (I : Slab) :=
  D.Winner Y (p := .step s I) hs (D.step Y s I)

variable (s)

abbrev qE (c a) := (payQ C).obj ((D.wide Y s c).E a)

def baton (s : Scene) (I : Slab) (c a) :
    D.qE Y s c a ⟶ D.uq Y (.step s I) c a :=
  (payQ C).map ((D.dressE Y s c a).res _)

abbrev Huge (s : Scene) (I : Slab) (c a) :=
  (((D.deed Y s c).minus I.bottom I.hi Y.height).wide C).High a

theorem often_huge (s : Scene) (I : Slab) (c : ℝ) :
    ∀ᶠ a in Filter.atTop, D.Huge Y s I c a :=
  let ⟨a,ha,_⟩ := (((D.deed Y s c).minus I.bottom I.hi Y.height).wide C).exists_high_ge 0
  (Filter.eventually_ge_atTop a).mono (fun _ g => ha.mono g)


variable {s} {c d : ℝ} {a b : Caps}
variable {D Y I} in

theorem Huge.high (h : D.Huge Y s I c a) :
    (D.wide Y s c).High a :=
  Ribbon.high_of_minus h


def mBaton (h : D.Huge Y s I c a) :
    (payQ C).obj ((((D.deed Y s c).minus I.bottom I.hi Y.height).wide C).E a) ⟶ D.qE Y s c a :=
  (payQ C).map (((D.deed Y s c).mu C I.bottom I.hi Y.height).onE h h.high
    ((Ribbon.mu_fits (D.deed_valid Y hs c) I.bottom_hi Y.height).refl _))

@[reassoc] theorem mBaton_see (h : D.Huge Y s I c a) :
    D.mBaton Y hs I h ≫ D.see Y s I c h.high = 0 :=
  D.peg_mu Y hs I rfl c _ _ _


structure Glider (hs : Here C s.face) (I : Slab) : Prop where
  over {c : ℝ} {a : Caps} (ha : (D.wide Y s c).High a) :
    (D.baton Y s I c a).over (C.inBlockQ (D.foot s.face))
  cut {c d : ℝ} (g : c ≤ d) {a : Caps} (hc : (D.wide Y s c).High a) (hd : (D.wide Y s d).High a) :
    D.baton Y s I c a ≫ D.ratchet Y (p := .step s I) hs a g = D.summit Y hs g hc hd ≫ D.baton Y s I d a
  splits {c : ℝ} {a : Caps} (h : D.Huge Y s I c a) :
    ∃ w : Splitting (D.mBaton Y hs I h) (D.baton Y s I c a), w.Over (C.inBlockQ (D.foot s.face))

attribute [reassoc] Glider.cut


section
include hs

theorem runway (c) {a} (ha : (D.wide Y s c).High a) : (D.dressE Y s c a).Valid :=
  (D.deed_valid Y hs c).dressE ha


theorem baton_hoist (ha : (D.wide Y s c).High a) (e : a ≤ b) :
    D.baton Y s I c a ≫ D.hoist Y (.step s I) c a b =
    (payQ C).map ((D.wide Y s c).inc ha e) ≫ D.baton Y s I c b := by
  have eq : (D.wide Y s c).inc ha e =
      (D.dressE Y s c a).res (D.dressE Y s c b) := by
    have v := (D.deed_valid Y hs c).wire
    erw [← v.res_onE v (.refl _) ha (ha.mono e) e, Hom.congr_onE v.res_id, Hom.onE_id (ab := e)]
    rfl
  have r : (D.dressE Y s c a).cell.Refines (D.dressE Y s c b).cell :=
    .of_subset rfl (add_le_add le_rfl ((Packet.step s I).pole_mono e)) (fun _ k ↦ k)
  have v := D.runway Y hs c ha
  have w := D.valid_cuff Y (p := .step s I) hs c
  unfold baton hoist
  erw [eq, ← (payQ C).map_comp, ← (payQ C).map_comp,
    v.res_comp (w a) (w b) (D.refines_legging Y s I c a) (D.legging_refines Y s I c e),
    v.res_comp (D.runway Y hs c (ha.mono e)) (w b) r (D.refines_legging Y s I c b)]


attribute [reassoc] baton_hoist

end

namespace Glider

variable {D Y hs I} (w : D.Glider Y hs I)
include w

theorem ses (h : D.Huge Y s I c a) : SES (D.mBaton Y hs I h) (D.baton Y s I c a) :=
  Splits.ses ⟨(w.splits h).choose⟩

theorem factor (h : D.Huge Y s I c a) :
    ∃ φ, D.baton Y s I c a ≫ φ = D.see Y s I c h.high :=
  (w.ses h).cokernel _ (D.mBaton_see Y hs I h)

theorem apex (hl : D.Huge Y s I I.bottom a) (ha : D.Huge Y s I I.hi a) :
    ∃ T : D.Swin Y hs I,
      D.baton Y s I I.hi a ≫ T.out I.hi a = D.see Y s I I.hi ha.high := by
  obtain ⟨φ,e⟩ := w.factor ha
  obtain ⟨o,u,U⟩ := D.peg_upper Y hs I rfl I.bottom_hi hl.high ha.high
  obtain ⟨s',S⟩ := w.splits ha
  have k : Half _ (D.summit Y hs I.bottom_hi hl.high ha.high) _ :=
    ⟨o,u.zero,u.s,u.r,u.s_p,(add_comm ..).trans u.total,U.s,U.r⟩
  have half := k.descend (g' := φ) (f' := D.ratchet Y (p := .step s I) hs a I.bottom_hi) _ _ _ s'.s_p (w.ses hl).epi
    (w.cut I.bottom_hi hl.high ha.high) e (w.over hl.high) (w.over ha.high) S.s
  refine ⟨Winner.extend (p := .step s I) (D := D) (hp := hs) half, ?_⟩
  exact (congrArg (D.baton Y s I I.hi a ≫ ·) (Winner.extend_out (p := .step s I) (D := D) (hp := hs) half)).trans e

variable (T : D.Swin Y hs I)

omit w in
theorem below (ha : (D.wide Y s c).High a) (g : a ≤ b)
    (hb : D.baton Y s I c b ≫ T.out c b = D.see Y s I c (ha.mono g)) :
    D.baton Y s I c a ≫ T.out c a = D.see Y s I c ha := by
  rw [← T.hoist_out c g, D.baton_hoist_assoc Y hs I ha g, hb, D.peg_inc Y hs]


/-- The apex factor extends to arbitrary poles about that cutoff. -/
theorem poles (ha : D.Huge Y s I c a)
    (ea : D.baton Y s I c a ≫ T.out c a = D.see Y s I c ha.high)
    (hb : (D.wide Y s c).High b) :
    D.baton Y s I c b ≫ T.out c b = D.see Y s I c hb := by
  apply below T hb (le_sup_right (a := a))
  obtain ⟨φ,e⟩ := w.factor (a := a ⊔ b) (ha.mono le_sup_left)
  have := (D.iso_hoist Y (p := .step s I) hs c (le_sup_left (a := a) (b := b))).iso
  have := (w.ses ha).epi
  suffices T.out c (a ⊔ b) = φ from this ▸ e
  rw [← cancel_epi (D.hoist Y (.step s I) c a (a ⊔ b)), T.hoist_out c le_sup_left,
    ← cancel_epi (D.baton Y s I c a), ea, D.baton_hoist_assoc Y hs I ha.high le_sup_left,
    e, D.peg_inc Y hs]


theorem cutoffs (top : ∀ {b} (hb : (D.wide Y s I.hi).High b),
      D.baton Y s I I.hi b ≫ T.out I.hi b = D.see Y s I I.hi hb)
    (ha : (D.wide Y s c).High a) :
    D.baton Y s I c a ≫ T.out c a = D.see Y s I c ha := by
  obtain ⟨b, ab, hc, ht⟩ := ((Filter.eventually_ge_atTop a).and
    ((D.often_huge Y s I c).and (D.often_huge Y s I I.hi))).exists
  apply below T ha ab
  rcases le_total c I.hi with g|g
  · rw [← T.ratchet_out g, w.cut_assoc g hc.high ht.high, top ht.high,
      D.summit_see Y hs]
  obtain ⟨φ,e⟩ := w.factor hc
  have := (D.iso_ratchet Y (p := .step s I) hs b (c := I.hi) le_rfl g).iso
  have := (w.ses ht).epi
  suffices T.out c b = φ from this ▸ e
  rw [← cancel_epi (D.ratchet Y (p := .step s I) hs b g), T.ratchet_out,
    ← cancel_epi (D.baton Y s I I.hi b), top ht.high, w.cut_assoc g ht.high hc.high,
    e, D.summit_see Y hs]


theorem exists_win : ∃ T : D.Swin Y hs I, ∀ {c a} (ha : (D.wide Y s c).High a),
    D.baton Y s I c a ≫ T.out c a = D.see Y s I c ha :=

  let ⟨_,hl,ha⟩ := ((D.often_huge Y s I I.bottom).and (D.often_huge Y s I I.hi)).exists
  let ⟨T',e⟩ := w.apex hl ha
  ⟨T', fun {_ _} => w.cutoffs T' (fun {_} => w.poles T' ha e)⟩

end Glider

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
