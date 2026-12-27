module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Register

/-!
# Seating the actual bands

Evaluation page before twisting; test compatibility and calibrated trial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory

variable {s : Setting} {S T : Venue s.k} {B D : Desk s.k}

namespace Desk

/-- Placement at o. -/
abbrev blank (B : Desk s.k) := B.scene.lead B.has 0
abbrev seat (B : Desk s.k) := B.blank.pocket
abbrev stamp (B : Desk s.k) := B.blank.stamp B.has

lemma inc (u : B ≤ D) : B.scene.Inc D.scene := Chest.inc (chest_le u)

/-- Restriction of boxes. -/
def send (u : B ≤ D) : B.seat ⟶ D.seat :=
  s.book _ _ D.live ((inc u).over B.blank D.blank).qEarns

lemma scale_send (u : B ≤ D) :
    s.scale.map (send u) = B.blank.give D.blank := s.scale_book ..

lemma critical (e : B.Critical D) : IsIso (send e.le) := by
  have u := Chest.unit (chest_le e.le) (fun _ => e.time)
    (fun _ => e.time_new) B.blank D.blank
  have := u.iso
  refine Setting.iso_of D.live u.earns.q ?_ ?_
  · rw [scale_send]; exact IsIso.inv_hom_id _
  · rw [scale_send]; exact IsIso.hom_inv_id _

lemma shorten (u : B ≤ D) (e : B.face = D.face) : IsSplitEpi (send u) := by
  obtain ⟨f,a,h⟩ := (inc u).hasLift e B.blank D.blank
  apply Setting.split_of D.live a.qEarns
  rw [scale_send,← s.peek_comp,h,s.peek_id]
  rfl

lemma twine_send (u : B ≤ D) : B.stamp.tiles.Twine D.stamp.tiles (send u) :=
  B.stamp.twine _ (fun _ h => by rw [scale_send]; exact (inc u).mask _ _ h)

variable (B)

def rot (w : ℤ) : B.seat ⟶ B.seat :=
  s.book _ _ B.live (B.blank.rotation w)

lemma scale_rot (w) :
    s.scale.map (B.rot w) = B.blank.turn B.blank (s.hold w) := s.scale_book ..

abbrev action : Rotation B.seat where
  rot := B.rot
  rot_zero := s.scale.map_injective (by rw [B.scale_rot,s.scale.map_id]; exact B.blank.turn_self)
  rot_add _ _ := s.scale.map_injective (by
    rw [s.scale.map_comp,B.scale_rot,B.scale_rot,B.scale_rot,Blank.turn_turn]; rfl)

lemma twine_rot (w) : B.stamp.tiles.Twine B.stamp.tiles (B.rot w) :=
  B.stamp.twine_of _ (by rw [B.scale_rot]; exact B.blank.turn_mask _ _)

def letter (a : s.J) : B.seat ⟶ B.seat :=
  s.book _ _ B.live (B.blank.letter a).q

lemma scale_letter (a) : s.scale.map (B.letter a) = B.blank.op a := s.scale_book ..

lemma letter_rot (a w) : B.letter a ≫ B.rot w = B.rot w ≫ B.letter a :=
  s.scale.map_injective (by
    rw [s.scale.map_comp,s.scale.map_comp,B.scale_letter,B.scale_rot,B.blank.op_turn])

lemma twine_letter (a) : B.stamp.tiles.Twine B.stamp.tiles (B.letter a) :=
  B.stamp.twine_of _ (by rw [B.scale_letter]; exact B.blank.drive_mask _ _)

variable {B}

lemma natural (u : B ≤ D) (a) :
    B.letter a ≫ send u = send u ≫ D.letter a := by
  apply s.scale.map_injective
  rw [s.scale.map_comp,s.scale.map_comp,B.scale_letter,D.scale_letter,scale_send]
  exact (inc u).drive _ _ _ _ _

lemma constant (u : B ≤ D) (w) :
    B.rot w ≫ send u = send u ≫ D.rot w := by
  apply s.scale.map_injective
  rw [s.scale.map_comp,s.scale.map_comp,B.scale_rot,D.scale_rot,scale_send]
  exact (inc u).turn _ _ _ _ (.hold w)

end Desk

namespace Venue

lemma scale_step (u : S.Strike T) : s.scale.map (s.seating.step u) = s.H.map u.beat := rfl
lemma scale_coeff (S : Venue s.k) (a) :
    s.scale.map (s.seating.coeff a S) = s.peek (S.tap a) := rfl
lemma scale_sector (S : Venue s.k) (U) :
    s.scale.map (s.seating.cut S U) = s.peek (s.bell.cut S U) := rfl

abbrev Ticket (B : Desk s.k) (S : Venue s.k) := Ready B S S.deep

/-- Restrict to the activated star, then undo the coordinate move. -/
def evalTicket (p : Ticket B S) : B.seat ⟶ S.coin.pocket :=
  s.book _ _ S.house.live ((p.inc.over B.blank S.throne).qEarns.comp S.swing_out)

lemma scale_eval (p : Ticket B S) :
    s.scale.map (evalTicket p) = B.blank.give S.throne ≫ S.swing.inv :=
  s.scale_book ..

lemma eval_swing (p : Ticket B S) :
    s.scale.map (evalTicket p) ≫ S.swing.hom = B.blank.give S.throne := by
  rw [scale_eval,Category.assoc,S.swing.inv_hom_id,Category.comp_id]

lemma split_eval (p : Ticket B S) : IsSplitEpi (evalTicket p) := by
  obtain ⟨f,a,h⟩ := p.inc.hasLift p.face B.blank S.throne
  refine Setting.split_of S.house.live (S.swing_in.comp a.qEarns) ?_
  rw [scale_eval,Category.assoc,← Category.assoc (s.peek f),← s.peek_comp,h,
    s.peek_id, Category.id_comp, S.swing.hom_inv_id]
  rfl

lemma twine_eval (p : Ticket B S) :
    B.stamp.tiles.Twine S.stamp.tiles (evalTicket p) :=
  B.stamp.twine_of _ (by
    rw [scale_eval]
    exact (p.inc.mask_twine _ _ p.face).comp S.swing_twine.iso)

lemma send_eval (u : B ≤ D) (p : Ticket B S) (q : Ticket D S) :
    Desk.send u ≫ evalTicket q = evalTicket p := by
  apply s.scale.map_injective
  rw [s.scale.map_comp,Desk.scale_send,scale_eval,scale_eval,(Desk.inc u).give_assoc q.inc]

lemma letter_eval (p : Ticket B S) (a) :
    B.letter a ≫ evalTicket p = evalTicket p ≫ s.seating.coeff a S := by
  apply s.scale.map_injective
  rw [s.scale.map_comp,s.scale.map_comp,B.scale_letter,S.scale_coeff]
  rw [← cancel_mono S.swing.hom,Category.assoc,Category.assoc,eval_swing,S.tap_swing,← Category.assoc, eval_swing]
  exact p.inc.drive _ _ _ _ _

lemma scale_tile (S : Venue s.k) {I} (i : I ⊆ S.whole) (c) :
    s.scale.map (S.stamp.tiles.cut i c) = S.vista.cut (s.k.region c) :=
  S.stamp.scale_cut i c

lemma vanish_tile (S : Venue s.k) {I} (i : I ⊆ S.whole) (c)
    (h : ¬ s.k.Hits S.toAster (s.k.region c)) :
    S.stamp.tiles.cut i c = 0 := by
  apply s.scale.map_injective
  rw [s.scale.map_zero,S.scale_tile]
  refine S.vista_supported.zero (s.k.measurable_region c) ?_
  rintro r ⟨n,m⟩ a
  exact h ⟨r,a,n,m⟩

lemma square (t : S.Strike T) (p : Ticket B S) (q : Ticket D T)
    (u : B ≤ D) {I} (i : I ⊆ T.whole) {c} {w} (h : Relative T S.root (s.k.region c) w) :
    evalTicket p ≫ s.seating.step t ≫ T.stamp.tiles.cut i c =
      Desk.send u ≫ D.rot w ≫ evalTicket q ≫ T.stamp.tiles.cut i c := by
  apply s.scale.map_injective
  rw [s.scale.map_comp,s.scale.map_comp,s.scale.map_comp,s.scale.map_comp,s.scale.map_comp]
  rw [scale_step,T.scale_tile,Desk.scale_send,D.scale_rot,scale_eval,scale_eval]
  rw [← cancel_mono T.swing.hom]
  simp only [Category.assoc]
  have m := s.k.measurable_region c
  rw [t.projected m h,T.swing_twine m,S.swing.inv_hom_id_assoc,T.swing.inv_hom_id_assoc,
    p.inc.give_assoc t.house_inc,
    q.inc.turn_assoc _ _ T.throne _ (.hold w),
    (Desk.inc u).give_assoc q.inc]

lemma recover {I} (i : I ⊆ B.face) {c} {R}
    (h : S.Heavy B (s.k.region c) R (B.chest.need R))
    (p : Ticket D S) (u : D ≤ B) :
    ∃ f, evalTicket p ≫ f = Desk.send u ≫ B.stamp.tiles.cut i c := by
  have t : Passage D.scene S.house B.chest (s.time ⁻¹' s.k.region c) :=
    ⟨p.inc, Desk.inc u,p.face,s.readable (s.k.measurable_region _),h.redundant⟩
  refine ⟨s.book _ _ B.live ((S.swing_in.mono h.face.ge).comp
    (t.earns S.throne B.blank (B.stamp.earns i c)).q),?_⟩
  apply s.scale.map_injective
  rw [s.scale.map_comp,s.scale.map_comp,s.scale_book,← Category.assoc,eval_swing,
    Desk.scale_send,B.stamp.scale_cut]
  exact t.time _ _ _

end Venue

namespace Setting

variable (s)

abbrev handle : Handle s.seating where
  seat := Desk.seat
  send := Desk.send
  deep := Venue.deep
  coeff a B := B.letter a
  natural a _ _ u := Desk.natural u a

lemma proper : s.handle.ledger.Proper where
  critical := Desk.critical
  shorten := Desk.shorten
  send_id B := by
    apply s.scale.map_injective
    change s.scale.map (Desk.send (le_refl B)) = s.scale.map (𝟙 B.seat)
    rw [Desk.scale_send,s.scale.map_id,B.blank.give_self]
    rfl
  send_send u v := by
    apply s.scale.map_injective
    change s.scale.map (Desk.send u ≫ Desk.send v) = s.scale.map (Desk.send (u.trans v))
    rw [s.scale.map_comp,Desk.scale_send,Desk.scale_send,Desk.scale_send]
    exact (Desk.inc u).give (Desk.inc v) _ _ _

/-- Actual arithmetic page. -/
def mintPage : Page s.handle.ledger where
  proper := s.proper
  action B := B.action
  seat B := B.stamp.tiles
  star S := S.stamp.tiles
  eval := Venue.evalTicket
  split := Venue.split_eval
  constant := Desk.constant
  send_eval := Venue.send_eval
  twine_send := Desk.twine_send
  twine_rot := Desk.twine_rot
  twine := Venue.twine_eval
  vanish := Venue.vanish_tile
  square t _ _ p q u _ i _ _ h := Venue.square t p q u i h
  need B := B.chest.need
  redundant i _ _ h _ p u := Venue.recover i h p u

def assay : Glass s.handle.ledger s.scale s.duty where
  page := s.mintPage
  star S := S.vista
  supported S := S.vista_supported
  sectors _ h _ g := Venue.vista_cut h g
  tile S := S.scale_tile
  step t _ h := Venue.Strike.vista t h
  price S i hi := S.price i (S.sub_whole hi)

lemma acts (a) : s.assay.Compatible (s.handle.op a) where
  page := {
    commute B := B.letter_rot a
    eval p := Venue.letter_eval p a
    seat B := B.twine_letter a
    star S := S.stamp.twine_of S.stamp (f := s.seating.coeff a S) (S.tap_vista a)
  }
  mask S := S.tap_vista a

def trial : Trial s.seating s.scale where
  handle := s.handle
  test := s.assay
  acts := s.acts
  compass := (Desk.reference s.k).blank.compass
    ((Desk.reference s.k).scale_rot 1) (fun _ => (Desk.reference s.k).scale_letter _)
  moved := (Desk.reference s.k).blank.moved
    ((Desk.reference s.k).scale_rot 1) (fun _ => (Desk.reference s.k).scale_letter _)

theorem tested : Tested s.seating :=
  ⟨_,_,_,s.scale,inferInstance,inferInstance,⟨s.trial⟩⟩

end Setting

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
