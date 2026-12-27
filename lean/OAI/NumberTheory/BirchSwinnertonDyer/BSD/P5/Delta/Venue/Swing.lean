module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Blank.Rotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Venue.Clipping


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P4

variable {s : Setting} {S T : Venue s.k}

namespace Venue

variable (S)

/-- Original pinned band and placement. -/
abbrev coin := S.medal 0

/-- Activate o if missing. -/
abbrev hall := S.house.lead (S.sub_whole S.root_mem) 0

/-- Placement at o after activation. -/
abbrev throne := S.house.lead S.spare_mem 0

lemma invite : S.scene.Inc S.house := S.scene.light_inc _

instance : IsIso (S.coin.give S.hall) :=
  (Scene.light_unit ..).iso

def door : S.coin.metal ≅ S.hall.metal :=
  asIso (S.coin.give S.hall)

lemma door_hom : S.door.hom = S.coin.give S.hall := rfl

lemma door_in : s.Earns S.whole S.door.hom := (S.invite.over _ _).earns

lemma door_out : s.Earns S.whole S.door.inv := (Scene.light_unit ..).earns

/-- Coordinate change. -/
def swing : S.coin.metal ≅ S.throne.metal :=
  S.door ≪≫ S.hall.swivel S.throne (s.via S.root)

lemma swing_hom :
    S.swing.hom = S.door.hom ≫ S.hall.turn S.throne (s.via S.root) := rfl

lemma swing_in : s.QEarns S.whole S.swing.hom :=
  S.door_in.q.comp (S.hall.ahead S.throne)

lemma swing_out : s.QEarns S.whole S.swing.inv :=
  (S.hall.back S.throne).comp S.door_out.q

/-- Read activated masks on the original band in the test. -/
def vista : MCut s.k.Sky S.coin.metal where
  cut U := S.door.hom ≫ S.hall.mask.cut U ≫ S.door.inv
  empty := by simp
  univ := by simp
  compl u := by
    simp [S.hall.mask.compl u]
  inter u v := by
    rw [S.hall.mask.inter u v]; simp

lemma door_twine : S.vista.Twine S.hall.mask S.door.hom := by
  intro U _
  simp [vista]

lemma swing_twine : S.vista.Twine S.throne.mask S.swing.hom :=
  S.door_twine.comp (S.hall.turn_mask S.throne _)

lemma vista_supported : S.vista.Supported (s.k.matchesOf S.toAster) :=
  (S.hall.supported.mono (matched S.house_edges)).mono_of S.door_twine

lemma prior {U} (u : s.k.On S.face U) :
    S.vista.cut U = S.coin.mask.cut U := by
  rw [← cancel_mono S.door.hom,S.door_twine u.meas]
  exact (S.invite.mask _ _ u).symm

variable {S}

lemma vista_sector (h : S.Calm) {σ} (g : IsSector S.face σ) :
    s.peek (s.bell.cut S σ) = S.vista.cut (S.listen ⁻¹' σ) := by
  rw [Setting.bell_cut h,S.prior (S.on_listen g)]
  exact (peek_sharp (some 0) h g :)

lemma vista_cut (h : S.Short) {σ} (g : IsSector S.face σ) :
    s.peek (s.bell.cut S σ) = S.vista.cut (s.k.selected S.toAster ⁻¹' σ) := by
  rw [vista_sector h.at_p g]
  refine S.vista_supported.congr (S.on_listen g).meas (s.k.measurable_preimage_selected g) ?_
  rintro r ⟨_,m⟩
  exact (Calm.read h.at_p m g).trans (Schedule.selected_mem h m g).symm

variable (S)

@[reassoc]
lemma tap_swing (a) :
    s.peek (S.tap a) ≫ S.swing.hom = S.swing.hom ≫ S.throne.op a := by
  rw [S.tap_op, S.swing_hom, S.door_hom,
    S.invite.drive_assoc _ _ S.hall S.hall, Category.assoc]
  exact congrArg (_ ≫ ·) (S.hall.op_turn _ _ _)

lemma tap_vista (a) : S.vista.Twine S.vista (s.peek (S.tap a)) := by
  apply S.swing_twine.of_mono
  rw [S.tap_swing]
  exact S.swing_twine.comp (S.throne.drive_mask _ _)

variable {S}

namespace Strike

variable (u : S.Strike T)

abbrev enters := T.scene.lead (u.turn.sub S.root_mem) 0
abbrev through := T.house.lead (T.sub_whole (u.turn.sub S.root_mem)) 0

include u
lemma uses : s.Uses T.scene.face (T.crossing S.root) := by
  unfold crossing
  split
  · exact .hold 0
  · exact .wind (u.turn.sub S.root_mem) T.root_mem _

/-- Strike after activation. -/
@[reassoc]
lemma activated :
    s.H.map u.beat ≫ T.door.hom =
      S.door.hom ≫ S.hall.give u.through ≫
        u.through.turn T.hall (T.crossing S.root) := by
  rw [u.restrict_switch u.enters,Category.assoc,T.door_hom,
    T.invite.turn u.enters _ u.through T.hall u.uses,S.door_hom,
    u.inc.give_assoc T.invite,S.invite.give_assoc u.house_inc]

/-- Relative exponent function. -/
abbrev exponent (_u : S.Strike T) :=
  -s.via S.root + (T.crossing S.root + s.via T.root)

@[reassoc]
lemma moved :
    s.H.map u.beat ≫ T.swing.hom = S.swing.hom ≫
      S.throne.give T.throne ≫ T.throne.turn T.throne u.exponent := by
  rw [S.swing_hom,T.swing_hom,u.activated_assoc,Blank.turn_turn,Category.assoc,
    u.house_inc.turn_assoc _ _ u.through _ (.via (S.sub_whole S.root_mem) S.spare_mem),
    Blank.turn_turn]
  simp only [exponent, add_neg_cancel_left]

lemma exponent_spec {r n} (m : s.k.Meets T.toAster n r) :
    u.exponent r = n S.root - n T.root := by
  change -s.k.offset S.root r + (T.crossing S.root r + s.k.offset T.root r) = _
  by_cases e : S.root = T.root
  · rw [crossing,ite_eq_left e,e]
    rw [show (0:s.Power) r = 0 by rfl]
    omega
  rw [crossing,ite_eq_right e,Calm.wind u.turn.target.at_p ⟨u.turn.sub S.root_mem,e⟩ m,
    Calendar.winding]
  omega

lemma vista {U} (h : s.k.On S.whole U) :
    S.vista.cut U ≫ s.H.map u.beat = s.H.map u.beat ≫ T.vista.cut U := by
  rw [← cancel_mono T.swing.hom,Category.assoc,Category.assoc,T.swing_twine h.meas,
    u.moved,u.moved_assoc,S.swing_twine.comm_assoc h.meas,
    u.house_inc.mask_assoc _ _ h,
    (T.throne.turn_mask _ _).comm h.meas]

/-- After projecting. -/
@[reassoc]
lemma projected {U} (h : MeasurableSet U) {w} (p : Relative T S.root U w) :
    s.H.map u.beat ≫ T.vista.cut U ≫ T.swing.hom =
      S.swing.hom ≫ S.throne.give T.throne ≫
        T.throne.turn T.throne (s.hold w) ≫ T.throne.mask.cut U := by
  rw [T.swing_twine h, u.moved_assoc, Blank.turn_congr _ _ h (p' := s.hold w)]
  intro r a m
  obtain ⟨n,nm⟩ := matched T.house_edges a
  exact (u.exponent_spec nm).trans (p m nm)

end Strike
end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
