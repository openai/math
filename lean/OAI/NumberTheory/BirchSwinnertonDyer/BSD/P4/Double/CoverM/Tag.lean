module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Tray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Dish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.OpsPorts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Query
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Badge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SensorFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtGate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap

/-! Tagging at the tip: marker and detection squares. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 BSD.Bound Log Real

variable {α : Type} {R : Realization} [R.World] {N : Model R} {b : Budget α}
variable {P : Stage N} {B : α → AxBlock ℝ Ax}

namespace Stage.Pilot
variable (L : P.Pilot b B)

abbrev sheaf (g a) := N.X b B (L.word g a)

abbrev rise (g) (i) : WOp (L.word g false i) (L.word g true i) :=
  (WOp.cutoff plus z (L.tip.lo i) (L.tip.hi i)).right (L.Xword g i)

abbrev up (g) : L.sheaf g false ⟶ L.sheaf g true :=
  (N.station b B).evalX0 (L.rise g)

lemma arch_cuts {I : Type} (v : I) (s : Cut (Ctrl b.u ℝ)) :
    (Gate.arch v s).cuts (.ord b I) = [iarch v s] := by
  rw [iarch_eq,archMark_eq]
  rfl

lemma rise_works (g) : (N.station b B).Works .glob 0 (L.rise g) :=
  (Station.Ports.cutoff plus z _ _ (fun i => (L.tip.lo_lt i).le)
    (L.valid_ins false) (L.valid_ins true)).right (L.validX g)

lemma up_arch (g) {u : Short.Span b.u} (hu : Lin b.u u.val) :
    IsIso (QSlot.map [iarch z u] (L.up g)) := by
  rw [← arch_cuts]
  refine (N.station b B).isIso_cutoff_right_arch plus z _ _ _
    (fun i => (L.tip.lo_lt i).le) (L.valid_ins false) (L.valid_ins true) ?_ (L.validX g)
  apply Lin.poly
  refine (hu.const_mul P.a⁻¹).of_le' fun i => ?_
  have w : 0 ≤ u.val i := u.property i
  rw [abs_of_nonneg (by positivity), min_eq_left (L.tip.lo_lt i).le,
    L.tip.exp_lo, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left w P.a_pos (L.tip.al i)

def cuts : Option (Cut ℝ) → List (Cut (OTb b Ax))
  | none => []
  | some r => [L.marker r]

lemma cuts_none : L.cuts none = [] := rfl
lemma cuts_some (r) : L.cuts (some r) = [L.marker r] := rfl

lemma slot (g a r) : (N.station b B).Slot (L.cuts r) (L.word g a) := by
  cases r
  · exact N.gate (L.valid _ _) (k := .glob) trivial
  · rw [cuts_some,marker,← arch_cuts]
    exact N.gate (L.valid _ _) (Gate.wf_arch ..)

lemma rise_has (g r) : (N.station b B).Has (L.cuts r) 0 (L.rise g) :=
  (L.rise_works g).has.qslot (L.slot ..) (L.slot ..)

private lemma toll_x {fee} {r : Cut ℝ} (h : fee x ≤ L.c.times r.val) :
    Toll Twist.rectangleHom Set.univ fee x (L.marker r) := by
  rw [marker,iarch_eq,archMark_eq]
  exact ⟨Set.mem_univ _,_,rfl,by simpa⟩

private lemma gates (r) :
    ∃ vs, Gates Twist.rectangleHom vs (L.cuts r) ∧ (z :: vs).Nodup := by
  cases r
  · exact ⟨_,.nil,by simp⟩
  · exact ⟨_,.cons (L.toll_x (fee := fun _ => _) le_rfl).gate .nil,by simp⟩

section
variable (s : Sonde R b B) (g : Recipe) (a : Bool) (r : Option (Cut ℝ))

abbrev payload := L.word g a s.i
abbrev marks := s.cuts (.ord b Ax) (L.cuts r)
abbrev band : Cut (STw s.p Ax) :=
  LegTwist.legCut z ⟨Leg.band (L.tip.lo s.i) (L.tip.hi s.i), Leg.band_nonneg.mpr (L.tip.lo_lt s.i).le⟩

abbrev cutsT := L.band s :: L.marks s r

abbrev plain := s.sense.slot (L.payload s g a) (L.marks s r)
abbrev tagged := s.sense.slot (L.payload s g true) (L.cutsT s r)

lemma impose : s.sense.Restr (L.marks s r) (L.cutsT s r) :=
  s.sense.restr (List.subset_cons_of_subset _ (List.Subset.refl _))

lemma sub : s.sense.Restr (L.marks s none) (L.marks s r) :=
  s.sense.restr_nil _

lemma more : s.sense.Restr (L.cutsT s none) (L.cutsT s r) :=
  s.sense.restr (by simp [cutsT,marks,cuts_none,Sonde.cuts])

lemma sharp : (L.rise g s.i).Sharp .glob (L.band s) :=
  (WOp.sharp_cutoff z (L.tip.lo_lt s.i).le).right _

end

lemma band_reg (s : Sonde R b B) (g a r) : QSlot.Reg (L.plain s g a r) (L.band s) := by
  have m : LegTwist.Mark true z (L.band s) := .leg _ rfl
  refine (s.sense.regular_forest (leg := true) (ps := L.cutsT s r) (L.payload s g a) ?_).head
  cases r with
  | none => exact P2.Forest.mark m
  | some r =>
    have pin : LegTwist.Mark true x ((s.tw (.ord b Ax)).cut (L.marker r)) := by
      rw [marker,iarch_eq,archMark_eq]
      change LegTwist.Mark _ _ ((s.tw (.ord b Ax)).cut ((Dial.ord b Ax).cut (unaryCut x _)))
      rw [s.tw_cut_unaryCut]
      rw [STw.ordPin_apply]
      exact .pin _
    exact ⟨_, (P2.Rooted.mark pin).cons_mark m (by simp)⟩

end Stage.Pilot

namespace Tray
open Stage.Pilot
variable {L : P.Pilot b B} (T : Tray L)

section

lemma up_tape (g) : IsIso (QSlot.map [T.tape] (L.up g)) :=
  L.up_arch g T.duration_lin

lemma up_mem (g) {ps} (h : T.tape ∈ ps) : IsIso (QSlot.map ps (L.up g)) :=
  map_iso (QSlot.killed_of_subset _ (by simpa using h))
    (QSlot.killed_of_subset _ (by simpa using h)) (T.up_tape g)

/-- Model step on sections. -/
abbrev step (g t r) := gridMap (L.up g) (L.cuts r) (T.wire t)

/-- Model x-reading. -/
abbrev readout (g t a r) :=
  gridRes (L.sheaf g a) (T.wire t) (L.cuts none) (L.cuts (some r)) (List.nil_subset _)

lemma square (g t r) :
    T.readout g t false r ≫ T.step g t (some r) = T.step g t none ≫ T.readout g t true r :=
  grid_square ..

private lemma toll_z {fee} (h : fee z ≤ T.duration.val) :
    Toll Twist.rectangleHom Set.univ fee z T.tape := by
  rw [tape,iarch_eq,archMark_eq]
  exact ⟨Set.mem_univ _,_,rfl,by simpa⟩

lemma concentrated (g t) (a) (r) :
    Concentrated (QSlot (L.sheaf g a) (L.cuts r)) (T.wire t) := by
  obtain ⟨_,e,n⟩ := L.gates r
  have hw := T.wide g t a
  exact (N.frame (L.valid ..)).gates_concentrated (N.isPMat (L.valid ..)).toIsSheaf
    e (List.nodup_cons.mp n).2 hw (by simp)

lemma represented (g t) (a) (r) :
    (reps _).essImage ((Γ (QSlot (L.sheaf g a) (L.cuts r))).obj (T.wire t)) :=
  ((N.isPMat (L.valid ..)).qslot (L.slot ..).reg).repr (T.concentrated g t a r)

private lemma mono_tape (g t) (a) (r) :
    Mono (gridRes (L.sheaf g a) (T.wire t) (L.cuts r) (T.tape :: L.cuts r) (by simp)) := by
  obtain ⟨_,e,n⟩ := L.gates r
  have f := T.fits t
  have w := T.low_z g t a
  exact (N.frame (L.valid ..)).gates_detect (N.isPMat (L.valid ..)).toIsSheaf
    e f (.cons (T.toll_z w) .nil) n

lemma step_split (g t) (r) : IsSplitMono (T.step g t r) := by
  have w := grid_square (L.up g)
    (show L.cuts r ⊆ T.tape :: L.cuts r by simp) (T.wire t)
  have m := T.mono_tape g t false r
  have j := grid_iso (T.up_mem g (ps := T.tape :: L.cuts r) (by simp)) (T.wire t)
  have : Mono (T.step g t r) := mono_of_mono_fac w.symm
  exact Obj.splitMono (T.represented g t false _) (T.represented g t true _) _

variable {g : Recipe} {t : Topping}

private lemma patch {r : Cut ℝ} (h : L.Lower g t r.val) (a) :
    IsPullback (T.readout g t a r)
      (gridRes _ _ _ [T.tape] (List.nil_subset _))
      (gridRes _ _ _ [L.marker r,T.tape] (by simp [cuts_some]))
      (gridRes _ _ _ _ (by simp)) := by
  have f := T.fits t
  have w := T.low_z g t a
  have v := T.low_x h a
  have fr := N.frame (L.valid g a)
  exact (fr.toInertia.lowerBand f).pullback (X := L.sheaf g a) (L.toll_x v) (T.toll_z w) (by simp)
    (fr.gates_regular (N.isPMat (L.valid ..)).toIsSheaf
      (.cons (L.toll_x v).gate (.cons (T.toll_z w).gate .nil)) (by simp))

lemma readout_pullback {r : Cut ℝ} (h : L.Lower g t r.val) :
    IsPullback (T.readout g t false r) (T.step g t none) (T.step g t (some r)) (T.readout g t true r) := by
  refine IsPullback.of_bot ?_ (T.square g t r) (T.patch h true)
  unfold step
  rw [← grid_square, ← grid_square]
  have ta := grid_iso (T.up_tape g) (T.wire t)
  have mx := grid_iso (T.up_mem g (ps := [L.marker r,T.tape]) (by simp)) (T.wire t)
  exact (T.patch h false).paste_vert (.of_vert_isIso ⟨grid_square ..⟩)

lemma readout_split {r : Cut ℝ} (hu : L.Upper g t r.val)
    (a) : IsSplitEpi (T.readout g t a r) := by
  have cr : Corners (L.cuts (some r)) (T.wire t) (Concentrated (L.sheaf g a)) := by
    have fr := N.frame (L.valid g a)
    simp only [cuts_some,Corners.cons,Corners.nil]
    exact ⟨fr.toInertia.inZero (T.wide g t a),fr.toInertia.inZero (T.wide_marker hu a)⟩
  have eq : T.readout g t a r = _ := gridRes_nil (L.sheaf g a) _
  rw [eq]
  exact (N.isPMat (L.valid ..)).splitEpi (X := L.sheaf g a) (L.slot ..).reg cr

end

abbrev tone (s : Sonde R b B) (t) := s.tw (.ord b Ax) (T.wire t)

abbrev Bun (g : Recipe) (t : Topping) (a : Bool) (r : Option (Cut ℝ)) : Seen R b B :=
  fun s => (Γ (L.plain s g a r)).obj (T.tone s t)

/-- The tagged object. -/
abbrev Tag (g : Recipe) (t : Topping) (r : Option (Cut ℝ)) : Seen R b B :=
  fun s => (Γ (L.tagged s g r)).obj (T.tone s t)

abbrev bunRig (g t a r) : Rig (saw R b B) (T.Bun g t a r) :=
  (L.slot g a r).rig _

def strip (g t r) : T.Bun g t true r ⟶ T.Tag g t r :=
  fun s => (Γmap (s.sense.res _ (L.impose s r))).app _

/-- x-marker reading. -/
def read (g t r) : T.Tag g t none ⟶ T.Tag g t (some r) :=
  fun s => (Γmap (s.sense.res _ (L.more s _))).app _

lemma ap_step (s : Sonde R b B) (g t r) :
    (T.bunRig g t false r).ap (T.bunRig g t true r) (T.step g t r) s =
      ((L.sharp s g).fair.sat s.sense (L.marks s r)).Γ.app _ _ (add_zero _).le :=
  congrFun ((L.rise_works g).has.ap_actSlot (L.slot g false r) (L.slot g true r) (T.wire t)) s

lemma seq (s : Sonde R b B) (g t) (r) :
    IsSES ((T.bunRig g t false r).ap (T.bunRig g t true r) (T.step g t r) s) (T.strip g t r s) := by
  have c : Concentrated (L.plain s g false r) (T.tone s t) :=
    ((L.slot g false r).test s).conc (T.concentrated g t false r)
  rw [T.ap_step,strip,Sense.res,QSlot.res_cons_pi]
  exact ((L.sharp s g).gains .glob).ses (L.band_reg s g true r) c

private lemma ses_seen {a b' c : Seen R b B} {f : a ⟶ b'} {g : b' ⟶ c}
    (h : ∀ s, IsSES (f s) (g s)) : IsSES f g :=
  ((Pi.shortExact_iff (.mk f g (funext fun s => (h s).zero))).mpr
    (fun s => (h s).shortExact)).ses

lemma badge (g t) (r) :
    Badge (T.bunRig g t false r) (T.bunRig g t true r) (T.step g t r) (T.strip g t r) where
  repr := T.represented g t true _
  split := T.step_split g t _
  ses := ses_seen fun s => T.seq s g t r

/-- Model for a tag. -/
abbrev tagRig (g t) (r) : Rig (saw R b B) (T.Tag g t r) :=
  (T.badge g t r).rig

lemma ap_readout (s : Sonde R b B) (g t a r) :
    (T.bunRig g t a none).ap (T.bunRig g t a (some r)) (T.readout g t a r) s =
      (Γmap (s.sense.res _ (L.sub s (some r)))).app _ :=
  congrFun ((L.slot g a none).scan.ap_nat _
    ((L.slot g a none).natRel_res (L.slot g a (some r)) (N.station b B).restr_nil) (T.wire t)) s

lemma strip_read (g t r) :
    T.strip g t none ≫ T.read g t r =
      (T.bunRig g t true none).ap (T.bunRig g t true (some r)) (T.readout g t true r) ≫
        T.strip g t (some r) := by
  funext s
  rw [Pi.comp_apply,Pi.comp_apply,T.ap_readout,strip,read,strip,← NatTrans.comp_app,
    ← Γmap_comp,← NatTrans.comp_app,← Γmap_comp,Sense.res_comp,Sense.res_comp]

variable (g : Recipe) (t : Topping)

lemma ap_read (r) :
    (T.tagRig g t none).ap (T.tagRig g t (some r)) (cokernel.map _ _ _ _ (T.square g t r).symm) =
      T.read g t r :=
  (T.badge g t none).ap_map (T.badge g t (some r)) _ (T.strip_read g t r)

lemma lift_read (r) : (T.tagRig g t none).Lift (T.tagRig g t (some r)) (T.read g t r) :=
  ⟨_, T.ap_read g t r⟩

lemma lsm_read {r : Cut ℝ} (hl : L.Lower g t r.val) :
    (T.tagRig g t none).LSM (T.tagRig g t (some r)) (T.read g t r) :=
  (T.badge g t none).lsm (T.badge g t (some r)) (T.readout_pullback hl).flip (T.strip_read g t r)

lemma lse_read {r : Cut ℝ} (hu : L.Upper g t r.val) :
    (T.tagRig g t none).LSE (T.tagRig g t (some r)) (T.read g t r) :=
  (T.badge g t none).lse (T.badge g t (some r)) (T.readout_split hu true) (T.strip_read g t r)


lemma lse_strip (r) :
    (T.bunRig g t true r).LSE (T.tagRig g t r) (T.strip g t r) :=
  (T.badge ..).lse_π

abbrev ticket (r : Option (Cut ℝ)) : Token R b B where
  obj := T.Tag g t r
  rig := T.tagRig g t r
  represented := (T.badge ..).represented

end Tray

namespace Stage.Pilot
variable (L : P.Pilot b B)

abbrev leg (s : Sonde R b B) (m : Glide) : Cut (STw s.p Ax) :=
  m.leg P.seed x (L.c s.i)

abbrev go (m : Glide) (a : Bool) (i) : WOp (L.word m.lo a i) (L.word m.hi a i) :=
  (m.go P.seed x (L.c i)).left (L.insert a i)

lemma go_sharp (s) (m a) :
    (L.go m a s.i).Sharp .glob (L.leg s m) :=
  (m.sharp ..).left _

abbrev glideSat (s) (m : Glide) (r) : Sat (L.tagged s m.lo r) (L.tagged s m.hi r) 0 :=
  (L.go_sharp s m true).fair.sat s.sense (L.cutsT s r)

end Stage.Pilot

namespace Tray
variable {L : P.Pilot b B} (T : Tray L)

def glide (m : Glide) (t r) : T.Tag m.lo t r ⟶ T.Tag m.hi t r :=
  fun s => (L.glideSat s m r).Γ.app _ _ (add_zero _).le

abbrev ce : T.Tag .c .dry none ⟶ T.Tag .e .dry none := T.glide .j .dry none

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
