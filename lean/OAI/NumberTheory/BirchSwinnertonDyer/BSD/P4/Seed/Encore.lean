module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Show

/-!
# Archimedean return

Read on W, and lift back via the short wire. Always preserves the
prefix (at chosen digit), inverts on short wire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed

open P2 P3 P3.Odd Log BSD.Bound _root_.CategoryTheory CategoryTheory Category Limits

variable {R : Realization} {p : Nat.Primes} {β B : ℝ}

namespace File

variable {a : Place ℚ} {A : Pane a} {F} (h : File p A F)
include h

lemma below : A.Below F := fun x hx => (h.aligned x hx).le

lemma pair : A.Matches F := fun x hx => h.aligned x (A.mem_region x hx)

end File

namespace Take

variable (k : Take R p β B)

abbrev pane (t) := AP k.u.lo t

lemma filed (t d) : File p (k.pane t) (k.E d) := by
  apply file
  intro x _
  simp [E,D,Backdrop.atDepth,Backdrop.pole,pRise,pane,AP]
  rw [PlaceOver.lab,Pole.uniform_inl,x.property,k.u.bg.finite]

  simp [Pole.atBase_apply,x.property]

lemma to_cut : k.u.lo ≤ k.u.cut :=
  (k.u.le_mass k.pos).trans (k.u.mass_le k.pos)
lemma to_hi : k.u.mass ≤ k.u.hi := (k.u.mass_le k.pos).trans k.u.detect

lemma tight : (k.E k.L).width = (k.pane k.u.cut).depth.width := by
  rw [width,pane,AP,Pane.width_band_depth,posPart_eq_self.mpr (sub_nonneg.mpr k.to_cut)]
  change _ = k.u.mass + k.L - _
  ring

variable [R.World]

abbrev band (t) := R.archL k.u.x k.v.m k.u.lo t
abbrev listen (t) : k.W ⟶ k.band t := k.note (k.pane t) k.pole
abbrev raster := k.v.raster p k.n
abbrev disk (t) (plus : Bool) : k.band t ⟶ k.band t :=
  k.raster.disk R k.u.x k.u.lo t plus
abbrev cut (b a) : k.band b ⟶ k.band a :=
  R.cropL k.u.x k.v.m k.u.lo b k.u.lo a

variable {a b : ℝ}

lemma disk_cut (le : a ≤ b) :
    k.disk b true ≫ k.cut b a = k.cut b a ≫ k.disk a true :=
  k.raster.disk_crop R k.u.x le_rfl le true

lemma listen_cut (le : a ≤ b) :
    k.listen b ≫ k.cut b a = k.listen a :=
  k.note_crop le_rfl le (k.filed b k.len).below


def read : k.W ⟶ k.band k.u.hi :=
  k.listen _ ≫ k.disk _ true

lemma range :
    imageSubobject (k.pinch ≫ (R.eye p k.n).map k.read) = k.u.V R k.P p k.n := by
  rw [Request.V,sheet_peek]
  exact congrArg (fun f => imageSubobject f) (k.v.beta_peek _ k.short k.fee (file_atDepth ..)
    (k.filed k.u.hi k.len) le_rfl)

lemma read_cut (le : a ≤ k.u.hi) :
    k.read ≫ k.cut k.u.hi a = k.listen a ≫ k.disk a true := by
  rw [read,assoc,disk_cut k le,← assoc,listen_cut k le]

abbrev replay0 : k.band k.u.cut ⟶ k.stack (k.E k.L) :=
  k.unwind (k.filed k.u.cut k.L).pair k.tight

abbrev replay : k.band k.u.cut ⟶ k.W :=
  k.replay0 ≫ k.up k.short_le

lemma replay_listen : k.replay ≫ k.listen k.u.cut = 𝟙 _ := by
  rw [replay, assoc]
  exact (congrArg (k.replay0 ≫ ·) (k.up_note k.short_le (k.filed k.u.cut k.len).below.fits)).trans
    (k.unwind_note _ _)


abbrev cropShort := k.cut k.u.hi k.u.cut

def rewind : k.band k.u.hi ⟶ k.W :=
  k.cropShort ≫ k.disk _ false ≫ k.replay

open Set

lemma tail : k.u.tail R k.v.m ≫ k.rewind = 0 := by
  rw [rewind, ← assoc,Request.tail,cropShort,cut,R.cropL_comp
    (inter_subset_left.trans (Ico_subset_Ico k.to_cut le_rfl)), R.cropL_zero, zero_comp]
  exact disjoint_left.mpr fun _ hx hy => not_lt_of_ge hx.1 hy.2

lemma disk_inv (t plus) {m} (le : m ≤ k.n) :
    (R.eye p m).map (k.disk t plus) ≫ (R.eye p m).map (k.disk t (!plus)) = 𝟙 _ :=
  k.raster.disk_inverse R k.u.x k.u.lo t plus le

lemma hold :
    (R.eye p k.n).map (k.up k.short_le) ≫ (R.eye p k.n).map (k.read ≫ k.rewind) =
    (R.eye p k.n).map (k.up k.short_le) := by
  have h := k.disk_inv k.u.cut true le_rfl
  simp only [Bool.not_true] at h
  rw [rewind,cropShort,← assoc k.read,read_cut k k.u.detect,assoc (k.listen _),
    Functor.map_comp,Functor.map_comp,Functor.map_comp,
    ← assoc ((R.eye p k.n).map (k.disk _ true)),h,id_comp,
    ← Functor.map_comp,← Functor.map_comp,listen]
  erw [k.up_note_assoc k.short_le (k.filed k.u.cut _).below.fits,
    replay,replay0,k.note_unwind_assoc]


lemma echo_short :
    (R.eye p k.n).map (k.rewind ≫ k.read ≫ k.cropShort) = (R.eye p k.n).map k.cropShort := by
  have h := k.disk_inv k.u.cut false le_rfl
  simp only [Bool.not_false] at h
  rw [rewind,cropShort,read_cut k k.u.detect,assoc,assoc, ← assoc k.replay,replay_listen,
    id_comp,Functor.map_comp,Functor.map_comp,h,comp_id]

lemma echo :
    (R.eye p k.n).map (k.rewind ≫ k.read ≫ k.u.head R k.v.m) =
      (R.eye p k.n).map (k.u.head R k.v.m) := by
  have hh : k.cropShort ≫ k.cut k.u.cut k.u.mass = k.u.head R k.v.m :=
    R.cropL_comp (inter_subset_right.trans (Ico_subset_Ico le_rfl (k.u.mass_le k.pos)))
  rw [← hh,← assoc k.read, ← assoc,Functor.map_comp,echo_short,Functor.map_comp]

end Take

namespace Show
open Batch

variable [R.World] (S : Show R p β B)

lemma disk {t} (h : Low t) (plus) :
    Safe (fun i => (S.take i).disk (t i) plus) :=
  Raster.tidy_disk R S.P.obj p (Batch.span small_lo h) poly pool_x _

lemma read :
    Safe (fun i => (S.take i).read) :=
  (S.note S.pole (arch_width small_lo small_hi)
    (fun i => ((S.take i).filed _ _).below.fits)).comp (S.disk small_hi true)


lemma replay : Safe (fun i => (S.take i).replay) :=
  (S.unwind (S.width S.small_L) (fun i => ((S.take i).filed _ _).pair)
    (fun i => (S.take i).tight)).comp (S.up S.pole (fun i => (S.take i).short_le))

lemma rewind : Safe (fun i => (S.take i).rewind) :=
  (S.crop (arch_width small_lo small_hi) (arch_width small_lo small_cut)).comp
    ((S.disk small_cut false).comp S.replay)

end Show

/-! ## Zero-prefix reading -/

namespace Take

variable (k : Take R p β B)

abbrev start (d) := - (k.u.bg.vals (.finite p) + d)
abbrev low := k.start k.len
abbrev slit := k.w.pane k.low

lemma fin (d) : File p (k.w.pane (k.start d)) (k.E d) := by
  apply file
  intro x _
  simp [Loom.pane,E,D,Backdrop.atDepth,Backdrop.pole,pRise,start]
  rw [PlaceOver.lab,Pole.uniform_inl,x.property]
  simp [Pole.atBase_apply,x.property]

abbrev archHead := k.pane k.u.mass
abbrev sub := k.pole - k.archHead.depth
lemma sub_le : k.sub ≤ k.pole := sub_le_self _ k.archHead.depth_nonneg

lemma sub_file : File p k.slit k.sub := by
  apply file
  intro x h
  rw [sub,Pole.sub_apply,k.archHead.depth_off,sub_zero]
  · exact (k.fin k.len).aligned x h
  · simp [PlaceOver.lab,x.property]

lemma dark : k.archHead.Blind k.sub :=
  (k.filed k.u.mass k.len).below.fits.blind


lemma sub_width : k.sub.width = k.len := by
  rw [sub,Pole.width_sub,pole,k.width,archHead,pane,AP,Pane.width_band_depth,
    posPart_eq_self.mpr (sub_nonneg.mpr (k.u.le_mass k.pos))]
  ring

lemma depth : k.slit.depth = pRise p k.len := by
  rw [slit,Loom.pane,Pane.band_depth,add_sub_cancel_left,posPart_eq_self.mpr k.w.h]

lemma tight_fin : k.sub.width = k.slit.depth.width := by
  rw [k.sub_width,k.depth]
  simp [pRise]

variable [R.World]

abbrev window (t) := k.slot (k.w.pane t)
abbrev paneIn := k.window k.low

abbrev flag : k.W ⟶ k.paneIn := k.note k.slit k.pole

def arm : k.paneIn ⟶ k.W :=
  k.unwind k.sub_file.pair k.tight_fin ≫ k.up k.sub_le

lemma arm_flag : k.arm ≫ k.flag = 𝟙 _ := by
  rw [arm,flag,assoc,k.up_note _ (k.fin k.len).below.fits,k.unwind_note]

lemma dark_read : k.note k.archHead k.sub = 0 := by
  rw [note,Pane.read_zero k.binary k.dark,Functor.map_zero]

lemma arm_head : k.arm ≫ k.listen k.u.mass = 0 := by
  change k.arm ≫ k.note k.archHead k.pole = 0
  rw [arm,assoc,k.up_note _ (k.filed k.u.mass k.len).below.fits,k.dark_read,comp_zero]


open Preadditive

def tune (f : k.paneIn ⟶ k.paneIn) : k.W ⟶ k.W :=
  𝟙 _ + (((k.flag ≫ f) - k.flag) ≫ k.arm)

lemma tune_flag (f) : k.tune f ≫ k.flag = k.flag ≫ f := by
  rw [tune,add_comp,id_comp,assoc,arm_flag,comp_id,add_sub_cancel]

lemma tune_head (f) : k.tune f ≫ k.read ≫ k.u.head R k.v.m = k.read ≫ k.u.head R k.v.m := by
  change k.tune f ≫ k.read ≫ k.cut _ _ = k.read ≫ k.cut _ _
  rw [read_cut k k.to_hi,tune,add_comp,id_comp,assoc,← assoc k.arm,arm_head,zero_comp,
    comp_zero,add_zero]

lemma tune_fix (f) (h : k.pinch ≫ (R.eye p k.n).map (k.flag ≫ f) =
      k.pinch ≫ (R.eye p k.n).map k.flag) :
    k.pinch ≫ (R.eye p k.n).map (k.tune f) = k.pinch := by
  rw [tune,Functor.map_add,CategoryTheory.Functor.map_id,comp_add,comp_id,
    Functor.map_comp,Functor.map_sub,← assoc,comp_sub,h,sub_self,zero_comp,add_zero]

end Take


namespace Show
open Batch

variable (S : Show R p β B)

lemma win_width (t : Batch β B → ℝ) : WidthOK bd (fun i => ((S.take i).w.pane (t i)).τ) :=
  S.stage.ok.width t

lemma sub : WidthOK bd (fun i => (S.take i).sub) :=
  width_of (S.small_len.congr (fun i => (S.take i).sub_width.symm))

variable [R.World]

lemma flag : Safe (fun i => (S.take i).flag) :=
  S.note S.pole (S.win_width _) (fun i => ((S.take i).fin _).below.fits)

lemma arm : Safe (fun i => (S.take i).arm) :=
  (S.unwind S.sub (fun i => (S.take i).sub_file.pair) (fun i => (S.take i).tight_fin)).comp
    (S.up S.pole (fun i => (S.take i).sub_le))

lemma tune {f} (h : Safe f) : Safe (fun i => (S.take i).tune (f i)) :=
  S.clean_W.add (((S.flag.comp h).sub S.flag).comp S.arm)

end Show


namespace Take

variable (k : Take R p β B)

/-- On the output of the window operation we look through
the depth just before the short tail. -/
abbrev lip := k.low + k.len - k.L

abbrev deep := Pane.band (.finite p) k.low k.lip

lemma deep_file : File p k.deep k.pole := by
  apply file
  intro x _
  simp [deep,pole,E,D,Backdrop.atDepth,Backdrop.pole,pRise,low,start]
  rw [PlaceOver.lab,Pole.uniform_inl,x.property]
  simp [Pole.atBase_apply,x.property]

lemma deep_depth : k.deep.depth = pRise p (k.len-k.L) := by
  rw [deep,Pane.band_depth,show k.lip-k.low = k.len-k.L from by unfold lip; ring,
    posPart_eq_self.mpr (sub_nonneg.mpr k.tall)]

lemma deep_width : k.deep.depth.width ≤ k.pole.width := by
  rw [k.deep_depth,k.width]
  simp [pRise]
  linarith [k.cash,k.u.le_mass k.pos]

lemma short_pole : k.E k.L = k.pole - k.deep.depth := by
  rw [k.deep_depth,pole,E,E,pRise,pRise,pRise,sub_smul]
  abel

open Preadditive
variable [R.World]

abbrev glance : k.paneIn ⟶ k.slot k.deep :=
  k.crop (.finite p) k.low (k.low+k.len) k.low k.lip


lemma short_ses : Rect.Ses (k.up k.short_le) (k.flag ≫ k.glance) := by
  have e : k.flag ≫ k.glance = k.note k.deep k.pole :=
    k.note_crop le_rfl (sub_le_self _ k.cash) (k.fin k.len).below
  rw [e]
  suffices ∀ {D} (le : D ≤ k.pole), D = k.pole - k.deep.depth →
      Rect.Ses (k.up le) (k.note k.deep k.pole) from this k.short_le k.short_pole
  rintro _ _ rfl
  exact (Lens.read_ses k.binary k.deep_file.pair.lens k.deep_width).map k.amp


lemma short_tune (f : k.paneIn ⟶ k.paneIn)
    (h : Van p.val ((R.eye p k.n).map (f ≫ k.glance))) :
    Van p.val ((R.eye p k.n).map (k.tune f) ≫
      (𝟙 _ - (R.eye p k.n).map (k.read ≫ k.rewind))) := by
  obtain ⟨g,e⟩ := (k.short_ses.map (R.eye p k.n)).desc
    (𝟙 _ - (R.eye p k.n).map (k.read ≫ k.rewind))
      (by rw [comp_sub,comp_id,k.hold,sub_self])
  rw [← e,← assoc, ← Functor.map_comp,← assoc,k.tune_flag,assoc,Functor.map_comp]
  exact Van.post (Van.pre h _) g

end Take
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
