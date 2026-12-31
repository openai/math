module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Port
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.SealMasksAndLocalEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX.Column
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags

/-!
# Mast and calendar interfaces
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PressureCalendar
open Analysis.AsymptoticField Set
open PressureFeedback ChamberPackets.Cargo LocalProgram FrameRegistration Tests
open scoped FastCol

variable [Scale]

section
open ChamberPackets.VX
open Theater LocalProgram.Clock

variable [Params] [Theater] [Relay.Helm] [Clock]

/-- Size of positions and clearance. -/
def ClearAt (t : 𝓡) (y : AsymptoticVector3) : Prop :=
  ‖y‖ ≤ 1 ∧ (t ∈ cavity → ‖HarmonicTransfer.Slot.rStar‖ ≤ ‖y - HarmonicTransfer.Slot.center t‖)

/-- Sufficient clearance for singular wind regularity on Cargo paths. -/
class Caution : Prop where
  true_place : ∀ t ∈ scene.prefixTime, ∀ x ∈ scene.active, ∀ θ,
    ‖scene.actual.Y (t, x, θ)‖ ≤ 1
  virtual : ∃ b, ∀ t ∈ scene.g.sea b, ∀ x ∈ scene.g.W, ∀ θ,
    ClearAt t (scene.virtual.Y (t, x, θ))

/-- Also good positions at the Relay port. -/
class Clears : Prop where
  place : ∀ t ∈ across.span, ∀ x ∈ across.W, ClearAt t (here (t, x))
  start : 0 ≤ across.start
  finish : across.stop = PressureLaw.finish
  price : ∀ t ∈ skim.span, 1 ≤ Clock.weight t

variable [Cuts] [Weight]

/-- Dates and depth from Cargo meet IV test clocks. -/
class Dates : Prop where
  pivot : scene.pivot = tv.col
  enter : scene.enter = ti.col
  start : scene.g.start ≤ scene.pivot
  depth : ∀ t ∈ Icc ti right, D scene t.col = R13 t

variable [Anchor]

/-- Anchor from the ticket is the pressure parcel. -/
class Anchored : Prop where
  placed : ∀ t ∈ PressureLaw.span, parcel t = Anchor.p t

/-- The port stays inside the main seal; supplied for invoice. -/
class ClearsChart [HarmonicTransfer.Guard.Rooms] : Prop where
  times : scene.aft ⊆ HarmonicTransfer.Guard.dSpan
  here : ∀ t ∈ scene.aft, ∀ x ∈ scene.g.W, 0.9 ≤ HarmonicTransfer.Guard.Rooms.d t (here (t, x))

variable [Panelist]

/-- Receipts for activation and weather scenarios.
Unlike the weather cases, activation does not assert the validity:
to cast, clients need to supply the actual column as well. -/
class Captain : Prop where
  activate (k kv) {β} : LocalProgram.Play β (Fee 548) →
    Receipt scene here (.cast k kv (pulse β))
      (fun M => Clear scene M β 1 ∧ ∀ t ∈ Icc scene.pivot tailI, ‖out M t‖ ≤ (Fee 898)⁻¹)
  echo : Serves scene here .echo (fun _ => True)
  curb {a b} : AssayBounds.Sewn (D scene) ti tv a b →
    Serves scene here (.curb (slimWind b)) (fun _ => True)
  air {a b} : AssayBounds.Air a b →
    Serves scene here (.air (wideWind b)) (fun M => Clear scene M (-lp b) 1 ∧ QuietLP b 1)
  fire {a b m} : m ∈ Icc 0 1 → AssayBounds.Fire a b m →
    Serves scene here (.air (singWind b)) (fun M => Clear scene M 0 m)
  spray {a b} : AssayBounds.Spray tb a b →
    Serves scene here (.air (wideWind b)) (fun M => Clear scene M 0 1)
  wash {a b} : AssayBounds.Wash (D scene) tv a b →
    Serves scene here (.air (wideWind b)) (Washed scene)
  sleeve {a b} : AssayBounds.Sewn (D scene) tv right a b →
    Serves scene here (.air (slimWind b)) (Washed scene)

end

/-! ## Calendars -/

open ChamberPackets.VX Theater

theorem col_last : Age.last.col = PressureLaw.finish := Age.projectsTo_last.col

variable [Params]

theorem col_right : right.col = tailI := by
  rw [right, (Hyper.moderate_ofScientific ..).col_sub moderate_margin,
    Hyper.col_ofScientific, rep_margin.col]
  simp [tailI, PressureLaw.hand, PressureLaw.margin, sub_eq_add_neg]

private theorem launch (n : ℕ) [n.AtLeastTwo] :
    (0.30 - OfNat.ofNat n * margin).col = PressureLaw.hand (-OfNat.ofNat n) := by
  rw [(Hyper.moderate_ofScientific ..).col_sub
    ((Hyper.moderate_ofNat _).mul moderate_margin),
    (Hyper.moderate_ofNat _).col_mul moderate_margin, rep_margin.col,
    Hyper.col_ofScientific, Hyper.col_ofNat, PressureLaw.hand]
  rw [neg_mul, sub_eq_add_neg]

theorem start_fall : PressureLaw.start < fall.col :=
  (PressureLaw.hand_strictMono (by norm_num : (-8 : 𝓡) < -7)).trans_eq (launch 7).symm

theorem start_tail : PressureLaw.start < tailI := PressureLaw.hand_strictMono (by norm_num)

theorem tail_tail : AssayBounds.tail.col < tailI :=
  (launch 2).trans_lt (PressureLaw.hand_strictMono (by norm_num))

theorem tail_one : tailI < 1 := PressureLaw.hand_lt_one (by simp)
theorem start_one : PressureLaw.start < 1 := start_tail.trans tail_one
theorem tail_finish : tailI < PressureLaw.finish := tail_one.trans HarmonicTransfer.Slot.one_lt_last

theorem span_duration : PressureLaw.span ⊆ AssayBounds.duration :=
  Icc_subset_Icc_left PressureLaw.start_pos.le

theorem packed_off {l r : Tm} {b} (h : AssayBounds.Packed l r b) :
    EqOn b 0 (Ioo l.col r.col)ᶜ :=
  h.mono (compl_subset_compl.mpr (Ioo_subset_Ioo
    (le_add_of_nonneg_right (cpowN_pos _).le) (sub_le_self _ (cpowN_pos _).le)))

theorem packed_before {l r : Tm} {b} (h : AssayBounds.Packed l r b) {t} (ht : t ≤ l.col) :
    b t = 0 :=
  packed_off h (fun a => a.1.not_ge ht)

variable [Cuts] [Cuts.OK]

theorem b_start : tb.col < PressureLaw.start := by
  refine lt_of_le_of_lt (b := PressureLaw.hand (-100)) ?_ (PressureLaw.hand_strictMono (by norm_num))
  rw [← launch 100]
  exact moderate_tb.col_le ((Hyper.moderate_ofScientific ..).sub
    ((Hyper.moderate_ofNat _).mul moderate_margin)) Cuts.OK.b

variable [Relay.Helm] [Theater] [Weight] [Dates]

theorem pivot_b : scene.pivot ≤ tb.col :=
  Dates.pivot.trans_le (moderate_tv.col_le moderate_tb tv_lt_tb.le)

theorem pivot_start : scene.pivot < PressureLaw.start := lt_of_le_of_lt pivot_b b_start

abbrev splice := Icc scene.pivot tailI

omit [Cuts.OK] in
theorem splice_skim : splice ⊆ skim.span := Icc_subset_Icc Dates.start le_rfl
omit [Cuts.OK] in
theorem aft_across : scene.aft ⊆ across.span := Icc_subset_Icc Dates.start le_rfl

section
variable [Clock] [Clears]

section
omit [Cuts] [Weight]

omit [Theater] in
theorem across_duration : across.span ⊆ AssayBounds.duration :=
  Icc_subset_Icc Clears.start Clears.finish.le

omit [Theater] in
theorem skim_across : skim.span ⊆ across.span :=
  Icc_subset_Icc le_rfl (tail_finish.le.trans_eq Clears.finish.symm)

theorem splice_aft : splice ⊆ scene.aft :=
  Icc_subset_Icc le_rfl (tail_finish.le.trans_eq Clears.finish.symm)

end

omit [Clock] in
theorem skim_order : skim.start ≤ skim.stop :=
  Dates.start.trans (pivot_start.trans start_tail).le
theorem span_aft : PressureLaw.span ⊆ scene.aft := Icc_subset_Icc pivot_start.le Clears.finish.ge
theorem cavity_aft : cavity ⊆ scene.aft :=
  (Icc_subset_Icc start_one.le le_rfl).trans span_aft

end

theorem depth_prefix [Weight.OK] {t} (ht : t ∈ scene.prefixTime) : 1 ≤ D scene t := by
  have h : t ∈ Hyper.col '' uIcc ti tv := by
    rw [moderate_ti.image_col_uIcc moderate_tv, ← Dates.enter, ← Dates.pivot]
    exact Icc_subset_uIcc ht
  rw [uIcc_of_le ti_lt_tv.le] at h
  obtain ⟨t, h, rfl⟩ := h
  rw [Dates.depth _ (Icc_subset_Icc_right (tv_lt_tb.trans tb_lt_right).le h)]
  exact Weight.OK.depth_lo _

end StableCascade.PressureCalendar

end

end OAI.MathematicalPhysics.NavierStokes
