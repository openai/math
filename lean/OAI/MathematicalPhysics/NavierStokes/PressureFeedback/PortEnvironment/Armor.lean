module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FiveLaunchesForRightInversion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Receipt
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Beacon.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Thicken

/-!
# Thick armor for beacons; time window
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment


section

open MovingDomain Analysis.AsymptoticField StressInverse Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

def Launch.site : Launch → 𝓡
  | .Ghost | .Proto => 2.5
  | .Duo | .Strip => 6.22
  | .K => 6.43

/-- Temporal rate for the thick mask bounds. -/
def visor (t : Tier) := t.fee 307 337 541

def latch (t : Tier) := t.fee 307 433 541
def bustle (t : Tier) := t.which (latch t) (latch t) (Real.exp (4 * p.B 800))

def thick (t : Tier) : MovingDomain.Sheet ST :=
  ⟨univ, fun _ => {v | ‖v.1‖ ≤ (visor t)⁻¹ ∧ ‖cap (latch t) (bustle t) v.2‖ ≤ 1}⟩

def watch := Icc (Slot.phi 0.001) (Slot.phi 0.40)

structure Temper (t : Tier) (m : Stress) : Prop where
  loan : MovingDomain.LineExtensionBound (thick t) m t.G
  dated : MovingDomain.LineExtensionBound (thick t) (MovingDomain.dot m) t.G

structure Armor (d : ProbeBudget) (χ : AsymptoticVector3 → 𝓡)
    (m : Stress) : Prop extends Temper d.tier m where
  anchor (i) : Temper d.tier (d.anchored i m)
  support {q} : m q ≠ 0 → q.1 ∈ watch ∧ (if d.tier = .K then 0.74 else 3 / 4) ≤ χ q.2
  symm (q) : (m q).IsSymm
  trace (q) : (m q).trace = 0
  plane : d.tier ≠ .K → ∀ q, m q *ᵥ (MovingDomain.frame d.Y q *ᵥ O2.spin q.2) = 0

open Material

/-- Masks readily available. -/
def Loaded [Farm] (L : Launch) (d : ProbeBudget) : Prop :=
  ∀ χ, Beacon.Station L.site χ →
    ∃ m, d.Masked m ∧ ∀ i, Armor d χ (m i)

end

/-!
## Beacon dates

Common window used for mask installation and beacon purchases.
Written in slot time one return forward. `watch` is a closed window
containing even the mask's taper. The signal bracket lies strictly
inside it. `scan` adds a margin for day and tower estimates.
-/

namespace Watch

open Analysis.AsymptoticField Ports Set Slot
open HarmonicTransfer (FarApart)
open scoped FastCol

variable [Scale] [p : Params]
variable {t : 𝓡}

abbrev openTime := phi 0.001
abbrev shutTime := phi 0.40

abbrev margin := (Real.exp (p.B 300))⁻¹

def scan : Set 𝓡 := thicken margin watch

omit [Scale] in
lemma margin_pos : 0 < margin := inv_pos.mpr (Real.exp_pos _)

omit [Scale] in
lemma margin_eq : margin = sharpMargin := (Real.exp_neg _).symm

lemma watch_scan : watch ⊆ scan := subset_thicken margin_pos

lemma scan_region : OpenRep scan :=
  openRep_thicken_Icc margin_pos ..

lemma scan_ord : scan.OrdConnected :=
  ordConnected_thicken ordConnected_Icc

lemma scan_near (ht : t ∈ scan) {s} (hs : ‖s - t‖ < margin) : s ∈ scan :=
  mem_thicken_of_close ht hs

omit p in
lemma scan_ab : openTime < shutTime := phi_strictMono (by norm_num)

lemma scan_a : openTime ∈ scan := watch_scan ⟨le_rfl, scan_ab.le⟩
lemma scan_b : shutTime ∈ scan := watch_scan ⟨scan_ab.le, le_rfl⟩

/-! ## Position and reach -/

abbrev gap := (‖HarmonicTransfer.Nscl‖ ^ 2)⁻¹

omit p in
/-- A rational buffer, measured on the return pass. -/
lemma phi_gap {s : 𝓡} (h : s + 0.0001 ≤ t) :
    phi s < phi t ∧ gap ≤ ‖phi t - phi s‖ := by
  refine ⟨phi_strictMono ((lt_add_of_pos_right _ (by norm_num)).trans_le h), ?_⟩
  rw [phi_sub_phi, norm_div, norm_pow]
  have e := norm_mono (by norm_num) (le_sub_iff_add_le'.mpr h)
  norm_num at e
  exact (one_div _).symm.trans_le (div_le_div_of_nonneg_right e (sq_nonneg _))

variable [FarApart]

private lemma bracket (ht : t ∈ scan) : t ∈ Ioo (phi 0) (phi 0.5) := by
  obtain ⟨s, hs, e⟩ := ht
  have l : Fringe margin openTime t := Fringe.of_le hs.1 (.ball' e)
  have u : Fringe margin t shutTime := (Fringe.ball e).trans_le hs.2
  have m : margin ≤ gap := by tfast
  have lo := phi_gap (s := 0) (t := 0.001) (by norm_num)
  have hi := phi_gap (s := 0.40) (t := 0.5) (by norm_num)
  exact ⟨l.lower lo.1 (m.trans lo.2), u.upper hi.1 (m.trans hi.2)⟩

lemma tower : scan ⊆ Icc (phi 0) (phi 0.5) :=
  fun _ ht => Ioo_subset_Icc_self (bracket ht)

lemma scan_slot (ht : t ∈ scan) :
    1 < t ∧ t < last ∧ gap ≤ reach t := by
  have b := bracket ht
  have hi := phi_gap (s := 0.5) (le_trans (by norm_num) one_lt_last.le)
  rw [phi_last] at hi
  rw [phi_zero] at b
  exact ⟨b.1, b.2.trans hi.1,
    hi.2.trans (norm_le_reach (sub_nonneg.mpr hi.1.le) (sub_le_sub_left b.2.le _))⟩

lemma scan_exposed : scan ⊆ exposure :=
  fun _ ht => ⟨Icc_subset_hours ⟨le_trans zero_le_one (scan_slot ht).1.le,
    (scan_slot ht).2.1.le⟩, Or.inl (scan_slot ht).1.le⟩

/-! ## Signal bracket -/

variable {D : Dial}

abbrev high (D : Dial) := phi (D.stop - spacer / 2)

private lemma scan_high (h : D.OK) :
    D.stop - spacer / 2 ∈ Icc 0.1 0.36 := by
  have s : spacer ≤ 0.1 :=
    (col_lt (by norm_num) (by norm_num; tfast)).le
  have pos : 0 < spacer := cpowN_pos _
  have u := half_pos pos
  exact ⟨le_trans (by norm_num) (sub_le_sub h.stop.1 ((half_le_self pos.le).trans s)),
    (sub_le_self _ u.le).trans h.stop.2⟩

lemma signal_gaps (h : D.OK) :
    openTime < StressInverse.low ∧ StressInverse.low ≤ high D ∧ high D < shutTime ∧
    gap ≤ ‖StressInverse.low - openTime‖ ∧ gap ≤ ‖high D - shutTime‖ := by
  have l := phi_gap (s := 0.001) (t := 0.0034) (by norm_num)
  have u := phi_gap (t := 0.40) (le_trans (add_le_add (scan_high h).2 le_rfl) (by norm_num))
  exact ⟨l.1, phi_mono (le_trans (by norm_num) (scan_high h).1), u.1, l.2,
    by rw [norm_sub_rev]; exact u.2⟩

end Watch

end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes
