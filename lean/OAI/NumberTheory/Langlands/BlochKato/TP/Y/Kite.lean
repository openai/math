module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fir

/-!
# One- and two-axis boxes in little-pole contexts

With base width one, auxiliary pin increments ("wings"), critical-width
changes (signed), and the tray in which we read back a horizontal
congruence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {w : Widths} {x y z : ℕ}
  {h k h' k' ν : ℝ} {v : Place ℚ}

abbrev sky (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] :=
  Chart.little K

abbrev spanAt (w : Widths) (x : ℕ) (D : Costs K) :=
  (sky K).wide w (.inl x) D

theorem span_off {S : Finset Axis} {D : Costs K} (hD : On S D)
    (hx : Sum.inl x ∉ S) : spanAt w x D = w.b x := by
  rw [spanAt,Chart.wide,hD.gw _ hx, add_zero]
  rfl

theorem unit_rest {S : Finset Axis} {D : Costs K}
    (hD : On S D) (hw : ∀ i ∈ S, w.refWidth i = 1) :
    (sky K).rest w S D = 1 := by
  rw [← zero_add D, Chart.rest_add _ _ hD, Chart.rest_zero]
  exact Finset.prod_eq_one fun i hi => by rw [hw i hi, inv_one]

variable (K)

theorem perch_on {S : Finset Axis} (hx : Sum.inl x ∈ S) :
    On S (perch K x v h) := (on_tack K hx _).smul _

/-- Critical box for a pin and a seam. -/
def tandem (x y : ℕ) (v : Place ℚ) (h ν : ℝ) : Costs K :=
  perch K x v h + perch K y v ν

theorem tandem_on {S : Finset Axis} (hx : Sum.inl x ∈ S) (hy : Sum.inl y ∈ S) :
    On S (tandem K x y v h ν) :=
  (perch_on K hx).add (perch_on K hy)

theorem tandem_off (nx : x ≠ z) (ny : y ≠ z) :
    spanAt w z (tandem K x y v h ν) = w.b z :=
  span_off (S := {.inl x,.inl y}) (tandem_on K (by simp) (by simp)) (by simp [nx.symm,ny.symm])

theorem tandem_first (ne : x ≠ y) (hx : w.b x = 1) :
    spanAt w x (tandem K x y v h ν) = h := by
  rw [spanAt,tandem,Chart.wide_add,
    (perch_on K (Finset.mem_singleton_self _)).gw _ (by simp [ne]),add_zero]
  exact perch_wide K hx v h

theorem tandem_second (ne : x ≠ y) (hy : w.b y = 1) :
    spanAt w y (tandem K x y v h ν) = ν := by
  rw [tandem,add_comm]
  exact tandem_first K ne.symm hy

theorem tandem_vol (ne : x ≠ y) (hx : w.b x = 1) (hy : w.b y = 1)
    (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    (sky K).vol w (tandem K x y v h ν) = h*ν := by
  rw [Chart.vol_eq_rest _ _ {.inl x,.inl y},
    unit_rest (tandem_on K (by simp) (by simp)) (by simp [hx,hy]),
    one_mul, Finset.prod_insert (by simp [ne]), Finset.prod_singleton]
  change max (spanAt w x _) 0 * max (spanAt w y _) 0 = _
  rw [tandem_first K ne hx,tandem_second K ne hy,max_eq_left hh,max_eq_left hν]

/-- Critical tandem swallows the reference after an auxiliary increment. -/
theorem tandem_fly (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    0 ≤ tandem K x y v h ν + wake K x y v := by
  unfold tandem perch wake
  rw [add_add_add_comm, sub_smul h 1 (wing K x v), sub_smul ν 1 (wing K y v), one_smul, one_smul,
    sub_add_cancel, sub_add_cancel]
  exact add_nonneg (smul_nonneg hh (wing_nonneg ..)) (smul_nonneg hν (wing_nonneg ..))

variable {K} {D : Costs K}

/-- Comparison tray. -/
def tray (D : Costs K) (x y : ℕ) (v : Place ℚ) (h k ν : ℝ) :=
  D + (4*h) • wing K x v + (k+4*ν) • wing K y v

structure KiteRoom (D : Costs K) (x y : ℕ) (v : Place ℚ) (h k ν : ℝ) : Prop where
  start : D ≤ tray D x y v h k ν
  root : perch K x v h ≤ tray D x y v h k ν
  leaf : perch K y v k ≤ tray D x y v h k ν
  port : tandem K x y v (4*h) (4*ν) ≤ tray D x y v h k ν

theorem KiteRoom.make (hd : 0 ≤ D) (hh : 0 ≤ h) (hk : 0 ≤ k) (hν : 0 ≤ ν) :
    KiteRoom D x y v h k ν := by
  have i := wing_nonneg K x v
  have j := wing_nonneg K y v
  have ni := smul_nonneg (show 0 ≤ 4*h by positivity) i
  have nj := smul_nonneg (show 0 ≤ k+4*ν by positivity) j
  constructor <;> rw [tray, add_assoc]
  · exact le_add_of_nonneg_right (add_nonneg ni nj)
  · apply le_add_of_nonneg_of_le hd
    apply le_add_of_le_of_nonneg _ nj
    exact smul_le_smul_of_nonneg_right (by linarith) i
  · apply le_add_of_nonneg_of_le hd
    apply le_add_of_nonneg_of_le ni
    exact smul_le_smul_of_nonneg_right (by linarith) j
  · exact le_add_of_nonneg_of_le hd (add_le_add
      (smul_le_smul_of_nonneg_right (by linarith) i)
      (smul_le_smul_of_nonneg_right (by linarith) j))

theorem tray_first (ne : x ≠ y) :
    spanAt w x (tray D x y v h k ν) = spanAt w x D + 4*h := by
  simp only [spanAt,tray,Chart.wide_add,wing,sky,map_smul,gw_tack]
  simp [ne]

theorem tray_second (ne : x ≠ y) :
    spanAt w y (tray D x y v h k ν) = spanAt w y D + (k + 4*ν) := by
  simp only [spanAt,tray,Chart.wide_add,wing,sky,map_smul,gw_tack]
  simp [ne.symm]

theorem tray_off (nx : x ≠ z) (ny : y ≠ z) :
    spanAt w z (tray D x y v h k ν) = spanAt w z D := by
  simp only [spanAt,tray,Chart.wide_add,wing,sky,map_smul,gw_tack]
  simp [nx.symm,ny.symm]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
