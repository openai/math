module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCalendarAlive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Rates

/-!
# Low servo: setup (Cg and autonomous version)

Programming and using the tape. A writing job (lane at a source stack)
writes the tape of a future stack (the destination). Neighboring stacks
write together on short overlaps, with a special high-degree right factor.
The waveforms to write are predetermined Schwartz pages acted on by Weyl
rows; this gives considerable freedom to program these pages.

In the design problem we work with a nominal solution plus a small
variation, and will solve first-order matching equations on Weyl words
to high accuracy. Telemetry by the absorber gives dynamic coefficients
in the equations. In particular, getting this part right means solving
the programmer problem **once**, independent of what small forcing will
later be put on the system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Param Cal Weyl
open scoped Matrix.Norms.Elementwise

abbrev TT := Fin 2
abbrev EndW := WOp TT TT

/-- The low fields we keep track of: perturbation of the
station body (after scale convention) and indirect indicial word.
For the latter use instantaneous origins. -/
abbrev Pair := Fld × (ℝ → WOp EAlg.SymIx TT)

/-- Station playback. The film is the actual waveform, not a
primitive; `wake` gives the response to perturbing the tape by
words acting on these pages. `fuel` gives the response to a cycle's
worth of forcing. -/
class Playback where
  rates : Hy (Plate → Frame.Rates)
  film : Hy (Plate → Page)
  wake : Hy (Plate → (ℤ → EndW) →ₗ[ℝ] Pair)
  fuel : Hy (Plate → ℤ → Fld →ₗ[ℝ] Pair)

export Playback (rates film wake fuel)

/-- Sensor readings. -/
class Meter where
  hear : Hy (ℤ → Lane → Fld → ℝ)

export Meter (hear)

/-- Lane columns and receiving tables, in words. Index by source
stack and use origin at destination. Subscript 0 for nominal,
1 for variation. On the sending side the rows (programs) are still
to right-compose; on the receiving side the direct change of tape
is still to be added. -/
class Tables where
  send0 : Hy (ℤ → Lane → WOp TT Unit)
  send1 : Hy (ℤ → Lane → Fld →ₗ[ℝ] WOp TT Unit)
  recv0 : Hy (ℤ → EndW)
  recv1 : Hy (ℤ → Pair →ₗ[ℝ] EndW)

export Tables (send0 send1 recv0 recv1)

/-- Row programs, one per writing job (even when writing many
pages). Origin at destination. -/
class Program where
  row : Hy (ℤ → Lane → WOp Unit TT)

export Low.Program (row)

/-! ## Calendar -/

def active : Hy (Finset Lane) := lanes laneN laneR

def dest : Hy (ℤ → ℤ) := fun i => i + m
def src : Hy (ℤ → ℤ) := fun k => k - m

def focus [Device] : Hy (ℝ → Plate) := fun t => cal.label (cal.cycle t)

section

variable [Device]

/-- Left edge. -/
def edge : Hy (ℤ → ℝ) := fun k => cal.time (cal.stackCycle k)

def origin : Hy (ℤ → ℝ) := fun i => edge (dest i)

def start : Hy (ℤ → ℝ) := fun i => cal.time (cal.write i)

def stop : Hy (ℤ → ℝ) := fun i => cal.time (cal.check i)

def ear : Hy (ℤ → Lane → ℝ) := fun i l => cal.time (readBeg i l)

def fringes : Hy (ℤ → ℕ) :=
  fun k => Nat.sqrt (cal.stackCycles (cal.yearOfStack k)) / 2

def lo : Hy (ℤ → ℤ) :=
  fun k => cal.stackCycle k - fringes (k-1)

def hi : Hy (ℤ → ℤ) :=
  fun k => cal.stackCycle k + fringes k

/-- Pages served for destination k including overlaps at either end. -/
def pages : Hy (ℤ → Finset ℤ) :=
  fun k => Finset.Ico (lo k) (hi (k+1))

def trio : Hy (ℤ → Finset ℤ) :=
  fun p =>
    let k := cal.stackOfCycle p
    Finset.Icc (k-1) (k+1)

end

/-! ## Overlap assignment

Write the assignment as the difference of two operator-valued
steps (so summing over stacks gives identity). On the overlap use a
large longitudinal shift; different tokens meeting there will be
distinguishable. We operate at page origins so transport this shift
from edge to page.
-/

def notch : Hy EndW := WOp.letter TT (Mono.long shiftOrder)

def share [Device] [Playback] : Hy (Plate → ℤ → ℤ → EndW) :=
  fun z k p =>
    if p < lo k then 0 else if p < hi k then
      (rates z).move (cal.time p - edge k) notch else 1

def assign [Device] [Playback] : Hy (Plate → ℤ → ℤ → EndW) :=
  fun z k p => share z k p - share z (k+1) p

/-! ## Scalar pages for launch -/

def scalar [Device] [Playback] [Program] : Hy (ℤ → Lane → ℤ → Profile Unit) :=
  fun i l p =>
    let z := cal.labelStack i
    let r := (rates z).moveIn (cal.time p - origin i) (row i l)
    (r * assign z (dest i) p).act (film z)

/-! ## Playback -/

/-- Response to perturbation at one page. -/
def kick [Playback] : Hy (Plate → ℤ → EndW →ₗ[ℝ] Pair) :=
  fun z p => (wake z).comp (LinearMap.single ℝ (fun _ => EndW) p)

/-- Response to perturbation coherently transported across **all** pages. -/
def shadow [Device] [Playback] : Hy (Plate → ℝ → EndW →ₗ[ℝ] Pair) :=
  fun z t => (wake z).comp (LinearMap.pi fun p => (rates z).move (cal.time p - t))

/-- Assigning perturbations, a word for each destination stack. -/
def Direct [Device] [Playback] : Hy (Plate → (ℤ → EndW) → ℤ → EndW) :=
  fun z x p => ∑ k ∈ trio p,
    ((rates z).move (cal.time p - edge k) (x k)) * assign z k p

/-- Finite excitations: the tape perturbations and the cycles to use forcing on. -/
structure Book where
  pages : ℤ → EndW
  forces : Finset ℤ

def play [Playback] : Hy (Plate → Fld → Book → Pair) :=
  fun z R bk => wake z bk.pages + ∑ p ∈ bk.forces, fuel z p R

/-! ## Readability

Test slice by slice in the full chamber disk; in particular even
when an actual reader needs some buffer, these conditions suffice.
The bands leave a generous margin too.
-/

@[upar_def] def ellDepth : Hy ℕ := giant 1248

section

variable [Device] [Scale]

def FldJet (k : Hy ℕ) (t a : Hy ℝ) (m : Hy Fld) : Prop :=
  ∀ x : Hy (V 4), InCh x → Ev (x 0 = t) → Jet k 0 a m x

def FldRead (t a : Hy ℝ) (m : Hy Fld) : Prop := FldJet kReader t a m

def PairRead (t a : Hy ℝ) (v : Hy Pair) : Prop :=
  FldRead t a v.1 ∧ Jet kReader 0 a v.2 t ∧ Ev ((v.2 t).depth ≤ ellDepth)

def earBand : Hy (ℤ → Lane → Set ℝ) :=
  fun i l => Set.Icc (ear i l - 10 * √L) (stop i + 10 * √L)

def shortBand : Hy (ℤ → Set ℝ) :=
  fun i => Set.Icc (start i - 10 * √L) (stop i + 10 * √L)

def Reads (i : Hy ℤ) (l : Hy Lane) (a : Hy ℝ) (m : Hy Fld) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ earBand i l) → FldRead t a m

def ReadsHere (i : Hy ℤ) (a : Hy ℝ) (v : Hy Pair) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ shortBand i) → PairRead t a v

/-- Admissible book at a window. -/
structure BookOk (c : Hy ℝ) (bk : Hy Book) : Prop where
  depth (p : Hy ℤ) : Ev ((bk.pages p).depth ≤ senseDepth)
  small (p : Hy ℤ) : ‖bk.pages p‖ ≲[sub] hh ^ (A - 90 : ℝ)
  near (p : Hy ℤ) : Ev (bk.pages p ≠ 0 ∨ p ∈ bk.forces) →
    Ev (|cal.time p - c| ≤ L^3)
  full (p : Hy ℤ) : NearTime c (cal.time p) → Ev (p ∈ bk.forces)

end

lemma ear_le [Device] : Ev (∀ i l, ear i l ≤ start i) := by
  filter_upwards [readBeg_lt] with _ hh i l
  apply cal.time_strictMono.monotone
  exact ((hh i l).trans ((cal.ending_lt_sense i l).trans (cal.sense_lt_write i l))).le

/-! ## Exact overlap identities -/

section

variable [UIdx]

@[simp] lemma dest_src (k : ℤ) : dest (src k) = k := sub_add_cancel _ _
@[simp] lemma src_dest (i : ℤ) : src (dest i) = i := add_sub_cancel_right _ _

variable [Device]

lemma lo_le (k : ℤ) : lo k ≤ cal.stackCycle k := sub_le_self _ (Int.natCast_nonneg _)

lemma le_hi (k : ℤ) : cal.stackCycle k ≤ hi k :=
  le_add_of_nonneg_right (Int.natCast_nonneg _)

lemma lo_hi (k : ℤ) : lo k ≤ hi k := (lo_le k).trans (le_hi k)

lemma hi_lo (k : ℤ) : hi k ≤ lo (k+1) := by
  unfold hi lo fringes
  rw [cal.stackCycle_add_one, add_sub_cancel_right]
  have := Nat.sqrt_le_self (cal.stackCycles (cal.yearOfStack k))
  omega

lemma prev_le_lo (k : ℤ) : cal.stackCycle (k-1) ≤ lo k := by
  simpa using (le_hi (k-1)).trans (hi_lo (k-1))

lemma hi_le_next (k : ℤ) : hi k ≤ cal.stackCycle (k+1) :=
  (hi_lo k).trans (lo_le _)

lemma mem_pages {k p : ℤ} :
    p ∈ pages k ↔ lo k ≤ p ∧ p < hi (k+1) :=
  Finset.mem_Ico

lemma trio_of_mem {k p : ℤ} (h : p ∈ pages k) : k ∈ trio p := by
  obtain ⟨ha, hb⟩ := mem_pages.mp h
  have := cal.le_stackOfCycle_iff.mpr ((prev_le_lo k).trans ha)
  have := cal.stackOfCycle_lt_iff.mpr (hb.trans_le (hi_le_next _))
  apply Finset.mem_Icc.mpr
  omega

lemma card_trio (p : ℤ) : (trio p).card = 3 := by
  unfold trio
  rw [Int.card_Icc]
  omega

variable [Playback] (z : Plate) {k p : ℤ}

lemma share_early (h : p < lo k) : share z k p = 0 := ite_eq_left h

lemma share_late (h : hi k ≤ p) : share z k p = 1 := by
  rw [share, ite_eq_right (not_lt.mpr ((lo_hi _).trans h)), ite_eq_right (not_lt.mpr h)]

lemma share_on (h : lo k ≤ p) (g : p < hi k) :
    share z k p = (rates z).move (cal.time p - edge k) notch := by
  rw [share, ite_eq_right (not_lt.mpr h), ite_eq_left g]

lemma assign_zero (h : p ∉ pages k) : assign z k p = 0 := by
  rw [assign, sub_eq_zero]
  rw [mem_pages] at h
  rcases lt_or_ge p (lo k) with e | e
  · rw [share_early _ e, share_early _ (e.trans_le ((lo_hi _).trans (hi_lo _)))]
  · have g := le_of_not_gt (fun g => h ⟨e, g⟩)
    rw [share_late _ g, share_late _ ((hi_lo _).trans ((lo_hi _).trans g))]

lemma assign_left (h : lo k ≤ p) (g : p < hi k) :
    assign z k p = (rates z).move (cal.time p - edge k) notch := by
  rw [assign, share_on _ h g, share_early _ (g.trans_le (hi_lo k)), sub_zero]

lemma assign_right (h : lo (k+1) ≤ p) (g : p < hi (k+1)) :
    assign z k p = 1 - (rates z).move (cal.time p - edge (k+1)) notch := by
  rw [assign, share_on _ h g, share_late _ ((hi_lo k).trans h)]

lemma assign_mid (h : hi k ≤ p) (g : p < lo (k+1)) : assign z k p = 1 := by
  rw [assign, share_late _ h, share_early _ g, sub_zero]

lemma sum_assign (p : ℤ) : ∑ k ∈ trio p, assign z k p = 1 := by
  let j := cal.stackOfCycle p
  have ht : trio p = {j-1, j, j+1} := by
    change Finset.Icc _ _ = _
    ext
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h : hi (j-1) ≤ p :=
    (hi_le_next _).trans (by rw [sub_add_cancel]; exact cal.stackCycle_le p)
  have g : p < lo (j+1+1) :=
    (cal.lt_stackCycle_add_one p).trans_le ((le_hi _).trans (hi_lo _))
  rw [ht, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  rw [assign, sub_add_cancel, assign, assign, share_late _ h, share_early _ g, sub_zero,
    sub_add_cancel, sub_add_cancel]

end

section

variable [UIdx]

lemma depth_notch : notch.depth ≤ shiftOrder := by
  refine (WOp.depth_letter _).trans ?_
  simp

variable [Device] [Playback] (z : Plate)

lemma depth_share (k p : ℤ) : (share z k p).depth ≤ shiftOrder := by
  unfold share
  split
  · simp
  split
  · simpa using depth_notch
  · simp

lemma depth_assign (k p : ℤ) : (assign z k p).depth ≤ shiftOrder :=
  WOp.depth_sub_le (depth_share ..) (depth_share ..)

lemma depth_direct (x : ℤ → EndW) (h : ∀ k, (x k).depth ≤ rowDepth) (p : ℤ) :
    (Direct z x p).depth ≤ senseDepth :=
  WOp.depth_sum_le fun k _ =>
    (WOp.depth_mul_le ..).trans
      (Nat.add_le_add (by simpa using h k) (depth_assign ..))

omit [Device] in
lemma kick_apply (p : ℤ) (Z : EndW) : kick z p Z = wake z (Pi.single p Z) := rfl

lemma shadow_apply (t : ℝ) (Z : EndW) :
    shadow z t Z = wake z (fun p => (rates z).move (cal.time p - t) Z) := rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low
