module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Wall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Backend.Finish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.RunStep

/-!
# Running the compression script

Start with *any* stack meeting the initial invariants. Iterate the
power-trimming and rewrite steps according to the script, with
the number of rounds as prescribed by our schedule. Trim once more
to the final power budget. By the final energy and trace invariants
the resulting stack realizes an easy mixture of plates.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

open Clock
variable {p : Params} {b : Board} {τ K R M i X : ℕ} {P : Type} {s : Stack p P}
variable {d : ℕ} {u v : Checkpoint}

/-- At step count i one can reach from the initial stack s
a stack meeting the current invariants. -/
def Reach (b : Board) (τ : ℕ) (s : Stack p P) (i : ℕ) (u : Checkpoint) (X : ℕ) :=
  ∃ t, Safe b τ i t ∧ t.Met u X ∧ s.Near (6 * tick p - i) t

lemma Reach.zero (safe : Safe b τ 0 s) (met : s.Met u X) :
    Reach b τ s 0 u X :=
  ⟨s,safe,met,.refl _ _⟩

lemma Reach.reset (goal : u.Goal d) (h : Reach b τ s i u (radius p (X+1))) :
    Reach b τ s i (.base d) (radius p X) := by
  rw [radius,pow_succ',mul_assoc] at h
  obtain ⟨t,safe,met,near⟩ := h
  exact ⟨t,safe, ⟨met.degree.trans goal.1,fun _ => goal.reset (met.holds _)⟩, near⟩

section script
variable [Finite P] (w : Wall p b τ K R M)
include w

lemma Wall.advance (lo : base p ≤ X) (hi : X ≤ Clock.radius p (rounds p))
    (m : Script u v) (ready : m.Ready τ R M)
    (h : Reach b τ s i u X) (time : i + m.length ≤ τ * rounds p) :
    Reach b τ s (i + m.length) v X := by
  induction m generalizing i with
  | nil => simpa
  | cons r m ih =>
    rw [Script.length_cons,add_comm _ 1,←add_assoc] at time ⊢
    obtain ⟨bound,⟨k,ok⟩,rd⟩ := (Script.ready_cons r m).mp ready
    obtain ⟨t,safe,met,near⟩ := h
    apply ih rd _ time
    have d : Today b τ K R M i X t r k :=
      ⟨w.day ((Nat.le_add_right ..).trans time),lo,hi,bound,ok,safe,met⟩
    obtain ⟨t',safe',met',near'⟩ := d.step
    exact ⟨t',safe',met',(near.trans (near'.mono (by omega))).mono (by omega)⟩

lemma Wall.loop (m : Script (.base d) u) (ready : m.Ready τ R M) (goal : u.Goal d)
    (xr : X ≤ rounds p) (h : Reach b τ s i (.base d) (Clock.radius p X))
    (time : i + m.length * X ≤ τ * rounds p) :
    Reach b τ s (i + m.length * X) (.base d) (base p) := by
  induction X generalizing i with
  | zero => simpa [Clock.radius] using h
  | succ X ih =>
    rw [Nat.mul_succ,add_comm _ m.length,←add_assoc] at time ⊢
    apply ih ((Nat.le_succ X).trans xr) _ time
    apply Reach.reset goal
    refine w.advance ?_ ?_ m ready h (le_trans (Nat.le_add_right ..) time)
    · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) xr)

end script


/-! ## Final trim and mixture -/

abbrev capstone (s : Stack p P) := s.trim (10*p.c*p.E)

def endPower (s : Stack p P) (ω : (capstone s).Ω) : p.OutExp :=
  ⟨(capstone s).e ω, by
    have h : ((capstone s).e ω).natAbs ≤ 10*p.c*p.E := ω.prop
    exact ⟨by omega, by omega⟩⟩

lemma Stack.Met.final_volume (m : s.Met (.base d) (base p)) (ω) :
    (s.n ω).volume ≤ base p := by
  simpa using (s.n ω).volume_le (τ:=1) (m.holds ω) le_rfl (by simp [Checkpoint.base])

def endFee (p : Params) (b : Board) (τ i : ℕ) :=
  growth p τ i * toll b τ + b.tier 4

namespace Day
variable (y : Day p b τ K R M i)
include y

lemma fee : 4 * (endFee p b τ i + b.tier 110) ≤ p.compressCost := by
  have a : b.tier 4 ≤ toll b τ := b.tier_mono (by omega)
  have c : b.tier 110 ≤ toll b τ := b.tier_mono (by omega)
  unfold endFee
  trop [y.planner,y.ceiling,y.big,y.seedBig,y.seedPeak]

lemma traffic :
    2^(p.s+5) *
      (4 * (peak p ^ 3 * length p) * (p.portCount * (p.q * memBits p)) +
        2 * base p) ≤ p.T * p.P := by
  have x := y.finalCost
  rw [show p.s + 10 = p.s + 5 + 5 by omega,pow_add _ _ 5] at x
  have : 1 ≤ 2^(p.s+5) := Nat.pow_pos (by decide)
  trop [y.privateCost]

variable (h : Safe b τ i s) (m : s.Met (.base d) (base p))
include h

lemma task_rows : Nat.card s.log.V + 2 * Nat.card s.shape.CR ≤
    4 * (peak p ^ 3 * length p) := by
  have : Nat.card s.shape.CR ≤ peak p * length p :=
    (cell_rows_le _).trans (y.rows h)
  trop [y.storage h,y.big,y.seedBig,y.seedPeak]

include m

lemma near : s.Near (7 * tick p) (capstone s) :=
  (y.few_stack h).near_trim fun ω => by
    have := (m.final_volume ω).trans y.tick_lo
    rw [mul_assoc, ←tick]
    omega

lemma closing : Backend.Closing b (endFee p b τ i) (capstone s).log (capstone s).n where
  tasks := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (y.task_rows (s:=s) h))).trans y.tasks
  traffic ω := le_trans (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul_right _ (y.task_rows (s:=s) h))
      (Nat.mul_le_mul_left _ (m.final_volume ω.val)))) y.traffic
  tags := lt_of_le_of_lt (Nat.add_le_add_right
    (h.tags.trans (Nat.mul_le_mul_right _ y.ceiling)) _) y.header
  channels := by
    change 2 * s.shape.d + Nat.card s.Z + 1 ≤ _
    trop [h.degree,h.slots,y.ceiling,y.slots,y.big,y.seedBig,y.seedPeak]
  mem := y.mem
  width ω := y.width (s:=s) h ω.val
  wordStat := y.word.trans (Headroom.statCap p)
  room := y.room
  size := (y.small (s:=s) h).manageable
  logs := (y.logSmall (s:=s) h).trans (by board_size)
  pins := (h.pins.trans y.length_board).trans (by board_size)
  budget := y.fee

lemma finish [Fintype P] :
    AsMixture (fun i pns => (capstone s).value i (words p pns)) := by
  have play : (capstone s).Plays b (endFee p b τ i) :=
    h.plays.trim h.power ((Nat.le_succ _).trans_lt y.room.outExp)
  rcases play with ⟨cert,cached⟩
  exact (y.closing h m).finish (e:=endPower s) (j:=(capstone s).j) cached cert

end Day


/-- A run of all rounds starts from a stack and yields another stack
close in the required sense and represented by an easy plate mixture. -/
theorem Wall.compress [Fintype P] (w : Wall p b τ K R M)
    (m : Script (.base d) u) (short : m.length ≤ τ) (ready : m.Ready τ R M)
    (goal : u.Goal d) (safe : Safe b τ 0 s)
    (met : s.Met (.base d) (Clock.radius p (rounds p))) :
    ∃ t, s.Near (3*p.c*p.E) t ∧ AsMixture (fun i pns => t.value i (words p pns)) := by
  have time : 0 + m.length * rounds p ≤ τ * rounds p := by
    simpa using (Nat.mul_le_mul_right (rounds p) short)
  obtain ⟨t,h,m',near⟩ := w.loop m ready goal le_rfl (Reach.zero safe met) time
  have y := w.day time
  refine ⟨capstone t,(near.trans ((y.near h m').mono (by omega))).mono ?_, y.finish h m'⟩
  have := w.time
  rw [mul_assoc,←Int.natCast_mul,←tick]
  omega

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
