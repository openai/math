module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Session
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Banked
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Logic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleTrialAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.BankAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.MusicAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Field
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Available macro solutions and prescriptions

Bringing results of the Macro construction and Solve inverse into our
setting. `Here` (disk membership) pays for any of:

* Background estimates through all fixed orders, coefficient bank,
  cap safety and facts about the reference solution.
* `Seat`: trial-wise facts about the macro solution, at a parameter.
* `music`: prescription `M` turning a residual into a metric and command
  column at macro. We'll build on this in `Close.Prescription`. In particular
  `leads`: its metric part is an order −1 operator plus a smoother term.

`Ticket`: a column allowed at the linearized level, with some basic
regularity; such as the output of `M` at a `Seat`. We'll often check
this condition on columns (before taking a linear combination, etc.)
to get identities that require regularity or admissibility. It doesn't
express quantitative control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped StableAttractors.Price

attribute [local instance] Run.curr

open Red
open Solve (levels music Plays Performance)

section
variable [Trial]

/-- Column at ordinary regularity for linear identities. -/
structure Ticket (c : Cell) : Prop where
  has : Gear.Has per 30 c
  allowed : c.Allowed false Red.lip

namespace Ticket
variable {c d : Cell}

theorem metric (hc : Ticket c) : Solve.Has per 30 c.g :=
  ⟨hc.allowed.1, hc.has.fst⟩

theorem pure {v : Met} (hv : Solve.Has per 30 v) : Ticket (v, 0) :=
  ⟨hv.2.prod Gear.has_zero, hv.1, .zero⟩

theorem replace (hc : Ticket c) {v : Met} (hv : Solve.Has per 30 v) :
    Ticket (v, c.cmd) :=
  ⟨hv.2.prod hc.has.snd, hv.1, hc.allowed.2⟩

theorem cmd (hc : Ticket c) : Ticket (0, c.cmd) :=
  hc.replace ⟨.zero, Gear.has_zero⟩

theorem add (hc : Ticket c) (hd : Ticket d) : Ticket (c+d) :=
  ⟨hc.has.add hd.has, hc.allowed.add hd.allowed⟩

theorem smul (hc : Ticket c) (a : ℝ) : Ticket (a • c) :=
  ⟨hc.has.smul a, hc.allowed.smul a⟩

end Ticket
end

variable [Cut]

theorem levels_half : 0.505 ∈ levels := .inl rfl
theorem levels_30 : 30 ∈ levels := .inr (.inl rfl)
theorem Level.mem {j : ℝ} (h : Level j) : j ∈ levels := .inr (.inr (Or.symm h))

theorem levels_pos {t : ℝ} (ht : t ∈ levels) : 0.505 ≤ t := by
  change t = 0.505 ∨ t = 30 ∨ t = m-1 ∨ t = m at ht
  price only [ht, m_big]

section
variable [Trial]

/-- Pointwise macro facts used in algebraic identities. -/
structure Seat (u : X 4) : Prop where
  margin : well ≤ lip
  entry : Entry 40 per false (anchor u) (wheel u)
  allowed : (wheel u).Allowed false lip
  gauge : C (bg u) = (wheel u).a
  stress : Red.D (bg u) (wheel u).S = 0
  ein : E (bg u) = G (wheel u) + (wheel u).S
  tall : 30 ≤ depth/100
  plays : Plays (depth/100) per bank (wheel u) (refAt u) levels (music u)

namespace Seat
variable {u : X 4}

theorem ticket (h : Seat u) : Ticket (wheel u) :=
  ⟨h.entry.has.lower priced, h.allowed⟩

theorem input (h : Seat u) {c : Cell} (hc : Ticket c) :
    Input 20 per false (anchor u).e c :=
  ⟨hc.has.lower priced, hc.metric.2.lower priced,
    hc.allowed.lower h.margin⟩

theorem M (h : Seat u) {f : Met} (hf : Solve.Has per 30 f) :
    Ticket ((music u).M f) :=
  ⟨((h.plays.metric f 30 levels_30 hf hf).has.lower priced).prod
    ((h.plays.cmd f hf).has.lower (by exact_mod_cast h.tall)),
   h.plays.allowed f hf⟩

end Seat
end

/-! ## Macro control -/

variable [Run] {u : ℋ (X 4)}

omit [Cut] in
theorem tall (n : ℕ) : Ev (n ≤ depth/100) :=
  (depth_large (100*n)).mono (by intro _ h; omega)

omit [Cut] in
theorem music_height (s : ℝ) : Ev (s ≤ ↑(depth/100 : ℕ)) :=
  (tall ⌈s⌉₊).mono fun h => (Nat.le_ceil s).trans (Nat.cast_le.mpr h)

omit [Cut] in
theorem closed_height (s : ℝ) : Ev (s ≤ ↑(depth^4 : ℕ) + 100) := by
  evt [depth_large ⌈s⌉₊] with h
  price only [h, depth_pos, Nat.le_ceil s]

theorem performance :
    Ev (Performance (depth/100) per bank wheel refAt cube levels music) :=
  Run.ap Solve.music_good

theorem Here.banked (hu : Here u) : Banked (anchor u) (wheel u) := bank_wheel hu

theorem well_lt : Ev (well < lip) := by
  have hz : Here 0 := Ev.all (show ‖(0 : X 4)‖ ≤ 1 from by simp)
  evt [hz.banked.dock 0] with h
  have hgap : well + 1/bank ≤ (well+lip)/2 := h.gap
  price only [hgap, bank_pos]

namespace Here
open scoped Dominance

theorem plays (hu : Here u) :
    Ev (Plays (depth/100) per bank (wheel u) (refAt u) levels (music u)) := by
  evt [hu, performance] with hu hp
  exact hp.plays u hu

theorem allowed (hu : Here u) : Ev ((wheel u).Allowed false lip) :=
  wheel_allowed hu

theorem norm (hu : Here u) (s : ℝ) : H s (wheel u) 1 := by
  have hw := bound_wheel hu ⌈s⌉₊
  exact (H.of_ub (hw.mono fun h => h.1.periodic) (hw.mono fun h => h.2)
    (by dominance only [N_bank])).lower (Nat.le_ceil s)

theorem background (hu : Here u) : Full 1 (bg u) 1 :=
  full_one fun s => (hu.norm s).fst

theorem wheel_entry (hu : Here u) (n : ℕ) (hn : 20 ≤ n) :
    Ev (Entry n per false (anchor u) (wheel u)) := by
  obtain ⟨K, -, hsafe⟩ := hu.banked.safe
  evt [hu.banked.room n, hu.banked.dock n, hu.banked.room 19, hsafe,
    (hu.norm n).has, hu.allowed, well_lt] with hr hd hr' hs hw ha hl
  refine ⟨⟨hn, ⟨_, hr.toBase⟩, ⟨_, hd⟩, ⟨K, hs.2 _ ⟨bank, ?_⟩ ?_⟩⟩, hw,
    ha.lower hl.le, fun _ => ⟨_, hr.gentle⟩⟩
  · convert hr'.toBase using 1
    norm_num
  · intro f _
    have e : subD (wheel u).g (anchor u).g f = 0 := by
      change subD (wheel u).g (wheel u).g f = 0
      ext
      simp [subD]
    rw [e, Gear.norm_zero, mul_zero]
    exact Gear.norm_nonneg ..

theorem seat (hu : Here u) : Ev (Seat u) := by
  evt [well_lt, hu.wheel_entry 40 (by decide), hu.allowed, wheel_closed, hu,
    tall 30, hu.plays] with hl he ha hc hu ht hp
  have e := (hc.1 _ hu).2.2
  refine ⟨hl.le, he, ha, ?_, ?_, ?_, ht, hp⟩
  · exact sub_eq_zero.mp (congrArg (fun z => z.2.1) e)
  · exact congrArg (fun z => z.2.2.1) e
  · have e' : E (bg u) - G (wheel u) - (wheel u).S = 0 := congrArg Prod.fst e
    exact sub_eq_zero.mp ((sub_add_eq_sub_sub ..).trans e')

variable {f : ℋ Met} {t : ℝ} {r : ℋ ℝ}

theorem M_cmd (hu : Here u)
    (hr : Ev (Solve.Has per 30 f)) (hf : H 0 f r) (t : ℝ) :
    H t ((music u).M f).cmd r := by
  refine .of_bd ?_ ((cost_mul N_bank.bd _).trans hf.norm)
  evt [hu.plays, hr, music_height t] with h hr ht
  exact (h.cmd _ hr).lower ht

theorem M_g (hu : Here u) (ht : t ∈ levels)
    (hr : Ev (Solve.Has per 30 f)) (hf : H t f r) :
    H (t+1) ((music u).M f).g r := by
  refine .of_bd ?_ ((cost_mul N_bank.bd _).trans hf.norm)
  evt [hu.plays, hr, hf.has] with h hr hf
  exact h.metric _ _ ht hr ⟨hr.1, hf⟩

theorem leads (hu : Here u) (ht : t ∈ levels)
    (hr : Ev (Solve.Has per 30 f)) (hf : H t f r) :
    H (t+2) (((music u).M f).g - DSS.op (music u).ia f) r := by
  refine .of_bd ?_ ((cost_mul N_bank.bd _).trans hf.norm)
  evt [hu.plays, hr, hf.has] with h hr hf
  exact h.leads _ _ ht hr ⟨hr.1, hf⟩

end Here

namespace Tune
variable {η j : ℝ} {s : ℋ Book} {x : ℋ State}

theorem reg_f (h : Tune η s u j x) : Ev (Solve.Has per 30 x.1) :=
  h.has_f.mono fun g => ⟨g.1, g.2.lower (by price only [h.level.huge])⟩

theorem reg_h (h : Tune η s u j x) : Ev (Solve.Has per 30 x.2) :=
  h.has_h.mono fun g => ⟨g.1, g.2.lower (by price only [h.level.huge])⟩

theorem ticket (h : Tune η s u j x) : Ev (Ticket (varCell u x)) := by
  evt [h.here.seat, h.reg_f, h.reg_h] with g hf hh
  exact (g.M hf).replace hh

theorem cmd_norm (h : Tune η s u j x) (t : ℝ) : H t (cmd u x) R :=
  h.here.M_cmd h.reg_f (h.F_norm.lo.lower priced) _

end Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
