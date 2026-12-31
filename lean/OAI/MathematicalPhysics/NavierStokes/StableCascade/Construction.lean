module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Local
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.LocalizationStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Jump.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Readout
import OAI.MathematicalPhysics.NavierStokes.StableCascade.LocalizationLaunch
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.Game
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SlotSolver


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.Board

open Set Certificate
open scoped FastVector

/-! ### Feeding back -/

variable {C : Type}

variable {p : GeoBudget} {f : Forecast C} {d : ℕ → Panel C} {cs : ℕ → ℕ → C}

@[expose] public section

/-- Physical coordinates determined by a sequence of boards. -/
def epochs (p : GeoBudget) (d : ℕ → ℕ → Panel C) : ℕ → Epoch
  | 0 => .initial
  | q + 1 => (rig (d q)).next p.W p.K (epochs p d q)

def control (p : GeoBudget) (f : Forecast C) (c : C) (v : ℝ → R3 → R3)
    (cs : Controls C) : Controls C := fun t a =>
  let q := (ofLex t).1
  let i := (ofLex t).2
  if i ≤ p.K ∧ a ≤ p.W then
    (f cs q i a).measure ((rig (f cs q)).u p.W (epochs p (f cs) q) v i a)
  else c

/-- Play the strategy: set controls by measurement, in time order.
No lifespan check yet. -/
def drive (p : GeoBudget) (f : Forecast C) (c : C) (v : ℝ → R3 → R3) : Controls C :=
  (exists_fill wellFounded_lt (fun _ => c) (control p f c v)).choose

end

namespace Wins

theorem agree (h : Wins p f) {cs ts : Controls C} {q i} (hi : i ≤ p.K)
    (he : ∀ j < stamp q i, cs j = ts j) : (rig (f cs q)).Agree p.W i (rig (f ts q)) := by
  intro k hk a ha
  have le : stamp q k ≤ stamp q i := Prod.Lex.right _ hk
  exact congrArg Site.toKnot (h.causal q k (hk.trans hi) (fun j hj => he j (hj.trans_le le)) a ha)

/-- The recursive choice indeed realizes measurement feedback: even the
frames and clock through the current knot use no future controls. -/
theorem read (h : Wins p f) (c : C) (v) (q : ℕ) :
    let cs := drive p f c v
    Feedback p (f cs q) (fun i => cs (stamp q i)) v (epochs p (f cs) q) := by
  intro cs
  let ts i : Controls C := fun j => if j < stamp q i then cs j else fun _ => c
  have step i : cs (stamp q i) = control p f c v (ts i) (stamp q i) :=
    (exists_fill wellFounded_lt (fun _ => c) (control p f c v)).choose_spec _
  intro i hi a ha
  have he j (hj : j < stamp q i) : cs j = ts i j := (ite_eq_left hj).symm
  have eq b (hb : b ≤ q) : epochs p (f cs) b = epochs p (f (ts i)) b := by
    induction b with
    | zero => rw [epochs, epochs]
    | succ b ih =>
      have lt : stamp b p.K < stamp q i := Prod.Lex.left _ _ hb
      rw [epochs, epochs, ih (by omega), (h.agree le_rfl (fun j hj => he j (hj.trans lt))).next]
  change _ = cs (stamp q i) a
  have yes := h.agree hi he
  rw [SlotFrame.u, yes.place, yes.time, eq q le_rfl, h.causal q i hi he a ha, step]
  exact (ite_eq_left (And.intro hi ha)).symm

end Wins

/-! ### Residual induction -/

variable {ε : ℝ} {life : EReal} {v : ℝ → R3 → R3}
    {I : Epoch → ℝ → Prop} {e : Epoch}

/-- Carry aims across an epoch boundary. -/
theorem Block.seam_of_hit (h : Block p d cs)
    (hit : Hit p d v e p.K) (trace : p.toParam.LocalTrace ε v e ((rig d).time p.K))
    {d' : ℕ → Panel C} (hj : Join p (d p.K) (d' 0)) :
    let r := rig d
    let e' := r.next p.W p.K e
    Aims p d' v e' 0 := by
  intro r e'
  let r' := rig d'
  have aim := hit.aim
  have join : r.Joins p.W p.K r' := fun a ha => (hj.2 a ha).arm.symm
  have he : e' = r.next p.W p.K e := rfl
  have hs := trace.smooth (h.good.time_mem le_rfl)
  change ∀ a ≤ p.W, (d' 0 a).Aimed (r'.u p.W e' v 0 a)
  rintro (_ | a) ha x
  · rw [SlotFrame.curl_issue he hs]
    exact hj.1 x _ (aim 0 ha _)
  · rw [SlotFrame.curl_survive he hs join a ha]
    exact (hj.2 a ha).pass x _ (aim a (Nat.le_of_succ_le ha) x)

/-- Propagate aims to each node in the epoch using the local invariant. -/
theorem Block.march_local (h : Block p d cs)
    (game : PhysicalRecovery.LocalInvariant p ε life v I) (err : ε ≤ p.ε)
    (read : Feedback p d cs v e)
    (ok : I e 0) (aim : Aims p d v e 0) :
    ∀ i ≤ p.K, Hit p d v e i ∧ I e ((rig d).time i) := by
  intro i hi
  let r := rig d
  have good := h.good
  induction i using Nat.strong_induction_on
  rename_i i ih
  have arrived : I e (r.time i) := by
    cases i with
    | zero => rwa [SlotFrame.time_zero]
    | succ j =>
      have hj : j ≤ p.K := Nat.le_of_succ_le hi
      obtain ⟨hit, here⟩ := ih j (Nat.lt_succ_self _) hj
      refine game.step here (good.time_mono j _ (Nat.le_succ _) hi)
        ((good.time_mem hi).2.trans good.span.2) ?_ ?_
      · rw [SlotFrame.time_succ, add_sub_cancel_left]
        exact (h.first.site j hj).mesh.trans p.mesh_bound
      · rw [SlotFrame.time_succ, lt_add_iff_pos_right]
        exact (h.panel hj).footprint hit.close
  have trace := game.trace arrived
  -- Propagate via one renewal test per site.
  have renewed : Aims p d v e i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact aim
    intro a ha
    have year := h.year a ha
    refine year.tests i ⟨hpos, hi⟩ (fun j => r.u p.W e v j a) ?_ ?_
    · intro j hj
      have hk := hj.le.trans hi
      exact h.obs_local trace hk ha (good.time_mono j _ hj.le hi) read (ih j hj hk).1
    · intro j hj
      exact h.vort_local trace err (hj.trans_le hi) ha (good.time_mono (j + 1) _ hj hi)
  -- Recover velocity at this node.
  have panel := h.panel hi
  have smooth := trace.smooth ⟨(good.time_mem hi).1, le_rfl⟩
  have curl := panel.curlClose (smooth.differentiable (by simp)) renewed
  exact ⟨⟨renewed, game.restore arrived panel.model curl⟩, arrived⟩

/-! ### Assembly -/

public theorem Wins.seed (h : Wins p f) (c : C) :
    ∃ seed : Seed, seed.Good p ∧
      ∀ cs, seed.a = model p (f cs 0) 0 ∧
        ∀ v, seed.Accepts p.k (v 0) → Aims p (f cs 0) v .initial 0 := by
  let ts : Controls C := fun _ _ => c
  obtain ⟨seed, hs, eq, launch⟩ := ((h.block ts 0).panel p.K.zero_le).seeding (h.start ts)
  refine ⟨seed, hs, fun cs => ?_⟩
  have past (j) (hj : j < stamp 0 0) : cs j = ts j := (not_lt_bot hj).elim
  have same := h.causal 0 0 p.K.zero_le past
  unfold model Aims
  rw [(h.agree p.K.zero_le past).place]
  constructor
  · rw [eq, Panel.field, Panel.field]
    exact Finset.sum_congr rfl fun a ha => by
      rw [same a (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]
  · intro v hv a ha
    rw [SlotFrame.time_zero, Epoch.rescale, Epoch.timeLab_zero, Epoch.initial, Frame.pull_refl, same a ha]
    exact launch _ hv a ha

@[expose] public section

/-- Successful play. -/
def Run (p : GeoBudget) (f : Forecast C) (ε : ℝ) (life : EReal) (v : ℝ → R3 → R3)
    (cs : Controls C) : Prop :=
  ∀ q, Verified p (f cs q) (fun i => cs (stamp q i)) ε life v (epochs p (f cs) q)

/-- Deployment warranty for a budget. After choosing one seed (given
by the initial model), we can specify the tolerance in the trace,
receiving corresponding drift tolerance. -/
def Deploys (p : GeoBudget) : Prop :=
  ∀ {C} {f : Forecast C}, Wins p f → ∀ c : C,
    ∃ seed : Seed, seed.Good p ∧ (∀ cs, seed.a = model p (f cs 0) 0) ∧
      ∀ ε ∈ Icc 0 p.ε, ∃ σ, 0 ≤ σ ∧ (0 < ε → 0 < σ) ∧
        ∀ life v w, DriftRegular p.ν p.k σ life v w → seed.Accepts p.k (v 0) →
          Run p f ε life v (drive p f c v)

end

/-- Run all epochs using only the measurements in the local invariant. -/
public theorem Wins.hits (wins : Wins p f) (c : C)
    (inv : PhysicalRecovery.LocalInvariant p ε life v I) (err : ε ≤ p.ε)
    (aim : Aims p (f (drive p f c v) 0) v .initial 0) :
    let cs := drive p f c v
    ∀ q, ∀ i ≤ p.K, Hit p (f cs q) v (epochs p (f cs) q) i ∧
        I (epochs p (f cs) q) ((rig (f cs q)).time i) := by
  intro cs q
  induction q with
  | zero => exact (wins.block cs 0).march_local inv err (wins.read c v _) inv.base aim
  | succ q ih =>
    have b := wins.block cs q
    obtain ⟨hit, here⟩ := ih _ le_rfl
    exact (wins.block cs _).march_local inv err (wins.read c v _)
      (inv.shift here rfl (b.half _) (b.shift _))
      (b.seam_of_hit hit (inv.trace here) (wins.more cs q))

/-- A controller with the whole-space invariant realizes a run through all epochs. -/
public theorem Wins.run (h : Wins p f) (c : C)
    (inv : PhysicalRecovery.Invariant p ε life v I) (err : ε ≤ p.ε)
    (aim : Aims p (f (drive p f c v) 0) v .initial 0) :
    Run p f ε life v (drive p f c v) := by
  intro q
  have hits := h.hits c inv.localize err aim q
  have arrival := (hits _ le_rfl).2
  exact ⟨h.block _ q, inv.reached arrival, inv.trace arrival, h.read c v q,
    fun i hi => (hits i hi).1⟩

public theorem cascade :
    ∃ N : ℕ → ℕ, ∀ p : GeoBudget, p.P ^ N p.k ≤ p.J → Deploys p := by
  obtain ⟨N, game⟩ := PhysicalRecovery.game
  refine ⟨N, ?_⟩
  intro p hp C f h c
  obtain ⟨seed, hs, launch⟩ := h.seed c
  refine ⟨seed, hs, fun cs => (launch cs).1, ?_⟩
  intro ε he
  obtain ⟨σ, low, pos, game'⟩ := game p hp ε he.1
  refine ⟨σ, low, pos, ?_⟩
  intro life v w regular accepts
  let cs := drive p f c v
  obtain ⟨I, inv⟩ := game' life v w regular (hs.start _ accepts)
  exact h.run c inv he.2 ((launch cs).2 v accepts)

public theorem transfers
    (h : ∀ N : ℕ → ℕ, ∃ p : GeoBudget, p.P ^ N p.k ≤ p.J ∧ Builds p) :
    Transfers := by
  obtain ⟨N, deploy⟩ := cascade
  obtain ⟨p, hp, C, c, f, wins⟩ := h N
  obtain ⟨seed, hs, -, launch⟩ := deploy p hp wins c
  obtain ⟨σ, -, pos, play⟩ := launch p.ε ⟨p.ε_pos.le, le_rfl⟩
  refine ⟨p, seed, hs, σ, pos p.ε_pos, ?_⟩
  intro life v w regular accepts
  have run := play _ _ _ regular accepts
  exact ⟨epochs p _, rfl, fun q => (run q).transfer⟩

end StableCascade.Board

/-! ## Closing -/

public section

namespace StableCascade
open Analysis.AsymptoticField

class Construction : Prop where
  step : WStep (DyadicScale) (: Success)

section

variable [Construction]

/-- Choose a realized board after the required interior estimate is fixed. -/
theorem Construction.builds (N : ℕ → ℕ) :
    ∃ p : GeoBudget, p.P ^ N p.k ≤ p.J ∧ Board.Builds p := by
  apply SoloSlot.toBoard
  obtain ⟨s, ds⟩ := DyadicScale.exists_scale
  have budget : Earlier 950 (fun _ => N (PhysicalCascade.m + 8)) := fun _ _ _ => rfl
  obtain ⟨p, hp, hN⟩ := (Construction.step.and budget.eventually_lt_K).exists
  have : Success := hp
  exact Success.solo N hN.le

theorem proveJump : Jump.StableFirstSingularities :=
  Launch.compact_balls (Board.transfers Construction.builds)

theorem mainAPI : StableSingularityTheorem where
  result := proveJump.mainResult

end

theorem stable_first_singularities_of_cascade [StableSingularityTheorem] :
    StableFirstSingularities := StableSingularityTheorem.result

end StableCascade

end

end

end OAI.MathematicalPhysics.NavierStokes
