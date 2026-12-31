module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Session
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseXS
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg

/-!
# Test state operations

* `Level.facts`, `N_facts` etc.: input for exponent bookkeeping.
* Algebra of `run` (endpoints and divided difference).
* Cone and nesting properties of the state budget: iteration domain
  ⊆ test ball ⊆ `broad` (selection domain).
* Given a `Ready` book: any state in the iteration domain has `Tune`
  at top level, hence constant secant `Duet` at top level. Also
  any two states near at a distance scale give a `Duet` at the lower level.

Thus we can concentrate our analysis (especially nonlinear residuals)
on estimates for `Duet`, covering the single-state case without redoing
the argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped StableAttractors.Price

attribute [local instance] Run.curr

/-- Facts for internal comparisons. -/
theorem N_facts [Run] : Ev (0 < freq) ∧ Ev (N.val = freq) :=
  ⟨.all freq_pos, N_eq⟩

theorem powN_add [Trial] (x y : ℝ) : powN (x+y) = powN x * powN y :=
  Real.rpow_add freq_pos ..

theorem R_pos [Trial] : 0 < R := powN_pos _

section
variable [Cut]

theorem floor_m : ⌊m⌋₊ = baseReg := Nat.floor_natCast ..

namespace Level
variable {j : ℝ}

theorem top : Level m := .inl rfl
theorem low : Level (m-1) := .inr rfl

theorem cast_floor (h : Level j) : (⌊j⌋₊ : ℝ) = j := by
  rcases h with rfl | rfl
  · rewrite [floor_m]; rfl
  rw [Nat.floor_sub_one, floor_m]
  price only [m_big]

theorem facts (h : Level j) :
    999999 ≤ j ∧ m-1 ≤ j ∧ j ≤ m ∧ (⌊j⌋₊ : ℝ) = j := by
  price only [m_big, h, h.cast_floor]

theorem huge (h : Level j) : 100 ≤ j := by price only [h.facts]
theorem hi (h : Level j) : 10 ≤ j := by price only [h.huge]
theorem lower (h : Level j) : 2 ≤ j := by price only [h.hi]
theorem half (h : Level j) : 0.505 ≤ j := by price only [h.hi]
theorem le (h : Level j) : j ≤ m := h.facts.2.2.1
theorem ge (h : Level j) : m-1 ≤ j := h.facts.2.1

end Level

namespace Tiny
variable {η : ℝ}

theorem gap (h : Tiny η) : radExp - 1000*η < radExp - η := by price

theorem slack (h : Tiny η) : radExp - η < radExp := by price

theorem le [Trial] (h : Tiny η) : cheap η ≤ R := powN_mono h.slack.le

theorem dom [Run] (h : Tiny η) : N.g.Dom (strict η) (cheap η) := powN_dom h.gap.le

end Tiny

end

/-! ## Probe algebra -/

section

variable {E G : Type}

@[expose] def ends (x y : E) : Bool → E := Bool.rec x y

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
  (d : ℝ) (i : Probe)

theorem run_zero : run d i (fun _ => (0 : E)) = 0 := by cases i <;> simp [run]

theorem run_add (f g : Bool → E) :
    run d i (fun k => f k + g k) = run d i f + run d i g := by
  cases i
  · rfl
  · rfl
  · simp only [run, add_sub_add_comm (f true), smul_add]

theorem run_sub (f g : Bool → E) :
    run d i (fun k => f k - g k) = run d i f - run d i g := by
  cases i
  · rfl
  · rfl
  · unfold run
    rw [sub_sub_sub_comm, smul_sub]

/-- Transport across probes: check that the operation commutes with
scaled differences on the specific pair. -/
theorem run_diff {f : Bool → E} (T : E → G)
    (h : ∀ a : ℝ, T (a • (f true - f false)) = a • (T (f true) - T (f false))) :
    run d i (fun k => T (f k)) = T (run d i f) := by
  cases i
  · rfl
  · rfl
  · exact (h _).symm

theorem run_lin {f : Bool → E} (T : E → G)
    (h : ∀ a b : ℝ, T (a • f true + b • f false) = a • T (f true) + b • T (f false)) :
    run d i (fun k => T (f k)) = T (run d i f) :=
  run_diff _ _ T fun a => by simpa [smul_sub, ← sub_eq_add_neg] using h a (-a)

theorem run_smul {A : Type} [DistribSMul A E] [SMulCommClass A ℝ E] (a : A) (f : Bool → E) :
    run d i (fun k => a • f k) = a • run d i f :=
  run_diff _ _ (a • ·) fun b => by rw [smul_comm, smul_sub a]

theorem run_neg (f : Bool → E) :
    run d i (fun k => - f k) = -run d i f := by simpa using run_smul d i (-1:ℝ) f

theorem run_prod (f : Bool → E) (g : Bool → G) :
    run d i (fun k => (f k, g k)) = (run d i f, run d i g) := by cases i <;> rfl

theorem run_snd (f : Bool → E × G) :
    run d i (fun k => (f k).2) = (run d i f).2 := by cases i <;> rfl

theorem run_const (x : E) : run d .slope (fun _ => x) = 0 := by simp [run]

theorem run_map (f : Bool → E) (L : E →ₗ[ℝ] G) :
    run d i (fun k => L (f k)) = L (run d i f) :=
  run_lin _ _ L fun _ _ => by simp

theorem run_apply {X : Type} (f : Bool → X → E) (x : X) :
    run d i f x = run d i (fun k => f k x) := by cases i <;> rfl

theorem run_sum {ι : Type*} (s : Finset ι) (f : Bool → ι → E) :
    run d i (fun k => ∑ j ∈ s, f k j) = ∑ j ∈ s, run d i (fun k => f k j) := by
  cases i <;> simp [run, ← Finset.sum_sub_distrib, Finset.smul_sum]

end

/-! ## State cones -/

section
variable [Trial]
variable [Cut] {u : X 4} {j : ℝ}

theorem cone_ball (hj : Level j) : Cone (Ball u j) where
  zero := ⟨.zero, .zero, cone_FBall.zero, (cone_XBall hj.hi).zero⟩
  mono h hrs :=
    ⟨h.f_sym, h.h_sym, cone_FBall.mono h.f hrs, (cone_XBall hj.hi).mono h.h hrs⟩
  add h g := ⟨h.f_sym.add g.f_sym, h.h_sym.add g.h_sym,
    cone_FBall.add h.f g.f, (cone_XBall hj.hi).add h.h g.h⟩
  smul c h := ⟨h.f_sym.smul c, h.h_sym.smul c, cone_FBall.smul c h.f,
    (cone_XBall hj.hi).smul c h.h⟩

namespace Ball

variable {j' r : ℝ} {x : State}

theorem lower (hx : Ball u j x r) (hj : Level j') (h : j' ≤ j) :
    Ball u j' x r :=
  ⟨hx.f_sym, hx.h_sym, hx.f.lower hj.half h, hx.h.lower hj.lower h⟩

theorem zero (hj : Level j) (hr : 0 ≤ r) : Ball u j 0 r :=
  (cone_ball hj).mono (cone_ball hj).zero hr

theorem has_f (hx : Ball u j x r) : Solve.Has per j x.1 :=
  ⟨hx.f_sym, by simpa only [add_zero] using hx.f.hi.has⟩

theorem has_h (hx : Ball u j x r) : Solve.Has per (j+1) x.2 :=
  ⟨hx.h_sym, hx.h.metric.hi.has⟩

theorem broad (hx : Ball u j x (2*R)) (hj : Level j) : x ∈ broad u :=
  (cone_ball .low).mono (hx.lower .low hj.ge) (by price only [R_pos])

end Ball

namespace Tiny
variable {η : ℝ} {x : State}

theorem test (h : Tiny η) (hx : x ∈ domain η u) (hj : Level j) :
    Ball u j x (2*R) :=
  (cone_ball hj).mono (Ball.lower hx hj hj.le) (h.le.trans (by price only [R_pos]))

theorem broad (h : Tiny η) : domain η u ⊆ broad u :=
  fun _ hx => (h.test hx .top).broad .top

theorem floor_subset (h : Tiny η) : floorSet η ⊆ Broad :=
  fun _ hp => ⟨hp.1, h.broad hp.2⟩

end Tiny
end

/-! ## Testing at states -/

variable [Cut] [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)}

theorem Ready.tune (hs : Ready η s) (hu : Here u) (hx : Ev (x ∈ domain η u)) :
    Tune η s u m x :=
  ⟨hs, hu, .top, hx.mono fun h => hs.tiny.test h .top⟩

namespace Tune

theorem duet (h : Tune η s u j x) : Duet η s u j 1 (fun _ => x) := by
  refine ⟨h.toReady, h.here, h.level, .all ⟨one_pos, le_rfl⟩, ?_⟩
  rintro (_ | _ | _)
  · exact h.ball
  · exact h.ball
  evt []
  rw [run_const]
  exact .zero h.level (by price only [R_pos])

theorem broad (h : Tune η s u j x) : Ev (x ∈ broad u) :=
  h.ball.mono fun hx => hx.broad h.level

theorem data (h : Tune η s u j x) : Song η s u x :=
  h.song h.here h.broad

theorem F_norm (h : Tune η s u j x) : F j 0 x.1 R :=
  .of_bd (h.ball.mono fun h => h.f) (cost_mul (N.const_bd 2) _)

theorem X_norm (h : Tune η s u j x) : HX (bg u) j x.2 R :=
  ⟨_, cost_mul (N.const_bd 2) _, h.ball.mono fun h => h.h⟩

theorem has_f (h : Tune η s u j x) : Ev (Solve.Has per j x.1) :=
  h.ball.mono fun h => h.has_f

theorem has_h (h : Tune η s u j x) : Ev (Solve.Has per (j+1) x.2) :=
  h.ball.mono fun h => h.has_h

end Tune

namespace Duet

theorem probe (h : Duet η s u j d z) (i : Probe) :
    Tune η s u j (run d i z) :=
  ⟨h.toReady, h.here, h.level, h.ball i⟩

theorem tune (h : Duet η s u j d z) (k : Bool) :
    Tune η s u j (z k) := by
  cases k
  · exact h.probe .atLeft
  · exact h.probe .atRight

theorem X_norm (h : Duet η s u j d z) (i : Probe) :
    HX (bg u) j (run d i (fun k => (z k).2)) R :=
  (h.probe i).X_norm.congr (.all (run_snd ..).symm)

end Duet

theorem Ready.duet (hs : Ready η s) (hu : Here u) (hd : Ev (0 < d ∧ d ≤ 1))
    {y : ℋ State} (hx : Ev (x ∈ domain η u)) (hy : Ev (y ∈ domain η u))
    (hxy : Ev (Near u d x y)) :
    Duet η s u (m-1) d (ends y x) := by
  refine ⟨hs, hu, .low, hd, ?_⟩
  rintro (_ | _ | _)
  · exact hy.mono fun h => hs.tiny.test h .low
  · exact hx.mono fun h => hs.tiny.test h .low
  · exact hxy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
