module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Series
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.SeamStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scene
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Flow.RoomAPI


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Deep

open Analysis.AsymptoticField Asymptotic.Wind Excursion Day HyperfiniteJoining Set Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

variable [Scale] [p : Params]

def rootEval := LaunchDepth.EvalParams.ofBounds (dn 1e-25) (dn 1e4)

/-- Root smallness unit. -/
abbrev delta := dn (-1e-21)

/-- Negative norm reserve. -/
abbrev reserve := dn 1

/-- Scale of stress parameter before going deep. -/
abbrev stressRadius := cpowN (-p.B 261)

lemma rootEval_L [FarApart] : rootEval.L = dn 1e-25 :=
  LaunchDepth.EvalParams.ofBounds_L (by tfast)

lemma rootEval_R [FarApart] : rootEval.R = dn 1e4 :=
  LaunchDepth.EvalParams.ofBounds_R (by tfast) (by tfast)

/-- Nominal placement at root. -/
def hub [Hall] (b : Bool) (x : AsymptoticVector3) := Hall.r • room b x

variable [Day]

/-- Square root of remaining wind. -/
def draw (i : ℕ) : ℝ := theater.pass.factor ^ (passes - i)

def ladder (i : ℕ) :=
  LaunchDepth.EvalParams.ofBounds (dn 1e-25) (dn 1e4 * draw i)

omit p in
@[simp] lemma draw_top : draw passes = 1 := by simp [draw]

@[simp] lemma ladder_top : ladder passes = rootEval := by
  simp [ladder, rootEval]

variable [Hall]

def series (u : 𝓡) : LaunchDepth.Series := ⟨theater, Hall.r, ladder, u⟩

abbrev roll := series loopScale

end

/-! ## Film and results -/

section

variable [Scale] [p : Params]

/-- Root data family, indexed by actual stress `σ`. -/
structure Film where
  root : 𝓡 → LaunchDepth.Cassette

def Film.Ready (F : Film) : Prop :=
  LaunchDepth.Cassette.Launch rootEval delta reserve (fun z => stressRadius * z)
    (fun z => F.root (stressRadius * z))

/-- Time rate also bounds piecewise distortion (interior or exterior). -/
abbrev speed := Real.exp (p.S 212.5)

variable [Day]

/-- Derivative cost for suffix up to this depth. -/
def expense (i : ℕ) := Real.exp (p.B 263) * Day.rest i ^ 256

/-- Size unit at this depth: curl small in this unit,
velocity even smaller. -/
abbrev size (i : ℕ) := delta / draw i

/-- Exterior first variation decays with depth. -/
abbrev reachCost (i : ℕ) := Real.exp (p.B 262) / draw i

/-- A small layer on a winding leg. In particular even at shallowest,
asserts tiny vorticity, velocity and gradient. Everything is local so it
can also be asserted for a global assembly agreeing through this piece. -/
structure Crisp (L : Vortex) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (I : Set 𝓡) (i : ℕ) : Prop where
  /-- Cheap ambient control, both actual and commanded propagator. -/
  inner : Room (L.current H) H I 1 1 ((loom.turns ^ 3) ^ 2)
  curl : ∀ t ∈ I, ∀ x, ‖(L.base t).ω x‖ ≤ size i
  vel : ∀ t ∈ I, ∀ x, ‖(L.base t).b x‖ ≤ size i ^ 2
  jac : ∀ t ∈ I, ∀ x, ‖jacobianWithin univ (L.base t).b x‖ ≤ size i
  far1 : Exterior I (reachCost i) L.b1

/-- All per-leg conclusions. -/
structure Whole (L : Vortex) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  first : Crisp L H (stage launch (gate 0)) 0
  next {i} : i < passes → Crisp L H (stage (gate i) (gate (i + 1))) (i + 1)

def elapsed (a t : 𝓡) := (t - a) / loopScale

variable [Hall]

namespace Film

variable (F : Film)

/-- Shots in local time. -/
abbrev start (i : ℕ) (σ : 𝓡) := roll.short i (F.root σ)

abbrev nextShot (i : ℕ) (σ : 𝓡) := roll.join i (F.root σ)

def brief (i : ℕ) : Vortex :=
  fun p => (F.start i p.2).raw (elapsed (dayTrack.start i) p.1)

def join (i : ℕ) : Vortex :=
  fun p => (F.nextShot i p.2).raw (elapsed (gate i) p.1)

/-- Full layer. For each date belonging to one or more of
the join stages, use any of them. Otherwise, the actual start. -/
def layer : Vortex := by
  classical
  exact fun p => if h : ∃ i, i < passes ∧ p.1 ∈ stage (gate i) (gate (i + 1))
    then F.join h.choose p else F.brief 0 p

abbrev opening (i : ℕ) := stage (dayTrack.start i) (gate i)

structure Runs : Prop where
  ready : F.Ready
  whole : Whole F.layer dayTrack.whole.prog
  full : Ambient (stage launch park) dayTrack.whole.prog (fun _ => 1) (expense 0) delta 1 F.layer
  after {i} : i ≤ passes →
    Ambient (stage (gate i) park) dayTrack.whole.prog (fun _ => 1) (expense i) delta 1 F.layer
  first : EqOn F.layer (F.brief 0) (scope (opening 0))
  next {i} : i < passes →
    EqOn F.layer (F.join i) (scope (stage (gate i) (gate (i + 1))))
  gate {i} : i ≤ passes →
    EqOn F.layer (F.brief i) (scope (stage (gate i) (gate i)))

  fits {σ} : ‖σ‖ < Slot.tiny → roll.Fits delta σ (F.root σ)

end Film

/-- API. -/
class API [Scale] [p : Params] [Day] [Hall] : Prop where
  root_photo {c : LaunchDepth.Cassette} {τ} : c.OK rootEval τ → c.Photo rootEval hub

  /-- Condition for alias comparison without planarity or deep winding. -/
  kit_alias {T τ}
    (input : ∀ w : Wire, w.Good T →
      ∃ c : LaunchDepth.Cassette, c.OK rootEval τ ∧ kit.Boundary w (c.read hub)) :
    kit.Alias T τ

  runs {F : Film} :
    F.Ready → F.Runs

  /-- Actual-clock match through parking, for any stress on
  the common tiny disc. -/
  match_park {F : Film} (h : F.Runs)
    {T} {B : Booking} (book : B.Good kit T)
    {s : Straight} (hs : s.Good T) {d : Dial} (hd : d.OK) (one : d.clock = 1)
    {σ} (tiny : ‖σ‖ < Slot.tiny) (stress : d.base = σ)
    (input : kit.Boundary (B.launchWire kit d T s) ((F.root σ).read hub)) :
    F.layer (park, σ) = B.M.raw d T s park

  /-- Analytic dependence on auxiliary parameters for exterior readings. -/
  glow {F : 𝓡 → Film} (h : ∀ z, ‖z‖ < 1 → (F z).Runs)
    (plot : ∀ σ, ‖σ‖ < Slot.tiny → LaunchDepth.Cassette.Plot (fun z => (F z).root σ)) :
    Glow (stage launch park) (fun z => (F z).layer)

class Theory : Prop where
  api [Scale] [Params] [FarApart] [Day] [DayOK] [Dates] [Hall] [HallOK] : API

attribute [instance] Theory.api

export API (root_photo kit_alias runs glow)

namespace Film.Runs
export API (match_park)
end Film.Runs

/-! ## Congruence of per-leg estimates -/

open scoped Topology
variable {L L' : Vortex} {H H' : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {I : Set 𝓡} {i : ℕ}

omit [Hall]
omit [Day] p in
private lemma exterior_congr {A} (o : IsOpen I) (e : EqOn H H' I)
    (h : Exterior I A H) : Exterior I A H' where
  reg := h.reg.congr (fun _ ht => congrFun (e ht.1).symm _)
  jet t ht x hx := (h.jet t ht x hx).congr (by
    filter_upwards [continuous_fst.continuousAt (o.mem_nhds ht)] with q hq
    exact congrFun (e hq).symm _)

omit [Day] in
lemma current_eq (e : EqOn L L' (scope I)) (p : EqOn H H' I) :
    EqOn (L.current H) (L'.current H') I := by
  intro t ht
  rw [Vortex.current, Vortex.current, Vortex.base, Vortex.base, e (zero_mem_scope ht), p ht]

open Filter in
lemma Crisp.congr (c : Crisp L H I i) (o : IsOpen I)
    (e : EqOn L L' (scope I)) (p : EqOn H H' I) : Crisp L' H' I i := by
  have b : EqOn L'.base L.base I := fun _ ht => (e (zero_mem_scope ht)).symm
  constructor
  · exact c.inner.congr (current_eq e p).symm p.symm
  · intro t ht; rw [b ht]; exact c.curl t ht
  · intro t ht; rw [b ht]; exact c.vel t ht
  · intro t ht; rw [b ht]; exact c.jac t ht
  · refine exterior_congr o ?_ c.far1
    intro t ht
    have h : LocalAgreement L L' t :=
      mem_of_superset (ball_mem_nhds (0 : 𝓡) (show 0 < Slot.tiny from Real.exp_pos _))
        fun _ hs => e ⟨ht, hs⟩
    exact h.b1

lemma Whole.congr [Dates] (h : Whole L H)
    (eq : EqOn L L' (scope (stage launch park)))
    (cmd : EqOn H H' (stage launch park)) : Whole L' H' where
  first :=
    let s := stage_subset (le_refl launch) (Dates.gate_le (Nat.zero_le _))
    h.first.congr isOpen_stage (eq.mono (scope_mono s)) (cmd.mono s)
  next {i} hi :=
    let s := stage_subset (Dates.launch_lt hi.le).le (Dates.gate_le (i := i + 1) hi)
    (h.next hi).congr isOpen_stage (eq.mono (scope_mono s)) (cmd.mono s)

end

/-!
## Scale laws for the film
-/

section

variable [Scale] [Params] [Day]

abbrev closing (i) := stage (gate i) (gate (i + 1))

lemma closing_le {i} [Dates] (hi : i < passes) : gate i ≤ gate (i + 1) :=
  (Dates.gate_strict (Nat.lt_succ_self i) hi).le

variable [Dates]

theorem cover {t} (ht : t ∈ stage launch park) :
    t ∈ stage launch (gate 0) ∨ ∃ i, i < passes ∧ t ∈ closing i := by
  suffices ∀ i, i ≤ passes → t ∈ stage launch (gate i) →
      t ∈ stage launch (gate 0) ∨ ∃ i, i < passes ∧ t ∈ closing i from this _ le_rfl ht
  intro i
  induction i with
  | zero => exact fun _ => Or.inl
  | succ i ih =>
    intro hi ht
    have g := Nat.le_of_succ_le hi
    rw [← stage_union (Dates.launch_lt g).le (closing_le hi)] at ht
    exact ht.elim (ih g) (fun ht => .inr ⟨i, hi, ht⟩)

end

variable [Scale] [p : Params] [Day] [DayOK]

include p

lemma factor_gt : 1 < theater.pass.factor := DayOK.law.toFrame.factor_gt

lemma one_le_draw (i) : 1 ≤ draw i := one_le_pow₀ factor_gt.le

lemma draw_pos (i) : 0 < draw i := one_pos.trans_le (one_le_draw _)

lemma draw_sq (i) : draw i ^ 2 = Day.rest i := by
  rw [draw, pow_right_comm, DayOK.law.toFrame.factor_sq]

lemma expense_eq (i) : expense i = Real.exp (p.B 263) * draw i ^ 512 := by
  rw [expense, ← draw_sq, ← pow_mul]

lemma expense_anti : Antitone expense :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans one_lt_turns.le) _)
      (pow_le_pow_right₀ one_lt_turns.le (Nat.sub_le_sub_left h _)) _) (Real.exp_pos _).le

lemma expense_pos (i) : 0 < expense i :=
  mul_pos (Real.exp_pos _) (pow_pos (pow_pos (one_pos.trans one_lt_turns) _) _)

lemma size_le (i) : size i ≤ delta :=
  div_le_self (Real.exp_pos _).le (one_le_draw _)

lemma size_pos (i) : 0 < size i :=
  div_pos (Real.exp_pos _) (draw_pos _)

variable [FarApart]

lemma reachCost_le (i) : reachCost i ≤ variationCost :=
  (div_le_self (Real.exp_pos _).le (one_le_draw _)).trans (by tfast)

lemma size_sq_le (i) : size i ^ 2 ≤ delta :=
  (pow_le_pow_left₀ (size_pos i).le (size_le _) _).trans (by tfast)

lemma speed_le_expense (i) : speed ≤ expense i := by
  rw [expense_eq]
  exact (show speed ≤ Real.exp (p.B 263) by tfast).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (one_le_draw _)))

lemma expense_bound (i) :
    expense i ≤ Real.exp (p.B 900.5) := by
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans one_lt_turns.le) _)
      ((rest_le_depth i).trans DayOK.depth) _)
    (Real.exp_pos _).le).trans (by tfast)

lemma expense_le (i) : expense i ≤ HyperfiniteJoining.deep :=
  (expense_bound i).trans (by tfast)

omit [DayOK] in
lemma ladder_L (i) : (ladder i).L = dn 1e-25 :=
  LaunchDepth.EvalParams.ofBounds_L (by tfast)

lemma ladder_R (i) : (ladder i).R = dn 1e4 * draw i :=
  LaunchDepth.EvalParams.ofBounds_R (by tfast) (le_trans (by tfast : _ ≤ dn 1e4)
    (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_draw _)))

lemma ladder_law : theater.Ladder ladder where
  room _ := by
    rw [ladder_L]
    exact (pow_le_pow_left₀ (zero_le_one.trans one_lt_turns.le) DayOK.mesh _).trans (by tfast)
  L _ := by rw [ladder_L, ladder_L]
  R {i} hi := by
    have h : passes - i = passes - (i + 1) + 1 := by
      change i < passes at hi; omega
    rw [ladder_R, ladder_R, draw, draw, h, pow_succ, mul_assoc]

variable [Hall]

theorem good [HallOK] [Dates] {u} (hu : ‖u‖ ≤ 1) : (series u).Good aperture legWidth where
  law := ⟨_, DayOK.law⟩
  work := by tfast
  pos := HallOK.castle.size_pos
  norm := HallOK.castle.size_norm
  ladder := ladder_law
  clock := hu
  rate := by
    change (ladder passes).L⁻¹ ≤ legWidth
    rw [ladder_L]
    tfast
  width := Dates.wide

theorem good_roll [HallOK] [Dates] : roll.Good aperture legWidth :=
  good (by tfast)

omit [DayOK] [FarApart] in
lemma delta_scale (i) : delta * roll.scale i = size i := by
  change delta * theater.pass.factor⁻¹ ^ (passes - i) = delta / draw i
  rw [inv_pow, div_eq_mul_inv, draw]

/-- Natural nonlinear stress parameter at this depth. -/
def radius (i : ℕ) : 𝓡 := stressRadius * roll.squeeze i

omit [DayOK] [FarApart] in
lemma norm_radius (i) : ‖radius i‖ = Real.exp (-p.B 261) / draw i ^ 2 := by
  change ‖stressRadius * (theater.pass.h ^ 2) ^ (passes - i)‖ = _
  rw [norm_mul, stressRadius, norm_cpowN, norm_pow, norm_pow, draw, LaunchDepth.Pass.factor,
    div_eq_mul_inv, inv_pow, inv_pow, inv_inv, pow_right_comm]

omit [FarApart] in
lemma radius_ne (i) : radius i ≠ 0 := by
  rw [← norm_pos_iff, norm_radius]
  exact div_pos (Real.exp_pos _) (pow_pos (draw_pos _) _)

/-- Exterior moment estimate pays for first derivative. -/
lemma far_budget (i) :
    reserve * (ladder i).L ^ 64 * ((ladder i).R * size i) * size i ^ 3 / ‖radius i‖ ≤
      reachCost i := by
  rw [ladder_L, ladder_R, norm_radius]
  calc
    _ = (reserve * dn 1e-25 ^ 64 * dn 1e4 * delta ^ 4 / Real.exp (-p.B 261)) / draw i := by
      have := (draw_pos i).ne'
      unfold size
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by tfast) (draw_pos _).le

lemma radius_floor (i) : (expense i)⁻¹ ≤ ‖radius i‖ * (ladder i).price⁻¹ := by
  rw [expense_eq, norm_radius, LaunchDepth.EvalParams.price, ladder_R, mul_pow, mul_inv, mul_inv]
  rw [div_eq_mul_inv, mul_mul_mul_comm _ (draw i ^ 2)⁻¹, ← mul_inv _ (draw i ^ 100),
    ← pow_add]
  exact mul_le_mul (by tfast)
    (inv_anti₀ (pow_pos (draw_pos _) _) (pow_le_pow_right₀ (one_le_draw _) (by decide)))
    (inv_nonneg.mpr (pow_pos (draw_pos _) _).le) (by tfast)

lemma radius_large (i) : (expense i)⁻¹ ≤ ‖radius i‖ :=
  (radius_floor i).trans (mul_le_of_le_one_right (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (ladder i).R_gt.le)))

omit [Hall] in
lemma price_budget (i) : max 1 ‖loopScale⁻¹‖ * (ladder i).price ≤ expense i := by
  rw [LaunchDepth.EvalParams.price, ladder_R, expense_eq, mul_pow, ← mul_assoc]
  exact mul_le_mul (by tfast) (pow_le_pow_right₀ (one_le_draw _) (by decide))
    (pow_pos (draw_pos _) _).le (Real.exp_pos _).le

lemma tiny_div_radius
    {σ} (tiny : ‖σ‖ < Slot.tiny) (i) :
    ‖σ / radius i‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (radius_ne i))]
  exact tiny.trans_le (le_trans (by tfast)
    ((inv_anti₀ (expense_pos i) (expense_le i)).trans (radius_large i)))

end HarmonicTransfer.BufferedCylinder.Deep

end

end OAI.MathematicalPhysics.NavierStokes
