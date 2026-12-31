module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunStep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineGeoDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroIsolation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMarginSat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysKnots -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthXBandLine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.PathStepBounds

-- internal

/-!
# Through safe paths

Once the margin of safety and geometric costs are fixed, paths of the
propagation algorithm remain transverse to ruling lines; the incidence
margin can be chosen *before* step sizes. Moreover frequency changes are
controlled according to region; in the interior restore the sharp wire
delay alternative. Shared part of EPath and EXBand.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Transit

set_option autoImplicit false

open scoped Dominance Price Tactic.Generic VDom
open Ep (K H κ)
open Scan

@[expose] public section

open Run

variable [Epoch]

/-- The held case in interior propagation (through ideal bends). -/
structure Held (x y : ℋ Node) (T : ℝ) : Prop where
  high : K.Lo (1.0558 * Ep.a) x.freq
  limit : T ≤ 2.06 * Ep.b
  entry (d : ℝ) : d * Ep.b < T → Ep.EntryRay d x
  peel (d : ℝ) : 2.06 * Ep.b - T < d * Ep.b → Ep.PeelRay d y

/-- Log-frequency change m in powers along a path of duration T (relative to
log K). -/
structure Fare (R : Region) (x y : ℋ Node) (T m : ℝ) : Prop where
  nonneg : 0 ≤ T
  scale : K.Mag m (y.freq / x.freq)
  interior : R = .interior → -(κ + 0.03*κ^2)*T ≤ m ∧
    (m ≤ -κ*T ∨ (m = 0 ∧ Held x y T))
  annulus : R = .annulus → T = 0 ∧ m = 0
  exterior : R = .exterior → 0 ≤ m ∧ m ≤ 0.02*κ*T

variable {R : Region} {k : Shape}

/-- Reachable nodes preserve incidence, with control on frequency change.
Safety itself is verified separately for the relevant stopping rule. -/
structure Protected (c : Clock) (I : ℋ (Input R k)) : Prop where
  ok : Ev (∀ p, I.Reaches c.d (stepReach c R) p → p.node.ok)
  gap : Ev (∀ p, I.Reaches c.d (stepReach c R) p → PoseGap R.rulings c.η p.node)
  step (p q : ℋ Point) :
    Ev (I.Reaches c.d (stepReach c R) p ∧ I.Step c.d (stepReach c R) p q) →
    K.Mag 0 (q.node.freq / p.node.freq)
  fare (p : ℋ Point) (T : ℝ) :
    Ev (I.Reaches c.d (stepReach c R) p) →
    K.Mag T (Real.exp (p.node.t - I.start.s)) →
    ∃ m, Fare R I.start.node p.node T m

/-- Universal protection at a given spill ceiling. Initial clearance and
ongoing safety use the clock's spatial margin. -/
def Ready (R : Region) (c : Clock) (n : ℕ) : Prop :=
  ∀ (k : Shape) (I : ℋ (Input R k)),
    Ev I.start.node.ok →
    Ev (Away R.rulings c.δ I.start.pt) →
    Ev ((I.steps : ℝ) ≤ c.D.val ^ 2) →
    Ev (I.spills ≤ n) →
    Ev (∀ p, I.Reaches c.d (stepReach c R) p → R.safeAt c.δ p.node.pt) →
    Protected c I

end

/-- Choose a clearance margin after tests at every power-small margin. -/
public theorem underspill {p : ℋ (ℝ → Prop)}
    (h : ∀ x : ℋ ℝ, Ev (0 < x) → ¬ K.Lo 0 x → Ev (p x)) :
    ∃ x : ℋ ℝ, Margin x ∧ Ev (p x) := /-impl-/ by
  obtain ⟨x, margin, _, pass⟩ := Margin.saturate_ev h
  exact ⟨x, margin, pass⟩

-- begin internal

open Region renaming interior → inside
open Real (exp)

/-!
## Trains of bounded spill count

An enlargement of paths followed in safe runs: internal, parameterized by
an ordinary spill ceiling, and independent of the final choice of clock.
-/

section
variable [Epoch]

section
variable [Cur]

/-- Require glides to stay with safety margin (throughout their flights). -/
def lane (R : Region) (δ : ℝ) : Scene :=
  { R.scene with zone := R.safeAt δ }

/-- Either free, or first passing through a high turn. -/
structure Rib (s : Scene) (e : ℝ) (x y : Node) : Prop where
  path : Reach s e x y
  cut : Free s e x y ∨ ∃ b u, Free s e x u ∧ Turn s e b u u ∧
    H.val ^ (1.0558 : ℝ) ≤ u.freq ∧ Reach s e u y

/-- Broad event at low frequency. -/
structure Spill (R : Region) (δ : ℝ) (S : Scale) (u v : Node) : Prop where
  left : R.safeAt δ u.pt
  right : R.safeAt δ v.pt
  low : u.freq ≤ H.val ^ (0.99 : ℝ)
  move : Broad R.rulings (grazing S) fuzz u v

/-- Paths with a spill ceiling; safety at endpoints to be imposed separately. -/
inductive Train (R : Region) (δ : ℝ) (S : Scale) (e : ℝ) : ℕ → Node → Node → Prop where
  | rib {n x y} : Rib (lane R δ) e x y → Train R δ S e n x y
  | step {n x y u v} : Rib (lane R δ) e x u → Spill R δ S u v →
      Train R δ S e n v y → Train R δ S e (n+1) x y

variable {s : Scene} {x y z : Node} {e f : ℝ} {R : Region} {δ : ℝ} {S : Scale}

theorem Rib.of_free (h : Free s e x y) : Rib s e x y :=
  ⟨h.reach, .inl h⟩

theorem Rib.of_turn {b} (h : Turn s e b x y)
    (hi : H.val ^ (1.0558 : ℝ) ≤ x.freq) : Rib s e x y := by
  refine ⟨h.reach, .inr ⟨b, x, .idle h.left h.nonneg, ?_, hi, h.reach⟩⟩
  exact ⟨h.left, h.left, h.mem, h.left_pt, h.left_pt, h.left_fan, h.left_fan,
    by rw [sub_self, abs_zero]; exact h.nonneg⟩

theorem Rib.mono (h : Rib s e x y) (ef : e ≤ f) : Rib s f x y := by
  rcases h.cut with h | ⟨b, u, i, j, k, r⟩
  · exact .of_free (h.mono ef)
  · exact ⟨h.path.mono ef, .inr ⟨b, u, i.mono ef, j.mono ef, k, r.mono ef⟩⟩

theorem Rib.trans (h : Rib s e x y) (h' : Rib s f y z) : Rib s (e+f) x z := by
  refine ⟨h.path.trans h'.path, ?_⟩
  rcases h.cut with i | ⟨b, u, i, j, k, r⟩
  · have ef := le_add_of_nonneg_left (a := f) i.nonneg
    rcases h'.cut with ii | ⟨b, u, ii, j, k, r⟩
    · exact .inl (i.trans ii)
    · exact .inr ⟨b, u, i.trans ii, j.mono ef, k, r.mono ef⟩
  · have ef := le_add_of_nonneg_right (a := e) h'.path.nonneg
    exact .inr ⟨b, u, i.mono ef, j.mono ef, k, r.trans h'.path⟩

namespace Train
variable {m n : ℕ}

theorem cases_zero (h : Train R δ S e 0 x y) : Rib (lane R δ) e x y := by
  cases h with | rib h => exact h

theorem cases_succ (h : Train R δ S e (n+1) x y) :
    Rib (lane R δ) e x y ∨ ∃ u v, Rib (lane R δ) e x u ∧ Spill R δ S u v ∧
      Train R δ S e n v y := by
  cases h with
  | rib h => exact .inl h
  | step h i j => exact .inr ⟨_, _, h, i, j⟩

theorem left (h : Train R δ S e n x y) : x.ok := by
  cases h with
  | rib h | step h => exact h.path.left

theorem nonneg (h : Train R δ S e n x y) : 0 ≤ e := by
  cases h with
  | rib h | step h => exact h.path.nonneg

theorem right (h : Train R δ S e n x y) : y.ok := by
  induction h with
  | rib h => exact h.path.right
  | step _ _ _ ih => exact ih

theorem mono (h : Train R δ S e n x y) (ef : e ≤ f) (nm : n ≤ m) :
    Train R δ S f m x y := by
  induction h generalizing m with
  | rib h => exact .rib (h.mono ef)
  | step h i _ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt nm)
    exact .step (h.mono ef) i (ih (Nat.le_of_succ_le_succ nm))

theorem pre (p : Rib (lane R δ) e x y) (h : Train R δ S f n y z) :
    Train R δ S (e+f) n x z := by
  cases h with
  | rib h => exact .rib (p.trans h)
  | step h i j =>
    exact .step (p.trans h) i (j.mono (le_add_of_nonneg_left p.path.nonneg) le_rfl)

theorem trans (h : Train R δ S e n x y) (h' : Train R δ S f m y z) :
    Train R δ S (e+f) (n+m) x z := by
  induction h with
  | rib h => exact (pre h h').mono le_rfl (Nat.le_add_left ..)
  | step h i _ ih =>
    rw [Nat.succ_add]
    exact .step (h.mono (le_add_of_nonneg_right h'.nonneg)) i (ih h')

end Train

theorem turn_lane {b} :
    Turn (lane R δ) e b x y ↔ Turn R.scene e b x y :=
  ⟨fun h => { h with }, fun h => { h with }⟩

open Run
variable {c : Clock} {C : ℝ}

/-- Half margin used inside glides. -/
def half (δ : ℝ) := (1/2:ℝ)*δ

theorem in_lane (g : Glance R.scene C c.d fuzz x y)
    (small : C*c.d ≤ c.δ/4) (safe : R.safeAt (3*c.δ/4) x.pt) :
    Rib (lane R (half c.δ)) fuzz x y := by
  have glide : Glide (lane R (half c.δ)) fuzz x y := by
    refine { g with stays := ?_ }
    intro t ht
    refine ⟨_, ?_, (dist_self _).trans_le g.nonneg⟩
    apply safe.shift
    rw [dist_comm]
    change half c.δ + dist x.pt (flow R.scene.g t x).pt ≤ _
    have h := Node.dist_pt_le_gap.trans (g.path t ht)
    unfold half
    price only [h, small]
  exact .of_free glide.free

theorem step_lane {b} (h : Envelope c R C b x y)
    (pos : 0 < c.δ) (small : C*c.d ≤ c.δ/4)
    (safe : R.safeAt c.δ x.pt) (safe' : R.safeAt c.δ y.pt) :
    Train R (half c.δ) c.S (3*fuzz) b.toNat x y := by
  have sx := safe.mono (by price only [pos] : 3*c.δ/4 ≤ c.δ)
  rcases h.step with g | ⟨u, v, g, g', -, join⟩
  · exact .rib ((in_lane g small sx).mono (by price only [g.nonneg]))
  have su : R.safeAt (half c.δ) u.pt :=
    safe.shift (by rw [dist_comm]; unfold half; price only [g.dist, small, pos])
  have sv : R.safeAt (3*c.δ/4) v.pt := safe'.shift (by price only [g'.dist, small])
  have l := in_lane g small sx
  have r := in_lane g' small sv
  rcases join with ⟨_, turn, hi⟩ | ⟨rfl, lo, move⟩
  · exact .rib (((l.trans (.of_turn (turn_lane.mpr turn) hi)).trans r).mono (by price only))
  · have e : fuzz ≤ 3*fuzz := by price only [g.nonneg]
    exact .step (l.mono e)
      ⟨su, sv.mono (by unfold half; price only [pos]), lo, move⟩ (.rib (r.mono e))

/-- Budget large enough for a complete train, still power-small. -/
def mist := Real.sqrt fuzz

/-- Extracting trains from runs. -/
structure Extract (c : Clock) (R : Region) : Prop where
  step : ∀ b x y, stepReach c R b x y → Sep c.d x.t y.t →
    R.safeAt c.δ x.pt → R.safeAt c.δ y.pt →
    Train R (half c.δ) c.S (3*fuzz) b.toNat x y
  cap : c.D.val^2 * (3*fuzz) ≤ mist
  nonneg : 0 ≤ fuzz

variable {k : Shape} {I : Input R k} {p q : Point}

theorem Extract.step_train (g : Extract c R)
    (safe : ∀ p, I.Reaches c.d (stepReach c R) p → R.safeAt c.δ p.node.pt)
    (reach : I.Reaches c.d (stepReach c R) p)
    (h : I.Step c.d (stepReach c R) p q) :
    Train R (half c.δ) c.S mist 1 p.node q.node := by
  rcases h.move with ⟨b, move, _⟩
  have one : 3*fuzz ≤ mist := by price only [g.cap, g.nonneg, c.D.one_lt]
  exact (g.step b _ _ move h.sep (safe _ reach) (safe _ (reach.step h))).mono one
    (by cases b <;> decide)

theorem Extract.train (g : Extract c R)
    (safe : ∀ p, I.Reaches c.d (stepReach c R) p → R.safeAt c.δ p.node.pt)
    (ok : I.start.node.ok)
    (len : (I.steps : ℝ) ≤ c.D.val ^ 2) {n : ℕ} (spills : I.spills ≤ n)
    (reach : I.Reaches c.d (stepReach c R) p) :
    Train R (half c.δ) c.S mist n I.start.node p.node := by
  have small : (p.n : ℝ) ≤ c.D.val^2 := (Nat.cast_le.mpr reach.count.1).trans len
  suffices Train R (half c.δ) c.S (p.n * (3*fuzz)) p.l I.start.node p.node from
    this.mono ((mul_le_mul_of_nonneg_right small
      (mul_nonneg (by norm_num) g.nonneg)).trans g.cap) (reach.count.2.1.trans spills)
  apply reach.induction
  · simpa only [Nat.cast_zero, zero_mul] using
      (Train.rib (R := R) (δ := half c.δ) (S := c.S) (n := 0) (.of_free (.refl ok)))
  intro p q r h ih
  rcases h.move with ⟨b, move, count⟩
  rw [count, h.next, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact ih.trans (g.step b _ _ move h.sep (safe _ r) (safe _ (r.step h)))

end

omit [Epoch] in
theorem half_margin {δ : ℋ ℝ} (h : Margin δ) : Margin (half δ) :=
  h.mul (by norm_num) (by norm_num)

theorem mist_small : ¬ K.Lo 0 mist := by
  unfold mist
  dominance only [fuzz.small, fuzz.pos]

omit [Epoch] in
theorem extract : Usually (∀ c : Clock, ∀ R, c.Good R → Ev (Extract c R)) := by
  refine envelope.mono ?_
  intro _ env c R hc
  obtain ⟨C, hC, env⟩ := env R
  have small : Ev (C*c.d ≤ c.δ/4) := by
    dominance only [c.mag, hc.delta, hc.scope.margin.pos]
  have cap : Ev (c.D.val ^ 2 * (3*fuzz) ≤ mist) := by
    unfold mist
    dominance only [hc.sub, fuzz.small, fuzz.pos]
  evt [env c hc, hc.scope.margin.pos, small, cap, fuzz.pos] with env d sm cap pos
  exact ⟨fun b x y h sep => step_lane (env b x y h sep) d sm, cap, pos.le⟩

end

/-! ## Duration and frequency -/
section

abbrev Freq (x y : ℋ Node) (m : ℝ) := K.Mag m (y.freq / x.freq)

abbrev Time (x y : ℋ Node) (T : ℝ) := K.Mag T (Real.exp (y.t - x.t))

variable {x y z : ℋ Node} {T U m n : ℝ}

def Forward (x y : ℋ Node) := K.Lo 0 (exp (y.t-x.t))

theorem Forward.trans (h : Forward x y) (g : Forward y z) : Forward x z := by
  have p := Scale.Lo.mul g h
  rw [zero_add] at p
  exact p.congr (Ev.all (by intro; rw [← Real.exp_add, sub_add_sub_cancel]))

theorem Time.trans (h : Time x y T) (g : Time y z U) : Time x z (T+U) :=
  (h.exp_add g).congr (Ev.all (by intro; rw [add_comm, sub_add_sub_cancel]))

theorem Freq.trans (h : Freq x y m) (g : Freq y z n) (ok : Ev y.ok) :
    Freq x z (m+n) := by
  apply (h.mul g).congr
  evt [ok]
  rw [mul_comm, div_mul_div_cancel₀ ok.pos.ne']

theorem Time.split (h : Time x z T) (p : Forward x y) (q : Forward y z) :
    ∃ U, Time x y U ∧ Time y z (T-U) := by
  have xy := (h.1.div q).congr
    (x' := (exp (y.t-x.t) : ℋ ℝ)) (Ev.all (by intro; rw [← Real.exp_sub, sub_sub_sub_cancel_left]))
  obtain ⟨U, f⟩ := xy.modt.mag (by unfold Forward at p; dominance only [p])
  exact ⟨U, f, (h.exp_sub f).congr (Ev.all (by intro; rw [sub_sub_sub_cancel_right]))⟩

theorem forward_reach {s : ℋ Scene} (h : PReach s x y) : Forward x y := by
  have b := K.mag_exp_zero (t := min 0 (y.t - x.t)) (by dominance only [h.forward])
  apply b.2.mono_left
  evt []
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (min_le_right ..)

end

/-!
## Backtracking from a ruling

A restricted free path ending in pose on a ruling (or in a fan) can be
traced back over its full length. The reason is quick backward exit from
the restricted zone. Deduce clearance across a free path (`no_glance`) and
the short initial flight in case of a bend (`turn_short`).
-/
section Back
open Kit Set
open Ep (design)

section
variable [Epoch]

structure Touch (x y : ℋ Node) : Prop where
  pt : ¬ K.Lo 0 (dist x.pt y.pt)
  dir : ¬ K.Lo 0 (dist x.dir y.dir)

/-- The actual station trajectory of a ruling. -/
def along [Cur] (l : Lens) (R : Region) (t : ℝ) : Node :=
  (t, l.line R.rulingSide t)

lemma lineup [Cur] (R : Region) :
    R.rulings = (fun l : Lens => l.ruling R) '' {l | l.Ok} := by
  ext r
  simp only [Region.mem_rulings, Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- Not even power-close, in pose, to a ruling. -/
def Clear (R : Region) (x : ℋ Node) : Prop :=
  ∀ (l : ℋ Lens) (t : ℋ ℝ), Ev l.Ok → Ev (t ∈ (l.ruling R).times) → ¬ Touch x (along l R t)

end

variable {x y z : ℋ Node}
variable [Epoch] {R : Region} {δ : ℋ ℝ}

lemma safe_shift (d : Margin δ) {x y : ℋ (X 4)}
    (safe : Ev (R.safeAt δ y)) (near : ¬ K.Lo 0 (dist x y)) :
    Ev (R.safeAt (δ/2) x) := by
  have le : Ev (δ/2 + dist x y ≤ δ) := by vdom [near, d.2, d.pos]
  evt [safe, le]; exact safe.shift le

/-- A free path to z. Its station ray escapes backwards over zero duration,
to e. Thus path duration zero too, and it started along the ray. -/
lemma trace_ray [Rates] (d : Margin δ) (chain : PFree (lane R δ) x z) {e : ℋ ℝ}
    (short : K.Mag 0 (exp (z.t-e)))
    (out : Ev (e ≤ z.t ∧ ¬ R.safeAt (δ/2) (flow R.scene.g e z).pt)) :
    Time x z 0 ∧ ∃ t : ℋ ℝ, Ev (t ∈ Icc e z.t) ∧ PJump x (flow R.scene.g t z) := by
  have reg : Regular (lane R δ) := Rates.reg R
  by_cases long : K.Lo 0 (z.t - x.t)
  swap
  · have j := chain.stationary reg long
    refine ⟨K.mag_exp_zero (by dominance only [long]), z.t,
      out.mono (fun h => ⟨h.1, le_rfl⟩), ?_⟩
    simpa only [flow_refl] using j

  have after : Ev (e ≤ x.t) := by
    by_contra no
    obtain ⟨p, zone, close⟩ := chain.stays_back reg long
      (((Ev.not_iff.mpr no).and out).mono fun h => ⟨(not_le.mp h.1).le, h.2.1⟩) short
    have safe := safe_shift (R := R) d zone
      (x := (flow (lane R δ).g e z).pt) (by vdom [close])
    apply Ev.const_iff.mp
    evt [out, safe]
    exact out.2 safe
  have before : Ev (x.t ≤ z.t) := by vdom [chain.forward, long]
  have time : Time x z 0 := by
    refine ⟨short.1.mono_left ?_, forward_reach chain.reach⟩
    change Ev (‖exp (z.t-x.t)‖ ≤ ‖exp (z.t-e)‖)
    evt [after]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
  exact ⟨time, x.t, after.and before, (chain.shadow_back reg time).symm⟩

/-- Pose version. Rescale frequency to jump to z. -/
lemma back [Rates] (d : Margin δ) (path : PFree (lane R δ) x y)
    (ok : Ev z.ok) (near : Touch y z) {e : ℋ ℝ}
    (short : K.Mag 0 (exp (z.t-e)))
    (out : Ev (e ≤ z.t ∧ ¬ R.safeAt (δ/2) (flow R.scene.g e z).pt)) :
    Time x y 0 ∧ ∃ t : ℋ ℝ, Ev (t ∈ Icc e z.t) ∧ Touch x (flow R.scene.g t z) := by
  obtain ⟨k, pos, jump⟩ := match_jump path.right ok (by vdom [near.pt]) (by vdom [near.dir])
  obtain ⟨tm, t, et, j⟩ := trace_ray d ((path.dil (Rates.reg R) pos).trans jump.free) short out
  have back : Time z (y.dil k) 0 := K.mag_exp_zero (by dominance only [jump.time])
  rw [← zero_add (0 : ℝ)]
  refine ⟨tm.trans back, t, et, ?_, ?_⟩
  · have same : Ev ((x.dil k).pt = x.pt) := Ev.all rfl
    vdom [same, j.pt]
  · vdom [pos.mono (Node.dir_dil x), j.dir]

/-- Layout prerequisites (besides Rates). -/
class World : Prop where
  spacing : Spacing
  wedges : Ep.Wedges
  pos : 0 < design.δ
  arc : ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ l : Lens, l.Ok →
    Ep.XArc .inner (l.ruling .annulus) l.t l.finish C ∧
    Ep.XArc .outer (l.ruling .exterior) l.entry l.stop C)

variable [World]

lemma depth {c : ℋ Cast} {t : ℋ ℝ} (here : Cast.Here c t)
    (np : Ev (¬ c.Printing)) (d : Margin δ)
    (safe : Ev (inside.safeAt (δ/2) (c.pt t))) : K.Mag 0 (exp (t-c.u)) := by
  apply (World.spacing.depth.live_iff here).mp
  apply (World.spacing.depth.axis here np).mpr
  exact World.wedges.off_of_ball (a := 58) (by evt []; constructor <;> norm_num)
    (δ := δ/2) (d.pos.mono fun h => by positivity) (by dominance only [d.2]) safe

/-- Quick backward exit, by underspill from the OffAxis depth test:
any two contacts with the zone have separation o(log K). -/
lemma inner_exit {c : ℋ Cast} {t : ℋ ℝ}
    (history : ∀ e : ℋ ℝ, Ev (e ≤ t) → Cast.Here c e) (np : Ev (¬ c.Printing))
    (live : K.Mag 0 (exp (t-c.u))) (d : Margin δ) :
    ∃ e : ℋ ℝ, K.Mag 0 (exp (t-e)) ∧ Ev (e ≤ t ∧ ¬ inside.safeAt (δ/2) (c.pt e)) := by
  obtain ⟨r, m, p⟩ := underspill
    (p := fun r => t + Real.log r ≤ t ∧ ¬ inside.safeAt (δ/2) (c.pt (t + Real.log r))) (by
      intro r pos tiny
      have le : Ev (r ≤ 1) := by vdom [tiny]
      have earlier : Ev (t + Real.log r ≤ t) := by
        evt [le, pos]; exact add_le_of_nonpos_right (Real.log_nonpos pos.le le)
      refine earlier.and (Ev.not_iff.mpr fun safe => tiny ?_)
      have mag := (depth (history _ earlier) np d safe).exp_sub live
      rw [sub_zero] at mag
      apply mag.lo.congr
      evt [pos]; rw [sub_sub_sub_cancel_right, add_sub_cancel_left, Real.exp_log pos])
  refine ⟨_, ?_, p⟩
  have mag := m.mag.inv
  rw [neg_zero] at mag
  apply mag.congr
  evt [m.pos] with pos
  rw [sub_add_cancel_left, Real.exp_neg, Real.exp_log pos]

variable {l : ℋ Lens} {t : ℋ ℝ}

omit [World] in
lemma rule (ok : Ev l.Ok) (ht : Ev (t ≤ l.finish)) :
    Cast.Here (.rule l) t :=
  ⟨ok, ht.mono fun h => ⟨h, fun n => (n ⟨_, rfl⟩).elim, by rintro ⟨_, _, h⟩; cases h⟩⟩

lemma line_exit (d : Margin δ) (ok : Ev l.Ok)
    (ht : Ev (t ∈ (l.ruling R).times))
    (safe : Ev (R.safeAt (δ/2) ((l.ruling R).pt t))) :
    ∃ e : ℋ ℝ, K.Mag 0 (exp (t-e)) ∧
      Ev (e ≤ t ∧ ¬ R.safeAt (δ/2) ((l.ruling R).pt e) ∧ Icc e t ⊆ (l.ruling R).times) := by
  by_cases h : R = .interior
  · subst R
    have np : Ev (¬ (Cast.rule l).Printing) := by evt []; rintro ⟨_, _, h, _⟩; cases h
    obtain ⟨e, mag, p⟩ := inner_exit (fun e le => rule ok
      (by evt [le, ht]; exact le.trans ht)) np (depth (rule ok ht) np d safe) d
    refine ⟨_, mag, ?_⟩
    evt [p, ht]
    exact ⟨p.1, p.2, fun _ i => i.2.trans ht⟩
  -- In X regions: ruling arc ends soon, and starts below inlet.
  obtain ⟨C, _, arc⟩ := World.arc
  obtain ⟨e, b, a⟩ : ∃ e b : ℋ ℝ, Ev (Ep.XArc R.rulingSide (l.ruling R) e b C) := by
    cases R
    · contradiction
    · exact ⟨l.t, l.finish, (ok.and arc).mono fun p => (p.2 _ p.1).1⟩
    · exact ⟨l.entry, l.stop, (ok.and arc).mono fun p => (p.2 _ p.1).2⟩
  have low [Cur] {p} (pm : p ∈ R.safe) : 0.8 ≤ Ep.startX R.rulingSide p := by
    cases R
    · contradiction
    · exact pm.2.1
    · exact pm.2.1
  have le : Ev (e ≤ t) := by
    evt [a, ht, safe, d.pos] with a ht s pos
    by_contra! n
    exact absurd ((low (s.mem (by positivity))).trans (a.inlet _ ht n.le)) (by norm_num)
  have short : Ev (|t-e| ≤ C) := by
    evt [a, ht, le]
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    exact (sub_le_sub_right (a.finish _ ht) _).trans a.length
  refine ⟨e, K.mag_exp_zero (by dominance only [short]), ?_⟩
  evt [le, a, ht, d.pos] with le a ht pos
  refine ⟨le, fun s => ?_, (Icc_subset_Icc_right (a.finish _ ht)).trans a.times⟩
  have i := a.inlet e (a.times ⟨le_rfl, a.ab⟩) le_rfl
  exact absurd ((low (s.mem (by positivity))).trans i) (by norm_num)

/-- Clearance of a free path ending safely. -/
lemma no_glance [Rates] (d : Margin δ) (path : PFree (lane R δ) x y)
    (safe : Ev (R.safeAt δ y.pt)) (clear : Clear R x) : Clear R y := by
  intro l t ok ht touch
  obtain ⟨e, short, out⟩ := line_exit d ok ht
    (safe_shift d safe (x := (along l R t).pt) (by vdom [touch.pt]))
  obtain ⟨_, atlas⟩ := World.spacing.atlas
  have trace := (ok.and atlas).mono fun h => (h.2.lens h.1).trace R.rulingSide
  have good : Ev (along l R t).ok :=
    trace.mono fun h => Node.ok_iff.mpr (h.ne _)
  have ride (s : ℋ ℝ) : Ev (flow R.scene.g s (along l R t) = along l R s) := by
    evt [trace]
    cases R <;> exact Prod.ext rfl (trace.flow _ _)
  obtain ⟨_, s, hs, j⟩ := back d path good touch short (by
    evt [out, ride e] with out eq; rw [eq]; exact ⟨out.1, out.2.1⟩)
  apply clear l s ok (by evt [out, hs]; exact out.2.2 hs)
  refine ⟨fun h => j.pt (h.congr ?_), fun h => j.dir (h.congr ?_)⟩
  all_goals evt [ride s] with eq; rw [eq]

variable {b : ℋ Bend}

def src [Cur] (c : Cast) : Node := (c.u, c.z)

lemma fan (turn : PTurn inside.scene b y y) :
    ∃ (l : ℋ Lens) (θ : ℋ ℝ), Ev (Cast.fan l θ).Ok ∧ Touch y (src (.fan l θ)) := by
  obtain ⟨l, ok⟩ := Ev.exists_iff.mp (turn.mem.mono Ep.mem_bends.mp)
  obtain ⟨p, fan, dir⟩ := turn.left_fan
  obtain ⟨θ, f⟩ := Ev.exists_iff.mp (show Ev (∃ θ ∈ Icc 0 1, (Cast.fan l θ).z.2 = p) from by
    evt [ok, fan]; rw [← ok.2] at fan; exact fan)
  let c : ℋ Cast := .fan l θ
  have good : Ev c.Ok := by evt [ok, f]; exact ⟨ok.1, f.1⟩
  obtain ⟨_, a⟩ := World.spacing.atlas
  have pose : Ev ((src c).pt = b.pt ∧ (src c).dir = p) := by
    evt [ok, f, good, a]
    have F := a.flight good
    have u : (src c).freq = 1 := F.unit
    rw [← ok.2, Node.dir, u, inv_one, one_smul]
    exact ⟨F.launch, f.2⟩
  suffices Touch y (src c) from ⟨_, _, good, this⟩
  exact ⟨by vdom [pose, turn.left_pt], by vdom [pose, dir]⟩

/-- Travel to fan pose also short (exit using that fan ray). -/
lemma turn_short [Rates] (d : Margin δ) (path : PFree (lane .interior δ) x y)
    (turn : PTurn inside.scene b y y) : Time x y 0 := by
  obtain ⟨l, θ, ok, touch⟩ := fan turn
  let c : ℋ Cast := .fan l θ
  obtain ⟨D, a⟩ := World.spacing.atlas
  have flight : Ev (c.Flight D) := by evt [a, ok]; exact a.flight ok
  have history (e : ℋ ℝ) (he : Ev (e ≤ c.u)) : Cast.Here c e := by
    refine ⟨ok, ?_⟩
    evt [he, flight]
    exact ⟨he.trans flight.has.finish,
      fun _ => (flight.past _ he).trans (div_nonneg World.pos.le (by norm_num)),
      by rintro ⟨_, _, h⟩; cases h⟩
  have good : Ev (src c).ok := flight.mono fun f => lt_of_lt_of_eq one_pos f.unit.symm
  obtain ⟨_, short, out⟩ := inner_exit history
    (by evt []; rintro ⟨_, _, h, _⟩; cases h)
    (K.mag_exp_zero (by simp only [sub_self]; dominance only)) d
  exact (back d path good touch short out).1

/-! ## Through turns and spills -/

omit [World] [Epoch] in
@[elab_without_expected_type]
lemma near_time (p : ¬ K.Lo 0 (dist x.pt y.pt)) : ¬ K.Lo 0 (x.t - y.t) := by
  have h : Ev (|x.t - y.t| ≤ dist x.pt y.pt) := Ev.all (dist_le_pi_dist x.pt y.pt 0)
  vdom [h, p]

lemma near_dir (ok : Ev l.Ok) {s : ℋ ℝ} (p : ¬ K.Lo 0 (t-s)) :
    ¬ K.Lo 0 (dist (along l R t).dir (along l R s).dir) := by
  obtain ⟨D, a⟩ := World.spacing.atlas
  have le : Ev (dist (along l R t).dir (along l R s).dir ≤ D * dist t s) := by
    evt [a, ok]
    exact (le_max_right _ _).trans (((a.lens ok).trace R.rulingSide).lip s t)
  vdom [le, p]

/-- Turn pose has clearance by silence at knots and angular separation at its own lens. -/
lemma turn_clear (turn : PTurn inside.scene b y y) : Clear inside y := by
  intro k t ok ht touch
  obtain ⟨l, θ, f, fan⟩ := fan turn
  obtain ⟨D, a⟩ := World.spacing.atlas
  let z : ℋ Node := src (.fan l θ)
  have pose : Touch (along k inside t) z := by
    change Touch y z at fan
    exact ⟨by vdom [fan.pt, touch.pt], by vdom [fan.dir, touch.dir]⟩
  have eq := World.spacing.silence.knot (rule ok ht)
    (a := .bend l) (f.mono fun h => h.1) (by
      intro lo
      apply pose.pt (lo.congr ?_)
      evt [a, f]
      exact congrArg (dist _) (a.flight f).launch.symm)
  have lower : Ev (D⁻¹ ≤ dist (along k inside z.t).dir z.dir) := by
    evt [a, f, eq]
    rw [← Knot.bend.inj eq]
    have same : along l inside z.t = src (.rule l) :=
      flow_refl (g := inside.scene.g) (x := src (.rule l))
    have r : (src (.rule l)).freq = 1 := (a.flight (c := .rule l) f.1).unit
    have u : z.freq = 1 := (a.flight f).unit
    rw [same, Node.dir, r, Node.dir, u, inv_one, one_smul, one_smul]
    exact (a.lens f.1).sep f.2
  have near := near_dir (R := inside) ok (t := t) (near_time pose.pt)
  have pos : 0 < D⁻¹ := inv_pos.mpr (Ev.const_iff.mp (a.mono fun h => h.pos))
  vdom [near, lower, pos, pose.dir]

/-- Isolation lifts separation on one ruling to clearance. -/
lemma clear_here {S : Scale} (c : Scope R δ S) (safe : Ev (R.safeAt (half δ) y.pt))
    (ok : Ev l.Ok) (ht : Ev (t ∈ (l.ruling R).times))
    (pt : ¬ K.Lo 0 (dist y.pt (along l R t).pt))
    (sep : K.Lo 0 (dist y.dir (along l R t).dir)) : Clear R y := by
  intro k s ko hs touch
  have near : ¬ K.Lo 0 (dist (along l R t).pt (along k R s).pt) :=
    by vdom [pt, touch.pt]
  have le : Ev (dist (along l R t).pt (along k R s).pt ≤ S.val⁻¹) :=
    by vdom [near, c.radius.pos, c.radius.2]
  have safe' := safe_shift (half_margin c.margin) safe (x := (along l R t).pt) (by vdom [pt])
  have eq : Ev ((along l R s).dir = (along k R s).dir) := by
    evt [c.isolate, safe', ok, ko, ht, hs, le] with iso safe' ok ko ht hs le
    exact congrArg (fun r : Ruling => r.dir s)
      (iso _ (Region.mem_rulings.mpr ⟨_, ok, rfl⟩) _
        (Region.mem_rulings.mpr ⟨_, ko, rfl⟩) _ ht _ hs
        (safe'.mono (by unfold half; price only)) le)
  have dir := near_dir (R := R) ok (t := t) (s := s) (near_time near)
  vdom [eq, dir, touch.dir, sep]

/-- An epoch-scale spill: the local rule passes clearance and controls
frequency, because the incoming angle is not power-small. -/
lemma spill {S : Scale} (d : Scope R δ S)
    (ox : Ev x.ok) (oy : Ev y.ok) (h : Ev (Spill R (half δ) S x y)) (clear : Clear R x) :
    Clear R y ∧ Time x y 0 ∧ Freq x y 0 := by
  have broad := h.mono Spill.move
  simp only [Broad, lineup, Set.exists_mem_image, Ev.exists_iff, Ev.and_iff] at broad
  obtain ⟨l, ok, t, ht, xp, yp, law⟩ := broad
  let z : ℋ Node := along l R t
  change Ev (dist x.pt z.pt ≤ fuzz) at xp
  change Ev (dist y.pt z.pt ≤ fuzz) at yp
  have pt : ¬ K.Lo 0 (dist y.pt x.pt) := by vdom [xp, yp, fuzz.small]
  have dir : K.Lo 0 (dist x.dir z.dir) := by
    by_contra n
    apply clear l t ok ht
    change Touch x z
    exact ⟨by vdom [xp, fuzz.small], n⟩
  let ζ : ℋ ℝ := min (dist x.dir z.dir) 1
  have lower : K.Lo 0 ζ := by unfold ζ; vdom [dir]
  have pos : Ev (0 < ζ) := lower.ne_zero.mono fun h =>
    lt_of_le_of_ne (le_min dist_nonneg zero_le_one) (Ne.symm h)
  let g : ℋ ℝ := grazing S ζ
  have cost : K.Bd 0 g := by
    unfold g grazing
    dominance only [d.sub, lower]
  have gp : Ev (0 < g) := by
    evt [pos]
    unfold g grazing
    have := S.pos
    positivity
  have use : Ev (g⁻¹ ≤ dist y.dir z.dir ∧ y.freq ≤ g * x.freq ∧ x.freq ≤ g * y.freq) := by
    evt [law, pos]
    exact law _ ⟨pos, min_le_right ..⟩ (min_le_left ..)
  have ratio : Freq x y 0 := by
    have b := use.mono fun h => h.2.1
    have a := use.mono fun h => h.2.2
    unfold Freq
    dominance only [a, b, cost, gp, ox.mono Node.ok.pos, oy.mono Node.ok.pos]
  refine ⟨?_, K.mag_exp_zero (by dominance only [near_time pt]), ratio⟩
  apply clear_here d (h.mono Spill.right) ok ht
  · change ¬ K.Lo 0 (dist y.pt z.pt)
    vdom [yp, fuzz.small]
  · change K.Lo 0 (dist y.dir z.dir)
    dominance only [cost, gp, use.mono And.left]

end Back

/-! ## Induction over trains -/
section
variable {x y u v : ℋ Node}
variable [Epoch] {R : Region} {δ : ℋ ℝ}

/-- Status preserved at endpoints, for a path with cleared start. -/
structure Pass (R : Region) (x y : ℋ Node) : Prop where
  clear : Clear R y
  forward : Forward x y
  charge {T : ℝ} : Time x y T → ∃ m, Fare R x y T m

/-- Add fares across a spill. The low band at the spill precludes Held
on *either* side, since Held requires high frequency at both ends. -/
theorem Pass.join (p : Pass R x u) (q : Pass R v y)
    (ou : Ev u.ok) (ov : Ev v.ok)
    (low : Ev (u.freq ≤ H.val ^ (0.99:ℝ)))
    (time : Time u v 0) (freq : Freq u v 0) :
    Pass R x y := by
  have uv : Forward u v := time.2
  refine ⟨q.clear, p.forward.trans (uv.trans q.forward), ?_⟩
  intro T t
  obtain ⟨a, xu, uy⟩ := t.split p.forward (uv.trans q.forward)
  obtain ⟨b, t', vy⟩ := uy.split uv q.forward
  rw [t'.unique time, sub_zero] at vy
  obtain ⟨m, left⟩ := p.charge xu
  obtain ⟨n, right⟩ := q.charge vy
  have tot := add_nonneg left.nonneg right.nonneg
  rw [add_sub_cancel] at tot
  have fu : Freq x u m := left.scale
  have all := (fu.trans freq ou).trans right.scale ov
  rw [add_zero] at all
  refine ⟨m+n, tot, all, ?_, ?_, ?_⟩
  · intro hr
    rcases left.interior hr with ⟨l, l'⟩
    rcases right.interior hr with ⟨r, r'⟩
    have up := ou.mono Node.ok.pos
    rcases l' with l' | ⟨rfl, h⟩
    swap
    · exfalso
      dominance only [h.high, left.scale, low, up, Ep.a_pos]
    rcases r' with r' | ⟨rfl, h⟩
    swap
    · exfalso
      dominance only [h.high, freq, low, up, Ep.a_pos]
    exact ⟨by price only [l, r], .inl (by price only [l', r'])⟩
  · intro hr
    rcases left.annulus hr with ⟨rfl, rfl⟩
    rcases right.annulus hr with ⟨t, rfl⟩
    exact ⟨by simpa only [sub_zero] using t, zero_add _⟩
  · intro hr
    rcases left.exterior hr with ⟨l, l'⟩
    rcases right.exterior hr with ⟨r, r'⟩
    exact ⟨add_nonneg l r, by price only [l', r']⟩

theorem turn {b : ℋ Bend} (p : PTurn (lane R δ) b x y) : PTurn R.scene b x y := by
  obtain ⟨e, small, h⟩ := p
  exact ⟨e, small, h.mono turn_lane.mp⟩

variable {S : Scale}

/- Restricted paths use half of scope clearance δ;
even a quarter still lies in the scene zone and admits isolation. -/

theorem zone (d : Scope R δ S) :
    Ev ((lane R (half δ)).zone ⊆ R.scene.zone) := by
  evt [d.zone, d.margin.pos] with z pos
  intro x safe
  exact z x (Region.safeAt.mono safe (by unfold half; price only [pos]))

theorem free (d : Scope R δ S) (p : PFree (lane R (half δ)) x y) : PFree R.scene x y :=
  p.mono_zone (zone d)

theorem relax [Cur] {R : Region} {δ e : ℝ} {x y : Node}
    (z : (lane R δ).zone ⊆ R.scene.zone)
    (h : Reach (lane R δ) e x y) : Reach R.scene e x y := by
  induction h with
  | free h => exact .free (h.mono_zone z)
  | step _ turn free sum ih =>
    exact .step ih (turn_lane.mp turn) (free.mono_zone z) sum

theorem reach (d : Scope R δ S) (p : PReach (lane R (half δ)) x y) : PReach R.scene x y := by
  obtain ⟨e, small, h⟩ := p
  exact ⟨e, small, (Ev.and (zone d) h).mono (fun ⟨z, h⟩ => relax z h)⟩

variable [World] [Rates]

theorem pass_free (d : Scope R δ S) (p : PFree (lane R (half δ)) x y)
    (safe : Ev (R.safeAt (half δ) y.pt)) (clear : Clear R x) :
    Pass R x y := by
  refine ⟨no_glance (half_margin d.margin) p safe clear, forward_reach p.reach, ?_⟩
  intro T t
  have n := p.duration t
  have q := free d p
  cases R with
  | interior =>
    obtain ⟨m, l, a, b⟩ := Rates.free q t
    exact ⟨_, n, l, fun _ => ⟨a, .inl b⟩, nofun, nofun⟩
  | annulus =>
    obtain ⟨t', l⟩ := Rates.annulus q.reach
    exact ⟨_, n, l, nofun, fun _ => ⟨t.unique t', rfl⟩, nofun⟩
  | exterior =>
    obtain ⟨lo, lt, hi, gt, e⟩ := Rates.exterior
    obtain ⟨m, l, a, b⟩ := e q.reach t
    refine ⟨_, n, l, nofun, nofun, fun _ => ⟨le_trans (mul_nonneg ?_ n) a,
      b.trans (mul_le_mul_of_nonneg_right gt.le n)⟩⟩
    exact (mul_nonneg (by norm_num) Ep.κ_pos.le).trans lt.le

omit [World] in
theorem free_zero (p : PFree inside.scene x y) (t : Time x y 0) : Freq x y 0 := by
  obtain ⟨m, l, a, b⟩ := Rates.free p t
  rwa [show m = 0 by rw [mul_zero] at a b; exact le_antisymm b a] at l

omit [World] [Rates] in
theorem turn_clock {b} (h : PTurn inside.scene b x x) :
    K.Mag 0 (exp (x.t-b.t)) := by
  have e : Ev (|x.t-b.t| ≤ ‖x.pt-b.pt‖) := by
    evt []
    rw [← dist_eq_norm]
    exact dist_le_pi_dist x.pt b.pt 0
  exact K.mag_exp_zero (by dominance only [e, h.left_pt])

/-- Rib through a high turn. Clearance and exact Held timing, using
the first and last turns: x → u → v → y. -/
theorem pass_turn (d : Scope inside δ S) {b : ℋ Bend}
    (a : PFree (lane inside (half δ)) x u) (bnd : PTurn inside.scene b u u)
    (high : Ev (H.val ^ (1.0558:ℝ) ≤ u.freq))
    (p : PReach (lane inside (half δ)) u y) (safe : Ev (inside.safeAt (half δ) y.pt)) :
    Pass inside x y := by
  have m := half_margin d.margin
  have xu := turn_short m a bnd
  obtain ⟨v, b', mid, bnd', vy⟩ :
      ∃ (v : ℋ Node) (b' : ℋ Bend), PReach inside.scene u v ∧
      PTurn inside.scene b' v v ∧ PFree (lane inside (half δ)) v y := by
    rcases p.last with f | ⟨u', v, b', pre, t, l⟩
    · exact ⟨_, _, .refl bnd.left, bnd, f⟩
    · exact ⟨_, _, reach d (pre.trans t.reach), (turn t).noop, l⟩
  have path := a.reach.trans p
  refine ⟨no_glance m vy safe (turn_clear bnd'), forward_reach path, ?_⟩
  intro T t
  have t' := path.duration t

  -- Zero frequency cost for each of the three pieces.
  have vl := free d vy
  have first := free d a
  have tail : Time v y 0 := K.mag_exp_zero (Rates.exit vl bnd'.mem bnd'.left_pt)
  obtain ⟨mf, link⟩ := Rates.bends mid bnd.mem bnd'.mem bnd.left_pt bnd'.left_pt
  have pre := free_zero first xu
  have cost := (pre.trans mf bnd.left).trans (free_zero vl tail) bnd'.left
  rw [zero_add, zero_add] at cost
  refine ⟨0, t', cost, fun _ => ⟨?_, .inr ⟨rfl, ?_⟩⟩, nofun, nofun⟩
  · rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg
      (add_nonneg Ep.κ_pos.le (by positivity)) t')

  -- Hence high throughout these endpoints. Now recover wire timing:
  -- t1, t2 remaining at u,v, so T = t1 − t2.
  obtain ⟨t1, bt1, h1⟩ := Rates.remaining bnd.mem
  obtain ⟨t2, bt2, h2⟩ := Rates.remaining bnd'.mem
  have between : Time u v (t1-t2) := by
    have m := ((h1.exp_sub h2).exp_add (turn_clock bnd')).exp_sub (turn_clock bnd)
    rw [add_zero, sub_zero] at m
    apply m.congr
    evt [link]
    congr 1
    price only [link.2]
  have val := t.unique ((xu.trans between).trans tail)
  rw [zero_add, add_zero] at val
  refine ⟨?_, by price only [bt1.2, bt2.1, val], ?_, ?_⟩
  · dominance only [pre, high]
  · intro s st
    refine ⟨_, _, ?_, bnd, first, xu⟩
    have sl : s*Ep.b < t1 := by price only [st, val, bt2.1]
    simpa only [sub_sub_cancel] using
      Scale.lo_exp_iff.mp h1.lo (t1 - s*Ep.b) (sub_pos.mpr sl)
  · intro s st
    refine ⟨_, _, ?_, bnd', vl, tail⟩
    have sl : t2 < s*Ep.b := by price only [st, val, bt1.2]
    simpa only [add_sub_cancel] using
      Scale.bd_exp_iff.mp h2.bd (s*Ep.b - t2) (sub_pos.mpr sl)

theorem pass_rib (d : Scope R δ S) (p : Ev (Rib (lane R (half δ)) mist x y))
    (safe : Ev (R.safeAt (half δ) y.pt)) (clear : Clear R x) : Pass R x y := by
  rcases Ev.or_iff.mp (p.mono Rib.cut) with f | mark
  · exact pass_free d ⟨_, mist_small, f⟩ safe clear
  simp only [Ev.exists_iff, Ev.and_iff] at mark
  obtain ⟨b, u, f, t, h, r⟩ := mark
  have bd : PTurn R.scene b u u := turn ⟨_, mist_small, t⟩
  have eq : R = .interior := by
    have z := bd.mem
    cases R
    · rfl
    all_goals exact (Ev.const_iff.mp (show Ev False from z)).elim
  subst R
  exact pass_turn d ⟨_, mist_small, f⟩ bd h ⟨_, mist_small, r⟩ safe

/-- Train result (any ordinary spill count). -/
theorem pass (d : Scope R δ S) {n : ℕ}
    (p : Ev (Train R (half δ) S mist n x y))
    (safe : Ev (R.safeAt (half δ) y.pt)) (clear : Clear R x) : Pass R x y := by
  induction n generalizing x with
  | zero => exact pass_rib d (p.mono Train.cases_zero) safe clear
  | succ n ih =>
    rcases Ev.or_iff.mp (p.mono Train.cases_succ) with r | step
    · exact pass_rib d r safe clear
    simp only [Ev.exists_iff, Ev.and_iff] at step
    obtain ⟨u, v, r, m, t⟩ := step
    have ou := r.mono fun h => h.path.right
    have ov := t.mono Train.left
    have a := pass_rib d r (m.mono Spill.left) clear
    obtain ⟨c, time, freq⟩ := spill d ou ov m a.clear
    exact a.join (ih t c) ou ov (m.mono Spill.low) time freq

end

/-! ## Uniform margin and readiness -/
section
open Run

variable [Epoch] {R : Region} {δ : ℋ ℝ} {n : ℕ} {S : Scale} {x y : ℋ Node}

theorem clear (d : Margin δ) (h : Ev (Away R.rulings δ x.pt)) : Clear R x := by
  intro l t hl ht touch
  apply touch.pt
  apply d.2.mono_left
  evt [h, hl, ht, d.pos] with h hl ht pos
  rw [Real.norm_of_nonneg pos.le, Real.norm_of_nonneg dist_nonneg]
  exact h _ (Region.mem_rulings.mpr ⟨_, hl, rfl⟩) _ ht

theorem safe_half (d : Margin δ) (h : Ev (R.safeAt δ y.pt)) :
    Ev (R.safeAt (half δ) y.pt) := by
  evt [h, d.pos] with h pos
  exact h.mono (by unfold half; price only [pos])

def Budget [Cur] (R : Region) (δ : ℝ) (S : Scale) (n : ℕ) (η : ℝ) :=
  ∀ x y, Away R.rulings δ x.pt → R.safeAt δ y.pt →
    Train R (half δ) S mist n x y → PoseGap R.rulings η y

variable [World] [Rates]

/-- Uniform pose clearance margin for trains. -/
theorem budget (d : Scope R δ S) :
    ∃ η : ℋ ℝ, Margin η ∧ Ev (Budget R δ S n η) := by
  apply underspill (p := Budget R δ S n)
  intro η _ tiny
  simp only [Budget, Ev.forall_iff, Ev.imp_iff]
  intro x y hx hy p
  have c := pass d p (safe_half d.margin hy) (clear d.margin hx)
  simp only [PoseGap, lineup, Set.forall_mem_image, Ev.forall_iff, Ev.imp_iff]
  intro l hl t ht
  change Ev (η ≤ dist y.pt (along l R t).pt + dist y.dir (along l R t).dir)
  by_contra no
  have lt := (Ev.not_iff.mpr no).mono (fun h => lt_of_not_ge h)
  apply c.clear l t hl ht
  constructor <;> vdom [tiny, lt]

omit [Rates] [World] in
theorem free_ride (a : Pass R x y) (t : Time x y 0) : Freq x y 0 := by
  obtain ⟨m, h⟩ := a.charge t
  suffices m = 0 from this ▸ h.scale
  cases R with
  | interior =>
    obtain ⟨l, r⟩ := h.interior rfl
    rw [mul_zero] at l r
    exact r.elim (fun u => le_antisymm u l) And.left
  | annulus => exact (h.annulus rfl).2
  | exterior =>
    obtain ⟨l, r⟩ := h.exterior rfl
    rw [mul_zero] at r
    exact le_antisymm r l

theorem of_budget (c : Clock) (g : c.Good R)
    (b : Ev (Budget R c.δ c.S n c.η)) (e : Ev (Extract c R)) :
    Ready R c n := by
  intro k I ok away len spills safe
  have trains : Ev (∀ p, I.Reaches c.d (stepReach c R) p →
      Train R (half c.δ) c.S mist n I.start.node p.node) := by
    evt [e, safe, ok, len, spills]
    exact fun _ => e.train safe ok len spills
  have m := g.scope.margin
  have anchor : Clear R I.start.node := clear m away
  have sv (p : ℋ Point) (h : Ev (I.Reaches c.d (stepReach c R) p)) :
      Ev (R.safeAt (half c.δ) p.node.pt) := safe_half m (by evt [safe, h]; exact safe _ h)
  have reach (p : ℋ Point) (h : Ev (I.Reaches c.d (stepReach c R) p)) :
      Pass R I.start.node p.node :=
    pass g.scope (n := n) (by evt [trains, h]; exact trains _ h) (sv _ h) anchor
  constructor
  · evt [trains]
    exact fun _ hp => (trains _ hp).right
  · evt [b, trains, safe, away]
    exact fun _ hp => b I.start.node _ away (safe _ hp) (trains _ hp)
  · intro p q step
    have qr := step.mono fun h => h.1.step h.2
    apply free_ride
    · apply pass (n := 1) g.scope _ (sv _ qr) (reach _ (step.mono And.left)).clear
      evt [e, step, safe]
      exact e.step_train safe step.1 step.2
    · apply K.mag_exp_zero
      have bound : Ev (|q.node.t - p.node.t| ≤ 2) := by
        evt [step]
        price only [step.2.sep.1, step.2.sep.2, c.pos, c.lt_one]
      dominance only [bound]
  · exact fun _ _ h => (reach _ h).charge

end

-- end internal

/-- Path control. Choose the incidence margin (η) before the step scale (D).
Safety still to be verified by the user. See also `Protected`, `Fare`. -/
public theorem ready : Usually (∀ (R : Region) (δ : ℋ ℝ) (S : Scale),
    Scope R δ S → ∀ n : ℕ, ∃ η : ℋ ℝ, Margin η ∧
      ∀ D : Scale, let c := Clock.mk δ S η D; c.Good R → Ready R c n) := /-impl-/ by
  generic e =>
    have : World := ⟨demand% Kit.spacing, demand% Ep.wedges,
      (demand% Ep.flatStation_roomy).tube.buffer, demand% Ep.xArc⟩
    have := demand% Scan.rates
    have ext := demand% extract
    intro R δ S h n
    obtain ⟨η, m, b⟩ := budget (n := n) h
    exact ⟨η, m, fun _ good => of_budget _ good b (ext _ _ good)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Transit
