module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SolveFees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Simultaneous return control

Cf. ADS `demit`, “Improving the equations while keeping a zero
outlet”. Here, a device allowing one Picard iteration for all the
rows together (the harmonic screen solve, primary detuning solve,
current solve and flow solve). For this to work:

* We formulate balance equations not just when returns are achieved,
  but on the full state space. This uses balances of off-shell
  signals (see current calculation).
* Their joint score has to have identity leading response. The
  iteration then passes through approximate returns with
  approximately solved balances.
* For estimates on differences, we use an extra spectator path.
  We only require a uniform error compared with identity on every
  admissible state, with an arc property on such paths. Then for any two
  close states we can interpolate on such a path with the *path
  parameter itself* varying just a little. Thus the errors are close
  with a gain.
* What it means to solve: at an arbitrarily specified price. No
  convergence of rows needed.

## Row spaces for current balances

Variables answering the two sets of equations related
to Ward pairing are functions on the slow angle circle. The first set
is for the flow (jump across connectors), the second for the compatible
balances (currents).
We keep all coordinates, even if some equations are enforced by
projection; thus **no** linear constraint appears in row validity.
This will make it easy to use the equations in a single Picard iteration
with a leading identity.

Also `FlatPin`, condition tying primary launches (actual, with their
token payment) to a canonical reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

/-- A real row family on the slow angle (no prices). -/
structure RoundRow (c : Chance) {I R : Type} [Reps I R] (x : I → K → K) : Prop where
  lifts : Lifts (Function.uncurry x)
  hol (i w) : Hol (x i) (disc c.η w)
  deck {v} : Turn v → ∀ i w, x i (w + v) = x i w

abbrev WardRow (f : Gateway) :=
  (f.Connector → K → K) × (f.Glider → K → K)

/-- Row validity (no prices). -/
structure WardRow.Valid (f : Gateway) (x : WardRow f) : Prop where
  flow : RoundRow f.c x.1
  current : RoundRow f.c x.2

/-- Valid path in a spectator variable (including price). -/
structure WardRow.Path (f : Gateway) (x : K → WardRow f) : Prop where
  valid (t) : WardRow.Valid f (x t)
  lift_flow : Lifts fun s : K × _ × _ => (x s.1).1 s.2.1 s.2.2
  lift_current : Lifts fun s : K × _ × _ => (x s.1).2 s.2.1 s.2.2
  hol (t) : Hol x (disc 0 t)
  price : Price 0 x

/-- Primary launch within the reference region. -/
structure FlatPin (f : Gateway) (a : f.Glider → K → KC) : Prop where
  real (i w) : (a i w).im = 0
  flat (i w) : Price (f.c.ω * 1e-9) ((a i w).re / (mon f.c.p0 * f.c.primer) - 1)

end

/-! ## Combined state -/

namespace Solve
open ZoomCalc Spool

variable [Request] [Design] [Forecast] [Zoom]

/-- All harmonic screen targets, one per endpoint and positive
harmonic (1 plus index). -/
abbrev RowsE (f : Gateway) :=
  f.Target → Fin f.c.banner → Slice → Fin 2 → KC

/-- All primary glider real rows. -/
abbrev RowsG (f : Gateway) := f.Glider → K → K

/-- Combined state (also combined equation targets). -/
abbrev State (f : Gateway) := RowsE f × RowsG f × WardRow f

variable (f : Gateway)

structure RowsE.Valid (x : RowsE f) : Prop where
  lifts : Lifts fun p : _ × _ × _ => x p.1 p.2.1 p.2.2
  trace (i n) : f.road.TraceAt (f.carrier i) (x i n)

structure Valid (x : State f) : Prop where
  e : RowsE.Valid f x.1
  g : RoundRow f.c x.2.1
  ward : WardRow.Valid f x.2.2

structure Admissible (x : State f) : Prop extends Valid f x where
  price : Price 0 x

structure Path (x : K → State f) : Prop where
  here (t) : Admissible f (x t)
  hol (t) : Hol x (disc 0 t)
  e : Lifts fun p : K × _ × _ × _ => (x p.1).1 p.2.1 p.2.2.1 p.2.2.2
  g : Lifts fun p : K × _ × _ => (x p.1).2.1 p.2.1 p.2.2
  flow : Lifts fun p : K × _ × _ => (x p.1).2.2.1 p.2.1 p.2.2
  current : Lifts fun p : K × _ × _ => (x p.1).2.2.2 p.2.1 p.2.2

variable {f}

theorem Path.ward {x} (h : Path f x) : WardRow.Path f (fun t => (x t).2.2) where
  valid t := (h.here t).ward
  lift_flow := h.flow
  lift_current := h.current
  hol t := (h.hol t).snd.snd
  price t := (h.here t).price.snd.snd

theorem Admissible.path {x} (h : Admissible f x) : Path f (fun _ => x) where
  here _ := h
  hol _ := .const _
  e := LiftsOn.id.snd.post h.e.lifts
  g := LiftsOn.id.snd.post h.g.lifts
  flow := LiftsOn.id.snd.post h.ward.flow.lifts
  current := LiftsOn.id.snd.post h.ward.current.lifts

/-- Requirements on simultaneous score. We do not need to pass liftability
down a parameterized path at this stage, just validity at each point and
arc along the path. -/
structure Corrector (score : State f → State f) (gain : ℝ) : Prop where
  gain_pos : 0 < gain
  valid {x} : Admissible f x → Valid f (score x)
  error {x} : Admissible f x → Price gain (score x - x)
  arc {x} : Path f x → Arc (fun t => score (x t))

/-! ## The row spaces -/

section Round
variable {c : Chance} {I R : Type} [Reps I R]

theorem round_zero : RoundRow c (0 : I → K → K) where
  lifts := LiftsOn.const _
  hol _ _ := .const _
  deck _ _ _ := rfl

theorem round_comb {x y : I → K → K} (hx : RoundRow c x) (hy : RoundRow c y) (a : K) :
    RoundRow c (x - a • y) where
  lifts := hx.lifts.sub ((LiftsOn.const a).smul hy.lifts)
  hol _ _ := (hx.hol ..).sub ((Hol.const a).smul (hy.hol ..))
  deck {v} h i w := by
    change x i _ - a • y i _ = _
    rw [hx.deck h, hy.deck h]
    rfl

end Round

theorem RowsE.Valid.zero : RowsE.Valid f 0 where
  lifts := LiftsOn.const _
  trace _ _ := {
    inner := fun h => (h rfl).elim
    hol := fun _ _ => .const _
    period := fun _ _ _ => rfl }

theorem RowsE.Valid.comb {x y} (hx : RowsE.Valid f x) (hy : RowsE.Valid f y) (a : K) :
    RowsE.Valid f (x - a • y) where
  lifts := hx.lifts.sub ((LiftsOn.const a).smul hy.lifts)
  trace i n := by
    have X := hx.trace i n
    have Y := hy.trace i n
    change f.road.TraceAt _ (fun z => x i n z - a • y i n z)
    exact {
      inner := by
        intro p v h
        by_cases hz : x i n (p, v) = 0
        · refine Y.inner (fun e => h ?_)
          rw [hz, e, smul_zero, sub_zero]
        · exact X.inner hz
      hol := fun p v => (X.hol p v).sub ((Hol.const a).smul (Y.hol p v))
      period := fun h h' z => by rw [X.period h h', Y.period h h'] }

theorem Valid.zero : Valid f 0 where
  e := .zero
  g := round_zero
  ward := ⟨round_zero, round_zero⟩

theorem Valid.comb {x y} (hx : Valid f x) (hy : Valid f y) (a : K) :
    Valid f (x - a • y) where
  e := hx.e.comb hy.e a
  g := round_comb hx.g hy.g a
  ward := ⟨round_comb hx.ward.flow hy.ward.flow a,
    round_comb hx.ward.current hy.ward.current a⟩

theorem Admissible.zero : Admissible f 0 := ⟨.zero, Price.zero⟩

/-! ## Arc gain rowwise -/

section
omit [Request] [Design] [Forecast]

/-- Arc estimates needed on spaces of states, including function spaces. -/
private structure Bounds (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] : Prop where
  gain {u v : K → A} {p q : ℝ} {a : K} :
    Arc u → Arc v → (∀ t, Price p (u t - v t)) →
    a ∈ delta → Price q a → Price (p+q) ((u a - v a) - (u 0 - v 0))
  affine {r : K → K} {U} (x y : A) : Hol r U → Hol (fun t => x - r t • y) U

variable {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B]

private theorem Bounds.cart [Cart A] [ArcTheory] : Bounds A where
  gain hu hv h ha hq :=
    (hu.sub hv).price_sub (fun t _ => h t) ha zero_mem_delta (by rwa [sub_zero])
  affine x y h := (Hol.const _).sub (h.smul (.const _))

private theorem Bounds.prod (A' : Bounds A) (B' : Bounds B) : Bounds (A × B) where
  gain hu hv h ha hq :=
    Price.pair
      (A'.gain hu.fst hv.fst (fun t => (h t).fst) ha hq)
      (B'.gain hu.snd hv.snd (fun t => (h t).snd) ha hq)
  affine x y h :=
    (A'.affine x.1 y.1 h).pair (B'.affine x.2 y.2 h)

private theorem Bounds.fn {I : Type} (A' : Bounds A) : Bounds (I → A) where
  gain hu hv h ha hq i :=
    A'.gain (hu.apply i) (hv.apply i) (fun t => (h t).apply i) ha hq
  affine x y h := hol_pi_iff.mpr (fun i => A'.affine (x i) (y i) h)

end

private theorem bounds [ArcTheory] : Bounds (State f) := by
  have row (I : Type) : Bounds (I → K → K) := .fn (.fn .cart)
  exact .prod (.fn (.fn (.fn .cart))) (.prod (row _) (.prod (row _) (row _)))

/-! ## The test path

Between states `x` and `x-y` when `y` has positive price `q`.
Use path points 0 and `mon q`. For convenience we use global
liftable paths, so need an actual bounded shape.
-/

section
omit [Request] [Design] [Forecast]

private structure Test (q : ℝ) (r : K → K) : Prop where
  lifts : Lifts r
  hol (t) : Hol r (disc 0 t)
  price (t) : Price (-q) (r t)
  zero : r 0 = 0
  full : r (mon q) = 1

private theorem test_exists [ElemTheory] {q : ℝ} (hq : 0 < q) : ∃ r, Test q r := by
  refine ⟨fun t => t * (2+t).smoothTransition * (2-t).smoothTransition * mon (-q),
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ((LiftsOn.id.mul ((LiftsOn.const 2).add .id).smoothTransition).mul
      ((LiftsOn.const 2).sub .id).smoothTransition).mul (.const _)
  · intro a
    refine ((Hol.id.mul ((hol_smoothTransition (2+a)).comp ((Hol.const 2).add .id) ?_)).mul
      ((hol_smoothTransition (2-a)).comp ((Hol.const 2).sub .id) ?_)).mul (.const _)
    · rintro t ht
      rw [mem_disc, add_sub_add_left_eq_sub]
      exact ht
    · rintro t ht
      rw [mem_disc, sub_sub_sub_cancel_left, ← neg_sub t a]
      exact (mem_disc.mp ht).neg
  · intro t
    rcases le_or_gt (2+t) 0 with h|h
    · rw [K.smoothTransition.zero_of_nonpos h, mul_zero, zero_mul, zero_mul]
      exact Price.zero
    rcases le_or_gt (2-t) 0 with j|j
    · rw [K.smoothTransition.zero_of_nonpos j, mul_zero, zero_mul]
      exact Price.zero
    have ht : Price 0 t :=
      (Price.ofNat 2).of_abs_le (abs_le.mpr (by norm_num; constructor <;> linarith))
    simpa only [zero_add] using
      ((ht.mul (Price.smoothTransition (2+t))).mul
        (Price.smoothTransition (2-t))).mul (Price.mon (-q))
  · rw [zero_mul, zero_mul, zero_mul]
  · have h := ((Price.mon q).high hq).abs_lt_mon
    rw [mon_zero, abs_lt] at h
    rw [K.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + mon q),
      K.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - mon q),
      mul_one, mul_one, ← mon_add, add_neg_cancel, mon_zero]

end

variable [ArcTheory]

private theorem test_path {q} {r} (hr : Test q r) {x y}
    (hx : Admissible f x) (hy : Valid f y) (hp : Price q y) :
    Path f (fun t => x - r t • y) where
  here t := ⟨hx.toValid.comb hy _, hx.price.sub (by
    simpa only [neg_add_cancel] using (hr.price t).smul hp)⟩
  hol t := bounds.affine x y (hr.hol t)
  e := (LiftsOn.id.snd.post hx.e.lifts).sub
    ((LiftsOn.id.fst.post hr.lifts).smul (LiftsOn.id.snd.post hy.e.lifts))
  g := (LiftsOn.id.snd.post hx.g.lifts).sub
    ((LiftsOn.id.fst.post hr.lifts).smul (LiftsOn.id.snd.post hy.g.lifts))
  flow := (LiftsOn.id.snd.post hx.ward.flow.lifts).sub
    ((LiftsOn.id.fst.post hr.lifts).smul (LiftsOn.id.snd.post hy.ward.flow.lifts))
  current := (LiftsOn.id.snd.post hx.ward.current.lifts).sub
    ((LiftsOn.id.fst.post hr.lifts).smul (LiftsOn.id.snd.post hy.ward.current.lifts))

/-! ## Picard iteration -/

namespace Corrector
variable [ElemTheory]
variable {score : State f → State f} {gain : ℝ} (ok : Corrector score gain)
include ok

private theorem improve {q : ℝ} (hq : 0 < q) {x} (hx : Admissible f x)
    (hs : Price q (score x)) :
    ∃ y, Admissible f y ∧ Price (q + gain) (score y) := by
  obtain ⟨r, hr⟩ := test_exists hq
  let u := fun t => x - r t • score x
  have path : Path f u := test_path hr hx (ok.valid hx) hs
  refine ⟨_, path.here (mon q), ?_⟩
  have hu : Arc u :=
    (path.hol 0).arc .id fun t ht => by rw [mem_disc, sub_zero]; exact ht
  have p := Price.mon q
  have err := bounds.gain (ok.arc path) hu (fun t => ok.error (path.here t)) (p.high hq) p
  rw [show u 0 = x by dsimp only [u]; rw [hr.zero, zero_smul, sub_zero],
    show score x - x = -(u (mon q)) by dsimp only [u]; rw [hr.full, one_smul, neg_sub],
    sub_neg_eq_add, sub_add_cancel, add_comm gain] at err
  exact err

/-- Solvability with arbitrarily high target price, on an
admissible state. -/
theorem solve (price : ℝ) : ∃ x, Admissible f x ∧ Price price (score x) := by
  have run (n : ℕ) : ∃ x, Admissible f x ∧ Price ((n+1 : ℝ) * gain) (score x) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_add, one_mul]
      exact ⟨0, .zero, by simpa only [sub_zero] using ok.error .zero⟩
    | succ n ih =>
      obtain ⟨x, hx, hs⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ok.improve (mul_pos (by positivity) ok.gain_pos) hx hs
  obtain ⟨n, hn⟩ := exists_nat_gt (price / gain)
  obtain ⟨x, hx, hs⟩ := run n
  exact ⟨x, hx, hs.mono ((div_le_iff₀ ok.gain_pos).mp
    (hn.le.trans (le_add_of_nonneg_right zero_le_one)))⟩

end Corrector
end Solve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
