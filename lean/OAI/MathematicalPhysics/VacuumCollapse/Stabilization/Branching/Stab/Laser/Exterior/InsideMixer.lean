module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Decoder
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.InsideCamera
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserExteriorPacketIO
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Exterior rig

We combine raw slow and fast data, and supply the screens and defect
outputs for our exterior recursion engine. The duplicate-channel convention
is for nonlinear requests; for linear we have a pair with a twist.

Also, the bordered pin response pays extra right hand side along certain
columns. We solve for these payments in the laser expansion itself:
`Ink` contains a `Credit` (both real channels, registered in the
false component), and we keep track of its size through the slow
screen; compare the payment term in `mix`.

Here is the arbitrage between family estimates in our raw data
and estimates available for the defect.

* For the wave component we allow raw data of order one.
  The application of `B.reveal`, riding on a slow medium,
  does not require smallness for this part. In contrast we need genuinely
  small families of the slow data, so they can be decoded.
* `Rehearsal` is our useful generality of smallness, also
  leaving room (unit size) for the twisted variation. `Dispatch` says
  how well such a family decodes. For both mean and beam there is a
  normal and a low mode of control, the latter at frozen scale and
  important for genuine smoothness.
* `Volume` is for the external source and actuation in linear tasks.
  High cost is allowed so long as it still works well enough after
  multiplication by the frequency parameter (a wavelength). In
  nonlinear tasks we can set these sources to zero.
* Putting together these three inputs gives us sensed waves and
  an entire `Concert` with all the raw WKB chain rules and estimates
  at our disposal. Under `Amplifier`, the rig produces output with
  the guarantees needed for recursion. `sheet_music` saves, beyond
  what those output estimates provide, all the extra residual gains
  that are needed for the coefficient solves.

Finally: along finite-degree paths we gate the full deleted residual.
And a half-period shift at raw level is sensed exactly by the rig.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

set_option genInjectivity false
set_option genSizeOf false

/-! ## Credits -/

abbrev Credit (d : ℕ) := V d × V d

namespace Board

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK

variable {θ : Turf} (B : Board θ)

@[ext]
structure Ink where
  slow : Slow θ
  fast : FlashRaw B.count
  credit : Credit B.nCols

namespace Ink

def pack : B.Ink ≃ (Slow θ × FlashRaw B.count × Credit B.nCols) where
  toFun x := (x.1, x.2, x.3)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup B.Ink := (pack B).addCommGroup

instance : Module ℝ B.Ink := (pack B).addEquiv.module ℝ

variable {B}

@[simp] theorem zero_slow : (0 : B.Ink).slow = 0 := rfl

@[simp] theorem add_slow (x y : B.Ink) : (x+y).slow = x.slow + y.slow := rfl

@[simp] theorem sub_slow (x y : B.Ink) : (x-y).slow = x.slow - y.slow := rfl

@[simp] theorem smul_slow (t : ℝ) (x : B.Ink) : (t • x).slow = t • x.slow := rfl

@[simp] theorem zero_fast : (0 : B.Ink).fast = 0 := rfl

@[simp] theorem add_fast (x y : B.Ink) : (x+y).fast = x.fast + y.fast := rfl

@[simp] theorem sub_fast (x y : B.Ink) : (x-y).fast = x.fast - y.fast := rfl

@[simp] theorem smul_fast (t : ℝ) (x : B.Ink) : (t • x).fast = t • x.fast := rfl

@[simp] theorem zero_credit : (0 : B.Ink).credit = 0 := rfl

@[simp] theorem add_credit (x y : B.Ink) : (x+y).credit = x.credit + y.credit := rfl

@[simp] theorem sub_credit (x y : B.Ink) : (x-y).credit = x.credit - y.credit := rfl

@[simp] theorem smul_credit (t : ℝ) (x : B.Ink) : (t • x).credit = t • x.credit := rfl

end Ink
end Board

namespace Credit

/-- Read credits on their own screen at unit weight. -/
def test (d : ℕ) : Screen (Credit d) :=
  (Screen.window (.unit Set.univ)).pull (fun x (_ : ℝ) => x)

lemma valid (d : ℕ) : (test d).Valid :=
  .pull .window (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {d : ℕ} {β : Budget} {A : Hy ℝ} {U : Set P}

lemma ok {x : Hy (Credit d)} : (test d).Ok β A x ↔ ‖x‖ ≲[β] A := by
  rw [test, Screen.ok_pull, Screen.ok_window]
  exact ⟨fun h => (tests_unit.mp h.hi 0 (.of_forall trivial)).val, fun h =>
    ⟨tests_unit.mpr (fun _ _ => .const h),
     .of_forall (tests_unit.mpr fun _ _ => .const (.const _))⟩⟩

lemma family {x : Hy (P → Credit d)} (h : (test d).FamilyOk β A U x) :
    Twin (.unit U) β A x := by
  have take {b : Budget} {a : Hy ℝ} {v : Hy (P → Credit d)}
      (k : Exterior.Family (.unit Set.univ) b a U (fun p (_ : ℝ) => v p)) :
      Tests (.unit U) b a v := by
    refine tests_unit.mpr fun p hp => ?_
    refine (family_unit.mp k p hp 0 (.of_forall trivial)).comp_centered
      (f := fun p => (p, (0 : ℝ)))
      (Ride.centered_id.prodMk ?_)
    change AllJetAt b 1 (fun _ => (0 : ℝ) - 0) p
    exact .const (.const _)
  rw [test, Screen.familyOk_pull, Screen.familyOk_window] at h
  exact ⟨take h.hi, h.lo.mono fun k => take k⟩

end Credit

section PaymentEstimates

variable {P E X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A family of credits, paid out through smooth columns, has joint
jet estimates in parameter and space. -/
lemma payment_jets {b : Budget} {M : Hy ℝ} {p : Hy P} {x : Hy X}
    {L : Hy (E →ₗ[ℝ] X → Y)} {f : Hy (P → E)}
    (hf : AllJetAt b 1 f p)
    (h : ∀ i, AllJetAt b M (L (Module.finBasis ℝ E i)) x) :
    AllJetAt b M (fun y : P × X => L (f y.1) y.2) (p,x) := by
  let B := Module.finBasis ℝ E
  have hf' := hf.comp_centered (f := Prod.fst) (Ride.centered_id (x := (p,x))).fst
  let term : Hy (Fin (Module.finrank ℝ E) → P × X → Y) :=
    fun i y => B.repr (f y.1) i • L (B i) y.2
  have ht i : AllJetAt b M (term i) (p,x) := by
    have a := hf'.clm_comp (.const ‖(B.coord i).toContinuousLinearMap‖)
    have k := (h i).comp_centered (f := Prod.snd) (Ride.centered_id (x := (p,x))).snd
    simpa only [one_mul] using! a.smul k
  refine (AllJetAt.sum (fun i (_ : i ∈ Finset.univ) => ht i)).congr (.of_forall ?_)
  refine .of_forall fun y => ?_
  have e := congrFun (congrArg L (B.sum_repr (f y.1))) y.2
  simpa only [map_sum, map_smul, Finset.sum_apply] using! e.symm

end PaymentEstimates

/-! ## Raw data and screens -/

open Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Engine

/-- Nonlinear or linear, pinned or free. `tangent` for linear.
Nonlinear tasks have unit twist and are free. -/
structure Mode where
  tangent : Bool
  pin : Bool
  z : Hy ℂ

namespace Mode

def straight : Mode := ⟨false, false, 1⟩

def depth (m : Mode) (θ : Turf) : ℝ :=
  if m.tangent then θ.prominence else (θ.prominence : ℝ) + 4

def channel (m : Mode) (i : Bool) := if m.tangent then i else false

def feed (m : Mode) {X : Type} (x : Duo X) (i : Bool) := x (m.channel i)

end Mode

namespace Board

variable {θ : Turf}
variable (B : Board θ)

namespace Ink

variable {B}

def view : B.Ink →ₗ[ℝ] View where
  toFun x := (x.1.field, x.2.1.1, x.2.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Mirror (x y : B.Ink) : Prop where
  slow : y.1 = x.1
  phase : y.2.1 = x.2.1
  amp : AmpMirror x.2.2 y.2.2
  credit : y.3 = x.3

def Reflected (x y : Duo B.Ink) : Prop :=
  ∀ i, (x i).Mirror (y i)

def Tuned (k : ℕ) (x : Duo B.Ink) : Prop :=
  ∀ i, AmpTuned k (x i).2.2

lemma Mirror.zero : Mirror (0 : B.Ink) 0 :=
  ⟨rfl, rfl, (AmpMirror.stable (n := B.count)).zero, rfl⟩

lemma Mirror.add {x y x' y' : B.Ink} (hx : x.Mirror x') (hy : y.Mirror y') :
    (x + y).Mirror (x' + y') := by
  have h1 := congrArg₂ (· + ·) hx.slow hy.slow
  have h2 := congrArg₂ (· + ·) hx.phase hy.phase
  have h3 := (AmpMirror.stable (n := B.count)).add
    (x := (x.2.2, x'.2.2)) (y := (y.2.2, y'.2.2)) hx.amp hy.amp
  exact ⟨h1, h2, h3, congrArg₂ (· + ·) hx.credit hy.credit⟩

lemma Mirror.smul {x y : B.Ink} (hx : x.Mirror y) (t : ℝ) : (t • x).Mirror (t • y) := by
  have h1 := congrArg (t • ·) hx.slow
  have h2 := congrArg (t • ·) hx.phase
  have h3 := (AmpMirror.stable (n := B.count)).smul t (x := (x.2.2, y.2.2)) hx.amp
  exact ⟨h1, h2, h3, congrArg (t • ·) hx.credit⟩

lemma stable : Screen.Stable (fun x : Duo B.Ink × Duo B.Ink => Reflected x.1 x.2) where
  zero _ := Mirror.zero
  add hx hy i := (hx i).add (hy i)
  smul t _ hx i := (hx i).smul t

lemma tuned_stable (k : ℕ) : Screen.Stable (Tuned (B := B) k) where
  zero _ := (AmpTuned.stable (n := B.count)).zero
  add hx hy i := (AmpTuned.stable (n := B.count)).add (hx i) (hy i)
  smul t _ hx i := (AmpTuned.stable (n := B.count)).smul t (hx i)

end Ink

def port : Projection B.key B.Ink := fun _ => Ink.view

/-! ## Raw screens -/

variable (m : Mode)

def slowSource := B.slowPair m.pin m.z (m.depth θ)
def fastSource := B.flashRaw m.pin m.tangent m.z

lemma slow_valid : (B.slowSource m).Valid := B.slowPair_valid ..
lemma fast_valid : (B.fastSource m).Valid := B.flashRaw_valid ..

def ReadsDiag (x : Duo B.Ink) : Prop :=
  m.tangent = false → Diag x

lemma readsDiag_stable : Screen.Stable (B.ReadsDiag m) where
  zero _ := rfl
  add hx hy h := congrArg₂ (· + ·) (hx h) (hy h)
  smul t _ hx h := congrArg (t • ·) (hx h)

def slowInk : Screen (Duo B.Ink) :=
  .and ((B.slowSource m).pull (fun x i => (m.feed x i).1))
    ((Credit.test B.nCols).pull (fun x => (x false).3))

def fastInk : Screen (Duo B.Ink) :=
  (B.fastSource m).pull (fun x i => (m.feed x i).2)

def space : Space (Duo B.Ink) where
  slow := B.slowInk m
  screen := (B.slowInk m).and ((B.fastInk m).and (.require (B.ReadsDiag m)))
  mirror := Ink.Reflected
  tuned k := Ink.Tuned k

lemma slowInk_valid : (B.slowInk m).Valid :=
  .and (.pull (B.slow_valid m) (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
    (.pull (Credit.valid _) (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩))

lemma fastInk_valid : (B.fastInk m).Valid :=
  .pull (B.fast_valid m) (.of_forall ⟨fun _ _ => rfl, fun _ _ => rfl⟩)

lemma space_ok : (B.space m).Ok where
  valid := .and (B.slowInk_valid m)
    (.and (B.fastInk_valid m) (.require (.of_forall (B.readsDiag_stable m))))
  slow := B.slowInk_valid m
  mirror := .of_forall Ink.stable
  tuned k := .of_forall (Ink.tuned_stable k)
  mono h := .of_forall (fun _ hx i => (hx i).mono h)

variable {B m} {β : Budget} {A : Hy ℝ}

lemma space_screen {x : Hy (Duo B.Ink)} :
    (B.space m).screen.Ok β A x ↔
      ((B.slowSource m).Ok β A (fun i => (m.feed x i).1) ∧
       ‖(x false).3‖ ≲[β] A) ∧
      (B.fastSource m).Ok β A (fun i => (m.feed x i).2) ∧
      Ev (B.ReadsDiag m x) := by
  simp only [space, slowInk, fastInk, Screen.ok_and, Screen.ok_pull,
    Credit.ok, Screen.ok_require]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {U : Set P}

lemma space_family {x : Hy (P → Duo B.Ink)} :
    (B.space m).screen.FamilyOk β A U x ↔
      ((B.slowSource m).FamilyOk β A U (fun p i => (m.feed (x p) i).1) ∧
       (Credit.test _).FamilyOk β A U (fun p => (x p false).3)) ∧
      (B.fastSource m).FamilyOk β A U (fun p i => (m.feed (x p) i).2) ∧
      Ev (∀ p ∈ U, B.ReadsDiag m (x p)) := by
  simp only [space, slowInk, fastInk, Screen.familyOk_and, Screen.familyOk_pull,
    Screen.familyOk_require]

end Board

/-- Costs and (unscaled) targets for linear requests. -/
structure Rates (d : ℕ) where
  force : Hy (Duo TenField)
  act : Hy (Duo EnvFn)
  cost : Hy ℝ
  pay : Hy (Credit d →ₗ[ℝ] Duo TenField)

def Rates.ask {d} (L : Rates d) : Hy (ℝ → Credit d → Duo TenField) :=
  fun p c => p • L.force + L.pay c

namespace Board

variable {θ : Turf} (B : Board θ) (o : Organ θ) (φ : Scalar)

/-- Install settings by sampling the mean constraints for the actual profile. -/
def mark (p : ℝ) (a : Duo EnvFn) (q : Duo TenField)
    (r : Scroll θ) (dr : Duo (Scroll θ)) : Folio θ where
  p := p
  r := r
  dr := dr
  m := env B.τ.scene p r.rep
  dm i := denv B.τ.scene p r.rep (dr i).rep + a i
  q := q

def scroll (x : B.Ink) : Scroll θ :=
  ⟨o.run x.1, B.reveal φ (o.run x.1) x.2⟩

def dscroll (z : ℂ) (x : B.Ink) (v : Duo B.Ink) : Duo (Scroll θ) :=
  let dl := o.drun z x.1 (fun i => (v i).1)
  fun i => ⟨dl i, B.dReveal φ (o.run x.1) (dl i) x.2 (v i).2⟩

def record (z : ℂ) (p : ℝ) (a : Duo EnvFn) (q : Duo TenField) (x : B.Ink) (v : Duo B.Ink) :=
  B.mark p a q (B.scroll o φ x) (B.dscroll o φ z x v)

def bed (τ : Bool) (h d : Duo B.Ink) : B.Ink :=
  if τ then h false else d false

def part (τ : Bool) (d : Duo B.Ink) :=
  if τ then d else 0

variable (m : Mode) (L : Rates B.nCols)

def mix : Hy (ℝ → Duo B.Ink → Duo B.Ink → Folio θ) :=
  fun p h d => B.record o φ m.z p (p • L.act) (L.ask p (B.part m.tangent d false).3)
    (B.bed m.tangent h d) (B.part m.tangent d)

/-- The defect ignores background data in nonlinear requests. In linear
requests the active data still have two channels while the nonlinear
profile is shared. -/
def rig : Rig B.Ink where
  bg := B.space .straight
  act := B.space m
  F := fun p h d => B.views m.tangent (B.mix o φ m L p h d)
  wt := B.weight m.z
  cost := L.cost

lemma rig_diag {d : Hy (Duo B.Ink)} (hn : m.tangent = false)
    (h : (B.space m).screen.Ok B.ω.sub 1 d) : Ev (Diag d) :=
  (space_screen.mp h).2.2.mono fun hd => hd hn

lemma views_diag {τ : Bool} (S : Folio θ) (hn : τ = false) : Diag (B.views τ S) := by
  subst τ
  have h : S.front false true = S.front false false := rfl
  exact congrArg B.render h

lemma rig_F_diag {p : Hy ℝ} {h d : Hy (Duo B.Ink)} (hn : m.tangent = false) :
    Ev (Diag ((B.rig o φ m L).F p h d)) :=
  .of_forall (B.views_diag (B.mix o φ m L p h d) hn)

/-! ## Feeding small paths -/

structure ModeReady : Prop where
  straight : m.tangent = false → m = .straight
  allowed : B.Allowed m.pin m.z

open Metric

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℝ)

structure Rehearsal (x : Hy (P → B.Ink)) (v : Hy (P → Duo B.Ink)) : Prop where
  base : ∃ ε : Hy ℝ, Ev (0 < ε) ∧ ε ≺ 1 ∧
    (B.slowSource .straight).FamilyOk .base ε (ball 0 r) (fun j _ => (x j).1)
  tangent : (B.slowSource m).FamilyOk .base 1 (ball 0 r) (fun j i => (v j i).1)
  fast : (B.fastSource .straight).FamilyOk .base 1 (ball 0 r) (fun j _ => (x j).2)
  variation : (B.fastSource m).FamilyOk .base 1 (ball 0 r) (fun j i => (v j i).2)
  credit : (Credit.test B.nCols).FamilyOk .base 1 (ball 0 r) (fun j => (v j false).3)

def Cheap {d : ℕ} (L : Rates d) (r : ℝ) (p : Hy (P → ℝ)) : Prop :=
  ∃ ε : Hy ℝ, Ev (0 < ε) ∧ ε ≺ 1 ∧
    Twin (.unit (ball 0 r)) .base ε (fun j => p j * L.cost)

variable {B o φ m L r}
variable {p : Hy (P → ℝ)} {h d : Hy (P → Duo B.Ink)}

lemma rig_path_cheap (t : (B.rig o φ m L).Path p h d) : Cheap L 1 p :=
  have ⟨ε, hp, he, ht, _⟩ := t
  ⟨ε, hp, he, ht⟩

lemma rehearsal {ε : Hy ℝ} (hm : B.ModeReady m) (hp : Ev (0 < ε)) (he : ε ≺ 1)
    (hh : (B.space .straight).screen.FamilyOk .base ε (ball 0 r) h)
    (hd : (B.space m).screen.FamilyOk .base ε (ball 0 r) d) :
    B.Rehearsal m r (fun j => B.bed m.tangent (h j) (d j))
      (fun j => B.part m.tangent (d j)) := by
  have eb : ε ≲[Budget.base] 1 := Budget.bound_base.mpr he.bound
  cases ht : m.tangent
  · have eq := hm.straight ht
    subst m
    have v := (B.space_ok .straight).valid
    have zero : (B.space .straight).screen.FamilyOk .base 1 (ball (0 : P) r) (fun _ => 0) :=
      v.fzero
    have z := space_family.mp zero
    have d1 := v.fmono hd le_rfl eb
    exact ⟨⟨ε, hp, he, (space_family.mp hd).1.1⟩, z.1.1,
      (space_family.mp d1).2.1, z.2.1, z.1.2⟩
  · have h1 := (B.space_ok .straight).valid.fmono hh le_rfl eb
    have d1 := (B.space_ok m).valid.fmono hd le_rfl eb
    have hd' := space_family.mp d1
    simp only [Mode.feed, Mode.channel, ht, ↓reduceIte] at hd'
    exact ⟨⟨ε, hp, he, (space_family.mp hh).1.1⟩, hd'.1.1,
      (space_family.mp h1).2.1, hd'.2.1, hd'.1.2⟩

lemma rig_path_raw (hm : B.ModeReady m) (t : (B.rig o φ m L).Path p h d) :
    B.Rehearsal m 1 (fun j => B.bed m.tangent (h j) (d j))
      (fun j => B.part m.tangent (d j)) :=
  have ⟨_, hp, he, _, hh, hd⟩ := t
  rehearsal hm hp he hh hd

lemma test_std_scalar (U : Set P) (x : ℝ) :
    Tests.Std (.unit U) (fun _ => x) :=
  tests_unit.mpr fun _ _ => .const (.const _)

lemma twin_scalar (U : Set P) {p ε : Hy ℝ} (hp : p ≲ ε) :
    Twin (.unit U) .base ε (fun _ => p) :=
  ⟨tests_unit.mpr fun _ _ => .const (by ugrow [hp]), .of_forall (test_std_scalar U p)⟩

lemma rig_tiny_path {p₀ : Hy ℝ} {h₀ d₀ : Hy (Duo B.Ink)}
    (t : (B.rig o φ m L).Tiny p₀ h₀ d₀) :
    (B.rig o φ m L).Path (fun (_ : ℝ) => p₀) (fun _ => h₀) (fun _ => d₀) :=
  have ⟨ε, hp, he, ht, hh, hd⟩ := t
  ⟨ε, hp, he, twin_scalar _ ht, (B.space_ok .straight).valid.family hh,
    (B.space_ok m).valid.family hd⟩

variable [Cusp.Engine]

structure Ensemble (B : Board θ) (z : Hy ℂ) (U : Set P)
    (s : Hy (P → Scroll θ)) (ds : Hy (P → Duo (Scroll θ))) : Prop where
  medium : B.Medium U (fun p => (s p).l)
  mediumPair : B.MediumPair z U (fun p => (s p).l) (fun p i => (ds p i).l)
  spark : B.Spark U (fun p => (s p).l) (fun p => (s p).w)
  sparkPair : B.SparkPair z U (fun p => (s p).l) (fun p i => (ds p i).l)
    (fun p => (s p).w) (fun p i => (ds p i).w)
  comet (i) : B.Comet z U s (fun p => ds p i)

abbrev EnsembleStd (B : Board θ) (z : ℂ) (U : Set P)
    (s : P → Scroll θ) (ds : P → Duo (Scroll θ)) :=
  B.Ensemble z U s ds

variable (B o φ m)

structure Dispatch (U : Set P) (x : Hy (P → B.Ink)) (v : Hy (P → Duo B.Ink)) : Prop where
  hums : B.Hums o U (fun p => (x p).1)
  pair : B.HumsPair o m.pin m.z U (fun p => (x p).1) (fun p i => (v p i).1)
  flashes : B.Flashes φ U (fun p => o.run (x p).1) (fun p => (x p).2)
  both : B.FlashPair U m.pin m.tangent m.z
    (fun p => o.run (x p).1)
    (fun p => o.drun m.z (x p).1 (fun i => (v p i).1))
    (fun p => (x p).2) (fun p i => (v p i).2)
    (fun p => (B.scroll o φ (x p)).w) (fun p i => (B.dscroll o φ m.z (x p) (v p) i).w)
  lo : Ev (B.EnsembleStd m.z U (fun p => B.scroll o φ (x p))
    (fun p => B.dscroll o φ m.z (x p) (v p)))

variable {B o φ m} {x : Hy (P → B.Ink)} {v : Hy (P → Duo B.Ink)} {U : Set P}

lemma Dispatch.ensemble (h : B.Dispatch o φ m U x v) :
    B.Ensemble m.z U (fun p => B.scroll o φ (x p))
      (fun p => B.dscroll o φ m.z (x p) (v p)) :=
  ⟨h.hums.medium, h.pair.medium, h.flashes.spark, h.both.spark, h.both.comet⟩

abbrev AllowedStd (B : Board θ) (pin : Bool) (z : ℂ) := B.Allowed pin z

omit [Cusp.Engine] in
private lemma allowed_single {pin : Bool} {z : ℂ} (hu : pin = false → ‖z‖ = 1)
    (hz : Real.exp (-2 * B.τ.γ * B.P) ≤ ‖z‖) :
    B.AllowedStd pin z :=
  ⟨fun hp => .of_forall (hu hp), .const _, .of_forall hz⟩

omit [Cusp.Engine] in
lemma allowed_std {pin : Bool} {z : Hy ℂ} (hz : B.Allowed pin z) :
    Ev (B.AllowedStd pin z) := by
  cases pin
  · filter_upwards [hz.lower, hz.unit rfl] with _ h he using allowed_single (fun _ => he) h
  · exact hz.lower.mono fun hl => allowed_single (by simp) hl

variable [FiniteDimensional ℝ P]

private lemma ensemble_single {pin silent : Bool} {z : ℂ} (hb : B.Decodes φ)
    {x : P → B.Ink} {v : P → Duo B.Ink}
    (hu : IsOpen U) (hz : B.AllowedStd pin z)
    (h : B.MediumStd U (fun p => o.run (x p).1))
    (hd : B.MediumPairStd z U (fun p => o.run (x p).1)
      (fun p => o.drun z (x p).1 (fun i => (v p i).1)))
    (hf : B.WeakFlashStd false false 1 U (fun p _ => (x p).2))
    (hdf : B.WeakFlashStd pin silent z U (fun p i => (v p i).2)) :
    B.EnsembleStd z U (fun p => B.scroll o φ (x p))
      (fun p => B.dscroll o φ z (x p) (v p)) := by
  have pair := hb.pair hu hz h hd hf hdf
  exact ⟨h, hd, (hb.base hu h hf).spark, pair.spark, pair.comet⟩

variable [Tracks]

omit [Cusp.Engine] [Tracks] in
lemma depth_cases (m : Mode) :
    m.depth θ = θ.prominence ∨ m.depth θ = θ.prominence + 4 := by
  unfold Mode.depth
  split <;> simp

lemma Rehearsal.dispatch {p₀ : Page} (hx : B.Rehearsal m r x v)
    (ho : B.Tuned o p₀) (hb : B.Decodes φ) (hr : 0 < r) (hz : B.Allowed m.pin m.z) :
    B.Dispatch o φ m (ball 0 r) x v := by
  obtain ⟨ε, hp, he, hs⟩ := hx.base
  obtain ⟨h, hd⟩ := ho.play hr hp he hs
  have d := hd hz (depth_cases m) hx.tangent
  have hf := weak_of_flash hx.fast
  have hdf := weak_of_flash hx.variation
  refine ⟨h, d, hb.base isOpen_ball h.medium hf,
    hb.pair isOpen_ball hz h.medium d.medium hf hdf, ?_⟩
  filter_upwards [h.std, d.std, allowed_std hz, weak_flash_std hf, weak_flash_std hdf]
    with _ h d hz hf hdf
  exact ensemble_single hb isOpen_ball hz h d hf hdf

end Board

/-! ## Two kinds of raw directions

Along with tuning and symmetry, we record the extra slow-accuracy bookkeeping.
-/

lemma Repeats.pick {X R : Type} [Add X] [AddCommGroup R] [Module ℝ R]
    {v : X} {U : Set X} {f : Duo (X → R)} (h : Repeats 1 v U f) (i : Bool) :
    Repeats 1 v U (fun _ => f i) :=
  fun x hx => turns_one.mpr fun _ => turns_one.mp (h x hx) i

namespace Board

variable {θ : Turf} {B : Board θ} {m : Mode}
variable {β : Budget} {A : Hy ℝ}

lemma slow_dup {d : ℝ} {pin : Bool} {v : Hy (Duo (Slow θ))}
    (h : (B.slowPair pin 1 d).Ok β A v) (i : Bool) :
    (B.slowPair pin 1 d).Ok β A (fun _ => v i) := by
  simp only [slowPair, softPair, timesPair, pagesPair, Screen.ok_and, Screen.ok_pull,
    Screen.ok_tup, Screen.ok_require] at h ⊢
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h
  exact ⟨⟨fun _ => a i, b.mono fun u => ⟨u.1.pick i, u.2.pick i⟩⟩,
    ⟨fun _ => c i, d.mono fun u => u.pick i⟩, fun _ => e i, f.mono fun u => u.pick i⟩

variable (B m)

def alto (s : Duo (Slow θ)) (p : Duo (PhRaw B.count)) (c : Credit B.nCols) : Duo B.Ink :=
  fun i => Ink.mk (m.feed s i) (m.feed p i, 0) c

def tenor (a : Duo (AmpRaw B.count)) : Duo B.Ink :=
  fun i => Ink.mk 0 (0, m.feed a i) 0

def phaseSource := B.phaseRaw m.pin m.z
def ampSource := B.ampRaw m.tangent m.z

lemma phase_valid : (B.phaseSource m).Valid := B.phaseRaw_valid ..
lemma amp_valid : (B.ampSource m).Valid := B.ampRaw_valid ..

def replay (m : Mode) {X : Type} (s : Duo X) (i : Bool) := m.feed (m.feed s) i

variable {B m}

lemma replay_tangent {X : Type} (h : m.tangent = true) :
    replay m (X := X) = fun s => s := by
  funext s i
  simp [replay, Mode.feed, Mode.channel, h]

namespace ModeReady

variable (hm : B.ModeReady m)
include hm

lemma slow {s : Hy (Duo (Slow θ))} (hs : (B.slowSource m).Ok β A s) :
    (B.slowSource m).Ok β A (replay m s) := by
  cases ht : m.tangent
  · have e := hm.straight ht; subst m
    exact slow_dup hs false
  · rw [replay_tangent ht]; exact hs

lemma phase {p : Hy (Duo (PhRaw B.count))} (hp : (B.phaseSource m).Ok β A p) :
    (B.phaseSource m).Ok β A (replay m p) := by
  cases ht : m.tangent
  · have e := hm.straight ht; subst m
    exact phaseRaw_dup hp false
  · rw [replay_tangent ht]; exact hp

lemma amp {a : Hy (Duo (AmpRaw B.count))} (ha : (B.ampSource m).Ok β A a) :
    (B.ampSource m).Ok β A (replay m a) := by
  cases ht : m.tangent
  · have e := hm.straight ht; subst m
    exact ampRaw_dup ha false
  · rw [replay_tangent ht]; exact ha

variable {s : Hy (Duo (Slow θ))} {p : Hy (Duo (PhRaw B.count))}
variable {c : Hy (Credit B.nCols)}
variable {a : Hy (Duo (AmpRaw B.count))} {n : ℕ}

omit hm in
lemma space_slow {x : Hy (Duo B.Ink)} :
    (B.space m).slow.Ok β A x ↔
      (B.slowSource m).Ok β A (fun i => (m.feed x i).1) ∧ ‖(x false).3‖ ≲[β] A :=
  by simp only [space, slowInk, Screen.ok_and, Screen.ok_pull, Credit.ok]

lemma alto_ok (hs : (B.slowSource m).Ok β A s) (hp : (B.phaseSource m).Ok β A p)
    (hc : ‖c‖ ≲[β] A) :
    (B.space m).screen.Ok β A (B.alto m s p c) :=
  space_screen.mpr
    ⟨⟨hm.slow hs, hc⟩, flashRaw_ok.mpr ⟨hm.phase hp, (B.amp_valid m).zero⟩, .of_forall fun ht => by
      have e := hm.straight ht
      subst m
      rfl⟩

lemma alto_coeff (hs : (B.slowSource m).Ok β 1 s) (hp : (B.phaseSource m).Ok β 1 p)
    (hc : ‖c‖ ≲[β] 1) (hn : Even n) :
    Rig.Coeff (B.space m) β n (B.alto m s p c) where
  ok := hm.alto_ok hs hp hc
  parity := .of_forall (by
    intro
    rw [hn.neg_one_pow, one_smul]
    exact fun _ => ⟨rfl, rfl, (AmpMirror.stable (n := B.count)).zero, rfl⟩)
  tuned := ⟨0, .of_forall fun _ => (AmpTuned.stable (n := B.count)).zero⟩

omit hm in
lemma tenor_slow : (B.space m).slow.Ok β A (B.tenor m a) :=
  space_slow.mpr ⟨(B.slow_valid m).zero, by
    change ‖(0 : Credit B.nCols)‖ ≲[β] A; simp only [norm_zero]; exact .zero⟩

lemma tenor_ok (ha : (B.ampSource m).Ok β A a) :
    (B.space m).screen.Ok β A (B.tenor m a) :=
  space_screen.mpr
    ⟨space_slow.mp tenor_slow, flashRaw_ok.mpr ⟨(B.phase_valid m).zero, hm.amp ha⟩,
      .of_forall fun ht => by
        have e := hm.straight ht
        subst m
        rfl⟩

lemma tenor_coeff (ha : (B.ampSource m).Ok β 1 a)
    (mir : ∀ i, Ev (AmpMirror (a i) ((-1 : ℝ) ^ n • a i)))
    (tun : ∃ k, ∀ i, Ev (AmpTuned k (a i))) :
    Rig.Coeff (B.space m) β n (B.tenor m a) where
  ok := hm.tenor_ok ha
  parity := by
    filter_upwards [eventually_all.mpr mir] with _ h i
    have s : (-1 : ℝ) ^ n • (0 : Slow θ) = 0 := smul_zero _
    have p : (-1 : ℝ) ^ n • (0 : PhRaw B.count) = 0 := smul_zero _
    have c : (-1 : ℝ) ^ n • (0 : Credit B.nCols) = 0 := smul_zero _
    exact ⟨s, p, h (m.channel i), c⟩
  tuned := by
    obtain ⟨k, hk⟩ := tun
    refine ⟨k, ?_⟩
    filter_upwards [eventually_all.mpr hk] with _ h i using h (m.channel i)

end ModeReady

def silent (B : Board θ) (v : Duo WaveFn) : Duo (AmpRaw B.count) :=
  fun i => (v i, 0)

lemma Shout.coeff {n : ℕ} {v : Hy (Duo WaveFn)}
    (h : B.Shout m.z n v) (hm : B.ModeReady m) :
    Rig.Coeff (B.space m) B.ω.sub n (B.tenor m (B.silent v)) :=
  hm.tenor_coeff (h.ok m.tangent) h.mirror h.tuned

end Board

/-! ## Playback frequency and target volumes -/

namespace Board

open Metric

variable {θ : Turf} (B : Board θ)
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

def VolumeKnob (z : Hy ℂ) (M : Hy ℝ) (g : Hy (Duo (Sp → R))) :=
  ∀ i (x : Hy Sp), AllJetAt .base (M * B.fee z x) (g i) x

structure Loud (z : Hy ℂ) (L : Rates B.nCols) : Prop where
  limit : Ev (1 ≤ L.cost)
  act : B.VolumeKnob z L.cost L.act
  force : B.VolumeKnob z L.cost L.force
  pay (i) : B.VolumeKnob z 1 (L.pay (Module.finBasis ℝ (Credit B.nCols) i))

abbrev LoudStd (z : ℂ) (M : ℝ) (act : Duo EnvFn) (force : Duo TenField)
    (pay : Credit B.nCols →ₗ[ℝ] Duo TenField) :=
  B.Loud z ⟨force, act, M, pay⟩

structure Target (z : ℂ) (act : Duo EnvFn) (force : Duo TenField) : Prop where
  off (i) : Set.EqOn (act i) 0 B.chip
  act : Repeats z (tx B.P 0) Set.univ act
  force : Repeats z (tx B.P 0) Set.univ force

structure Volume (z : Hy ℂ) (L : Rates B.nCols) : Prop where
  hi : B.Loud z L
  lo : Ev (B.LoudStd z L.cost L.act L.force L.pay)
  target : Ev (B.Target z L.act L.force)
  pay : Ev (∀ c, Repeats z (tx B.P 0) Set.univ (L.pay c))

variable {B} {z : Hy ℂ} {M : Hy ℝ} {L : Rates B.nCols}

lemma Target.smul {z : ℂ} {act : Duo EnvFn} {force : Duo TenField}
    (h : B.Target z act force) (t : ℝ) :
    B.Target z (t • act) (t • force) where
  act x hx := (h.act x hx).smul t
  force x hx := (h.force x hx).smul t
  off i _ hx := smul_eq_zero_of_right t (h.off i hx)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Soundings (B : Board θ) (z : Hy ℂ) (U : Set P) (p : Hy (P → ℝ))
    (act : Hy (P → Duo EnvFn)) (force : Hy (P → Duo TenField)) : Prop where
  p : ∀ q : Hy P, Ev (q ∈ U) → AllJetAt .base 1 p q
  act (i) : B.All .base 1 z U (fun q => act q i)
  force (i) : B.All .base 1 z U (fun q => force q i)

abbrev Recorded (B : Board θ) (z : ℂ) (U : Set P) (p : P → ℝ) (act : P → Duo EnvFn)
    (force : P → Duo TenField) := B.Soundings z U p act force

structure RadioSet (B : Board θ) (z : Hy ℂ) (U : Set P) (p : Hy (P → ℝ))
    (act : Hy (P → Duo EnvFn)) (force : Hy (P → Duo TenField)) : Prop where
  tiny : ∀ q : Hy P, Ev (q ∈ U) → p q ≺ 1
  hi : B.Soundings z U p act force
  lo : Ev (B.Recorded z U p act force)
  target : Ev (∀ q ∈ U, B.Target z (act q) (force q))

variable {p : Hy (P → ℝ)} {U : Set P}

lemma tests_cost {ε : Hy ℝ} (hM : Ev (1 ≤ M))
    (hp : Tests (.unit U) .base ε (fun q => p q * M)) (q : Hy P) (hq : Ev (q ∈ U)) :
    AllJetAt .base ε p q := by
  have hm : 1 ≲ M := .of_le (.of_forall zero_le_one) hM
  have hc : AllJetAt .base 1 (fun _ => M⁻¹) q := .const (by ugrow [hm])
  have j := (tests_unit.mp hp q hq).mul hc
  simp only [mul_one] at j
  exact j.congr (hM.mono fun h => .of_forall fun _ =>
    (mul_inv_cancel_right₀ (ne_of_gt (zero_lt_one.trans_le h)) _).symm)

lemma VolumeKnob.all {g : Hy (Duo (Sp → R))} (h : B.VolumeKnob z M g)
    (hM : Ev (1 ≤ M)) (hp : Tests (.unit U) .base 1 (fun q => p q * M)) (i) :
    B.All .base 1 z U (fun q => p q • g i) := by
  intro q hq x
  have g' : AllJetAt .base (B.fee z x) (fun x => M⁻¹ • g i x) x := by
    have hc : AllJetAt .base M⁻¹ (fun _ => M⁻¹) x := .const (by ugrow [])
    exact (hc.smul (h i x)).mono (by ugrow [])
  have pj := (tests_unit.mp hp q hq).comp_centered (x := (q,x)) (f := Prod.fst)
    Ride.centered_id.fst
  refine (pj.smul (Wedge.jet_const_family q g')).congr ?_
  filter_upwards [hM] with _ hM
  exact .of_forall fun y => by
    have hn : M ≠ 0 := ne_of_gt (zero_lt_one.trans_le hM)
    simp only [Function.uncurry, Pi.smul_apply, smul_smul,
      mul_inv_cancel_right₀ hn]

lemma Loud.soundings (h : B.Loud z L)
    (hp : Tests (.unit U) .base 1 (fun q => p q * L.cost))
    {c : Hy (P → Credit B.nCols)} (hc : Tests (.unit U) .base 1 c) :
    B.Soundings z U p (fun q => p q • L.act) (fun q => L.ask (p q) (c q)) := by
  refine ⟨tests_cost h.limit hp, h.act.all h.limit hp, fun i q hq x => ?_⟩
  let T : Hy (Credit B.nCols →ₗ[ℝ] TenField) :=
    (LinearMap.proj i).comp L.pay
  exact (h.force.all h.limit hp i q hq x).add
    (payment_jets (L := T) (tests_unit.mp hc q hq) (fun e => h.pay e i x))

lemma LoudStd.recorded {z : ℂ} {p : P → ℝ}
    {M : ℝ} {f : Duo EnvFn} {g : Duo TenField} {t}
    (h : B.LoudStd z M f g t)
    (hp : Tests.Std (.unit U) (fun q => p q * M))
    {c} (hc : Tests.Std (.unit U) c) :
    B.Recorded z U p (fun q => p q • f) (fun q => p q • g + t (c q)) :=
  h.soundings hp hc

lemma Volume.radio {r : ℝ} (h : B.Volume z L) (hp : Cheap L r p)
    {c : Hy (P → Credit B.nCols)} (hc : Twin (.unit (ball 0 r)) .base 1 c) :
    B.RadioSet z (ball 0 r) p (fun q => p q • L.act) (fun q => L.ask (p q) (c q)) := by
  obtain ⟨ε,_,he,ht,hl⟩ := hp
  refine ⟨?_, h.hi.soundings (ht.mono (by ugrow [he])) hc.hi, ?_, ?_⟩
  · intro q hq
    ugrow [he,(tests_cost h.hi.limit ht q hq).val]
  · filter_upwards [h.lo,hl,hc.lo] with _ hh hl hc
    exact hh.recorded hl hc
  · filter_upwards [h.target,h.pay] with _ ht hp q _
    exact { (ht.smul (p q)) with force := (ht.smul _).force.add (hp _) }

open Branching.EAlg SmoothBranching.EAlg

structure Theatre (B : Board θ) : Prop extends B.Boxoffice where
  sample : Sample.OK B.τ.scene B.P

section

variable {z : ℂ} {p : ℝ} {s : Scroll θ} {ds : Duo (Scroll θ)}
variable {act : Duo EnvFn} {force : Duo TenField}

namespace Theatre

variable (a : B.Theatre) (hs : B.ScrollProper s)
  (hd : B.ScrollPair s.l z ds)
  (hb : ∀ x ∈ B.now s.l, ∀ t : ℝ, Reduced.Good (s.l.g x + p • s.w.amp (x,t)))

include a hs hb

lemma proper : Sample.Proper B.τ.scene p s.rep where
  toReg := a.toAxle.sensor_reg hs.lilt.fit hs.lilt.lit hs.flash
  good _ hx := hb _ (a.toAxle.sensor_now hs.lilt.fit hx)

omit hb in
lemma range (ht : B.Target z act force) : B.InRange (B.mark p act force s ds) := by
  have ha := a.toAxle
  have off : ∀ y ∈ B.sectorAt s.l, y ∈ B.chip ∧ B.BareAt y := by
    rintro _ ⟨x,hx,rfl⟩
    have hh := (ha.Y_chip hs.lilt.fit).mpr (ha.sector_chip hx)
    exact ⟨hh,(ha.bare a.sample.shrink hh).self_of_nhds⟩
  refine ⟨fun y hy => (off y hy).2.profile _ _, fun i y hy => ?_⟩
  exact (congrArg₂ (· + ·) ((off y hy).2.dprofile _ _ _) (ht.off i (off y hy).1)).trans
    (add_zero _)

include hd

lemma legal [Sample.API] (ht : B.Target z act force)
    (hg : ∀ x ∈ B.now s.l, Reduced.Good (s.l.g x))
    (hm : ContDiff ℝ ∞ (B.mark p act force s ds).m)
    (hdm : ∀ i, ContDiff ℝ ∞ ((B.mark p act force s ds).dm i))
    (hq : ∀ i, ContDiff ℝ ∞ (force i)) :
    (B.mark p act force s ds).Legal B z := by
  have ha := a.toAxle
  have ex := Sample.API.exact a.sample
  have hp := a.proper hs hb
  have he := ha.sensor_echo hs
  refine ⟨hs, hd, ha.isOpen_now hs.lilt.fit, hg, hb, hm, hdm, hq, ex.echo hp he, ?_, ht.force⟩
  have hh := ha.sensor_decho hs.lilt.fit hd.lilt.echo hd.wave_echo
  have hr (i) := ha.sensor_reg (s := ds i) hs.lilt.fit (hd.lilt.lit i) (hd.flash i)
  intro x hx
  exact (ex.decho (dr := fun i => (ds i).rep) hp he hr hh x).add (ht.act x hx)

end Theatre
end

lemma all_cd {z : ℂ} {g : P → Sp → R}
    (h : B.All .base 1 z U g) {q} (hq : q ∈ U) : ContDiff ℝ ∞ (g q) :=
  contDiff_iff_contDiffAt.mpr fun x => aj_cd (Wedge.jet_slice (h q (.of_forall hq) x))

variable [Cusp.Engine]

structure Warm (B : Board θ) (z : Hy ℂ) (U : Set P) (p : Hy (P → ℝ))
    (act : Hy (P → Duo EnvFn)) (force : Hy (P → Duo TenField))
    (s : Hy (P → Scroll θ)) (ds : Hy (P → Duo (Scroll θ))) : Prop
    extends B.Ensemble z U s ds where
  sound : B.Soundings z U p act force
  beat : B.SafeBeat U p s
  cost : ‖z‖ ≐ 1

def program (B : Board θ) (p : P → ℝ) (act : P → Duo EnvFn) (force : P → Duo TenField)
    (s : P → Scroll θ) (ds : P → Duo (Scroll θ)) (q : P) : Folio θ :=
  B.mark (p q) (act q) (force q) (s q) (ds q)

abbrev Live (B : Board θ) (z : ℂ) (U : Set P) (S : P → Folio θ) :=
  B.Concert z U S

namespace Warm

section
variable {act : Hy (P → Duo EnvFn)} {force : Hy (P → Duo TenField)}
  {s : Hy (P → Scroll θ)} {ds : Hy (P → Duo (Scroll θ))}
  (h : B.Warm z U p act force s ds) (ha : B.Theatre)
include h ha

lemma pack : Sample.Pack B.τ.scene U p (fun q => (s q).rep) :=
  ha.toAxle.pack h.medium h.spark h.beat h.sound.p

lemma dpack (i) :
    Sample.DPack B.τ.scene B.P U .base 1 z (fun q => (ds q i).rep) :=
  ha.toAxle.dpack h.medium h.mediumPair h.sparkPair h.cost i

variable [Sample.API]

local notation "out" => (B.program p act force s ds)

lemma m : B.All .base 1 1 U (fun q => (out q).m) := by
  intro q hq x
  simpa [fee] using! (Sample.API.super ha.sample).env (h.pack ha) q hq x

lemma dm (i) : B.All .base 1 z U (fun q => (out q).dm i) :=
  fun q hq x => ((Sample.API.super ha.sample).denv (h.pack ha) (h.dpack ha i) q hq x).add
    (h.sound.act i q hq x)

lemma concert
    (hex : Ev (∀ q ∈ U, B.InRange (out q) ∧ (out q).Legal B z)) :
    B.Concert z U out :=
  ⟨h.medium,h.mediumPair,h.spark,h.sparkPair,h.comet,
    h.sound.p,h.m ha,h.dm ha,h.sound.force,
    hex.mono (fun hh q hq => (hh q hq).1),
    hex.mono (fun hh q hq => (hh q hq).2),
    h.beat⟩

end

lemma live [Sample.API] {z : ℂ} {p : P → ℝ} {act : P → Duo EnvFn} {force : P → Duo TenField}
    {s : P → Scroll θ} {ds : P → Duo (Scroll θ)}
    (h : B.Warm z U p act force s ds) (ha : B.Theatre)
    (ht : ∀ q ∈ U, B.Target z (act q) (force q)) :
    B.Live z U (B.program p act force s ds) := by
  apply h.concert ha
  apply ev_const.mpr
  intro q hq
  have hs : B.ScrollProper (s q) :=
    ⟨ev_const.mp h.medium.proper q hq, ev_const.mp h.spark.flash q hq,
      ev_const.mp h.spark.echo q hq⟩
  have hd : B.ScrollPair (s q).l z (ds q) :=
    ⟨ev_const.mp h.mediumPair.proper q hq, ev_const.mp h.sparkPair.flash q hq,
      ev_const.mp h.sparkPair.echo q hq⟩
  obtain ⟨_,_,sg,g⟩ := h.medium.valid
  obtain ⟨_,_,sb,b⟩ := h.beat
  exact ⟨ha.range hs (ht q hq),
    ha.legal hs hd (fun x hx t => sb _ (ev_const.mp b q hq x hx t)) (ht q hq)
      (fun x hx => sg _ (ev_const.mp g q hq x hx))
      (all_cd (h.m ha) hq)
      (fun i => all_cd (h.dm ha i) hq)
      (fun i => all_cd (h.sound.force i) hq)⟩

end Warm

structure Release (B : Board θ) (z : Hy ℂ) (U : Set P) (S : Hy (P → Folio θ)) : Prop where
  hi : B.Concert z U S
  lo : Ev (B.Live z U S)

omit [Cusp.Engine] in
lemma cost {pin} (hz : B.Allowed pin z) : ‖z‖ ≐ 1 := by
  refine ⟨hz.limited, Bound.trans ?_ (.of_le (.of_forall (Real.exp_pos _).le) hz.lower)⟩
  ugrow [Real.exp_pos (-2 * B.τ.γ * B.P)]

lemma show_live [Sample.API] {pin} {z : ℂ} {p : P → ℝ} {act : P → Duo EnvFn}
    {force : P → Duo TenField}
    {s : P → Scroll θ} {ds : P → Duo (Scroll θ)} (ha : B.Theatre)
    (hz : B.AllowedStd pin z) (h : B.EnsembleStd z U s ds)
    (hr : B.Recorded z U p act force)
    (ht : ∀ q ∈ U, B.Target z (act q) (force q))
    {K : Set (Ten ℝ)} (hc : IsCompact K) (hg : ∀ x ∈ K, Reduced.Good x)
    (hb : ∀ q ∈ U, ∀ x ∈ B.now (s q).l, ∀ t,
      (s q).l.g x + p q • (s q).w.amp (x,t) ∈ K) :
    B.Live z U (B.program p act force s ds) :=
  Warm.live ⟨h,hr,⟨K,hc,hg, .of_forall hb⟩, cost hz⟩ ha ht

lemma live_spec {z : ℂ} {S : P → Folio θ} (h : B.Live z U S) (q) (hq : q ∈ U) :
    B.InRange (S q) ∧ (S q).Legal B z :=
  ⟨ev_const.mp h.range q hq, ev_const.mp h.legal q hq⟩

lemma RadioSet.release [Sample.API] {pin}
    {act : Hy (P → Duo EnvFn)} {force : Hy (P → Duo TenField)}
    {s : Hy (P → Scroll θ)} {ds : Hy (P → Duo (Scroll θ))}
    (hr : B.RadioSet z U p act force) (ha : B.Theatre) (hz : B.Allowed pin z)
    (h : B.Ensemble z U s ds) (hl : Ev (B.EnsembleStd z U s ds)) :
    B.Release z U (B.program p act force s ds) := by
  have hw : B.Warm z U p act force s ds :=
    ⟨h,hr.hi,ha.toAxle.beat h.medium h.spark hr.tiny,cost hz⟩
  have hv : Ev (B.Live z U (B.program p act force s ds)) := by
    obtain ⟨_,hc,hg,hb⟩ := hw.beat
    filter_upwards [allowed_std hz, hl, hr.lo, hr.target, hb] with _ hz hl ho ht hb
    exact show_live ha hz hl ho ht hc hg hb
  exact ⟨hw.concert ha (hv.mono fun h => live_spec h), hv⟩

variable {o : Organ θ} {φ : Scalar} {m : Mode}
  {x : Hy (P → B.Ink)} {v : Hy (P → Duo B.Ink)}

def showpiece (B : Board θ) (o : Organ θ) (φ : Scalar) (m : Mode) (L : Rates B.nCols)
    (p : Hy (P → ℝ)) (x : Hy (P → B.Ink)) (v : Hy (P → Duo B.Ink)) :
    Hy (P → Folio θ) :=
  fun q => B.record o φ m.z (p q) (p q • L.act) (L.ask (p q) (v q false).3) (x q) (v q)

theorem Dispatch.release [Sample.API] {r : ℝ}
    (h : B.Dispatch o φ m (ball 0 r) x v)
    (ha : B.Theatre) (hz : B.Allowed m.pin m.z) (hv : B.Volume m.z L)
    (hp : Cheap L r p)
    (hc : Twin (.unit (ball 0 r)) .base 1 (fun q => (v q false).3)) :
    B.Release m.z (ball 0 r) (B.showpiece o φ m L p x v) :=
  (hv.radio hp hc).release ha hz h.ensemble h.lo

structure StageShow (B : Board θ) (z : Hy ℂ) (U : Set P) (S : Hy (P → Folio θ)) : Prop
    extends B.Release z U S where
  sharp {w : ℝ} : 0 < w → Ev (∀ q ∈ U, B.Lights w (S q))

variable [Tracks]

structure Amplifier (B : Board θ) (o : Organ θ) (φ : Scalar) (m : Mode) (L : Rates B.nCols) : Prop where
  theatre : B.Theatre
  admits : B.ModeReady m
  volume : B.Volume m.z L
  tuned : ∃ pg, B.Tuned o pg
  decodes : B.Decodes φ

variable [Sample.API]

theorem Amplifier.run [FiniteDimensional ℝ P] {r : ℝ} (ha : B.Amplifier o φ m L)
    (hr : 0 < r) (h : B.Rehearsal m r x v) (hp : Cheap L r p) :
    B.StageShow m.z (ball 0 r) (B.showpiece o φ m L p x v) := by
  obtain ⟨_, ho⟩ := ha.tuned
  have d := h.dispatch ho ha.decodes hr ha.admits.allowed
  refine ⟨d.release ha.theatre ha.admits.allowed ha.volume hp (Credit.family h.credit),
    fun hw => ?_⟩
  filter_upwards [d.flashes.shine _ hw h.fast, d.both.shine _ hw h.fast h.variation]
    with _ hf hd q hq using ⟨hf q hq, hd q hq⟩

theorem Amplifier.path [FiniteDimensional ℝ P] {g d : Hy (P → Duo B.Ink)}
    (ha : B.Amplifier o φ m L) (h : (B.rig o φ m L).Path p g d) :
    B.StageShow m.z (ball 0 1) (fun q => B.mix o φ m L (p q) (g q) (d q)) :=
  ha.run zero_lt_one (rig_path_raw ha.admits h) (rig_path_cheap h)

variable [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI]

section
omit [Sample.API] [Tracks]

variable {τ : Bool}

lemma Release.solo [FiniteDimensional ℝ P]
    {S : Hy (P → Folio θ)} (h : B.Release z U S)
    (ha : B.Boxoffice) (hz : Ev (τ = false → z = 1)) :
    Ev (B.Solo z U (pitch θ τ) (fun q => (S q).timbre τ)) := by
  filter_upwards [h.lo, hz] with _ h hz
  exact h.broadcast ha (.of_forall hz)

lemma Release.output [FiniteDimensional ℝ P]
    {S : Hy (P → Folio θ)} (h : B.Release z (ball 0 1) S)
    (ha : B.Boxoffice) (hz : Ev (τ = false → z = 1)) :
    Rig.SmoothOutput (B.weight z) (fun q => B.views τ (S q)) :=
  (h.hi.broadcast ha hz).hears_output ha.toAxle (h.solo ha hz)

lemma StageShow.encore {U : Set ℝ}
    {S : Hy (ℝ → Folio θ)} (h : B.StageShow z U S)
    (ha : B.Boxoffice) (hz : Ev (τ = false → z = 1)) :
    B.Encore z U (pitch θ τ) (fun q => (S q).timbre τ) := by
  refine ⟨h.hi.broadcast ha hz, h.toRelease.solo ha hz, ?_⟩
  intro w hw
  obtain ⟨r,hr,hk⟩ := exists_between (lt_min hw (by norm_num : (0:ℝ) < 16))
  filter_upwards [h.sharp hr,h.hi.legal] with _ hl hg q hq i x hx he t
  have ho : B.Off r x :=
    ha.toAxle.off_rays hx he (lt_min_iff.mp hk).1 (lt_min_iff.mp hk).2
  exact ho.wave (hg q hq) (hl q hq) τ i t

omit [Cusp.Engine] [Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI] in
lemma ModeReady.unit (ha : B.ModeReady m) : Ev (m.tangent = false → m.z = 1) := by
  by_cases h : m.tangent = false
  · rw [ha.straight h]; exact .of_forall (fun _ => rfl)
  exact .of_forall (fun t => (h t).elim)

end

theorem Amplifier.output [FiniteDimensional ℝ P] {g d : Hy (P → Duo B.Ink)}
    (ha : B.Amplifier o φ m L) (h : (B.rig o φ m L).Path p g d) :
    Rig.SmoothOutput (B.weight m.z) (fun q => (B.rig o φ m L).F (p q) (g q) (d q)) :=
  (ha.path h).toRelease.output ha.theatre.toBoxoffice ha.admits.unit

theorem Amplifier.sheet_music {n : ℕ} {C : Cast B.count} {s : Stage} {S : Hy Output}
    (ha : B.Amplifier o φ m L)
    (h : (B.rig o φ m L).Eligible B.key C n s S) :
    ∃ T, B.SheetMusic m.z (pitch θ m.tangent) n S T := by
  obtain ⟨_,_,_,_,path,hc,hc',he⟩ := h.origin
  have k := (ha.path path.path).encore ha.theatre.toBoxoffice ha.admits.unit
  exact k.sheet_music isOpen_ball (mem_ball_self zero_lt_one) hc hc' he h.music

end Board

/-! ## Frequency control -/

namespace Board

open Metric

variable {θ : Turf} {B : Board θ} {o : Organ θ} {φ : Scalar}

private lemma direction_deg {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k} {g : X × ℝ → F}
    (h : ∀ x, Trig k (fun t => g (x,t)))
    {x} (hc : ∀ t, ContDiffAt ℝ ∞ g (x,t)) (v : X) :
    Trig k (fun t => fderiv ℝ g (x,t) (v,0)) := by
  refine Trig.of_hasDerivAt (s := 0) (u := fun y t => g (x+y•v,t)) (.of_forall fun _ => h _) ?_
  intro t
  have hv : HasDerivAt (fun y : ℝ => x+y•v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hj := ((show ContDiffAt ℝ ∞ g (x+(0:ℝ)•v,t) from by simpa using hc t).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt 0 (hv.prodMk (hasDerivAt_const _ t))
  simpa using! hj

lemma reveal_deg {l : Lilt θ} {f : FlashRaw B.count} {k}
    (hf : AmpTuned k f.2) (x) : Trig k (fun t => (B.reveal φ l f).amp (x,t)) :=
  B.carrierFilm_tuned hf l _

lemma dReveal_deg {l dl : Lilt θ} {f df : FlashRaw B.count} {k}
    (hf : AmpTuned k f.2) (hd : AmpTuned k df.2) (x)
    (hc : ∀ t, ContDiffAt ℝ ∞ (B.reveal φ l f).amp (x,t)) :
    Trig k (fun t => (B.dReveal φ l dl f df).amp (x,t)) :=
  (B.dCarrierFilm_tuned hf hd l dl (l.Z x)).sub
    (direction_deg (reveal_deg hf) hc (dl.ξ (l.Z x)))

lemma reveal_mute {l : Lilt θ} {f : FlashRaw B.count} (hf : f.2 = 0) :
    (B.reveal φ l f).amp = 0 := by
  simp [reveal, hf]

lemma dReveal_mute {l dl : Lilt θ} {f df : FlashRaw B.count} (hf : f.2 = 0) (hd : df.2 = 0) :
    (B.dReveal φ l dl f df).amp = 0 := by
  funext x
  simp [dReveal, hf, hd, dCarrierFilm_start, reveal_mute hf]

section
variable {z : ℂ} {p : ℝ} {act : Duo EnvFn} {force : Duo TenField}

lemma record_beat {x : B.Ink} {v : Duo B.Ink} {k}
    (h : (B.record o φ z p act force x v).Legal B z)
    (hx : AmpTuned k x.2.2) (hv : Ink.Tuned k v) :
    (B.record o φ z p act force x v).Degree B (some k) := by
  intro y hy n hn
  have e : k = n := Option.some.inj hn
  subst n
  exact ⟨reveal_deg hx _, fun i => dReveal_deg hx (hv i) _ (h.scroll.flash.amp y hy)⟩

lemma record_degree {g d : Duo B.Ink} {k} {τ}
    (h : (B.record o φ z p act force (B.bed τ g d) (B.part τ d)).Legal B z)
    (hg : Ink.Tuned k g) (hd : Ink.Tuned k d) :
    (B.record o φ z p act force (B.bed τ g d) (B.part τ d)).Degree B (some k) := by
  cases τ
  · exact record_beat h (hd false) (Ink.tuned_stable k).zero
  exact record_beat h (hg false) hd

lemma record_quiet {x : B.Ink} {v : Duo B.Ink}
    (hx : x.2.2 = 0) (hv : ∀ i, (v i).2.2 = 0) (i y) :
    (B.record o φ z p act force x v).Quiet i y :=
  .of_forall fun _ _ => ⟨congrFun (reveal_mute hx) _, congrFun (dReveal_mute hx (hv i)) _⟩

lemma record_zero {τ} {g d} (hg : g = 0) (hd : d = 0) (i y) :
    (B.record o φ z p act force (B.bed τ g d) (B.part τ d)).Quiet i y := by
  subst g
  subst d
  cases τ <;> exact record_quiet rfl (fun _ => rfl) _ _

end

theorem Amplifier.shape [Tracks] [Cusp.Engine] [Sample.API] [EAlg.Reduced.ReducedAPI]
    {m : Mode} {L : Rates B.nCols}
    {p : Hy (ℝ → ℝ)} {g d : Hy (ℝ → Duo B.Ink)}
    (ha : B.Amplifier o φ m L) (h : (B.rig o φ m L).InTune p g d) :
    ∃ k, Ev (∀ i x, Rig.Shape k
      (fun y t => ((B.rig o φ m L).F (p y) (g y) (d y) i).2.2 (x,t))) := by
  obtain ⟨k,hk⟩ := h.tuned
  refine ⟨k,?_⟩
  filter_upwards [(ha.path h.path).lo, ha.admits.unit, hk, h.zero] with _ hl hz hk h0 i x
  refine hl.views_shape ha.theatre.toBoxoffice hz (mem_ball_self zero_lt_one) i ?_
    (fun _ _ => record_zero h0.2.1 h0.2.2 _ _) x
  filter_upwards [ball_mem_nhds 0 zero_lt_one] with y hy
  exact record_degree (ev_const.mp hl.legal y hy) (hk y hy).1 (hk y hy).2

/-! ## Parity -/

open scoped Real Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

lemma mirror_output {S T : Folio θ} {z : ℂ} (h : S.Legal B z)
    (he : ∀ x, S.Change T 1 x x 0 (-π)) (τ) :
    Rig.MirrorOutput (B.views τ S) (B.views τ T) where
  mean i := Set.indicator_congr fun x hx =>
    turns_one.mp ((he x).mean h hx (τ := τ) (fun _ => rfl)) i
  phase i := Set.indicator_congr fun x hx =>
    turns_one.mp ((he x).phase h hx.1 (τ := τ) (fun _ => rfl)) i
  wave i x t := by
    by_cases hx : x ∈ B.E
    · rw [B.views_wave _ _ _ hx, B.views_wave _ _ _ hx]
      have hh := (he x).wave h hx (τ := τ) (fun _ => rfl) (t+π)
      simpa using turns_one.mp hh i
    have aux (t) : (x,t) ∉ padded B.E := hx
    simp [views, render, closeView, Set.indicator_of_notMem (aux _)]

structure Replay (s t : Scroll θ) : Prop where
  slow : t.l = s.l
  φ : t.w.φ = s.w.φ
  amp (x u) : t.w.amp (x,u) = s.w.amp (x,u+π)

section
variable {s t : Scroll θ}

lemma Replay.spin (h : Replay s t) :
    Sample.Spin B.τ.scene π s.rep t.rep :=
  fun _ _ => .of_forall fun y =>
    ⟨congrArg (fun l : Lilt θ => l.g y) h.slow, congrFun h.φ y, h.amp y⟩

private lemma replay_slide {X R : Type} [NormedAddCommGroup X] [NormedAddCommGroup R]
    [NormedSpace ℝ R] {x : X} {f g : X → R} {u v : Duo (X → R)}
    (e : g = f) (d : ∀ i, v i = u i) :
    Slides 1 x 0 f g u v :=
  ⟨.of_forall (fun y => by simp [e]),
    .of_forall fun y => turns_one.mpr fun i => by simp [d]⟩

lemma replay_mark [Sample.API] {ds dt : Duo (Scroll θ)}
    {p : ℝ} {act : Duo EnvFn} {force : Duo TenField} {z : ℂ}
    (ha : B.Theatre) (hg : (B.mark p act force s ds).Legal B z)
    (h : Replay s t) (hd : ∀ i, Replay (ds i) (dt i)) (x) :
    (B.mark p act force s ds).Change (B.mark p act force t dt) 1 x x 0 (-π) := by
  have hs : B.ScrollProper s := hg.scroll
  have hf := hs.lilt.fit
  have hp := ha.proper hs hg.beat
  have hr := (ha.toAxle.sensor_rounds (s := s) hf hs.flash).1
  have ex := Sample.API.exact ha.sample
  constructor
  · rfl
  · exact (congrArg (fun l : Lilt θ => l.Y x) h.slow).trans (add_zero _).symm
  · exact turns_one.mpr fun i => congrArg (fun l : Lilt θ => l.ξ x) (hd i).slow
  · refine replay_slide (ex.spin hp hr h.spin) (fun i => ?_)
    have hc := ha.toAxle.sensor_reg (s := ds i) hf (hg.pair.lilt.lit i) (hg.pair.flash i)
    exact congrArg (· + act i) (ex.dspin hp hr h.spin hc
      (ha.toAxle.sensor_rounds hf (hg.pair.flash i)).1 (hd i).spin)
  · exact .of_forall fun y => turns_one.mpr fun i => by simp [mark]
  · exact replay_slide (congrArg Lilt.g h.slow) (fun i => congrArg Lilt.g (hd i).slow)
  · exact replay_slide h.φ (fun i => (hd i).φ)
  · intro u
    have eq {a b : Scroll θ} (r : Replay a b) (v : Pad) :
        b.w.amp (v+(0,-π)) = a.w.amp v := by
      cases v
      simp [r.amp]
    exact ⟨.of_forall (eq h), .of_forall fun v => turns_one.mpr fun i => eq (hd i) v⟩

end

section

variable {x y : B.Ink}

lemma mirror_reveal (h : x.Mirror y) (l : Lilt θ) :
    Replay ⟨l,B.reveal φ l x.2⟩ ⟨l,B.reveal φ l y.2⟩ where
  slow := rfl
  φ := by simp [reveal, h.phase]
  amp w t := (B.carrierFilm_mirror h.amp l (l.Z w) t).symm

lemma mirror_dReveal {dx dy : B.Ink} (h : x.Mirror y) (d : dx.Mirror dy) (l v : Lilt θ) :
    Replay ⟨v,B.dReveal φ l v x.2 dx.2⟩ ⟨v,B.dReveal φ l v y.2 dy.2⟩ := by
  have r := mirror_reveal (φ := φ) h l
  have e : (B.reveal φ l y.2).φ = (B.reveal φ l x.2).φ := r.φ
  refine ⟨rfl, by simp [dReveal, d.phase, e], ?_⟩
  have ea : (B.reveal φ l y.2).amp = fun z => (B.reveal φ l x.2).amp (z+(0,π)) := by
    funext ⟨w,t⟩
    simpa using r.amp w t
  intro w t
  dsimp only [dReveal, Prod.map_apply]
  rw [ea, fderiv_comp_add_right]
  exact congrArg₂ (· - ·) (B.dCarrierFilm_mirror h.amp d.amp _ _ _ _).symm
    (by simp [Lilt.ξA])

lemma mirror_scroll (h : x.Mirror y) : Replay (B.scroll o φ x) (B.scroll o φ y) := by
  rw [scroll, scroll, h.slow]
  exact mirror_reveal h _

lemma mirror_dscroll {v w : Duo B.Ink} {z}
    (h : x.Mirror y) (d : Ink.Reflected v w) (i) :
    Replay (B.dscroll o φ z x v i) (B.dscroll o φ z y w i) := by
  have e : (fun i => (w i).1) = (fun i => (v i).1) := funext fun i => (d i).slow
  dsimp only [dscroll]
  rw [e, h.slow]
  exact mirror_dReveal h (d i) _ _

lemma record_mirror [Sample.API] {g g' d d' : Duo B.Ink} {z p act force} {τ}
    (ha : B.Theatre) (hl : Ink.Reflected g g') (hr : Ink.Reflected d d')
    (hx : (B.record o φ z p act force (B.bed τ g d) (B.part τ d)).Legal B z) :
    Rig.MirrorOutput
      (B.views τ (B.record o φ z p act force (B.bed τ g d) (B.part τ d)))
      (B.views τ (B.record o φ z p act force (B.bed τ g' d') (B.part τ d'))) := by
  have b : (B.bed τ g d).Mirror (B.bed τ g' d') := by
    cases τ
    · exact hr _
    exact hl _
  have a : Ink.Reflected (B.part τ d) (B.part τ d') := by
    cases τ
    · exact fun _ => Ink.Mirror.zero
    exact hr
  exact mirror_output hx (replay_mark ha hx (mirror_scroll b) (mirror_dscroll b a)) τ

end

namespace Amplifier

variable [Tracks] [Cusp.Engine] [Sample.API] {m : Mode} {L : Rates B.nCols}
  (ha : B.Amplifier o φ m L) {p : Hy ℝ} {g d : Hy (Duo B.Ink)}
include ha

lemma legal (h : (B.rig o φ m L).Tiny p g d) :
    Ev ((B.mix o φ m L p g d).Legal B m.z) :=
  (ha.path (rig_tiny_path h)).hi.legal.mono fun h => h 0 (mem_ball_self zero_lt_one)

lemma mirror {g' d' : Hy (Duo B.Ink)} (h : (B.rig o φ m L).Tiny p g d)
    (hl : Ev (Ink.Reflected g g')) (hr : Ev (Ink.Reflected d d')) :
    Ev (Rig.MirrorOutput ((B.rig o φ m L).F p g d) ((B.rig o φ m L).F p g' d')) := by
  filter_upwards [ha.legal h, hl, hr] with _ hx hl hr
  have e : (B.part m.tangent d' false).3 = (B.part m.tangent d false).3 := by
    cases m.tangent
    · rfl
    · exact (hr _).credit
  dsimp only [rig, mix]
  rw [e]
  exact record_mirror ha.theatre hl hr hx

end Amplifier

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
