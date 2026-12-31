module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamScript
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistPlant
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM

/-!
# Shift invariants for cell scripts

Scripts reduce propagation of invariants
through an exact nonlinear epoch solve (or parts thereof) to preservation
through a few operations on fields. Our key test is to move the evaluation
point of the field by a short leap during the deformation of input data,
looking for plot behavior up to twisting by a frequency. Different uses
require different admissible leaps.

Through `Rule.Works` we specify the exact invariants used, and the hypotheses
for their propagation. See `Scene`, `Cruise` and `Propagate` for main proofs.

Then we develop API:

* leap algebra;
* wiggles (leaps with arc increments of the stipulated size) can be passed
  through maps with symbol bounds; straightness;
* mode tests pass to derivatives, perturbed paths, integrals with moving ends;
* convenience for using the invariants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Ep.Twist

open Fifth Cell

variable [Epoch]

/-! ## Invariants -/

/-- Facts used throughout the proofs. -/
class Kit : Prop extends BeamOK, DuctRegions, GoodDucts

/-! Vocabulary. -/

abbrev Here (c : ℋ Cell) (x : ℋ (X 4)) : Prop := (view c).has x
abbrev Has (c : ℋ Cell) (p : ℋ Port) : Prop := Ev (c.Has p)
abbrev Token (q : ℋ Far.Charge) : Prop := Ev (q ∈ carrier.charges)
abbrev Lives (q : ℋ Far.Charge) (x : ℋ (X 4)) : Prop := K.Allowed carrier q x
abbrev Merge (p q r : ℋ Far.Charge) (x : ℋ (X 4)) : Prop := K.Joins carrier p q r x

/-! ### Leaps -/

/-- A leap, with chosen base (need not be on path). -/
@[ext] structure Leap (E : Type) where
  x : E
  path : ℝ → E

namespace Leap
variable {E F G : Type}

def map (f : E → F) (h : Leap E) : Leap F :=
  ⟨f h.x, fun t => f (h.path t)⟩

def map₂ (f : E → F → G) (h : Leap E) (k : Leap F) : Leap G :=
  ⟨f h.x k.x, fun t => f (h.path t) (k.path t)⟩

def still (x : E) : Leap E := ⟨x, fun _ => x⟩

variable [AddCommGroup E]

def delta (h : Leap E) : ℝ → E := fun t => h.path t - h.x

def jump (x : E) (r : ℝ → E) : Leap E := ⟨x, fun t => x + r t⟩

def line [Module ℝ E] (x v : E) : Leap E := jump x (fun t => t • v)

end Leap

section
variable {E : Type}

abbrev dom (t : ℋ ℝ) : Prop := K.Bd 0 t

structure Same (h k : ℋ (Leap E)) : Prop where
  x : Ev (h.x = k.x)
  path {t : ℋ ℝ} : dom t → Ev (h.path t = k.path t)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Wiggle (y : ℝ) (h : ℋ (Leap E)) : Prop where
  plot : K.Plot .arc h.delta
  fine {t : ℋ ℝ} : dom t → K.Fine y (h.delta t)

/-- Straight to precision `z`. -/
def Heads (z : ℝ) (h : ℋ (Leap E)) (v : ℋ E) : Prop :=
  ∀ t : ℋ ℝ, dom t → K.Fine z (h.delta t - t • v)
end

/-! ### Geometry of leaps

The cap floor on a cell depends on the ducts and location.
In particular a regular leg has geometry of cap a except near
bends, where the time cap is higher. Nevertheless the label motions
are still allowed down to a. -/

def Floor (c : ℋ Cell) (y : ℝ) : Prop :=
  a ≤ y ∧ y ≤ 0.051 ∧ (z ≤ y ∨ FineScene c)

open Classical in
def timeCap (c : ℋ Cell) (y : ℝ) (x : ℋ (X 4)) : ℝ :=
  if Ev (c.leg = none) ∨ OffBend x then y else max y (2*a)

/-- The smooth leaps. Usually equivalent to Wiggle, except for some legs. -/
structure Cruise (c : ℋ Cell) (y : ℝ) (h : ℋ (Leap (X 4))) : Prop where
  base : Here c h.x
  euler : Wiggle y h
  time {p : ℋ Port} : Has c p →
    Wiggle (timeCap c y h.x) (h.map (c.tube p).time)
  label {p : ℋ Port} : Has c p →
    Wiggle y (h.map (c.tube p).labels)

/-- Ray leap in terms of time and physical labels. -/
def ray [Cur] (c : Cell) (p : Port) (s : Leap ℝ) (L : Leap (X 3)) : Leap (X 4) :=
  .map₂ (fun v w => (c.tube p).emb (X.cons v w)) s L

abbrev Width (x : ℋ (X 3)) : Prop := K.Bd (-a) x

/-! ### Support

Here and below, label arguments are physical labels (in particular
unscaled). We give a general support invariant. This can be used, e.g.,
to incorporate an additional aperture constraint into the propagation
argument, or to prove pure-row locality.
-/

/-- Support test on charges and corresponding ray test on harmonics.
The ray test is by physical label and is the one passed to trace statements. -/
structure Shade where
  seen : ℋ Far.Charge → ℋ (X 4) → Prop
  lit : ℋ Port → ℋ ℤ → ℋ (X 3) → Prop

structure Shade.Ok (S : Shade) (c : ℋ Cell) (y : ℝ) : Prop where
  low (x : ℋ (X 4)) : S.seen .lf x
  cong {q r : ℋ Far.Charge} {x : ℋ (X 4)} : S.seen q x → Ev (q = r) → S.seen r x
  lit_eq {p : ℋ Port} {n : ℋ ℤ} {x z : ℋ (X 3)} : S.lit p n x → Ev (x = z) → S.lit p n z
  ray {p : ℋ Port} {n : ℋ ℤ} {x : ℋ (X 4)} :
    Here c x → Lives (.harm p n) x →
    (S.seen (.harm p n) x ↔ S.lit p n ((c.tube p).labels x))
  add {p q r : ℋ Far.Charge} {x : ℋ (X 4)} :
    Here c x → Merge p q r x →
    S.seen p x → S.seen q x → S.seen r x
  stable {q : ℋ Far.Charge} {x x' : ℋ (X 4)} :
    Here c x → Lives q x →
    S.seen q x → K.Fine y (x' - x) → S.seen q x'

structure Visible (S : Shade) (q : ℋ Far.Charge) (x : ℋ (X 4)) : Prop where
  lives : Lives q x
  seen : S.seen q x

section
variable {E : Type} [NormedAddCommGroup E]

/-- Support invariant. -/
def Shade.Allows (S : Shade) (c : ℋ Cell) (f : ℋ (Far.Charge → X 4 → E)) : Prop :=
  ∀ q : ℋ Far.Charge, Token q →
    ∀ x : ℋ (X 4), Here c x → ¬ K.Negl (f q x) → Visible S q x

end

/-- Feed/give version tested in physical labels. -/
def Lit (lit : ℋ ℤ → ℋ (X 3) → Prop) (v : ℋ Vertex) (p : ℋ Port) (f : ℋ HTrace) : Prop :=
  ∀ n : ℋ ℤ, Tone n → ∀ x : ℋ (X 3), Width x →
    ¬ K.Negl (f n (toLocal p v x)) → lit n x

def Shade.Load (S : Shade) (c : ℋ Cell) (u : ℋ Feed) : Prop :=
  ∀ p : ℋ Port, Has c p → Ev (c.slot p ∈ c.inputs) →
    Lit (S.lit p) c.vertex p (u (c.slot p))

/-! ### Apertures

Our most common support invariant is specified by a constraint on labels.
The support test on a charge is defined on the nonzero slots of its
word. This lets us handle e.g. pure-row inputs at a multi-row gate,
using that this support cannot extend to other slots, even through a
chain of mixed modes. -/

abbrev Aperture := ℋ Port → ℋ (X 3) → Prop

def word [Cur] (c : Cell) (q : Far.Charge) : Far.Word :=
  q.word board c.vertex

/-- An aperture casts a shade: require a touched ray in the
aperture of each involved slot. -/
def castShade (c : ℋ Cell) (A : Aperture) : Shade where
  seen q x := ∀ i : ℋ Addr, Ev (i ∈ (word c q).support) →
    A (c.port i) ((c.tube (c.port i)).labels x)
  lit p _ := A p

/-- Aperture stable (at the shift scale). -/
def Stable (A : Aperture) (y : ℝ) : Prop :=
  ∀ {p q : ℋ Port} {x z : ℋ (X 3)}, A p x → Ev (p = q) → K.Fine y (z - x) → A q z

def residual [Cur] (c : Cell) (p q r : Far.Charge) : Far.Word :=
  word c p + word c q - word c r

/-- A merger with nonzero residual and inputs passing the shade test. -/
structure Spill (c : ℋ Cell) (A : Aperture) (x : ℋ (X 4)) (p q r : ℋ Far.Charge) : Prop where
  here : Here c x
  joins : Merge p q r x
  ne : Ev (residual c p q r ≠ 0)
  left : (castShade c A).seen p x
  right : (castShade c A).seen q x

/-- Aperture permitting support propagation. Only mergers with nonzero
residual need checking. -/
def Saturated (A : Aperture) (c : ℋ Cell) : Prop :=
  ∀ {x : ℋ (X 4)} {p q r : ℋ Far.Charge}, Spill c A x p q r → (castShade c A).seen r x

/-! ### Rule for leaps along labels -/

structure Rule where
  y : ℝ
  lit : Aperture
  freq : ℋ (Port → X 3 → ℝ)
  lane : ℋ Port → ℋ (Leap (X 3)) → Prop

namespace Rule
variable (R : Rule)

def shade (c : ℋ Cell) : Shade := castShade c R.lit

/-- The label leaps. -/
structure Good (p : ℋ Port) (L : ℋ (Leap (X 3))) : Prop where
  width : Width L.x
  lit : R.lit p L.x
  wiggle : Wiggle R.y L
  lane : R.lane p L

structure Trace (p : ℋ Port) (v : ℋ Vertex) (f : ℋ (ℝ → HTrace)) : Prop where
  lit (t : ℋ ℝ) : dom t → Lit (fun _ => R.lit p) v p (f t)
  mode (n : ℋ ℤ) : Tone n →
    ∀ L : ℋ (Leap (X 3)), R.Good p L →
    K.Mode (fun t => t * (n * R.freq p L.x)) (fun t => f t n (toLocal p v (L.path t)))

def Load (c : ℋ Cell) (u : ℋ (ℝ → Feed)) : Prop :=
  ∀ p : ℋ Port, Has c p → Ev (c.slot p ∈ c.inputs) →
    R.Trace p c.vertex (fun t => u t (c.slot p))

end Rule

/-! ### Rule for spacetime leaps

In addition to `R` we specify a constraint `P` on cruises. -/

abbrev Policy := ℋ (Leap (X 4)) → Prop
abbrev Tool := ℋ ((X 4 → ℂ) → X 4 → ℂ)

namespace Rule
variable (R : Rule) (P : Policy) (c : ℋ Cell)

/-- A tested move. -/
structure Move (h : ℋ (Leap (X 4))) : Prop extends Cruise c R.y h where
  ok : P h

/-- Tag of a charge (via its word). -/
def omegaWord [Cur] (c : Cell) (x : X 4) : Far.Word → ℝ :=
  Far.eval (fun i => R.freq (c.port i) ((c.tube (c.port i)).labels x))

def phase [Cur] (c : Cell) (q : Far.Charge) (x : X 4) (t : ℝ) : ℝ :=
  t * R.omegaWord c x (word c q)

/-- Low movement test. -/
def Slow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (ℝ → X 4 → E)) : Prop :=
  ∀ h : ℋ (Leap (X 4)), R.Move P c h →
    K.Plot .arc (fun t => f t (h.path t))

/-- Preservation required of low tools. -/
def Via (T : Tool) : Prop :=
  ∀ f : ℋ (ℝ → X 4 → ℂ),
    (∀ t : ℋ ℝ, dom t → ∀ x : ℋ (X 4), Here c x → Ev (ContinuousAt (f t) x)) →
    R.Slow P c f → R.Slow P c (fun t => T (f t))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

abbrev Pass (q : ℋ Far.Charge) (h : ℋ (Leap (X 4))) (f : ℋ (ℝ → Far.Charge → X 4 → E)) :=
  K.Mode (R.phase c q h.x) (fun t => f t q (h.path t))

/-- Mode invariant. -/
def Moves (f : ℋ (ℝ → Far.Charge → X 4 → E)) : Prop :=
  ∀ q : ℋ Far.Charge, Token q →
    ∀ h : ℋ (Leap (X 4)), R.Move P c h →
    R.Pass c q h f

/-- Combined invariant. -/
structure Preserved (f : ℋ (ℝ → Far.Charge → X 4 → E)) : Prop where
  allows {t : ℋ ℝ} : dom t → (R.shade c).Allows c (f t)
  moves : R.Moves P c f

end Rule

/-! ### Connecting time leaps

To transport Mode for primitives, we fix the label leap and need to move
the time integral. Allowed time leaps range in a connected set: we ask
for either a fixed allowed velocity throughout (e.g. always zero), or two
velocities in overlapping inner and outer zones. At any base the allowed
jumps are convex. We will integrate piecing together horizontal segments
and vertical segments (in the fibers at a base).
-/

def Leap.mix {E : Type} [AddCommGroup E] [Module ℝ E] (h k : Leap E) (u : ℝ) : Leap E :=
  .map₂ (fun a b => a + u • (b - a)) h k

structure Bridge (c : ℋ Cell) (can : ℋ (Leap ℝ) → Prop) : Prop where
  lo : can (.still c.lo)
  hi : can (.still c.hi)
  vertical {s t : ℋ (Leap ℝ)} (_ : can s) (_ : can t) (_ : Ev (s.x = t.x))
      {u : ℋ ℝ} (_ : Ev (u ∈ Set.Icc 0 1)) :
    can (s.mix t u)
  horizontal :
    (∃ v : ℋ ℝ, ∀ t : ℋ ℝ, Window c t → can (.line t v)) ∨
    (∃ δ v : ℋ ℝ, ∀ t : ℋ ℝ, Window c t →
      (Ev (|t - c.center| ≤ δ) → can (.line t v)) ∧
      (Ev (δ ≤ |t - c.center|) → can (.still t)))

namespace Rule
variable (R : Rule) (P : Policy) (c : ℋ Cell)

/-- A good label leap with a time leap satisfying geometric requirements. -/
structure Course (p : ℋ Port) (L : ℋ (Leap (X 3))) (s : ℋ (Leap ℝ)) : Prop where
  has : Has c p
  good : R.Good p L
  window : Window c s.x
  swing : Wiggle (timeCap c R.y (ray c p s L).x) s

/-- Times allowed in primitive propagation, given a good label leap. -/
structure Can (p : ℋ Port) (L : ℋ (Leap (X 3))) (s : ℋ (Leap ℝ)) :
    Prop extends R.Course c p L s where
  ok : P (ray c p s L)

/-- Tag phase to add to the physical merger. -/
def adjusted [Cur] (c : Cell) (h : Leap (X 4)) (w : Far.Word) (t : ℝ) : ℝ :=
  Far.eval (fun i => K.val * (c.tube (c.port i)).phase (h.path t)) w +
    t * R.omegaWord c h.x w

/-- Conditions for propagation. Separation of merger condition:
assume geometry tag Plot test on nonzero residuals. -/
structure Works : Prop where
  ok : Ev c.Ok
  floor : Floor c R.y
  stable : Stable R.lit R.y
  saturated : Saturated R.lit c
  lane {h : ℋ (Leap (X 4))} :
    R.Move P c h → ∀ p : ℋ Port, Has c p →
    Width ((c.tube p).labels h.x) → R.lit p ((c.tube p).labels h.x) →
    R.lane p (h.map (c.tube p).labels)
  perturb {h k : ℋ (Leap (X 4))} :
    R.Move P c h → Cruise c R.y k → Ev (h.x = k.x) →
    (∀ t : ℋ ℝ, dom t → K.Fine 1 (k.path t - h.path t)) → P k
  bridge {p : ℋ Port} {L : ℋ (Leap (X 3))} :
    Has c p → R.Good p L → Bridge c (R.Can P c p L)
  merger {h : ℋ (Leap (X 4))} :
    R.Move P c h → ∀ {p q r : ℋ Far.Charge}, Spill c R.lit h.x p q r →
    K.Plot .arc (fun t => Carrier.cis (R.adjusted c h (residual c p q r) t))

end Rule

end Ep.Twist
end

open scoped Accelerate FastAdditive
attribute [local instance high] StableAttractors.Scale.twistTower

/-! ## Leap algebra -/

section
namespace Ep.Twist

open Scale

variable {E F G : Type} {h k l : ℋ (Leap E)} {t : ℋ ℝ}

namespace Leap

@[simp] theorem map_x (f : E → F) (h : Leap E) : (h.map f).x = f h.x := rfl
@[simp] theorem map_path (f : E → F) (h : Leap E) (t : ℝ) :
    (h.map f).path t = f (h.path t) := rfl

@[simp] theorem map₂_x (f : E → F → G) (h : Leap E) (k : Leap F) :
    (map₂ f h k).x = f h.x k.x := rfl
@[simp] theorem map₂_path (f : E → F → G) (h : Leap E) (k : Leap F) (t : ℝ) :
    (map₂ f h k).path t = f (h.path t) (k.path t) := rfl

@[simp] theorem still_x (x : E) : (still x).x = x := rfl
@[simp] theorem still_path (x : E) (t : ℝ) : (still x).path t = x := rfl

variable [AddCommGroup E]

@[simp] theorem jump_x (x : E) (r : ℝ → E) : (jump x r).x = x := rfl
@[simp] theorem jump_path (x : E) (r : ℝ → E) (t : ℝ) :
    (jump x r).path t = x + r t := rfl
@[simp] theorem jump_delta (x : E) (r : ℝ → E) : (jump x r).delta = r :=
  funext fun _ => add_sub_cancel_left ..

@[simp] theorem still_delta (x : E) : (still x).delta = 0 :=
  funext fun _ => sub_self ..

theorem x_add_delta (h : Leap E) (t : ℝ) : h.x + h.delta t = h.path t :=
  add_sub_cancel ..

variable [Module ℝ E]

@[simp] theorem line_x (x v : E) : (line x v).x = x := rfl
@[simp] theorem line_path (x v : E) (t : ℝ) :
    (line x v).path t = x + t • v := rfl
@[simp] theorem line_delta (x v : E) (t : ℝ) :
    (line x v).delta t = t • v :=
  add_sub_cancel_left ..

@[simp] theorem mix_x (h k : Leap E) (u : ℝ) :
    (mix h k u).x = h.x + u • (k.x - h.x) := rfl
@[simp] theorem mix_path (h k : Leap E) (u t : ℝ) :
    (mix h k u).path t = h.path t + u • (k.path t - h.path t) := rfl
@[simp] theorem mix_delta (h k : Leap E) (u t : ℝ) :
    (mix h k u).delta t = h.delta t + u • (k.delta t - h.delta t) := by
  unfold delta
  rw [mix_path, mix_x, add_sub_add_comm, ← smul_sub, sub_sub_sub_comm (k.path t)]

end Leap

namespace Same

theorem of_eq (he : Ev (h = k)) : Same h k where
  x := by evt [he]; rw [he]
  path _ := by evt [he]; rw [he]

theorem refl : Same h h := of_eq (Ev.all rfl)

theorem symm (he : Same h k) : Same k h :=
  ⟨he.x.mono Eq.symm, fun ht => (he.path ht).mono Eq.symm⟩

theorem trans (he : Same h k) (he' : Same k l) : Same h l where
  x := by
    evt [he.x, he'.x] with h1 h2
    exact h1.trans h2
  path ht := by
    evt [he.path ht, he'.path ht] with h1 h2
    exact h1.trans h2

theorem map (he : Same h k) (f : ℋ (E → F)) : Same (h.map f) (k.map f) where
  x := he.x.mono (congrArg f)
  path ht := (he.path ht).mono (congrArg f)

theorem delta [AddCommGroup E] (he : Same h k) (ht : dom t) : Ev (h.delta t = k.delta t) := by
  evt [he.x, he.path ht] with h1 h2
  rw [Leap.delta, Leap.delta, h1, h2]

end Same

theorem dom_Icc (ht : Ev (t ∈ Set.Icc 0 1)) : dom t := by
  apply Bd.of_le
  evt [ht]
  rw [Real.rpow_zero, Real.norm_of_nonneg ht.1]
  exact ht.2

end Ep.Twist
end

section
namespace Scale

/-! Convenience lemmas for differences bounded by some power,
a relation we frequently use for points in domains/codomains. -/

variable {K : Scale} {E F ι : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y z : ℋ E} {d : ℝ}

namespace Bd

theorem stay : K.Bd d (x - x) :=
  zero.congr (Ev.all (sub_self _).symm)

theorem via_eq (he : Ev (x = y)) : K.Bd d (x - y) :=
  zero.congr (he.mono fun h => (sub_eq_zero.mpr h).symm)

theorem back (h : K.Bd d (x - y)) : K.Bd d (y - x) :=
  h.neg.congr (Ev.all (neg_sub ..))

theorem hop (h : K.Bd d (x - y)) (h' : K.Bd d (y - z)) : K.Bd d (x - z) :=
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

theorem land (h : K.Bd d (x - y)) (hy : K.Bd d y) : K.Bd d x :=
  (h.add hy).congr (Ev.all (sub_add_cancel ..))

end Bd

namespace Fine

theorem stay : K.Fine d (x - x) :=
  zero.congr (Ev.all (sub_self _).symm)

theorem via_eq (he : Ev (x = y)) : K.Fine d (x - y) :=
  zero.congr (he.mono fun h => (sub_eq_zero.mpr h).symm)

theorem back (h : K.Fine d (x - y)) : K.Fine d (y - x) :=
  h.neg.congr (Ev.all (neg_sub ..))

theorem hop (h : K.Fine d (x - y)) (h' : K.Fine d (y - z)) : K.Fine d (x - z) :=
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

theorem land (h : K.Fine d (x - y)) (hy : K.Fine d y) : K.Fine d x :=
  (h.add hy).congr (Ev.all (sub_add_cancel ..))

end Fine

theorem FineBox.hop [NormedSpace ℝ E] [Axes E ι] {c : ι → ℝ}
    (h : K.FineBox c (x - y)) (h' : K.FineBox c (y - z)) : K.FineBox c (x - z) :=
  (h.add h').congr (Ev.all (sub_add_sub_cancel ..))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem Fine.pair {w : ℋ F} (hx : K.Fine d x) (hw : K.Fine d w) :
    K.Fine d (x, w) := by
  refine ((hx.map (ContinuousLinearMap.inl ℝ E F)).add
    (hw.map (ContinuousLinearMap.inr ℝ E F))).congr ?_
  evt []
  ext
  · exact add_zero _
  · exact zero_add _

end Scale
end

section
namespace Ep.Twist

open Scale
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d e b z : ℝ} {h k : ℋ (Leap E)} {v w : ℋ E} {t : ℋ ℝ}

namespace Wiggle

theorem mono (hh : Wiggle d h) (he : e ≤ d) : Wiggle e h where
  plot := hh.plot
  fine ht := (hh.fine ht).mono he

theorem of_delta (hh : Wiggle d h)
    (he : ∀ t : ℋ ℝ, dom t → Ev (h.delta t = k.delta t)) : Wiggle d k where
  plot := hh.plot.congr he
  fine ht := (hh.fine ht).congr (he _ ht)

theorem congr (hh : Wiggle d h) (he : Same h k) : Wiggle d k :=
  hh.of_delta fun _ => he.delta

theorem step (hh : Wiggle d h) (ht : dom t) : K.Fine d (h.path t - h.x) :=
  hh.fine ht

theorem still (x : ℋ E) : Wiggle d (.still x) where
  plot := by simp only [Leap.still_delta]; exact Plot.zero
  fine _ := Fine.stay

theorem jump (x : ℋ E) {r : ℋ (ℝ → E)}
    (hp : K.Plot .arc r) (hf : ∀ t : ℋ ℝ, dom t → K.Fine d (r t)) :
    Wiggle d (.jump x r) where
  plot := by simp only [Leap.jump_delta]; exact hp
  fine ht := by simp only [Leap.jump_delta]; exact hf _ ht

theorem line (x : ℋ E) (hv : K.Fine d v) : Wiggle d (.line x v) :=
  jump x ((K.plot_id .arc).smul (.const hv.bd.modt)) fun _ ht => hv.smul ht

theorem mix (hh : Wiggle d h) (hk : Wiggle d k) {u : ℋ ℝ} (hu : dom u) :
    Wiggle d (h.mix k u) where
  plot :=
    (hh.plot.add ((Plot.const hu.modt).smul (hk.plot.sub hh.plot))).congr
      fun _ _ => Ev.all (Leap.mix_delta ..).symm
  fine ht :=
    ((hh.fine ht).add (((hk.fine ht).sub (hh.fine ht)).smul hu)).congr
      (Ev.all (Leap.mix_delta ..).symm)

theorem linear (hh : Wiggle d h) (L : E →L[ℝ] F) :
    Wiggle d (h.map L) where
  plot := (hh.plot.map L).congr fun _ _ => Ev.all (map_sub ..)
  fine ht := ((hh.fine ht).map L).congr (Ev.all (map_sub ..))

end Wiggle

namespace Heads

theorem mono (hh : Heads d h v) (he : e ≤ d) : Heads e h v :=
  fun _ ht => (hh _ ht).mono he

theorem velocity (hh : Heads d h v) (hw : K.Fine d (w - v)) : Heads d h w := by
  intro t ht
  apply (hh t ht).hop
  exact (hw.back.smul ht).congr (Ev.all (smul_sub ..))

theorem nearby (hh : Heads d h v)
    (hk : ∀ t : ℋ ℝ, dom t → K.Fine d (k.delta t - h.delta t)) :
    Heads d k v :=
  fun _ ht => (hk _ ht).hop (hh _ ht)

theorem congr (hh : Heads d h v) (he : Same h k) : Heads d k v :=
  hh.nearby fun _ ht => Fine.via_eq (he.symm.delta ht)

theorem line (x v : ℋ E) : Heads d (.line x v) v :=
  fun _ _ => Fine.via_eq (Ev.all (Leap.line_delta ..))

theorem tiny : Heads d h 0 ↔ ∀ t : ℋ ℝ, dom t → K.Fine d (h.delta t) := by
  unfold Heads
  simp only [smul_zero, sub_zero]

theorem zero (hh : Wiggle d h) : Heads d h 0 :=
  tiny.mpr fun _ ht => hh.fine ht

theorem fine (hh : Heads d h v) (hw : Wiggle e h) (hed : e ≤ d) : K.Fine e v := by
  have one : dom (1 : ℋ ℝ) := K.const_bd _
  exact (((hh 1 one).mono hed).back.land (hw.fine one)).congr (Ev.all (one_smul ..))

theorem linear (hh : Heads d h v) (L : E →L[ℝ] F) : Heads d (h.map L) (L v) := by
  intro t ht
  refine ((hh t ht).map L).congr ?_
  evt []
  rw [Leap.delta, map_sub, map_sub, map_smul]
  rfl

theorem prodMk {l : ℋ (Leap F)} {w : ℋ F} (hh : Heads d h v) (hl : Heads d l w) :
    Heads d (.map₂ Prod.mk h l) (v, w) :=
  fun t ht => (hh t ht).pair (hl t ht)

theorem mix (hh : Heads d h v) (hk : Heads d k w) {u : ℋ ℝ} (hu : dom u) :
    Heads d (h.mix k u) (v + u • (w - v)) := by
  intro t ht
  refine ((hh t ht).add (((hk t ht).sub (hh t ht)).smul hu)).congr ?_
  evt []
  rw [Leap.mix_delta, smul_add, smul_comm t u, smul_sub t,
    add_sub_add_comm, ← smul_sub, sub_sub_sub_comm (k.delta t)]

theorem mix_same (hh : Heads d h v) (hk : Heads d k v) {u : ℋ ℝ} (hu : dom u) :
    Heads d (h.mix k u) v := by
  simpa only [sub_self, smul_zero, add_zero] using hh.mix hk hu

end Heads

/-! ## Mapping through symbols -/

section Boxes

variable [Axes E ι] {c : ι → ℝ} {f : ℋ (E → F)}

/-- The small-increment test via the directional derivative. -/
theorem fine_diff {x y : ℋ E} (hy : K.FineBox c (y - x))
    (hf : ∀ z : ℋ E, K.FineBox c (z - x) →
      Ev (DifferentiableAt ℝ f z) ∧ K.Fine b (fderiv ℝ f z (y - x))) :
    K.Fine b (f y - f x) := by
  have on_seg (z : ℋ E) (hz : Ev (z ∈ segment ℝ x y)) : K.FineBox c (z - x) := by
    simp only [segment_eq_image', Set.mem_image] at hz
    obtain ⟨t, ht⟩ := Ev.exists_iff.mp hz
    obtain ⟨ht, he⟩ := Ev.and_iff.mp ht
    refine (hy.smul (dom_Icc ht)).congr ?_
    evt [he]
    rw [← he, add_sub_cancel_left]
  obtain ⟨z, hz, hb⟩ := mvt_segment fun z hz => (hf z (on_seg z hz)).1
  exact (hf z (on_seg z hz)).2.mono_left hb

variable [Finite ι]

/-- Abbreviation for anisotropic drift bounds. -/
abbrev Pace (c : ι → ℝ) (b : ℝ) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  K.g.Drift ⊤ f x (fun i => K.val ^ c i) (K.val ^ b)

theorem pace_fine {x y : ℋ E}
    (hf : ∀ z : ℋ E, K.FineBox c (z - x) → Pace c (-b) f z)
    (hy : K.FineBox c (y - x)) : K.Fine b (f y - f x) := by
  apply fine_diff hy
  intro z hz
  have h := hf z hz
  refine ⟨h.uc.diff le_top, ?_⟩
  let := Fintype.ofFinite ι
  simp only [fderiv_eq_sum]
  apply Fine.sum
  intro i _
  have hi : K.Bd (c i - b) (pd i f z) := by
    refine bd_iff_dom.mpr ((h.pd (l := ⊤) i le_top).val.congr_right ?_)
    evt []
    rw [← Real.rpow_add K.pos, add_comm]
    rfl
  simpa only [sub_sub_cancel] using (hy i).smul_bd hi

theorem wander_fine {x y : ℋ E}
    (hf : ∀ z : ℋ E, K.Fine d (z - x) → K.Wander d (-b) f z)
    (hy : K.Fine d (y - x)) : K.Fine b (f y - f x) :=
  pace_fine (fun z hz => hf z hz.fine) hy.box

structure Box (c : ι → ℝ) (h : ℋ (Leap E)) : Prop where
  plot : K.Plot .arc h.delta
  step {t : ℋ ℝ} : dom t → K.FineBox c (h.path t - h.x)

omit [Finite ι] in
theorem Wiggle.box (hh : Wiggle d h) : Box (fun _ => d) h where
  plot := hh.plot
  step ht := (hh.step ht).box

theorem Box.wiggle (hh : Box (fun _ => d) h) : Wiggle d h where
  plot := hh.plot
  fine ht := (hh.step ht).fine

omit [Finite ι] in
theorem Box.mono (hh : Box c h) {c' : ι → ℝ} (hc : ∀ i, c' i ≤ c i) : Box c' h where
  plot := hh.plot
  step ht := (hh.step ht).mono hc

/-- Symbol evaluation on a leap. -/
theorem Box.eval (hh : Box c h) {u : ℋ (ℝ → E → F)}
    (hf : ∀ t : ℋ ℝ, dom t → ∀ z : ℋ E, K.FineBox c (z - h.x) →
      K.ASym c b (u t) z)
    (hp : ∀ z : ℋ E, K.FineBox c (z - h.x) → K.Plot .arc (fun t => u t z)) :
    K.Plot .arc (fun t => u t (h.path t)) :=
  plot_eval_box hf hp hh.plot fun _ => hh.step

theorem Box.fixed (hh : Box c h)
    (hf : ∀ z : ℋ E, K.FineBox c (z - h.x) → K.ASym c b f z) :
    K.Plot .arc (fun t => f (h.path t)) :=
  hh.eval (u := fun _ => f) (fun _ _ => hf) fun z hz =>
    Plot.const (bd_iff_dom.mpr (hf z hz).val).modt

theorem Box.map (hh : Box c h)
    (hf : ∀ z : ℋ E, K.FineBox c (z - h.x) → Pace c (-b) f z) :
    Wiggle b (h.map f) where
  plot := hh.fixed (f := fun z => f z - f h.x) fun z hz =>
    ((hf z hz).sub (.const (f h.x))).sym (pace_fine hf hz).bd.dom
  fine ht := (pace_fine hf (hh.step ht) :)

theorem Wiggle.eval (hh : Wiggle d h) {u : ℋ (ℝ → E → F)}
    (hf : ∀ t : ℋ ℝ, dom t → ∀ z : ℋ E, K.Fine d (z - h.x) →
      K.Sym d b (u t) z)
    (hp : ∀ z : ℋ E, K.Fine d (z - h.x) → K.Plot .arc (fun t => u t z)) :
    K.Plot .arc (fun t => u t (h.path t)) :=
  plot_eval hf hp hh.plot fun _ => hh.step

theorem Wiggle.fixed (hh : Wiggle d h)
    (hf : ∀ z : ℋ E, K.Fine d (z - h.x) → K.Sym d b f z) :
    K.Plot .arc (fun t => f (h.path t)) :=
  hh.box.fixed fun z hz => hf z hz.fine

theorem Wiggle.map (hh : Wiggle d h)
    (hf : ∀ z : ℋ E, K.Fine d (z - h.x) → K.Wander d (-b) f z) :
    Wiggle b (h.map f) :=
  hh.box.map fun z hz => hf z hz.fine

end Boxes

/-! ### Split coordinates -/

section
variable {n : ℕ}

/-- The duct box coordinates. -/
def split (d e : ℝ) (i : Fin (n+1)) : ℝ :=
  if i = 0 then d else e

def Leap.cons (s : Leap ℝ) (L : Leap (X n)) : Leap (X (n+1)) :=
  .map₂ X.cons s L

namespace Leap
variable (s : Leap ℝ) (L : Leap (X n))

@[simp] theorem cons_x : (s.cons L).x = X.cons s.x L.x := rfl
@[simp] theorem cons_path (t : ℝ) : (s.cons L).path t = X.cons (s.path t) (L.path t) := rfl
@[simp] theorem cons_delta (t : ℝ) : (s.cons L).delta t = X.cons (s.delta t) (L.delta t) :=
  (X.cons_sub ..).symm

theorem splice (h : Leap (X (n+1))) :
    (h.map (· 0)).cons (h.map X.tail) = h := by
  exact Leap.ext (X.cons_tail _) (funext fun _ => X.cons_tail _)

end Leap

private def cl : ℝ × X n →L[ℝ] X (n+1) :=
  (X.consEquiv n).toContinuousLinearEquiv.toContinuousLinearMap

theorem split_box {x : ℋ (X (n+1))} :
    K.FineBox (split d e) x ↔ K.Fine d (x 0) ∧ K.Fine e (X.tail x) := by
  constructor
  · intro h
    constructor
    · simpa only [split, ↓reduceIte] using! h 0
    · apply FineBox.fine
      intro i
      simpa only [split, Fin.succ_ne_zero, ↓reduceIte] using! h i.succ
  · rintro ⟨h, k⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [split, ↓reduceIte]
      exact h
    · simp only [split, Fin.succ_ne_zero, ↓reduceIte]
      exact k.box j

theorem split_le {b d e : ℝ} (hd : b ≤ d) (he : b ≤ e) (i : Fin (n+1)) :
    b ≤ split d e i := by
  unfold split
  split
  · exact hd
  · exact he

theorem fine_cons {u : ℋ ℝ} {x : ℋ (X n)}
    (hu : K.Fine d u) (hx : K.Fine e x) :
    K.FineBox (split d e) (X.cons u x) := by
  rw [split_box]
  simp only [X.cons_zero, X.tail_cons]
  exact ⟨hu, hx⟩

variable {s : ℋ (Leap ℝ)} {L : ℋ (Leap (X n))} {r : ℋ (Leap (X (n+1)))}

theorem Wiggle.splitBox (hs : Wiggle d s) (hL : Wiggle e L) :
    Box (split d e) (s.cons L) where
  plot := ((hs.plot.prodMk hL.plot).map cl).congr fun _ _ =>
    Ev.all (Leap.cons_delta ..).symm
  step ht := (fine_cons (hs.fine ht) (hL.fine ht)).congr (Ev.all (Leap.cons_delta ..).symm)

theorem Wiggle.cons (hs : Wiggle d s) (hL : Wiggle d L) : Wiggle d (s.cons L) :=
  ((hs.splitBox hL).mono (split_le le_rfl le_rfl)).wiggle

theorem Heads.cons {u : ℋ ℝ} {v : ℋ (X n)}
    (hs : Heads d s u) (hL : Heads d L v) : Heads d (s.cons L) (X.cons u v) :=
  (hs.prodMk hL).linear cl

theorem Box.head (hr : Box (split d e) r) : Wiggle d (r.map (· 0)) where
  plot := hr.plot.map (Axes.coord 0)
  fine ht := (split_box.mp (hr.step ht)).1

theorem Box.tail (hr : Box (split d e) r) : Wiggle e (r.map X.tail) where
  plot := hr.plot.map (X.tailL n)
  fine ht := (split_box.mp (hr.step ht)).2

theorem makeBox (ht : Wiggle d (r.map (· 0))) (hx : Wiggle e (r.map X.tail)) :
    Box (split d e) r := by
  simpa only [Leap.splice] using ht.splitBox hx

theorem Wiggle.head (hr : Wiggle d r) : Wiggle d (r.map (· 0)) :=
  hr.linear (Axes.coord 0)

theorem Wiggle.tail (hr : Wiggle d r) : Wiggle d (r.map X.tail) :=
  hr.linear (X.tailL n)

end

section

/-- Duct propagator rates in the two times and labels. -/
def stack (d e b : ℝ) : Unit ⊕ Unit ⊕ Fin 3 → ℝ
  | .inl _ => d
  | .inr (.inl _) => e
  | .inr (.inr _) => b

theorem stack_box {x : ℋ (ℝ × ℝ × X 3)} :
    K.FineBox (stack d e b) x ↔
      K.Fine d x.1 ∧ K.Fine e x.2.1 ∧ K.Fine b x.2.2 := by
  constructor
  · intro h
    exact ⟨h (.inl ()), h (.inr (.inl ())), FineBox.fine fun i => h (.inr (.inr i))⟩
  · rintro ⟨h, k, l⟩ (_ | _ | i)
    · exact h
    · exact k
    · exact l.box i

def Leap.stack (s t : Leap ℝ) (L : Leap (X 3)) : Leap (ℝ × ℝ × X 3) :=
  .map₂ Prod.mk s (.map₂ Prod.mk t L)

theorem Wiggle.stackBox {s t : ℋ (Leap ℝ)} {L : ℋ (Leap (X 3))}
    (hs : Wiggle d s) (ht : Wiggle e t) (hL : Wiggle b L) :
    Box (stack d e b) (s.stack t L) where
  plot := hs.plot.prodMk (ht.plot.prodMk hL.plot)
  step hu := stack_box.mpr ⟨hs.step hu, ht.step hu, hL.step hu⟩

end

section
open scoped Price

/-! ### Straightness under geometry maps -/

variable [Axes E ι] [Finite ι] {x y : ℋ E} {f : ℋ (E → F)}

theorem wander_vel (hf : K.Wander d (-d) f x) (hv : K.Fine b v) :
    K.Fine b (fderiv ℝ f x v) := by
  let := Fintype.ofFinite ι
  simp only [fderiv_eq_sum]
  refine Fine.sum _ fun i _ => ?_
  simpa only [neg_add_cancel, sub_zero] using (hv.box i).smul_bd (hf.kpd i).kval

theorem wander_D (hde : d ≤ e)
    (hf : ∀ z : ℋ E, K.Fine e (z - x) → K.Wander d (-d) f z)
    (hy : K.Fine e (y - x)) (hv : K.Fine b v) :
    K.Fine (b + e - d) (fderiv ℝ f y v - fderiv ℝ f x v) := by
  let := Fintype.ofFinite ι
  simp only [fderiv_eq_sum, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Fine.sum _ fun i _ => ?_
  have hp : K.Fine (e - d) (pd i f y - pd i f x) := by
    refine wander_fine (fun z hz => ?_) hy
    exact ((hf z hz).kpd i).drift.kpay hde (by price only)
  exact ((hv.box i).smul_bd hp.bd).mono (by price only)

theorem wander_remainder (hde : d ≤ e)
    (hf : ∀ z : ℋ E, K.Fine e (z - x) → K.Wander d (-d) f z)
    (hy : K.Fine e (y - x)) :
    K.Fine (2*e - d) (f y - f x - fderiv ℝ f x (y - x)) := by
  simp only [map_sub]
  let g : ℋ (E → F) := fun z => f z - fderiv ℝ f x z
  have h : K.Fine (2*e - d) (g y - g x) := by
    apply fine_diff hy.box
    intro z hz'
    have hz := hz'.fine
    have he : Ev (HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f x) z) :=
      ((hf z hz).uc.diff le_top).mono fun hd =>
        hd.hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
    rw [two_mul]
    refine ⟨he.mono (·.differentiableAt), (wander_D hde hf hz hy).congr ?_⟩
    evt [he]
    rw [he.fderiv]
    rfl
  exact h.congr (Ev.all (sub_sub_sub_comm ..))

theorem Heads.map (hv : Heads z h v) (hh : Wiggle e h) (hde : d ≤ e)
    (hz : z ≤ 2*e - d)
    (hf : ∀ y : ℋ E, K.Fine e (y - h.x) → K.Wander d (-d) f y) :
    Heads z (h.map f) (fderiv ℝ f h.x v) := by
  intro t ht
  apply ((wander_remainder hde hf (hh.step ht)).mono hz).hop
  simpa only [Leap.delta, map_sub, map_smul] using! wander_vel (hf h.x Fine.stay) (hv t ht)

end

section
variable {m n : ℕ} {h : ℋ (Leap (X m))} {v : ℋ (X m)} {f : ℋ (X m → X n)}

theorem Heads.jac (hv : Heads z h v) (hh : Wiggle e h) (hde : d ≤ e)
    (hz : z ≤ 2*e - d)
    (hf : ∀ y : ℋ (X m), K.Fine e (y - h.x) → K.Wander d (-d) f y) :
    Heads z (h.map f) ((jac f h.x).mv v) := by
  simp only [jac_mv]
  exact hv.map hh hde hz hf
end

section

variable {r : ℋ ℝ}

theorem Wiggle.smul (hh : Wiggle d h) (hr : K.Bd b r) :
    Wiggle (d - b) (h.map (r • ·)) where
  plot :=
    ((Plot.const hr.modt).smul hh.plot).congr fun _ _ => Ev.all (smul_sub ..)
  fine ht := (hr.smul_fine (hh.fine ht)).congr (Ev.all (smul_sub ..))

theorem Heads.smul (hh : Heads d h v) (hr : K.Bd b r) :
    Heads (d - b) (h.map (r • ·)) (r • v) := by
  intro t ht
  refine (hr.smul_fine (hh t ht)).congr ?_
  evt []
  rw [Leap.delta, smul_sub, smul_sub, smul_comm r t]
  rfl

variable [Epoch]

/-- Physical to width calibration. -/
theorem magH : K.Mag a H.val := K.pow_mag a

theorem downFine (hv : K.Fine (d - a) v) : K.Fine d (H.val⁻¹ • v) := by
  simpa only [sub_neg_eq_add, sub_add_cancel] using magH.inv.bd.smul_fine hv

theorem upFine (hv : K.Fine d v) : K.Fine (d - a) (H.val • v) :=
  magH.bd.smul_fine hv

end

/-! ## Passing mode tests to derivatives and perturbed paths -/

open Carrier (cis norm_cis)

theorem plot_of_negl {f : ℋ (ℝ → F)}
    (hf : ∀ t : ℋ ℝ, dom t → K.Negl (f t)) : K.Plot .arc f :=
  Plot.zero.congr_negl fun t ht => (hf t ht).neg.congr (Ev.all (zero_sub _).symm)

theorem bd_cis (u : ℋ ℝ) : K.Bd 0 (cis u) := by
  apply Bd.of_le
  evt []
  rw [norm_cis, Real.rpow_zero]

section

variable [Axes E ι] [Finite ι] {x : ℋ E} {f : ℋ (E → F)}

theorem pd_support (i : ι)
    (hs : ∀ y : ℋ E, K.Fine d (y - x) → K.Sym e b f y)
    (hp : ¬ K.Negl (pd i f x)) :
    ∃ y : ℋ E, K.Fine d (y - x) ∧ ¬ K.Negl (f y) := by
  by_contra! hu
  apply hp
  intro a
  have h : K.Sym d (a - d) f x := by
    refine sym_of_plot hs (fun y hy => hu y hy _) (fun y v hy hv => ?_)
    exact plot_of_negl fun _ ht =>
      hu _ (((hv.smul ht).congr (Ev.all (add_sub_cancel_left ..).symm)).hop hy)
  simpa only [sub_add_cancel] using (h.kpd i).kval

theorem sym_translate {p : ℋ E}
    (hf : K.Sym d b f (p + x)) : K.Sym d b (fun y => f (p + y)) x := by
  let := Fintype.ofFinite ι
  exact ((Gauge.Drift.const p).add (.kid x)).kthen hf

variable [NormedSpace ℂ F]

omit [Finite ι] in
theorem sym_cis (hf : K.Sym d b f x) (u : ℋ ℝ) :
    K.Sym d b (fun y => cis u • f y) x :=
  (Gauge.Sym.kconst (bd_cis u)).ksmul₀ hf

variable {φ : ℋ (ℝ → ℝ)} {f : ℋ (ℝ → E → F)}

theorem mode_pd {p : ℋ (ℝ → E)}
    (hs : ∀ t : ℋ ℝ, dom t → ∀ x : ℋ E, K.Fine d x → K.Sym e b (f t) (p t + x))
    (hf : ∀ x : ℋ E, K.Fine d x → K.Mode φ (fun t => f t (p t + x))) (i : ι) :
    K.Mode φ (fun t => pd i (f t) (p t)) := by
  let g : ℋ (ℝ → E → F) := fun t x => cis (-φ t) • f t (p t + x)
  have h : K.Plot .arc (fun t => pd i (g t) 0) := by
    have h := K.plot_local_pds (x := 0) (fs := g) (m := .arc) (d := d) (d₀ := e) (b₀ := b)
    simp only [sub_zero] at h
    exact h (fun t ht x hx => sym_cis (sym_translate (hs t ht x hx)) _) hf [i]
  refine h.congr fun t ht => ?_
  evt [(sym_translate (hs t ht 0 .zero)).uc.diff le_top] with hd
  unfold g
  rw [pd_smul _ (differentiableAt_const _) hd, pd_const, zero_smul, zero_add]
  rw [pd, pd, fderiv_comp_add_left, add_zero]
  rfl

theorem Wiggle.modeEval (hh : Wiggle d h)
    (hs : ∀ t : ℋ ℝ, dom t → ∀ x : ℋ E, K.Fine d (x - h.x) → K.Sym d b (f t) x)
    (hp : ∀ x : ℋ E, K.Fine d (x - h.x) → K.Mode φ (fun t => f t x)) :
    K.Mode φ (fun t => f t (h.path t)) :=
  hh.eval (u := fun t x => cis (-φ t) • f t x)
    (fun t ht x hx => sym_cis (hs t ht x hx) _) hp

/-- Test on a straight leap implies test on nearby paths. -/
theorem Heads.modeEval (hv : Heads d h v) (hh : Wiggle e h) (hm : K.Modt v)
    (hs : ∀ t : ℋ ℝ, dom t → ∀ x : ℋ E, K.Sym d b (f t) x)
    (hp : ∀ x : ℋ E, K.Fine d (x - h.x) → K.Mode φ (fun t => f t (x + t • v))) :
    K.Mode φ (fun t => f t (h.path t)) := by
  let l : ℋ (Leap E) := .jump h.x (fun t => h.delta t - t • v)
  have hl : Wiggle d l := Wiggle.jump _ (hh.plot.sub ((K.plot_id _).smul (.const hm))) hv
  have := hl.modeEval (f := fun t x => f t (t • v + x)) (φ := φ)
    (fun t ht _ _ => sym_translate (hs t ht _))
    (fun x hx => (hp x hx).congr fun _ _ => Ev.all (congrArg _ (add_comm ..)))
  refine this.congr fun _ _ => ?_
  evt []
  unfold l
  rw [Leap.jump_path, ← add_sub_assoc, add_sub_cancel, Leap.x_add_delta]

end

/-! ## Connection in a bridge

Any property transported on affine segments transports from the low cut
to a target leap. Only needs segments over an interval containing both.
-/

open Cell Set

theorem Leap.line_zero (x : E) : Leap.line x 0 = Leap.still x :=
  Leap.ext rfl (by ext; simp)

theorem Leap.mix_line (x y v : E) (u : ℝ) :
    (Leap.line x v).mix (Leap.line y v) u = Leap.line (x + u • (y - x)) v :=
  Leap.ext rfl (by
    ext t
    simp only [mix_path, line_path, add_sub_add_right_eq_sub]
    exact add_right_comm ..)

namespace Bridge

variable {I : ℋ (Set ℝ)} {x y : ℋ ℝ}

private theorem between (hI : Ev I.OrdConnected)
    (hx : Ev (x ∈ I)) (hy : Ev (y ∈ I)) (ht : Ev (t ∈ Icc 0 1)) :
    Ev (x + t • (y - x) ∈ I) := by
  evt [hI, hx, hy, ht]
  apply hI.uIcc_subset hx hy
  rw [← segment_eq_uIcc, segment_eq_image']
  exact ⟨_, ht, rfl⟩

private def Carries (I : ℋ (Set ℝ)) (P : ℋ ℝ → Prop) : Prop :=
  ∀ x y : ℋ ℝ, Ev (x ∈ I) → Ev (y ∈ I) → P x → P y

private theorem halves (hI : Ev I.OrdConnected) (a : ℋ ℝ) {P : ℋ ℝ → Prop}
    (hl : Carries (I ∩ Iic a) P) (hr : Carries (I ∩ Ici a) P) :
    Carries I P := by
  intro x y hx hy
  rcases Ev.or_iff.mp (Ev.all (le_total x a)) with hx' | hx' <;>
    rcases Ev.or_iff.mp (Ev.all (le_total y a)) with hy' | hy'
  · exact hl x y (hx.and hx') (hy.and hy')
  · have ha : Ev (a ∈ I) := by
      evt [hI, hx, hy, hx', hy']
      exact hI.out hx hy ⟨hx', hy'⟩
    exact (hr a y (ha.and (Ev.all (le_refl a))) (hy.and hy')).comp
      (hl x a (hx.and hx') (ha.and (Ev.all (le_refl a))))
  · have ha : Ev (a ∈ I) := by
      evt [hI, hx, hy, hx', hy']
      exact hI.out hy hx ⟨hy', hx'⟩
    exact (hl a y (ha.and (Ev.all (le_refl a))) (hy.and hy')).comp
      (hr x a (hx.and hx') (ha.and (Ev.all (le_refl a))))
  · exact hr x y (hx.and hx') (hy.and hy')

theorem connect [Epoch] {c : ℋ Cell} {can : ℋ (Leap ℝ) → Prop}
    (hb : Bridge c can)
    (hI : Ev I.OrdConnected) (hw : ∀ x : ℋ ℝ, Ev (x ∈ I) → Window c x)
    (hl : Ev (c.lo ∈ I))
    (Q : ℋ (Leap ℝ) → Prop)
    (hlo : Q (.still c.lo))
    (step : ∀ a b : ℋ (Leap ℝ),
      can a → can b → Ev (a.x ∈ I) → Ev (b.x ∈ I) →
      (∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → can (a.mix b t)) →
      Q a → Q b)
    {s : ℋ (Leap ℝ)} (hs : can s) (hsI : Ev (s.x ∈ I)) : Q s := by
  let P (x : ℋ ℝ) := ∀ a : ℋ (Leap ℝ), can a → Ev (x = a.x) → Q a
  have vert {a : ℋ (Leap ℝ)} (ha : can a) (haI : Ev (a.x ∈ I))
      (hqa : Q a) : P a.x := by
    intro b hb' he
    have hbI : Ev (b.x ∈ I) := by evt [haI, he]; rwa [← he]
    exact step a b ha hb' haI hbI (fun _ => hb.vertical ha hb' he) hqa
  suffices h : Carries I P from
    h c.lo s.x hl hsI (vert hb.lo hl hlo) s hs (Ev.all rfl)
  have zone (v : ℋ ℝ) {J : ℋ (Set ℝ)} (hJ : Ev J.OrdConnected)
      (sub : Ev (J ⊆ I))
      (line : ∀ x : ℋ ℝ, Ev (x ∈ J) → can (.line x v)) :
      Carries J P := by
    intro x y hx hy hp
    have hxI : Ev (x ∈ I) := by evt [sub, hx]; exact sub hx
    have hyI : Ev (y ∈ I) := by evt [sub, hy]; exact sub hy
    refine vert (line y hy) hyI ?_
    refine step _ _ (line x hx) (line y hy) hxI hyI ?_ (hp _ (line x hx) (Ev.all rfl))
    intro t ht
    simp only [Leap.mix_line]
    exact line _ (between hJ hx hy ht)
  rcases hb.horizontal with ⟨v, hv⟩ | ⟨δ, v, hv⟩
  · exact zone v hI (Ev.all id) fun x hx => hv x (hw x hx)
  have hJ := hI.mono (·.inter (ordConnected_Ici (a := c.center - δ)))
  refine halves hI (c.center - δ) ?_ (halves hJ (c.center + δ) ?_ ?_)
  · refine zone 0 (hI.mono (·.inter ordConnected_Iic)) (Ev.all (·.1)) ?_
    intro x hx
    simp only [Leap.line_zero]
    apply (hv x (hw x (hx.mono (·.1)))).2
    evt [hx]
    exact (le_sub_comm.mp hx.2).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · refine zone v (hJ.mono (·.inter ordConnected_Iic))
      (Ev.all (·.1.1)) ?_
    intro x hx
    apply (hv x (hw x (hx.mono (·.1.1)))).1
    evt [hx]
    exact abs_sub_le_iff.mpr ⟨(sub_le_iff_le_add').mpr hx.2, sub_le_comm.mp hx.1.2⟩
  · refine zone 0 (hJ.mono (·.inter ordConnected_Ici))
      (Ev.all (·.1.1)) ?_
    intro x hx
    simp only [Leap.line_zero]
    apply (hv x (hw x (hx.mono (·.1.1)))).2
    evt [hx]
    exact (le_sub_iff_add_le'.mpr hx.2).trans (le_abs_self _)

/-! ### Integration along segments -/

open MeasureTheory intervalIntegral

private structure SegmentPlot (f : ℋ (ℝ → ℝ → F)) (x y : ℋ (ℝ → ℝ)) : Prop where
  integrable {t : ℋ ℝ} : dom t → Ev (IntervalIntegrable (f t) volume (x t) (y t))
  plot : K.Plot .arc (fun t => ∫ s in x t..y t, f t s)

private theorem SegmentPlot.same (f : ℋ (ℝ → ℝ → F)) (x : ℋ (ℝ → ℝ)) :
    SegmentPlot f x x where
  integrable _ := Ev.all (by simp)
  plot := .congr .zero fun _ _ => Ev.all integral_same.symm

variable {f : ℋ (ℝ → ℝ → F)}

private theorem SegmentPlot.concat {x y z : ℋ (ℝ → ℝ)}
    (ha : SegmentPlot f x y) (hb : SegmentPlot f y z) : SegmentPlot f x z where
  integrable ht := by
    evt [ha.integrable ht, hb.integrable ht] with h k
    exact h.trans k
  plot := (ha.plot.add hb.plot).congr fun t ht => by
    evt [ha.integrable ht, hb.integrable ht] with h k
    exact integral_add_adjacent_intervals h k

omit [NormedSpace ℝ F] in
private theorem integrable_pair {x y : ℝ} {f : ℝ → F}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt f (x + t * (y - x))) :
    IntervalIntegrable f volume x y ∧
      IntervalIntegrable (fun t => f (x + t * (y - x))) volume 0 1 := by
  constructor
  · apply ContinuousOn.intervalIntegrable
    rw [← segment_eq_uIcc, segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    exact (hc t ht).continuousWithinAt
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hp : ContinuousAt (fun t => x + t * (y - x)) t :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact ((hc t ht).comp (f := fun t => x + t * (y - x)) hp).continuousWithinAt

private theorem segment_plot {a b : ℋ (Leap ℝ)}
    (hm : K.Modt (b.x - a.x)) (ha : K.Plot .arc a.delta) (hb : K.Plot .arc b.delta)
    (hf : ∀ u : ℋ ℝ, Ev (u ∈ Icc 0 1) →
      K.Plot .arc (fun t => f t ((a.mix b u).path t)) ∧
      ∀ t : ℋ ℝ, dom t → Ev (ContinuousAt (f t) ((a.mix b u).path t))) :
    SegmentPlot f a.path b.path := by
  let g : ℋ (ℝ → ℝ → F) := fun t u => f t ((a.mix b u).path t)
  have hi (t : ℋ ℝ) (ht : dom t) :
      Ev (IntervalIntegrable (f t) volume (a.path t) (b.path t)) ∧
      Ev (IntervalIntegrable (g t) volume 0 1) := by
    have hc : Ev (∀ u ∈ Icc 0 1, ContinuousAt (f t) ((a.mix b u).path t)) := by
      rw [Ev.forall_iff]
      intro u
      rw [Ev.imp_iff]
      exact fun hu => (hf u hu).2 t ht
    rw [← Ev.and_iff]
    exact hc.mono fun hc => integrable_pair hc
  have hp : K.Plot .arc (fun t => ∫ u in (0 : ℝ)..1, g t u) := by
    refine plot_intervalIntegral (K.const_bd _).modt (fun t ht => (hi t ht).2) ?_
    intro u hu
    simp only [uIoc_of_le zero_le_one] at hu
    exact (hf u (hu.mono fun h => ⟨h.1.le, h.2⟩)).1
  have hl : K.Plot .arc (fun t => b.path t - a.path t) := by
    refine ((Plot.const hm).add (hb.sub ha)).congr fun _ _ => ?_
    evt []
    rw [sub_add_sub_comm, Leap.x_add_delta, Leap.x_add_delta]
  refine ⟨fun ht => (hi _ ht).1, (hl.smul hp).congr fun t _ => ?_⟩
  evt []
  have h := smul_integral_comp_add_mul (a := 0) (b := 1) (f t)
    (b.path t - a.path t) (a.path t)
  rw [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  simpa only [mul_comm (b.path t - a.path t)] using! h

variable [Epoch] [Kit] {c : ℋ Cell} {can : ℋ (Leap ℝ) → Prop}

/-- An integrand which is demodulatable along each admissible moving time
gives an integral demodulatable at the same frequency. Only times above
the base interval of integration need to be tested. -/
theorem mode_integral [NormedSpace ℂ F] {φ : ℋ (ℝ → ℝ)} (hb : Bridge c can)
    (ha : ∀ s : ℋ (Leap ℝ), can s → Window c s.x ∧ K.Plot .arc s.delta)
    {s : ℋ (Leap ℝ)} (hs : can s) (hm : K.Modt (s.x - c.lo))
    (hf : ∀ a : ℋ (Leap ℝ), can a → Ev (a.x ∈ uIcc c.lo s.x) →
      K.Mode φ (fun t => f t (a.path t)) ∧
      ∀ t : ℋ ℝ, dom t → Ev (ContinuousAt (f t) (a.path t))) :
    K.Mode φ (fun t => ∫ u in c.lo..s.path t, f t u) := by
  let g : ℋ (ℝ → ℝ → F) := fun t u => cis (-φ t) • f t u
  let Q (a : ℋ (Leap ℝ)) := SegmentPlot g (fun _ => c.lo) a.path
  suffices h : Q s from h.plot.congr fun _ _ => Ev.all (intervalIntegral.integral_smul ..)
  have hI : Ev (uIcc c.lo s.x).OrdConnected := Ev.all ordConnected_uIcc
  refine hb.connect hI (fun _ => (ha _ hb.lo).1.uIcc (ha s hs).1)
    (Ev.all left_mem_uIcc) Q (.same ..) ?_ hs (Ev.all right_mem_uIcc)
  intro p q hp hq hpI hqI mix seg
  have hm' : K.Modt (q.x - p.x) := by
    obtain ⟨d, hd⟩ := hm
    refine (hd.mono_left ?_).modt
    evt [hpI, hqI]
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, dist_comm s.x]
    exact Real.dist_le_of_mem_uIcc hqI hpI
  refine seg.concat (segment_plot hm' (ha p hp).2 (ha q hq).2 fun u hu => ?_)
  obtain ⟨h1, h2⟩ := hf _ (mix u hu) (between hI hpI hqI hu)
  exact ⟨h1, fun t ht => (h2 t ht).mono fun h => continuousAt_const.smul h⟩

end Bridge

end Ep.Twist
end

/-! ## Mode algebra and invariant helpers -/

section
namespace Scale

open Carrier (cis)

variable {K : Scale} {E ι κ : Type} [NormedAddCommGroup E]

section
variable [NormedSpace ℂ E] [NormedSpace ℝ E] {φ : ℋ (ℝ → ℝ)}

theorem Mode.sum (s : Finset ι) {f : ℋ (ι → ℝ → E)} (h : ∀ i ∈ s, K.Mode φ (f i)) :
    K.Mode φ (fun t => ∑ i ∈ s, f i t) :=
  (Plot.sum s (f := fun i t => cis (-φ t) • f i t) h).congr
    fun _ _ => Ev.all (Finset.smul_sum ..).symm

theorem Mode.hsum {b : ℝ} {s : ℋ (Finset ι)} {f : ℋ (ι → ℝ → E)}
    (hs : K.Bd b (s.card : ℋ ℝ))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → K.Mode φ (f i)) :
    K.Mode φ (fun t => ∑ i ∈ s, f i t) :=
  (Plot.hsum hs (f := fun i t => cis (-φ t) • f i t) h).congr
    fun _ _ => Ev.all (Finset.smul_sum ..).symm

variable [Fintype ι] {f : ℋ (ℝ → ι → E)}

theorem Mode.pi (h : ∀ i, K.Mode φ (fun t => f t i)) : K.Mode φ f :=
  Plot.pi (f := fun i t => cis (-φ t) • f t i) h

theorem Mode.eval (h : K.Mode φ f) (i : ℋ ι) : K.Mode φ (fun t => f t i) :=
  Plot.eval h i

end

open scoped Matrix Matrix.Norms.Elementwise

variable [Fintype ι] [Fintype κ]

theorem Mode.mulVec {φ : ℋ (ℝ → ℝ)} {A : ℋ (ℝ → Matrix ι κ ℂ)} {v : ℋ (ℝ → κ → ℂ)}
    (hv : K.Mode φ v) (ha : K.Plot .arc A) :
    K.Mode φ (fun t => A t *ᵥ v t) := by
  have h : K.Plot .arc (fun t i j => A t i j) := ha
  exact Mode.pi fun i =>
    Mode.sum Finset.univ (f := fun j t => A t i j * v t j)
      (fun j _ => (hv.eval j).cscale ((h.eval i).eval j))

end Scale
end

namespace Ep.Twist

open Scale Fifth

/-! ### Convenience for variant fields and matching traces -/

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem negl_eq {x y : ℋ E} (he : Ev (x = y)) : K.Negl (x - y) :=
  fun _ => Bd.via_eq he

theorem sig_of_near {x y : ℋ E} (h : K.Negl (x - y)) (hy : ¬ K.Negl y) : ¬ K.Negl x :=
  fun hx => hy (fun d => (h d).back.land (hx d))

theorem sig_of_eq {x y : ℋ E} (he : Ev (x = y)) : ¬ K.Negl y → ¬ K.Negl x :=
  sig_of_near (negl_eq he)

theorem sig_add {x y : ℋ E} (h : ¬ K.Negl (x + y)) : ¬ K.Negl x ∨ ¬ K.Negl y :=
  or_iff_not_imp_left.mpr fun hx hy => h ((not_not.mp hx).add hy)

theorem sig_smul [SMulZeroClass F E] [IsBoundedSMul F E]
    {r : ℋ F} {x : ℋ E} (hr : K.Modt r) (hs : ¬ K.Negl (r • x)) : ¬ K.Negl x := by
  intro hx
  apply hs
  obtain ⟨b, h⟩ := hr
  intro d
  exact (h.smul (hx (d-b))).mono (add_sub_cancel _ _).le

variable [Epoch] {v v' : ℋ Vertex} {p : ℋ Port}
  {c : ℋ Cell} {R : Rule} {P : Policy} {S : Shade}

namespace Lit

variable {f g : ℋ HTrace} {lit : ℋ ℤ → ℋ (X 3) → Prop}

theorem matchNear (hf : Lit lit v p f)
    (h : ∀ n : ℋ ℤ, Tone n → ∀ x : ℋ (X 3), Width x →
      K.Negl (f n (toLocal p v x) - g n (toLocal p v' x))) :
    Lit lit v' p g :=
  fun n hn x hx hs => hf n hn x hx (sig_of_near (h n hn x hx) hs)

theorem congr (hf : Lit lit v p f) (h : Ev (f = g)) : Lit lit v p g :=
  hf.matchNear fun _ _ _ _ => negl_eq (by evt [h]; rw [h])

theorem zero : Lit lit v p 0 :=
  fun _ _ _ _ hs => (hs Negl.zero).elim

end Lit

theorem Rule.Good.path {L : ℋ (Leap (X 3))} (hl : R.Good p L) (hy : a ≤ R.y)
    {t : ℋ ℝ} (ht : dom t) : Width (L.path t) :=
  ((hl.wiggle.step ht).mono hy).bd.land hl.width

namespace Rule.Trace

variable {f g : ℋ (ℝ → HTrace)}

theorem matchEq (hf : R.Trace p v f) (hv : Ev (v = v'))
    (h : ∀ t : ℋ ℝ, dom t → Ev (f t = g t)) :
    R.Trace p v' g where
  lit t ht := (hf.lit t ht).matchNear fun _ _ _ _ => negl_eq (by
    evt [hv, h t ht] with hv he
    rw [he, hv])
  mode n hn L hl := (hf.mode n hn L hl).congr fun t ht => by
    evt [hv, h t ht] with hv he
    rw [he, hv]

theorem congr (hf : R.Trace p v f) (h : ∀ t : ℋ ℝ, dom t → Ev (f t = g t)) :
    R.Trace p v g :=
  hf.matchEq (Ev.all rfl) h

theorem zero : R.Trace p v 0 where
  lit _ _ := Lit.zero
  mode _ _ _ _ := Mode.zero

end Rule.Trace

open Cell
namespace Shade.Allows

variable {f g : ℋ (Far.Charge → X 4 → E)}

theorem congr (hf : S.Allows c f) (h : Ev (f = g)) : S.Allows c g :=
  fun q hq x hx hs =>
    hf q hq x hx (sig_of_eq (by evt [h]; rw [h]) hs)

theorem pi {F : Type} [Fintype F]
    {v : ℋ (Far.Charge → X 4 → F → E)} (hv : ∀ i, S.Allows c (fun q x => v q x i)) :
    S.Allows c v := by
  intro q hq x hx hs
  obtain ⟨i, hi⟩ := not_forall.mp (mt Negl.of_pi hs)
  exact hv i q hq x hx hi

end Shade.Allows

theorem Rule.Preserved.congr [NormedSpace ℂ E] [NormedSpace ℝ E]
    {f g : ℋ (ℝ → Far.Charge → X 4 → E)} (hf : R.Preserved P c f)
    (h : ∀ t : ℋ ℝ, dom t → Ev (f t = g t)) : R.Preserved P c g where
  allows ht := (hf.allows ht).congr (h _ ht)
  moves q hq k hk := (hf.moves q hq k hk).congr fun t ht => by
    evt [h t ht] with he
    rw [he]

theorem Rule.Preserved.pi {F : Type} [Fintype F] [NormedSpace ℂ E] [NormedSpace ℝ E]
    {v : ℋ (ℝ → Far.Charge → X 4 → F → E)}
    (h : ∀ i, R.Preserved P c (fun t q x => v t q x i)) : R.Preserved P c v where
  allows ht := .pi fun i => (h i).allows ht
  moves q hq k hk := Mode.pi fun i => (h i).moves q hq k hk

theorem Rule.Load.shade {u : ℋ (ℝ → Feed)} (hu : R.Load c u) {t : ℋ ℝ} (ht : dom t) :
    (R.shade c).Load c (u t) :=
  fun p hp hi => (hu p hp hi).lit t ht

theorem Rule.Load.congr {u u' : ℋ (ℝ → Feed)} (hu : R.Load c u)
    (h : ∀ i : ℋ Addr, Ev (i ∈ c.inputs) → ∀ t : ℋ ℝ, dom t → Ev (u t i = u' t i)) :
    R.Load c u' :=
  fun p hp hi => (hu p hp hi).congr (h _ hi)

end Ep.Twist

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
