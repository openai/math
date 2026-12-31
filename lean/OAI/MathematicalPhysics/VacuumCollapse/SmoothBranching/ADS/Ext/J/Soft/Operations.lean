module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Lexicon

/-!
# Soft solvers

Vocabularies and interfaces; see `Lexicon` for profiles and
coordinates. For solvers with discretionary choices, we give
specifications and fix the operations by choice so they can be
used elsewhere without parameters.

* `warp`: change pins by a local gauge mode. Allows a direct solution in
  fixed coordinates: use gauge source in a **warp collar** (unit order
  pitch, where there are no hard waves), Gaussian near MID, to match
  pins before interpolation (ADS jbelt).
* `plume`: short tangential solver. Cheap in Penrose prices, for the
  terms made up of waves. Preserves modules, for suppression in the
  glider-angle slicing of ADS janchor.
* `tug`: version at gap width.
* `needle`: homogeneous script.
* `settle`: constraint solver at the beacon.

Conventions:
* `G` is always the unscaled pilot. `mid`, `row` about `pen s G`,
  all inputs/outputs of solvers (including constraint data), `xe`,
  etc. use **Penrose scaling**. Reset is treated separately.
* `o = +1` is the quiet side.
* Tangential sources go on the **RHS** of the linear equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

/-! ## Common features -/

abbrev ClosePilot (G G' : Rest) (δ : ℝ) :=
  Price δ (G.g - G'.g) ∧ Price δ (G.lam - G'.lam)

/-- Solvers share this linear interface. `ok i f` expresses when
`f` is a valid input at label `i`. Typically it implies `Tick s i`.
But we also arrange for zero result from zero input even at bad
labels; and `rows` allows families zero outside the valid range. -/
structure LinearOps {A B R S : Type}
    [Reps A R] [Reps B S]
    [Zero B] [Add B] [SMul KC B] [Prices B]
    (op : Beat → (A → B) → MF)
    (ok : Beat → (A → B) → Prop)
    (star back : (A → B) → (A → B))
    (loss : ℝ) : Prop where
  zero (i : Beat) : op i 0 = 0
  add {i} {f g} : ok i f → ok i g →
    op i (f+g) = op i f + op i g
  smul {i} {f} (c : KC) : ok i f →
    op i (c • f) = c • op i f
  conjugate {i} {f} : ok i f →
    op (-i) (star f) = bar (op i f)
  rev {i} {f} : ok i f →
    op (-i) (back f) = revF (op i f)
  price {i} {f} {p : ℝ} : ok i f → Price p f →
    Price (p - loss) (op i f)
  rows {D T : Type} [Reps D T] {U : Set D}
    {i : D → Beat} {f : D → A → B} :
    LiftsOn i U → Rows f U →
    (∀ d ∈ U, ok (i d) (f d) ∨ f d = 0) →
    Rows (fun d => op (i d) (f d)) U

/-- Linear features for a family indexed by pilots.
Lipschitz loss here is just fixed. -/
structure Tools {A B R S : Type} [Reps A R] [Reps B S]
    [Zero B] [Add B] [SMul KC B] [Prices B]
    (s : Stage)
    (op : Rest → Beat → (A → B) → MF)
    (ok : Beat → (A → B) → Prop)
    (star back : (A → B) → (A → B))
    (loss : ℝ) : Prop where
  linear {G : Rest} : Calm s G → LinearOps (op G) ok star back loss
  lip {G H : Rest} {i} {f} {δ p : ℝ} :
    Calm s G → Calm s H → ok i f →
    ClosePilot G H δ → Price p f →
    Price (p+δ - toll s) (op G i f - op H i f)

/-! ## Warp

Right inverse to pinning, pure gauge.
-/

structure WarpIn (s : Stage) (i : Beat) (v : Ribbon) : Prop where
  tick : Tick s i
  pad : Pad s.bandN v
  pins : pins s i v = v

structure Straight (s : Stage) (h : MF) : Prop where
  sym : SymF h
  fall : EvenFall s h

structure WarpSpec (s : Stage) (op : Rest → Beat → Ribbon → MF) : Prop
    extends Tools s op (WarpIn s) conjR revR (fee s) where
  solves {G i v} : Calm s G → WarpIn s i v →
    let h := op G i v
    Belt s i h ∧ Straight s h ∧ Filmy s h ∧
    (∀ X, 5 ≤ |lane s X| → h X = 0) ∧
    (pen s G).L h = 0 ∧
    pins s i (mid s G i h) = v
  thin {G i v} : Calm s G → WarpIn s i v →
    ∀ w, w ≤ s.bandN → Thin s G w →
    Price (-w) (lab s i) → Pad w v →
    UniformZ w (op G i v)

def warp (s : Stage) : Rest → Beat → Ribbon → MF :=
  Classical.epsilon (WarpSpec s)

/-! ## Solving with a tangential source -/

/-- Equation on the side with a little overlap. -/
def verge (s : Stage) (o : K) : Set K4 :=
  {X | -2 ≤ o * lane s X}

/-- `L` on the tangential block. -/
def surface (s : Stage) (G : Rest) (h : MF) : MF :=
  keepOff 2 ((pen s G).L h)

structure PlumeIn (s : Stage) (i : Beat) (f : MF) : Prop
    extends Belt s i f where
  tick : Tick s i
  sym : SymF f

/-- Scalar module closure. -/
structure Drum (s : Stage) (o : K) (i : Beat) (w : ℝ)
    (P : (K4 → KC) → Prop) : Prop where
  zero : P 0
  add {f g} : Belt s i f → Belt s i g → P f → P g →
    Belt s i (f + g) → P (f + g)
  x {f} : Belt s i f → P f →
    Belt s i (fun X => X 2 • f X) → P (fun X => X 2 • f X)
  angle {f} (u : K → KC) :
    UniformZ w u → (∀ t k, IntK k → u (t + 2 * K.pi * k) = u t) →
    Belt s i f → P f →
    Belt s i (fun X => u (X 3) * f X) → P (fun X => u (X 3) * f X)
  D2 {f} : Belt s i f → P f → Belt s i (Cal.D 2 f) → P (Cal.D 2 f)
  D3 {f} : Belt s i f → P f → Belt s i (Cal.D 3 f) → P (Cal.D 3 f)
  roll {f} : Belt s i f → P f → Belt s i (roll s o f) → P (roll s o f)
  limit {f} : Belt s i f →
    (∀ p, ∃ g, Belt s i g ∧ P g ∧ Price p (g - f)) → P f

def Entrywise (P : (K4 → KC) → Prop) (f : MF) : Prop :=
  ∀ j k : Fin 4, P (fun X => f X j k)

structure PlumeSpec (s : Stage) (o : K) (op : Rest → Beat → MF → MF) : Prop
    extends Tools s op (PlumeIn s) bar revF (fee s) where
  solves {G i f} : Calm s G → PlumeIn s i f →
    let h := op G i f
    Belt s i h ∧ NormalF h ∧ NoRougher s f h ∧
    Set.EqOn (surface s G h) (keepOff 2 f) (verge s o)
  wheel {G i f} : Calm s G → PlumeIn s i f →
    ∀ w, w ≤ s.bandN → Thin s G w →
      ∀ P, Drum s o i w P → Entrywise P f → Entrywise P (op G i f)

/-- Belt-scale, cheap version. -/
def plume (s : Stage) (o : K) : Rest → Beat → MF → MF :=
  Classical.epsilon (PlumeSpec s o)

structure TugIn (s : Stage) (d : ℝ) (i : Beat) (f : MF) : Prop
    extends Sleeve s d i f where
  tick : Tick s i
  sym : SymF f

structure TugSpec (s : Stage) (o : K) (d d' : ℝ) (op : Rest → Beat → MF → MF) : Prop
    extends Tools s op (TugIn s d) bar revF (toll s) where
  solves {G i f} : Calm s G → TugIn s d i f →
    let h := op G i f
    Sleeve s d' i h ∧ NormalF h ∧ NoRougher s f h ∧
    Set.EqOn (surface s G h) (keepOff 2 f) (verge s o ∪ gap s d)

/-- Gap version. On the chosen side the equation holds **all the
way out**, not just through the initial sleeve. On the other side
there can be tapering errors beyond that sleeve. -/
def tug (s : Stage) (o : K) (d d' : ℝ) : Rest → Beat → MF → MF :=
  Classical.epsilon (TugSpec s o d d')

/-! ## Script -/

structure NeedleIn (s : Stage) (i : Beat) (v : Ribbon) : Prop
    extends HighNote s i v where
  tick : Tick s i
  static : i.2 = 0

structure NeedleSpec (s : Stage) (op : K → Rest → Beat → Ribbon → MF) : Prop where
  tools {o} : Sign o → Tools s (op o) (NeedleIn s) conjR revR (toll s)
  solves {G i v} : Calm s G → NeedleIn s i v → ∀ o, Sign o →
    let h := op o G i v
    Sleeve s (5*s.w) i h ∧ Straight s h ∧ Filmy s h ∧
    (∀ X ∈ verge s o, (pen s G).L h X = 0) ∧
    pins s i (mid s G i h) = 0
  jump {G i v} : Calm s G → NeedleIn s i v →
    keep s i (mid s G i (op 1 G i v)) -
      keep s i (mid s G i (op (-1) G i v)) = v

/-- Insert a prescribed high jump in the two-side system. -/
def needle (s : Stage) : K → Rest → Beat → Ribbon → MF :=
  Classical.epsilon (NeedleSpec s)

/-! ## Beacon

The beacon `b` (a through metric on the quiet side) will be a tiny
perturbation at the price `η` of a *stationary* quiet metric. We
install it and also guarantee a capability `Lamp`: prescribing
linearized constraint rows at its edge.

Structured in terms of a pair of inputs `(h,f)` at an edge `xe`:
`h` is some candidate term of the quiet solution; `f` is target
constraint data. The result of `settle` is a correction `k` to `h`,
solving the homogeneous tangential equation of the pilot. It enforces
the constraint for `h+k` after summation, up to one number (an axial
leak). The crucial price is fixed loss on `h` even though data `f` can
incur a loss nearly `η`. This separation allows quiet solutions
from `tug`, feeding this solve, without repeated large losses.
-/

abbrev Chord := Beat → MF

abbrev Seal := Beat → K → Fin 4 → KC

def strikeChord (s : Stage) (h : Chord) : MF :=
  fun X => ∫ᶻ i, h i X ∂(s.beats)

def strikeSeal (s : Stage) (f : Seal) (X : K4) : Fin 4 → KC :=
  ∫ᶻ i, ph (lab s i) (X 0) (X 1) 0 • f i (X 3) ∂(s.beats)

def TickSupport {A : Type} [Zero A] (s : Stage) (f : Beat → A) : Prop :=
  ∀ i, f i ≠ 0 → Tick s i

def conjChord (h : Chord) : Chord := fun i => bar (h (-i))

def conjSeal (f : Seal) : Seal := fun i u j => conj (f (-i) u j)

def revChord (h : Chord) : Chord := fun i => revF (h (-i))

def revSeal (f : Seal) : Seal :=
  fun i u j => revWeight j • f (-i) (-u) j

abbrev Blocks {A B C D R S T V : Type}
    [Reps A R] [Reps B S] [Reps C T] [Reps D V]
    (f : A → B → C → D) (U : Set A) :=
  Rows (fun a => Function.uncurry (f a)) U

/-- Regular also at the edge using constant-`x` coordinates. -/
def Hums (s : Stage) (xe : K) (h : MF) : Prop :=
  ∀ u, Hol (onSlice h) (disc s.bandN xe ×ˢ disc s.bandN u)

structure SettleIn (s : Stage) (xe : K) (h : Chord) (f : Seal) : Prop where
  lifts_h : Lifts (Function.uncurry h)
  lifts_f : Lifts (Function.uncurry f)
  tick_h : TickSupport s h
  tick_f : TickSupport s f
  chord (i) : Sleeve s (0.02*s.w) i (h i)
  sym (i) : SymF (h i)
  hums (i) : Hums s xe (h i)
  uniform (i) : UniformZ s.bandN (f i)
  twist (i) (u k : K) : IntK k →
    f i (u + 2 * K.pi * k) = KC.wave ((lab s i).ell * k) • f i u

abbrev replace (G : Rest) (g : Metric) : Rest := { G with g }

structure Settled (s : Stage) (G : Rest) (xe : K) (b : Metric) (d d' : ℝ)
    (h : Chord) (f : Seal) (k : Chord) : Prop where
  tick : TickSupport s k
  chord (i) : Sleeve s d' i (k i)
  normal (i) : NormalF (k i)
  filmy (i) : Filmy s (k i)
  lifts : Lifts (Function.uncurry k)
  surface (i) (X) : X ∈ gap s d → surface s G (k i) X = 0
  spread (i) : k i ≠ 0 →
    ∃ j : Beat, (h j ≠ 0 ∨ f j ≠ 0) ∧ j.2 = i.2 ∧
      Price (-s.fy s.b') (j.1.val - i.1.val)
  equation : ∃ leak : KC, ∀ X : K4, X 2 = xe → ∀ j,
    row (pen s (replace G b)) (strikeChord s (h+k)) X j =
      strikeSeal s f X j + if j = 1 then leak else 0

structure SettleSpec (s : Stage) (G : Rest) (η : ℝ) (xe : K) (b : Metric)
    (d d' : ℝ) (op : Chord → Seal → Chord) : Prop where
  solves {h f} : SettleIn s xe h f → Settled s G xe b d d' h f (op h f)
  price {h f} {p} : SettleIn s xe h f →
    Price p h → Price (p+η) f → Price (p - toll s) (op h f)
  zero : op 0 0 = 0
  add {h h' f f'} : SettleIn s xe h f → SettleIn s xe h' f' →
    op (h+h') (f+f') = op h f + op h' f'
  smul {h f} (c : KC) : SettleIn s xe h f →
    op (c • h) (c • f) = c • op h f
  conjugate {h f} : SettleIn s xe h f →
    op (conjChord h) (conjSeal f) = conjChord (op h f)
  rev {h f} : SettleIn s xe h f →
    op (revChord h) (revSeal f) = revChord (op h f)
  blocks {D T : Type} [Reps D T] {U : Set D}
    {h : D → Chord} {f : D → Seal} :
    Blocks h U → Blocks f U →
    (∀ a ∈ U, SettleIn s xe (h a) (f a)) →
    Blocks (fun a => op (h a) (f a)) U

def settle (s : Stage) (G : Rest) (η : ℝ) (xe : K) (b : Metric) (d d' : ℝ) :
    Chord → Seal → Chord :=
  Classical.epsilon (SettleSpec s G η xe b d d')

/-- Capability to solve the constraint at this beacon. -/
structure Lamp (s : Stage) (G : Rest) (η : ℝ) (xe : K) (b : Metric) : Prop where
  shines {d d'} : Ease s d d' → Price (s.fy d) (s.α * xe) →
    SettleSpec s G η xe b d d' (settle s G η xe b d d')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
