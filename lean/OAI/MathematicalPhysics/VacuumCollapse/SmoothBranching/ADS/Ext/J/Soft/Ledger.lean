module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook

/-!
# Internal solver interfaces

These divide up the soft solver constructions:

* `Kick`: initializing with constraint rows and Darboux data.
* `Jaw`: short Cauchy solver ingredients (including low angular
  frequency solves on gap sleeves). See also `Test` and `Brief`.
* `Ladder`: gap sleeve solution prescribing constraint rows at
  arbitrary edges, used for the beacon.
* `Ell`: high gap solves and script fields.

`kickFee` and `localToll` are internal price losses. All fields
here are in Penrose scaling. `G` and `Calm` refer to the unscaled
pilot as in `Handbook`.

See `Lexicon` for `Tick` and `Band`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

section
variable [Zoom]

/-! ## Angular high frequencies -/

/-- High angular frequencies (annihilating width `w`),
for twist `m`. -/
def Tall (m : K) (w : ℝ) (f : K → KC) : Prop :=
  ∀ g : K → KC, Round (-m) g → UniformZ w g →
    mean (fun u => g u * f u) = 0

/-! ## Edge data -/

abbrev Song := K → Fin 4 → KC

def conjSong (a : Song) : Song := fun u j => conj (a u j)

def revSong (a : Song) : Song := fun u j => revWeight j • a (-u) j

/-- Constraint rows on the circuit. At `Flo` fields this determines
the full constraint rows on `x`. -/
def tuneRow (G : Rest) (x : K) (h : MF) : Song :=
  fun u => row G h (section4 x u)

variable [Request] [Design] [Forecast]

/-- Solvable songs. At `i = 0` there must be zero toric means. -/
structure TuneIn (s : Stage) (w : ℝ) (i : Beat) (a : Song) : Prop where
  tick : Tick s i
  uniform : UniformZ w a
  twist (u k : K) : IntK k →
    a (u + 2 * K.pi * k) = KC.wave ((lab s i).ell * k) • a u
  mean_zero : i = 0 → ∀ j, j = 0 ∨ j = 1 → mean (fun u => a u j) = 0

/-- Price with the purely slow mean divisor included. -/
structure Pays (s : Stage) (i : Beat) (p : ℝ) (a : Song) : Prop where
  price : Price p a
  slow : i.1 = 0 → i ≠ 0 → ∀ j, j = 0 ∨ j = 1 →
    Price p ((lab s i).ell⁻¹ • coeff (lab s i).ell (fun u => a u j) 0)

/-! ## Kick

Construct normal first jets matching constraint rows at MID, with
specified Darboux data in the static case. We return an affine-in-x
field supplying both value and momentum.

The estimate on jets **does not charge** the slow mean divisor:
it assumes all ordinary `sight` slots are controlled.
-/

def Ruler (h : MF) : Prop :=
  ∀ X, X 2 = 0 → ∀ x, h (Function.update X 2 x) =
    h X + x • Cal.D 2 h X

def JetPrice (p : ℝ) (h : MF) : Prop :=
  ∀ X, X 2 = 0 → Price p (h X) ∧ Price p (Cal.D 2 h X)

/-- A belt loss. -/
abbrev kickFee (s : Stage) : ℝ := s.ny 10000

/-- A fixed loss. -/
abbrev localToll (s : Stage) : ℝ := s.fy 100000000

structure KickIn (s : Stage) (i : Beat) (a : Song) (v : Ribbon) : Prop
    extends TuneIn s s.bandN i a where
  pad : Pad s.bandN v
  sighted : sight s i v = v
  zero : i.2 ≠ 0 → v = 0

structure KickSpec (s : Stage) (G : Rest)
    (op : Beat → Song → Ribbon → MF) : Prop where
  solves {i a v} : KickIn s i a v →
    let h := op i a v
    NormalF h ∧ Ruler h ∧ UniformZ s.bandN h ∧ Flo (lab s i) h ∧
    tuneRow (pen s G) 0 h = a ∧
    (i.2 = 0 → sight s i (mid s G i h) = v)

  price {i a v} {p} : KickIn s i a v → Pays s i p a → Price p v →
    JetPrice (p - kickFee s) (op i a v)

  thin {i a v} {w} : KickIn s i a v →
    w ≤ s.bandN → Thin s G w → Price (-w) (lab s i) →
    UniformZ w a → Pad w v → UniformZ w (op i a v)

  tall {i v} {w} : KickIn s i 0 v → i.2 = 0 →
    w ≤ s.bandN → Thin s G w → Price (-w) (lab s i) →
    Above w v → ∀ x j k, Tall (lab s i).ell w
      (fun u => op i 0 v (section4 x u) j k)

  add {i a b v w} : KickIn s i a v → KickIn s i b w →
    op i (a+b) (v+w) = op i a v + op i b w

  smul {i a v} (c : KC) : KickIn s i a v →
    op i (c • a) (c • v) = c • op i a v

  rev {i a v} : KickIn s i a v →
    op (-i) (revSong a) (revR v) = revF (op i a v)

  conjugate {i a v} : KickIn s i a v →
    op (-i) (conjSong a) (conjR v) = bar (op i a v)

  rows {D T : Type} [Reps D T] {U : Set D}
      {i : D → Beat} {a : D → Song} {v : D → Ribbon} {p : ℝ} :
    LiftsOn i U → Rows a U → Rows v U →
    (∀ d ∈ U, KickIn s (i d) (a d) (v d)) →
    (∀ d ∈ U, Price p (a d)) → (∀ d ∈ U, Price p (v d)) →
    Rows (fun d => op (i d) (a d) (v d)) U

structure KickPlane (s : Stage) (i : Beat) : Prop where
  solves {v} : Pad (freqLow s) v → keep s i v = v →
    ∃ h, NormalF h ∧ Ruler h ∧ UniformZ (freqLow s) h ∧
      Flo (tint s i) h ∧ tuneRow s.rest 0 h = 0 ∧
      sight s i (pat s i h) = v

  estimate {h p} : NormalF h → UniformZ (freqLow s) h → Flo (tint s i) h →
    Price p (tuneRow s.rest 0 h) → Price p (sight s i (pat s i h)) →
    JetPrice (p - crumb s / 2) h

end

class Kick : Prop where
  build [Zoom] [Request] [Design] [Forecast] {s : Stage} {G} :
    s.Valid → Calm s G → ∃ op, KickSpec s G op

  estimate [Zoom] [Request] [Design] [Forecast] {s : Stage} {G i h p} :
    s.Valid → Calm s G → Tick s i →
    Reg h → Flo (lab s i) h → Around s.bandN 0 h → NormalF h →
    Price p (tuneRow (pen s G) 0 h) → Price p (sight s i (mid s G i h)) →
    JetPrice (p - kickFee s) h

  plane [Zoom] [Request] [Design] [Forecast] {s : Stage} {i} :
    s.Valid → Tick s i → i.2 = 0 → KickPlane s i

  warp [Zoom] [Request] [Design] [Forecast] {s : Stage} : s.Valid →
    ∃ op, WarpSpec s op ∧ ∀ {G H i v p δ}, Calm s G → Calm s H →
      WarpIn s i v → ClosePilot G H δ → Price p v →
      Price (p+δ - localToll s) (op G i v - op H i v)

/-! ## Gap tangential solve

The low (`low = true`) and high solvers split the angular frequencies
at fixed **pitch**.
-/

section
variable [Zoom] [Request] [Design] [Forecast]

/-- High at pitch. -/
def TallPitch (s : Stage) (i : Beat) (w : ℝ) (f : MF) : Prop :=
  ∀ t j k, Tall (lab s i).ell w (fun u => pitched s f (t,u) j k)

def LowPitch (s : Stage) (w : ℝ) (f : MF) : Prop :=
  ∀ t u, Hol (pitched s f) (disc s.bandN t ×ˢ disc w u)

structure TeethIn (low : Bool) (s : Stage) (d w : ℝ) (i : Beat) (f : MF) : Prop
    extends TugIn s d i f where
  zone : if low then LowPitch s w f else TallPitch s i w f

/-- Internal linear features. We don't impose reality or reversal;
when needed, one can also symmetrize at the end. `rows` only asks for
uniformly priced families on the good set. -/
structure Plain {A B R S : Type} [Reps A R] [Reps B S]
    [Add B] [SMul KC B] [Prices B]
    (ok : Beat → (A → B) → Prop)
    (op : Beat → (A → B) → MF) : Prop where
  add {i f g} : ok i f → ok i g → op i (f+g) = op i f + op i g
  smul {i f} (c : KC) : ok i f → op i (c • f) = c • op i f
  rows {D T : Type} [Reps D T] {U : Set D}
      {i : D → Beat} {f : D → A → B} {p : ℝ} :
    LiftsOn i U → Rows f U → (∀ d ∈ U, ok (i d) (f d)) →
    (∀ d ∈ U, Price p (f d)) → Rows (fun d => op (i d) (f d)) U

structure Keen {A B R S : Type} [Reps A R] [Reps B S]
    [Add B] [SMul KC B] [Prices B]
    (s : Stage)
    (ok : Beat → (A → B) → Prop)
    (op : Rest → Beat → (A → B) → MF) : Prop where
  plain {G} : Calm s G → Plain ok (op G)
  price {G i f p} : Calm s G → ok i f → Price p f →
    Price (p - localToll s) (op G i f)
  lip {G H i f p δ} :
    Calm s G → Calm s H → ClosePilot G H δ → ok i f → Price p f →
    Price (p+δ - localToll s) (op G i f - op H i f)

structure Teeth (low : Bool) (s : Stage) (o : K) (d d' w : ℝ)
    (op : Rest → Beat → MF → MF) : Prop
    extends Keen s (TeethIn low s d w) op where
  solves {G i f} : Calm s G → TeethIn low s d w i f →
    let h := op G i f
    Sleeve s d' i h ∧ NormalF h ∧ NoRougher s f h ∧
    Set.EqOn (surface s G h) (keepOff 2 f) (verge s o ∪ gap s d)

/-! ## Ladder

The low and high rung solvers prescribe rows at MID.
-/

def TallSong (s : Stage) (i : Beat) (w : ℝ) (a : Song) :=
  ∀ j, Tall (lab s i).ell w (fun u => a u j)

structure RungIn (low : Bool) (s : Stage) (w : ℝ) (i : Beat) (a : Song) : Prop
    extends TuneIn s s.bandN i a where
  zone : if low then UniformZ w a else TallSong s i w a

/-- The price of Penrose scale. -/
abbrev shrink (s : Stage) : ℝ := s.fy ((1 - s.β) / 2)

/-- Isotropic in unscaled coordinates, on the slice. -/
def EvenShell (s : Stage) (h : MF) :=
  Shell s.bandN (s.bandN - shrink s) h

/-- Prescribe at `xe`. In particular `EvenShell` will also give
`Filmy` and `Hums`. -/
structure Climb (s : Stage) (G : Rest) (xe : K) (d d' : ℝ)
    (i : Beat) (a : Song) (h : MF) : Prop where
  profile : Profile (lab s i) h
  shell : EvenShell s h
  support : Function.support h ⊆ gap s d'
  normal : NormalF h
  surface (X) : X ∈ gap s d → surface s G h X = 0
  tune : tuneRow (pen s G) xe h = a

structure Rung (low : Bool) (s : Stage) (G : Rest) (d d' w : ℝ)
    (op : Beat → Song → MF) : Prop
    extends Plain (RungIn low s w) op where
  solves {i a} : RungIn low s w i a → Climb s G 0 d d' i a (op i a)
  price {i a p} : RungIn low s w i a → Pays s i p a →
    Price (p - localToll s) (op i a)

structure ClimbSpec (s : Stage) (G : Rest) (xe : K) (d d' : ℝ)
    (op : Beat → Song → MF) : Prop
    extends Plain (TuneIn s s.bandN) op where
  solves {i a} : TuneIn s s.bandN i a →
    Climb s G xe d d' i a (op i a)
  price {i a p} : TuneIn s s.bandN i a → Pays s i p a →
    Price (p - 4 * localToll s) (op i a)

/-- Low or high part of gap solvers; `w` is the angular threshold
in each case. -/
structure GapPart (low : Bool) (s : Stage) : Prop where
  teeth {o d d' w} : Sign o → Ease s d d' → s.fy d' < w → w < s.fy d →
    ∃ op, Teeth low s o d d' w op
  rung {G d d' w} : Calm s G → Ease s d d' → s.fy d' < w → w < s.fy d →
    ∃ op, Rung low s G d d' w op

/-- Improving the radial width wherever the tangential equation
is obeyed with Gaussian gauge, along with pitch-angular control.
The target on the right can be rough elsewhere.

`v` here is a price width, as in `Fine`. -/
structure Rapid (s : Stage) (G : Rest) : Prop where
  speed {i h f t v} :
    Tick s i → Reg h → Flo (lab s i) h → SymF h →
    Price (s.fy (0.01*s.w)) (s.α * t) →
    s.bandN - shrink s ≤ v → Fine s f t v →
    Reg f → Flo (lab s i) f → SymF f →
    (∀ r ∈ disc v t, Fine s h r s.bandN) →
    (∀ X, lane s X ∈ disc v t → ∀ j, h X 2 j = 0) →
    (∀ X, lane s X ∈ disc v t → surface s G h X = keepOff 2 f X) →
    Fine s h t v

/-- Extra properties on the unit pitch scale to seed script fields:
angular high preservation and a radial width. -/
structure SeedRules (s : Stage) (G : Rest) : Prop where
  tall {i v} : NeedleIn s i v →
    ∀ t, Price 0 t → ∀ j k,
      Tall (lab s i).ell (s.fy (9*s.w))
        (fun u => pitched s (test s G i v) (t,u) j k)
  fine {i v} : NeedleIn s i v →
    ∀ t, Price 0 t → Fine s (test s G i v) t 0
  lip {H i v p δ} :
    Calm s H → ClosePilot G H δ → NeedleIn s i v → Price p v →
    Price (p+δ - localToll s) (test s G i v - test s H i v)

end

class Jaw : Prop where
  rapid [Zoom] [Request] [Design] [Forecast] {s : Stage} {G} :
    s.Valid → Calm s G → Rapid s G
  seed [Zoom] [Request] [Design] [Forecast] {s : Stage} {G} :
    s.Valid → Calm s G → SeedRules s G
  low [Zoom] [Request] [Design] [Forecast] {s : Stage} : s.Valid → GapPart true s

class Ladder : Prop where
  climb [Zoom] [Request] [Design] [Forecast] {s : Stage} {G xe d d'} :
    s.Valid → Calm s G → Ease s d d' → Price (s.fy d) (s.α * xe) →
    ∃ op, ClimbSpec s G xe d d' op

  pays [Zoom] [Request] [Design] [Forecast] {s : Stage} {G xe i h p} :
    s.Valid → Calm s G → Price (s.fy (0.02*s.w)) (s.α * xe) →
    Tick s i → Reg h → SymF h → Flo (lab s i) h → Hums s xe h → Price p h →
    TuneIn s s.bandN i (tuneRow (pen s G) xe h) ∧
    Pays s i (p - localToll s) (tuneRow (pen s G) xe h)

/-! ## High-frequency ingredients -/

section
variable [Zoom] [Request] [Design] [Forecast]

/-- Script fields before pinning. Their difference is the prescribed
Jacobi field in the middle. -/
structure Patch (s : Stage) (op : K → Rest → Beat → Ribbon → MF) : Prop where
  plain {o G} : Sign o → Calm s G → Plain (NeedleIn s) (op o G)
  solves {o G i v} : Sign o → Calm s G → NeedleIn s i v →
    let h := op o G i v
    Sleeve s (5*s.w) i h ∧ Straight s h ∧ Filmy s h ∧
    (∀ X ∈ verge s o, (pen s G).L h X = 0)
  price {o G i v p} : Sign o → Calm s G → NeedleIn s i v → Price p v →
    Price (p - 3 * localToll s) (op o G i v)
  lip {o G H i v p δ} : Sign o →
    Calm s G → Calm s H → ClosePilot G H δ → NeedleIn s i v → Price p v →
    Price (p+δ - 3 * localToll s) (op o G i v - op o H i v)
  seam {G i v} : Calm s G → NeedleIn s i v →
    ∀ X, |lane s X| ≤ 2 →
    op 1 G i v X - op (-1) G i v X = test s G i v X

end

class Ell : Prop where
  high [Zoom] [Request] [Design] [Forecast] {s : Stage} : s.Valid → GapPart false s
  patch [Zoom] [Request] [Design] [Forecast] {s : Stage} : s.Valid → ∃ op, Patch s op

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
