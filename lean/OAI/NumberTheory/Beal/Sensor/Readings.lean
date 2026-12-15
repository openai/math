module

public import OAI.NumberTheory.Beal.Sensor.Bracket
public import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
public import OAI.NumberTheory.Beal.Profile.Rules

/-!
# Readings for the sensor argument

We work in a concrete run of the sensor rig at zoom. The actual
transcript will consist of a *base* (the rig taps) and one reading
per sensor through the full profile (of that sensor's power leg).
Here we write this reading in sector pieces; it hears through the
focused profile on each piece. We also introduce readings on
individual inputs through other profiles, for comparison.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

/-! ## Conventions -/

/-- Assignments of all noise variables. -/
abbrev Random (k : L.ι) := P.Noise → Seed (R.b k.1)

/-- Assignments of all variables. -/
abbrev Data (k : L.ι) := (J → X) × R.Random k

abbrev onPage (_R : S.Run T L) (_ : L.ι) := A

abbrev atom (u : P.Noise) (k : L.ι) : Env (Seed (R.b k.1)) :=
  Env.atom u.2.2.val _

abbrev pageEnv [Fintype J] (k : L.ι) : Env (J → X) :=
  Env.pi fun _ => R.onPage k

abbrev seedEnv [Fintype D] (k : L.ι) : Env (R.Random k) :=
  Env.pi fun u => R.atom u k

abbrev env [Fintype D] [Fintype J] (k : L.ι) : Env (R.Data k) :=
  (R.pageEnv k).prod (R.seedEnv k)

/-- The focus for a piece. -/
abbrev focus (P : Mux K A J D N) (i : D) (a : P.Piece i) : Cut :=
  ⟨(P.win i).cut.I, a, (P.win i).cut.partition_parts.le a.property⟩

/-! ## The sum to be transmitted -/

/-- Factor divided out of each sensor polynomial. -/
def gauge (_R : S.Run T L) (i : D) (k : L.I) : L.B :=
  (L.lab k).lab.scl (P.floorScore S.h T i / L.b k)

def phase (i : D) (t : P.Term i) (k : L.I) : L.B :=
  R.z k i t / R.gauge i k

def sigCoeff (i : D) (j : Fin N) (k : L.ι) : L.R k :=
  L.red k (R.phase i (j.castSucc, none) k.1)

/-- Signal on one page. -/
def sig (i : D) (k : L.ι) (x : X) : L.R k :=
  if R.live then L.glob k ((P.win i).x x) else 0

def noiseCoeff (i : D) (j : Fin (N+1)) (a : P.Piece i) (k : L.ι) : L.R k :=
  L.red k (R.phase i (j, some a) k.1) * L.glob k (P.win i).d

/-- Noise from one letter. -/
def noise (k : L.ι) (x : Seed (R.b k.1)) : L.R k :=
  L.red k (R.σ (Seed.value R.F x))

def sigMix (i : D) (k : L.ι) (x : J → X) : L.R k :=
  ∑ j, R.sigCoeff i j k * R.sig i k (x (P.page i j))

def noiseMix (i : D) (a : P.Piece i) (k : L.ι) (x : R.Random k) : L.R k :=
  ∑ j, R.noiseCoeff i j a k * R.noise k (x ⟨i,j,a⟩)

def mix (i : D) (k : L.ι) (x : R.Data k) : L.R k :=
  R.sigMix i k x.1 + ∑ a, R.noiseMix i a k x.2

/-! ## Pages -/

variable [Finite X] [Nonempty X] [Fintype D] [Fintype J]

def bare (s : J) : Read L.series R.onPage :=
  (if R.live then P.tap s else 0).read L.series A

/-- Collection on a page, before raising. -/
def pageRead (f : D → Fin N → ℝ → ℝ) (s : J) : Read L.series R.onPage :=
  R.bare s ⊔
    Finset.univ.sup (fun i => Finset.univ.sup (fun j =>
      if P.page i j = s then (L.view (P.win i).cut .id 0 (f i j)).read (R.sig i)
      else ⊥))

/-- Shifted bare readings. -/
def pageBase : Read L.series R.pageEnv :=
  Read.pi fun s => (R.bare s).raise (S.raiseBy T s)

/-- Pages to bracket. -/
def pages (lower : Bool) : Read L.series R.pageEnv :=
  Read.pi fun s => (R.pageRead (S.depth T lower) s).raise (S.raiseBy T s)

/-! ## Noise readings -/

/-- Profile heard on a particular noise input when requesting a given output profile. -/
def ear (_R : S.Run T L) (u : P.Noise) (f : ℝ → ℝ) :=
  listen (P.level S.h T u) ((S.curve T u.1 u.2.2).slope u.2.1) f

def noiseRead (u : P.Noise) (f : ℝ → ℝ) : Read L.series (R.atom u) :=
  (L.win u.2.2.val .id 0 (R.ear u f)).read R.noise

def noiseBase : Read L.series R.seedEnv :=
  Read.pi fun u => (Read.raise ⊥ (P.level S.h T u) : Read L.series (R.atom u))

def noises (f : P.Noise → ℝ → ℝ) : Read L.series R.seedEnv :=
  Read.pi fun u => (R.noiseRead u (f u)).raise (P.level S.h T u)

def extraMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ :=
  (S.curve T u.1 u.2.2).comp u.2.1

def winMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ :=
  (S.curve T u.1 u.2.2).full

/-! ## Combined readings -/

def base : Read L.series R.env :=
  R.pageBase.prod R.noiseBase

/-- One sensor, sending the given profiles. -/
def send (i : D) (f : P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  Finset.univ.sup (fun a => (L.view (focus P i a) .id 0 (f a)).read (R.mix i))

def transcript (f : ∀ i, P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  R.base ⊔ Finset.univ.sup fun i => R.send i (f i)

def full (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ :=
  (S.curve T i a).full

def cap (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ :=
  (S.curve T i a).cap

/-- Full transcript plus complementary readings (excluding the paying pieces). -/
def padded : Read L.series R.env :=
  R.transcript R.full ⊔ (R.noises R.extraMode).right R.pageEnv

/-- Side information on pages: the full profile on the signal mix. -/
def side : Read L.series R.pageEnv :=
  Finset.univ.sup (fun i => Finset.univ.sup fun a =>
    (L.view (focus P i a) .id 0 (R.full i a)).read (R.sigMix i))

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
