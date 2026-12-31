module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinNumerator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FocusRows

/-!
# Low columns on the inner face (V K5): data for scattering

At fixed vertex time use axis spatial coordinates X and fast time T,
with tensor components in aligned coordinates ("lab" at the vertex).
The frame is skyFrame; q(d) hence has lab covector skyQ(d).

M is the full metric series in powers a through the given order,
with harmonics of T; radial phases already expanded in it.
All inputs are ordinary (not hyper), to apply internally.
Demodulate the far data on closed hemispheres separately.

The corresponding results are in Quartic.Scatter:
* `second_zero` needs order-two solution, `Leading` and `Second`.
  Variation is optional.
* `scatter` needs order-three solution with variation, `Leading` and `Third`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Low

set_option autoImplicit false
@[expose] public section
noncomputable section

open ER Focus Focus.Rows

abbrev Tune := Rows (X 3 → ℂ)
abbrev Amp := X 3 → Ten ℂ

variable (g : Ten ℝ)

def J : Mat 4 := (Mat.skyFrame (unpack g)).inv

/-- Lab derivative, in axis coordinates X and fast time T. -/
def D (s : Fin 4) (f : Tune) : Tune :=
  J g 0 s • angDer f + ∑ j : Fin 3, J g j.succ s • Rows.map (pd j) f

def inp (M : Ten Tune) : Inp Tune :=
  Inp.mk M (fun s i => D g s (M i)) (fun s t i => D g s (D g t (M i))) 0

/-- Solved inner equation through degree n and variation flag v. -/
structure Solved (M : Ten Tune) (n : ℕ) (v : Bool) : Prop where
  temporal : Temporal (unpack g)
  base (δ : Bool) (_ : δ ≤ v) (i : IdS) :
    coef ⟨0, 0, δ⟩ (M i) = fun _ => if δ then 0 else (g i : ℂ)
  smooth (t : Tone) (_ : t.n ≤ n) (_ : t.δ ≤ v) (i : IdS) :
    COn ⊤ (coef t (M i)) Set.univ
  real (t : Tone) (_ : t.n ≤ n) (_ : t.δ ≤ v) (i : IdS) :
    coef t.opp (M i) = star (coef t (M i))
  reduced (t : Tone) (_ : t.n ≤ n) (_ : t.δ ≤ v) (i : IdS) :
    coef t ((inp g M).num i) = 0

/-- Conic far-zone symbol bound of order p (each derivative saves one power). -/
def Far {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : X 3) (p : ℝ) (u : X 3 → F) : Prop :=
  ∀ x : ℋ (X 3), Ev (1 ≤ len x ∧ 0 ≤ v ⬝ᵥ x) →
    ordinary.Sym ⊤ u x (fun _ => (len x)⁻¹) (len x ^ p)

/-- Smooth radiation data localized near d₀. -/
structure Cap (d₀ : X 3) (H : Amp) : Prop where
  smooth : COn ⊤ H (shell 3)
  loc : ∀ d ∈ shell 3, d₀ ⬝ᵥ d ≤ 1/2 → H d = 0

/-- Label at infinity (σ=1 incoming). -/
def label (σ : ℝ) (x : X 3) : X 3 := (-σ) • ang x

/-- Expected outgoing value (zero on incoming branch). -/
def out (σ : ℝ) (B : Amp) (x : X 3) : Ten ℂ :=
  if σ = -1 then B (ang x) else 0

variable (M : Ten Tune)

/-- Column n, harmonic k; δ true for phase variation. -/
def field (n : ℕ) (k : ℤ) (δ : Bool) : Amp :=
  fun x i => cell n k δ (M i) x

/-- Demodulate and multiply by R. -/
def far (n : ℕ) (k : ℤ) (δ : Bool) (σ : ℝ) (x : X 3) : Ten ℂ :=
  cis (-(k*σ*len x)) • (len x • field M n k δ x)

/-- Column-one far data and circularity. Incoming amplitude `H`,
outgoing `-H`. Variation rotates their phase by angle `y` to first order. -/
structure Leading (v : Bool) (d₀ : X 3) (H : Amp) (y : X 3 → ℝ) : Prop where
  unit : d₀ ∈ shell 3
  radiation : Cap d₀ H
  circular : ∀ d ∈ shell 3, Circular g d (H d)
  test : COn ⊤ y (shell 3)
  error (σ : ℝ) (_ : σ = 1 ∨ σ = -1) (δ : Bool) (_ : δ ≤ v) :
    Far ((-σ) • d₀) (-1+1/8) fun x =>
      let d := label σ x
      far M 1 1 δ σ x - σ • (if δ then (Complex.I * y d) • H d else H d)

/-- Outgoing-only radiation at second harmonic in column two. -/
structure Second (δ : Bool) (d₀ : X 3) (B : Amp) : Prop where
  radiation : Cap d₀ B
  error (σ : ℝ) (_ : σ = 1 ∨ σ = -1) :
    Far ((-σ) • d₀) (-1+1/8) fun x => far M 2 2 δ σ x - out σ B x

/-- Removing the secular term in column three. -/
def subPhase (σ : ℝ) (b : X 3 → ℝ) (x : X 3) : Ten ℂ :=
  far M 3 1 false σ x - (Complex.I * b x) • far M 1 1 false σ x

def subPhaseVar (σ : ℝ) (b db : X 3 → ℝ) (x : X 3) : Ten ℂ :=
  far M 3 1 true σ x - (Complex.I * b x) • far M 1 1 true σ x -
    (Complex.I * db x) • far M 1 1 false σ x

/-- Column-three asymptotics and remaining column-two bounds.
The outgoing change `A` in column three refers to varying *after*
removal of the secular term and comparing modulo the same phase
rotation as in column one. -/
structure Third (d₀ : X 3) (y : X 3 → ℝ) (A : Amp) : Prop where
  second (δ : Bool) (σ : ℝ) (_ : σ = 1 ∨ σ = -1) :
    Far ((-σ) • d₀) (-1+1/8) (far M 2 2 δ σ)
  mean : Far 0 (1/8) (field M 2 0 false)
  variation : Far 0 (-1+1/8) (field M 2 0 true)
  radiation : Cap d₀ A
  error (σ : ℝ) (_ : σ = 1 ∨ σ = -1) :
    ∃ b db : X 3 → ℝ, Far ((-σ) • d₀) (1+1/8) b ∧ Far ((-σ) • d₀) (1/8) db ∧
      Far ((-σ) • d₀) (1/8) (subPhase M σ b) ∧
      Far ((-σ) • d₀) (-1+1/8) fun x => subPhaseVar M σ b db x -
        (Complex.I * y (label σ x)) • subPhase M σ b x - out σ A x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Low
