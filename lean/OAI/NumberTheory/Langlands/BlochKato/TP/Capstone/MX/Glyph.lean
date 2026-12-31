module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Conduct
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum.WidthAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Approx.Approx
public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.DuetAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Paired
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Temperature

/-!
# Matched solutions (P9 reconstruction, changed model)

Claim (`Glyph`) about a matched *mode*, with order m, and the
corresponding *packet*. These coefficients are specified here via
`XM`, `XP` respectively: the two raw matrix-valued functions for
the experiments.

* `Assembly`: identifies packet solutions with copies of mode
  solutions through specified coefficient insertions.
* `Turn`: a complex structure, by giving i-action via specified
  matrix on actual prefixes.
* `Determined` includes ranks and actual arrows for the stable
  corollary, via `Stable`. Also compatibility with the halving
  interpretation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false

open Studio Gait Palace
open scoped NNReal ENNReal

attribute [local instance] ACloud.real

open Scale Pendulum

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

section
variable {E : Point} {V W : Type} [AddCommGroup V] [Module E.R V]
  [AddCommGroup W] [Module E.R W]

/-- Source: m copies of the complexification of a wire. -/
abbrev copies (L : ACloud E V) (m : ℕ) :=
  ACloud.pi (fun _ : Fin m × Bool => L)

/-- Claim on X with a complex structure (i-action j): it admits a
complex-linear mono from m complexified wires, with approximation in
our cost sense; at temperature becomes iso. The rotation
condition is the intertwining of complex structures; the iso
condition is on this very map after applying `tmap`. -/
def Stable (Ω : Zoom E) (X : ACloud E W) (j : X.tame →ₗ[E.R] X.tame)
    (L : ACloud E V) (m : ℕ) : Prop :=
  ∃ f : (copies L m).tame →ₗ[E.R] X.tame,
    Function.Injective f ∧
    Rotates quarter j (f ∘ₗ (ACloud.piFinite _).symm.toLinearMap) ∧
    (copies L m).Approx X f ∧
    Function.Bijective ((copies L m).tmap Ω X f)

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)

abbrev family {I : Type} [Fintype I] (r : Echo.Radar K I) (d : Desk K) :=
  d.orchestra B T r

section
variable {I : Type} [Fintype I] {r : Echo.Radar K I}

/-- Action of i by a specified matrix. -/
def Turn (M : Matrix I I ℝ) (J : Spin (family B T r) D.b r.S) : Prop :=
  ∀ d A h, Tuning (d.chord B T r A) (d.chord B T r A) M (J d A h) ∧
            Rotation (J d A h)

theorem Conduct.spin [DecidableEq I] {M : Matrix I I ℝ}
    (h : Conduct B T r.R r.S r.X r.X)
    (inter : ∀ z, r.X z * M = M * r.X z) (sq : M * M = -1) :
    ∃ J : Spin (family B T r) D.b r.S, Turn B T M J := by
  have sound (d : Desk K) (A) (good : Legal d D.b r.S A) :
      ∃ j, Tuning (d.chord B T r A) (d.chord B T r A) M j :=
    (h M inter d ⟨good.valid, good.base, good.stamp⟩).2 A
  choose J ok using sound
  exact ⟨J, fun d A hd => ⟨ok d A hd,
    Tuning.rotation (d.chord_injective ..) sq (ok d A hd)⟩⟩

/-- Baseline: solutions X have raw rank 4m (so *normalized complex*
rank m). Wires: scalar L, raw rank one; elliptic W, raw rank two.
And we also have a claim after halving width in any axis z;
see also `Rotary` for width isomorphisms respecting the i-action. -/
def Determined (Ω : Zoom T.target) (M : Matrix I I ℝ) (r : Echo.Radar K I)
    (m : ℕ) (A : Finset ℕ) : Prop :=
  let O := family B T r
  let d := D.baseline r.S
  let X := (O d).auditorium A
  let L := B.keys.cloud T 0
  let W := B.cloud T 0
  (∃ (good : Legal d D.b r.S A) (J : Spin O D.b r.S),
    Turn B T M J ∧
    Rotary J ∧
    Stable Ω X (J d A good) W m ∧
    Stable Ω X (J d A good) L (2*m)) ∧
  X.rank = ↑(4*m : ℕ) ∧
  W.rank = 2 ∧ L.rank = 1 ∧
  ∀ z,
    let d' := half d z
    ((O d').auditorium A).rank = ↑(2*m : ℕ) ∧
    Nonempty ((B.cloud T d'.v).tame ≃ₗ[T.target.R] L.tame)

variable {J : Type} [Fintype J] {n : ℕ}

/-- Solutions of the packed coefficient Y truly are the sum of the
mode solutions via the specified matrices. See also `Conduct` for
single-edge action. -/
def Assembly (R : Rates K) (S : Finset (Place ℚ))
    (X : TimeGroup K → Matrix I I ℝ) (Y : TimeGroup K → Matrix J J ℝ)
    (ins : Fin n → Matrix J I ℝ) (test : Fin n → Matrix I J ℝ) : Prop :=
  Conduct B T R S X Y ∧
  Conduct B T R S Y X ∧
  (∀ i z, Y z * ins i = ins i * X z) ∧
  (∀ i z, X z * test i = test i * Y z) ∧
  ∀ d : Desk K, d.Plays D S →
    ∀ A, Palace.Ensemble (fun _ => d.chord B T ⟨R, S, X⟩ A) (d.chord B T ⟨R, S, Y⟩ A) ins

end

variable {Δ I : Type} [Fintype Δ] [Fintype I] [DecidableEq Δ] {n : ℕ}

def Glyph (Ω : Zoom T.target) (R : Rates K) (S : Finset (Place ℚ))
    (XM : TimeGroup K → Matrix (Δ × Fin 2) (Δ × Fin 2) ℝ)
    (XP : TimeGroup K → Matrix (Δ × I) (Δ × I) ℝ)
    (ins : Fin n → Matrix (Δ × I) (Δ × Fin 2) ℝ)
    (test : Fin n → Matrix (Δ × Fin 2) (Δ × I) ℝ)
    (m : ℕ) (A : Finset ℕ) : Prop :=
  Determined B T Ω (Fanfare.modeI Δ) ⟨R, S, XM⟩ m A ∧
  Assembly B T R S XM XP ins test

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX
