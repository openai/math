module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Prelude
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.AxleGear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheet
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Real

/-!
# Desk, Orchestra, Chord

Actual Arch model: tangent page clouds as ports, cuts as
transitions, iterative approximation equations through Gear.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Gait Concerto Set Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (r : Echo.Radar K J)

namespace Gait.Desk

/-- The Arch model. Page prefix streams.
Gear equation (Horizontal) uses the orientation with x the root. -/
def orchestra : Orchestra K T.target where
  X x k := J → B.Plot T (d.page x k)
  voice x k := ACloud.pi (fun _ => B.cloud T (d.page x k))
  lower x := fun {j k} _ => LinearMap.piMap (fun _ => d.snipper (B.cut T) x j k)
  gear := d.Gear dye B.bass T r

/-- Slow-rate score system (use `(d.orchestra ...).rate` to rerate it). -/
abbrev concerto : Concerto T.target Amp.w :=
  (d.orchestra B T r).standard

/-- The corresponding labelled system with tests and pressure information. -/
abbrev tactus : Tactus (d.concerto B T r) :=
  (d.orchestra B T r).tactus d

end Gait.Desk

namespace Visit

/-- Visibility: arch readings from a single vertex detect the solution. -/
def Apparent : Prop :=
  ∀ A : Finset ℕ, 2 ≤ A.card → ∀ x ∈ A,
    ∀ z ∈ ((d.orchestra B T r).auditorium A).tame,
      (∃ᶠ t in atTop, ∃ k, d.flush x t ≤ d.run k ∧
        ∀ j, d.slicer (B.cut T) x (d.flush x t) (d.run k) (z x k j) = 0) →
      z = 0

end Visit

namespace Gait.Desk

/-- Read the solution at all vertices, stages, and representation coordinates. -/
def chord (A : Finset ℕ) : ((d.orchestra B T r).auditorium A).tame →ₗ[T.target.R]
    (∀ s : ℕ × ℕ, J → (B.cloud T (d.page s.1 s.2)).tame) :=
  LinearMap.pi fun s =>
    (ACloud.piFinite _).toLinearMap ∘ₗ
      (d.concerto B T r).hallNote A (tests 0.06) s.1 s.2

lemma chord_apply (A) (z) (s) (j) :
    (d.chord B T r A z s j).val = z.val s.1 s.2 j := rfl

lemma chord_injective (A) : Function.Injective (d.chord B T r A) := by
  intro u v e
  refine Subtype.ext (funext fun x => funext fun k => funext fun j => ?_)
  exact congrArg (fun f => (f (x,k) j).val) e
