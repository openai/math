module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Gaze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob

/-!
# Projection to a family of tests

The family is at a fixed Point. **Amplifiers** matter: the finite
test will be doubled, and the comparison theorem will apply after
amplifying both sides by `Δ`.

Think of a `Scroll` as a record with a full test `H` and its
quotient `Y` (with a piece at infinity removed). Tests and quotients
are actual modules at this Point. An index ranges through optional
parameters of tests (such as depths), with a filter.

A projection, at a given index, maps **raw**, amplified solution classes
to the full test. Our condition (`Leads`) on projection only bounds
the leaking cost after peeling: vanishing of the shaved image must
eventually force invisibility through any fixed depth up to any small
length error.
-/

@[expose] public section
noncomputable section

open Filter Function
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

structure Scroll (E : Point) where
  H : Ob E.R
  Y : Ob E.R
  peel : H →ₗ[E.R] Y
  onto : Surjective peel

namespace Scroll
variable (s : Scroll E)

/-- Split piece. -/
abbrev hem := LinearMap.ker s.peel

lemma width : E.length s.Y + E.length s.hem = E.length s.H :=
  E.length_surjective s.peel s.onto

@[instance_reducible]
def fromMap {Z : Type} [AddCommGroup Z] [Module E.R Z]
    (f : X →ₗ[E.R] Z) : Scroll E where
  H := Ob.of _ X
  Y := Ob.of _ f.range
  peel := f.rangeRestrict
  onto := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩

@[instance_reducible]
def pow (Δ : Type) : Scroll E where
  H := Ob.of _ (Δ → s.H)
  Y := Ob.of _ (Δ → s.Y)
  peel := LinearMap.piMap fun _ ↦ s.peel
  onto := by
    intro y
    choose x hx using fun i ↦ s.onto (y i)
    exact ⟨x, funext hx⟩

/-- Amplify. -/
abbrev bill (Δ : Type) := (s.pow Bool).pow Δ

lemma bill_H (Δ : Type) [Fintype Δ] :
    E.length (s.bill Δ).H = Fintype.card Δ * (2 * E.length s.H) := by
  change E.length (Δ → Bool → s.H) = _
  simp [E.length_pi]

lemma bill_Y (Δ : Type) [Fintype Δ] :
    E.length (s.bill Δ).Y = Fintype.card Δ * (2 * E.length s.Y) := by
  change E.length (Δ → Bool → s.Y) = _
  simp [E.length_pi]

end Scroll

namespace Gaze
variable (g : Gaze E X) (Δ : Type)

def batch : Gaze E (Δ → X) where
  ker d := Submodule.pi Set.univ fun _ ↦ g.ker d
  anti _ _ h _ hx j hj := g.anti h (hx j hj)

lemma batch_mem {x : Δ → X} {d} :
    x ∈ (g.batch Δ).ker d ↔ ∀ j, x j ∈ g.ker d :=
  ⟨fun h j ↦ h j trivial, fun h j _ ↦ h j⟩

lemma batch_cost [Fintype Δ] (d) :
    (g.batch Δ).cost d = Fintype.card Δ * g.cost d := by
  have h : (g.batch Δ).pull LinearMap.id = g.batch Δ := by rfl
  simpa [h] using (g.batch Δ).cost_eq_sum (fun _ ↦ g) LinearMap.id (d := d)
    (fun _ ↦ batch_mem g Δ)

lemma batch_mass [Fintype Δ] :
    (g.batch Δ).mass = Fintype.card Δ * g.mass := by
  simp_rw [mass, batch_cost]
  exact (ENNReal.mul_iSup _ _).symm

lemma batch_wire [Fintype Δ] {L : Type} [AddCommGroup L] [Module E.R L]
    {f : L →ₗ[E.R] X} (hf : g.Wire f) :
    (g.batch Δ).Wire (LinearMap.piMap fun _ ↦ f) := by
  rw [Wire, (g.batch Δ).mass_eq_sum (fun _ ↦ g.pull f) (block := fun _ _ ↦ batch_mem g Δ),
    E.length_pi]
  exact Finset.sum_le_sum fun _ _ ↦ hf

end Gaze

variable {I : Type}

/-- A projection of an archimedean module (in batches) to the
amplified test (family indexed by `I`). -/
abbrev Ray (X : Type) [AddCommGroup X] [Module E.R X]
    (Δ : Type) (s : I → Scroll E) :=
  ∀ i, (Δ → X) →ₗ[E.R] ((s i).bill Δ).H

def Leads (g : Gaze E X) {Δ : Type} (l : Filter I) (s : I → Scroll E)
    (f : Ray X Δ s) : Prop :=
  ∀ d, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ i in l,
    E.h (LinearMap.ker (((s i).bill Δ).peel ∘ₗ f i) : Set (Δ → X)) ((g.batch Δ).ker d) ≤ ε

/-- Verdict of a royal campaign, at a suitable board.
One already has the **full** cap and split lower bound,
as well as a projection. -/
structure Charter (g : Gaze E X) (Δ : Type) (l : Filter I)
    (s : I → Scroll E) (r : ℕ) (z : ℝ) : Prop where
  limits : ∀ᶠ i in l,
    E.length (s i).H ≤ ENNReal.ofReal z ∧ r ≤ E.length (s i).hem
  sends : ∃ f : Ray X Δ s, Leads g l s f

/-- Verdict for reconstruction, at a suitable board.

Derived consequences include exact module isomorphisms and
**splitting** after completion in the presence of marker wires
(based on `Seal`s).
-/
structure Treaty (g : Gaze E X) (Δ : Type) (l : Filter I)
    (s : I → Scroll E) (w r : ℕ) : Prop where
  rank : g.mass = w
  shaved : Tendsto (fun i ↦ E.length (s i).Y) l (𝓝 (w / 2 : ℝ≥0∞))
  full : Tendsto (fun i ↦ E.length (s i).H) l (𝓝 (w / 2 + r : ℝ≥0∞))
  split : Tendsto (fun i ↦ E.length (s i).hem) l (𝓝 (r : ℝ≥0∞))
  sends : ∃ f : Ray X Δ s, Leads g l s f

/-- Exam comparison at eventual indices by a span epi to the full test. -/
def Diplomatic (Z : Type) [AddCommGroup Z] [Module E.R Z] (l : Filter I)
    (s : I → Scroll E) : Prop :=
  ∀ᶠ i in l, ∃ (P : Submodule E.R Z) (f : P →ₗ[E.R] (s i).H), Surjective f

/-- At saturation, matches the length of the full test **without**
amplification. -/
structure Honor (Z : Type) [AddCommGroup Z] [Module E.R Z]
    (l : Filter I) (s : I → Scroll E) (w r : ℕ) : Prop where
  diplomatic : Diplomatic Z l s
  worth : E.length Z = w / 2 + r

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
