module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Auth
-- split_iso
import all OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Split

/-!
# Linked by projection

Distill the native comparison into the core class-level comparison:
the actual projection on amplified solutions gives the comparison
iso after passing to observations on the source and peeling off
the split piece on the target. In particular *any* identification
with observations, equipped with a lift to raw solutions,
also **splits** full test by projection. We will use that form for
composing comparisons.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Function

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {g : Gaze E X} {Δ : Type}
  {L : Type} [AddCommGroup L] [Module E.R L]

def Linked (g : Gaze E X) {s : Scroll E} (f : RayAt X Δ s) : Prop :=
  ∃ e : (Δ → g.Seen) ≃ₗ[E.R] (s.bill Δ).Y,
    ∀ x, e (g.screen Δ x) = (s.bill Δ).peel (f x)

def Splits (s : Scroll E) (a : L →ₗ[E.R] s.H) : Prop :=
  Bijective (s.peel ∘ₗ a) ∧ Bijective (a.coprod s.hem.subtype)

theorem Linked.lift {s : Scroll E} {f : RayAt X Δ s} (h : Linked g f)
    (u : L →ₗ[E.R] (Δ → X)) (hu : Bijective (g.screen Δ ∘ₗ u)) :
    Splits (s.bill Δ) (f ∘ₗ u) := by
  obtain ⟨e, comm⟩ := h
  have hb := e.bijective.comp hu
  have h' : Bijective ((s.bill Δ).peel ∘ₗ f ∘ₗ u) := by
    rwa [show ⇑((s.bill Δ).peel ∘ₗ f ∘ₗ u) = (e ∘ (g.screen Δ ∘ₗ u))
      from funext fun z ↦ (comm (u z)).symm]
  exact ⟨h', Scroll.split_iso _ h'⟩

theorem Linked.split {s : Scroll E} {f : RayAt X Δ s} (h : Linked g f)
    (u : L →ₗ[E.R] X) (hu : Bijective (g.showing ∘ₗ u)) :
    Splits (s.bill Δ) (f ∘ₗ LinearMap.piMap fun _ ↦ u) := by
  apply h.lift _
  constructor
  · exact fun _ _ he ↦ funext fun i ↦ hu.1 (congrFun he i)
  · intro v
    choose z hz using fun i ↦ hu.2 (v i)
    exact ⟨z, funext hz⟩

variable {Z : Type} [AddCommGroup Z] [Module E.R Z] {w r : ℕ}

theorem Accord.linked {s : Scroll E} (a : Accord g Δ s Z w r)
    (c : g.Crystal L w) {f : RayAt X Δ s} (hf : Aimed g f) : Linked g f := by
  obtain ⟨j, hj⟩ := c.connects
  obtain ⟨_, e, _, comm, _⟩ := a.compares c f j hf hj
  exact ⟨e, comm⟩

/-- Lands in full test, linking the two sides. -/
def LinkAt (g : Gaze E X) {v : Vial E} (p : v.Parcel X Δ) (F : Submodule E.R v.full) : Prop :=
  ∃ f : RayAt X Δ (v.fill F), Linked g f ∧ ∀ x i j, (f x i j).val = p x i j

theorem Accord.linkAt {v : Vial E} {p : v.Parcel X Δ} {F : Submodule E.R v.full}
    (a : Accord g Δ (v.fill F) Z w r)
    (c : g.Crystal L w) (hf : AimedAt g p F) : LinkAt g p F := by
  obtain ⟨f, aim, eq⟩ := hf
  exact ⟨f, a.linked c aim, eq⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
