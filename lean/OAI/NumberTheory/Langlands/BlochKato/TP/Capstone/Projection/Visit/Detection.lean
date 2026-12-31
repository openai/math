module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.ProjectionReport
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Shadow
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Cheap
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Rosette

/-!
Resolution up to vanishing cost implies detection at the limit.

We get detection even using just two distinct vertices,
and even ignoring the ambiguity in lifting nominal values there,
as long as we have arbitrarily large depths.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Crown Palace CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

open Arc

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {tr : Routes c S} {h : A.Sound R}
  {X : Type} [AddCommGroup X] [Module A.Z.R X]

namespace Visit
variable {a : Axes A.b} {f : Orb h c.q S} {d₀ : Dress e tr}
    {b : Board} {m : Mooring A.Z (Seam K) X} (t : Visit a f d₀ b m)

private def blind (M : Set ℕ) (D : ℝ≥0) : Submodule A.Z.R (Δ → book a f) :=
  ((amp Δ (Arc.detect A.T (deeper ((yard a d₀ b).q 0) D) M)).comp (t.α D)).ker

private def eye (a : Axes A.b) (f : Orb h c.q S) (x : ℕ) :
    Gaze A.Z (book a f) :=
  f.eye a c.R x

private lemma cheap {M} (hm : Adequate ((yard a d₀ b).q 0) M) :
    Cheap atTop (t.blind M) (gaze a f) := by
  have each (x) (hx : x ∈ a.J) : Cheap atTop (t.blind M) (eye a f x) := by
    intro D ε pos
    exact cheap_bound (look a f (⟨x,hx⟩,D)) (f.look_ker a c.R Δ x hx D)
      (t.authentic.resolves M hm _ ε pos)
  exact (each a.x a.hx).duo (each a.y a.hy)

private lemma vanish {M} (hm : Adequate ((yard a d₀ b).q 0) M) {z}
    (hz : ∃ᶠ D in atTop, ∀ i : ↥a.J, i.val ∈ M → (t.tower.link D).Ghost i z) :
    z = 0 := by
  refine (t.cheap hm).zero (f.clear a c.R) t.listen t.floats.iso.1 z ?_
  change ∃ᶠ D in atTop, t.lift z ∈ t.blind M D
  refine (hz.and_eventually t.reports).mono ?_
  rintro D ⟨ghost,r⟩
  exact LinearMap.mem_ker.mpr (funext fun j => funext fun k => r.detect_zero ghost j k)

lemma detects (i j : ↥a.J) (ne : i ≠ j) (z)
    (h : ∃ᶠ D in atTop, (t.tower.link D).Ghost i z ∧ (t.tower.link D).Ghost j z) :
    z = 0 := by
  refine t.vanish (M := {i.val,j.val}) ?_ (h.mono ?_)
  · intro x _ _
    by_cases xe : x = i.val
    · exact ⟨_, j.2, xe ▸ (fun e => ne (Subtype.ext e)), a.wide _ j.2, Or.inr rfl⟩
    · exact ⟨_, i.2, xe, a.wide _ i.2, Or.inl rfl⟩
  · rintro D ⟨x,y⟩ k (e|e)
    · rwa [show k = i from Subtype.ext e]
    · rwa [show k = j from Subtype.ext e]

end Visit

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
