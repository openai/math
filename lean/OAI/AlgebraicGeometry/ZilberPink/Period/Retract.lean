module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Place
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates

/-!
# Coordinates and local ambient retraction

Uses the étale portals of *Arithmetic estimates*.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open _root_.Topology Filter

namespace AffineSystem
variable {i : FI} (X : AffineSystem i)

lemma continuous_coords : Continuous X.coords :=
  continuous_pi fun _ => (continuous_apply _).comp Sol.isEmbedding.continuous

lemma continuous_place : Continuous X.place :=
  X.continuous_coords.comp X.H.loc.continuous

namespace Good

variable {X}

lemma ambient_fn (h : X.Good) (a : X.H.A) :
    ∃ f : (i → ℂ) → ℂ, (∀ x, AnalyticAt ℂ f x) ∧ ∀ p, f (X.coords p) = p a := by
  have : a ∈ Algebra.adjoin X.H.E (Set.range X.coord) := by rw [h.adjoin]; trivial
  induction this using Algebra.adjoin_induction with
  | mem _ ha =>
    obtain ⟨j,rfl⟩ := ha
    let L : (i → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    exact ⟨L, fun _ => L.analyticAt _, fun _ => rfl⟩
  | algebraMap r =>
    exact ⟨_, fun _ => analyticAt_const, fun p => (p.commutes r).symm⟩
  | add _ _ _ _ i j =>
    obtain ⟨f,s,t⟩ := i; obtain ⟨g,u,v⟩ := j
    exact ⟨_, fun x => (s x).add (u x), by simp [t,v]⟩
  | mul _ _ _ _ i j =>
    obtain ⟨f,s,t⟩ := i; obtain ⟨g,u,v⟩ := j
    exact ⟨_, fun x => (s x).mul (u x), by simp [t,v]⟩

lemma isEmbedding_coords (h : X.Good) : IsEmbedding X.coords := by
  choose f ha he using h.ambient_fn
  have hg : Continuous (fun x a => f a x) :=
    continuous_pi fun a => continuous_iff_continuousAt.mpr fun x => (ha a x).continuousAt
  refine IsEmbedding.of_comp X.continuous_coords hg ?_
  rw [show (fun x a => f a x) ∘ X.coords = (fun p a => p a) from funext fun p =>
    funext fun a => he a p]
  exact Sol.isEmbedding

lemma ambient_glass (h : X.Good) (s : X.H.Mark) :
    ∃ g : (i → ℂ) → X.H.Mark, Glass g (X.place s) ∧ ∀ᶠ t in 𝓝 s, g (X.place t) = t := by
  obtain ⟨n,k,p,hp,he⟩ := exists_portal s
  choose f ha hf using fun j => h.ambient_fn (k j)
  let f' := fun x j => f j x
  have hfa : AnalyticAt ℂ f' (X.place s) := analyticAt_pi_iff.mpr (fun j => ha j _)
  have fe (t) : f' (X.place t) = view k t := funext fun j => hf j _
  refine ⟨p ∘ f', Glass.comp (by rw [fe]; exact hp.glass) hfa, ?_⟩
  have := hp.target
  rw [he] at this
  filter_upwards [this] with t ht
  rw [Function.comp_apply, fe, ht]

lemma sector_glass (h : X.Good) {j x} (hx : x ∈ X.U j) :
    ∃ g : (i → ℂ) → X.H.Mark, Glass g x ∧ g =ᶠ[𝓝[X.U j] x] X.lift j := by
  obtain ⟨g,hg,hf⟩ := h.ambient_glass (X.lift j x)
  rw [h.section_lift j x hx] at hg
  refine ⟨_, hg, ?_⟩
  filter_upwards [(h.continuousOn j x hx).eventually hf, self_mem_nhdsWithin] with y hy ym
  rw [h.section_lift j y ym] at hy
  exact hy

end Good
end AffineSystem
end OAI.AlgebraicGeometry.ZilberPink.Period
