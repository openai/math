module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.ExternalCurve
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalEstimates
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Rank

/-!
# Constant rank input
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

open Module

abbrev heard (X : SystemData) {i : FI} (π : X.i → i) (s : X.X.n → i)
    (θ : Root i) (C) (x : i → ℂ) :=
  (θ.tan x).map ((act C).comp (curve X.X π s x)).toLinearMap

abbrev hears [M : World] [Arith M] (X : InternalSystem) {i} (π : Selector X.index i)
    (s : Selector X.rank i) (θ : Chart i) (C : Switch X) (x : Space i) :=
  asSub ℂ X.rank.E ✧(heard X π s θ C x)

lemma mem_hears : ∀ᵂ M, ∀ (X : InternalSystem) [Finite X.rank.E] {i} π s θ C (x : Space i) z,
    z ∈ hears X π s θ C x ↔ ∃ d : Space i, ☆(d ∈ θ.tan x) ∧ lift C *ᵥ curveValues X π s x d = z := by
  eventually M =>
  intro X _ i π s θ C x z
  obtain ⟨_,rfl⟩ := ‡(asVec_surjective ℂ) _ z
  unfold hears lift curveValues
  lin_transfer
  rfl

lemma twin_hears_le (l : Bridges) : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ {i : Ix}, StdArity i → ∀ {u}, Huge u →
      ∀ {θ : Chart i}, RootPay (.tiny u) θ →
        ∀ {C : Switch X}, Poly u (mnorm C) →
          ∀ {x y : Space i}, MatchedSample u x y →
            ∀ π s, finrank (★ ℂ) (hears X π s θ C x) ≤ finrank (★ ℂ) (hears X π s θ C y) := by
  eventually M =>
  rintro X h i hi u hu θ pay C poly x y ⟨a,hy⟩ π s
  change Aut u at a
  have := ‡indexWorld
  have := Ix.finite hi
  have := ‡finite_rank h
  rw [← finrank_vecSpan a.hom (hears X π s θ C x)]
  refine Submodule.finrank_mono ((gc_vecSpan_vecLift _ _ _).mpr ?_)
  intro z hz
  obtain ⟨d,hd,rfl⟩ := (‡mem_hears X π s θ C x z).mp hz
  obtain ⟨e,he⟩ := ‡(asVec_surjective ℂ) i.E (a ∘ atIdx d)
  have m : ∀ j, a.hom (atIdx d j) = atIdx e j := congrFun he.symm
  rw [mem_vecLift, vecMap_mulVec, ‡map_lift a poly, ‡map_keysOut h π s a hy m, ‡mem_hears X]
  exact ⟨e,(‡(l.transport) hi hu pay a hy m).mp hd,rfl⟩

open Filter _root_.Topology

theorem regular (l : Bridges) : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ {i : Ix}, StdArity i → ∀ {u}, Huge u →
      ∀ {θ : Chart i} {x}, Captures (.tiny u) θ x → Pays (.poly u) x →
        ∀ {C : Switch X}, Poly u (mnorm C) →
          ∀ (π : Selector X.index i) (s : Selector X.rank i),
            ☆(∀ᶠ y in 𝓝[θ.hull x] x,
              finrank ℂ (heard X π s θ C y) = finrank ℂ (heard X π s θ C x)) := by
  eventually M =>
  intro X h i hi u hu θ x cap pay C poly π s
  have := ‡finite_rank h
  obtain ⟨r,r0,t⟩ := ‡(l.twins) hi hu cap pay
  have eq (y : Space i) (hy : ☆(y ∈ θ.hull x ∧ dist y x < r)) :
      ☆(finrank ℂ (heard X π s θ C y) = finrank ℂ (heard X π s θ C x)) := by
    have v : MatchedSample u y x := by
      obtain ⟨a,e⟩ := t y hy
      exact ⟨a.symm, fun j => by rw [← e, a.symm_apply_apply]⟩
    have e := congrArg (fun n : ℕ => (n : ★ ℕ))
      ((‡(twin_hears_le l) h hi hu cap.pay poly v π s).antisymm
        (‡(twin_hears_le l) h hi hu cap.pay poly (t y hy) π s))
    unfold hears at e
    lin_transfer [e]
    exact id
  transfer [r0,eq]
  exact Metric.mem_nhdsWithin_iff.mpr ⟨_,r0, fun _ b => eq _ ⟨b.2,b.1⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
