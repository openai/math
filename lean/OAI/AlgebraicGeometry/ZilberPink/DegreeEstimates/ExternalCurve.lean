module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Equivariance
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Curve
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Intertwiner
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix

/-!
# External curve
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard ReturnEstimates
open scoped Matrix.Norms.Elementwise

abbrev Selector [M : World] (k i : Ix) := ★(k.α → i.α)

abbrev read [M : World] {i k : Ix} (π : Selector k i) (x : Space i) :
    Space k := ☆(x ∘ π)
abbrev see [M : World] {i k : Ix} (π : Selector k i) (x : Space i) :=
  asVec ℂ k.E (read π x)

lemma via_read : ∀ᵂ M, ∀ {i k} (π : Selector k i)
    {x y : Space i} {f : ★ ℂ → ★ ℂ},
    (∀ j, f (atIdx x j) = atIdx y j) →
      ∀ j, f (atIdx (read π x) j) = atIdx (read π y) j := by
  eventually M =>
  intro i k π x y f h j
  apply ‡atIdx_match h
  transfer; exact ⟨π j,rfl,rfl⟩

abbrev curveValues [M : World] (X : InternalSystem) {i}
    (π : Selector X.index i) (s : Selector X.rank i) (x d : Space i) :=
  asVec ℂ X.rank.E ✧(curve X.X π s x d)

lemma expand_keysOut : ∀ᵂ M, ∀ (X : InternalSystem) [Finite X.rank.E] {i} π s (x d : Space i),
    curveValues X π s x d =
      see s d + form X (read π x) (read π d) *ᵥ see s x := by
  eventually M =>
  intro X _ i π s x d
  unfold curveValues see form
  lin_transfer
  rfl

lemma map_keysOut : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X →
    ∀ {i} π s {u} (a : Aut u) {x y d e : Space i},
      (∀ j, a.hom (atIdx x j) = atIdx y j) →
      (∀ j, a.hom (atIdx d j) = atIdx e j) →
      vecMap a.hom (curveValues X π s x d) = curveValues X π s y e := by
  eventually M =>
  intro X h i π s u a x y d e hy he
  have := ‡finite_rank h
  rw [‡expand_keysOut X, ‡expand_keysOut X, map_add, vecMap_mulVec,
    ‡map_form h a (‡via_read π hy) (‡via_read π he)]
  exact congrArg₂ (· + ·) (funext (‡via_read s he)) (congrArg _ (funext (‡via_read s hy)))

abbrev Switch [M : World] (X : InternalSystem) := iMat ℤ X.rank.E X.rank.E

abbrev mnorm [M : World] {i : Ix} (C : iMat ℤ i.E i.E) : ★ ℝ := ☆‖C‖

abbrev lift [M : World] {i : Ix} (C : iMat ℤ i.E i.E) :=
  asMat ℂ i.E i.E ✧(C.map Int.cast)

lemma map_lift : ∀ᵂ M, ∀ {i : Ix} {u} (a : Aut u) {C : iMat ℤ i.E i.E}, Poly u (mnorm C) →
    (lift C).map a.hom = lift C := by
  eventually M =>
  intro _ u a C h
  ext i j
  exact a.commutes ⟨_, ‡tiny_mat h i j⟩

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
