module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.LetterAlgebra

/-!
# Algebra laws for movement

The predicate requested for `MultClosure`: across a fixed
seam at fixed fee, letters move additively and compatibly with constants,
and multiplicatively after payment of another fee. These are strict laws
on a *slot* (complex before taking cohomology).
In the case of constant seams, movement need see only the function on
the positive support.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet

open Studio Pixel Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

structure MultAt (M : Fleet F) (l : LieQuotient K)
    (coef : Aqp I →+* F.Op F ∅ 0)
    (x y : ℕ) (E : HS I K) (r : HD I K) : Prop where
  nn : 0 ≤ r
  const (c : ℝ) : M.move (fun _ => c) x y E r =
    ((coef (Aqp.const I c)).cut (Set.empty_subset _)).pay nn
  add {f g} : Letter l f → Letter l g →
    M.move (f + g) x y E r = M.move f x y E r + M.move g x y E r
  mul {f g} : Letter l f → Letter l g →
    (M.move f x y E r).comp (M.move g x y E r) =
      (M.move (f * g) x y E r).pay (le_add_of_nonneg_left nn)
  support (e : Seam K) : E = HS.const I e →
    ∀ {f g}, Letter l f → Letter l g → (∀ z, 0 < e z → f z = g z) →
      M.move f x y E r = M.move g x y E r

/-- Movement laws for all letters on envoy seams. -/
def Mult (M : Fleet F) (l : LieQuotient K) (S : Finset (Place ℚ))
    (coef : Aqp I →+* F.Op F ∅ 0) : Prop :=
  ∀ ⦃x y : ℕ⦄ ⦃E : HS I K⦄ ⦃r : HD I K⦄, Envoy S x y E r →
    M.MultAt l coef x y E r

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Fleet
