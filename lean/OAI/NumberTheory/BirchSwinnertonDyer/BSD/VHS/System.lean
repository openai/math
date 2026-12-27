module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniversalCover

/-!
A variation on the universal cover of a complex domain. Monodromy
convention: product in travel order, action by inverse transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
open BSD.Common.TruncPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {U : Set ℂ} {a : U}

/-- Holomorphic germ into the universal cover. -/
structure PlotAt (f : ℂ → Univ a) (z : ℂ) : Prop where
  continuous : ∀ᶠ t in 𝓝 z, ContinuousAt f t
  analytic : AnalyticAt ℂ (fun t => ((f t).proj : ℂ)) z

/-- Integral variation of polarized pure Hodge structures, centered. -/
structure System (ι : Type*) [Fintype ι] [DecidableEq ι] {U : Set ℂ} (a : U) where
  w : ι → ℤ
  B : Matrix ι ι ℚ
  F : Univ a → Fil ι
  M : Loop a →* Matrix ι ι ℤ
  opposed : ∀ u, Opposed w (extendMat ℂ B) (F u)
  invariant : ∀ γ, (extendMat ℚ (M γ))ᵀ * B * extendMat ℚ (M γ) = B
  equivariant : ∀ γ u, F (γ • u) = pushFil (extendMat ℂ (M γ)) (F u)
  regular : ∀ {f : ℂ → Univ a} {z : ℂ}, PlotAt f z →
    HolFilAt w (F ∘ f) z ∧ HorizAt (F ∘ f) z

namespace System
variable (V : System ι a)

abbrev BC : Matrix ι ι ℂ := extendMat ℂ V.B
abbrev MC (γ : Loop a) : Matrix ι ι ℂ := extendMat ℂ (V.M γ)
abbrev frame (u : Univ a) : Matrix ι ι ℂ := polarFrame V.w V.BC (V.F u)
abbrev pure (u : Univ a) : Fil ι := polarPure V.w V.BC (V.F u)
abbrev metric (u : Univ a) : Matrix ι ι ℂ := polarMetric V.w V.BC (V.F u)

lemma polar (u : Univ a) : Polar V.w V.BC (V.F u) := (V.opposed u).polar

lemma ortho (u : Univ a) : Ortho V.w V.BC (V.F u) (V.frame u) :=
  (V.polar u).frame

lemma goodAt {f : ℂ → Univ a} {z : ℂ} (hf : PlotAt f z) :
    GoodAt V.w V.BC (V.F ∘ f) z :=
  ⟨V.polar _, (V.regular hf).1, (V.regular hf).2⟩

lemma invariant_complex (γ : Loop a) :
    (V.MC γ)ᴴ * V.BC * V.MC γ = V.BC := by
  have hm : extendMat ℂ (extendMat ℚ (V.M γ)) = V.MC γ := by
    ext i j; simp [MC, extendMat]
  have ht : extendMat ℂ ((extendMat ℚ (V.M γ))ᵀ) = (V.MC γ)ᴴ := by
    ext i j; simp [MC, extendMat]
  have h := congrArg (extendMat ℂ) (V.invariant γ)
  rwa [map_mul, map_mul, hm, ht] at h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
