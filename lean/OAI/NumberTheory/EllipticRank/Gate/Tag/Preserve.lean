module
public import OAI.NumberTheory.EllipticRank.ANG.Paint.Wash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open ANG Wind OAI.NumberTheory.RankCircuits Spectrum DeskTheory

variable {K A : Type} [Field K] [NumberField K] {S : Scene} {P : Setup K S}
variable {α β : Type} {x : Desk P α} {y : Desk P β}
variable {T : SKU K A} {f : α → A → ℤ} {g : β → A → ℤ}
variable {b b' w w' : ℝ}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

/-- Stronger fit with lighting. -/
structure Costume (a : Chart S ι) (k : Sector ι) (T : SKU K A) (w b : ℝ)
    (x : Desk P α) (f : α → A → ℤ) : Prop where
  lit : Lit a k T b x f
  fits : Fits T (Real.exp w) f

lemma Costume.mono (h : Costume a k T w b x f) (wi : w ≤ w') (tr : b ≤ b') :
    Costume a k T w' b' x f :=
  ⟨h.lit.mono tr, fun u i => (h.fits u i).trans (by gcongr)⟩

lemma Costume.carry [WAPI] [IsGalois ℚ K] (h : Costume a k T w b x f) (z : β → α)
    (p : x.Carries id y z) : Costume a k T w b y (f ∘ z) :=
  ⟨h.lit.carry (p.comp f), fun u i => h.fits (z u) i⟩

lemma Costume.fit (h : Costume a k T w b x f) : T.Fit w b x f := by
  refine ⟨fun u i => ?_,h.lit.1⟩
  rw [Real.exp_add,mul_comm]
  exact h.fits u i
