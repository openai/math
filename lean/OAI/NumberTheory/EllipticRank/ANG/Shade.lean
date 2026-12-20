module

public import OAI.NumberTheory.EllipticRank.ANG.SKU
public import OAI.NumberTheory.EllipticRank.ANG.Haze
public import OAI.NumberTheory.EllipticRank.ANG.Spill.Cut
public import OAI.NumberTheory.EllipticRank.LEX.Tint

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

open Spectrum
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K]
  {P : Setup K S} {α : Type}

/-- Spectral requirements on an integer letter at a station. -/
def Lit (a : Chart S ι) (k : Sector ι) (T : SKU K A) (trim : ℝ)
    (d : Desk P α) (x : α → A → ℤ) : Prop :=
  T.TrueOn trim d x ∧ ∀ i, Haze a k d (fun u => x u i)

/-- Raw tag with an interior fog correction. -/
structure Wash (a : Chart S ι) (k : Sector ι) (T : SKU K A) (trim : ℝ)
    (d : Desk P α) (x fog : α → A → ℤ) : Prop where
  haze (i : A) : Haze a k d (fun u => x u i)
  dyed (v : FinPlace K) (c : Stripe K A) (mc : c ∈ T.stripes)
      (j : Band) (ij : SKU.In c trim j)
      (U : Set (Space ι)) (cell : IsCell U) (band : U ⊆ (frame a).slab j) :
    ((∀ q ∈ U, mom ι q ∈ k.cone) →
      (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ (x+fog))) ∧
    ((∀ q ∈ U, mom ι q ∉ k.cone) →
      (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ x))

def Fits (T : SKU K A) (side : ℝ) (x : α → A → ℤ) : Prop :=
  ∀ u i, |(x u i : ℝ)| ≤ side * Real.exp (T.width i)

abbrev castLetter (m : ℕ) (x : α → A → ℤ) : α → A → ZMod m :=
  fun u i => x u i

/-- A clear input letter on the universal stock. -/
structure Clear (k : Sector ι) (T : SKU E.K A) (trim side : ℝ)
    (x : E.Ω → A → ℤ) : Prop where
  lit : ∀ᶠ c in E.lex.charts, Lit E.a k T trim c.gallery (x ∘ c.emb)
  typed : Typed k x
  fits : Fits T side x

/-- A fog-certified integral output and its connection to the ideal signal. -/
structure Shade (τ : E.lex.Trace) (X : Exact E.Ω) (k : Sector ι)
    (T : SKU E.K A) (trim side fee : ℝ)
    (ideal : E.Ω → A → ZMod m) (x fog : E.Ω → A → ℤ) : Prop where
  typed : Typed k x
  fits : Fits T side x
  colorful : Colorful fog
  live : τ.Live X x
  ghost : τ.Live X fog
  price : τ.H X fog ≤ fee
  wash : ∀ᶠ c in E.lex.charts, Wash E.a k T trim c.gallery (x ∘ c.emb) (fog ∘ c.emb)
  tracks (i : A) : Agree
      (fun u => ideal u i - castLetter m x u i)
      (proj k (fun u => castLetter m fog u i))

def Shaded (τ : E.lex.Trace) (X : Exact E.Ω) (k : Sector ι)
    (T : SKU E.K A) (trim side fee : ℝ)
    (ideal : E.Ω → A → ZMod m) : Prop :=
  ∃ x fog, Shade τ X k T trim side fee ideal x fog

/-- Integral source of a product. -/
structure Flake (k : Sector ι) (y : E.Ω → ℤ) : Prop where
  haze : ∀ᶠ c in E.lex.charts, Haze E.a k c.gallery (y ∘ c.emb)
  typed : Typed k y
  fits : fits y 1

abbrev stroke (z : Sector ι) (m : ℕ) [NeZero m]
    (x : E.Ω → A → ℤ) (y : E.Ω → ℤ) : E.Ω → A → ZMod m :=
  fun u i => proj z (fun v => (x v i : ZMod m) * (y v : ZMod m)) u

/-- Upper bound on vertical share of second input, closed sectors. -/
def Grazes (k l z : Sector ι) (b : ℝ) : Prop :=
  ∀ p ∈ k.cone, ∀ q ∈ l.cone, p+q ∈ z.cone → q none ≤ b * (p+q) none

end OAI.NumberTheory.EllipticRank.ANG
