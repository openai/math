module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pattern.LensMix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Catalog
public import Mathlib.Order.Filter.Basic

/-!
# TP pair mixed profile interface

Alongside `Catalog.Sharp`: bounds on lengths of PP mixed images modulo the seam kernel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Script ED

/-- Depth, left mark, right mark, sign, first and second budget widths
(at the target of the matrix), upper bound. -/
abbrev MixedRate (D V : Type) :=
  D → V → V → Bool → ℝ → ℝ → ℝ → Prop

variable {D P V : Type} (c : Catalog D P) (μ : MixedRate D V)
variable [Division] [TorsionData]

/-- Conditions for testing a pair at budget p, matrix m, limit L.
No length factor here; lengths in a realization may be scaled. -/
structure MixTest (d : D) (p : Bool → P) {l r : Lens V} (m : Pattern l r)
    (neg : Bool) (L : ℝ) : Prop where
  good : c.Good d
  left : l.Valid
  right : r.Valid
  expands : m.Expands neg
  rate : μ d l.v r.v neg (c.width (p false)) (c.width (p true)) L

/-- Bound mixed images modulo the seam slots. Factor f (usually passive volume). -/
def Mixed {X : Type} [AddCommGroup X]
    (len₂ : Set (Bool → X) → ℝ)
    (Z : D → (Bool → P) → Set X)
    (Γ : Bool → (l : Lens V) → (Bool → P) → Set (l.Index → X)) (f : ℝ) : Prop :=
  ∀ {d p} {l r : Lens V} {m : Pattern l r} {neg L}, c.MixTest μ d p m neg L →
    m.Within len₂ (Z d p) (Γ false l p) (Γ true r p) (L * f)

variable {I : Type*} {X : I → Type} [∀ i, AddCommGroup (X i)]

/-- Mixed bound before taking the limit. Eventually, separately for each test.
Passive factor 1. -/
def RawMixed (u : Filter I)
    (len₂ : (i : I) → Set (Bool → X i) → ℝ)
    (Z : (i : I) → D → (Bool → P) → Set (X i))
    (Γ : (i : I) → Bool → (l : Lens V) → (Bool → P) → Set (l.Index → X i)) : Prop :=
  ∀ {d p} {l r : Lens V} {m : Pattern l r} {neg L}, c.MixTest μ d p m neg L →
    ∀ᶠ i in u, m.Within (len₂ i) (Z i d p) (Γ i false l p) (Γ i true r p) L

variable {c μ}

theorem RawMixed.reindex {u : Filter I}
    {len₂ : (i : I) → Set (Bool → X i) → ℝ}
    {Z : (i : I) → D → (Bool → P) → Set (X i)}
    {Γ : (i : I) → Bool → (l : Lens V) → (Bool → P) → Set (l.Index → X i)}
    (h : c.RawMixed μ u len₂ Z Γ)
    {I' : Type*} {v : Filter I'} {e : I' → I} (he : Filter.Tendsto e v u) :
    c.RawMixed μ v (len₂ <| e ·) (Z <| e ·) (Γ <| e ·) :=
  fun ht => he.eventually (h ht)

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
