module

public import OAI.NumberTheory.Langlands.AEB.Defs

/-!
# Interfaces internal to the HC dictionary proof

Two inputs: the `fin` functor; smoothing moderate cusp functions and testing
against known rapidly decreasing forms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB

set_option autoImplicit false

open Filter Topology _root_.MeasureTheory MGL
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F

/-! ### Hilbert representations -/

variable (n F) in
class HaveHC : Prop where
  std : MaxCompact (stdK n F)
  conjugate {K : Subgroup A} (hK : MaxCompact K) :
    ∃ a : A, ∀ g : A, g ∈ K ↔ a * g * a⁻¹ ∈ stdK n F
  skew (π : HilbDual G) (X : LieAlg A) (v w : π.rep.ASmooth) :
    ⟪π.rep.aVal (π.rep.adρ X v), π.rep.aVal w⟫_ℂ =
      -⟪π.rep.aVal v, π.rep.aVal (π.rep.adρ X w)⟫_ℂ
  dense {K : Subgroup A} (hK : MaxCompact K) (π : HilbDual G) :
    DenseRange (fun v : fin K π.rep => π.rep.aVal v.val)
  lift {K : Subgroup A} (hK : MaxCompact K) (π : HilbDual G)
      (x : π.rep) (hfin : π.rep.arch.KFinite K x)
      (hlev : ∀ᶠ k : FinGL n F in 𝓝 1, π.rep.ρ k.val x = x) :
    ∃ v ∈ fin K π.rep, π.rep.aVal v = x
  simple {K : Subgroup A} (hK : MaxCompact K) (π : HilbDual G) :
    Simple (step K π.rep) (fin K π.rep)
  extend {K : Subgroup A} (hK : MaxCompact K) (π σ : HilbDual G)
      (e : fin K π.rep ≃ₗ[ℂ] fin K σ.rep)
      (he : Respects (step K π.rep) (step K σ.rep) e) :
    ∃ T : π.rep →L[ℂ] σ.rep,
      π.rep.Intertwines σ.rep T ∧
      ∀ v : fin K π.rep, T (π.rep.aVal v.val) = σ.rep.aVal (e v).val
  represent {K : Subgroup A} (hK : MaxCompact K) (π : HilbDual G)
      (l : π.rep.ASmooth →ₗ[ℂ] ℂ)
      (hcont : ∀ m : ℕ, 0 < m → Continuous (fun v : π.rep.aLevel m => l v.val))
      (hfin : (Submodule.span ℂ (Set.range fun k : K =>
        l.comp (π.rep.aρ (ofArch k.val)).toLinearMap)).FG)
      (hlev : ∀ᶠ k : FinGL n F in 𝓝 1, ∀ v, l (π.rep.aρ k.val v) = l v) :
    ∃ w ∈ fin K π.rep, ∀ v, l v = ⟪π.rep.aVal w, π.rep.aVal v⟫_ℂ

/-! ### Smoothing and testing -/

structure Entry (f : G → ℂ) : Prop extends Base f where
  split_inv : ∀ t g, f (split n F t * g) = f g

def pair {π : HilbRep G} (r : CuspRealization π) (f : G → ℂ) (v : π.ASmooth) : ℂ :=
  ∫ g, conj (f g) * r.form v g ∂autoMeasure n F

/-- `x` represents the would-be projection of `f` onto a cuspidal summand,
by testing against smooth vectors there. -/
def Represents {π : HilbRep G} (r : CuspRealization π) (f : G → ℂ) (x : π) : Prop :=
  ∀ v : π.ASmooth, pair r f v = ⟪x, π.aVal v⟫_ℂ

/-- Applying a smoothing operator to `f`. We also want to know its effect
on spectral tests whenever a given test is represented. -/
structure Smoothing (K : Subgroup A) (f : G → ℂ) where
  out : G → ℂ
  entry : Entry out
  kfinite : KFinite K out
  l2 : IsAutoL2 out
  ne : out ≠ 0
  op (π : UCusp F n) : π.rep → π.rep
  zero (π) : op π 0 = 0
  natural (π σ : UCusp F n) (T : π.rep →L[ℂ] σ.rep)
      (hT : π.rep.Intertwines σ.rep T) (x : π.rep) :
    T (op π x) = op σ (T x)
  represents (π : UCusp F n) (hc : π.Centered) (r : CuspRealization π.rep)
      (x : π.rep) (hx : Represents r f x) :
    Represents r out (op π x)

variable (n F) in
class HaveBridge : Prop where
  sub {f f' : G → ℂ} (hf : Entry f) (hf' : Entry f') : Entry (f - f')
  integrable (π : UCusp F n) (hc : π.Centered) (r : CuspRealization π.rep)
      {f : G → ℂ} (hf : Entry f) (v) :
    Integrable (fun g => conj (f g) * r.form v g) (autoMeasure n F)
  continuous (π : UCusp F n) (hc : π.Centered) (r : CuspRealization π.rep)
      {f : G → ℂ} (hf : Entry f) {m : ℕ} (hm : 0 < m) :
    Continuous (fun v : π.rep.aLevel m => pair r f v.val)
  pair_right (π : UCusp F n) (hc : π.Centered) (r : CuspRealization π.rep)
      {f : G → ℂ} (hf : Entry f) (g : G) (v) :
    pair r (right g f) v = pair r f (π.rep.aρ g⁻¹ v)
  pair_D (π : UCusp F n) (hc : π.Centered) (r : CuspRealization π.rep)
      {f : G → ℂ} (hf : Entry f) (hs : ArchSmooth f)
      (X : LieAlg A) (hd : Entry (D X f)) (v) :
    pair r (D X f) v = -pair r f (π.rep.adρ X v)
  smooth {K : Subgroup A} (hK : IsCompact (K : Set A))
      {f : G → ℂ} (hf : Entry f) (hne : f ≠ 0) :
    Nonempty (Smoothing K f)

end OAI.NumberTheory.Langlands.AEB
