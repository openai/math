module

public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RealCusp
public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.FinMatch
import OAI.NumberTheory.Langlands.RootsBase

/-!
# The reciprocity statement of Paper 8

`Reciprocity F ι n` formalizes *Reciprocity* for GL(n); target n>0.
Also `UnitaryNormalization`, its variant with (π, w) pairs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open GlobalLanglandsGroup GaloisReciprocity _root_.NumberField Filter

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

namespace GlobalLanglandsGroup.RealCusp

/-- Local parameters of a real norm twist of a unitary cusp form. -/
def params (σ : RealCusp F n) : ParamFamily.Actual F where
  dim := n
  finite v := (σ.π.params.finite v).twist σ.exponent
  infinite v := (σ.π.params.infinite v).twist σ.exponent

/-- Buzzard–Gee L-algebraicity (integral exponents on restriction
to ℂˣ at every archimedean place; see `GaloisReciprocity.AlgebraicArch`). -/
def LAlg (σ : RealCusp F n) : Prop :=
  ∀ τ, ∀ a ∈ archWeightsOf σ.params.infinite τ, LIntegral a

end GlobalLanglandsGroup.RealCusp

namespace GaloisReciprocity

open Langlands

variable {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)}
variable (ι X)

/-- The raw Satake relation. Finite-place parameter read on W×SU₂
(at (geometric Frobenius, 1); for almost all places the parameter
is unramified). Chosen geometric Frobenii on both sides. -/
def Reciprocal (σ : RealCusp F n) : Prop :=
  ∀ᶠ v : FinPlace F in cofinite,
    (σ.params.finite v).rep.euler ((WeilDegree.frob _)⁻¹, 1)
      = (X.euler v.gFrob).map ι.toRingHom

variable [PeriodRings] [LocalWDData]

/-- Conclusions for matched pairs; weight, tempered normalization
(local unitarity), and clauses (i), (ii), (iii). -/
structure AllPlaces (σ : RealCusp F n) (w : ℤ) : Prop where
  weight : -X.arithWeight = (w : ℚ)
  exponent : σ.exponent = -(w : ℝ)/2
  temp_fin (v) : (σ.π.params.finite v).Unitary
  temp_inf (v) : (σ.π.params.infinite v).Unitary
  finite (v) : ((X.wd v).map ι.toRingHom).cl = (σ.params.finite v).wd
  angles (τ) : archWeightsOf σ.params.infinite (ι.toRingHom.comp τ) =
    (X.ht τ).map fun a => (w+2*a, -(w : ℂ)/2)
  signs (v : InfinitePlace F) : v.IsReal →
    ι (X.char (v.loc.galMap (AbsGal.archConj v.Comp))) =
      Complex.I ^ w * (σ.params.infinite v).char (LocalWeil.j v.Comp)

/-- Irreducible geometric of dimension n. -/
def IrredGeom (n : ℕ) (X : FRep (QpBar p) (AbsGal F)) : Prop :=
  X.Simple ∧ X.Geometric ∧ X.dim = n

variable (F)

/-- Reciprocity (unnormalized formulation). A relational bijection
with uniqueness up to isomorphism. Also asserts that any match to
an irreducible geometric X is L-algebraic. -/
structure Reciprocity (n : ℕ) : Prop where
  forward {X : FRep (QpBar p) (AbsGal F)} : IrredGeom n X →
    ∃! σ : RealCusp F n, Reciprocal ι X σ
  all_places {X : FRep (QpBar p) (AbsGal F)} {σ : RealCusp F n} :
    IrredGeom n X → Reciprocal ι X σ → σ.LAlg ∧ ∃ w, AllPlaces ι X σ w
  backward {σ : RealCusp F n} : σ.LAlg →
    ∃ X, IrredGeom n X ∧ Reciprocal ι X σ
  unique {X Y : FRep (QpBar p) (AbsGal F)} {σ : RealCusp F n} :
    IrredGeom n X → IrredGeom n Y → Reciprocal ι X σ → Reciprocal ι Y σ → X.Iso Y

variable {F ι X}

omit [PeriodRings] [LocalWDData] in
lemma reciprocal_iso (h : X.Iso Y) (σ : RealCusp F n) :
    Reciprocal ι X σ ↔ Reciprocal ι Y σ := by
  simp_rw [Reciprocal, h.euler]

/-- From (π, w) to σ = π |det|^(-w/2). -/
def raw (D : UCusp F n × ℤ) : RealCusp F n :=
  ⟨D.1, -(D.2 : ℝ)/2⟩

omit [PeriodRings] [LocalWDData] in
lemma raw_injective : Function.Injective (raw (F := F) (n := n)) := by
  rintro ⟨π, w⟩ ⟨ρ, t⟩
  simp [raw]

variable (F ι)

/-- Reciprocity (unitary normalization variant). -/
structure UnitaryNormalization (n : ℕ) : Prop where
  forward {X : FRep (QpBar p) (AbsGal F)} : IrredGeom n X →
    ∃! D : UCusp F n × ℤ, Reciprocal ι X (raw D)
  all_places {X : FRep (QpBar p) (AbsGal F)} {D : UCusp F n × ℤ} :
    IrredGeom n X → Reciprocal ι X (raw D) → (raw D).LAlg ∧ AllPlaces ι X (raw D) D.2
  backward {D : UCusp F n × ℤ} : (raw D).LAlg →
    ∃ X, IrredGeom n X ∧ Reciprocal ι X (raw D)
  unique {X Y : FRep (QpBar p) (AbsGal F)} {D : UCusp F n × ℤ} :
    IrredGeom n X → IrredGeom n Y → Reciprocal ι X (raw D) → Reciprocal ι Y (raw D) → X.Iso Y

variable {F ι}

theorem Reciprocity.unitaryNormalization (h : Reciprocity F ι n) :
    UnitaryNormalization F ι n where
  forward hx := by
    obtain ⟨⟨π, r⟩, hm, hu⟩ := h.forward hx
    obtain ⟨-, w, hw⟩ := h.all_places hx hm
    have : r = -(w : ℝ)/2 := hw.exponent
    subst r
    exact ⟨(π, w), hm, fun _ hm' => raw_injective (hu _ hm')⟩
  all_places {X D} hx hm := by
    obtain ⟨ha, w, hw⟩ := h.all_places hx hm
    have : D.2 = w := by simpa [raw] using hw.exponent
    subst w
    exact ⟨ha, hw⟩
  backward := h.backward
  unique := h.unique

end GaloisReciprocity
end OAI.NumberTheory.Langlands
