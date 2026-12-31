module

public import OAI.AlgebraicGeometry.Langlands.Stability.Clean
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.AlgebraicGeometry.Langlands.Stability.Lang
import OAI.AlgebraicGeometry.Langlands.Stability.Spectral

/-! A dense finitely generated subfield Cartesian over its pth powers controls wild steps. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable (p : ℕ)

/-- The base of an extension is the pth power field. -/
structure Powers (E D : Type) [Field E] [Field D] [Algebra E D] : Prop where
  power : ∀ x : D, ∃ b, algebraMap E D b = x ^ p
  root : ∀ b : E, ∃ x : D, algebraMap E D b = x ^ p

/-- Test on the pth power subextension, insensitive to the model for the latter. -/
def FTest (K D : Type) [NormedField K] [NormedField D] [NormedAlgebra K D] : Prop :=
  ∀ (E : Type) [NormedField E] [IsUltrametricDist E] [NormedAlgebra K E]
    [NormedAlgebra E D] [IsScalarTower K E D] [FiniteDimensional E D],
    Powers p E D → Cartesian E D

variable {p} [Fact p.Prime]

variable {K D : Type} [NormedField K] [NormedField D]

private lemma Powers.cartier {E : Type} [NormedField E] [NormedAlgebra E D] [CharP D p]
    (hp : Powers p E D) (hc : Cartesian E D) :
    ∃ φ : D →+ D, (∀ a b, φ (a ^ p * b) = a * φ b) ∧ φ 1 = 1 ∧
      ∀ z, ‖φ z‖ ^ p ≤ ‖z‖ := by
  obtain ⟨f, fo, fn⟩ := hc
  choose φ hφ using fun z ↦ hp.root (f z)
  have inj {y z : D} : y ^ p = z ^ p → y = z := fun h ↦ frobenius_inj D p h
  have add (y z) : φ (y + z) = φ y + φ z := by
    apply inj
    rw [add_pow_char, ← hφ, ← hφ, ← hφ, map_add, map_add]
  have zero : φ 0 = 0 := by simpa using (add 0 0).symm
  refine ⟨⟨⟨φ, zero⟩, add⟩, fun a b ↦ ?_, ?_, fun z ↦ ?_⟩
  · change φ _ = a * φ _
    obtain ⟨c, he⟩ := hp.power a
    apply inj
    rw [mul_pow, ← hφ, ← hφ, ← he, ← map_mul, ← Algebra.smul_def, map_smul, smul_eq_mul]
  · apply inj
    simpa [fo] using (hφ 1).symm
  · change ‖φ z‖ ^ p ≤ _
    rw [← norm_pow, ← hφ, norm_algebraMap']
    exact fn z

variable [IsAlgClosed K] [NormedAlgebra K D] [Algebra.EssFiniteType K D]

omit [Algebra.EssFiniteType K D] in
private lemma exists_powers [CharP D p] :
    ∃ E : IntermediateField K D, Powers p E D := by
  have hd (c : K) : algebraMap K D c ∈ (frobenius D p).fieldRange := by
    obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Fact.out : p.Prime).pos
    exact ⟨algebraMap K D a, (map_pow _ _ _).symm⟩
  let E : IntermediateField K D :=
    { (frobenius D p).fieldRange with algebraMap_mem' := hd }
  refine ⟨E, ⟨fun x ↦ ⟨⟨x ^ p, x, rfl⟩, rfl⟩, fun b ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := b.2
  exact ⟨x, hx.symm⟩

omit [IsAlgClosed K] in
private lemma finite_powers (E : IntermediateField K D) (hp : Powers p E D) :
    FiniteDimensional E D := by
  have := Algebra.EssFiniteType.of_comp K E D
  have : Algebra.IsAlgebraic E D := by
    refine ⟨fun x ↦ IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_⟩
    obtain ⟨b, he⟩ := hp.power x
    rw [← he]
    exact isAlgebraic_algebraMap b
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable [CharP K p]

lemma FTest.reduces [IsUltrametricDist D] (ht : FTest p K D) (t : D) : Reduces p t := by
  have := charP_of_injective_algebraMap (algebraMap K D).injective p
  obtain ⟨E, hp⟩ := exists_powers (K := K) (D := D) (p := p)
  let := nalgTop E
  have := finite_powers E hp
  obtain ⟨φ, hφ, ho, hn⟩ := hp.cartier (ht E hp)
  have hi (x) : φ (x ^ p) = x := by simpa [ho] using hφ x 1
  have clean {s} (hs : φ s = 0) : Clean p s := by
    intro x
    simpa [map_sub, hs, hi] using hn (x ^ p - s)
  obtain ⟨y, hy⟩ := cartier_lang K hφ (φ t)
  exact ⟨⟨φ t, clean (by rw [map_sub, hi, sub_self])⟩,
    y, clean (by rw [map_sub, map_sub, hi, hy, sub_self])⟩

lemma dense_reduces {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra K F]
    {B : IntermediateField K F} (hd : Dense (B : Set F)) (hf : B.FG) (ht : FTest p K B) :
    Dense {t : F | Reduces p t} := by
  have ef := essFiniteType_iff.mpr hf
  let := nalgTop B
  have dr : DenseRange (algebraMap B F) := by
    simpa [DenseRange, show (algebraMap B F : B → F) = Subtype.val from rfl]
  exact hd.mono (fun t hm ↦ (@FTest.reduces p _ K B _ _ _ _ ef _ _ ht ⟨t, hm⟩).dense dr)

end OAI.AlgebraicGeometry.Langlands.Stability
