module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.Conjugacy.Signs
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Class-preserving conjugacy (P2 recovery, P9 G-adjust)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Conjugacy

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

section
variable [IsGalois k Ω]

open FiniteGaloisIntermediateField

omit [IsGalois k Ω] in
private lemma agree (F : FiniteGaloisIntermediateField k Ω) (x y : Gal(Ω/k)) :
    x.restrictNormal F = y.restrictNormal F ↔ ∀ t : F, x t = y t := by
  constructor
  · intro h t
    rw [← AlgEquiv.restrictNormal_apply F.1, ← AlgEquiv.restrictNormal_apply F.1, h]
  · intro h
    ext t
    rw [AlgEquiv.restrictNormal_apply, AlgEquiv.restrictNormal_apply, h]

theorem glue {ι : Type*} (x y : ι → Gal(Ω/k))
    (h : ∀ F : FiniteGaloisIntermediateField k Ω, ∃ a, ∀ i,
      (y i).restrictNormal F = (a * x i * a⁻¹).restrictNormal F) :
    ∃ a, ∀ i, y i = a * x i * a⁻¹ := by
  let s (F : FiniteGaloisIntermediateField k Ω) :=
    {a | ∀ i, (y i).restrictNormal F = (a * x i * a⁻¹).restrictNormal F}
  have mono : Antitone s := by
    intro E F hEF a ha i
    rw [agree]
    exact fun t => (agree F ..).mp (ha i) ⟨t, hEF t.property⟩
  have closed F : IsClosed (s F) := by
    unfold s
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq continuous_const
      ((InfiniteGalois.restrictNormalHom_continuous F.1).comp
        ((continuous_id.mul continuous_const).mul continuous_id.inv))
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed s
    mono.directed_ge h (fun F => (closed F).isCompact) closed
  refine ⟨a, fun i => AlgEquiv.ext fun t => ?_⟩
  exact (agree ..).mp (Set.mem_iInter.mp ha (adjoin k {t}) i)
    ⟨t, subset_adjoin _ _ (Set.mem_singleton t)⟩

theorem isConj_global (x y : Gal(Ω/k))
    (h : ∀ F : FiniteGaloisIntermediateField k Ω,
      IsConj (x.restrictNormal F) (y.restrictNormal F)) :
    IsConj x y := by
  obtain ⟨a, ha⟩ := glue (fun _ : Unit => x) (fun _ => y) fun F => by
    obtain ⟨b, hb⟩ := isConj_iff.mp (h F)
    obtain ⟨a, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω b
    refine ⟨a, fun _ => ?_⟩
    change _ = AlgEquiv.restrictNormalHom F _
    rw [map_mul, map_mul, map_inv]
    exact hb.symm
  exact isConj_iff.mpr ⟨_, (ha ()).symm⟩

end

/-- Pointwise matching up to conjugacy or inverse conjugacy implies simultaneous
conjugacy. -/
theorem rigid_pm [NumberField k] [IsAlgClosure k Ω]
    {G : Type*} [Group G] (f g : G →* Gal(Ω/k))
    (hf : Function.Surjective f) (h : ∀ z, IsConj (f z) (g z) ∨ IsConj (f z)⁻¹ (g z)) :
    ∃ a, ∀ z, g z = a * f z * a⁻¹ := by
  apply glue
  intro F
  have := NumberField.of_module_finite k F
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  exact level_pm F f g hf h

/-- Pointwise conjugacy to a surjection onto the absolute Galois group of a number field
implies simultaneous conjugacy. No continuity, nor surjectivity of the second map, needed. -/
theorem rigid [NumberField k] [IsAlgClosure k Ω]
    {G : Type*} [Group G] (f g : G →* Gal(Ω/k))
    (hf : Function.Surjective f) (h : ∀ z, IsConj (f z) (g z)) :
    ∃ a, ∀ z, g z = a * f z * a⁻¹ :=
  rigid_pm f g hf fun z => Or.inl (h z)

end OAI.NumberTheory.Langlands.Conjugacy
