module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Ladder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.Surjective
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ShiftDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Saturation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open H SharedCat

variable {A : Arith}

private lemma right (J : A.C) {S : ShortComplex A.C} (h : S.ShortExact) :
    (S.map (tensorLeft J)).Exact ∧ Epi (S.map (tensorLeft J)).g :=
  ((tensorLeft J).preservesFiniteColimits_tfae.out 4 1 rfl rfl).mp
    (inferInstanceAs (PreservesFiniteColimits (tensorLeft J))) S h

namespace Pitched
variable {T : Tape A} [T.Base] {p : Profile} (h : T.Pitched p)
    (D : Beat) (ha : 0 < D.a)

include ha

lemma kills (X : A.C) [t : Torsion X] :
    IsZero (h.rhythm.J p.mu D ⊗ X) := by
  apply isZero_of_mass_deg (by rw [mass_tensor, t.mass_zero, mul_zero])
  rw [← zero_mul (deg X)]
  refine ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
    tendsto_id).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨B,f,_,_,eqn⟩ := h.small_surjection D ha hb
  refine (deg_le_of_epi (f ▷ X) (by rw [mass_tensor, mass_tensor,t.mass_zero]; ring)).trans ?_
  rw [deg_tensor, t.mass_zero, eqn, mul_zero, add_zero]
  exact le_rfl

lemma reduction (d : Depth A) (X : A.C) :
    IsZero (d.red (h.rhythm.J p.mu D ⊗ X)) :=
  (h.kills D ha (d.red X)).of_iso (d.redRight _ _)

lemma length_tensor (X : A.C) :
    deg (h.rhythm.J p.mu D ⊗ X) = p.energy * mass X := by
  let L := sat (⊥ : Cut X)
  have t : Torsion (L : A.C) :=
    mass_eq_zero.mp (by rw [(rational_bot X).mass_sat]; simp)
  have r := right (h.rhythm.J p.mu D) L.subSC_shortExact
  have mono := (ShortComplex.exact_iff_mono _ ((h.kills D ha L).eq_of_src _ _)).mp r.1
  have := r.2
  have : Bundle L.quot := (rational_bot X).saturated
  let e : (h.rhythm.J p.mu D ⊗ X) ≅ (h.rhythm.J p.mu D ⊗ L.quot) :=
    @asIso _ _ _ _ _ (isIso_of_mono_of_epi (L.subSC.map (tensorLeft (h.rhythm.J p.mu D))).g)
  rw [deg_iso e, deg_tensor_right, (h.torsion D).mass_zero, h.length D ha, mass_quot,
    t.mass_zero]
  ring

omit ha in
private lemma exact_of_deg {S : ShortComplex A.C} (e : S.Exact) (epi : Epi S.g)
    (t : Torsion S.X₁) (d : deg S.X₂ = deg S.X₁ + deg S.X₃) : S.ShortExact := by
  suffices hz : IsZero (Limits.kernel S.f) from
    { exact := e, epi_g := epi, mono_f := Preadditive.mono_of_kernel_zero
        (hz.eq_of_src _ _) }
  apply isZero_of_mass_deg (Torsion.mass_zero inferInstance)
  rw [deg_kernel, (ShortComplex.exact_iff_image_eq_kernel _).mp e, subdeg_kernelSubobject,
    deg_kernel, Subobject.image_eq_top_iff.mpr epi, subdeg_top, d]
  linarith

lemma flat : PreservesFiniteLimits (tensorLeft (h.rhythm.J p.mu D)) := by
  have := h.torsion D
  refine (((tensorLeft (h.rhythm.J p.mu D)).exact_tfae.out 1 4 rfl rfl).mp fun S s => ?_).1
  have r := right (h.rhythm.J p.mu D) s
  refine exact_of_deg r.1 r.2 (inferInstanceAs (Torsion (h.rhythm.J p.mu D ⊗ S.X₁))) ?_
  change deg (_ ⊗ _) = deg (_ ⊗ _) + deg (_ ⊗ _)
  rw [h.length_tensor D ha, h.length_tensor D ha, h.length_tensor D ha, mass_shortExact s, mul_add]

/-- Factor through the Serre quotient (torsion objects are those killed by
`η`). Exact in the ambient category and with torsion values, equivalently
exact corestricted to the torsion subcategory. -/
lemma factor :
    ∃ F : A.η.kernel.isoModSerre.Localization ⥤ A.C,
      A.η.kernel.isoModSerre.Q ⋙ F = tensorLeft (h.rhythm.J p.mu D) ∧
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      (∀ X, Torsion (F.obj X)) ∧ (0 < p.energy → F.Faithful) := by
  have := h.torsion D
  have := h.flat D ha
  have k := Serre.inverts_of_kills A.η.kernel (tensorLeft (h.rhythm.J p.mu D)) fun X e =>
    have : Torsion X := ⟨e⟩
    h.kills D ha X
  refine ⟨_, Localization.Construction.fac _ k, inferInstance, inferInstance,
    fun X => ?_, fun pos => ?_⟩
  · induction X using Serre.ind with
    | obj X => change Torsion (_ ⊗ X); infer_instance
  · apply Serre.lift_faithful
    intro X z
    have m : deg (h.rhythm.J p.mu D ⊗ X) = 0 := deg_of_isZero z
    rw [h.length_tensor D ha] at m
    exact (mass_eq_zero.mp ((mul_eq_zero.mp m).resolve_left pos.ne')).generic_zero

end Pitched
end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
