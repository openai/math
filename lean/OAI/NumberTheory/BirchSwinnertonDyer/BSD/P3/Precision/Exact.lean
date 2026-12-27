module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# Exactness at exponential precision

The conditions for monomorphisms/epimorphisms here are quantitative, as
they apply even to sequences of spaces varying with precision.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal NNReal Topology

namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {i : Index} {X Y Z : ℕ → Ban 𝕜 P}
variable {f : ∀ n, X n ⟶ Y n}

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

/-- Subgroup in star corresponding to a subgroup of As. -/
def carrier (S : Subobject (asObj i X)) : Subobject (starObj i X) :=
  ofGrade (zone i X (-1)) (zone i X 0) S

theorem carrier_le_carrier {S T : Subobject (asObj i X)} :
    carrier S ≤ carrier T ↔ S ≤ T :=
  ofGrade_le_ofGrade_iff ..

theorem carrier_injective : Function.Injective (carrier (i := i) (X := X)) :=
  fun _ _ h => le_antisymm (carrier_le_carrier.mp h.le) (carrier_le_carrier.mp h.ge)

theorem carrier_top : carrier (⊤ : Subobject (asObj i X)) = zone i X 0 := by
  rw [carrier, ofGrade_top, sup_eq_right.mpr (tiny_le ..)]

theorem carrier_le (S : Subobject (asObj i X)) : carrier S ≤ zone i X 0 := by
  rw [← carrier_top, carrier_le_carrier]; exact le_top

variable [P.Saturated]

theorem carrier_push (hf : IsGood f) (S : Subobject (asObj i X)) :
    carrier (S.push (asMap i hf)) = zone i Y (-1) ⊔ (carrier S).push (starHom i f) := by
  have e := proj_quotMap (starHom i f) (hf.push_le i (-1))
  rw [← kernel_proj (zone i Y (-1)), ← pull_push, carrier, ofGrade]
  congr 1
  rw [asMap, ← push_comp, gradeMap_gradeι, push_comp, carrier, ofGrade]
  rw [← push_comp (starHom i f), ← e, push_comp, push_pull_of_epi]

theorem carrier_image (hf : IsGood f) :
    carrier (imageSubobject (asMap i hf)) = zone i Y (-1) ⊔ (zone i X 0).push (starHom i f) := by
  rw [← push_top, carrier_push, carrier_top]

theorem carrier_kernel (hf : IsGood f) :
    carrier (kernelSubobject (asMap i hf)) = zone i X 0 ⊓ (zone i Y (-1)).pull (starHom i f) := by
  conv_lhs =>
    rw [← inf_eq_right.mpr (carrier_le _), ← image_arrow (zone i X 0)]
  rw [← push_pull, carrier, ofGrade, ← pull_comp, ← gradeπ_gradeι, pull_comp, pull_push_of_mono,
    asMap, kernel_gradeMap_pull, push_pull, image_arrow]

/-- Uniform estimate for injections. -/
def IsStrictMono (f : ∀ n, X n ⟶ Y n) : Prop :=
  ∃ C : ℝ, ∀ n r, 0 < r →
    ((Y n).ball r).preimage (f n).hom ≤ (X n).ball (C*r)

/-- Uniform estimate for surjections. -/
def IsStrictEpi (f : ∀ n, X n ⟶ Y n) : Prop :=
  ∃ C : ℝ, ∀ n r, 0 < r →
    (Y n).ball r ≤ ((X n).ball (C*r)).image (f n).hom

private theorem scale_le (a b c : ℝ) :
    c * Real.exp (a+b) ≤ Real.exp (a+(b+c)) := by
  rw [← add_assoc, Real.exp_add _ c, mul_comm c]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp c]) (Real.exp_pos _).le

variable (i)

theorem IsStrictMono.pull_zone (h : IsStrictMono f) (hf : IsGood f) (r : ℝ) :
    (zone i Y r).pull (starHom i f) = zone i X r := by
  apply le_antisymm _ (push_le_iff_le_pull.mp (hf.push_le i r))
  obtain ⟨C,hC⟩ := h
  rw [← part_le_iff, part_pull, zone_part, Part.preimage_iSup]
  refine iSup_le fun s => le_trans ?_ (star_le_zone i X r (s.property.add (SublinearAt.const C)))
  rw [starHom, ← Part.star_preimage]
  exact Part.star_mono fun n =>
    (hC n _ (Real.exp_pos _)).trans ((X n).gauge.ball_mono (scale_le ..))

theorem IsStrictEpi.push_zone (h : IsStrictEpi f) (hf : IsGood f) (r : ℝ) :
    (zone i X r).push (starHom i f) = zone i Y r := by
  apply le_antisymm (hf.push_le i r)
  obtain ⟨C,hC⟩ := h
  rw [← part_le_iff, part_push, zone_part]
  refine iSup_le fun s => le_trans ?_ (Part.image_mono _
    (star_le_zone i X r (s.property.add (SublinearAt.const C))))
  rw [starHom, ← Part.star_image]
  exact Part.star_mono fun n =>
    (hC n _ (Real.exp_pos _)).trans (Part.image_mono _ ((X n).gauge.ball_mono (scale_le ..)))

theorem mono_asMap (hf : IsGood f) (h : IsStrictMono f) :
    Mono (asMap i hf) := by
  rw [asMap, mono_gradeMap_iff, h.pull_zone i hf]
  exact _root_.inf_le_right

theorem epi_asMap (hf : IsGood f) (h : IsStrictEpi f) :
    Epi (asMap i hf) := by
  rw [asMap, epi_gradeMap_iff, h.push_zone i hf]
  exact le_sup_right

variable {g : ∀ n, Y n ⟶ Z n}

theorem exact_asMap (hf : IsGood f) (hg : IsGood g) (mf : IsStrictMono f) (eg : IsStrictEpi g)
    (h : ∀ n, imageSubobject (f n).hom = kernelSubobject (g n).hom) :
    imageSubobject (asMap i hf) = kernelSubobject (asMap i hg) := by
  have h' : imageSubobject (starHom i f) = kernelSubobject (starHom i g) := by
    apply part_injective
    rw [part_image, part_kernel, starHom, starHom, ← Part.star_top, ← Part.star_bot,
      ← Part.star_image, ← Part.star_preimage]
    congr 1
    funext n
    rw [← part_image, h, part_kernel]
  apply carrier_injective
  rw [carrier_image, carrier_kernel, ← mf.pull_zone i hf, ← eg.push_zone i hg,
    push_pull, h', pull_push, ← inf_sup_assoc_of_le _ (tiny_le i Y), sup_comm, inf_comm]

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
