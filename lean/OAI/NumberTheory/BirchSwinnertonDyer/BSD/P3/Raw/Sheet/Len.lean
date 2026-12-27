module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialPro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Quote


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ZeroObject

variable {C : P4.Context} (D : Sheet C)
variable {X Y Z : Book C} {S : ShortComplex (Book C)}

def nlen (X : Book C) : ℝ := flen X / D.volume

lemma nlen_mul (X : Book C) : D.nlen X * D.volume = flen X :=
  div_mul_cancel₀ _ D.volume_pos.ne'

lemma nlen_iso (e : X ≅ Y) : D.nlen X = D.nlen Y := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_iso e

lemma nlen_nonneg (X : Book C) : 0 ≤ D.nlen X := by
  exact div_nonneg (flen_nonneg X) D.volume_pos.le

lemma nlen_of_isZero (h : IsZero X) : D.nlen X = 0 := by
  simp [nlen, flen_of_isZero h]

lemma nlen_zero : D.nlen (0 : Book C) = 0 := by
  simp [nlen, flen_zero]

lemma nlen_eq_zero (h : FinLen X) : D.nlen X = 0 ↔ IsZero X := by
  simp [nlen, flen_eq_zero h, D.volume_pos.ne']

lemma nlen_shortExact (s : S.ShortExact) (h : FinLen S.X₁) (h' : FinLen S.X₃) :
    D.nlen S.X₂ = D.nlen S.X₁ + D.nlen S.X₃ := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_shortExact s h h'

lemma nlen_biprod (h : FinLen X) (h' : FinLen Y) :
    D.nlen (X ⊞ Y) = D.nlen X + D.nlen Y := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_biprod h h'

lemma nlen_kernel_image (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    D.nlen X = D.nlen (kernel f) + D.nlen (image f) := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_kernel_image f h h'

lemma nlen_image_cokernel (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    D.nlen Y = D.nlen (image f) + D.nlen (cokernel f) := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_image_cokernel f h h'

lemma nlen_add_cokernel (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    D.nlen X + D.nlen (cokernel f) = D.nlen (kernel f) + D.nlen Y := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_add_cokernel f h h'

lemma nlen_exact (s : S.Exact) (h₁ : FinLen S.X₁) (h₂ : FinLen S.X₂) (h₃ : FinLen S.X₃) :
    D.nlen S.X₂ = D.nlen (image S.f) + D.nlen (image S.g) := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_exact s h₁ h₂ h₃

lemma nlen_le_of_mono (f : X ⟶ Y) [Mono f] (h : FinLen X) (h' : FinLen Y) :
    D.nlen X ≤ D.nlen Y := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_le_of_mono f h h'

lemma nlen_le_of_epi (f : X ⟶ Y) [Epi f] (h : FinLen X) (h' : FinLen Y) :
    D.nlen Y ≤ D.nlen X := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_le_of_epi f h h'

lemma nlen_of_mono (f : X ⟶ Y) [Mono f] (h : FinLen X) (h' : FinLen Y) :
    D.nlen Y = D.nlen X + D.nlen (cokernel f) := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_of_mono f h h'

lemma nlen_of_epi (f : X ⟶ Y) [Epi f] (h : FinLen X) (h' : FinLen Y) :
    D.nlen X = D.nlen (kernel f) + D.nlen Y := by
  simpa only [nlen, ← add_div, div_le_div_iff_of_pos_right D.volume_pos,
    div_left_inj' D.volume_pos.ne'] using flen_of_epi f h h'

lemma nlen_exact_le (s : S.Exact) (h₁ : FinLen S.X₁) (h₂ : FinLen S.X₂) (h₃ : FinLen S.X₃) :
    D.nlen S.X₂ ≤ D.nlen S.X₁ + D.nlen S.X₃ := by
  rw [D.nlen_exact s h₁ h₂ h₃]
  exact add_le_add
    (D.nlen_le_of_epi (factorThruImage S.f) h₁ (h₁.image _ h₂))
    (D.nlen_le_of_mono (image.ι S.g) (h₂.image _ h₃) h₃)

lemma nlen_kernel_eq_zero (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    D.nlen (kernel f) = 0 ↔ Mono f :=
  (D.nlen_eq_zero (h.kernel f h')).trans
    ⟨Preadditive.mono_of_isZero_kernel f, fun _ => isZero_kernel_of_mono f⟩

lemma nlen_cokernel_eq_zero (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    D.nlen (cokernel f) = 0 ↔ Epi f :=
  (D.nlen_eq_zero (h.cokernel f h')).trans
    ⟨Preadditive.epi_of_isZero_cokernel f, fun _ => isZero_cokernel_of_epi f⟩

lemma nlen_cokernel_comp_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g]
    (hx : FinLen X) (hy : FinLen Y) (hz : FinLen Z) :
    D.nlen (cokernel (f ≫ g)) = D.nlen (cokernel f) + D.nlen (cokernel g) := by
  linarith only [D.nlen_add_cokernel (f ≫ g) hx hz, D.nlen_add_cokernel f hx hy,
    D.nlen_of_mono g hy hz, D.nlen_iso (kernelCompMono f g)]

lemma nlen_kernel_epi_comp (f : X ⟶ Y) [Epi f] (g : Y ⟶ Z)
    (hx : FinLen X) (hy : FinLen Y) (hz : FinLen Z) :
    D.nlen (kernel (f ≫ g)) = D.nlen (kernel f) + D.nlen (kernel g) := by
  linarith only [D.nlen_add_cokernel (f ≫ g) hx hz, D.nlen_add_cokernel g hy hz,
    D.nlen_of_epi f hx hy, D.nlen_iso (cokernelEpiComp f g)]

lemma admitsLen_PW (M : ModuleCat ℤ) : AdmitsLen (D.PW.obj M) :=
  admitsLen_const _

lemma finite_PW (M : ModuleCat ℤ) [Finite M] : FinLen (D.PW.obj M) :=
  (finLen_const _).mpr (D.finite_W _)

lemma nlen_PW (M : ModuleCat ℤ) [Finite M] :
    D.nlen (D.PW.obj M) = Real.log (Nat.card M) := by
  change flen (Pro.const.obj (D.W.obj M)) / _ = _
  rw [flen_const, D.flen_W, mul_div_cancel_left₀ _ D.volume_pos.ne']

lemma nlen_kernel_PW {M N : ModuleCat ℤ} [Finite M] (f : M ⟶ N) :
    D.nlen (kernel (D.PW.map f)) = Real.log (Nat.card f.hom.ker) := by
  rw [← D.nlen_iso (PreservesKernel.iso D.PW f),
    D.nlen_iso (D.PW.mapIso (ModuleCat.kernelIsoKer f))]
  let : Finite (ModuleCat.of ℤ f.hom.ker) := inferInstanceAs (Finite f.hom.ker)
  exact D.nlen_PW _

lemma nlen_cokernel_PW {M N : ModuleCat ℤ} [Finite N] (f : M ⟶ N) :
    D.nlen (cokernel (D.PW.map f)) = Real.log (Nat.card (N ⧸ f.hom.range)) := by
  rw [← D.nlen_iso (PreservesCokernel.iso D.PW f),
    D.nlen_iso (D.PW.mapIso (ModuleCat.cokernelIsoRangeQuotient f))]
  let : Finite (ModuleCat.of ℤ (N ⧸ f.hom.range)) :=
    Finite.of_surjective _ f.hom.range.mkQ_surjective
  exact D.nlen_PW _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
