module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LatForm
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCForm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import Mathlib.Data.Nat.GCD.BigOperators


@[expose] public noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol
open Probe Probe.RAb SharedCat

section Abelian
variable {A : Type*} [Category* A] [Abelian A] {X Y Z : A}

/-- Reduction exactness with snake boundary. -/
lemma reduction_snake {i : X ⟶ Y} {π : Y ⟶ Z} (h : IsSES i π) (m : ℕ)
    (tf : Mono (m • 𝟙 Y)) :
    ∃ δ : kernel (m • 𝟙 Z) ⟶ Adic.Red m X, Mono δ ∧ ExactPair δ (Adic.Red.map m i) := by
  obtain ⟨δ,-,-,ein,eout,-⟩ := ses_snake h h
    (show (m • 𝟙 X) ≫ i = i ≫ (m • 𝟙 Y) by simp)
    (show (m • 𝟙 Y) ≫ π = π ≫ (m • 𝟙 Z) by simp)
  refine ⟨δ,ein.mono_iff.mpr ?_,eout⟩
  exact (isZero_kernel_of_mono _).eq_of_src _ _

/-- `X[m]` sits inside `ker f`, thus agrees with `(ker f)[m]`. -/
lemma torsion_kernel_iso (f : X ⟶ Y) (m : ℕ) (tf : Mono (m • 𝟙 Y)) :
    Nonempty (kernel (m • 𝟙 (kernel f)) ≅ kernel (m • 𝟙 X)) := by
  let a := m • 𝟙 X
  let b := m • 𝟙 (kernel f)
  have w : b ≫ kernel.ι f = kernel.ι f ≫ a := by simp [a,b]
  have k : kernel.ι a ≫ f = 0 := by
    rw [← cancel_mono (m • 𝟙 Y), Category.assoc,
      show f ≫ (m • 𝟙 Y) = a ≫ f by simp [a], kernel.condition_assoc, zero_comp, zero_comp]
  have k' : kernel.lift _ _ k ≫ b = 0 := by
    rw [← cancel_mono (kernel.ι f), Category.assoc, w, kernel.lift_ι_assoc, kernel.condition, zero_comp]
  refine ⟨⟨kernel.map _ _ _ _ w, kernel.lift _ _ k', ?_, ?_⟩⟩
  · rw [← cancel_mono (kernel.ι b ≫ kernel.ι f)]
    simp [a,b]
  · rw [← cancel_mono (kernel.ι a)]
    simp [a,b]

variable [LengthInf A]

/-- Length of `X[m]`, as a real number (intended when `X` has finite length). -/
def torsLen (X : A) (m : ℕ) : ℝ :=
  (elen (kernel (m • 𝟙 X))).toReal

lemma torsLen_nonneg (X : A) (m : ℕ) : 0 ≤ torsLen X m := ENNReal.toReal_nonneg

lemma torsLen_bound {X : A} (hX : elen X ≠ ∞) (m : ℕ) : torsLen X m ≤ (elen X).toReal :=
  ENNReal.toReal_mono hX (elen_le_of_mono (kernel.ι _))

end Abelian

namespace Lat

variable {P : Probe.{u}} [P.Saturated] {X Y : Lat P}

namespace Hom

/-- Torsion-term object in the reduction length formula:
the kernel of the cokernel form. -/
def backlash (f : X ⟶ Y) (hf : f.Integral) : P.RAb :=
  kernel (cokernel (f.form hf)).hom

lemma backlash_finite (f : X ⟶ Y) (hf : f.Integral) : elen (f.backlash hf) ≠ ∞ :=
  (cokernel (f.form hf)).isForm.ker

variable {f : X ⟶ Y} (hf : f.Integral) (I : Image f)

lemma disc_fac :
    I.proj.disc (I.integral_proj.mpr hf) ≫ I.incl.disc I.integral_incl = f.disc hf := by
  rw [← comp_disc]
  simp only [I.fac]

lemma ses_disc : IsSES (I.incl.disc I.integral_incl)
    (Form.srcMap (cokernel.π (f.form hf))) := by
  refine ⟨(exactPair_epi_comp_iff (I.proj.disc (I.integral_proj.mpr hf))).mp ?_,
    inferInstance, inferInstanceAs (Epi ((Form.srcFunctor P).map _))⟩
  rw [disc_fac]
  exact (ExactPair.cokernel (f.form hf)).map (Form.srcFunctor P)

/-- Snake lemma at the reduction of the image lattice. -/
lemma boundary (m : ℕ) (hm : 0 < m) :
    ∃ δ : kernel (m • 𝟙 (f.backlash hf)) ⟶ Adic.Red m I.lat.disc, Mono δ ∧
      ExactPair δ (Adic.Red.map m (I.incl.disc I.integral_incl)) := by
  have := (cokernel (f.form hf)).isForm.tgt.isIso_nat m hm
  obtain ⟨e⟩ := torsion_kernel_iso (cokernel (f.form hf)).hom m (by infer_instance)
  obtain ⟨a,ma,ea⟩ := reduction_snake (ses_disc hf I) m (Y.isLatticeMap.mono_nat m hm)
  exact ⟨e.hom ≫ a,inferInstance,(exactPair_epi_comp_iff _).mpr ea⟩

theorem reduction_length (f : X ⟶ Y) (hf : f.Integral) (m : ℕ) (hm : 0 < m) :
    (erk (Adic.Red.map m (f.disc hf))).toReal =
      f.rank * Real.log m - torsLen (f.backlash hf) m := by
  let I := f.image
  obtain ⟨δ,mo,ex⟩ := boundary hf I m hm
  have h : erk δ + erk (Adic.Red.map m (f.disc hf)) = elen (Adic.Red m I.lat.disc) := by
    rw [← disc_fac hf I, Adic.Red.map_comp, erk_epi_comp]
    exact erk_add_erk ex.exact
  rw [erk_of_mono δ, elen_red _ m hm, I.dim_lat] at h
  obtain ⟨a,b⟩ := ENNReal.add_ne_top.mp (h ▸ ENNReal.ofReal_ne_top)
  rw [eq_sub_iff_add_eq, add_comm, torsLen, ← ENNReal.toReal_add a b, h,
    ENNReal.toReal_ofReal (mul_nonneg f.rank_nonneg (Real.log_nonneg (by exact_mod_cast hm)))]

lemma erk_red_split (r : Y.disc ⟶ I.lat.disc)
    (hr : I.incl.disc I.integral_incl ≫ r = 𝟙 _) (m : ℕ) (hm : 0 < m) :
    erk (Adic.Red.map m (f.disc hf)) = ENNReal.ofReal (f.rank * Real.log m) := by
  have : Mono (Adic.Red.map m (I.incl.disc I.integral_incl)) :=
    mono_of_mono_fac (show _ ≫ Adic.Red.map m r = 𝟙 _ by
      rw [← Adic.Red.map_comp, hr, Adic.Red.map_id])
  rw [← disc_fac hf I, Adic.Red.map_comp, erk_epi_comp, erk_of_mono,
    elen_red _ m hm, I.dim_lat]

end Hom
end Lat

/-! ## Summable variation -/

section
variable {A : Type*} [Category* A] [Abelian A] {X : A}

private def killed (X : A) (m : ℕ) := kernelSubobject (m • 𝟙 X)

private lemma le_killed (S : Subobject X) (m : ℕ) :
    S ≤ killed X m ↔ m • S.arrow = 0 := by
  rw [killed, Subobject.le_kernel_iff, Preadditive.comp_nsmul, Category.comp_id]

private lemma killed_one (X : A) : killed X 1 = ⊥ := by
  rw [killed, Subobject.kernel_eq_bot_iff, one_smul]
  infer_instance

private lemma killed_mono {m n : ℕ} (h : m ∣ n) : killed X m ≤ killed X n := by
  obtain ⟨k,rfl⟩ := h
  rw [le_killed, mul_comm, mul_smul, (le_killed ..).mp le_rfl, smul_zero]

private lemma killed_inf (X : A) {m n : ℕ} (h : m.Coprime n) :
    killed X m ⊓ killed X n = ⊥ := by
  rw [← le_bot_iff, ← killed_one X, le_killed]
  obtain ⟨a,b,e⟩ := h.isCoprime
  rw [← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_one, ← e, add_smul, mul_smul, mul_smul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
    (le_killed ..).mp inf_le_left, (le_killed ..).mp inf_le_right, smul_zero, smul_zero, add_zero]

variable [LengthInf A]

private lemma torsLen_eq (X : A) (m : ℕ) :
    torsLen X m = (esize (killed X m)).toReal := by
  rw [killed, esize_kernelSubobject]; rfl

lemma torsLen_one (X : A) : torsLen X 1 = 0 := by simp [torsLen_eq, killed_one]

variable (hX : elen X ≠ ∞)
include hX

private lemma finite (S : Subobject X) : esize S ≠ ∞ :=
  ne_top_of_le_ne_top hX (elen_le_of_mono S.arrow)

lemma torsLen_mono {m n : ℕ} (h : m ∣ n) : torsLen X m ≤ torsLen X n := by
  rw [torsLen_eq, torsLen_eq]
  exact ENNReal.toReal_mono (finite hX _) (esize_mono (killed_mono h))

private lemma superadd {m n : ℕ} (h : m.Coprime n) :
    torsLen X m + torsLen X n ≤ torsLen X (m*n) := by
  rw [torsLen_eq, torsLen_eq, torsLen_eq, ← ENNReal.toReal_add (finite hX _) (finite hX _),
    ← esize_inf_add_esize_sup, killed_inf X h, esize_bot, zero_add]
  exact ENNReal.toReal_mono (finite hX _) (esize_mono (sup_le
    (killed_mono (dvd_mul_right ..)) (killed_mono (dvd_mul_left ..))))

lemma sum_torsLen_le (s : Finset Nat.Primes) (n : ℕ) :
    ∑ p ∈ s, torsLen X (p.val ^ n) ≤ (elen X).toReal := by
  apply le_trans _ (torsLen_bound hX (∏ p ∈ s, p.val ^ n))
  induction s using Finset.induction with
  | empty => simp [torsLen_one]
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    apply ((add_le_add le_rfl ih).trans (superadd hX ?_))
    rw [Nat.coprime_prod_right_iff]
    exact fun q hq ↦ Nat.Coprime.pow _ _ ((Nat.coprime_primes p.2 q.2).mpr
      (fun e => hp (Subtype.ext e ▸ hq)))

lemma torsLen_variation (s : Finset Nat.Primes) (n : ℕ) :
    ∑ p ∈ s, ∑ i ∈ Finset.range n, |torsLen X (p.val^(i+1)) - torsLen X (p.val^i)| ≤
      (elen X).toReal := by
  apply le_trans _ (sum_torsLen_le hX s n)
  apply Finset.sum_le_sum
  intro p _
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (torsLen_mono hX (pow_dvd_pow _ (Nat.le_succ _))))]
  rw [Finset.sum_range_sub (fun i => torsLen X (p.val ^ i)) n, pow_zero, torsLen_one, sub_zero]

end

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
