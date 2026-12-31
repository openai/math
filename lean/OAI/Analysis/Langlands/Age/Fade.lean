module

public import OAI.Analysis.Langlands.Age.Pitch
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Regular families of profiles
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age
open NumberTheory.Langlands.TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {ι : Type*}

/-- Bounded both in order and path variation. -/
structure Steady (f : ι → Age G) : Prop where
  bounded : ∃ a, ∀ i, |f i| ≤ a
  modulus : ∀ P, ∃ B, ∀ i, Modulus (f i).sig P B

theorem steady_const (a : Age G) : Steady (fun _ : ι => a) where
  bounded := ⟨_, fun _ => le_rfl⟩
  modulus P := by
    obtain ⟨B,-,h⟩ := a.regular.modulus P
    exact ⟨B, fun _ => h⟩

namespace Steady

open NumberTheory.Langlands

variable {f g : ι → Age G}

theorem envelope (h : Steady f) :
    ∃ C, 0 ≤ C ∧ ∀ i z, |(f i).sig z| ≤ C * Real.exp (-|z.1.toAdd|) := by
  obtain ⟨a,ha⟩ := h.bounded
  obtain ⟨C,nc,hc⟩ := a.regular.bound
  refine ⟨_,nc,fun i z => ?_⟩
  have l := sig_le_sig.mpr (ha i)
  rw [sig_abs] at l
  exact (l z).trans ((le_abs_self _).trans (hc z))

theorem peak (h : Steady f) : ∃ C, 0 ≤ C ∧ ∀ i z, |(f i).sig z| ≤ C := by
  obtain ⟨C,nc,hc⟩ := h.envelope
  exact ⟨_,nc,fun i z => (hc i z).trans
    (mul_le_of_le_one_right nc (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))⟩

theorem bounded_of_env {C : ℝ} (h : ∀ i z, |(f i).sig z| ≤ C * Real.exp (-|z.1.toAdd|)) :
    ∃ a, ∀ i, |f i| ≤ a := by
  refine ⟨C • barrier G, fun i => sig_le_sig.mp ?_⟩
  rw [sig_abs, sig_smul]
  intro z
  simpa only [Pi.smul_apply, smul_eq_mul, sig_barrier] using! h i z

theorem comp {κ : Type*} (h : Steady f) (p : κ → ι) : Steady (fun i => f (p i)) where
  bounded := h.bounded.imp fun _ ha _ => ha _
  modulus P := (h.modulus P).imp fun _ ha _ => ha _

theorem add (hf : Steady f) (hg : Steady g) : Steady (fun i => f i + g i) where
  bounded := by
    obtain ⟨a,ha⟩ := hf.bounded
    obtain ⟨b,hb⟩ := hg.bounded
    exact ⟨_,fun i => (abs_add_le ..).trans (add_le_add (ha i) (hb i))⟩
  modulus P := by
    obtain ⟨a,ha⟩ := hf.modulus P
    obtain ⟨b,hb⟩ := hg.modulus P
    exact ⟨a+b,fun i => by
      rw [sig_add]
      exact (ha i).add (hb i) (f i).regular.integrable (g i).regular.integrable⟩

theorem of_lipschitz (hf : Steady f) (φ : ι → ℝ → ℝ) {c : NNReal}
    (hφ : ∀ i, LipschitzWith c (φ i)) (h0 : ∀ i, φ i 0 = 0)
    (h : ∀ i z, (g i).sig z = φ i ((f i).sig z)) : Steady g where
  bounded := by
    obtain ⟨B,-,hb⟩ := hf.envelope
    refine bounded_of_env (C := c * B) fun i z => ?_
    rw [h, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb i z) c.coe_nonneg)
    simpa [Real.dist_eq, h0] using (hφ i).dist_le_mul ((f i).sig z) 0
  modulus P := by
    obtain ⟨B,hB⟩ := hf.modulus P
    refine ⟨_,fun i => (hB i).of_le (f i).regular.integrable c.coe_nonneg fun x y => ?_⟩
    rw [h, h, ← dist_eq_norm_sub, ← dist_eq_norm_sub]
    exact (hφ i).dist_le_mul _ _

theorem smul (hf : Steady f) {c : ι → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) :
    Steady (fun i => c i • f i) :=
  hf.of_lipschitz (fun i x => c i * x) (c := C.toNNReal)
    (fun i => (lipschitzWith_smul (c i)).weaken
      (show ‖c i‖ ≤ (C.toNNReal : ℝ) from (hc i).trans (Real.le_coe_toNNReal _)))
    (by simp) (by simp)

theorem neg (hf : Steady f) : Steady (fun i => -f i) := by
  simpa using hf.smul (c := fun _ => -1) (fun _ => le_rfl)

theorem sub (hf : Steady f) (hg : Steady g) : Steady (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pos (hf : Steady f) : Steady (fun i => f i ⊔ 0) :=
  hf.of_lipschitz (fun _ x => max x 0) (fun _ => LipschitzWith.id.max (LipschitzWith.const _))
    (by simp) (by simp)

theorem cut (hf : Steady f) (I : ι → Set ℝ) : Steady (fun i => (f i).cut (I i)) where
  bounded := hf.bounded.imp fun _ h i => (abs_cut_le _ _).trans (h i)
  modulus P := by
    obtain ⟨C,-,hc⟩ := hf.peak
    obtain ⟨B,hb⟩ := hf.modulus P
    exact ⟨_, fun i => modulus_cut _ _ (hb i) (hc i)⟩

theorem check (hf : Steady f) : Steady (fun i => (f i).check) where
  bounded := by
    obtain ⟨a,ha⟩ := hf.bounded
    exact ⟨a.check, fun i => by simpa using check_mono (ha i)⟩
  modulus P := (hf.modulus P).imp fun _ h i => by
    rw [show (f i).check.sig = fun z => (f i).sig z⁻¹ from funext (sig_check _)]
    exact (h i).inv (f i).regular.integrable


theorem left (hf : Steady f) {x : ι → TimeGroup G} {R : ℝ}
    (hx : ∀ i, |(x i).1.toAdd| ≤ R) : Steady (fun i => (f i).left (x i)) where
  bounded := by
    obtain ⟨C,nc,hc⟩ := hf.envelope
    refine bounded_of_env (C := C * Real.exp R) fun i z => ?_
    rw [sig_left, mul_assoc]
    refine (hc i _).trans (mul_le_mul_of_nonneg_left ?_ nc)
    refine (env_shift (-(x i).1.toAdd) z.1.toAdd).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
    rw [abs_neg]
    exact hx i
  modulus P := (hf.modulus P).imp fun _ h i => by
    rw [funext (sig_left _ _)]
    exact (h i).left (f i).regular.integrable _

theorem right (hf : Steady f) {x : ι → TimeGroup G} {R : ℝ}
    (hx : ∀ i, |(x i).1.toAdd| ≤ R) : Steady (fun i => (f i).right (x i)) := by
  have hx' (i) : |(x i)⁻¹.1.toAdd| ≤ R := by
    change |-(x i).1.toAdd| ≤ R
    simpa using hx i
  simpa [left_check] using (hf.check.left hx').check

end Steady

/-- Pointwise fading regular family. -/
structure Fades (f : ℕ → Age G) : Prop extends Steady f where
  ae : ∀ᵐ z ∂kappa G, Tendsto (fun i => f i z) atTop (𝓝 0)


variable {f : ℕ → Age G}

theorem fades_trunc (a : Age G) : Fades (fun n => a.trunc n - a) where
  toSteady := ((steady_const a).cut _).sub (steady_const a)
  ae := ae_of_all _ fun z => tendsto_const_nhds.congr' (by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop |z.1.toAdd|)] with n hn
    simp [trunc_apply, abs_le.mp hn])

theorem fades_line {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (a : Age G) :
    Fades (fun n => c n • a) := by
  obtain ⟨C,hC⟩ := hc.abs.bddAbove_range
  exact ⟨(steady_const a).smul (fun n => hC (mem_range_self n)),
    ae_of_all _ fun z => by simpa using hc.mul_const (a z)⟩

namespace Fades

theorem subseq (hf : Fades f) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Fades (fun n => f (p n)) :=
  ⟨hf.toSteady.comp p,hf.ae.mono fun _ h => h.comp hp⟩

theorem ae_sig (hf : Fades f) :
    ∀ᵐ z ∂kappa G, Tendsto (fun i => (f i).sig z) atTop (𝓝 0) :=
  hf.ae.mono fun z h => by simpa [sig_apply] using h.const_mul (rt z)

theorem neg (hf : Fades f) : Fades (fun i => -f i) :=
  ⟨hf.toSteady.neg,hf.ae.mono fun _ h => by simpa using h.neg⟩

theorem pos (hf : Fades f) : Fades (fun i => f i ⊔ 0) :=
  ⟨hf.toSteady.pos,hf.ae.mono fun _ h => by simpa using h.max (tendsto_const_nhds (x := 0))⟩

theorem cut (hf : Fades f) (I : ℕ → Set ℝ) : Fades (fun i => (f i).cut (I i)) where
  toSteady := hf.toSteady.cut I
  ae := hf.ae.mono fun z h => by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => abs_cut_le (f i) (I i) z)
      (tendsto_zero_iff_norm_tendsto_zero.mp h)

theorem tendsto_H (hf : Fades f) : Tendsto (fun i => H (|f i|)) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := hf.bounded
  simp only [H_def, abs_apply]
  rw [← integral_zero (G := ℝ) (μ := kappa G)]
  refine tendsto_integral_of_dominated_convergence a
    (fun i => (f i).integrable.abs.aestronglyMeasurable) a.integrable
    (fun i => ae_of_all _ fun z => ?_) (hf.ae.mono fun z h => by simpa using h.abs)
  rw [Real.norm_eq_abs, abs_abs]
  exact ha i z

theorem check (hf : Fades f) : Fades (fun i => (f i).check) where
  toSteady := hf.toSteady.check
  ae := ((Measure.measurePreserving_inv (kappa G)).quasiMeasurePreserving.ae hf.ae).mono
    fun z h => by simpa [check_apply] using h.const_mul (u z⁻¹)

theorem tendsto_V (hf : Fades f) : Tendsto (fun i => V (|f i|)) atTop (𝓝 0) := by
  simpa only [← check_abs, H_check] using hf.check.tendsto_H

theorem tendsto_sig (hf : Fades f) :
    Tendsto (fun i => ∫ z, |(f i).sig z| ∂kappa G) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := hf.bounded
  rw [← integral_zero (G := ℝ) (μ := kappa G)]
  refine tendsto_integral_of_dominated_convergence a.sig
    (fun i => (f i).regular.integrable.abs.aestronglyMeasurable) a.regular.integrable
    (fun i => ae_of_all _ fun z => ?_) (hf.ae_sig.mono fun z h => by simpa using h.abs)
  rw [Real.norm_eq_abs, abs_abs]
  have l := sig_le_sig.mpr (ha i)
  rw [sig_abs] at l
  exact l z

end Fades


theorem Steady.subseq_fades (hf : Steady f)
    (ht : Tendsto (fun i => H (|f i|)) atTop (𝓝 0)) :
    ∃ p, StrictMono p ∧ Fades (fun i => f (p i)) := by
  have tm : TendstoInMeasure (kappa G) (fun i => ⇑(f i)) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    simp only [sub_zero, eLpNorm_one_eq_lintegral_enorm (Age.integrable _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (Age.integrable _), Real.norm_eq_abs]
    simpa [H_def] using ENNReal.tendsto_ofReal ht
  obtain ⟨p,hp,h⟩ := tm.exists_seq_tendsto_ae
  exact ⟨p,hp,hf.comp p,h⟩

end OAI.Analysis.Langlands.Age
