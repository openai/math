module

public import OAI.NumberTheory.Langlands.FiniteRS.CrossCore
import OAI.NumberTheory.Langlands.FiniteRS.CrossBounds
import OAI.NumberTheory.Langlands.FiniteRS.PrimalSeries
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.SmRep.Pull
import OAI.NumberTheory.Langlands.BZ.WhOperations
import OAI.NumberTheory.Langlands.BZ.Tilde
import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-! # Convergence of crossing integral -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open RepresentationTheory.Langlands
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology TensorProduct Matrix.Norms.Elementwise

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b n : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {σ : SmRep (MGL b K)}

omit [IsUltrametricDist K] in
lemma det_flip (g : MGL a K) : detNorm (flip g) = (detNorm g)⁻¹ := by
  rw [flip, map_mul, detNorm_of_mem_maxK long_mem_maxK, one_mul]
  change uvol (det (contragredient g)) = (uvol (det g))⁻¹
  rw [det_contragredient]
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, inv_mul_cancel, map_one]

omit [IsUltrametricDist K] [LocalFld K] in
lemma row_small (g : MGL a K) (h : ‖g.val‖ ≤ 1) : ‖lastRow g‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  cases a with
  | zero => exact fun i => Fin.elim0 i
  | succ a =>
    intro i
    rw [lastRow_apply]
    exact g.val.norm_entry_le_entrywise_sup_norm.trans h

omit [LocalFld K] in
lemma flip_small (g : MGL a K) (h : ‖g⁻¹.val‖ ≤ 1) : ‖(flip g).val‖ ≤ 1 := by
  rw [flip, Units.val_mul]
  refine (ultra_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_)
  · exact (Matrix.norm_le_iff zero_le_one).mpr (norm_le_one_of_mem_maxK long_mem_maxK)
  · exact (Matrix.norm_le_iff zero_le_one).mpr fun i j =>
      (Matrix.norm_le_iff zero_le_one).mp h j i

lemma pull_normPow (z : ℂ) {L : wh ψ (π.detTwist (LocalChar.normPow K z))} (v : π) :
    ∃ W ∈ Whittaker ψ π, ∀ g, ‖whFn L v g‖ = ‖W g‖ * detNorm g ^ z.re := by
  let S : wh ψ π := ⟨L.val, (wh_detTwist ψ π (LocalChar.normPow K z)) ▸ L.prop⟩
  refine ⟨_, whFn_mem S v, fun g => ?_⟩
  change ‖whFn (whTwist S (LocalChar.normPow K z)) v g‖ = _
  rw [whFn_whTwist, normPow_det, norm_mul, norm_nu]

def Decay (ψ : AddCharacter K) (π : SmRep (MGL a K)) (r : ℝ) : Prop :=
  ∀ (L : wh ψ π) (v : π), ∃ C, 0 ≤ C ∧
    ∀ g, ‖g⁻¹.val‖ ≤ 1 → ‖whFn L v g‖ ≤ C * detNorm g ^ r

def Mild (ψ : AddCharacter K) (σ : SmRep (MGL b K)) : Prop :=
  ∀ (S : wh ψ σ) (v : σ), ∃ C, 0 ≤ C ∧
    ∀ g, ‖g.val‖ ≤ 1 → ‖whFn S v g‖ ≤ C

lemma mild_neg [Analysis] (h : Generic ψ σ) :
    ∀ᶠ s in leftHalf, Mild ψ (negative σ s) := by
  obtain ⟨β,hβ⟩ := exists_growth h.irred b
  filter_upwards [eventually_left (1-2*β)] with s hs
  intro L v
  obtain ⟨W,hw,E⟩ := pull_normPow _ (L := L) v
  have gt : β < (-((s-1)/2)).re := by simp; linarith
  obtain ⟨C,hC⟩ := hβ.bound h.char hw gt 1
  refine ⟨max 0 C, le_max_left .., fun g hg => ?_⟩
  rw [E]
  exact (hC g (row_small g hg)).trans (le_max_right ..)

lemma decay_pos [Analysis] (h : Generic ψ π) (r : ℝ) :
    ∀ᶠ s in leftHalf, Decay ψ (positive π s) r := by
  have ir : (π.pull GK.theta).Irred := h.irred.pull contragredient.surjective
  obtain ⟨β,hβ⟩ := exists_growth ir a
  filter_upwards [eventually_left (2*(r-β)+1)] with s hs
  intro L v
  obtain ⟨W,hw,E⟩ := pull_normPow _ (L := L) v
  have gt : β < r-((s-1)/2).re := by simp; linarith
  obtain ⟨C,hC⟩ := hβ.bound (inv_ne_one.mpr h.char) (tilde_mem_pull hw) gt 1
  refine ⟨max 0 C, le_max_left .., fun g hg => ?_⟩
  specialize hC (flip g) (row_small _ (flip_small _ hg))
  have p := detNorm_pos g
  change ‖W (flip (flip g))‖ * _ ≤ _ at hC
  rw [flip_flip, det_flip, Real.inv_rpow p.le, Real.rpow_sub p, inv_div, ← mul_div_assoc] at hC
  rw [E, ← div_le_iff₀ (by positivity : 0 < detNorm g ^ r)]
  exact hC.trans (le_max_right ..)

omit [IsUltrametricDist K] in
lemma tensor_bound {r : ℝ} (hπ : Decay ψ π r) (hσ : Mild ψ σ) (L : wh ψ π) (S : wh ψ σ)
    (v : σ.V ⊗[ℂ] π.V) :
    ∃ C, 0 ≤ C ∧ ∀ A B, ‖A⁻¹.val‖ ≤ 1 → ‖B.val‖ ≤ 1 →
      ‖tensorEval S.val L.val ((σ.outer π).ρ (B,A) v)‖ ≤ C * detNorm A ^ r := by
  induction v with
  | add v w hv hw =>
    obtain ⟨C,hC,e⟩ := hv
    obtain ⟨D,hD,f⟩ := hw
    refine ⟨C+D, add_nonneg hC hD, fun A B hA hB => ?_⟩
    rw [map_add, map_add, add_mul]
    exact (norm_add_le ..).trans (add_le_add (e A B hA hB) (f A B hA hB))
  | tmul w v =>
    obtain ⟨C,hC,e⟩ := hπ L v
    obtain ⟨D,hD,f⟩ := hσ S w
    refine ⟨D*C, mul_nonneg hD hC, fun A B hA hB => ?_⟩
    change ‖tensorEval S.val L.val (TensorProduct.map (σ.ρ B) (π.ρ A) _)‖ ≤ _
    rw [TensorProduct.map_tmul, tensorEval_tmul, norm_mul, mul_assoc]
    exact mul_le_mul (f B hB) (e A hA) (norm_nonneg _) hD

omit [IsUltrametricDist K] in
lemma delta_small {A : MGL a K} {B : MGL b K}
    (ha : 1 ≤ detNorm A) (he : detNorm B * detNorm A = 1) :
    ‖(deltaHalf (B,A) : ℂ)‖ ≤ 1 := by
  have hb : detNorm B ≤ 1 :=
    (le_mul_of_one_le_right (detNorm_pos _).le ha).trans_eq he
  rw [deltaHalf_nu, norm_mul, norm_nu, norm_nu]
  simp only [Complex.div_ofNat_re, Complex.natCast_re, Complex.neg_re]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (detNorm_pos A).le _) (Real.rpow_le_one (detNorm_pos B).le hb (by positivity))).trans (Real.rpow_le_one_of_one_le_of_nonpos ha
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num)))

lemma upper_lc (h : a+b=n) (f : prodAt h π σ) :
    IsLocallyConstant (fun g => prodEval h π σ g f) := by
  refine (IsLocallyConstant.iff_eventually_eq ..).mpr fun g => ?_
  have ht : Tendsto (fun k => g⁻¹ * k) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (show Continuous (fun k => g⁻¹ * k) from
      continuous_const.mul continuous_id).tendsto g
  filter_upwards [ht.eventually (prodEval_smooth h π σ f)] with k hk
  simpa using hk g

lemma ev_bound (h : a+b=n) {r : ℝ} (hr : r ≤ 0) (hπ : Decay ψ π r) (hσ : Mild ψ σ)
    (L : wh ψ π) (S : wh ψ σ) (f : lowerProdAt h π σ) :
    ∃ D, ∀ Y, ‖ev h π σ L.val S.val (rad₂ a b h Y) f‖ ≤ D * max 1 ‖Y‖ ^ r := by
  choose C hC bd using tensor_bound hπ hσ L S
  let F := fun k : maxK n K => prodEval (rev h) σ π k.val f
  have cont : Continuous (C ∘ F) := by
    have lc : IsLocallyConstant F := (upper_lc (rev h) f).comp_continuous continuous_subtype_val
    exact (lc.comp C).continuous
  obtain ⟨D,hD⟩ := (isCompact_range cont).bddAbove
  refine ⟨D, fun Y => ?_⟩
  obtain ⟨A,B,Z,k,e,de,hA,hB,hy⟩ := cross_bounds h (rev h) Y
  have y1 : 1 ≤ max 1 ‖Y‖ := le_max_left ..
  have ya : max 1 ‖Y‖ ≤ detNorm A :=
    (le_self_pow₀ y1 (absDegree_pos K).ne').trans hy
  have leD : C (F k) ≤ D := hD (Set.mem_range_self k)
  rw [ev_eq, lowerEval_eq, tensorEval_comm, e, mul_assoc,
    prodEval_unipotent _ _ _ (rad₂_mem_unipotent ..), prodEval_block, map_smul, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (delta_small (y1.trans ya) de)).trans
    ((bd (F k) A B hA hB).trans ?_)
  exact mul_le_mul leD (Real.rpow_le_rpow_of_nonpos (by positivity) ya hr)
    (Real.rpow_nonneg (detNorm_pos _).le _) ((hC _).trans leD)

public lemma crossing_converges [MeasurableSpace K] [BorelSpace K] [Analysis]
    (h : a+b=n) (hπ : Generic ψ π) (hσ : Generic ψ σ) :
    ∀ᶠ s in leftHalf, Converges h ψ (positive π s) (negative σ s) := by
  let : ProperSpace (Matrix (Fin a) (Fin b) K) :=
    inferInstanceAs (ProperSpace (Fin a → Fin b → K))
  let E := Matrix (Fin a) (Fin b) K
  obtain ⟨r,hr,hi⟩ := @integrable_power K _ E _ _ _ _ (inferInstanceAs (BorelSpace E))
    (rect ψ) (inferInstanceAs ((rect (a:=a) (b:=b) ψ).IsAddHaarMeasure))
  filter_upwards [decay_pos hπ r, mild_neg hσ] with s hp hs
  intro L S f g
  obtain ⟨D,hD⟩ := ev_bound h hr hp hs L S
    ((lowerProdAt h _ _).ρ (swap₂ b a (rev h)*g) f)
  refine (hi.const_mul D).mono' ?_ (Eventually.of_forall fun Y => ?_)
  · exact (((lc_lower h f).comp_continuous
      (((continuous_rad₂ h).mul continuous_const).mul continuous_const)).comp
      (tensorEval L.val S.val)).continuous.aestronglyMeasurable
  · simpa only [cross, ev_ρ, ← mul_assoc] using hD Y
end OAI.NumberTheory.Langlands.FiniteRS
