module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitRing.BasicAlgebra
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spectrum

/-!
# Basic profile calculus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace DigitCutData

open ArithmeticGeometry.Langlands

open DigitRing
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (S : DigitCutData p E A)
local notation "R" => DigitRing p A
local notation "P" => S.digitCuts

lemma depth_le_digitProfile (k : ℕ) (x : R) {q : E} {c : Cell E} (h : q ∈ c) :
    depth k ((P).proj c x) ≤ S.digitProfile k x q :=
  le_iSup₂_of_le c h le_rfl

lemma lt_digitProfile_iff {k : ℕ} {x : R} {q : E} {b : ℝ≥0∞} :
    b < S.digitProfile k x q ↔ ∃ c : Cell E, q ∈ c ∧ b < depth k ((P).proj c x) := by
  simp only [digitProfile, lt_iSup_iff, exists_prop]

lemma lowerSemicontinuous_digitProfile (k : ℕ) (x : R) :
    LowerSemicontinuous (S.digitProfile k x) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro b
  rw [isOpen_iff_forall_mem_open]
  intro q h
  obtain ⟨c,hc,hb⟩ := (S.lt_digitProfile_iff).mp h
  exact ⟨c, fun _ he => hb.trans_le (S.depth_le_digitProfile _ _ he), c.isOpen, hc⟩

@[fun_prop]
lemma measurable_digitProfile (k : ℕ) (x : R) :
    Measurable (S.digitProfile k x) :=
  (S.lowerSemicontinuous_digitProfile k x).measurable

section Ghost

variable [S.CutsLaws]

lemma theta_proj (c : Cell E) (x : R) :
    theta ((P).proj c x) = (S.cuts).proj c (theta x) := by
  have : c.dilate ((p : ℝ)^(0 : ℤ)) = c := by ext; simp
  simpa only [this, ghost_zero] using S.ghost_proj c 0 x

variable [DigitRing.Laws p A]

lemma digitProj_smul (c : Cell E) (r : AinfC p) (x : R) :
    (P).proj c (r • x) = r • (P).proj c x := by
  apply ghost_ext
  intro i
  simp only [ghost_proj, Algebra.smul_def, map_mul, ghost_algebraMap]
  rw [← Algebra.smul_def, S.proj_smul, Algebra.smul_def]

def digitProjLinear (c : Cell E) : R →ₗ[AinfC p] R :=
  { (P).proj c with map_smul' := S.digitProj_smul c }

lemma digitProj_phi_zpow (c : Cell E) (i : ℤ) (x : R) :
    (P).proj (c.dilate ((p : ℝ)^i)) ((phi ^ i) x) =
      (phi ^ i) ((P).proj c x) := by
  apply ghost_ext
  intro j
  rw [ghost_proj, ghost_phi_zpow, ghost_phi_zpow, ghost_proj]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  congr 2
  ext
  simp only [Cell.mem_dilate, zpow_add₀ hp, mul_inv_rev, mul_smul]

lemma depth_le_digitProj (k : ℕ) (c : Cell E) (x : R) :
    depth k x ≤ depth k ((P).proj c x) :=
  depth_map_le _ (S.digitProjLinear c) _

lemma depth_digitProj_mono (k : ℕ) {c d : Cell E} (h : c ≤ d) (x : R) :
    depth k ((P).proj d x) ≤ depth k ((P).proj c x) := by
  simpa only [CellCuts.proj_proj, inf_eq_left.mpr h] using
    S.depth_le_digitProj k c ((P).proj d x)

lemma digitProfile_le_proj (k : ℕ) (c : Cell E) (x : R) (q : E) :
    S.digitProfile k x q ≤ S.digitProfile k ((P).proj c x) q := by
  refine iSup₂_le fun d hd => le_iSup₂_of_le d hd ?_
  rw [CellCuts.proj_comm _ d c]
  exact S.depth_le_digitProj ..

end Ghost

lemma proj_digitProfile_le (k : ℕ) {c : Cell E} {q : E} (hq : q ∈ c) (x : R) :
    S.digitProfile k ((P).proj c x) q ≤ S.digitProfile k x q := by
  refine iSup₂_le fun d hd => ?_
  rw [CellCuts.proj_proj]
  exact S.depth_le_digitProfile _ _ ⟨hd,hq⟩

lemma depth_le_digitProfile_self (k : ℕ) (x : R) (q : E) :
    depth k x ≤ S.digitProfile k x q := by
  simpa only [CellCuts.proj_top] using S.depth_le_digitProfile k x (Cell.mem_top q)

variable [DigitRing.Laws p A]

@[simp] lemma digitProfile_zero (k : ℕ) (q : E) : S.digitProfile k (0 : R) q = ∞ :=
  top_unique <| (depth_zero k).symm.le.trans (S.depth_le_digitProfile_self ..)

@[simp] lemma digitProfile_zero_left (x : R) (q : E) : S.digitProfile 0 x q = ∞ :=
  top_unique <| (depth_zero_left x).symm.le.trans (S.depth_le_digitProfile_self ..)

lemma digitProfile_anti {k l : ℕ} (h : k ≤ l) (x : R) (q : E) :
    S.digitProfile l x q ≤ S.digitProfile k x q :=
  iSup₂_le fun c hc => le_iSup₂_of_le c hc (depth_anti h _)

@[simp] lemma digitProfile_neg (k : ℕ) (x : R) (q : E) :
    S.digitProfile k (-x) q = S.digitProfile k x q := by
  unfold digitProfile
  refine iSup_congr fun c => iSup_congr fun hc => ?_
  rw [map_neg, DigitRing.depth_neg]

lemma digitProfile_p_mul (k : ℕ) (x : R) (q : E) :
    S.digitProfile (k+1) ((p : R)*x) q = S.digitProfile k x q := by
  unfold digitProfile
  refine iSup_congr fun c => iSup_congr fun hc => ?_
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, depth_p_mul]

lemma digitProfile_congr (k : ℕ) {x y : R} (q : E)
    (h : (p : R)^k ∣ x-y) :
    S.digitProfile k x q = S.digitProfile k y q := by
  obtain ⟨z,hz⟩ := h
  refine iSup_congr fun c => iSup_congr fun hc => depth_congr k ?_
  rw [← map_sub, hz, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  exact dvd_mul_right ..

lemma digitProfile_top_of_proj_zero (k : ℕ) {x : R} {c : Cell E} {q : E}
    (hx : (P).proj c x = 0) (hq : q ∈ c) :
    S.digitProfile k x q = ∞ := by
  apply top_unique
  exact le_trans (by rw [hx, depth_zero]) (S.depth_le_digitProfile k x hq)

lemma digitProfile_scalar (k : ℕ) [S.CutsLaws] (r : AinfC p) {q : E}
    (h : q ≠ 0) :
    S.digitProfile k (algebraMap _ (DigitRing p A) r) q = ∞ := by
  have hp : 0 < ⟪q,q⟫ := real_inner_self_pos.mpr h
  let c := Cell.halfCell (-q) (-⟪q,q⟫/2) (by linarith)
  have hc : ¬c.IsCentral := by
    rw [Cell.IsCentral, Cell.mem_halfCell, inner_zero_right]
    linarith
  apply S.digitProfile_top_of_proj_zero (c := c)
  · rw [Algebra.algebraMap_eq_smul_one, S.digitProj_smul, CellCuts.proj_one _ hc, smul_zero]
  · rw [Cell.mem_halfCell, inner_neg_left]
    linarith

variable [S.CutsLaws]

lemma digitProfile_add (k : ℕ) (x y : R) (q : E) :
    min (S.digitProfile k x q) (S.digitProfile k y q) ≤
      S.digitProfile k (x+y) q := by
  by_contra! h
  obtain ⟨c,hc,hx⟩ := (S.lt_digitProfile_iff).mp (lt_min_iff.mp h).1
  obtain ⟨d,hd,hy⟩ := (S.lt_digitProfile_iff).mp (lt_min_iff.mp h).2
  refine (S.depth_le_digitProfile k (x+y) (Cell.mem_inf.mpr ⟨hc,hd⟩)).not_gt ?_
  rw [map_add]
  exact (lt_min
    (hx.trans_le (S.depth_digitProj_mono k inf_le_left _))
    (hy.trans_le (S.depth_digitProj_mono k inf_le_right _))).trans_le (depth_add ..)

lemma digitProfile_sub (k : ℕ) (x y : R) (q : E) :
    min (S.digitProfile k x q) (S.digitProfile k y q) ≤
      S.digitProfile k (x-y) q := by
  rw [sub_eq_add_neg]
  simpa only [digitProfile_neg] using S.digitProfile_add k x (-y) q

lemma le_digitProfile_sum (k : ℕ) {ι : Type*} {s : Finset ι} {x : ι → R}
    {q : E} {b : ℝ≥0∞}
    (h : ∀ i ∈ s, b ≤ S.digitProfile k (x i) q) :
    b ≤ S.digitProfile k (∑ i ∈ s, x i) q :=
  s.sum_induction x (fun z => b ≤ S.digitProfile k z q)
    (fun _ _ hx hy => (le_min hx hy).trans (S.digitProfile_add ..)) (by simp) h

lemma digitProfile_smul (k : ℕ) (r : AinfC p) (x : R) (q : E) :
    S.digitProfile k x q ≤ S.digitProfile k (r • x) q := by
  refine iSup₂_le fun c hc => le_iSup₂_of_le c hc ?_
  rw [S.digitProj_smul, Algebra.smul_def]
  exact depth_mono_dvd k (dvd_mul_left ..)

lemma digitProfile_proj (k : ℕ) {q : E} {c : Cell E} (hq : q ∈ c) (x : R) :
    S.digitProfile k ((P).proj c x) q = S.digitProfile k x q :=
  le_antisymm (S.proj_digitProfile_le k hq x) (S.digitProfile_le_proj ..)

lemma digitProfile_phi_zpow (k : ℕ) (i : ℤ) (x : R) (q : E) :
    S.digitProfile k ((phi ^ i) x) (((p : ℝ)^i) • q) =
      ENNReal.ofReal ((p : ℝ)^i) * S.digitProfile k x q := by
  have hp : ((p : ℝ)^i) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  apply le_antisymm
  · refine iSup₂_le fun c hc => ?_
    let d := c.dilate (((p : ℝ)^i)⁻¹)
    have hd : q ∈ d := by simpa only [d, Cell.mem_dilate, inv_inv]
    have eq : d.dilate ((p : ℝ)^i) = c := by
      ext
      simp only [d, Cell.mem_dilate, inv_inv, smul_inv_smul₀ hp]
    rw [← eq, S.digitProj_phi_zpow, depth_phi_zpow]
    exact mul_le_mul_right (S.depth_le_digitProfile k x hd) _
  · rw [digitProfile, ENNReal.mul_iSup]
    refine iSup_le fun c => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hc => ?_
    rw [← depth_phi_zpow, ← S.digitProj_phi_zpow]
    apply S.depth_le_digitProfile
    rwa [Cell.mem_dilate, inv_smul_smul₀ hp]

lemma digitProfile_bracket (k : ℕ) (r : ℚ) (x : R) (q : E) :
    S.digitProfile k (boxBracket p r • x) q =
      ENNReal.ofReal (r * Real.log p) + S.digitProfile k x q := by
  let ι := {c : Cell E // q ∈ c}
  let : Nonempty ι := ⟨⊤, Cell.mem_top q⟩
  have aux (y : R) :
      S.digitProfile k y q = ⨆ c : ι, depth k ((P).proj c.val y) := by
    unfold ι
    rw [iSup_subtype]
    rfl
  rw [aux, aux, ENNReal.add_iSup]
  exact iSup_congr fun _ => by rw [S.digitProj_smul, depth_bracket]

end DigitCutData
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
