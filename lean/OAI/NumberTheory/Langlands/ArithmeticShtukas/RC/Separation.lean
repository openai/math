module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSat
public import OAI.NumberTheory.Langlands.GenerationCutMap
public import OAI.NumberTheory.Langlands.TensorBattery
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Tactic.Linarith

/-!
# Exact separation after a battery

Pass from the geometric approximate dense separation in `OldSat` to
an exact, eventually-on-batteries version for every cut.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open BoxAc Filter

variable {N M : Ac.{0}} [Tensor N] [Tensor M] [Abel M] [Measured M]
  (m : TFun N M)

abbrev sheet : AF (cat N M) M := rect m.toAF (AF.id M)

variable [TensorMeasured M]

private def boost (D : M) : CutMap (sheet m) (sheet m) where
  wire := lift ((box N M).pre (AF.id N) (tRight D))
  amb := tRight D
  iso := extendIso
    { app := fun X Y => tAssoc (m X) Y D
      natural := fun f g => tAssoc_nat (m.map f) g (aid D) }
  scales := ⟨_, tRight_scales _⟩

private def zip (B D : M) : AI ((tRight B).seq (tRight D)) (tRight (B ⊗ₒ D)) :=
  ⟨fun X => tAssoc X B D, fun f => tAssoc_nat₁ f B D⟩

private def right {B C : M} (i : IsoA B C) : AI (tRight B) (tRight C) :=
  ⟨fun X => (IsoA.refl X).tensor i, fun f => by
    change (_ ⊗ₐ _) ≫ₐ (_ ⊗ₐ _) = (_ ⊗ₐ _) ≫ₐ (_ ⊗ₐ _)
    simp [← tMap_seq]⟩

variable {m} {X : N} {p : Sb (m X)}

private def Close (p : Sb (m X)) (B : M) (ε : ℝ) :=
  ∃ q : Sb (m X ⊗ₒ B), dist ((tRight B).sub p) q ≤ ε * len M B ∧
    (sheet m).Approximable (X := box N M X B) q

private theorem Close.tensor {B : M} {ε : ℝ} (h : Close p B ε) (D : M) :
    Close p (B ⊗ₒ D) ε := by
  obtain ⟨q,hq,qa⟩ := h
  rw [Sb.dist_eq] at hq
  refine ⟨_, ?_, (boost m D).approx qa⟩
  let i := zip B D
  have e : ((i.app (m X)).hom.push ((tRight D).sub ((tRight B).sub p))) =
      (tRight (B ⊗ₒ D)).sub p := by
    rw [← (tRight_scales B).exact.seq_sub]
    exact i.hom.push_sub p (i.app _).hom_epic
  change dist _ ((i.app (m X)).hom.push ((tRight D).sub q)) ≤ _
  rw [← e, Sb.dist_eq]
  refine le_trans ((len M).sbDist_push ..) ?_
  rw [(tRight_scales D).sbDist_mul, len_tObj, ← mul_assoc, mul_comm (ε*_)]
  exact mul_le_mul_of_nonneg_left hq ((len M).nonneg D)


omit [TensorMeasured M] in
private theorem Close.iso {B C : M} {ε : ℝ} (h : Close p B ε) (e : IsoA B C) :
    Close p C ε := by
  obtain ⟨q,hq,qa⟩ := h
  rw [Sb.dist_eq] at hq
  let i := right e
  have e' : (sheet m).map ((box N M).map (aid X) e.hom) = (i.app (m X)).hom := by
    change m.map (aid X) ⊗ₐ e.hom = aid (m X) ⊗ₐ e.hom
    rw [AF.map_aid]
  have push : (i.app (m X)).hom.push ((tRight B).sub p) = (tRight C).sub p :=
    i.hom.push_sub p (i.app _).hom_epic
  refine ⟨_, ?_, qa.push ((box N M).map (aid X) e.hom)⟩
  erw [e', ← (len M).iso e, ← push, Sb.dist_eq]
  exact ((len M).sbDist_push ..).trans hq

private theorem Close.fits {B C : M} {ε : ℝ} (h : Close p B ε) (k : FitsIn B C) :
    Close p C ε := by
  obtain ⟨D,⟨i⟩⟩ := k
  exact (h.tensor D).iso i

variable [Abel N] [Measured N] {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} [R.NeutralTensor]
  {c : Corner R m}

private theorem approx (s : OldSat c) (p : Sb (m X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : M, 0 < len M B ∧ Close p B ε := by
  obtain ⟨v,hv,-,k⟩ := s.dense p (ε/2) (half_pos hε)
  obtain ⟨B,q,hq,qa⟩ := k (ε/2) (half_pos hε)
  rw [← Sb.dist_eq] at hq
  have hb := pos_of_mul_pos_right (dist_nonneg.trans_lt hq) (half_pos hε).le
  refine ⟨B,hb,q, (dist_triangle _ ((tRight B).sub v) _).trans ?_,qa⟩
  have hpv : dist ((tRight B).sub p) ((tRight B).sub v) < ε/2 * len M B := by
    rw [Sb.dist_eq,(tRight_scales B).sbDist_mul,mul_comm]
    exact mul_lt_mul_of_pos_right hv hb
  simpa only [← add_mul, add_halves] using (add_lt_add hpv hq).le

/-- Enough battery packing for the separation trick. -/
structure Pack (M : Ac.{0}) [Tensor M] [Abel M] [Measured M] : Prop where
  factor {X : M} : 0 < len M X → ∃ B : M, len M B = 1 ∧ FitsIn X B
  inter : CountableInterFilter (batteryFilter (len M))

theorem OldSat.sep (s : OldSat c) (pack : Pack M) (p : Sb (m X)) :
    ∀ᶠ B in batteryFilter (len M),
      (sheet m).Approximable (X := box N M X B) ((tRight B).sub p) := by
  have := pack.inter
  obtain ⟨ε,-,hε,hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h : ∀ᶠ B in batteryFilter (len M), ∀ n, Close p B (ε n) := by
    refine eventually_countable_forall.mpr fun n => ?_
    obtain ⟨b,hb,q⟩ := approx s p (hε n)
    obtain ⟨d,hd,k⟩ := pack.factor hb
    exact (batteryFilter.fits hd).mono fun _ r => q.fits (k.trans r)
  filter_upwards [h, batteryFilter.mass (len M)] with B h hB
  apply ((sheet m).isClosed_approximable (box N M X B)).closure_subset
  erw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨q,hq,qa⟩ := h n
  rw [hB, mul_one] at hq
  exact ⟨q, qa, hq.trans_lt hn⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
