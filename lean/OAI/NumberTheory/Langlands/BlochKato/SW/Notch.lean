module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Spin
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Tuning a projection

A nontrivial compact connected image has some eigenvalue -1.
Proof via the maximum of the operator norm of the detuning and
stability by squaring; no Lie theory. The same spectral step gives
a projection notch for a point of maximal detuning.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def wobble (F : Matrix ι ι ℂ) := ‖detune F‖

omit [Nonempty ι] in
@[fun_prop] lemma continuous_wobble : Continuous (wobble (ι:=ι)) := by
  unfold wobble detune; fun_prop

private structure Qual {A : Type} [CStarAlgebra A] (D : A) (P : A → Prop) : Prop where
  self : P D
  const (s : ℝ) : P (s • 1)
  add {a b} : P a → P b → P (a + b)
  mul {a b} : P a → P b → P (a*b)

private lemma peakBlend {A : Type} [CStarAlgebra A] {D : A} {P : A → Prop} (q : Qual D P) (h : IsSelfAdjoint D)
    (t : spectrum ℝ D) (s : Finset (spectrum ℝ D)) :
    ∃ f : C(spectrum ℝ D, ℝ), P (cfcHom h f) ∧ f t = 1 ∧
      ∀ y ∈ s, y ≠ t → f y = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, by simpa using q.const 1, rfl, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨f,b,ht,hf⟩ := ih
    by_cases e : x = t
    · exact ⟨f,b,ht,fun y hy n => hf y ((Finset.mem_insert.mp hy).resolve_left
        (fun hyx => n (hyx.trans e))) n⟩
    let I := (ContinuousMap.id ℝ).restrict (spectrum ℝ D)
    refine ⟨f * (((t.val-x.val)⁻¹ • 1) * (I + (-x.val) • 1)),?_,?_,?_⟩
    · simp only [map_mul,map_add,map_smul,map_one,I,cfcHom_id]
      exact q.mul b (q.mul (q.const _) (q.add q.self (q.const _)))
    · simp [I, ht, ← sub_eq_add_neg,show t.val-x.val ≠ 0 from
        sub_ne_zero.mpr fun d => e (Subtype.ext d.symm)]
    · intro y hy n
      rcases Finset.mem_insert.mp hy with rfl|ys
      · simp [I]
      · simp [hf y ys n]

private lemma peak {A : Type} [CStarAlgebra A] {D : A} {P : A → Prop} (q : Qual D P) (h : IsSelfAdjoint D)
    [Finite (spectrum ℝ D)] (t : spectrum ℝ D) :
    ∃ X ≠ 0, (IsSelfAdjoint X ∧ X*X = X) ∧ D*X=t.val • X ∧ P X := by
  let := Fintype.ofFinite (spectrum ℝ D)
  obtain ⟨f,b,ft,hf⟩ := peakBlend q h t Finset.univ
  refine ⟨_,?_,⟨?_,?_⟩,?_,b⟩
  · intro e
    have : f = 0 := cfcHom_injective h (by rw [e,map_zero])
    simp [this] at ft
  · exact cfcHom_predicate h f
  · rw [← map_mul]
    congr 1
    ext y
    by_cases y = t
    · subst y; simp [ft]
    · simp [hf y (Finset.mem_univ _) ‹_›]
  · have : ((ContinuousMap.id ℝ).restrict _ * f) = t.val • f := by
      ext y
      by_cases y = t
      · subst y; rfl
      · simp [hf y (Finset.mem_univ _) ‹_›]
    simpa only [map_mul,cfcHom_id,map_smul] using congrArg (cfcHom h) this


open scoped MatrixOrder in
lemma notch (F : Matrix ι ι ℂ) :
    ∃ X ≠ 0, TunedTo F X (wobble F) := by
  let : CStarAlgebra (Matrix ι ι ℂ) := ⟨⟩
  let D := detune F
  have d : 0 ≤ D := star_mul_self_nonneg (1-F)
  let t : spectrum ℝ D := ⟨wobble F, CStarAlgebra.norm_mem_spectrum_of_nonneg D d⟩
  have q : Qual D (Blend D) := ⟨.self, Blend.const, Blend.add, Blend.mul⟩
  obtain ⟨X,ne,⟨a,i⟩,e,b⟩ := peak q (.of_nonneg d) t
  exact ⟨X,ne,⟨a,i⟩,e,b⟩

lemma Spin.wobble_sq {F : Matrix ι ι ℂ} (h : Spin F) :
    wobble F * (4 - wobble F) ≤ wobble (F*F) := by
  obtain ⟨X,hx,b⟩ := notch F
  have d : detune (F*F) * X = (wobble F * (4 - wobble F)) • X := by
    rw [h.detune_sq,mul_assoc,b.tuned,mul_smul_comm,
      show crowd F = (4 : ℝ) • 1 - detune F from eq_sub_of_add_eq'
        h.add, sub_mul,smul_mul_assoc,one_mul,b.tuned,← sub_smul,smul_smul]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  apply le_trans _ (norm_mul_le (detune (F*F)) X)
  rw [d,norm_smul,Real.norm_eq_abs]
  gcongr
  exact le_abs_self _

lemma wobble_top {s : Set (Matrix ι ι ℂ)} (hc : IsCompact s)
    (h : IsPreconnected s) (one : 1 ∈ s)
    (sqr : ∀ F ∈ s, F*F ∈ s) (spin : ∀ F ∈ s, Spin F)
    (ne : ∃ F ∈ s, F ≠ 1) : ∃ F ∈ s, 4 ≤ wobble F := by
  obtain ⟨U,hu,m⟩ := hc.exists_isMaxOn ⟨_,one⟩ continuous_wobble.continuousOn
  obtain ⟨F,hf,ne⟩ := ne
  have p : 0 < wobble U := by
    have : 0 < ‖1-F‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ne))
    exact ((mul_pos this this).trans_le (CStarRing.norm_mul_self_le _)).trans_le (m hf)
  have three : 3 ≤ wobble U := by
    nlinarith [(spin U hu).wobble_sq.trans (m (sqr U hu))]
  obtain ⟨G,hg,ge⟩ := h.intermediate_value one hu continuous_wobble.continuousOn
    (show (2:ℝ) ∈ Set.Icc _ _ from ⟨by simp [wobble, detune], by linarith⟩)
  refine ⟨_,sqr G hg,le_trans ?_ (spin G hg).wobble_sq⟩
  rw [ge]; norm_num

end OAI.NumberTheory.Langlands.BlochKato.SW
