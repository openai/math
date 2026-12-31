module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Valley
public import OAI.NumberTheory.Langlands.BlochKato.Joint.Statement
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Bounding clipped differences by a finite-mass potential
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section MeasureTheory Topology Filter
open scoped ENNReal

namespace Clip

private abbrev pos (x : ℝ) := max x 0
private def clip (A x : ℝ) := pos x - pos (x-A)

private lemma range {A} (p : 0 ≤ A) (x) : clip A x ∈ Set.Icc 0 A := by
  unfold clip pos
  refine ⟨sub_nonneg.mpr (max_le_max ?_ le_rfl), ?_⟩
  · linarith only [p]
  · exact sub_le_iff_le_add.mpr (max_le (by linarith only [le_max_left (x-A) 0])
      (add_nonneg p (le_max_right _ _)))

private lemma mono {A} (p : 0 ≤ A) : Monotone (clip A) := by
  intro x y h
  rcases le_total A y with k|k
  · have : clip A y = A := by
      unfold clip pos
      rw [max_eq_left (p.trans k),max_eq_left (sub_nonneg.mpr k)]
      ring
    exact (range p _).2.trans_eq this.symm
  unfold clip pos
  rw [max_eq_right (sub_nonpos.mpr (h.trans k)), max_eq_right (sub_nonpos.mpr k)]
  gcongr

private lemma estimate {A C} (p : 0 ≤ A) (q : 0 < C) {a b c : ℝ} (ab : a ≤ b) (k : c ≤ a+C)
    (x y) :
    let W := |x| + |y| + (A+C)
    (clip A (x+b) - clip A (x+a)) * pos (y+c) ≤ clip A (x+b)*W - clip A (x+a)*W := by
  dsimp only
  rw [← sub_mul]
  rcases (mono p (show x + a ≤ x + b by gcongr)).eq_or_lt with e|h
  · simp [e]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h.le)
  have : x + a < A := by
    by_contra! d
    have z := h.trans_le (range p _).2
    unfold clip pos at z
    rw [max_eq_left (p.trans d),max_eq_left (sub_nonneg.mpr d)] at z
    linarith only [z]
  exact max_le (by linarith only [this,k,neg_le_abs x,le_abs_self y]) (by positivity)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X Y : Ω → ℝ}

private lemma make (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    {J : Width → ℝ} {i : Bool}
    (eq : ∀ a b, J (wp i a b) = ∫ t, pos (X t+a) * pos (Y t+b) ∂μ)
    {A C} (p : 0 ≤ A) (q : 0 < C) :
    ∃ v : Width → ℝ, Monotone v ∧ (∃ d, ∀ w, v w ≤ d) ∧
      ∀ a b c, a ≤ b → c ≤ a+C → jump (diff J i A) i a b c ≤ jump v i a b c := by
  let W t := |X t| + |Y t| + (A+C)
  have wt : MemLp W 2 μ := (hx.abs.add hy.abs).add (memLp_const _)
  have wp0 t : 0 ≤ W t := by unfold W; positivity
  have x a : MemLp (fun t => pos (X t+a)) 2 μ :=
    (hx.add (memLp_const _)).sup (memLp_const _)
  have y a : MemLp (fun t => pos (Y t+a)) 2 μ :=
    (hy.add (memLp_const _)).sup (memLp_const _)
  have ct a : MemLp (fun t => clip A (X t+a)) 2 μ :=
    (x a).sub (((hx.add (memLp_const _)).sub (memLp_const _)).sup (memLp_const _))
  have cost a : Integrable (fun t => clip A (X t+a) * W t) μ := (ct a).integrable_mul wt
  have amount a c : Integrable (fun t => clip A (X t+a) * pos (Y t+c)) μ :=
    (ct a).integrable_mul (y c)
  have fee a c : Integrable (fun t => pos (X t+a) * pos (Y t+c)) μ :=
    (x a).integrable_mul (y c)
  have paid a c : diff J i A (wp i a c) =
      ∫ t, clip A (X t+a) * pos (Y t+c) ∂μ := by
    rw [diff, show wp i a c - wp i A 0 = wp i (a-A) c from by
      ext j; cases i <;> cases j <;> simp [wp],eq,eq,← integral_sub (fee ..) (fee ..)]
    simp only [clip,sub_mul,add_sub_assoc]
  refine ⟨fun w => ∫ t, clip A (X t + w i) * W t ∂μ,?_,?_,?_⟩
  · intro a b h
    exact integral_mono (cost _) (cost _) (fun t =>
      mul_le_mul_of_nonneg_right (mono p (by gcongr; exact h i)) (wp0 t))
  · exact ⟨_, fun w => integral_mono (cost _) ((wt.integrable (by norm_num)).const_mul A)
      (fun t => mul_le_mul_of_nonneg_right (range p _).2 (wp0 t))⟩
  intro a b c ab ca
  simp only [jump,paid,show ∀ r, wp i r c i = r from fun _ => by cases i <;> rfl]
  rw [← integral_sub (amount ..) (amount ..), ← integral_sub (cost ..) (cost ..)]
  refine integral_mono ((amount ..).sub (amount ..)) ((cost ..).sub (cost ..)) (fun t => ?_)
  simp only [← sub_mul]
  simpa only [← sub_mul] using estimate p q ab ca (X t) (Y t)

lemma hooks {D : DivSys} {F : Fam D} {x y : F.Generic} {P : Joint.Page x y}
    {s} (h : P.JointBound s) : Hooks (fun w => (P.hilb w).toReal) (P.J s) where
  mono := h.monotone
  bounds := ⟨_,fun w => h.deficit w⟩
  clip i a c p q := by
    let X := s false
    let Y := s true
    let μ := X.pairLaw Y
    have hx : MemLp Prod.fst 2 μ := by
      rw [show μ = (X.pairGrid Y).law from (X.law_pairGrid Y).symm]
      exact (X.realizes_fst Y).memLp (h.slopes false).l2
    have hy : MemLp Prod.snd 2 μ := by
      rw [show μ = (X.pairGrid Y).law from (X.law_pairGrid Y).symm]
      exact (X.realizes_snd Y).memLp (h.slopes true).l2
    cases i
    · exact make hx hy (fun _ _ => rfl) p q
    · refine make hy hx (fun _ _ => ?_) p q
      unfold Joint.Page.J
      exact integral_congr_ae (.of_forall fun _ => mul_comm ..)

end Clip

end OAI.NumberTheory.Langlands.BlochKato.Sheets
