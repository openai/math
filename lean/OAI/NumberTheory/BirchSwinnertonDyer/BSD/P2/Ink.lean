module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MarkerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-! # Ink the deck

Normalized Gaussian readings, or clip+round+center (`ink`).
Compatibility with recodings and cylinders.
See MarkerTail.lean for clipping errors. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.P2

variable {A : Arith.{u}}

open scoped Score SimpleScore

namespace Score

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]

def centerRound (f : Score L) (K ε : ℝ) : SimpleScore L :=
  (f.round (-K) K ε).shift (-(f.round (-K) K ε).trace)

variable (f : Score L)

theorem trace_centerRound (hm : size (⊤ : L) = 1) (K ε : ℝ) :
    (f.centerRound K ε).trace = 0 := by
  simp [centerRound, SimpleScore.trace_shift, hm]

theorem centerRound_bounds (hm : size (⊤ : L) = 1) {K : ℝ} (hK : 0 ≤ K) (ε : ℝ) :
    SimpleScore.const (-2*K) ≤ f.centerRound K ε ∧
    f.centerRound K ε ≤ SimpleScore.const (2*K) := by
  have h₀ : SimpleScore.const (-K) ≤ f.round (-K) K ε := f.const_le_round
  have h₁ : f.round (-K) K ε ≤ SimpleScore.const K := f.round_le_const (by linarith) le_rfl
  have l := SimpleScore.trace_mono h₀
  have u := SimpleScore.trace_mono h₁
  rw [SimpleScore.trace_const, hm, mul_one] at l u
  unfold centerRound
  constructor
  · simpa [neg_mul, two_mul] using SimpleScore.shift_mono h₀ (neg_le_neg u)
  · simpa [two_mul] using SimpleScore.shift_mono h₁ (neg_le_neg l)

open ProbabilityTheory MeasureTheory

structure Gauss (f : Score L) (v : ℝ) : Prop where
  nonneg : 0 ≤ v
  law : f.law = gaussianReal 0 v.toNNReal

variable {f} {v : ℝ}

theorem Gauss.l2 (h : f.Gauss v) : f.L2 := by
  rw [L2, h.law]
  exact memLp_id_gaussianReal' _ (by norm_num)

theorem Gauss.trace (h : f.Gauss v) : f.trace = 0 := by
  simp [Score.trace, h.law]

variable [CompleteSpace L]

theorem Gauss.mass (h : f.Gauss v) : size (⊤ : L) = 1 := by
  rw [← f.law_univ, h.law, probReal_univ]

theorem Gauss.scale (h : f.Gauss v) {c : ℝ} (hc : 0 ≤ c) :
    (f.scale c).Gauss (c^2 * v) where
  nonneg := mul_nonneg (sq_nonneg _) h.nonneg
  law := by
    rw [law_scale _ hc, h.law, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.coe_toNNReal _ h.nonneg, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) h.nonneg)]

theorem Gauss.op (h : f.Gauss v) : f.op.Gauss v where
  nonneg := h.nonneg
  law := by rw [law_op, h.law, gaussianReal_map_neg, neg_zero]

theorem Gauss.inner (h : f.Gauss v) : f.inner f = v := by
  rw [inner_self, h.law]
  have H := variance_id_gaussianReal (μ := 0) (v := v.toNNReal)
  rw [variance_eq_integral measurable_id.aemeasurable] at H
  simpa [Real.coe_toNNReal _ h.nonneg] using H

end Score

namespace Score

variable {X Y : A.C} (f : Score (Cut X))

@[simp] theorem centerRound_slideIso (e : X ≅ Y) (K ε : ℝ) :
    (e ▶ₛ f).centerRound K ε = e ▶ₐ f.centerRound K ε := by
  simp [centerRound]

theorem centerRound_leftCy (hm : mass Y = 1) (K ε : ℝ) :
    (f.leftCy Y).centerRound K ε = (f.centerRound K ε).cylL Y := by
  simp [centerRound, SimpleScore.trace_cylL, hm]

theorem centerRound_rightCy (hm : mass Y = 1) (K ε : ℝ) :
    (f.rightCy Y).centerRound K ε = (f.centerRound K ε).cylR Y := by
  simp [centerRound, SimpleScore.trace_cylR, hm]

variable {f} {v : ℝ}

theorem Hyaline.centerRound [Neutral X] (h : f.Hyaline) (K ε : ℝ) :
    (f.centerRound K ε).Clear := (h.round _ _ _).shift _

theorem Gauss.slideIso (h : f.Gauss v) (e : X ≅ Y) : (e ▶ₛ f).Gauss v :=
  ⟨h.nonneg, by simp [h.law]⟩

theorem Gauss.leftCy (h : f.Gauss v) (hm : H.mass Y = 1) : (f.leftCy Y).Gauss v :=
  ⟨h.nonneg, by simp [law_leftCy, hm, h.law]⟩

theorem Gauss.rightCy (h : f.Gauss v) (hm : H.mass Y = 1) : (f.rightCy Y).Gauss v :=
  ⟨h.nonneg, by simp [law_rightCy, hm, h.law]⟩

end Score

namespace H.BitDeck

open Obs

variable (D : BitDeck A) (Z : A.C)
variable {α β γ : Type} [BitSpace α] [BitSpace β]

theorem centerRound_attachScore (hm : mass Z = 1)
    (f : Score (Cut (D.obj (α × β)))) (K ε : ℝ) :
    (D.attachScore Z f).centerRound K ε = D.attachSimple Z (f.centerRound K ε) := by
  simp [attachScore, attachSimple, Score.centerRound_rightCy _ hm]

theorem gauss_read (o : Obs α) : (D.read o).Gauss o.entropy :=
  ⟨o.entropy_nonneg, D.read_law o⟩

theorem gauss_peek [BitSpace γ] {f : α → γ} (hf : Slice f) :
    (D.peek f).Gauss (Real.log (Nat.card γ)) := by
  rw [← hf.entropy_watch]; exact D.gauss_read _

theorem hyaline_peek (f : α → γ) : (D.peek f).Hyaline := D.read_hyaline _

def ink (c K ε : ℝ) (f : α → γ) : SimpleScore (Cut (D.obj α)) :=
  ((D.peek f).scale c).centerRound K ε

variable (c K ε : ℝ)

@[simp] theorem trace_ink (f : α → γ) : (D.ink c K ε f).trace = 0 :=
  Score.trace_centerRound _ (by simp) _ _

theorem ink_bounds (hK : 0 ≤ K) (f : α → γ) :
    SimpleScore.const (-2*K) ≤ D.ink c K ε f ∧ D.ink c K ε f ≤ SimpleScore.const (2*K) :=
  Score.centerRound_bounds _ (by simp) hK ε

theorem clear_ink (f : α → γ) : (D.ink c K ε f).Clear :=
  ((D.hyaline_peek f).scale c).centerRound K ε

theorem move_ink (e : α ≃ β) (f : α → γ) :
    D.move e ▶ₐ D.ink c K ε f = D.ink c K ε (fun x => f (e.symm x)) := by
  simp [ink, D.peek_equiv e.symm, ← Score.slideIso_scale]

theorem ink_equiv (e : β ≃ α) (f : α → γ) :
    D.ink c K ε (fun x => f (e x)) = D.move e.symm ▶ₐ D.ink c K ε f :=
  (D.move_ink c K ε e.symm f).symm

theorem ink_fst (β : Type) [BitSpace β] {f : α → γ} (hf : Slice f) :
    D.ink c K ε (fun x : α × β => f x.1) =
      D.pair α β ▶ₐ (D.ink c K ε f).cylL (D.obj β) := by
  rw [ink, D.peek_fst _ hf, ← Score.slideIso_scale, Score.centerRound_slideIso,
    ← Score.leftCy_scale, Score.centerRound_leftCy _ (D.mass_obj _)]
  rfl

theorem ink_snd (α : Type) [BitSpace α] {f : β → γ} (hf : Slice f) :
    D.ink c K ε (fun x : α × β => f x.2) =
      D.pair α β ▶ₐ (D.ink c K ε f).cylR (D.obj α) := by
  rw [ink, D.peek_snd _ hf, ← Score.slideIso_scale, Score.centerRound_slideIso,
    ← Score.rightCy_scale, Score.centerRound_rightCy _ (D.mass_obj _)]
  rfl

theorem attach_ink_fst (β : Type) [BitSpace β] {f : α → γ} (hf : Slice f) :
    D.attachSimple Z (D.ink c K ε (fun x : α × β => f x.1)) =
      ((D.ink c K ε f).cylR Z).cylL (D.obj β) := by
  rw [D.ink_fst c K ε β hf, attachSimple_left]

theorem attach_ink_snd (α : Type) [BitSpace α] {f : β → γ} (hf : Slice f) :
    D.attachSimple Z (D.ink c K ε (fun x : α × β => f x.2)) =
      (D.ink c K ε f).cylR (D.mark Z α) := by
  rw [D.ink_snd c K ε α hf, attachSimple_right]

theorem op_ink_left (e : Equiv.Perm (α × β)) {f : α → γ} (hf : Slice f) :
    D.op Z e ▶ₐ ((D.ink c K ε f).cylR Z).cylL (D.obj β) =
      D.attachSimple Z (D.ink c K ε (fun x => f (e.symm x).1)) := by
  rw [← D.attach_ink_fst Z c K ε β hf, op_attachSimple, move_ink]

theorem op_ink_right (e : Equiv.Perm (α × β)) {f : β → γ} (hf : Slice f) :
    D.op Z e ▶ₐ (D.ink c K ε f).cylR (D.mark Z α) =
      D.attachSimple Z (D.ink c K ε (fun x => f (e.symm x).2)) := by
  rw [← D.attach_ink_snd Z c K ε α hf, op_attachSimple, move_ink]

theorem op_fixes_ink (e : Equiv.Perm (α × β)) {f : α → γ} (hf : Slice f)
    (he : ∀ x, f (e x).1 = f x.1) :
    (D.op Z e).Fixes ((D.ink c K ε f).cylR Z) := by
  have he' : ∀ x, f (e.symm x).1 = f x.1 := fun x => by rw [← he (e.symm x), e.apply_symm_apply]
  rw [Gate.fixes_iff, D.op_ink_left Z c K ε e hf, funext he', D.attach_ink_fst Z c K ε β hf]

variable {Y : Type} [BitSpace Y] [AddCommGroup Y]

theorem shift_fixes_ink (δ : Type) [BitSpace δ] (g : α → Y) {f : α → γ} (hf : Slice f) :
    (D.shift Z δ g).Fixes ((D.ink c K ε f).cylR Z) :=
  D.op_fixes_ink Z c K ε (shiftPerm δ g) hf (fun _ => rfl)

end H.BitDeck
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
