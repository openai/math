module

public import OAI.NumberTheory.Langlands.Bose.Chord
public import OAI.NumberTheory.Langlands.Bose.LabelReads
public import OAI.NumberTheory.Langlands.Bose.ReadLaw.LensReads

/-! # Installation rules for windows -/

public section
namespace OAI.NumberTheory.Langlands.Bose.ReadLaw

open Tensor _root_.MeasureTheory

variable {K : Type} [Field K] {p : Price Space K} {τ b}
  {B : Body}

section
variable [ChordAPI]
  {A : Type} [CommRing A] [Algebra K A]
  {s : Back Space K A} (H : ReadLaw p τ b s)
  {x : Sheet Space A} {y : A} {f : ℂ → ℝ} {a c : ℝ}

include H

theorem window_del (hf : InBand a c B f) (y : A) :
    Under p s 1 (window b B f y) :=
  H.upgrade_del hf.upgrade _

theorem window_read (hf : InBand a c B f)
    (h : Reads p b s x y (fun z => B z.snd)) :
    Reads p b s (x * window b B f y) y (fun z => f z.snd) :=
  H.upgrade_read hf.upgrade h

theorem window_pay (hf : InBand a c B f)
    (h : Reads p b s x y (fun z => B z.snd)) :
    Pays p s x (window b B f y)
      (∫ z : Space, f z.snd - B z.snd ∂(beta b)) :=
  H.upgrade_pay hf.upgrade h

theorem window_free (hf : InBand a c B f)
    (h : Reads p b s x y (fun z => f z.snd)) :
    Free p s x (window b B f y) :=
  H.upgrade_free hf.upgrade h

end

private theorem charge_le_zero {τ : Tariff K} {x : K} (h : τ.abs x ≤ 1) :
    τ.charge x ≤ 0 := by
  have s : 0 < τ.scale := by cases τ <;> simp only [Tariff.scale] <;> assumption
  rw [Tariff.charge, wlog]
  split_ifs with hx
  · rw [← WithBot.coe_mul, ← WithBot.coe_zero, WithBot.coe_le_coe]
    exact mul_nonpos_of_nonneg_of_nonpos s.le (Real.log_nonpos hx.le h)
  · simp [s.ne']

variable {L ι : Type} [Finite ι]
  {s : Back Space K (L → K)} (H : ReadLaw p τ b s)
  {x : Sheet Space (L → K)} {f : L → ι}

include H

theorem labels_base (C : Body) (hc : C ≤ (B : ℂ → ℝ)) (h : Free p s x (labels B.base f)) :
    Free p s x (labels C.base f) := by
  apply H.labels_of_supp ⟨_,B.zero_mem_base⟩ h
  intro z
  rw [C.supp_base, B.supp_base]
  exact hc _

theorem labels_base_read_d (h : Free p s x (labels B.base f))
    (y : L → K) (hy : ∀ l l', f l = f l' → y l = y l') (d : ℝ)
    (hd : ∀ l, τ.charge (y l) ≤ ↑(-d / b)) :
    Reads p b s x y (fun z => B z.snd + d) := by
  simpa only [B.supp_base] using H.labels_read ⟨_,B.zero_mem_base⟩ h y hy d hd

theorem labels_base_read (h : Free p s x (labels B.base f))
    (y : L → K) (hy : ∀ l l', f l = f l' → y l = y l')
    (hd : ∀ l, τ.abs (y l) ≤ 1) :
    Reads p b s x y (fun z => B z.snd) := by
  simpa only [add_zero] using H.labels_base_read_d h y hy 0
    (fun l => by simpa only [neg_zero, zero_div, WithBot.coe_zero] using charge_le_zero (hd l))

theorem labels_id_read [Finite L] (h : Free p s x (labels B.base id))
    (y : L → K) (hd : ∀ l, τ.abs (y l) ≤ 1) :
    Reads p b s x y (fun z => B z.snd) :=
  H.labels_base_read h y (fun _ _ => congrArg y) hd

end OAI.NumberTheory.Langlands.Bose.ReadLaw
