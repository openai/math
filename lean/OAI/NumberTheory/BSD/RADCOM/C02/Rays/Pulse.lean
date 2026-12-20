module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Realize
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Radial

/-!
# Pulse envelope construction
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Fan Dusk MeasureTheory Set

/-- Finite max of tents, slopes s; empty max is zero. -/
inductive Pulse (s : ℝ) : (ℝ → ℝ) → Prop
  | zero : Pulse s 0
  | tent {a b} : 0 < a → a < b → 0 < s → Pulse s (Dusk.tent a b s)
  | max {f g} : Pulse s f → Pulse s g → Pulse s (fun r => max (f r) (g r))

variable {s : ℝ} {f : ℝ → ℝ}

lemma Pulse.radial (h : Pulse s f) : Radial f := by
  induction h with
  | zero => exact .zero
  | max _ _ h k => exact h.max k
  | @tent a b ha hb hs =>
    unfold Dusk.tent
    refine .of_bound measurableSet_Ioo (dR_Ioo_lt_top (b:=b) ha)
      (fun _ h => ha.trans h.1)
      (by fun_prop)
      (fun _ => mul_nonneg hs.le (posPart_nonneg _))
      (c := s*(b-a)) ?_ ?_
    · intro r hr
      apply mul_le_mul_of_nonneg_left _ hs.le
      rw [posPart_def]
      exact max_le (min_le_of_left_le (by gcongr; exact hr.2.le)) (by linarith)
    · intro r h
      rw [posPart_eq_zero.mpr _, mul_zero]
      exact le_of_not_gt (fun e => h ⟨sub_pos.mp (lt_min_iff.mp e).1, sub_pos.mp (lt_min_iff.mp e).2⟩)

lemma Pulse.continuous (h : Pulse s f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | max _ _ h k => exact h.max k
  | tent => unfold Dusk.tent; fun_prop

lemma Pulse.mul (h : Pulse s f) {t} (ht : 0 ≤ t) : Pulse (t*s) (fun r => t * f r) := by
  rcases ht.eq_or_lt with e|ht'
  · subst t
    simp only [zero_mul]
    exact .zero
  induction h with
  | zero => simp only [Pi.zero_apply, mul_zero]; exact .zero
  | max _ _ h k =>
    simp_rw [mul_max_of_nonneg _ _ ht]
    exact h.max k
  | tent ha hb hs =>
    unfold Dusk.tent
    simp_rw [← mul_assoc t s]
    exact Pulse.tent ha hb (mul_pos ht' hs)

/-- Pulse below a target function on an open interval, uniformly
approximating on the core. -/
lemma pulse_envelope {a b δ ε} (ha : 0 < a) (hs : 0 < s) (hd : 0 < δ)
    (he : 0 < ε) {g : ℝ → ℝ} (hg : Continuous g)
    (nn : ∀ r ∈ Ioo a b, 0 ≤ g r) (hb : ∀ r ∈ Ioo a b, g r ≤ s * δ)
    (lip : ∀ x y, g x - g y ≤ s * |x-y|) :
    ∃ f, Pulse s f ∧ f ≤ (Ioo a b).indicator g ∧
      ∀ r ∈ Icc (a+δ) (b-δ), g r - f r ≤ ε := by
  let t := {f | Pulse s f ∧ f ≤ (Ioo a b).indicator g}
  have z : 0 ∈ t := ⟨.zero, indicator_nonneg nn⟩
  have : Nonempty t := ⟨⟨_,z⟩⟩
  let U (f : t) := {r | g r - f.val r < ε}
  suffices h : ∃ f : t, Icc (a+δ) (b-δ) ⊆ U f by
    obtain ⟨f,hf⟩ := h
    exact ⟨f.val, f.property.1, f.property.2, fun _ hr => le_of_lt (hf hr)⟩
  apply isCompact_Icc.elim_directed_cover U
    (fun f => isOpen_lt (hg.sub f.property.1.continuous) continuous_const)
  case hdU =>
    intro f k
    exact ⟨⟨_,f.property.1.max k.property.1, fun _ => max_le (f.property.2 _) (k.property.2 _)⟩,
      fun x h => show g x - max (f.val x) (k.val x) < ε from
        lt_of_le_of_lt (sub_le_sub_left (le_max_left _ _) _) h,
      fun x h => show g x - max (f.val x) (k.val x) < ε from
        lt_of_le_of_lt (sub_le_sub_left (le_max_right _ _) _) h⟩
  rintro x ⟨xa,xb⟩
  rw [mem_iUnion]
  rcases le_or_gt (g x) 0 with h|h
  · exact ⟨⟨0,z⟩, show g x - 0 < ε by linarith⟩
  let d := g x / s
  have dp := div_pos h hs
  have dle : d ≤ δ := (div_le_iff₀' hs).mpr (hb _ ⟨by linarith,by linarith⟩)
  let f := tent (x-d) (x+d) s
  have eq (y : ℝ) : f y = (g x - s * |x-y|)⁺ := by
    have e : min (y-(x-d)) (x+d-y) = d - |x-y| := by
      rcases le_total x y with xy|xy
      · rw [abs_of_nonpos (sub_nonpos.mpr xy), min_eq_right (by linarith)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr xy), min_eq_left (by linarith)]; ring
    unfold f
    rw [tent, e, posPart_def, mul_max_of_nonneg _ _ hs.le, mul_zero,
      mul_sub, mul_div_cancel₀ _ hs.ne', posPart_def]
  have ft : f ∈ t := by
    refine ⟨.tent (by linarith) (by linarith) hs, fun y => ?_⟩
    rw [eq, posPart_def]
    refine max_le ?_ (indicator_nonneg nn _)
    by_cases hy : y ∈ Ioo a b
    · rw [indicator_of_mem hy]; linarith [lip x y]
    rw [indicator_of_notMem hy, sub_nonpos, ← div_le_iff₀' hs]
    apply dle.trans
    refine le_of_not_gt fun z => hy ?_
    constructor <;> linarith [abs_lt.mp z]
  exact ⟨⟨_,ft⟩, show g x - f x < ε by
    rw [eq, sub_self, abs_zero, mul_zero, sub_zero, posPart_eq_self.mpr h.le, sub_self]; exact he⟩

end OAI.NumberTheory.BSD.RADCOM.Rays
