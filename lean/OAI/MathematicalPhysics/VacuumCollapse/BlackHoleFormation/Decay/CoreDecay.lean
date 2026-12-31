module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Common exponential-decay notation for tail comparisons. -/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
open Filter Set Topology

variable {I J E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {l : Filter I} {l' : Filter J} {t : I → ℝ}
  {f f' : I → E} {g : I → F}

/-- Exponential decay, measured against `|t|`. -/
def Decay (l : Filter I) (t : I → ℝ) (f : I → E) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ i in l, ‖f i‖ ≤ C * Real.exp (-c * |t i|)

namespace Decay

lemma mk {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i in l, ‖f i‖ ≤ C * Real.exp (-c * |t i|)) : Decay l t f :=
  ⟨c, hc, max C 1, zero_lt_one.trans_le (le_max_right ..), h.mono fun _ hi =>
    hi.trans <| mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le⟩

lemma mono (h : Decay l t f) {l₁ : Filter I} (hle : l₁ ≤ l) : Decay l₁ t f := by
  obtain ⟨_, hc, _, _, h⟩ := h
  exact mk hc (h.filter_mono hle)

lemma comp (h : Decay l t f) {u : J → I} (hu : Tendsto u l' l) :
    Decay l' (t ∘ u) (f ∘ u) := by
  obtain ⟨_, hc, C, _, h⟩ := h
  exact mk (C := C) hc (hu.eventually h)

lemma of_le (h : Decay l t f) (hle : ∀ᶠ i in l, ‖g i‖ ≤ ‖f i‖) :
    Decay l t g := by
  obtain ⟨_, hc, C, _, h⟩ := h
  exact mk (C := C) hc (hle.mp <| h.mono fun _ hi hj => hj.trans hi)

lemma congr (h : Decay l t f) (he : f =ᶠ[l] f') : Decay l t f' :=
  h.of_le (he.eventually.mono fun _ hi => hi ▸ le_rfl)

lemma of_mul (h : Decay l t f) (C : ℝ) (hle : ∀ᶠ i in l, ‖g i‖ ≤ C * ‖f i‖) :
    Decay l t g := by
  obtain ⟨_, hc, C', _, h⟩ := h
  apply mk (C := |C| * C') hc
  filter_upwards [h, hle] with i hi hj
  rw [mul_assoc]
  exact hj.trans (mul_le_mul (le_abs_self C) hi (norm_nonneg _) (abs_nonneg C))

lemma zero : Decay l t (fun _ => (0:E)) :=
  mk (C := 0) zero_lt_one (.of_forall fun _ => by rw [norm_zero, zero_mul])

private lemma relax {c c' C C' x : ℝ} (hc : c' ≤ c) (hC : C ≤ C') (hC' : 0 ≤ C') :
    C * Real.exp (-c * |x|) ≤ C' * Real.exp (-c' * |x|) :=
  mul_le_mul hC (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hc) (abs_nonneg x))) (Real.exp_pos _).le hC'

lemma prodMk (h : Decay l t f) (h' : Decay l t g) :
    Decay l t (fun i => (f i, g i)) := by
  obtain ⟨_, hc, C, hC, h⟩ := h
  obtain ⟨_, hd, D, _, k⟩ := h'
  have pos : 0 ≤ max C D := hC.le.trans (le_max_left ..)
  apply mk (C := max C D) (lt_min hc hd)
  exact h.mp (k.mono fun _ hj hi => max_le
    (hi.trans (relax (min_le_left ..) (le_max_left ..) pos))
    (hj.trans (relax (min_le_right ..) (le_max_right ..) pos)))

lemma fst {f : I → E × F} (h : Decay l t f) : Decay l t (fun i => (f i).1) :=
  h.of_le (.of_forall fun _ => le_max_left ..)

lemma snd {f : I → E × F} (h : Decay l t f) : Decay l t (fun i => (f i).2) :=
  h.of_le (.of_forall fun _ => le_max_right ..)

lemma add (h : Decay l t f) (h' : Decay l t f') : Decay l t (fun i => f i + f' i) := by
  refine (h.prodMk h').of_mul 2 (.of_forall fun i => (norm_add_le ..).trans ?_)
  rw [two_mul]
  exact add_le_add (le_max_left ..) (le_max_right ..)

lemma norm (h : Decay l t f) : Decay l t (fun i => ‖f i‖) :=
  h.of_le (.of_forall fun _ => (norm_norm ..).le)

lemma neg (h : Decay l t f) : Decay l t (fun i => -f i) :=
  h.of_le (.of_forall fun _ => (norm_neg ..).le)

lemma sub (h : Decay l t f) (h' : Decay l t f') : Decay l t (fun i => f i - f' i) :=
  (h.add h'.neg).congr (.of_forall fun _ => (sub_eq_add_neg ..).symm)

lemma symm (h : Decay l t (fun i => f i - f' i)) : Decay l t (fun i => f' i - f i) :=
  h.neg.congr (.of_forall fun _ => neg_sub ..)

lemma trans {f₃ : I → E} (h : Decay l t (fun i => f i - f' i))
    (h' : Decay l t (fun i => f' i - f₃ i)) : Decay l t (fun i => f i - f₃ i) :=
  (h.add h').congr (.of_forall fun _ => sub_add_sub_cancel ..)

/-- Coarse-Lipschitz change of clock. -/
lemma retime (h : Decay l t f) {s : I → ℝ} {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hle : ∀ᶠ i in l, a * |s i| ≤ |t i| + b) : Decay l s f := by
  obtain ⟨c,hc,C,hC,h⟩ := h
  apply mk (C := C * Real.exp (c*b)) (mul_pos hc ha)
  filter_upwards [h, hle] with i hi hj
  rw [mul_assoc, ← Real.exp_add]
  apply hi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  rw [neg_mul, neg_mul, mul_assoc, ← sub_eq_add_neg, le_sub_iff_add_le,
    neg_add_le_iff_le_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left hj hc.le

lemma retime_of_dist (h : Decay l t f) {s : I → ℝ} (C : ℝ)
    (hle : ∀ᶠ i in l, dist (s i) (t i) ≤ C) : Decay l s f := by
  apply h.retime zero_lt_one C
  exact hle.mono fun i hi => by
    rw [one_mul, add_comm]
    simpa only [Real.dist_0_eq_abs] using
      (dist_triangle (s i) (t i) 0).trans (add_le_add_left hi _)

/-- Useful when a bound is proved by a case split. -/
lemma sup {l' : Filter I} (h : Decay l t f) (h' : Decay l' t f) : Decay (l ⊔ l') t f := by
  obtain ⟨_,hc,C,hC,h⟩ := h
  obtain ⟨_,hd,D,_,k⟩ := h'
  have pos : 0 ≤ max C D := hC.le.trans (le_max_left ..)

  apply mk (C := max C D) (lt_min hc hd)
  exact eventually_sup.mpr
    ⟨h.mono fun _ hi => hi.trans (relax (min_le_left ..) (le_max_left ..) pos),
     k.mono fun _ hi => hi.trans (relax (min_le_right ..) (le_max_right ..) pos)⟩

lemma tendsto (h : Decay l t f) (ht : Tendsto (fun i => |t i|) l atTop) :
    Tendsto f l (𝓝 0) := by
  obtain ⟨c,hc,C,_,h⟩ := h
  refine squeeze_zero_norm' h ?_
  simpa only [mul_zero,Function.comp_apply] using (Real.tendsto_exp_atBot.comp
    (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C

end Decay

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
