module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Bounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Reserve

/-!
From the calibration property to the mask API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable [Engine] [Nontrivial N] [ProfileAPI] [VerticalSystem] [Nonempty J]

variable (hr : r.Valid) (ht : t.Valid r.h)
include hr ht

omit [ProfileAPI] [VerticalSystem] [Nonempty J] in
private lemma verify {P : ℕ → ℕ → LocalScene p N → Prop}
    (h : ∀ (rte : Wind.Route) (c), Reel r t a rte c →
      ∀ᶠ k in Wind.mix, P (rte.m k) (rte.n k) (c k)) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ c, P m n c := by
  have good : ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ∀ x : Σ c, Run r t a c m n, P m n x.1 :=
    Wind.run (fun rte x => h rte _ ⟨fun k => (x k).2⟩)
  filter_upwards [good] with m k
  filter_upwards [k,hr.long] with n k hn c
  obtain ⟨x,-⟩ := launch hr ht a c m hn (Pad.exists_names _ ∅).choose
  exact k ⟨c,x⟩

lemma guarantee (hc : Calibrated r t a) : r.Guarantee t a where
  approx ε hε := by
    refine verify (a := a) hr ht (fun rte c X => ?_)
    filter_upwards [X.bounds hc hε] with k h u
    rw [(X.x k).match_zero, Config.target, ← Probe.shift_mul, ← Probe.shift_mul]
    exact ⟨mul_le_mul_left h.1 _, mul_le_mul_left h.2 _⟩
  penalty hr' ε hε := by
    refine verify (a := a) hr ht (fun rte c X => ?_)
    have res := X.reserve (D := Reel.plain L c) rfl hr' _ (half_pos hε)
    filter_upwards [X.bounds hc (half_pos hε), res] with k h hk u φ hφ B hB
    have bound := h.2.trans (Probe.shift_mono ((X.x k).penalty hr' hφ hB hk) le_rfl)
    rw [Probe.shift_shift,← EReal.coe_add] at bound
    rw [(X.x k).match_layouts, Config.target, ← Probe.shift_mul]
    refine mul_le_mul_left (bound.trans (Probe.shift_mono le_rfl ?_)) _
    rw [EReal.coe_le_coe_iff]
    linarith

omit hr ht [Engine] [ProfileAPI] [Nonempty J] in
lemma guarantee_empty [IsEmpty L] : r.Guarantee t a where
  approx _ _ := .of_forall fun _ => .of_forall fun _ _ _ =>
    ⟨(Subsingleton.elim ..).le,(Subsingleton.elim ..).le⟩
  penalty _ _ _ := .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => (Subsingleton.elim ..).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
