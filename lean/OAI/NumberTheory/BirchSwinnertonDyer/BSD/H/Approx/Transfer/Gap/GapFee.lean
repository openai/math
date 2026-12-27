module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap

/-!
# Fee inequalities

The lower estimate will use two fees: from mid profiles to the long box,
and the forward push of the packet after the sum copy has been translated
into a copy of the packet itself. The upper estimate will use fees for the
long anchor given the short box, then for adding the sum copy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap

open _root_.Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical

variable {F : Level}

variable (g : Gap F) (v : FPlace F)

lemma diff_weighs (m : ℕ) {x y : Stain} (hx : x.Fit (g.box v).shell)
    (hy : y.Fit (g.box v).shell) :
    g.Weighs v (fun q => (g.box v).γ m * max (y.h q - x.h q) 0 +
      (g.m:ℝ) * max (y.j q - x.j q) 0) ((g.box v).diff m x y) :=
  ⟨(g.box v).integrable_diff m hx hy,rfl⟩

private lemma back_branch (q : Plane) :
    max (g.J q - g.band.piecewise (fun x => max (pitch g.A x) (pitch g.tap x))
      (pitch g.A) q) 0 +
      max (max (pitch g.A q) 0) (g.ε*g.J q) ≤ max (g.J q) 0 := by
  have mid : max (max (pitch g.A q) 0) (g.ε*g.J q) ≤ max (g.J q) 0 :=
    max_le (max_le_max (g.A_J q) le_rfl)
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) g.ε_pos.le).trans
        (mul_le_of_le_one_left (le_max_right _ _) g.ε_lt.le))
  by_cases b : q ∈ g.band
  · rw [Set.piecewise_eq_of_mem _ _ _ b,← max_add_add_right]
    refine max_le ?_ (by simpa using mid)
    by_cases h : 0 ≤ g.J q
    · have hb := g.tap_band b
      have hx : max (max (pitch g.A q) 0) (g.ε*g.J q) ≤ max (pitch g.A q) (pitch g.tap q) :=
        max_le (max_le_max le_rfl ((mul_nonneg g.ε_pos.le h).trans hb))
          (hb.trans (le_max_right _ _))
      linarith [le_max_left (g.J q) 0]
    · have hb := g.tap_band b
      have hl : g.J q ≤ g.ε*g.J q := by
        simpa using mul_le_mul_of_nonpos_right g.ε_lt.le (not_le.mp h).le
      exact (add_le_of_nonpos_left (sub_nonpos.mpr
        ((hl.trans hb).trans (le_max_right _ _)))).trans mid
  · rw [Set.piecewise_eq_of_notMem _ _ _ b, ← g.J_off b, sub_self,max_self,zero_add]
    rwa [← g.J_off b] at mid

variable {c : ℝ}

lemma back_fee (hc : 0 ≤ c) :
    (g.box v).diff g.M (g.back c) (g.primary c) + c*g.peel ≤
    (g.box v).diff g.M 0 (g.primary c) := by
  have i := g.primary_fit v hc
  apply ((g.diff_weighs v _ (g.back_fit v hc) i).add ((g.peel_weighs v).mul _)).le
    (g.diff_weighs v _ .zero i)
  intro q
  have rule (x : ℝ) : max (c*x) 0 = c * max x 0 := by rw [mul_max_of_nonneg _ _ hc,mul_zero]
  simp only [primary,back,Stain.zero_h,Stain.zero_j,Pi.zero_apply,sub_zero,sub_self,max_self]
  rw [← mul_sub,rule,rule,rule]
  linarith [mul_le_mul_of_nonneg_left (g.back_branch q) (show 0 ≤ (g.m:ℝ)*c from by positivity)]

lemma copy_fee (hc : 0 ≤ c) :
    (g.box v).diff (2*g.M) (g.copyOld c) (.linear (c • g.T)) + c*g.rent ≤ c*(2*g.L*g.bar) := by
  apply ((g.diff_weighs v _ (g.copyOld_fit v hc) .linear).add ((g.rent_weighs v).mul _)).le
    (((g.bar_weighs v).mul _).mul _)
  intro q
  simp only [copyOld,Stain.linear_h,Stain.linear_j,pitch_smul]
  by_cases w : q ∈ g.wedge
  · have h : 0 ≤ c*pitch g.T q - c*max (pitch g.A q) (pitch g.tap q) :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (g.wedge_forward w) hc)
    have tot : pitch g.T q = pitch g.A q + 2*g.L*horizontal g.e q := by simp [T]
    have rule : max (pitch g.tap q - pitch g.A q) 0 =
        max (pitch g.A q) (pitch g.tap q) - pitch g.A q := by
      rw [← max_sub_sub_right, sub_self,max_comm]
    by_cases b : q ∈ g.band <;> simp [w,b,rate,max_eq_left h,rule] <;>
      rw [tot] <;> apply le_of_eq <;> ring
  · simp [w,rate]

private lemma hinge (x y : ℝ) (h : x < 0 → y ≤ x) :
    max x 0 + max (y-x) 0 = max (max y x) 0 := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [max_eq_right hx.le, max_eq_right (sub_nonpos.mpr (h hx)),
      max_eq_right (max_le ((h hx).trans hx.le) hx.le),zero_add]
  rw [max_eq_left hx, ← max_add_add_left, add_sub_cancel, add_zero,
    max_eq_left (hx.trans (le_max_right _ _))]

private lemma k_hinge (a x : ℝ) (h : a ≤ x) :
    max (g.κ * x) 0 + max (a - g.κ * x) 0 = max (max a (g.κ*x)) 0 := by
  refine hinge _ _ fun h' => h.trans ?_
  have hx : x < 0 := neg_of_mul_neg_right h' g.κ_pos.le
  simpa using mul_le_mul_of_nonpos_right (g.κ_lt.trans g.ε_lt).le hx.le

private lemma full_upper (a : ℝ) :
    max (g.κ * a) 0 + max (a - g.κ*a) 0 = max a 0 := by
  rw [g.k_hinge _ _ le_rfl]
  have h : g.κ*a ≤ max a 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left a 0) g.κ_pos.le).trans
      (mul_le_of_le_one_left (le_max_right _ _) (g.κ_lt.trans g.ε_lt).le)
  rw [max_right_comm,max_eq_left h]

private lemma branch_upper (a x : ℝ) (h : a ≤ x) :
    max (g.κ * x) 0 + max (a - g.κ * x) 0 +
      max (g.ε * x - max a (g.κ * x)) 0 = max (max a 0) (g.ε*x) := by
  rw [g.k_hinge _ _ h, hinge]
  · have e : g.κ*x ≤ max 0 (g.ε*x) :=
      (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) x) g.κ_pos.le).trans (by
        have hu := mul_le_mul_of_nonneg_right g.κ_lt.le (le_max_left 0 x)
        rwa [mul_max_of_nonneg _ _ g.ε_pos.le,mul_zero] at hu)
    grind
  · intro hh
    have hx : x < 0 := neg_of_mul_neg_right ((le_max_right _ _).trans_lt hh) g.κ_pos.le
    exact (mul_le_mul_of_nonpos_right g.κ_lt.le hx.le).trans (le_max_right _ _)

private lemma one_sided {x y : ℝ} (h : x ≤ y) (z : ℝ) :
    max (y-z) 0 ≤ max (x-z) 0 + (y-x) := by
  rw [← max_add_add_right]
  exact max_le_max (by linarith) (by linarith)

lemma short_fee :
    (g.box v).diff g.M 0 (g.primary g.κ) +
    (g.box v).diff g.M (g.primary g.κ) (.linear g.A) +
    (g.box v).diff (2*g.M) g.before (.linear g.tap) ≤ g.peel + g.rent + g.err := by
  have i := g.primary_fit v g.κ_pos.le
  apply (((g.diff_weighs v _ .zero i).add (g.diff_weighs v _ i .linear)).add
    (g.diff_weighs v _ (g.before_fit v) .linear)).le
    (((g.peel_weighs v).add (g.rent_weighs v)).add (g.err_weighs v))
  intro q
  simp only [Stain.zero_h,Stain.zero_j,Pi.zero_apply,primary,sub_zero,
    Stain.linear_h, Stain.linear_j]
  rw [← g.branch_upper _ _ (g.A_J q), ← g.full_upper (pitch g.A q)]
  have saved : 0 ≤ (g.m:ℝ) * max (g.ε*g.J q - max (pitch g.A q) (g.κ*g.J q)) 0 := by positivity
  by_cases w : q ∈ g.wedge
  · by_cases b : q ∈ g.band
    · simp [before,w,b,rate]
      linarith only [mul_le_mul_of_nonneg_left
        (one_sided (g.tap_band b) (max (pitch g.A q) (g.κ*g.J q))) (Nat.cast_nonneg g.m)]
    · simp [before,w,b,rate,Set.indicator]
      linarith only [saved]
  · simp [before,w,rate,Set.indicator]
    linarith only [saved]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap
