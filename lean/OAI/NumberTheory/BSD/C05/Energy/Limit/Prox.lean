module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Static
import OAI.NumberTheory.BSD.C05.Energy.Limit.TailEnergy
import OAI.NumberTheory.BSD.Prob.Energy.Domain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open Filter Topology HeckeWeil.AR

namespace Degree
open intervalIntegral

variable {C : ℝ}

private lemma integral_max_sub (hC : 0 ≤ C) :
    ∫ s in 0..1, max (C-s) 0 ≤ C^2 / 2 := by
  have hc : Continuous (fun s => max (C-s) 0) :=
    (continuous_const.sub continuous_id').max continuous_const
  apply (integral_mono_interval (f := fun s => max (C-s) 0) le_rfl zero_le_one (le_max_left 1 C)
    (.of_forall fun _ => le_max_right ..) (hc.intervalIntegrable ..)).trans
  rw [← integral_add_adjacent_intervals (b := C) (hc.intervalIntegrable ..)
    (hc.intervalIntegrable ..)]
  have h₁ : ∫ s in 0..C, max (C-s) 0 = ∫ s in 0..C, C-s :=
    integral_congr (by
      rw [Set.uIcc_of_le hC]
      exact fun _ hs => max_eq_left (sub_nonneg.mpr hs.2))
  have h₂ : ∫ s in C..max 1 C, max (C-s) 0 = ∫ _ in C..max 1 C, (0 : ℝ) :=
    integral_congr (by
      rw [Set.uIcc_of_le (le_max_right ..)]
      exact fun _ hs => max_eq_right (sub_nonpos.mpr hs.1))
  rw [h₁,h₂,integral_zero,integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable ..), integral_const, integral_id, smul_eq_mul]
  exact le_of_eq (by ring)

private lemma core {f : ℝ → ℝ} (hf : Continuous f) {m k a : ℝ}
    (hm : 0 ≤ m) (hC : 0 ≤ C)
    (h : ∀ s, f s ≤ k + (1-s)*a + (max (C-s) 0 + max (C-(1-s)) 0) * m) :
    ∫ s in 0..1, f s ≤ k + a/2 + C^2 * m := by
  have ha : Continuous (fun s : ℝ => 1-s) := continuous_const.sub continuous_id'
  have ht : Continuous (fun s => k + (1-s)*a) :=
    continuous_const.add (ha.mul continuous_const)
  have hl : Continuous (fun s => max (C-s) 0) :=
    (continuous_const.sub continuous_id').max continuous_const
  have hr : Continuous (fun s => max (C-(1-s)) 0) :=
    (continuous_const.sub ha).max continuous_const
  have hb : Continuous (fun s => (max (C-s) 0 + max (C-(1-s)) 0) * m) :=
    (hl.add hr).mul continuous_const
  have ha' : Continuous (fun s => (1-s)*a) := ha.mul continuous_const
  apply (integral_mono_on zero_le_one (hf.intervalIntegrable ..)
    ((ht.add hb).intervalIntegrable ..) (fun s _ => h s)).trans
  simp only [Pi.add_apply]
  rw [integral_add (ht.intervalIntegrable ..) (hb.intervalIntegrable ..),
    integral_add intervalIntegrable_const (ha'.intervalIntegrable ..),
    integral_mul_const, integral_mul_const,
    integral_add (hl.intervalIntegrable ..) (hr.intervalIntegrable ..),
    integral_comp_sub_left (fun s => max (C-s) 0),
    integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable ..),
    integral_id, integral_const, integral_const, smul_eq_mul, smul_eq_mul, sub_self, sub_zero]
  apply add_le_add (le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_right
    ((add_le_add (integral_max_sub hC) (integral_max_sub hC)).trans_eq (add_halves _)) hm

variable {L : Type*} [RankLat L] {D : Degree L} {x y : L} {k : ℝ}

private lemma gap_mul (a : ℝ) (x y : L) : a * gap x y ≤ max a 0 * total L :=
  mul_le_mul (le_max_left ..) (by
    rw [gap_eq]; exact (sub_le_self _ (len_nonneg _)).trans (len_le_total _))
    (gap_nonneg ..) (le_max_right ..)

private lemma core_le (hC : 0 ≤ C)
    (h : ∀ y, D.reg y → D.d y ≤ k + C * dist y x) :
    (D.feeOne x).tailPart 0 1 - D.tailPart 0 1 ≤ k + len x / 2 + C^2 * total L := by
  rw [tailPart, tailPart,
    ← integral_of_le zero_le_one, ← integral_of_le zero_le_one,
    ← integral_sub ((D.feeOne x).continuous_tailDensity.intervalIntegrable ..)
      (D.continuous_tailDensity.intervalIntegrable ..)]
  apply core ((D.feeOne x).continuous_tailDensity.sub D.continuous_tailDensity)
    (total_nonneg _) hC
  intro s
  apply le_trans (b := (D.feeOne x).call s)
  · simp only [Pi.sub_apply, tailDensity]
    linarith only [D.put_feeOne_le x (-s), D.call_nonneg s]
  apply call_le
  intro y hy
  rw [D.d_feeOne _ hy]
  have hx := h _ hy
  rw [dist_eq_d1,d1_eq] at hx
  have hl := gap_mul (C-s) y x
  have hr := gap_mul (C-(1-s)) x y
  simp only [gap_eq, inf_comm x y] at hx hl hr
  linarith only [hx,hl,hr]

/-- Upper prox estimate: the gain from charging x with weight 1 is at
most length x / 2 + 'local degree', with errors controlled by
base energy and the square of a one-sided Lipschitz bound. -/
public lemma Finite.prox_upper (g : D.Finite) (hC : 0 ≤ C)
    (h : ∀ y, D.reg y → D.d y ≤ k + C * dist y x) :
    (D.feeOne x).energy ≤ k + len x / 2 + 2*D.energy + C^2 * total L := by
  rw [← tailEnergy_zero, (g.feeOne x).hasTail.split zero_le_one, ← tailEnergy_zero]
  have ht : (D.feeOne x).tailEnergy 1 ≤ D.tailEnergy 0 := by
    simpa [Degree.feeOne, volumeFee] using
      (g.hasTail.le_translate (D.tailDensity_fee_le (fun _ : Unit => x) (fun _ => 1)) 0).2
  linarith only [core_le hC h, g.hasTail.part_le 0 1, ht]

public lemma Finite.prox_lower (g : D.Finite) (hy : D.reg y) (x : L) :
    D.d y + len x / 2 - dist x y / 2 ≤ (D.feeOne x).energy := by
  apply le_trans _ ((g.feeOne x).bound _ (simple_ind _ hy))
  rw [obj, spread_ind, D.d_feeOne _ hy, ShaFiniteness.indic, size_sq_ind, dist_eq_d1, d1_eq,
    gap_eq, gap_eq, inf_comm x y]
  exact le_of_eq (by ring)

end Degree

namespace Paints.MDraft

variable {P : Paint} {L K : Type*} [RankLat L] [Lattice K] [BoundedOrder K]
    {A : MDraft P L K} {e : P.Euler} {X : P.Swatch} {t : ℝ}

/-- Good at p; compare to the near cut q via testing q in energy.
Y is a probe. -/
private lemma lower (g : A.Good e) (ht : 0 < t)
    (p q : K) (i : P.I) (y : P.axis i → ℝ) (hpd : P.PD (1 - P.probe i y)) :
    let Y := P.probe i y
    t * (1 ⬝ₘ A.d q - Y ⬝ₘ A.d q) + len (A.cut p) / 2 - dist (A.cut p) (A.cut q) / 2 +
      t^2 * e (1-Y) Y + t * (Y ⬝ₘ A.d p) ≤
      ((A.view (t • 1)).feeOne (A.cut p)).energy := by
  dsimp only
  obtain ⟨z,hz⟩ := P.exists_probe_smul i y ht.le
  have hX := hpd.smul ht
  have a := g.gain hX i z p
  rw [hz, ← smul_add, sub_add_cancel, Biform.smul_left, Biform.smul_right,
    ← mul_assoc, ← pow_two, Paint.dot_smul_left] at a
  apply le_trans _ a
  rw [add_le_add_iff_right, add_le_add_iff_right]
  apply le_trans _ ((g.finite hX.nonneg).prox_lower (A.reg_cut q) (A.cut p))
  rw [sub_le_sub_iff_right, add_le_add_iff_right,
    ← Paint.dot_sub_left, ← Paint.dot_smul_left]
  exact A.le_view hX.nonneg q

private lemma upper (g : A.Good e) (ht : 0 < t)
    (p : K) {C k : ℝ} (hC : 0 ≤ C)
    (h : ∀ r, 1 ⬝ₘ A.d r ≤ k + C * dist (A.cut r) (A.cut p)) :
    ((A.view (t • 1)).feeOne (A.cut p)).energy ≤
      t*k + len (A.cut p) / 2 + t^2 * (2*(A.view 1).energy + C^2 * total L) := by
  have hX := P.smul_one_nonneg ht.le
  have a := (g.finite hX).prox_upper (x := A.cut p) (k := t*k) (mul_nonneg ht.le hC)
    (fun y hy => A.view_le hX hy (by
      rintro r rfl
      rw [Paint.dot_smul_left, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (h r) ht.le))
  apply a.trans_eq
  rw [A.view_smul P.one_nonneg ht.le, (g.finite P.one_nonneg).energy_scale ht.le]
  ring

private lemma half_probe (i : P.I) (x : P.axis i → ℝ) (hx : ‖P.probe i x‖ = 1)
    (e : P.Euler) :
    ∃ y, P.probe i y = (1/2 : ℝ) • P.probe i x ∧ P.PD (1 - P.probe i y) ∧
      -e (1 - P.probe i y) (P.probe i y) ≤ ‖e‖ * (‖(1 : P.Swatch)‖+1) := by
  obtain ⟨y,hy⟩ := P.exists_probe_smul i x (show (0 : ℝ) ≤ 1/2 by norm_num)
  have hn : ‖P.probe i y‖ ≤ 1/2 := by
    rw [hy,norm_smul,hx]; norm_num
  refine ⟨y,hy, P.pd_iff_smul_le.mpr ⟨1/2, by norm_num, ?_⟩, ?_⟩
  · rw [le_sub_iff_add_le]
    exact (add_le_add le_rfl (P.le_smul_one hn)).trans_eq (by
      rw [← add_smul, add_halves, one_smul])
  · have hn' := hn.trans (half_le_self zero_le_one)
    exact (neg_le_abs _).trans ((e.abs_le ..).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left
        ((norm_sub_le ..).trans (add_le_add le_rfl hn')) (norm_nonneg _))
      hn' (norm_nonneg _) (by positivity)).trans_eq (mul_one _)))

private lemma combine {t d a b c s e M E ε : ℝ} (ht : 0 < t)
    (hd : d ≤ t * ε) (hs : t * (M + E) ≤ ε) (he : -e ≤ E)
    (h : t * (c - 1/2*a) + s - d/2 + t^2 * e + t * (1/2*b) ≤ t*(c+ε) + s + t^2*M) :
    b ≤ a + 5*ε := by
  apply le_of_mul_le_mul_left _ ht
  linear_combination 2*h + hd + 2*t*hs + 2*t^2*he

/-- Matrix degree stability from local trace optimality. All hypotheses
are quantitative; there is no lower bound required on the competitor p. -/
public lemma Good.stable (g : A.Good e) {C ε : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (p q : K)
    (hs : t * (2*(A.view 1).energy + C^2 * total L + ‖e‖ * (‖(1 : P.Swatch)‖+1)) ≤ ε)
    (hd : dist (A.cut p) (A.cut q) ≤ t * ε)
    (h : ∀ r, 1 ⬝ₘ A.d r ≤ 1 ⬝ₘ A.d q + ε + C * dist (A.cut r) (A.cut p)) :
    A.d p ≤ A.d q + (5*ε) • 1 := by
  apply P.le_add_smul_one_iff.mpr
  intro i x hx
  obtain ⟨y,hy,hpd,he⟩ := half_probe i x hx e
  have a := (lower g ht p q i y hpd).trans (upper g ht p hC h)
  rw [hy,Paint.dot_smul_left,Paint.dot_smul_left] at a
  rw [hy] at he
  exact combine ht hd hs he a

end Paints.MDraft
end OAI.NumberTheory.BSD
