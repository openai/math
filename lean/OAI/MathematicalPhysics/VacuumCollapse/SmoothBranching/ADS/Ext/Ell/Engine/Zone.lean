module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg.Germ

/-!
# Microscopic characterization of bounds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Zone

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Filter Ax Chart Reduced

open Ell.Reg Ultra

def rescale (Z : Zone) (x t : V 4) := x + Z.l x • t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {Z : Zone} {x : V 4} {α C : ℝ}

lemma OK.dist_rescale (z : Z.OK) (hx : x ∈ Z.set) (t s) :
    dist (Z.rescale x t) (Z.rescale x s) = Z.l x * dist t s := by
  rw [rescale, rescale, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (z.pos hx), dist_eq_norm]

lemma rescale_zero : Z.rescale x 0 = x := by simp [rescale]

lemma OK.dist_center (z : Z.OK) (hx : x ∈ Z.set) {t : V 4}
    (ht : t ∈ Metric.ball (0 : V 4) (1/512)) :
    dist (Z.rescale x t) x ≤ Z.l x / 512 := by
  have := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp ht).le (z.pos hx).le
  rw [← z.dist_rescale hx, rescale_zero, ← mul_div_assoc, mul_one] at this
  exact this

variable {P : Zone → V 4 → V 4 → E}

lemma Bound.patch (b : Z.Bound α C (P Z)) (z : Z.OK) (ha : 0 ≤ α)
    (hc : Coherent P) (hx : x ∈ Z.set)
    (ct : ∀ y ∈ Z.set, ContDiffAt ℝ 0 (P Z x) y) :
    HB α 0 (Metric.ball 0 (1/512) ∩ (Z.rescale x) ⁻¹' Z.set)
      (P Z x ∘ Z.rescale x) (2^3 * C * 2^α) := by
  have c := b.nonneg ⟨_,hx⟩
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · exact (ct _ ht.2).comp t
      (contDiffAt_const.add ((contDiffAt_const (c := Z.l x)).smul contDiffAt_id))
  · rintro (_|_) hl t ⟨ht,ht'⟩
    · have d := z.dist_center hx ht
      refine (hc.value (z.smaller hx ht' (by linarith [z.pos hx])) _).trans ?_
      exact (mul_le_mul_of_nonneg_left (b.bound _ ht') (by norm_num)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) ha))
    · simp at hl
  · rintro l hl t ⟨ht,ht'⟩ s ⟨hs,hs'⟩
    simp only [Nat.le_zero, List.length_eq_zero_iff] at hl
    subst l
    have ds := z.dist_center hx hs
    have dt := z.dist_center hx ht
    have h := z.smaller hx hs' (by linarith [z.pos hx])
    have dle : dist (Z.rescale x t) (Z.rescale x s) ≤ Z.l (Z.rescale x s) / 64 := by
      refine (dist_triangle _ x _).trans ?_
      rw [dist_comm x]
      linarith [h.l, z.pos hx]
    have dr : dist (Z.rescale x t) (Z.rescale x s) / Z.l (Z.rescale x s) ≤ 2 * dist t s := by
      rw [z.dist_rescale hx, div_le_iff₀ (z.pos hs'), mul_right_comm 2]
      exact mul_le_mul_of_nonneg_right h.l dist_nonneg
    refine (hc.diff h _ _).trans ?_
    rw [mul_assoc _ (2^α), ← Real.mul_rpow (by norm_num) dist_nonneg, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (b.holder _ hs' _ ht' dle).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ratio_range dle).1 dr ha) c)

lemma of_patch {r : ℝ} (hr : 0 < r) (ha : 0 ≤ α) (z : Z.OK)
    (hc : Coherent P)
    (h : ∀ x ∈ Z.set, HB α 0 (Metric.ball 0 r ∩ (Z.rescale x) ⁻¹' Z.set)
      (P Z x ∘ Z.rescale x) C) :
    Z.Bound α ((1 + 9 / r ^ α)*C) (P Z) := by
  have hx0 (x) (hx : x ∈ Z.set) :
      (0 : V 4) ∈ Metric.ball 0 r ∩ (Z.rescale x) ⁻¹' Z.set :=
    ⟨Metric.mem_ball_self hr, by rwa [Set.mem_preimage, rescale_zero]⟩
  apply amplify hr ha z hc
  · intro x hx
    simpa only [Function.comp_apply, rescale_zero] using (h x hx).val 0 (hx0 x hx)
  · intro x hx y hy d
    let t := (Z.l x)⁻¹ • (y-x)
    have ty : Z.rescale x t = y := by
      rw [rescale, show Z.l x • t = y-x from smul_inv_smul₀ (z.pos hx).ne' _, add_sub_cancel]
    have td : dist t 0 = dist y x / Z.l x := by
      rw [eq_div_iff (z.pos hx).ne', mul_comm, ← z.dist_rescale hx, rescale_zero, ty]
    have n := (h x hx).diff t ⟨Metric.mem_ball.mpr (td.trans_lt d), by rwa [Set.mem_preimage, ty]⟩
      0 (hx0 x hx)
    simpa only [Function.comp_apply, rescale_zero, ty, td] using n

end

/-! ## Hyper-local criterion -/

def microSet (Z : Hy Zone) (x t : Hy (V 4)) :=
  Halo 0 t ∧ Ev (Z.rescale x t ∈ Z.set)

/-- Test the quantity at every center, on the infinitesimal patch after zooming by
the local length. -/
def Micro (Z : Hy Zone) (α : ℝ) (D : Hy ℝ) (Q : Hy (V 4 → V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ Z.set) →
    HC α 0 (microSet Z x) (Q x ∘ Z.rescale x) D

variable {Z : Hy Zone} {α : ℝ} {D : Hy ℝ} {P : Hy (Zone → V 4 → V 4 → E)}

lemma micro_of_bound (hz : Ev Z.OK) (ha : 0 ≤ α)
    (hc : Ev (Coherent P))
    (ct : Ev (∀ x ∈ Z.set, ∀ y ∈ Z.set, ContDiffAt ℝ 0 (P Z x) y))
    {C : ℝ} (hp : 0 < C) (b : Ev (Z.Bound α (C*|D|) (P Z))) :
    Micro Z α D (P Z) := by
  intro x hx
  apply (hc_halo_on_iff (s := (Z.rescale x) ⁻¹' Z.set)).mpr
  refine ⟨1/512, by norm_num, 2^3*C*2^α, by positivity, ?_⟩
  filter_upwards [hx,b,hz,hc,ct] with _ hx b z c t
  rw [mul_right_comm _ _ |D|, mul_assoc _ C]
  exact b.patch z ha c hx (t x hx)

lemma Micro.patch {Q : Hy (V 4 → V 4 → E)} (h : Micro Z α D Q) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧
      Ev (∀ x ∈ Z.set, HB α 0 (Metric.ball 0 r ∩ (Z.rescale x) ⁻¹' Z.set)
        (Q x ∘ Z.rescale x) (C*|D|)) := by
  by_contra hh
  obtain ⟨N,hN,hn⟩ := overspill
    (fun n => ¬ ∀ x ∈ Z.set,
      HB α 0 (Metric.ball 0 ((n : ℝ)+1)⁻¹ ∩ (Z.rescale x) ⁻¹' Z.set)
        (Q x ∘ Z.rescale x) (((n : ℝ)+1)*|D|))
    fun n => ev_not.mpr fun b => hh ⟨_, by positivity, _, by positivity, b⟩
  apply ev_not.mp hn
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨r,hr,C,_,b⟩ :=
    (hc_halo_on_iff (s := (Z.rescale x) ⁻¹' Z.set)).mp (h x hx)
  have N' : Near atTop ((N : ℕ) + (1 : ℝ)) :=
    hN.map (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [b, near_atTop.mp N' r⁻¹, near_atTop.mp N' C] with _ b h1 h2
  refine (b.mono (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))).subset ?_
  intro y hy
  refine ⟨Metric.ball_subset_ball ?_ hy.1, hy.2⟩
  exact (inv_le_inv₀ (by positivity) (inv_pos.mpr hr)).mpr h1 |>.trans (inv_inv r).le

lemma bound_of_micro (hz : Ev Z.OK) (ha : 0 ≤ α)
    (hc : Ev (Coherent P)) (h : Micro Z α D (P Z)) :
    ∃ C : ℝ, 0 < C ∧ Ev (Z.Bound α (C*|D|) (P Z)) := by
  obtain ⟨r,hr,c,hc',b⟩ := h.patch
  refine ⟨(1 + 9/r^α)*c, by positivity, ?_⟩
  filter_upwards [b,hz,hc] with _ b z hc
  rw [mul_assoc]
  exact of_patch hr ha z hc b

lemma micro_iff_bound (hz : Ev Z.OK) (ha : 0 ≤ α)
    (hc : Ev (Coherent P))
    (ct : Ev (∀ x ∈ Z.set, ∀ y ∈ Z.set, ContDiffAt ℝ 0 (P Z x) y)) :
    Micro Z α D (P Z) ↔ ∃ C : ℝ, 0 < C ∧ Ev (Z.Bound α (C*|D|) (P Z)) :=
  ⟨bound_of_micro hz ha hc, fun ⟨_, c, b⟩ => micro_of_bound hz ha hc ct c b⟩

lemma cd_xQty {u : V 4 → E} {n m : ℕ∞ω} {y : V 4} (Z : Zone) (x : V 4)
    (hu : ContDiffAt ℝ n u y) (hle : m + 2 ≤ n) : ContDiffAt ℝ m (Z.xQty u x) y := by
  have t := cd_jetTwo hu hle
  exact (contDiffAt_const.fun_smul t.fst).prodMk ((contDiffAt_const.fun_smul t.snd.fst).prodMk
    (contDiffAt_const.fun_smul t.snd.snd))

variable {u : Hy (V 4 → E)}

lemma micro_x_iff (hz : Ev Z.OK) (ha : 0 ≤ α)
    (hu : Ev (∀ x ∈ Z.set, ContDiffAt ℝ 2 u x)) :
    Micro Z α D (Z.xQty u) ↔ ∃ C : ℝ, 0 < C ∧ Ev (Z.BdX α (C*|D|) u) :=
  micro_iff_bound (P := fun z => z.xQty u) hz ha (.of_forall (coherent_xQty _))
    (hu.mono fun h x _ _ hy => cd_xQty _ x (h _ hy) le_rfl)

lemma micro_y_iff (hz : Ev Z.OK) (ha : 0 ≤ α)
    (hu : Ev (∀ x ∈ Z.set, ContDiffAt ℝ 0 u x)) :
    Micro Z α D (Z.yQty u) ↔ ∃ C : ℝ, 0 < C ∧ Ev (Z.BdY α (C*|D|) u) :=
  micro_iff_bound (P := fun z => z.yQty u) hz ha (.of_forall (coherent_yQty _))
    (hu.mono fun h _ _ _ hy => contDiffAt_const.fun_smul (h _ hy))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Zone
