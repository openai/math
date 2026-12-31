module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Optic.Zoom

/-! Pointwise magnified peaks, relative to the radial tip. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

namespace Optic

open Filter Topology _root_.MeasureTheory Bose NNReal

variable {ι : Type}

def level (n : ℕ) (x : Mom ι) : Request ι → ℝ
  | .mark c h => h - c * rad x
  | .edge d h => T n * (d.val x + h)

def wall (n : ℕ) (x : Mom ι) (t : Dir ι × ℝ) :=
  T n * (t.1.val x - t.2)

def top (B : Bundle ι) (x : Mom ι) :=
  max B.base (B.h - B.c * rad x)

def regular (P : Plot ι) (a : ℝ) (x : Mom ι) :=
  rad x ≠ a ∧ ∀ t : Tests P, t.val.1.val x ≠ t.val.2

variable [Fintype ι]

theorem cash_continuous (a : ℝ) (D : Stock ι) (n) : Continuous (cash a D n) := by
  have h (e : AffineEnd (Mom ι)) : Continuous (aff e) :=
    (continuous_const.inner continuous_id').add continuous_const
  unfold cash Scalar.peak
  apply Continuous.sub _ (h _)
  exact Continuous.finset_sup'_apply _ (fun _ _ => h _)

theorem level_eq (n) (x : Mom ι) (q : Request ι) :
    z n * (aff (liftReq n q) x - rad x) = level n x q := by
  have hn := T_pos n
  cases q <;>
    simp only [liftReq,aff,inner_ray,inner_add_left,real_inner_smul_left,inner_axis,level,z] <;>
    field_simp <;> ring

variable (a : ℝ)

def bar (D : Stock ι) (n) (x : Mom ι) :=
  z n * (cash a D n x + a - rad x)

theorem bar_le (D : Stock ι) (n) (x) (y) :
    bar a D n x ≤ y ↔ z n * (a-rad x) ≤ y ∧ ∀ j, level n x (D.want j) ≤ y := by
  have h : aff (root a) x = a := by simp [root,aff]
  rw [bar,cash,h,sub_add_cancel]
  simp only [← level_eq, ← le_div_iff₀' (z_pos _), sub_le_iff_le_add, Scalar.peak_le_iff,h]
  rfl

theorem bar_cons (D : Stock ι) (q) (n) (x) :
    bar a (D.cons q) n x = max (bar a D n x) (level n x q) := by
  refine eq_of_forall_ge_iff (fun y => ?_)
  rw [bar_le,max_le_iff,bar_le]
  simp only [Stock.cons,Option.forall,Option.elim_none,Option.elim_some]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem bar_stock (B : Bundle ι) (n) (x) (y) :
    bar a (stock B) n x ≤ y ↔
      top B x ≤ y ∧ z n * (a-rad x) ≤ y ∧ ∀ t : Tests B.plot, wall n x t ≤ y := by
  have h : bar a (stock B) n x =
      max (top B x) (bar a (facets B.plot) n x) := by
    simp only [stock,bar_cons,level,top,NNReal.coe_zero,zero_mul,sub_zero]
    rw [max_comm, max_comm (bar ..), ← max_assoc]
  rw [h,max_le_iff,bar_le]
  simp only [wall,sub_eq_add_neg,facets,level]

theorem under (B : Bundle ι) (n) (x) :
    B.base ≤ bar a (stock B) n x ∧ z n * (a-rad x) ≤ bar a (stock B) n x := by
  obtain ⟨h,k,-⟩ := (bar_stock a B n x _).mp le_rfl
  exact ⟨(le_max_left ..).trans h,k⟩

variable {a} (B : Bundle ι) {x : Mom ι}

theorem bar_in (h : x ∈ B.plot.region a) :
    ∀ᶠ n in atTop, bar a (stock B) n x = top B x := by
  have root_lt : a < rad x := h.1
  have w : ∀ᶠ n in atTop, ∀ t : Tests B.plot, wall n x t ≤ top B x := by
    refine eventually_all.mpr fun t => ?_
    exact (T_lim.atTop_mul_const_of_neg
      (sub_neg.mpr (h.2 _ _ (List.mem_toFinset.mp t.property)))).eventually (eventually_le_atBot _)
  filter_upwards [w,(z_lim.atTop_mul_const_of_neg (sub_neg.mpr root_lt)).eventually
    (eventually_le_atBot (top B x))] with n v u
  exact le_antisymm ((bar_stock ..).mpr ⟨le_rfl,u,v⟩) ((bar_stock ..).mp le_rfl).1

theorem bar_out (reg : regular B.plot a x) (h : x ∉ B.plot.region a) (c : ℝ) :
    ∀ᶠ n in atTop, c ≤ bar a (stock B) n x := by
  rcases reg.1.lt_or_gt with r|r
  · filter_upwards [(z_lim.atTop_mul_const (sub_pos.mpr r)).eventually
      (eventually_ge_atTop c)] with n hn
    exact hn.trans (under ..).2
  · have k : ∃ t : Tests B.plot, t.val.2 < t.val.1.val x := by
      by_contra! k
      apply h
      refine ⟨r,fun d b hm => ?_⟩
      let t : Tests B.plot := ⟨(d,b), List.mem_toFinset.mpr hm⟩
      exact lt_of_le_of_ne (k t) (reg.2 t)
    obtain ⟨t,lt⟩ := k
    filter_upwards [(T_lim.atTop_mul_const (sub_pos.mpr lt)).eventually (eventually_ge_atTop c)]
      with n hn
    exact hn.trans (((bar_stock a B n x _).mp le_rfl).2.2 t)

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
