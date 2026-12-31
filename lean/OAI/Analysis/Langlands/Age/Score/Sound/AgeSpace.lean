module

public import OAI.Analysis.Langlands.Age.Laws
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.Analysis.Langlands.Age.Profile
import Mathlib.Topology.UrysohnsLemma

/-!
# Localizing signed tests with ages

Here we do not require Lie group structure or any density of smooth
coefficients, only regularity and the uniqueness of continuous kernels.

If two points could not be distinguished by any age continuous at
both points, translation would give an a.e. relation between two
shifts of *every* age. But then the dual combination of translations
would give continuous kernels vanishing against every age signal.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age.Score.Sound

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {M : Score G} (h : M.Sound)

include h

private lemma shifts [T2Space G] {x y : TimeGroup G} (ne : x ≠ y)
    {a b : ℝ} (ha : 0 < a) :
    ∃ (f : Age G) (t : TimeGroup G), ContinuousAt f.sig (t*x) ∧ ContinuousAt f.sig (t*y) ∧
      a * f.sig (t*x) ≠ b * f.sig (t*y) := by
  by_contra! hh
  obtain ⟨u,u0,u1,ub⟩ := exists_continuous_zero_one_of_isCompact
    (s := {y⁻¹}) (t := {x⁻¹}) isCompact_singleton isClosed_singleton
    (by simpa using ne.symm)
  have ker : M.Kernel 0 (fun z => a * u (z*x⁻¹) - b * u (z*y⁻¹)) := by
    refine ⟨by fun_prop, ?_, ?_⟩
    · refine ⟨|a| + |b|, fun z => (abs_sub ..).trans (add_le_add ?_ ?_)⟩ <;>
        rw [abs_mul, abs_of_nonneg (ub _).1] <;>
        exact mul_le_of_le_one_right (abs_nonneg _) (ub _).2
    intro f
    simp only [map_zero, inner_zero_right, mul_sub]
    have hi (c : ℝ) (p) :
        Integrable (fun z => f.sig z * (c * u (z*p⁻¹))) (kappa G) :=
      f.regular.integrable.mul_bdd (c:=|c|)
        (by apply Continuous.aestronglyMeasurable; fun_prop)
        (.of_forall fun z => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ub _).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (ub _).2)
    rw [integral_sub (hi ..) (hi ..),
        ← integral_mul_right_eq_self _ x,
        ← integral_mul_right_eq_self (fun z => f.sig z * (b * u (z*y⁻¹))) y,
        eq_comm, sub_eq_zero]
    apply integral_congr_ae
    have e p := (measurePreserving_mul_right _ p).quasiMeasurePreserving.ae f.regular.ae_cont
    filter_upwards [e x,e y] with t hx hy
    simp only [mul_inv_cancel_right]
    linear_combination u t * hh f t hx hy
  have w := congrFun (h.Kernel_unique ker (.of_null M.null_zero)) 1
  have e0 : u y⁻¹ = 0 := u0 (mem_singleton _)
  have e1 : u x⁻¹ = 1 := u1 (mem_singleton _)
  simp [e0,e1,ha.ne'] at w

variable [T2Space G]

private lemma separate {x y : TimeGroup G} (ne : x ≠ y) :
    ∃ f : Age G, ContinuousAt f.sig x ∧ ContinuousAt f.sig y ∧
      0 < f.sig x ∧ f.sig y < 0 := by
  let g := Age.barrier G
  have cg : Continuous g.sig := by
    simp only [g, show (Age.barrier G).sig = _ from funext sig_barrier]
    fun_prop
  obtain ⟨f,t,cx,cy,neq⟩ := h.shifts (b := g.sig x) ne
    (show 0 < g.sig y by simp [g,Real.exp_pos])
  let a := f.left t⁻¹
  have eqn : a.sig = (fun z => f.sig (t*z)) := by funext; simp [a,sig_left]
  have ax : ContinuousAt a.sig x := by rw [eqn]; exact cx.comp (by fun_prop)
  have ay : ContinuousAt a.sig y := by rw [eqn]; exact cy.comp (by fun_prop)
  let d := g.sig y * a.sig x - g.sig x * a.sig y
  have nd : d ≠ 0 := sub_ne_zero.mpr (by rw [eqn]; exact neq)
  let w := (g.sig x + g.sig y) • a + (-(a.sig x + a.sig y)) • g
  refine ⟨d • w, ?_, ?_, ?_, ?_⟩
  · simp only [w,sig_smul,sig_add]
    exact ((ax.const_smul _).add (cg.continuousAt.const_smul _)).const_smul _
  · simp only [w,sig_smul,sig_add]
    exact ((ay.const_smul _).add (cg.continuousAt.const_smul _)).const_smul _
  · refine (sq_pos_of_ne_zero nd).trans_eq ?_
    simp only [w,d,sig_smul,sig_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (sq_pos_of_ne_zero nd))
    simp only [w,d,sig_smul,sig_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- Separate a compact set with an age continuous at a chosen
point. -/
theorem positive_off_compact {x : TimeGroup G} {s} (cs : IsCompact s) (ns : x ∉ s) :
    ∃ f : Age G, ContinuousAt f x ∧ 0 < f x ∧ ∀ y ∈ s, f y ≤ 0 := by
  refine cs.induction_on ?_ ?_ ?_ ?_
  · obtain ⟨f,-,c,le,-⟩ := h.barrier
    have pos : 0 < (Age.barrier G) x := by
      rw [Age.apply_eq,sig_barrier]
      exact mul_pos (inv_pos.mpr (rt_pos _)) (Real.exp_pos _)
    exact ⟨f,c.continuousAt,pos.trans_le (le x),by simp⟩
  · rintro s t st ⟨f,c,p,n⟩
    exact ⟨f,c,p,fun y hy => n y (st hy)⟩
  · rintro s t ⟨f,c,p,n⟩ ⟨g,d,q,m⟩
    exact ⟨f ⊓ g,c.min d,lt_min p q,fun y hy =>
      hy.elim (fun a => min_le_of_left_le (n y a)) (fun a => min_le_of_right_le (m y a))⟩
  intro y hy
  obtain ⟨f,c,d,p,n⟩ := h.separate (show x ≠ y by rintro rfl; contradiction)
  refine ⟨{z | f.sig z < 0},mem_nhdsWithin_of_mem_nhds (d (gt_mem_nhds n)),
    f,?_,?_,?_⟩
  · rw [show ⇑f = _ from funext (Age.apply_eq f)]
    exact (continuous_rt.continuousAt.inv₀ (rt_pos x).ne').mul c
  · rw [Age.apply_eq]; exact mul_pos (inv_pos.mpr (rt_pos _)) p
  · intro z hz
    rw [Age.apply_eq]
    exact (mul_neg_of_pos_of_neg (inv_pos.mpr (rt_pos _)) hz).le

/-- If a kernel tests nonnegatively on all ages between zero and a
continuous compact age, then it is nonnegative on that age's open
set of positivity. -/
theorem nonneg_on_age {f g : Age G} (hf : 0 ≤ f) (cf : Continuous f)
    (sf : f.Compact) (tg : M.Test g)
    (pair : ∀ a : Age G, 0 ≤ a → a ≤ f → 0 ≤ M.I a g)
    (x : TimeGroup G) (hx : 0 < f x) : 0 ≤ M.r g x := by
  by_contra! hh
  obtain ⟨w,cw,pw,e⟩ := h.positive_off_compact (x := x)
    (sf.hasCompactSupport.isCompact.inter_right (isClosed_le continuous_const (M.continuous_r g)))
    (fun hy => hh.not_ge hy.2)
  let a := f ⊓ (w ⊔ 0)
  have an : 0 ≤ a := le_inf hf le_sup_right
  have v := pair a an inf_le_left
  rw [tg.I] at v
  let p y := -(a y * M.r g y)
  have pos : 0 ≤ p := fun y => neg_nonneg.mpr (by
    rcases (an y).eq_or_lt with zero|nz
    · change 0 = a y at zero
      rw [← zero,zero_mul]
    refine mul_nonpos_of_nonneg_of_nonpos nz.le ?_
    change 0 < min (f y) (max (w y) 0) at nz
    rw [lt_min_iff] at nz
    have n : 0 < w y := (lt_max_iff.mp nz.2).resolve_right (lt_irrefl _)
    by_contra! bad
    exact n.not_ge (e y ⟨subset_tsupport _ nz.1.ne',bad.le⟩))
  have cp : ContinuousAt p x :=
    ((cf.continuousAt.min (cw.max continuousAt_const)).mul
      (M.continuous_r g).continuousAt).neg
  have px : 0 < p x :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (show 0 < a x from
      lt_min hx (lt_max_of_lt_left pw)) hh)
  have pi : ∫ y, p y ∂kappa G = 0 := by
    refine le_antisymm ?_ (integral_nonneg pos)
    unfold p
    rwa [integral_neg,neg_nonpos]
  have pos_measure : 0 < kappa G {y | p y ≠ 0} :=
    Measure.measure_pos_of_mem_nhds _ (cp (compl_singleton_mem_nhds px.ne'))
  apply pos_measure.ne'
  exact ae_iff.mp ((integral_eq_zero_iff_of_nonneg pos (tg.integrable_r a).neg).mp pi)

end OAI.Analysis.Langlands.Age.Score.Sound
