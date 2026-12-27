module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Near

/-!
# Cohomology continuity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

variable {S : Series σ} {t : Stats C}

open scoped Topology

lemma Bank.saturate (w : Bank t X) {U} (u : A.Inv ∅ U) :
    ∃ T, A.Inv ∅ T ∧ U ≤ T ∧ t.r.size U = t.r.size T ∧ w.Liquid T.proj := by
  obtain ⟨T,h,r,l,d⟩ := w.sat U
  exact ⟨T, ⟨u.maps.mono (fun _ => d _)⟩, h,r,l⟩

variable {U : ℕ → Subobject X} {V : Subobject X}

lemma Closure.inv {w : Height t X} (h : Closure w U V)
    (u : ∀ i, A.Inv ∅ (U i)) : A.Inv ∅ V := by
  refine ⟨Supports.scalars_iff.mpr ?_⟩
  filter_upwards [eventually_countable_forall.mpr (fun i => Supports.scalars_iff.mp (u i).maps)]
    with s hs r hr
  exact Subobject.mapsTo_iff_le_pull.mpr (h.least fun i => ((hs i r hr).mono_right (h.le i)).le_pull)

lemma Intersection.inv {w : Height t X} (h : Intersection w U V)
    (u : ∀ i, A.Inv ∅ (U i)) : A.Inv ∅ V := by
  refine ⟨Supports.scalars_iff.mpr ?_⟩
  filter_upwards [eventually_countable_forall.mpr (fun i => Supports.scalars_iff.mp (u i).maps)]
    with s hs r hr
  exact h.greatest fun i => ((hs i r hr).mono_left (h.le i)).push_le

namespace Series.Exact

variable [Uncountable I] [S.Bond C] (ex : S.Exact t.r A)
include ex

private theorem dist_cut {U V} (u : A.Inv ∅ U) (v : A.Inv ∅ V) (le : U ≤ V)
    (j : ℤ) :
    dist (S.f t.e (A.quot U) j) (S.f t.e (A.quot V) j) ≤
      max (S.f t.e (A.grade U V) j) (S.f t.e (A.grade U V) (j+1)) := by
  have l := ex.grade_quot u v le
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(sub_le_iff_le_add.mpr (l.mid j)).trans (le_max_left ..),
    (sub_le_iff_le_add'.mpr (l.right j)).trans (le_max_right ..)⟩

/-! ### Increasing -/

section
variable (w : Bank t X) (h : Closure w.h U V)
    (hm : Monotone U) (u : ∀ i, A.Inv ∅ (U i))
    (hr : Tendsto (fun i => t.r.size (U i)) atTop (𝓝 (t.r X)))
include h hm u hr

private lemma up (j : ℤ) :
    Tendsto (fun i => S.f t.e (A.grade (U i) V) j) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have tiny : 0 < ε/3 := by positivity
  obtain ⟨K,k,b⟩ := ex.bessel_one w j _ tiny
  obtain ⟨n,hn⟩ := (((hr.const_sub (t.r X)).const_mul K).eventually
    (gt_mem_nhds (show K * (t.r X - t.r X) < ε/3 by simpa))).exists
  obtain ⟨T,g,le,e,lq⟩ := w.saturate (u n)
  change K * (t.r X - t.r.size (U n)) < ε/3 at hn
  rw [e, ← t.r_quot] at hn
  have v := h.inv u
  obtain ⟨L,-,c⟩ := S.f_bound t.e j
  filter_upwards [((h.continuity n T le e).const_mul L).eventually
    (gt_mem_nhds (show L * 0 < ε/3 by simpa)), eventually_ge_atTop n] with i hi ni
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (S.f_nonneg ..)]
  have p := ex.grade_push (u i) v (h.le i) g.proj j
  rw [Subobject.kernel_proj] at p
  have inc := inf_le_inf_right T (h.le i)
  have eq := le_antisymm ((t.fin X).size_mono inc)
    (((t.fin X).size_mono inf_le_right).trans (e.ge.trans
      ((t.fin X).size_mono (le_inf (hm ni) le))))
  refine lt_of_le_of_lt (p.trans (add_le_add
    (c (ex.valid.grade ((u i).inf g) (v.inf g))
      (t.small (by rw [t.r_grade inc, eq, sub_self])))
    (b lq g.proj ((u i).push g.proj) (v.push g.proj) (Subobject.push_mono _ (h.le i))))) ?_
  change L * t.e _ < ε/3 at hi
  linarith only [mul_le_mul_of_nonneg_left (t.size_le (V.push T.proj)) k, hi, hn]

lemma up_f (j : ℤ) :
    Tendsto (fun i => S.f t.e (A.quot (U i)) j) atTop (𝓝 (S.f t.e (A.quot V) j)) := by
  have g := ex.up w h hm u hr
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [((g j).max (g (j+1))).eventually
    (gt_mem_nhds (max_lt he he))] with i hi
  exact (ex.dist_cut (u i) (h.inv u) (h.le i) j).trans_lt hi
end

/-! ### Decreasing -/

lemma down_f {w : Height t X} (h : Intersection w U V)
    (u : ∀ i, A.Inv ∅ (U i)) (j : ℤ) :
    Tendsto (fun i => S.f t.e (A.quot (U i)) j) atTop (𝓝 (S.f t.e (A.quot V) j)) := by
  have v := h.inv u
  have g k : Tendsto (fun i => S.f t.e (A.grade V (U i)) k) atTop (𝓝 0) := by
    obtain ⟨K,-,c⟩ := S.f_bound t.e k
    have b := (h.height.const_sub (w.one V)).const_mul K
    rw [sub_self,mul_zero] at b
    refine squeeze_zero (fun i => S.f_nonneg ..) (fun i => ?_) b
    have le := h.le i
    have eq := h.full.trans (t.full_of_le le h.full).symm
    change _ ≤ K * (w.one V - _)
    rw [show w.one V = w.one (U i) + _ from w.drop _ le eq, add_sub_cancel_left]
    exact c (ex.valid.grade v (u i)) (t.small (by rw [t.r_grade le,eq,sub_self]))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [((g j).max (g (j+1))).eventually
    (gt_mem_nhds (max_lt he he))] with i hi
  rw [dist_comm]
  exact (ex.dist_cut v (u i) (h.le i) j).trans_lt hi

end Series.Exact
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
