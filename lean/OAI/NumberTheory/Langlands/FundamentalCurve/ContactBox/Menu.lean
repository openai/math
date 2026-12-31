module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Glued
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Grid
import Mathlib.MeasureTheory.Integral.Indicator
/-!
# Finite pricing for gluing

Passive prices rounded to a mesh. To show gluing it suffices to check on these.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open MeasureTheory Filter Topology LocalLaw

/-- Active axis, widths and prices with resolution. -/
structure Menu (I : Type*) where
  i : I
  w : I → ℝ
  z : I → ℝ
  widths : ∀ i, 0 < w i
  prices : ∀ i, 0 < z i
  n : ℕ

namespace Menu

variable {I : Type*} [Fintype I] (m : Menu I)

abbrev Bid := I → Fin (m.n + 2)

open Classical in
def rest := Finset.univ.erase m.i
@[simp] lemma mem_rest {j} : j ∈ m.rest ↔ j ≠ m.i := by simp [rest]

def step (j) := m.w j / (m.n + 1 : ℝ)

def lo (b : m.Bid) (j) := (b j).val * m.step j
def hi (b : m.Bid) (j) := m.lo b j + m.step j

def cost (b : m.Bid) := ∑ j ∈ m.rest, m.z j * m.lo b j

def H := m.z m.i * m.w m.i
def margin := ∑ j ∈ m.rest, m.z j * m.w j
def inside (M : ℝ) := Set.Ioo (m.margin + M) m.H

variable {L : Type*} [Lattice L] [BoundedOrder L] (axis : I → ℝ → L)

def flag (b : m.Bid) : L := m.rest.inf fun j => axis j (m.hi b j)

open Classical

def base (t : ℝ) : L := Finset.univ.sup fun b =>
  m.flag axis b ⊓ axis m.i ((t - m.cost b) / m.z m.i)

def clip (M : ℝ) (p : L → L) (t : ℝ) :=
  p (m.base axis t) ⊔ m.base axis (t-M)

def Glue [Ranked L] (M : ℝ) (p q : L → L) : Prop :=
  Glued (m.inside M) M (gap (⊤ : L) ⊥ / m.H)
    (fun t s => gap (m.clip axis M p t) (m.base axis s))
    (fun t s => gap (m.clip axis M q t) (m.base axis s))
    (fun t s => gap (m.clip axis M p t) (m.clip axis M q s))

omit [Fintype I] in
lemma step_pos (j) : 0 < m.step j := div_pos (m.widths _) (by positivity)

omit [Fintype I] in
lemma lo_last (j) : m.lo (fun _ => Fin.last _) j = m.w j := by
  simp [lo,step,mul_div_cancel₀,show (m.n+1 : ℝ) ≠ 0 by positivity]

lemma active_add (f : I → ℝ) : f m.i + ∑ j ∈ m.rest, f j = ∑ j, f j :=
  Finset.add_sum_erase _ _ (Finset.mem_univ _)

open Set

private def event (t : ℝ) : Set (I → ℝ) :=
  ⋃ b ∈ Finset.univ, (⋂ j ∈ m.rest, ray j (m.hi b j)) ∩ ray m.i ((t - m.cost b) / m.z m.i)

private lemma upper (t) : UpperEvent (m.event t) :=
  .biUnion_finset (fun _ => .inter (.biInter_finset (fun _ => ray_upper ..) _) (ray_upper ..)) _

private lemma event_iff (x t) :
    x ∈ m.event t ↔ ∃ b, (∀ j ∈ m.rest, -x j ≤ m.hi b j) ∧
      -t ≤ m.z m.i * x m.i - m.cost b := by
  have he b : -((t - m.cost b) / m.z m.i) ≤ x m.i ↔
      -t ≤ m.z m.i * x m.i - m.cost b := by
    rw [← neg_div,div_le_iff₀ (m.prices _)]
    constructor <;> intro <;> linarith
  simp only [event,ray,mem_iUnion,mem_inter_iff,mem_iInter,mem_ofPred_eq,he,
    Finset.mem_univ,exists_const]
  refine exists_congr fun b => and_congr ?_ Iff.rfl
  exact forall_congr' fun j => forall_congr' fun _ => neg_le

private lemma outer {x t} (h : x ∈ Icc (-m.w) 0) (hx : -t ≤ ∑ j, m.z j * x j) :
    x ∈ m.event t := by
  have pos j := m.step_pos j
  let f j := -x j / m.step j
  have fl j := Nat.floor_le (show 0 ≤ f j from
    div_nonneg (neg_nonneg.mpr (h.2 j)) (pos j).le)
  have hi j : (⌊f j⌋₊ : ℝ) ≤ m.n + 1 := by
    refine (fl j).trans ((div_le_iff₀ (pos j)).mpr ?_)
    calc
      -x j ≤ m.w j := neg_le.mp (h.1 j)
      _ = _ := by simpa [lo] using (m.lo_last j).symm
  let b : m.Bid := fun j => ⟨⌊f j⌋₊, Nat.lt_succ_of_le (by exact_mod_cast hi j)⟩
  refine (m.event_iff ..).mpr ⟨b, fun j _ => ?_, ?_⟩
  · rw [Menu.hi,lo,← add_one_mul]
    exact ((div_lt_iff₀ (pos j)).mp (Nat.lt_floor_add_one (f j))).le
  rw [← m.active_add] at hx
  rw [cost, sub_eq_add_neg,← Finset.sum_neg_distrib]
  refine hx.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left
    (le_neg.mp ((le_div_iff₀ (pos j)).mp (fl j))) (m.prices j).le

private lemma inner {x t} (hx : x ∈ m.event t) :
    -t ≤ (∑ j, m.z j * x j) + ∑ j ∈ m.rest, m.z j * m.step j := by
  obtain ⟨b,hb,h⟩ := (m.event_iff ..).mp hx
  rw [← m.active_add,add_assoc,← Finset.sum_add_distrib]
  rw [cost, sub_eq_add_neg,← Finset.sum_neg_distrib] at h
  refine h.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
  rw [← mul_neg,← mul_add]
  exact mul_le_mul_of_nonneg_left (by specialize hb j hj; rw [hi] at hb; linarith) (m.prices j).le

def refining (n : ℕ) : Menu I := { m with n := n }

private lemma eventually_iff (x) (hx : x ∈ Icc (-m.w) 0) (t) :
    ∀ᶠ n in atTop, x ∈ (m.refining n).event t ↔ -t ≤ ∑ j, m.z j * x j := by
  have ht : Tendsto (fun n => (∑ j, m.z j * x j) +
      ∑ j ∈ m.rest, m.z j * (m.refining n).step j)
      atTop (𝓝 (∑ j, m.z j * x j)) := by
    have qs j : Tendsto (fun n => m.z j * (m.refining n).step j) atTop (𝓝 0) := by
      simp only [step, refining,← mul_div_assoc]
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using ((tendsto_const_nhds (x := ∑ j, m.z j * x j)).add
      (tendsto_finsetSum m.rest fun j _ => qs j))
  rcases le_or_gt (-t) (∑ j, m.z j * x j) with h|h
  · exact .of_forall fun n => iff_of_true ((m.refining n).outer hx h) h
  filter_upwards [ht.eventually (gt_mem_nhds h)] with n hn
  exact iff_of_false (fun h => hn.not_ge ((m.refining n).inner h)) h.not_ge

end Menu

namespace Menu

variable {I D : Type} [Group D] [TopologicalSpace D] [Fintype I]
  (m : Menu I) (B : Box D m.w)

open Classical Set
open scoped symmDiff
attribute [local instance 10] Ranked.metricSpace RankMetric.topologicalLattice

private lemma base_eq {w} (B : Box D w) (t) :
    B.cube.cut (m.event t) = m.base B.axis t := by
  rw [event,B.cube.cut_biUnion_finset (fun _ =>
    .inter (.biInter_finset (fun _ => ray_upper ..) _) (ray_upper ..)), base]
  refine Finset.sup_congr rfl fun b _ => ?_
  rw [B.cube.cut_inter (.biInter_finset (fun _ => ray_upper ..) _) (ray_upper ..),
      B.cube.cut_biInter_finset (fun _ => ray_upper ..)]
  rfl

private lemma base_lim (t) :
    Tendsto (fun n => (m.refining n).base B.axis t) atTop (𝓝 (B.level m.z t)) := by
  let s := {x : I → ℝ | -t ≤ ∑ j, m.z j * x j}
  have hs : UpperEvent s :=
    ⟨measurableSet_le measurable_const (by fun_prop), fun _ _ h hx =>
      hx.trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (m.prices j).le)⟩
  simp_rw [← base_eq]
  refine tendsto_cut B.cube hs (fun n => (m.refining n).upper t) le_rfl ?_
  rw [← measure_empty (μ := B.cube.law)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ .empty
    (fun n => ((m.refining n).upper t).meas.symmDiff hs.meas)
  rw [B.cube_law]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  filter_upwards [m.eventually_iff x hx t] with n hn
  simp [mem_symmDiff,s,hn]

private lemma clip_lim (l) (M t) :
    Tendsto (fun n => (m.refining n).clip B.axis M (B.tests l).img t)
      atTop (𝓝 (B.clip m.z l M t)) := by
  have h : LipschitzWith 1 (B.tests l).img := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one,one_mul,dist_eq_rdist,dist_eq_rdist]
    exact add_le_add ((B.tests l).gap_img_le ..) ((B.tests l).gap_img_le ..)
  exact ((h.continuous.tendsto _).comp (m.base_lim B t)).sup_nhds (m.base_lim B (t-M))

theorem to_clip (l r) (M)
    (h : ∀ n, (m.refining n).Glue B.axis M (B.tests l).img (B.tests r).img) :
    Glued (Box.inside m.w m.z m.i M) M (B.units m.z m.i)
      (fun t s => gap (B.clip m.z l M t) (B.level m.z s))
      (fun t s => gap (B.clip m.z r M t) (B.level m.z s))
      (fun t s => gap (B.clip m.z l M t) (B.clip m.z r M s)) := by
  have he : Box.inside m.w m.z m.i M = m.inside M := by
    rw [Box.inside,← m.active_add,add_sub_cancel_left]
    rfl
  rw [he]
  unfold Glue at h
  change ∀ n, Glued (m.inside M) M (gap (⊤ : B.L) ⊥ / m.H) _ _ _ at h
  refine Glued.limit (F := atTop) (.of_forall h) ?_ (fun t s =>
    (continuous_gap.tendsto _).comp ((m.clip_lim B l M t).prodMk_nhds (m.base_lim B s))) (fun t s =>
    (continuous_gap.tendsto _).comp ((m.clip_lim B r M t).prodMk_nhds (m.base_lim B s))) (fun t s =>
    (continuous_gap.tendsto _).comp ((m.clip_lim B l M t).prodMk_nhds (m.clip_lim B r M s)))
  simp [gap,rk_bot,Box.units,H]

theorem box_glue {w} (B : Box D w) (hw : ∀ i, 0 < w i)
    (h : ∀ (m : Menu I), m.w = w → ∀ (M), 0 ≤ M →
      ∀ (S T : Set I), S ∩ T ⊆ {m.i} → ∀ (l r : List (Label D I)),
        (∀ p ∈ l, p.i ∈ S ∧ p.j ∈ S ∧ p.i ≠ p.j) →
        (∀ p ∈ r, p.i ∈ T ∧ p.j ∈ T ∧ p.i ≠ p.j) →
      m.Glue B.axis M (B.tests l).img (B.tests r).img) :
    B.Glue := by
  intro z hz i M hm S T hd l r hl hr
  let m : Menu I := ⟨i,w,z,hw,hz,0⟩
  obtain ⟨μ,ν,a,b,g⟩ := m.to_clip B l r M (fun n => h _ rfl M hm S T hd l r hl hr)
  exact ⟨μ,ν,⟨a.prob,a.ae,a.call⟩,⟨b.prob,b.ae,b.call⟩,g⟩

end Menu
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
