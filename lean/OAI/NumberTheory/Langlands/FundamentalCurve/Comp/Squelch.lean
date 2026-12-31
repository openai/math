module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Miss

/-! Minimizing asymptotic rank yields a least clear solution to any local reception tests. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Audit
open scoped Ac

variable {B : Base} [Venue B] {A D : B.R.Bundle}


open Filter _root_.Topology

/-- Predicate of tests. -/
abbrev Squelch (A : B.R.Bundle) := ∀ s : Span B, s.cuts A → Prop

namespace Squelch
variable (Q : Squelch A)

def Hear (x : A.Cut) := A.Clear x ∧ ∀ s z, Q s z → z ≤ s.sp A x

def cup : A.Cut := ⨅ x, ⨅ (_ : Hear Q x), x

lemma least {x} (h : Hear Q x) : cup Q ≤ x := iInf₂_le x h

structure Fading (f : Filter A.Cut) : Prop where
  cheap (c : ℝ) : 0 < c → ∀ᶠ x in f, Bill A x c
  dry (s z) : Q s z → ∀ c, 0 < c → ∀ᶠ x in f, gap z (s.sp A x) ≤ c

def hush : Filter A.Cut := ⨆ f, ⨆ (_ : Fading Q f), f

omit [Venue B] in
lemma hush_fades : Fading Q (hush Q) where
  cheap c p := eventually_iSup.mpr fun _ => eventually_iSup.mpr fun h => h.cheap c p
  dry s z i c p := eventually_iSup.mpr fun _ => eventually_iSup.mpr fun h => h.dry s z i c p

omit [Venue B] in
lemma limit (a : A.Neutral) {x} (h : Hear Q x) : pure x ≤ hush Q := by
  refine le_iSup₂_of_le (pure x) ?_ le_rfl
  refine ⟨fun c p => eventually_pure.mpr (((clear_iff a _).mp h.1).weaken p.le),
    fun s z i c p => eventually_pure.mpr ((gap_eq_zero.mpr (h.2 s z i)).trans_le p.le)⟩

lemma meet (a : A.Neutral) :
    Tendsto (fun x : A.Cut × A.Cut => x.1 ⊓ x.2) (hush Q ×ˢ hush Q) (hush Q) := by
  unfold Tendsto
  refine le_iSup₂_of_le _ ?_ le_rfl
  have h := hush_fades Q
  refine ⟨fun c p => eventually_map.mpr ?_,fun s z i c p => eventually_map.mpr ?_⟩
  · have u := h.cheap (c/2) (by positivity)
    filter_upwards [tendsto_fst.eventually u,tendsto_snd.eventually u] with x l r
    exact (bill_inf a.nonpos l r).weaken (by linarith)
  · have u := (h.cheap (c/4) (by positivity)).and (h.dry s z i (c/4) (by positivity))
    filter_upwards [tendsto_fst.eventually u,tendsto_snd.eventually u] with x l r
    exact (miss_meet a l.1 r.1 s z).trans (by linarith [l.2,r.2])

def floor := liminf rk (hush Q)

lemma active (a : A.Neutral) : (hush Q).NeBot :=
  have h : Hear Q ⊤ := ⟨a.isRankSub_clear.top_mem,fun s _ _ => by rw [s.top]; exact le_top⟩
  (NeBot.mono inferInstance (limit Q a h))

lemma lower {b} (l : b < floor Q) : ∀ᶠ x in hush Q, b < rk x :=
  eventually_lt_of_lt_liminf l ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => rk_nonneg _)⟩

lemma witness (a : A.Neutral) : ∃ x, Hear Q x ∧ rk x = floor Q := by
  have := active Q a
  let r := floor Q
  let g := comap rk (𝓝 r) ⊓ hush Q
  have gh : g ≤ hush Q := inf_le_right
  have tends : Tendsto rk g (𝓝 r) := tendsto_iff_comap.mpr inf_le_left
  have cluster : MapClusterPt r (hush Q) rk :=
    MapClusterPt.liminf (IsBoundedUnder.isCoboundedUnder_ge
      ⟨rk (⊤ : A.Cut), eventually_map.mpr (Eventually.of_forall fun _ => rk_mono le_top)⟩)
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => rk_nonneg _)⟩
  have : g.NeBot := neBot_inf_comap_iff_map'.mpr cluster
  have ca : Cauchy g := by
    refine ⟨this, Metric.uniformity_basis_dist.ge_iff.mpr ?_⟩
    intro ε p
    have l := ((meet Q a).mono_left (prod_mono gh gh)).eventually
      (lower Q (show r - ε/4 < _ by unfold r; linarith))
    have u : ∀ᶠ x in g, rk x < r + ε/4 := tends.eventually (gt_mem_nhds (by linarith))
    change ∀ᶠ x in g ×ˢ g, dist x.1 x.2 < _
    filter_upwards [l,tendsto_fst.eventually u,tendsto_snd.eventually u] with x i j k
    rw [dist_eq_rdist,rdist,gap,gap,inf_comm x.2]
    linarith
  obtain ⟨x,conv⟩ := cauchy_iff_exists_le_nhds.mp ca
  refine ⟨x, ?_, tendsto_nhds_unique ((continuous_rk.tendsto x).mono_left conv) tends⟩
  have fades := hush_fades Q
  constructor
  · have b (c : ℝ) (p : 0 < c) : Bill A x c :=
      (closed_bill _ _).mem_of_tendsto (show Tendsto id g (𝓝 x) by simpa) ((fades.cheap c p).filter_mono gh)
    apply (clear_iff a _).mpr
    have rat := (b _ zero_lt_one).rat
    exact (bill_iff rat).mpr (le_of_forall_gt_imp_ge_of_dense fun c p => (b c p).bound)
  intro s z i
  have continuous : Continuous fun x => gap z (s.sp A x) :=
    continuous_gap.comp (continuous_const.prodMk (s.place.canSpec.continuous_sp ..))
  apply gap_eq_zero.mp
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense ?_) (gap_nonneg ..)
  intro c p
  exact le_of_tendsto ((continuous.tendsto x).mono_left conv) ((fades.dry s z i c p).filter_mono gh)

lemma attained (a : A.Neutral) : Hear Q (cup Q) ∧ rk (cup Q) = floor Q := by
  obtain ⟨x,h,e⟩ := witness Q a
  have y : x ≤ cup Q := by
    refine le_iInf₂ fun z k => ?_
    have p : Tendsto (fun u : A.Cut × A.Cut => u.1 ⊓ u.2) (pure (x,z)) (hush Q) := by
      rw [←prod_pure_pure]
      exact (meet Q a).mono_left (prod_mono (limit Q a h) (limit Q a k))
    apply inf_eq_left.mp
    apply eq_of_le_of_rk_ge inf_le_left
    by_contra! c
    have := eventually_pure.mp (p.eventually (lower Q (c.trans_eq e)))
    exact lt_irrefl _ this
  rw [le_antisymm (least Q h) y]; exact ⟨h,e⟩

lemma solves (a : A.Neutral) : Hear Q (cup Q) := (attained Q a).1

lemma cap (a : A.Neutral) {ι : Type*} (f : Filter ι) [f.NeBot] (x : ι → A.Cut) {r : ℝ}
    (b : ∀ c : ℝ, 0 < c → ∀ᶠ i in f, Bill A (x i) c)
    (d : ∀ s z, Q s z → ∀ c : ℝ, 0 < c → ∀ᶠ i in f, gap z (s.sp A (x i)) ≤ c)
    (k : ∀ᶠ i in f, rk (x i) ≤ r) :
    rk (cup Q) ≤ r := by
  have v : Fading Q (map x f) := ⟨fun c p => eventually_map.mpr (b c p),
    fun s z w c p => eventually_map.mpr (d s z w c p)⟩
  have u : Tendsto x f (hush Q) := le_iSup₂_of_le _ v le_rfl
  rw [(attained Q a).2]
  by_contra! l
  obtain ⟨_,lo,hi⟩ := ((u.eventually (lower Q l)).and k).exists
  exact lo.not_ge hi

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Squelch
