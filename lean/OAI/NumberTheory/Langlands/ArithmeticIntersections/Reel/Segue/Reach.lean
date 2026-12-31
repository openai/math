module

public import OAI.NumberTheory.Langlands.BLine.PSH
import OAI.NumberTheory.Langlands.BLine.Limits
public import OAI.NumberTheory.Langlands.BLine.Avg

/-!
# Comparison when fees vanish gradually in the exterior

We use regularized limsup. A germ-dominating set at each boundary vertex
(e.g. a path into an exterior branch) suffices.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open BLine Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {y : BLine K} {D : Set K} {b : Box K}
/-- To compare at y it's enough to compare on D. -/
@[expose] def Reaches (D : Set K) (y : BLine K) : Prop :=
  ∀ {f g}, WPSHAt y f → WPSHAt y g → (∀ z ∈ D, f z ≤ g z) →
    BLine.extend f y ≤ BLine.extend g y

variable [IsAlgClosed K]

/-- Approach from any branch, or just by regular thickness. -/
lemma reaches_of_thick {r : ℝ} (hr : 0 < r)
    (h : ∃ᶠ v in 𝓝 y, r ≤ v.rad ∧ D ∈ v.cn) :
    Reaches D y := by
  intro f g hf hg e
  by_contra! lt
  obtain ⟨t,gt,lt⟩ := exists_between lt
  obtain ⟨v, ⟨r,d⟩,l,g',hf',hg'⟩ :=
    (h.and_eventually ((hf.radius_bound hr lt).and ((hg.upper t gt).and
      (hf.eventually.and hg.eventually)))).exists
  refine (l r).not_ge (?_ : BLine.extend f v ≤ t)
  exact le_trans (hf'.boundedAt.extend_mono hg'.boundedAt (mem_of_superset d e)) g'.le

lemma reaches_box (h : y ∈ b.set) : Reaches (pt ⁻¹' b.set) y :=
  fun hf hg e => hf.extend_mono_of_box hg h e

variable [CompleteSpace K]
variable {I : Type*} {U : Set (BLine K)} {x : K} {m : K → ℝ} {C : ℝ}

/-- The fees are bounded continuous, and paid for in subharmonicity of
the given m. They can be made uniformly cheap near each classical
exterior point by choosing a sufficiently large reserve i. Then for
some i, all fees are cheap at the center up to the average cost.

We express this for one (e.g. badly expensive) fee picked per i. -/
lemma cheap (F : Filter I) [F.NeBot] {spots : Set K}
    (op : IsOpen U) (hm : WPSHOn U m)
    (inD : D ⊆ pt ⁻¹' U) (bd : ∀ y ∈ b.bd, Reaches D y)
    (sub : b.set ⊆ U) (hx : pt x ∈ b.set)
    (dense : pt ⁻¹' U ⊆ closure spots)
    (fee : I → K → ℝ)
    (cont : ∀ i z, pt z ∈ U → ContinuousAt (fee i) z)
    (bound : ∀ i z, z ∈ spots → |fee i z| ≤ C)
    (psh : ∀ i, WPSHOn U (fun z => m z + fee i z))
    (outside : ∀ z ∈ D, ∀ η : ℝ, 0 < η → ∃ A ∈ 𝓝 z,
      ∀ᶠ i in F, ∀ y ∈ A, y ∈ spots → fee i y ≤ η)
    {ε : ℝ} (he : 0 < ε) :
    ∃ i, fee i x ≤ b.avg (BLine.extend m) (pt x) - m x + ε := by
  let w (p : I × K) := m p.2 + fee p.1 p.2
  let f (z : K) := limsup w (F ×ˢ 𝓝 z)
  have limit i z (hz : pt z ∈ U) (P : ℝ → Prop)
      (cl : IsClosed {r | P r}) (h : ∀ᶠ t in 𝓝 z, t ∈ spots → P (fee i t)) :
      P (fee i z) := by
    by_contra hn
    have nh := (cont i z hz) (cl.isOpen_compl.mem_nhds hn)
    obtain ⟨t, ⟨no, ok⟩, k⟩ := mem_closure_iff_nhds.mp (dense hz) _ (inter_mem nh h)
    exact no (ok k)
  have tame y (hy : y ∈ U) : ∃ M, ∀ᶠ p in F ×ˢ y.cn, |w p| ≤ M := by
    obtain ⟨M,h⟩ := (hm y hy).boundedAt
    use M + C
    filter_upwards [tendsto_snd.eventually (h.and
      ((tendsto_pt_cn y).eventually (op.eventually_mem hy)))] with p hp
    apply (abs_add_le ..).trans
    apply add_le_add hp.1
    exact limit p.1 _ hp.2 (fun r => |r| ≤ C)
      (isClosed_le continuous_id.abs continuous_const)
      (Eventually.of_forall fun _ => bound _ _)
  have bounds z (hz : pt z ∈ U) :
      IsBoundedUnder (· ≤ ·) (F ×ˢ 𝓝 z) w ∧
      IsCoboundedUnder (· ≤ ·) (F ×ˢ 𝓝 z) w := by
    obtain ⟨M,h⟩ := tame _ hz
    rw [cn_pt] at h
    exact ⟨isBoundedUnder_of_eventually_le (h.mono fun _ a => (abs_le.mp a).2),
      IsBoundedUnder.isCoboundedUnder_le
        (isBoundedUnder_of_eventually_ge (h.mono fun _ a => (abs_le.mp a).1))⟩
  have f_ok : WPSHOn U f := by
    intro y hy
    exact wpshAt_of_limsup (F := F) (op.mem_nhds hy) (Eventually.of_forall psh)
      (tame y hy)
      (fun _ hz _ lt => eventually_lt_of_limsup_lt lt (bounds _ hz).1)
      (fun _ hz _ lt => frequently_lt_of_lt_limsup (bounds _ hz).2 lt)
  have compare z (hz : z ∈ D) : f z ≤ m z := by
    refine le_of_forall_pos_le_add fun η hη => limsup_le_of_le (bounds _ (inD hz)).2 ?_
    obtain ⟨A,hA,e⟩ := outside z hz _ (half_pos hη)
    have t := (hm _ (inD hz)).upper_pt _ (lt_add_of_pos_right (m z) (half_pos hη))
    filter_upwards [tendsto_fst.eventually e, tendsto_snd.eventually t,
      tendsto_snd.eventually (continuous_pt.continuousAt.eventually
        (op.eventually_mem (inD hz))),
      tendsto_snd.eventually (eventually_eventually_nhds.mpr hA)] with p hp ht hu ha
    have : w p ≤ m z + η/2 + η/2 :=
      add_le_add ht.le (limit _ _ hu (fun r => r ≤ _) isClosed_Iic
        (ha.mono fun y hy => hp y hy))
    rwa [add_assoc, add_halves] at this
  have major : f x ≤ b.avg (BLine.extend m) (pt x) := by
    rw [← (f_ok _ (sub hx)).extend_pt]
    have := (f_ok.mono sub).extend_le_sum hx
    change _ ≤ b.avg _ _ at this
    refine this.trans (b.avg_le hx fun y hy => ?_)
    have h := sub (b.bd_subset hy)
    exact bd y hy (f_ok y h) (hm y h) compare
  have t : Tendsto (fun i => (i,x)) F (F ×ˢ 𝓝 x) :=
    tendsto_id.prodMk tendsto_const_nhds
  obtain ⟨i,h⟩ := (t.eventually (eventually_lt_of_limsup_lt
    (major.trans_lt (lt_add_of_pos_right _ he)) (bounds _ (sub hx)).1)).exists
  use i
  change m x + fee i x < _ at h
  linarith only [h]

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
