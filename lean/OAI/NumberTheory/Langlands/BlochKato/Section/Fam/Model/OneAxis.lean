module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Ops
import OAI.NumberTheory.Langlands.BlochKato.Patch
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Polar

/-!
# Changes along one axis

For a change M ≤ N along the horizontal axis, the vertical charge
doesn't change, and χ's response to a centered twist can only increase.
Reason: by principal equivalence make the twist relative and effective
of arbitrarily small vertical degree; then it is disjoint from the
change.

In particular if N has finite χ, it is admissible as soon as M is.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model

open Transverse Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [F.Sound] [AxisAPI]
  {M N : F.Model} {i : Bool} {a : B.Axis}

private lemma vertical_aux (h : LeOff (B.axis i a) M N) :
    M.charges (!i) ≤ N.charges (!i) := by
  obtain ⟨s, -, h⟩ := h
  have h' : M.charges ≤ _ := F.ax.charges_mono h
  dsimp only at h'
  rw [F.ax.charges_twist, map_smul, B.deg_axis] at h'
  simpa using h' (!i)

lemma vertical (h : Near (B.axis i a) M N) :
    M.charges (!i) = N.charges (!i) :=
  le_antisymm (vertical_aux h.1) (vertical_aux h.2)

omit [AxisAPI] in
private lemma le_forall {x y : EReal} (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ↑(ε * c)) : x ≤ y := by
  have ha : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (y, 0) :=
    EReal.continuousAt_add (by simp) (by simp)
  have hb : Tendsto (fun ε : ℝ => ((ε * c : ℝ) : EReal)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using EReal.tendsto_coe.mpr
      (hc.mul_const c)
  rw [← add_zero y]
  exact ge_of_tendsto (ha.tendsto.comp (tendsto_const_nhds.prodMk_nhds hb))
    (eventually_mem_nhdsWithin.mono h)

omit [AxisAPI] in
private lemma rearrange {x y z w : EReal} {p q r : ℝ}
    (h : x + ↑p + y ≤ z + ↑q + w) (he : q - p ≤ r) :
    x + y ≤ z + w + ↑r := by
  rw [add_right_comm x, add_right_comm z] at h
  rw [← (EReal.addLECancellable_coe p).add_le_add_iff_right]
  refine h.trans ?_
  rw [add_assoc (z + w), ← EReal.coe_add]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (sub_le_iff_le_add.mp he))

lemma center_response (hle : M ≤ N)
    (ha : 0 ≤ a) (hne : Near (B.axis i a) M N) {d} (hd : B.D.deg d = 0) :
    (twist d M).chi + N.chi ≤ (twist d N).chi + M.chi := by
  refine le_forall (N.charges i - M.charges i) (fun ε hε => ?_)
  obtain ⟨f,hf,hv,p,hp⟩ := B.rel_tiny d (!i) hε
  have ho : B.axis i a ⊓ B.rel f = 0 :=
    B.inf_rel_zero ((B.axis i).nonneg ha) (B.age_axis ..) hf
  have h := F.ax.chi_super (twist (B.rel f) M) N
  rw [hne.twist_sup hle ho, hne.twist_inf hle ho, ← hp, twist_add, twist_add,
    F.ax.chi_twist_pr, F.ax.chi_twist_pr,
    F.ax.charges_twist, F.ax.charges_twist, hd, add_zero, add_zero] at h
  apply rearrange h
  rw [add_sub_add_left_eq_sub, ← polar_sub, polar_eq i,
    Pi.sub_apply, vertical hne, sub_self, mul_zero, zero_add, Pi.sub_apply]
  rw [← hp, map_add, hd, add_zero] at hv
  exact mul_le_mul_of_nonneg_right hv.le (sub_nonneg.mpr (F.ax.charges_mono hle i))

lemma Admissible.to_larger (hm : M.Admissible) (hn : N.FiniteChi)
    (ha : 0 ≤ a) (hne : Near (B.axis i a) M N) (hle : M ≤ N) : N.Admissible := by
  intro r
  obtain ⟨c,hc⟩ := hm r
  refine ⟨c + N.chi.toReal - M.chi.toReal, fun d hd hd' => ?_⟩
  rw [EReal.coe_sub, EReal.coe_add, EReal.coe_toReal (F.ax.chi_ne_top _) hn,
    EReal.coe_toReal (F.ax.chi_ne_top _) hm.finite]
  exact EReal.sub_le_of_le_add ((add_le_add (hc d hd hd') le_rfl).trans
    (center_response hle ha hne hd))

lemma Admissible.oneAxis (hm : M.Admissible) (hn : N.FiniteChi)
    (ha : 0 ≤ a) (hne : Near (B.axis i a) M N) : N.Admissible := by
  obtain ⟨r, -, hr⟩ := hne.1
  rw [le_twist_iff, ← neg_smul] at hr
  exact (hm.shift _).to_larger hn ha
    ((Near.step ((B.axis i).nonneg ha) _ _).symm.trans hne) hr

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model
