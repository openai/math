module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripRight
import OAI.Probability.Langlands.JordanApproximation
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# A pair of slightly thickened strips for the outer cover
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open MeasureTheory.Langlands Probability.Langlands

open TimeGroup Profile Filter Set _root_.MeasureTheory Function
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

private lemma wider {U : Set ℝ} {a b : ℝ} (ab : a < b)
    (o : IsOpen U) (h : Icc a b ⊆ U) :
    ∃ l r, Icc a b ⊆ Ioo l r ∧ Ioo l r ⊆ U := by
  obtain ⟨l,_,ha,A⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (o.mem_nhds (h (left_mem_Icc.mpr ab.le)))
  obtain ⟨_,r,hb,B⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (o.mem_nhds (h (right_mem_Icc.mpr ab.le)))
  refine ⟨l,r,Icc_subset_Ioo ha.1 hb.2, fun x hx => ?_⟩
  rcases lt_or_ge x a with xa|xa
  · exact A ⟨hx.1,xa.trans ha.2⟩
  rcases lt_or_ge b x with bx|bx
  · exact B ⟨hb.1.trans bx,hx.2⟩
  · exact h ⟨xa,bx⟩

omit [SecondCountableTopology G] in
open Multiplicative in
/-- Enclose the closure of a cell in a larger one inside any given open. -/
public theorem Cell.enclose (c : Cell G) {U : Set (TimeGroup G)}
    (o : IsOpen U) (h : closure c.set ⊆ U) :
    ∃ d : Cell G, closure c.set ⊆ d.set ∧ d.set ⊆ U := by
  obtain ⟨a,b,s,_,_,e⟩ := c.rect
  obtain ⟨x,hx⟩ := c.nonempty
  rw [e] at hx
  have ab := hx.1.1.trans hx.1.2
  let K := toAdd ⁻¹' Icc a b
  have k : IsCompact K := (isCompact_Icc : IsCompact (Icc a b))
  have cl : closure c.set = K ×ˢ closure s := by
    rw [e,closure_prod_eq, show closure (toAdd ⁻¹' Ioo a b) = K from closure_Ioo (α := ℝ) ab.ne]
  rw [cl] at h
  obtain ⟨V,W,v,w,i,j,H⟩ := generalized_tube_lemma k (isClosed_closure.isCompact) o h
  obtain ⟨l,r,lr,m⟩ := wider ab (U := V) v i
  obtain ⟨t,ot,jt,it,mt⟩ := exists_isOpen_jordanSet (haarProb G) isClosed_closure.isCompact w j
  have encl : closure c.set ⊆ (toAdd ⁻¹' Ioo l r) ×ˢ t := by
    rw [cl]
    exact prod_mono lr it
  exact ⟨⟨_,⟨l,r,t,ot,jt,rfl⟩, c.nonempty.closure.mono encl⟩,encl,
    (prod_mono m (subset_closure.trans mt)).trans H⟩

omit [T2Space G] [SecondCountableTopology G] in
private lemma support_strip (s : Strip G) : support s.profile ⊆ s.cell.set := by
  intro x hx
  by_contra g
  exact hx (by rw [Strip.profile_apply,indicator_of_notMem g])

private lemma bigger (b : Strip G) {ε : ℝ} (e : 0 < ε) :
    ∃ y : Strip G, closure b.cell.set ⊆ y.cell.set ∧ b.age < y.age ∧
      y.mass < b.mass + ε ∧ y.profile.moment < b.profile.moment + ε := by
  obtain ⟨d,bd,_⟩ := b.cell.enclose isOpen_univ (subset_univ _)
  have supp : support b.profile ⊆ closure d.set :=
    (support_strip b).trans (subset_closure.trans (bd.trans subset_closure))
  obtain ⟨δ,p,h⟩ := Metric.mem_nhdsWithin_iff.mp
    (continuousOn_moment d.isCompact b.profile supp (gt_mem_nhds (lt_add_of_pos_right _ e)))
  let r := (b.mass + min ε δ) / b.age
  have hr : b.cell.area < r := by
    apply (lt_div_iff₀ b.pos).mpr
    rw [Strip.mass_eq]
    exact lt_add_of_pos_right _ (lt_min e p)
  have low : kappa G (closure b.cell.set) < ENNReal.ofReal r := by
    rw [b.cell.jordanSet.measure_closure,
      ← ENNReal.ofReal_toReal b.cell.jordanSet.measure_lt_top.ne]
    exact ENNReal.ofReal_lt_ofReal_iff (b.cell.area_pos.trans hr) |>.mpr hr
  obtain ⟨U,i,o,m⟩ := exists_isOpen_lt_of_lt _ _ low
  obtain ⟨c,bc,cu⟩ := b.cell.enclose (o.inter d.isOpen) (subset_inter i bd)
  have hc : c.area < r := by
    apply (ENNReal.ofReal_lt_ofReal_iff (b.cell.area_pos.trans hr)).mp
    rw [Cell.area,measureReal_def,ENNReal.ofReal_toReal c.jordanSet.measure_lt_top.ne]
    exact (measure_mono (cu.trans inter_subset_left)).trans_lt m
  have q : b.age < (b.mass + min ε δ)/c.area := by
    rw [lt_div_iff₀ c.area_pos,mul_comm]
    exact (lt_div_iff₀ b.pos).mp hc
  obtain ⟨a,l,u⟩ := exists_between q
  let y : Strip G := ⟨c,a,b.pos.trans l⟩
  have le : b.profile ≤ y.profile := by
    intro x
    rw [Strip.profile_apply]
    by_cases hx : x ∈ b.cell.set
    · rw [indicator_of_mem hx,Strip.profile_apply,indicator_of_mem (bc (subset_closure hx))]
      exact l.le
    · rw [indicator_of_notMem hx]; exact nonneg _ _
  have ym : y.mass < b.mass + ε ∧ y.mass - b.mass < δ := by
    rw [← sub_lt_iff_lt_add', ← lt_min_iff, sub_lt_iff_lt_add', Strip.mass_eq, mul_comm]
    exact (lt_div_iff₀ c.area_pos).mp u
  refine ⟨y,bc,l,ym.1,h ⟨?_, (support_strip y).trans
    (cu.trans (inter_subset_right.trans subset_closure))⟩⟩
  rw [Metric.mem_ball,dist_comm,dist_of_le le]
  exact ym.2

/-- Two larger strips and positive room for movement by zoom. -/
public theorem fuller_pair (b : Strip G) {ε : ℝ} (e : 0 < ε) :
    ∃ (x y : Strip G) (W : Cell G), y.mass < b.mass + ε ∧
      y.profile.moment < b.profile.moment + ε ∧
      ∃ δ > 0, ∀ z ∈ W.set, scale z < 2 ∧ x.profile.zoom z ≤ y.profile ∧
        ∀ u ∈ support b.profile, b.profile u * scale z + δ ≤ x.profile (z⁻¹ * u) := by
  obtain ⟨y,c,h,ym,yt⟩ := bigger b e
  obtain ⟨d,bd,dy⟩ := y.cell.exists_cell_between b.cell.isCompact b.cell.nonempty.closure c
  obtain ⟨r,br,ry⟩ := exists_between h
  let x : Strip G := ⟨d,r,b.pos.trans br⟩
  obtain ⟨δ,p,q⟩ := exists_between (sub_pos.mpr br)
  have move (c d : Cell G) (h : closure c.set ⊆ d.set) :
      ∀ᶠ z in 𝓝 (1 : TimeGroup G), ∀ u ∈ c.set, z * u ∈ d.set := by
    have k : ({1} : Set (TimeGroup G)) ×ˢ closure c.set ⊆
        (fun w => w.1 * w.2) ⁻¹' d.set := by
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      have : a = 1 := ha
      simpa [this] using h hb
    obtain ⟨_,_,o,_,i,j,H⟩ := generalized_tube_lemma isCompact_singleton c.isCompact
      (d.isOpen.preimage (continuous_fst.mul continuous_snd)) k
    filter_upwards [o.mem_nhds (i rfl)] with z hz u hu
    exact H (a := (z,u)) ⟨hz,j (subset_closure hu)⟩
  have sc : Tendsto scale (𝓝 (1 : TimeGroup G)) (𝓝 1) := by
    simpa using (continuous_scale.continuousAt (x := (1 : TimeGroup G))).tendsto
  have inv : Tendsto Inv.inv (𝓝 (1 : TimeGroup G)) (𝓝 1) := by
    simpa using (continuous_inv.continuousAt (x := (1 : TimeGroup G))).tendsto
  have ok : ∀ᶠ z in 𝓝 (1 : TimeGroup G),
      scale z < 2 ∧ x.profile.zoom z ≤ y.profile ∧
        ∀ u ∈ support b.profile, b.profile u * scale z + δ ≤ x.profile (z⁻¹ * u) := by
    have hb : b.age * 1 + δ < r := by linarith only [q]
    have hy : r < y.age * 1 := by simpa using ry
    filter_upwards [sc.eventually (gt_mem_nhds one_lt_two),
      ((sc.const_mul b.age).add_const δ).eventually (gt_mem_nhds hb),
      (sc.const_mul y.age).eventually (lt_mem_nhds hy),
      inv.eventually (move _ _ bd), move _ _ dy] with z hz bx xy bz yz
    refine ⟨hz, fun u => ?_,fun u hu => ?_⟩
    · rw [zoom_apply, div_le_iff₀ (scale_pos z), Strip.profile_apply]
      by_cases k : z⁻¹ * u ∈ x.cell.set
      · have yu : u ∈ y.cell.set := by simpa using yz _ k
        rw [indicator_of_mem k,Strip.profile_apply,indicator_of_mem yu]
        exact xy.le
      · rw [indicator_of_notMem k]
        exact mul_nonneg (nonneg _ _) (scale_pos z).le
    · have k := support_strip _ hu
      rw [Strip.profile_apply,indicator_of_mem k,Strip.profile_apply,
        indicator_of_mem (bz _ k)]
      exact bx.le
  obtain ⟨W,_,m⟩ := Cell.exists_mem ok
  exact ⟨x,y,W,ym,yt,δ,p,fun _ h => m (subset_closure h)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
