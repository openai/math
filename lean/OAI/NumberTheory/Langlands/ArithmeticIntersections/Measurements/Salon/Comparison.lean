module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Incubation
import OAI.NumberTheory.Langlands.BLine.AvgBasis
import OAI.NumberTheory.Langlands.BLine.HarmMax
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Vertical comparison on a study

Extension/locality argument. A price can be −infinity; use the
`BLine` API on its finite floors.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon

open OC Filter Oscillator

variable {p : ℕ} [Fact p.Prime] {s : Scale} {f : Frame s}

open BLine Topology
open Literal (SheetTheory PacketTheory)
variable {H T : Type} [Finite H] [Finite T] {pay : Pay p H T}
variable {S : Study (Land p)} {U : Set (BLine (Land p))}
variable {a : Land p → H → Land p} {t : Land p → T → ℝ}
variable (sub : U ⊆ S.region)
    (ha : ∀ x, S.RegOn U (fun z => a z x)) (ht : ∀ i, HarmOn U (fun z => t z i))
    (hp : Stable pay)
include sub ha ht

private lemma near {x} (hx : x ∈ U) :
    ∃ B, ∀ᶠ z in x.cn, Within a t B z := by
  choose c hc using fun j => S.germ_tendsto_norm (sub hx) (ha j _ hx)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  let d i := |extend (fun z => t z i) x|
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  obtain ⟨B, hB⟩ := exists_gt (max C D)
  refine ⟨B, (eventually_all.mpr ?_).and (eventually_all.mpr ?_)⟩
  · intro j
    simp only [Tilt.norm_val_zero]
    exact (hc j).eventually (ge_mem_nhds
      ((hC (Set.mem_range_self j)).trans_lt ((le_max_left ..).trans_lt hB)))
  intro i
  exact (ht i x hx).tendsto.abs.eventually (ge_mem_nhds
    ((hD (Set.mem_range_self i)).trans_lt ((le_max_right ..).trans_lt hB)))

include hp

private lemma lc {z} (hz : pt z ∈ U) :
    (∃ δ, 0 < δ ∧ ∀ u, Clips a δ z u → pay u (t z) = fee pay a t z) ∧
    ∀ᶠ w in 𝓝 z, fee pay a t w = fee pay a t z := by
  obtain ⟨B, hB⟩ := near sub ha ht hz
  rw [cn_pt] at hB
  obtain ⟨δ, hd, k⟩ := fee_local hp a t B
  obtain ⟨u, hu⟩ := exists_clips (a := a) hd z
  refine ⟨⟨δ, hd, fun _ m => (k _ hB.self_of_nhds _ m).1⟩, ?_⟩
  have near (j : H) : Tendsto (fun w => a w j) (𝓝 z) (𝓝 (a z j)) := by
    obtain ⟨c, t⟩ := S.germ_tendsto_norm (sub hz) (show
      (fun w => a w j - a z j) ∈ S.germ (pt z) from
      (S.germ _).sub_mem (ha j _ hz) ((S.germ _).algebraMap_mem (a z j)))
    rw [cn_pt] at t
    have eq := tendsto_nhds_unique (t.mono_left (pure_le_nhds z))
      (tendsto_pure_pure _ _ |>.mono_right (pure_le_nhds _))
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa [eq, dist_eq_norm] using t
  have okay : ∀ᶠ w in 𝓝 z, Clips a δ w u := by
    refine eventually_all.mpr fun j => ?_
    have sharp := ((Tilt.continuous_val 0).tendsto _).comp (near j)
    filter_upwards [sharp.eventually (Metric.ball_mem_nhds _ hd)] with w hw
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans
      (max_le (hu j) (by rw [dist_comm]; exact (Metric.mem_ball.mp hw).le))
  filter_upwards [okay, hB, eventually_all.mpr fun i => (ht i _ hz).constant_pt] with w hw b e
  rw [← (k _ b _ hw).1, ← (k _ hB.self_of_nhds _ hu).1, show t w = t z from funext e]

variable [SheetTheory] [PacketTheory]

private lemma floors (op : IsOpen U) (study : S.Admissible) (k : Teachable f pay)
    {d : ℝ} {P : Land p → ℝ}
    (eq : ∀ z, pt z ∈ U → (P z : EReal) = max (d : EReal) (fee pay a t z))
    (bound : ∀ x ∈ U, BoundedAt x P) :
    BoundPSH U P := by
  apply WPSHOn.boundPSH
  refine wpshOn_of_basis_classical op bound ?_ ?_
  · intro z hz r hr
    filter_upwards [(lc sub ha ht hp hz).2,
      continuous_pt.continuousAt.eventually (op.mem_nhds hz)] with w e hw
    exact lt_of_eq_of_lt (EReal.coe_eq_coe_iff.mp (by rw [eq w hw, eq z hz, e])) hr
  intro x hx V hv
  obtain ⟨B, hB⟩ := near sub ha ht hx
  have hw := eventually_comap.mp hB
  let g := fun j z => a z j
  obtain ⟨A, hA, inc, gauged, approx⟩ :=
    (study x (sub hx)).approx ((Set.finite_range g).toFinset)
      (by
        simp only [Set.Finite.mem_toFinset]
        rintro _ ⟨j, rfl⟩
        exact ha j _ hx)
      _ (inter_mem hv (inter_mem (op.mem_nhds hx) hw))
  have iU : A.dom.set ⊆ U := fun _ hy => (inc hy).2.1
  refine ⟨_, mem_interior_iff_mem_nhds.mpr hA, fun _ hy => (inc hy).1, ?_⟩
  intro z hz
  let h := A.dom.interp (extend P)
  have hh : HarmOn A.dom.set h := A.dom.harmOn_interp _
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  rw [← EReal.coe_le_coe_iff, eq z (iU hz)]
  refine max_le (EReal.coe_le_coe_iff.mpr (le_trans ?_ hr.le)) ?_
  · refine A.dom.const_le_avg hz fun y hy => ?_
    have yu := iU (A.dom.bd_subset hy)
    refine (bound y yu).le_extend (Eventually.frequently ?_)
    filter_upwards [tendsto_pt_cn y (op.mem_nhds yu)] with w hw
    rw [← EReal.coe_le_coe_iff, eq w hw]
    exact le_max_left ..
  let δ := r - h z
  have pos : 0 < δ :=
    sub_pos.mpr (((hh _ hz).extend_pt.symm.trans (A.dom.extend_interp _ hz)).trans_lt hr)
  have hj : HarmOn A.dom.set (fun w => h w + δ) := hh.add (harmOn_const δ)
  obtain ⟨C, hC⟩ := (A.dom.isCompact.image_of_continuousOn hj.continuousOn.abs).bddAbove
  rw [← show h z + δ = r from add_sub_cancel ..]
  refine fee_star hp k gauged (fun j => approx (g j) (by simp))
    (fun i => (ht i).mono iU) hj (B := max B C) ?_ ?_ z hz
  · intro w hw
    obtain ⟨hl, hr⟩ := (inc hw).2.2 _ rfl
    refine ⟨⟨fun i => (hl i).trans (le_max_left ..), fun i => (hr i).trans (le_max_left ..)⟩,
      le_trans ?_ (le_max_right ..)⟩
    rw [← (hj _ hw).extend_pt]
    exact hC ⟨_, hw, rfl⟩
  intro y hy
  have ys := A.dom.bd_subset hy
  have yu := iU ys
  obtain ⟨c, hc, lt⟩ := exists_between (show extend P y < extend h y + δ by
    rw [show extend h y = extend P y from A.dom.extend_interp_of_mem_bd _ hy]; linarith)
  filter_upwards [tendsto_pt_cn y (op.mem_nhds yu), (bound y yu).eventually_lt hc,
    ((hh _ ys).tendsto.add_const δ).eventually (lt_mem_nhds lt)] with w hw h1 h2
  exact ((le_max_right ..).trans_eq (eq w hw).symm).trans
    (EReal.coe_le_coe_iff.mpr (h1.le.trans (le_of_lt h2)))

private lemma prices (op : IsOpen U) (study : S.Admissible) (k : Teachable f pay) :
    Prices U pay a t (fee pay a t) where
  exact_quote _ hz := (lc sub ha ht hp hz).1
  locally_constant _ hz := (lc sub ha ht hp hz).2
  compare := by
    intro bound b iU h hh bd z hz
    -- choose a floor strictly below the boundary values
    obtain ⟨c, hc⟩ := (b.isCompact.image_of_continuousOn hh.continuousOn).bddBelow
    obtain ⟨d, hd⟩ := exists_lt c
    let P (z) := (max (d : EReal) (fee pay a t z)).toReal
    have eq w (hw : pt w ∈ U) : (P w : EReal) = max (d : EReal) (fee pay a t w) := by
      obtain ⟨B, hB⟩ := bound _ hw
      rw [cn_pt] at hB
      exact EReal.coe_toReal (max_lt (EReal.coe_lt_top _) (hB.self_of_nhds.trans_lt
        (EReal.coe_lt_top _))).ne ((EReal.bot_lt_coe _).trans_le (le_max_left ..)).ne'
    have pb x (hx : x ∈ U) : BoundedAt x P := by
      obtain ⟨B, hB⟩ := bound _ hx
      use |d| + |B|
      filter_upwards [tendsto_pt_cn x (op.mem_nhds hx), hB] with w hw le
      rw [abs_le, ← EReal.coe_le_coe_iff, ← EReal.coe_le_coe_iff (x := P w), eq w hw]
      refine ⟨le_trans ?_ (le_max_left ..), max_le ?_ (le.trans ?_)⟩ <;>
        rw [EReal.coe_le_coe_iff] <;>
        linarith [le_abs_self d, neg_le_abs d, le_abs_self B, abs_nonneg d, abs_nonneg B]
    apply le_trans ((le_max_right ..).trans_eq (eq z (iU hz)).symm)
    rw [EReal.coe_le_coe_iff]
    apply (floors sub ha ht hp op study k eq pb).compare b iU h hh _ _ hz
    intro x hx
    have xs := b.bd_subset hx
    have lt : d < extend h x := hd.trans_le (hc ⟨_, xs, rfl⟩)
    filter_upwards [tendsto_pt_cn x (op.mem_nhds (iU xs)), bd x hx,
      (hh x xs).tendsto.eventually (lt_mem_nhds lt)] with w hw f1 f2
    rw [← EReal.coe_le_coe_iff, eq w hw]
    exact max_le (EReal.coe_le_coe_iff.mpr (le_of_lt f2)) f1

omit sub ha ht hp

theorem conference_of_packets : Conference where
  vertical hp k := by
    intro S study U op sub a ha t ht
    exact ⟨_, prices sub ha ht hp op study k⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon
