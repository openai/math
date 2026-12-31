module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Lipschitz domains: examples, null frontier, unique differentiation
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : Set E} {x v : E} {δ ε : ℝ}

theorem Inward.tangent (h : Inward s x v) (hx : x ∈ closure s) :
    v ∈ tangentConeAt ℝ s x :=
  mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ))
    (tendsto_id.mono_right (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht)))
    ((h.ray hx).mono fun _ hy => interior_subset hy)

theorem Inward.uniqueDiffWithinAt (h : Inward s x v) (hx : x ∈ closure s) :
    UniqueDiffWithinAt ℝ s x := by
  refine ⟨?_, hx⟩
  have htop : Submodule.span ℝ (tangentConeAt ℝ s x) = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' _ ⟨v, mem_interior_iff_mem_nhds.mpr
      (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually).mono fun w hw =>
        Submodule.subset_span (hw.tangent hx))⟩
  simp [htop]

theorem LipDomain.uniqueDiffOn (h : LipDomain s) : UniqueDiffOn ℝ s := by
  intro x hx
  obtain ⟨_, hv⟩ := h x (subset_closure hx)
  exact hv.uniqueDiffWithinAt (subset_closure hx)

open MeasureTheory MeasureTheory.Measure in
open scoped Pointwise in
/-- By Steinhaus: positive local measure would give all small displacements,
impossible for frontier points along the inward vector. -/
theorem LipDomain.measure_frontier [MeasurableSpace E] [BorelSpace E]
    [ProperSpace E] (h : LipDomain s) (μ : Measure E) [IsAddHaarMeasure μ] :
    μ (frontier s) = 0 := by
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨v, δ, hδ, hv⟩ := h x hx.1
  let U := Metric.closedBall x δ ∩ frontier s
  refine ⟨U, inter_mem (mem_nhdsWithin_of_mem_nhds
    (Metric.closedBall_mem_nhds x hδ)) self_mem_nhdsWithin, ?_⟩
  by_contra hn
  have hU : U - U ∈ 𝓝 (0 : E) :=
    sub_mem_nhds_zero_of_addHaar_pos μ U
      (Metric.isClosed_closedBall.inter isClosed_frontier).measurableSet (pos_iff_ne_zero.mpr hn)
  have hm : Tendsto (fun a : ℝ => a • v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => a • v) := continuous_id.smul continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨a, ha, y, hy, z, hz, he⟩ :=
    (Eventually.and (Ioc_mem_nhdsGT hδ) (hm.eventually hU)).exists
  apply hy.2.2
  have hz' := hv z hz.2.1 hz.1 v (by simpa using hδ.le) a ha
  change y - z = a • v at he
  rwa [← he, add_sub_cancel] at hz'

/-! ## Convex domains -/

theorem InwardAt.of_convex (h : Convex ℝ s) {r L : ℝ} {z : E}
    (hi : Metric.ball z r ⊆ s) (hL : 0 < L) (he : (1+L)*δ < r) (hδ : δ ≤ L) :
    InwardAt s x (L⁻¹ • (z-x)) δ := by
  let v := L⁻¹ • (z-x)
  intro y hy hyx w hw a ha
  have hz : x + L • v = z := by simp [v, smul_inv_smul₀ hL.ne']
  have hi' : y + L • w ∈ interior s := by
    apply interior_maximal hi Metric.isOpen_ball
    rw [Metric.mem_ball, ← hz]
    refine (dist_add_add_le _ _ _ _).trans_lt ?_
    rw [dist_eq_norm (L • w), ← smul_sub, norm_smul, Real.norm_of_nonneg hL.le,
      ← dist_eq_norm]
    rw [add_mul, one_mul] at he
    exact (add_le_add hyx (mul_le_mul_of_nonneg_left hw hL.le)).trans_lt he
  have hb := div_pos ha.1 hL
  have hc : 0 ≤ 1-a/L := sub_nonneg.mpr ((div_le_one hL).mpr (ha.2.trans hδ))
  have hm := h.combo_interior_closure_mem_interior hi' hy hb hc (by rw [add_sub_cancel])
  rwa [smul_add, smul_smul, div_mul_cancel₀ _ hL.ne', add_right_comm, ← add_smul,
    add_sub_cancel, one_smul] at hm

theorem Inward.of_convex (h : Convex ℝ s) {z : E} (hz : z ∈ interior s) :
    Inward s x (z-x) := by
  obtain ⟨r, hr, hi⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let δ := min (r/3) 1
  have he : (1+1)*δ < r := by
    linarith only [hr, show δ ≤ r/3 from min_le_left ..]
  refine ⟨δ, lt_min (by positivity) zero_lt_one, ?_⟩
  simpa using InwardAt.of_convex (x := x) h hi zero_lt_one he (min_le_right ..)

theorem LipDomain.of_convex (h : Convex ℝ s) (hi : (interior s).Nonempty) :
    LipDomain s := by
  obtain ⟨z, hz⟩ := hi
  exact fun _ _ => ⟨_, Inward.of_convex h hz⟩

/-- Common cones for convex domains with a common interior ball and
outer radius. -/
theorem CommonCones.of_convex {S : Set (Set E)} {r R : ℝ} {z : E}
    (h : ∀ s ∈ S, Convex ℝ s) (hi : ∀ s ∈ S, Metric.ball z r ⊆ s)
    (hs : ∀ s ∈ S, s ⊆ Metric.closedBall z R)
    (hR : 0 ≤ R) (hδ : δ ≤ 1) (he : (2+R)*δ < r) :
    CommonCones S δ := by
  intro x
  let L := 1 + R
  have h1 : 1 ≤ L := le_add_of_nonneg_right hR
  have hp := zero_lt_one.trans_le h1
  by_cases hx : dist x z ≤ L
  · refine ⟨L⁻¹ • (z-x), ?_, fun s hm =>
      InwardAt.of_convex (h s hm) (hi s hm) hp ?_ (hδ.trans h1)⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_le_iff₀ hp, mul_one, ← dist_eq_norm, dist_comm]
      exact hx
    · rwa [show 1+L = 2+R by unfold L; rw [← add_assoc]; norm_num]
  · refine ⟨0, by simp, ?_⟩
    intro s hm y hy hyx
    have hyz : dist y z ≤ R := closure_minimal (hs s hm) Metric.isClosed_closedBall hy
    rw [dist_comm] at hyx
    exact (hx ((dist_triangle ..).trans (add_le_add (hyx.trans hδ) hyz))).elim

/-- A polynomial geometry bound for a convex domain. -/
theorem HGeom.of_convex (h : Convex ℝ s) {z : E} {L : ℝ} (hL : 1 ≤ L)
    (hi : Metric.ball z L⁻¹ ⊆ s) (hs : ∀ x ∈ s, ‖x‖ ≤ L) :
    HGeom s (8*L^2) := by
  have hp := zero_lt_one.trans_le hL
  have hl : L ≤ 8*L^2 := by nlinarith only [hL]
  refine ⟨hL.trans hl, fun x hx => (hs x hx).trans hl, ?_⟩
  apply CommonCones.of_convex (R := 2*L) (z := z) (r := L⁻¹)
  · simpa using h
  · simpa using hi
  · rintro _ rfl x hx
    rw [Metric.mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le ..).trans <| add_le_add (hs x hx)
      (hs z (hi (Metric.mem_ball_self (inv_pos.mpr hp))))
  · positivity
  · exact inv_le_one_of_one_le₀ (hL.trans hl)
  · rw [← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ (hp.trans_le hl) hp]
    nlinarith only [hL]

theorem lipDomain_ball (x : E) {r : ℝ} (hr : 0 < r) :
    LipDomain (Metric.ball x r) :=
  LipDomain.of_convex (convex_ball x r)
    ⟨x, mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds x hr)⟩

theorem lipDomain_closedBall (x : E) {r : ℝ} (hr : 0 < r) :
    LipDomain (Metric.closedBall x r) :=
  LipDomain.of_convex (convex_closedBall x r)
    ⟨x, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds x hr)⟩

theorem LipDomain.inter_of_disjoint (h : LipDomain s) (ht : LipDomain t)
    (hd : Disjoint (frontier s) (frontier t)) : LipDomain (s ∩ t) := by
  intro x _
  by_cases hx : x ∈ frontier s
  · obtain ⟨_, _, hv⟩ := h.exists_inward x
    exact ⟨_, hv.inter (.of_notMem_frontier (disjoint_left.mp hd hx))⟩
  · obtain ⟨_, _, hv⟩ := ht.exists_inward x
    exact ⟨_, (Inward.of_notMem_frontier hx).inter hv⟩

/-- E.g., annuli. -/
theorem LipDomain.diff (h : LipDomain s) (ht : LipDomain t)
    (hc : closure t ⊆ interior s) : LipDomain (s \ t) := by
  rw [sdiff_eq]
  apply h.inter_of_disjoint ht.compl
  rw [frontier_compl]
  exact disjoint_left.mpr fun x hx hx' => hx.2 (hc hx'.1)

theorem lipDomain_Icc {a b : ℝ} (h : a < b) : LipDomain (Icc a b) :=
  LipDomain.of_convex (convex_Icc a b) (by simpa using h)

theorem lipDomain_box {d : ℕ} {a b : X d} (h : ∀ i, a i < b i) :
    LipDomain (Icc a b) := by
  choose x hx using (fun i => exists_between (h i))
  have hm (i) : ∀ᶠ y in 𝓝 x, y i ∈ Icc (a i) (b i) :=
    (continuous_apply i).continuousAt.eventually (Icc_mem_nhds (hx i).1 (hx i).2)
  exact LipDomain.of_convex (convex_Icc a b) ⟨x, mem_interior_iff_mem_nhds.mpr
    ((eventually_all.mpr hm).mono (fun _ hy => ⟨fun i => (hy i).1, fun i => (hy i).2⟩))⟩

/-! ## Change of coordinates and C¹ boundaries -/

open Asymptotics in
theorem Inward.preimage {f : E → F} {f' : E →L[ℝ] F} {u : Set F}
    (h : Inward u (f x) (f' v)) (hf : HasStrictFDerivAt f f' x) :
    Inward (f ⁻¹' u) x v := by
  rw [inward_iff_eventually] at h ⊢
  let y : E × E × ℝ → E := Prod.fst
  let w : E × E × ℝ → E := fun p => p.2.1
  let t : E × E × ℝ → ℝ := fun p => p.2.2
  let l := 𝓝 (x, v, (0 : ℝ))
  have hy : Tendsto y l (𝓝 x) := continuous_fst.tendsto _
  have hw : Tendsto w l (𝓝 v) := continuous_snd.fst.tendsto _
  have ht : Tendsto t l (𝓝 0) := continuous_snd.snd.tendsto _
  have hz : Tendsto (fun p => y p + t p • w p) l (𝓝 x) := by simpa using hy.add (ht.smul hw)
  -- The image velocity W tends to f' v by strict differentiability.
  let err p := f (y p + t p • w p) - f (y p) - t p • f' (w p)
  let W p := (t p)⁻¹ • err p + f' (w p)
  have he : err =o[l] t := calc
    err =o[l] fun p => t p • w p := by
      simpa only [Function.comp_def, add_sub_cancel_left, map_smul] using
        hf.isLittleO.comp_tendsto (hz.prodMk_nhds hy)
    _ =O[l] t := by
      simpa using (isBigO_refl t l).smul (hw.isBigO_one ℝ)
  have hW : Tendsto W l (𝓝 (f' v)) := by
    simpa only [zero_add, Function.comp_apply] using
      he.tendsto_inv_smul_nhds_zero.add ((f'.continuous.tendsto v).comp hw)
  have hm := (hf.continuousAt.tendsto.comp hy).prodMk_nhds (hW.prodMk_nhds ht)
  refine (hm.eventually h).mono fun p hp ha hx => ?_
  change 0 < t p at ha
  have hit : f (y p) + t p • W p ∈ u := hp ha hx
  dsimp only [W, err] at hit
  rwa [smul_add, smul_inv_smul₀ ha.ne', sub_add_cancel, add_sub_cancel] at hit

/-- Pull back through a submersion. -/
theorem LipDomain.preimage {u : Set F} (h : LipDomain u) {f : E → F}
    (hf : ∀ x ∈ frontier (f ⁻¹' u), ∃ f' : E →L[ℝ] F,
      HasStrictFDerivAt f f' x ∧ Function.Surjective f') :
    LipDomain (f ⁻¹' u) := by
  apply of_frontier
  intro x hx
  obtain ⟨f', hd, hs⟩ := hf x hx
  obtain ⟨w, _, hw⟩ := h.exists_inward (f x)
  obtain ⟨v, rfl⟩ := hs w
  exact ⟨v, hw.preimage hd⟩

theorem LipDomain.preimage_cle {u : Set F} (h : LipDomain u) (e : E ≃L[ℝ] F) :
    LipDomain (e ⁻¹' u) :=
  h.preimage (fun _ _ => ⟨_, e.hasStrictFDerivAt, e.surjective⟩)

theorem Inward.ici {x v c : ℝ} (h : 0 < v) : Inward (Ici c) x v := by
  rw [inward_iff_eventually]
  filter_upwards [continuous_snd.fst.continuousAt.eventually (lt_mem_nhds h)] with p hw ha hy
  exact le_trans hy (le_add_of_nonneg_right (mul_nonneg ha.le (le_of_lt hw)))

theorem Inward.superlevel {f : E → ℝ} {f' : E →L[ℝ] ℝ} {c : ℝ}
    (hf : HasStrictFDerivAt f f' x) (hv : 0 < f' v) :
    Inward {y | c ≤ f y} x v :=
  (ici hv).preimage hf

theorem Inward.sublevel {f : E → ℝ} {f' : E →L[ℝ] ℝ} {c : ℝ}
    (hf : HasStrictFDerivAt f f' x) (hv : f' v < 0) :
    Inward {y | f y ≤ c} x v := by
  simpa using Inward.superlevel (c := -c) hf.neg (v := v) (by simpa using hv)

theorem Inward.iInter {ι : Type*} [Finite ι] {s : ι → Set E}
    (h : ∀ i, Inward (s i) x v) : Inward (⋂ i, s i) x v := by
  simp only [inward_iff_eventually] at h ⊢
  filter_upwards [eventually_all.mpr h] with p hp ha hy
  exact mem_iInter.mpr fun i => hp i ha (mem_iInter.mp hy i)

/-! ## Euclidean ball in coordinate space -/

theorem lipDomain_len_lt {d : ℕ} {r : ℝ} (hr : 0 < r) :
    LipDomain {x : X d | len x < r} := by
  rw [show {x : X d | len x < r} = toEuclid ⁻¹' Metric.ball 0 r by
    ext; simp]
  exact (lipDomain_ball _ hr).preimage_cle _

theorem lipDomain_len_le {d : ℕ} {r : ℝ} (hr : 0 < r) :
    LipDomain {x : X d | len x ≤ r} := by
  rw [show {x : X d | len x ≤ r} = toEuclid ⁻¹' Metric.closedBall 0 r by
    ext; simp]
  exact (lipDomain_closedBall _ hr).preimage_cle _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
