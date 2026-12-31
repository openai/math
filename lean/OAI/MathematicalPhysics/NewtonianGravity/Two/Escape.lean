module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.EscapeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Geographic
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Triple.BasicProps
import OAI.MathematicalPhysics.NewtonianGravity.Remote
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegFlow
import OAI.MathematicalPhysics.NewtonianGravity.Est

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Set Filter Triple Geographic

variable {d d' : ℕ}
variable {s : Split} {m : M} {h w : ℝ} {x : RPt d} {dir : Side} {r : Rays d}

/-! ## Positions -/

lemma position_ord (hm : m.Pos) {p : Pt d} (hp : p ∈ s.dom m) :
    position s m (s.ord m p) = p.1 := by
  have ho := (s.ordinary_ord hm).mpr hp
  rw [position, RegSys.phys_of_ordinary _ ho, s.read_ord hm hp,
    s.change_change _ _ hm, s.change_self hm]

lemma position_map (i : V d →L[ℝ] V d') (x : RPt d) :
    position s m (mapR i x) = mapQ i (position s m x) := by
  rw [position, phys_mapR, Split.change_mapPt]
  rfl

lemma position_rev (x : RPt d) : position s m (revR d x) = position s m x := by
  rw [position, phys_revR]
  rfl

mk_iff_of_inductive_prop OAI.MathematicalPhysics.NewtonianGravity.Two.Remote
    OAI.MathematicalPhysics.NewtonianGravity.Two.remote_iff

lemma remote_map_iff (i : V d →L[ℝ] V d') (hi : ∀ x, ‖i x‖ = ‖x‖) :
    Remote s m (mapR i x) ↔ Remote s m x := by
  simp only [remote_iff, position_map, mapQ_apply, hi]

lemma remote_rev_iff :
    Remote s m (revR d x) ↔ Remote s m x := by
  simp only [remote_iff, position_rev]

/-! ## Shifting reference time -/

lemma Escape.good (E : Escape s m h x dir w r) : (sys m d).Good h x :=
  let ⟨_, _, _, _, hp⟩ := E.exists_apo 0
  hp.good_left

private lemma shift_time (dir : Side) (a t : ℝ) :
    dir.time (dir.time a + t) = a + dir.time t := by
  cases dir
  · rfl
  · rw [Side.time_past, Side.time_past, Side.time_past, neg_add, neg_neg]

private lemma tail_shift_le (hm : m.Pos) {y : RPt d} {a : ℝ} (hp : Pass m h x y a) :
    tailFilter s m h y dir ≤ tailFilter s m h x dir := by
  intro S hS
  have ht := tendsto_atTop_add_const_left atTop (dir.time a) tendsto_id
  have he := (eventually_tailFilter (P := (· ∈ S))).mp hS
  refine (eventually_tailFilter (P := (· ∈ S))).mpr ?_
  refine (ht.eventually he).mono fun t ht p hd hpass => ht p hd ?_
  rw [shift_time]
  exact hp.trans hpass hm

lemma tailFilter_pass (hm : m.Pos) {y : RPt d} {a : ℝ} (hp : Pass m h x y a) :
    tailFilter s m h x dir = tailFilter s m h y dir :=
  le_antisymm (tail_shift_le hm hp.symm) (tail_shift_le hm hp)

mk_iff_of_inductive_prop OAI.MathematicalPhysics.NewtonianGravity.Two.Escape
    OAI.MathematicalPhysics.NewtonianGravity.Two.escape_iff

/-- No dependence on choice of time origin. -/
lemma Escape.pass (E : Escape s m h x dir w r)
    {y : RPt d} {t : ℝ} (hp : Pass m h x y t) : Escape s m h y dir w r := by
  rw [escape_iff, apoFilter, ← tailFilter_pass E.mass hp]
  exact (escape_iff ..).mp E

/-! ## Isometric embeddings -/

private lemma iso_limit {A B X : Type*} [PseudoEMetricSpace A] [PseudoEMetricSpace B]
    {j : A → B} (hj : Isometry j) {f : X → A} {l : Filter X} {a : A} :
    Tendsto (fun x => j (f x)) l (nhds (j a)) ↔ Tendsto f l (nhds a) :=
  hj.tendsto_nhds_iff.symm

section

variable (hm : m.Pos) (i : V d →L[ℝ] V d') (hi : ∀ x, ‖i x‖ = ‖x‖)
include hm hi

lemma pass_ord_map {p : Pt d} {t : ℝ} (hp : Pass m h x (s.ord m p) t) :
    Pass m h (mapR i x) (s.ord m (mapPt i p)) t := by
  rw [← s.mapR_ord hm hi]
  exact (pass_map_iff hm hi).mpr hp

private lemma lift_observation {p : Pt d'} {t : ℝ} (hd : p ∈ s.dom m)
    (hp : Pass m h (mapR i x) (s.ord m p) t) :
    ∃ q ∈ s.dom m, Pass m h x (s.ord m q) t ∧ mapPt i q = p := by
  obtain ⟨y, hy, he⟩ := lift_pass_map hm hi hp
  have ho : y.Ordinary := (ordinary_mapR i).mp (he.symm ▸ (s.ordinary_ord hm).mpr hd)
  let q := Split.A.change s m (y.read none)
  have hq : s.ord m q = y := s.ord_read hm hy.good_right ho
  have hd' : q ∈ s.dom m := (s.ordinary_ord hm).mp (hq.symm ▸ ho)
  refine ⟨q, hd', hq.symm ▸ hy, s.injOn_ord hm d' ((s.mapPt_mem_dom m hi).mpr hd') hd ?_⟩
  rw [← s.mapR_ord hm hi, hq, he]

lemma tailFilter_map :
    tailFilter s m h (mapR i x) dir = (tailFilter s m h x dir).map (mapPt i) := by
  refine Filter.ext fun S => ?_
  change (∀ᶠ p in tailFilter s m h (mapR i x) dir, p ∈ S) ↔
    ∀ᶠ q in tailFilter s m h x dir, mapPt i q ∈ S
  rw [eventually_tailFilter, eventually_tailFilter]
  constructor
  · exact fun h => h.mono fun _ ht q hd hp =>
      ht _ ((s.mapPt_mem_dom m hi).mpr hd) (pass_ord_map hm i hi hp)
  · refine fun h => h.mono fun _ ht p hd hp => ?_
    obtain ⟨q, hq, hpass, rfl⟩ := lift_observation hm i hi hd hp
    exact ht q hq hpass

lemma apoFilter_map :
    apoFilter s m h (mapR i x) dir = (apoFilter s m h x dir).map (mapPt i) := by
  have he : mapPt i ⁻¹' {p | s.IsApo m p} = {p | s.IsApo m p} :=
    Set.ext fun _ => Split.isApo_map_iff hi
  rw [apoFilter, tailFilter_map hm i hi, ← map_inf_principal_preimage, he, apoFilter]

omit hm

open scoped RealInnerProductSpace

private lemma rays_map_iff (r : Rays d) :
    IsRays (mapRays i r) ↔ IsRays r := by
  simp only [mapRays_apply, mapRay_apply, IsRays, IsRay, hi, inner_map_map hi]

private lemma ecc_map (q p : V d) (k : ℝ) :
    Kepler.ecc k (i q) (i p) = i (Kepler.ecc k q p) := by
  rw [Kepler.ecc, hi, hi, inner_map_map hi, Kepler.ecc, map_smul, map_sub, map_smul, map_smul]

include hm

private lemma escape_map_aux :
    Escape s m h (mapR i x) dir w (mapRays i r) ↔ Escape s m h x dir w r := by
  have hii : Isometry i := (show V d →ₗᵢ[ℝ] V d' from ⟨i.toLinearMap, hi⟩).isometry
  have hir : Isometry (mapRay i) := hii.prodMap hii
  rw [escape_iff, escape_iff, rays_map_iff i hi,
      tailFilter_map hm i hi, apoFilter_map hm i hi, map_neBot_iff]
  have h1 (a) : (mapRay i a).1 = i a.1 := rfl
  have h2 (a) : (mapRay i a).2 = i a.2 := rfl
  simp only [tendsto_map'_iff, Function.comp_def, outerRay_mapPt hi, innerRay_mapPt hi]
  simp only [mapPt_apply, mapQ_apply, hi, mapRays_apply, ecc_map i hi, Kepler.energy,
    h1, h2, Kepler.apo, Kepler.gamma, ← map_smul, iso_limit hii, iso_limit hir]

end

lemma Escape.map (E : Escape s m h x dir w r)
    (i : V d →L[ℝ] V d') (hi : ∀ x, ‖i x‖ = ‖x‖) :
    Escape s m h (mapR i x) dir w (mapRays i r) :=
  (escape_map_aux E.mass i hi).mpr E

lemma Escape.of_map (i : V d →L[ℝ] V d') (hi : ∀ x, ‖i x‖ = ‖x‖)
    (E : Escape s m h (mapR i x) dir w (mapRays i r)) :
    Escape s m h x dir w r :=
  (escape_map_aux E.mass i hi).mp E

/-- Uniformity propagates across embeddings and bounded time shifts.
Can use varying rotations in particular. -/
lemma UniformPara.transfer (hm : m.Pos) {F : Filter (RPt d')} (U : UniformPara s m h F dir)
    {A : Type*} {l : Filter A} {f : A → RPt d} {g : A → RPt d'}
    (hg : Tendsto g l F) (C : ℝ)
    (hp : ∀ᶠ a in l, ∃ i : V d →L[ℝ] V d', (∀ x, ‖i x‖ = ‖x‖) ∧
      ∃ t : ℝ, |t| ≤ C ∧ Pass m h (g a) (mapR i (f a)) t) :
    UniformPara s m h (l.map f) dir := by
  intro R ε hε
  obtain ⟨T, he⟩ := U R ε hε
  refine ⟨T + C, eventually_map.mpr ?_⟩
  filter_upwards [hg.eventually he, hp] with a ha hp
  obtain ⟨i, hi, t, ht, hp⟩ := hp
  intro u hu p hpa hpass
  have hu' : T ≤ dir.time t + u := by
    have htime : -C ≤ dir.time t := by
      cases dir
      · exact (abs_le.mp ht).1
      · exact neg_le_neg (abs_le.mp ht).2
    calc
      T = -C + (T + C) := by rw [add_comm T, neg_add_cancel_left]
      _ ≤ _ := add_le_add htime hu
  have hp' : Pass m h (g a) (s.ord m (mapPt i p)) (dir.time (dir.time t + u)) := by
    rw [shift_time]
    exact hp.trans (pass_ord_map hm i hi hpass) hm
  have ha' := ha _ hu' _ (hpa.map hi) hp'
  rwa [outerRad_mapPt hi] at ha'

/-! ## Time reversal -/

private lemma flip_time (dir : Side) (t : ℝ) : dir.flip.time t = -dir.time t := by
  cases dir
  · rfl
  · exact (neg_neg t).symm

private lemma pass_ord_rev (hm : m.Pos) {p : Pt d} {t : ℝ} :
    Pass m h (revR d x) (s.ord m p) (dir.flip.time t) ↔
      Pass m h x (s.ord m (rev d p)) (dir.time t) := by
  rw [flip_time, ← pass_rev_iff hm (t := dir.time t), s.revR_ord hm, rev_rev]

lemma tailFilter_rev (hm : m.Pos) :
    tailFilter s m h (revR d x) dir.flip = (tailFilter s m h x dir).map (rev d) := by
  refine Filter.ext fun S => ?_
  change (∀ᶠ p in tailFilter s m h (revR d x) dir.flip, p ∈ S) ↔
    ∀ᶠ p in tailFilter s m h x dir, rev d p ∈ S
  simp only [eventually_tailFilter, pass_ord_rev hm]
  constructor
  · refine fun h => h.mono fun t ht p hd hp => ht _ hd ?_
    rwa [rev_rev]
  · refine fun h => h.mono fun t ht p hd hp => ?_
    have hr := ht (rev d p) hd hp
    rwa [rev_rev] at hr

lemma apoFilter_rev (hm : m.Pos) :
    apoFilter s m h (revR d x) dir.flip = (apoFilter s m h x dir).map (rev d) := by
  have he : rev d ⁻¹' {p | s.IsApo m p} = {p | s.IsApo m p} :=
    Set.ext fun _ => Split.isApo_rev_iff
  rw [apoFilter, tailFilter_rev hm, ← map_inf_principal_preimage, he, apoFilter]

private lemma rays_rev_iff :
    IsRays (revRays d r) ↔ IsRays r := by
  simp only [revRays_apply, revRay_apply, IsRays, IsRay, inner_neg_right, neg_eq_zero]

private lemma ecc_rev (q p : V d) (k : ℝ) :
    Kepler.ecc k q (-p) = Kepler.ecc k q p := by
  rw [Kepler.ecc, norm_neg, inner_neg_right, neg_smul_neg]
  rfl

lemma escape_rev_iff (hm : m.Pos) :
    Escape s m h (revR d x) dir.flip w (revRays d r) ↔ Escape s m h x dir w r := by
  have hi : Isometry (revRay d) := isometry_id.prodMap isometry_neg
  have hn : Isometry (fun v : V d => -v) := isometry_neg
  have h1 (a) : (revRay d a).1 = a.1 := rfl
  have h2 (a) : (revRay d a).2 = -a.2 := rfl
  rw [escape_iff, escape_iff, rays_rev_iff, tailFilter_rev hm, apoFilter_rev hm, map_neBot_iff]
  simp only [tendsto_map'_iff, Function.comp_def, outerRay_rev, innerRay_rev]
  simp only [rev_apply, Prod.fst_neg, Prod.snd_neg, revRays_apply, ecc_rev, Kepler.energy,
    h1, h2, Kepler.apo, Kepler.gamma, norm_neg, flip_time, neg_smul, iso_limit hn, iso_limit hi]

lemma Escape.rev (E : Escape s m h x dir w r) :
    Escape s m h (revR d x) dir.flip w (revRays d r) :=
  (escape_rev_iff E.mass).mpr E

lemma UniformPara.rev (hm : m.Pos) {F : Filter (RPt d)} (U : UniformPara s m h F dir) :
    UniformPara s m h (F.map (revR d)) dir.flip := by
  intro R ε hε
  obtain ⟨T, hT⟩ := U R ε hε
  refine ⟨T, eventually_map.mpr (hT.mono fun y hy t ht p ha hp => ?_)⟩
  have h := hy t ht (Triple.rev d p) ha.reverse ((pass_ord_rev hm).mp hp)
  rw [outerRad_rev] at h
  rw [flip_time, ← abs_neg, neg_sub', neg_neg, ← neg_mul]
  exact h

/-! ## Probes -/

lemma Probe.pt_three (v : Probe) :
    pt 3 v = mapPt planeIncl (pt 2 v) := by
  simp only [pt, mapPt_apply, mapQ_apply, map_smul, planeIncl_axis_zero, map_zero]

lemma Probe.filter_three_eq_two :
    Probe.filter 3 s m h w = Probe.filter 2 s m h w := by
  simp only [Probe.filter, pt_three, s.mapPt_mem_dom m norm_planeIncl, s.H_mapPt m norm_planeIncl]

/-! ## Physical meaning

Some consequences of `Escape` to make its interpretation clear.
-/

namespace Escape

open scoped Topology FastNormed FastBox FastBoxCLM

variable (E : Escape s m h x dir w r)
include E

omit E in
private lemma ray_limit {α : Type} {l : Filter α} {q p : α → V d} {a : Ray d}
    (hr : Tendsto (fun y => ray (q y) (p y)) l (𝓝 a)) :
    Tendsto (fun y => wedge (q y) (p y)) l (𝓝 (wedge a.1 a.2)) := by
  have hc : Continuous (fun r : Ray d => wedge r.1 r.2) :=
    (wedge.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.continuousAt.tendsto.comp hr).congr fun _ => wedge_ray ..

private lemma angular_limit :
    Tendsto (fun p => wedge p.1.2 p.2.2) (tailFilter s m h x dir)
      (𝓝 (regJ x - wedge r.1.1 r.1.2)) := by
  refine (tendsto_const_nhds.sub (ray_limit E.outer_ray)).congr' ?_
  refine eventually_tailFilter.mpr (.of_forall fun _ p hd hp => ?_)
  dsimp only
  rw [← hp.angular E.mass, s.regJ_ord E.mass hd, J, add_sub_cancel_left]

/-- Total angular momentum of the end data agrees with the conserved
quantity of the whole trajectory. -/
lemma regJ_data : regJ x = totalJ r := by
  have := E.apo
  exact sub_eq_iff_eq_add'.mp <| tendsto_nhds_unique
    (E.angular_limit.mono_left apoFilter_le_tail) (ray_limit E.apo_ray)

/-- Together with `energy` and `ecc`, convergence of the instantaneous
Kepler elements (invariants), not just the apocenter readings. -/
lemma binary_angular :
    Tendsto (fun p => wedge p.1.2 p.2.2) (tailFilter s m h x dir)
      (𝓝 (wedge r.2.1 r.2.2)) := by
  have h := E.angular_limit
  rwa [E.regJ_data, totalJ, add_sub_cancel_left] at h

lemma limiting_elem : Kepler.Elem (s.k m) (h - w ^ 2 / 2) r.2.1 r.2.2 :=
  ⟨s.k_pos E.mass, E.rays.2.1, E.rays.2.2, E.noncirc⟩

lemma gamma_lt_one (hr : r.2.2 ≠ 0) :
    Kepler.gamma (s.k m) (h - w ^ 2 / 2) r.2.2 < 1 := by
  rw [Kepler.gamma]
  est [E.bound, norm_pos_iff.mpr hr, s.k_pos E.mass]

omit E in
lemma spin_ray {a : Ray d} (ha : IsRay a) :
    spin (wedge a.1 a.2) a.1 = a.2 := by
  rw [spin_wedge, real_inner_self_eq_norm_sq, ha.1, real_inner_comm a.1, ha.2,
    one_pow, one_smul, zero_smul, sub_zero]

/-- Limit in the convention of osculating elements g,ℓ (apocenter direction
and associated angular momentum covector). -/
lemma osculating :
    Tendsto (fun p : Pt d =>
      let g := Kepler.axis (s.k m) p.1.2 p.2.2
      (g, spin (wedge p.1.2 p.2.2) g))
      (tailFilter s m h x dir) (𝓝 r.2) := by
  have hn := E.ecc.norm
  rw [norm_smul, E.rays.2.1, mul_one, norm_neg, Real.norm_of_nonneg E.noncirc.le] at hn
  have hg := ((hn.inv₀ E.noncirc.ne').smul E.ecc).neg
  rw [neg_smul, smul_neg, neg_neg, inv_smul_smul₀ E.noncirc.ne'] at hg
  have hl := spin.isBoundedBilinearMap.continuous.continuousAt.tendsto.comp
    (E.binary_angular.prodMk_nhds hg)
  rw [spin_ray E.rays.2] at hl
  exact hg.prodMk_nhds hl

/-- The regularized flow exists all the way out this end. -/
lemma mem_times {t : ℝ} (ht : 0 ≤ t) : dir.time t ∈ (sys m d).times h x := by
  obtain ⟨a, ha, _, _, hp⟩ := E.exists_apo t
  have hr := (sys m d).ordConnected_times h x
  have h₀ := RegSys.zero_mem_times.mpr E.good
  have h₁ : dir.time a ∈ (sys m d).times h x := ⟨_, hp⟩
  cases dir
  · exact hr.out h₀ h₁ ⟨ht, ha⟩
  · exact hr.out h₁ h₀ ⟨neg_le_neg ha, neg_nonpos.mpr ht⟩

/-- Limits through ordinary times give control of all late-time positions,
since contacts are isolated and position is continuous. -/
private lemma positions {S : Set (Q d)} (hc : IsClosed S)
    (hs : ∀ᶠ p in tailFilter s m h x dir, p.1 ∈ S) :
    ∀ᶠ t in atTop, position s m ((sys m d).flow h (dir.time t) x) ∈ S := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_tailFilter.mp hs)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
  have ha := (sys_valid E.mass d).arc_flow h x
  have hc₀ : ContinuousOn (position s m) {z | (sys m d).Good h z} :=
    (Split.A.changeQ s m).continuous.comp_continuousOn (continuousOn_position E.mass d h)
  have hpos := hc₀.comp ha.continuous (fun _ h => ha.good h)
  have hd : Continuous dir.time := by
    cases dir
    · exact continuous_id
    · exact continuous_id.neg
  have hi : Function.Injective dir.time := by
    cases dir
    · exact Function.injective_id
    · exact neg_injective
  have hu : Tendsto dir.time (𝓝[>] t) (𝓝[(sys m d).times h x] (dir.time t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt.continuousWithinAt,
      Eventually.mono self_mem_nhdsWithin fun _ h => E.mem_times (ht₀.trans (le_of_lt h))⟩
  have hm := E.mem_times ht₀
  refine hc.mem_of_tendsto ((hpos _ hm).tendsto.comp hu) ?_
  filter_upwards [hu.eventually (ha.isolated hm), self_mem_nhdsWithin] with u ho (hu' : t < u)
  have hm' := E.mem_times (ht₀.trans hu'.le)
  have ho' := ho (hi.ne hu'.ne')
  have he := s.ord_read E.mass (ha.good hm') ho'
  have hp := (s.ordinary_ord E.mass).mp (he.symm ▸ ho')
  simp only [Function.comp_apply]
  rw [← he, position_ord E.mass hp]
  exact hT _ (ht.trans hu'.le) _ hp (by rw [he]; exact (sys m d).pass_flow hm')

lemma outer_radius_all : Tendsto
    (fun t => ‖(position s m ((sys m d).flow h (dir.time t) x)).1‖) atTop atTop :=
  tendsto_atTop.2 fun R =>
    E.positions (isClosed_le continuous_const continuous_fst.norm)
      (E.outer_radius.eventually (eventually_ge_atTop R))

private lemma bounded :
    ∃ C, ∀ᶠ p in tailFilter s m h x dir, ‖p.1.2‖ ≤ C := by
  obtain ⟨a, ha, h0⟩ := exists_between E.bound
  refine ⟨s.k m / -a, ?_⟩
  filter_upwards [E.energy.eventually (gt_mem_nhds ha)] with p hp
  rw [Kepler.energy] at hp
  est [h0, hp, s.k_pos E.mass]

lemma binary_bound :
    ∃ C, ∀ᶠ t in atTop, ‖(position s m ((sys m d).flow h (dir.time t) x)).2‖ ≤ C :=
  E.bounded.imp fun _ => E.positions (isClosed_le continuous_snd.norm continuous_const)

/-- The two other pair distances diverge (here in mass metric units). -/
lemma other_pairs {s' : Split} (hs : s' ≠ s) :
    Tendsto (fun t =>
      ‖(s.changeQ s' m (position s m ((sys m d).flow h (dir.time t) x))).2‖) atTop atTop := by
  have hx : Tendsto (fun p => ‖p.1.1‖⁻¹ • p.1) (tailFilter s m h x dir)
      (𝓝 (r.1.1, (0 : V d))) := by
    obtain ⟨C, hC⟩ := E.bounded
    refine E.outer_ray.fst_nhds.prodMk_nhds
      (squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop E.outer_radius (a := C)))
    filter_upwards [hC] with p hp
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    est [hp]
  have hu : Tendsto (fun p => ‖(s.changeQ s' m p.1).2‖)
      (tailFilter s m h x dir) atTop := by
    have hlim := (s.changeQ s' m).continuous.continuousAt.tendsto.comp hx
    have hn := s.changeQ_snd_ne_zero E.mass hs (x := r.1.1)
      (norm_ne_zero_iff.mp (E.rays.1.1.trans_ne one_ne_zero))
    refine (E.outer_radius.atTop_mul_pos (norm_pos_iff.mpr hn) hlim.snd_nhds.norm).congr' ?_
    filter_upwards [E.outer_radius.eventually (eventually_gt_atTop 0)] with p hp
    simp only [Function.comp_apply, map_smul, Prod.smul_snd, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_inv_cancel_left₀ hp.ne']
  exact tendsto_atTop.2 fun R =>
    E.positions (isClosed_le continuous_const (s.changeQ s' m).continuous.snd.norm)
      (hu.eventually (eventually_ge_atTop R))

lemma binary_separated (hr : r.2.2 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop,
      c ≤ ‖(position s m ((sys m d).flow h (dir.time t) x)).2‖ := by
  have hj := E.binary_angular.norm
  rw [norm_wedge_of_orthogonal E.rays.2.2, E.rays.2.1, one_mul] at hj
  obtain ⟨a, ha, hlt⟩ := exists_between (norm_pos_iff.mpr hr)
  have hk := s.k_pos E.mass
  refine ⟨a ^ 2 / (2 * s.k m), by positivity,
    E.positions (isClosed_le continuous_const continuous_snd.norm) ?_⟩
  filter_upwards [hj.eventually (lt_mem_nhds hlt), E.energy.eventually (gt_mem_nhds E.bound)]
    with p hp he
  have hp' := hp.trans_le (norm_wedge_le ..)
  rw [Kepler.energy] at he
  show _ ≤ ‖p.1.2‖
  est [ha, hp', hk, he]

lemma eventually_ordinary (hr : r.2.2 ≠ 0) :
    ∀ᶠ t in atTop, ((sys m d).flow h (dir.time t) x).Ordinary := by
  have he : ∀ᶠ t in atTop, position s m ((sys m d).flow h (dir.time t) x) ∈ s.domQ m := by
    refine eventually_all.mpr fun s' => ?_
    by_cases hs : s' = s
    · obtain ⟨_, hc, h⟩ := E.binary_separated hr
      filter_upwards [h] with t ht
      rw [hs, s.changeQ_self E.mass]
      exact norm_pos_iff.mp (hc.trans_le ht)
    · exact ((E.other_pairs hs).eventually (eventually_gt_atTop 0)).mono
        fun _ ht => norm_pos_iff.mp ht
  filter_upwards [he, eventually_ge_atTop (0 : ℝ)] with t ht ht₀
  have hR := sys_valid E.mass d
  have hg := (hR.arc_flow h x).good (E.mem_times ht₀)
  rcases hg.ordinary_or_contact hR with h|⟨i, hi⟩
  · exact h
  · have hd := (Split.A.changeQ_mem_domQ s E.mass).mp ht
    exact (hd i ((hg.contact_iff hR).mp hi)).elim

/-- Thus when the limiting binary cotangent momentum is nonzero, all the limits
through ordinary times hold along the whole late-time trajectory. -/
lemma tendsto_tail (hr : r.2.2 ≠ 0) :
    Tendsto (fun t => Split.A.change s m (((sys m d).flow h (dir.time t) x).read none))
      atTop (tailFilter s m h x dir) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
  filter_upwards [eventually_tailFilter.mp hS, E.eventually_ordinary hr,
    eventually_ge_atTop (0 : ℝ)] with t ht ho ht₀
  have hp : Pass m h x _ _ := (sys m d).pass_flow (E.mem_times ht₀)
  have he := s.ord_read E.mass hp.good_right ho
  exact ht _ ((s.ordinary_ord E.mass).mp (he.symm ▸ ho)) (by rwa [he])

end Escape

end OAI.MathematicalPhysics.NewtonianGravity.Two
