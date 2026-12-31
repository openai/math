module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Triple.BasicProps
public import OAI.MathematicalPhysics.NewtonianGravity.PackingNC
public import OAI.MathematicalPhysics.NewtonianGravity.GeographicPrimitive
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
public import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit

/-!
# Construction of epoch cuts

Proof of the `EpochSpec` interface.

* Apocenter transversality and energy correction
* Trial points, reading, uniqueness and symmetries
* NC regularity
* Primitive and form computations
* Assembly, including bridge to the regularized Slice API

This construction is standalone (in particular the radius correction works
regardless of prospective uses of the cut in an escape or winding argument).
-/

public section
noncomputable section

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastAng

/-!
## Apocenter transversality and energy correction

At fixed instantaneous rays (including angular momenta), outer radial position and
velocity, and zero inner radial velocity, we solve for inner radius given total
energy. The derivative wrt log radius is minus the radial stopping derivative.
Thus at a transverse apocenter it is strictly positive.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Geographic Filter
open scoped RealInnerProductSpace Topology
variable {d : ℕ}

namespace Triple

namespace Split

variable {s : Split} {m : M} {z : Pt d}

/-- Second derivative of half squared inner radius. -/
@[expose] def apoTest (s : Split) (m : M) (z : Pt d) : ℝ :=
  ⟪z.2.2, z.2.2⟫ + ⟪z.1.2, (s.accel m z.1).2⟫

lemma IsApo.test (ha : s.IsApo m z) : s.apoTest m z < 0 :=
  ha.strict

lemma continuousAt_apoTest (hm : m.Pos) (hz : z ∈ s.dom m) :
    ContinuousAt (fun p : M × Pt d => s.apoTest p.1 p.2) (m, z) := by
  have h : ContinuousAt (fun p : M × Pt d => s.accel p.1 p.2.1) (m, z) :=
    (s.ncAt_accel hm (q := z.1) hz).analyticAt.continuousAt.comp'
      (f := fun p : M × Pt d => (p.1, p.2.1)) (x := (m, z))
      (continuousAt_fst.prodMk continuousAt_snd.fst)
  exact (continuousAt_snd.snd.snd.inner continuousAt_snd.snd.snd).add
    (continuousAt_snd.fst.snd.inner h.snd)

/-- Transverse apocenter condition persists on the stationarity locus. -/
lemma IsApo.eventually (ha : s.IsApo m z) (hm : m.Pos) :
    ∀ᶠ p : M × Pt d in 𝓝 (m, z), ⟪p.2.1.2, p.2.2.2⟫ = 0 → s.IsApo p.1 p.2 := by
  filter_upwards [(s.isOpen_dom_joint d).mem_nhds ⟨hm, ha.dom⟩,
    (continuousAt_apoTest hm ha.dom).eventually (gt_mem_nhds ha.test)]
    with p hp he h using ⟨hp.2, h, he⟩

end Split

@[expose] def innerDil (z : Pt d) : Pt d := ((0, z.1.2), (0, -z.2.2))

lemma hasDerivAt_apoState (a : Rays d) (rp : Pair) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (apoState a rp) (ρ⁻¹ • innerDil (apoState a rp ρ)) ρ := by
  have e : ρ⁻¹ • innerDil (apoState a rp ρ) =
      ((0, (1:ℝ) • a.2.1), (0, (-(ρ^2)⁻¹) • a.2.2)) := by
    simp only [innerDil, apoState, Prod.smul_mk, smul_zero, inv_smul_smul₀ hρ, one_smul,
      smul_neg, smul_smul, neg_smul, sq, mul_inv]
  rw [e]
  have hx := (hasDerivAt_const ρ (rp.1 • a.1.1)).prodMk ((hasDerivAt_id ρ).smul_const a.2.1)
  have hv := (hasDerivAt_const ρ (rp.2 • a.1.1 + rp.1⁻¹ • a.1.2)).prodMk
    ((hasDerivAt_inv hρ).smul_const a.2.2)
  exact hx.prodMk hv

lemma Split.innerDil_test (s : Split) (m : M) (z : Pt d) :
    form d (s.vec m z) (innerDil z) = -(s.apoTest m z) := by
  rw [form_apply, pairing_apply, pairing_apply]
  simp only [innerDil, Split.vec, Split.apoTest, inner_zero_left, inner_zero_right, zero_add,
    inner_neg_right, neg_add, sub_eq_add_neg]

lemma Split.hasDerivAt_apoEnergy {s : Split} {m : M} {a : Rays d} {rp : Pair} {ρ : ℝ}
    (hm : m.Pos) (hρ : ρ ≠ 0) (hz : apoState a rp ρ ∈ s.dom m) :
    HasDerivAt (fun ρ => s.H m (apoState a rp ρ))
      (ρ⁻¹ * -(s.apoTest m (apoState a rp ρ))) ρ := by
  have h := (s.hasFDerivAt_H hm hz).comp_hasDerivAt ρ (hasDerivAt_apoState a rp hρ)
  rw [map_smul, s.innerDil_test] at h
  exact h

end Triple
namespace Two.EpochCut
open Triple

variable {c : EpochCut} {v : Vars d} {ρ : ℝ}

lemma energy_deriv (hm : v.1.Pos) (hp : 0 < ρ)
    (ha : c.split.IsApo v.1 (raw v ρ)) :
    DifferentiableAt ℝ (c.energy v) ρ ∧ 0 < deriv (c.energy v) ρ := by
  have h : HasDerivAt (c.energy v) (ρ⁻¹ * -(c.split.apoTest v.1 (raw v ρ))) ρ :=
    Split.hasDerivAt_apoEnergy hm hp.ne' ha.dom
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv]
  exact mul_pos (inv_pos.mpr hp) (neg_pos.mpr ha.test)

namespace Good

variable (h : c.Good v)
include h

lemma deriv_pos (hr : ρ ∈ Set.Icc c.lo c.hi) :
    DifferentiableAt ℝ (c.energy v) ρ ∧ 0 < deriv (c.energy v) ρ :=
  energy_deriv h.mass (h.lo_pos.trans_le hr.1) (h.apo _ hr)

lemma continuousOn : ContinuousOn (c.energy v) (Set.Icc c.lo c.hi) :=
  fun _ hr => (h.deriv_pos hr).1.continuousAt.continuousWithinAt

lemma strictMonoOn : StrictMonoOn (c.energy v) (Set.Icc c.lo c.hi) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..) h.continuousOn fun _ hr =>
    (h.deriv_pos (interior_subset hr)).2

lemma exists_radius : ∃ ρ, c.HasRadius v ρ :=
  intermediate_value_Ioo h.lt.le h.continuousOn ⟨h.left, h.right⟩

lemma hasRadius : c.HasRadius v (c.radius v) :=
  Classical.epsilon_spec h.exists_radius

lemma radius_mem : c.radius v ∈ Set.Ioo c.lo c.hi :=
  h.hasRadius.1

lemma radius_pos : 0 < c.radius v :=
  h.lo_pos.trans h.radius_mem.1

lemma radius_eq (hr : c.HasRadius v ρ) : c.radius v = ρ :=
  h.strictMonoOn.injOn (Set.Ioo_subset_Icc_self h.radius_mem)
    (Set.Ioo_subset_Icc_self hr.1) (h.hasRadius.2.trans hr.2.symm)

lemma isApo : c.split.IsApo v.1 (c.decode v) :=
  h.apo _ (Set.Ioo_subset_Icc_self h.radius_mem)

lemma H : c.split.H v.1 (c.decode v) = v.2.1 :=
  h.hasRadius.2

end Good

lemma through {s : Split} (hm : v.1.Pos) (hv : Admissible v.2.2.1 v.2.2.2)
    (stop : ∀ r : ℝ, ⟪(raw v r).1.2, (raw v r).2.2⟫ = 0)
    (hp : 0 < ρ) (ha : s.IsApo v.1 (raw v ρ))
    (he : s.H v.1 (raw v ρ) = v.2.1) :
    ∃ c : EpochCut, c.split = s ∧ c.Good v ∧ ρ ∈ Set.Ioo c.lo c.hi := by
  have hb : ContinuousAt (raw v) ρ :=
    (hasDerivAt_apoState _ _ hp.ne').continuousAt
  have near : ∀ᶠ r in 𝓝 ρ, 0 < r ∧ s.IsApo v.1 (raw v r) := by
    refine (eventually_gt_nhds hp).and ?_
    have hc : ContinuousAt (fun r => (v.1, raw v r)) ρ :=
      continuousAt_const.prodMk hb
    exact (hc.eventually (ha.eventually hm)).mono fun r h => h (stop r)
  obtain ⟨a, b, hr, hr', sub⟩ := exists_Icc_mem_subset_of_mem_nhds near
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hr'
  have hab := hr'.1.trans hr'.2
  have left : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have right : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  let c : EpochCut := ⟨s, a, b⟩
  change c.energy v ρ = v.2.1 at he
  have der {r} (h : r ∈ Set.Icc a b) :=
    energy_deriv (c := c) hm (sub h).1 (sub h).2
  have mono : StrictMonoOn (c.energy v) (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun _ h => (der h).1.continuousAt.continuousWithinAt)
      (fun _ h => (der (interior_subset h)).2)
  exact ⟨c, rfl, { mass := hm
                   adm := hv
                   lo_pos := (sub left).1
                   lt := hab
                   apo := fun _ h => (sub h).2
                   left := (mono left hr hr'.1).trans_eq he
                   right := he ▸ mono hr right hr'.2 }, hr'⟩

lemma Good.eventually_of_trial (h : c.Good v)
    (cont : ∀ r : ℝ, 0 < r →
      ContinuousAt (fun p : Vars d × ℝ => raw p.1 p.2) (v, r))
    (adm : ∀ᶠ v' : Vars d in 𝓝 v, v'.1.Pos ∧ Admissible v'.2.2.1 v'.2.2.2 ∧
      ∀ r, ⟪(raw v' r).1.2, (raw v' r).2.2⟫ = 0) :
    ∀ᶠ v' in 𝓝 v, c.Good v' := by
  have apo : ∀ᶠ v' in 𝓝 v, ∀ r ∈ Set.Icc c.lo c.hi,
      c.split.IsApo v'.1 (raw v' r) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
    have hb : ContinuousAt (fun p : Vars d × ℝ => (p.1.1, raw p.1 p.2)) (v, r) :=
      continuousAt_fst.fst.prodMk (cont r (h.lo_pos.trans_le hr.1))
    have hh := hb.eventually ((h.apo r hr).eventually h.mass)
    have he : ContinuousAt Prod.fst (v, r) := continuousAt_fst
    filter_upwards [hh, he.eventually adm] with p hp ha using hp (ha.2.2 p.2)
  have ce (r) (hr : r ∈ Set.Icc c.lo c.hi) :
      ContinuousAt (fun v => c.energy v r) v := by
    have f : ContinuousAt (fun v => raw v r) v :=
      (cont r (h.lo_pos.trans_le hr.1)).comp'
        (f := fun v => (v, r)) (continuousAt_id.prodMk continuousAt_const)
    unfold energy
    exact (c.split.ncAt_H h.mass (h.apo r hr).dom).analyticAt.continuousAt.comp'
      (f := fun v => (v.1, raw v r)) (x := v) (continuousAt_fst.prodMk f)
  have target : ContinuousAt (fun v => v.2.1) v :=
    continuousAt_snd.fst
  filter_upwards [adm, apo, (ce _ ⟨le_rfl, h.lt.le⟩).eventually_lt target h.left,
    target.eventually_lt (ce _ ⟨h.lt.le, le_rfl⟩) h.right] with v ha hb hl hr
  exact ⟨ha.1, ha.2.1, h.lo_pos, h.lt, hb, hl, hr⟩

end Two.EpochCut
end OAI.MathematicalPhysics.NewtonianGravity

/-!
## Epoch construction: trial points, reading, uniqueness and symmetries
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.EpochCut
open Triple Geographic Final
open scoped RealInnerProductSpace

variable {d : ℕ} (hd : d = 2 ∨ d = 3)
  {θ j ρ : ℝ} {x : Pt d} {z : Port d} {c : EpochCut}

lemma Admissible.reducedOK (hz : Admissible j z) : ReducedOK j z.1 :=
  fun _ => hz.area.trans_le (le_abs_self j)

private lemma unit_lon {v : V d} (hv : v ≠ 0) :
    LongitudeOK θ (unitDir v) ↔ LongitudeOK θ v := by
  unfold LongitudeOK
  rw [unitDir, map_smul, real_inner_smul_right,
    mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hv))]

lemma Readable.ne (hx : Readable θ x) : x.1.1 ≠ 0 := by
  intro h
  have := hx.outer
  rw [h, map_zero, inner_zero_right] at this
  exact (lt_irrefl _ this)

lemma Readable.longitudeOK (hx : Readable θ x) :
    LongitudeOK θ (rays x).1.1 :=
  (unit_lon hx.ne).mpr hx.outer

include hd

lemma Readable.geoOK (hx : Readable θ x) : GeoOK (rays x) :=
  let h := isRays_rays hx.ne hx.inner
  ⟨h, spin_ne_of_longitudeOK hd h.1.1 hx.longitudeOK,
    (neg_lt_iff_pos_add'.mp hx.stereo).ne'⟩

omit hd in
private lemma readable_of (ho : x.1.1 ≠ 0) (hi : x.1.2 ≠ 0)
    (hg : GeoOK (rays x)) (hl : LongitudeOK θ (rays x).1.1) : Readable θ x := by
  refine ⟨(unit_lon ho).mp hl, hi, ?_⟩
  have h := abs_real_inner_le_norm (rays x).1.1 (rays x).2.1
  rw [hg.1.1.1, hg.1.2.1, mul_one] at h
  exact (abs_le.mp h).1.lt_of_ne (fun he => hg.2.2 (by rw [← he, add_neg_cancel]))

lemma trial_stop (j) (z : Port d) (ρ) :
    ⟪(trial j z ρ).1.2, (trial j z ρ).2.2⟫ = 0 :=
  apoState_orth (isRays_reduced hd 0 j z.1) z.2 ρ

lemma trial_facts (hz : Admissible j z) (hp : 0 < ρ) : TrialFacts j z ρ := by
  have ok := hz.reducedOK
  have hg := geoOK_reduced hd ok 0
  have hl := longitudeOK_reduced hd ok 0
  let x := trial j z ρ
  have ho : outerRad x = z.2 := outerRad_apoState hg.1 hz.outer _
  have hi : innerRad x = (ρ, 0) := innerRad_apoState hg.1 z.2 hp
  have hr : rays x = reduced 0 j z.1 := rays_apoState hg.1 hz.outer hp
  refine ⟨ho, hi, trial_stop hd j z ρ, hr, ?_, ?_, ?_, ?_⟩
  · change J x = _
    rw [← totalJ_rays, hr, totalJ_reduced hd ok]
  · have po : 0 < (outerRad x).1 := ho.symm ▸ hz.outer
    have pi : 0 < (innerRad x).1 := hi.symm ▸ hp
    exact readable_of (norm_pos_iff.mp po) (norm_pos_iff.mp pi) (hr.symm ▸ hg) (hr.symm ▸ hl)
  · change longitude 0 (rays x).1.1 = _
    rw [hr, longitude_reduced hd ok]
    simp [Real.pi_pos]
  · change ((fullInv 0 (rays x)).2, outerRad x) = _
    rw [ho, hr, fullInv_snd hd hg hl, readZ_reduced hd ok]

variable {s : Split} {m : M} {h : ℝ}

lemma trial_exists_cut (hm : m.Pos) (hz : Admissible j z) (hp : 0 < ρ)
    (ha : s.IsApo m (trial j z ρ)) (hh : s.H m (trial j z ρ) = h) :
    ∃ c : EpochCut, c.split = s ∧ c.Good (m, h, j, z) ∧ ρ ∈ Set.Ioo c.lo c.hi := by
  refine through hm hz ?_ hp ?_ ?_ <;> simp only [raw]
  · exact trial_stop hd j z
  · exact ha
  · exact hh

private lemma area_of_ok (hj : 0 < j) {z : Center d} (ok : ReducedOK j z) :
    |Center.area d z| < j := by
  rcases hd with rfl | rfl
  · rwa [Center.area_two, abs_zero]
  · exact (abs_of_pos hj) ▸ (ok rfl :)

lemma read_facts (hr : Readable θ x) (hm : m.Pos) (hj : 0 < j)
    (ha : s.IsApo m x) (hh : s.H m x = h) (hJ : J x = j • north d) :
    ReadFacts s m h j θ x := by
  let z := read θ x
  let φ := readLon θ x
  let R := azimuth d (-φ)
  let ρ := ‖x.1.2‖
  have hg := hr.geoOK hd
  have hl := hr.longitudeOK
  have hJ' := (totalJ_rays x).trans hJ
  obtain ⟨ok, he⟩ : ReducedOK j z.1 ∧ reduced φ j z.1 = rays x := by
    have e : z.1 = readZ (rays x).1.1 (rays x).2 := fullInv_snd hd hg hl
    rw [e]
    exact reduced_readZ hd hg hJ' (fun _ => hj.ne') hl
  have adm : Admissible j z := ⟨norm_pos_iff.mpr hr.ne, area_of_ok hd hj ok⟩
  have shift : mapRays R (rays x) = reduced 0 j z.1 := by
    change rotate (azimuth d (-φ)) (rays x) = _
    rw [← he, ← reduced_shift hd, neg_add_cancel]
  have eq : trial j z ρ = mapPt R x := by
    change apoState _ (outerRad x) ‖x.1.2‖ = _
    rw [← shift, apoState_map, apoState_rays hr.ne hr.inner ha.stop]
  have hR := (isRot_azimuth hd (-φ)).norm_map
  have hs : s.H m (trial j z ρ) = h := by rw [eq, Split.H_mapPt _ _ hR, hh]
  have hax : s.IsApo m (trial j z ρ) := eq.symm ▸ (ha.map hR)
  refine ⟨adm, eq.symm, ?_, trial_exists_cut hd hm adm (norm_pos_iff.mpr hr.inner) hax hs⟩
  rintro c rfl hg hb
  rw [decode, hg.radius_eq ⟨hb, hs⟩]
  exact eq

/-! ### Uniqueness modulo rotations -/

variable {R : V d →L[ℝ] V d} {v v' : Vars d}

lemma Good.trialFacts (hg : c.Good v) :
    TrialFacts v.2.2.1 v.2.2.2 (c.radius v) :=
  trial_facts hd hg.adm hg.radius_pos

lemma Good.rays_eq (hg : c.Good v) :
    rays (c.decode v) = reduced 0 v.2.2.1 v.2.2.2.1 :=
  (hg.trialFacts hd).rays

lemma decode_inj_rot (g : c.Good v) (g' : c.Good v') (hm : v.1 = v'.1) (hR : IsRot R)
    (heq : mapPt R (c.decode v) = c.decode v') :
    v = v' ∧ R = 1 := by
  have hv := g.adm.reducedOK
  have hv' := g'.adm.reducedOK
  have he : rotate R (reduced 0 v.2.2.1 v.2.2.2.1) = reduced 0 v'.2.2.1 v'.2.2.2.1 := by
    rw [← g.rays_eq hd, ← g'.rays_eq hd, ← heq, rays_mapPt hR.norm_map]; rfl
  have hr := readFrame_rotate hd hR (reduced 0 v.2.2.1 v.2.2.2.1)
  rw [he, readFrame_reduced_zero hd g.adm.pos hv, mul_one,
    readFrame_reduced_zero hd g'.adm.pos hv'] at hr
  subst R
  rw [rotate_one] at he
  obtain ⟨-, hj, ha⟩ := (reduced_eq_reduced_iff hd hv hv' 0 0).mp he
  change c.decode v = c.decode v' at heq
  refine ⟨Prod.ext hm (Prod.ext ?_ (Prod.ext hj (Prod.ext ha ?_))), rfl⟩
  · rw [← g.H, ← g'.H, hm, heq]
  · exact (g.trialFacts hd).outer.symm.trans
      ((congrArg outerRad heq).trans (g'.trialFacts hd).outer)

lemma decodeA_inj_rot (g : c.Good v) (g' : c.Good v') (hm : v.1 = v'.1) (hR : IsRot R)
    (heq : mapPt R (c.decodeA v) = c.decodeA v') :
    v = v' ∧ R = 1 := by
  apply decode_inj_rot hd g g' hm hR
  have h := congrArg (Split.A.change c.split v.1) heq
  rw [Split.change_mapPt, decodeA, Split.change_change _ _ _ g.mass,
    Split.change_self _ g.mass, hm, decodeA, Split.change_change _ _ _ g'.mass,
    Split.change_self _ g'.mass] at h
  exact h

lemma state_inj_rot {x x' : EpochLoc d} (g : c.Valid x) (g' : c.Valid x')
    (hm : x.2.1.2 = x'.2.1.2) (hR : IsRot R)
    (heq : mapPt R (c.state x) = c.state x') :
    x = x' ∧ R = 1 := by
  have h : (vars x).1 = (vars x').1 := by simp only [vars, Param.mass, hm]
  obtain ⟨he, hr⟩ := decodeA_inj_rot hd g g' h hR heq
  simp only [vars, Prod.mk.injEq] at he
  exact ⟨Prod.ext he.2.1 (Prod.ext (Prod.ext he.2.2.1 hm)
    (pcRead_injective hd he.2.2.2)), hr⟩

/-! ### Plane inclusion and flip -/

omit hd

private lemma equivariance {d' : ℕ} (c : EpochCut) {f : V d →L[ℝ] V d'}
    (hf : ∀ a, ‖f a‖ = ‖a‖) (m : M) (h j : ℝ) (w : Pair) {z : Center d} {z' : Center d'}
    (ha : |Center.area d' z'| = |Center.area d z|)
    (hr : reduced 0 j z' = mapRays f (reduced 0 j z)) :
    let v := (m, h, j, z, w)
    let v' := (m, h, j, z', w)
    (c.Good v' ↔ c.Good v) ∧ c.decodeA v' = mapPt f (c.decodeA v) := by
  intro v v'
  have raw_eq (ρ) : raw v' ρ = mapPt f (raw v ρ) :=
    show apoState (reduced 0 j z') w ρ = _ by rw [hr, apoState_map]; rfl
  have he : c.energy v' = c.energy v := by
    funext ρ
    rw [energy, raw_eq, Split.H_mapPt _ _ hf]
    rfl
  have adm : Admissible j (z', w) ↔ Admissible j (z, w) :=
    ⟨fun h => ⟨h.outer, ha ▸ (h.area :)⟩, fun h => ⟨h.outer, ha.symm ▸ (h.area :)⟩⟩
  have apo (ρ) : c.split.IsApo m (raw v' ρ) ↔ c.split.IsApo m (raw v ρ) := by
    rw [raw_eq]
    exact Split.isApo_map_iff hf
  refine ⟨⟨fun g => ?_, fun g => ?_⟩, ?_⟩
  · exact ⟨g.mass, adm.mp g.adm, g.lo_pos, g.lt, fun _ h => (apo _).mp (g.apo _ h),
      he ▸ g.left, he ▸ g.right⟩
  · exact ⟨g.mass, adm.mpr g.adm, g.lo_pos, g.lt, fun _ h => (apo _).mpr (g.apo _ h),
      he.symm ▸ g.left, he.symm ▸ g.right⟩
  · have er : c.radius v' = c.radius v := by
      unfold radius HasRadius
      rw [he]
    rw [decodeA, decode, er, raw_eq, Split.change_mapPt]; rfl

lemma equivariance_up (c : EpochCut) (x : EpochLoc 2) :
    (c.Valid (up x) ↔ c.Valid x) ∧ c.state (up x) = mapPt planeIncl (c.state x) :=
  (equivariance c norm_planeIncl x.2.1.mass x.1 x.2.1.1 (pcRead 2 x.2.2).2
    (by rw [Center.area_incl, Center.area_two]) (reduced_incl _ _ (pcRead 2 x.2.2).1) :)

lemma equivariance_flip (c : EpochCut) (x : EpochLoc 3) :
    (c.Valid (flip x) ↔ c.Valid x) ∧ c.state (flip x) = mapPt (flipAxis 3 2) (c.state x) :=
  (equivariance c (isOrth_flipAxis 3 2).norm_map x.2.1.mass x.1 x.2.1.1 (pcRead 3 x.2.2).2
    (by rw [Center.area_equator, abs_neg])
    (reduced_equator (.inr rfl) _ _ (pcRead 3 x.2.2).1) :)

end OAI.MathematicalPhysics.NewtonianGravity.Two.EpochCut

/-!
## Epoch construction: NC regularity
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.EpochCut
open Triple Geographic Final NC Filter
open scoped RealInnerProductSpace Topology

variable {d : ℕ} {θ : ℝ} {x : Pt d} {v : Vars d} {c : EpochCut}

private lemma ncAt_readZ (hd : d = 2 ∨ d = 3) {z : Rays d} (hg : GeoOK z) :
    NCAt (fun z => readZ z.1.1 z.2) z := by
  simp only [readZ_def]
  nc [hg.2.1]
  simp only [mapRay_apply, vadj_inner_right]
  rw [geoFrame_axis hd hg.1.1.1 hg.2.1]
  exact hg.2.2

lemma ncAt_ray {q : V d} (hq : q ≠ 0) (p : V d) :
    NCAt (fun x => ray x.1 x.2) (q, p) := by
  unfold ray
  nc

lemma ncAt_rays (ho : x.1.1 ≠ 0) (hi : x.1.2 ≠ 0) : NCAt rays x :=
  ((NCAt.id.fst.fst.pair NCAt.id.snd.fst).andThen (ncAt_ray ho _)).pair
    ((NCAt.id.fst.snd.pair NCAt.id.snd.snd).andThen (ncAt_ray hi _))

lemma ncAt_outerRad (ho : x.1.1 ≠ 0) : NCAt outerRad x := by
  unfold outerRad radial
  nc

lemma Readable.eventually (hr : Readable θ x) :
    ∀ᶠ z in 𝓝 (θ, x), Readable z.1 z.2 := by
  have ho : NCAt (fun z => ⟪axis d 0, azimuth d (-z.1) z.2.1.1⟫) (θ, x) := by nc
  have hi : ContinuousAt (fun z => z.2.1.2) (θ, x) := continuousAt_snd.fst.snd
  have hs : NCAt (fun z => ⟪unitDir z.2.1.1, unitDir z.2.1.2⟫) (θ, x) := by nc [hr.ne, hr.inner]
  filter_upwards [ho.continuousAt.eventually (lt_mem_nhds hr.outer),
    hi.eventually_ne hr.inner, hs.continuousAt.eventually (lt_mem_nhds hr.stereo)]
    with z h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

lemma read_open (d : ℕ) : IsOpen {u : ℝ × Pt d | Readable u.1 u.2} :=
  isOpen_iff_mem_nhds.mpr (fun _ h => Readable.eventually h)

lemma read_nc (hd : d = 2 ∨ d = 3) (hr : Readable θ x) :
    NCAt (fun u => (readLon u.1 u.2, read u.1 u.2)) (θ, x) := by
  have h := NCAt.id (x := (θ, x))
  have ha := h.snd.andThen (ncAt_rays hr.ne hr.inner)
  have hl := h.fst.Geographic_longitude ha.fst.fst (ne_of_gt hr.longitudeOK)
  have hz := ha.andThen (ncAt_readZ hd (hr.geoOK hd))
  refine hl.pair (NCAt.pair ?_ (h.snd.andThen (ncAt_outerRad hr.ne)))
  exact hz.congr (hr.eventually.mono fun _ h => (fullInv_snd hd (h.geoOK hd) h.longitudeOK).symm)

/-! ### Radius solve -/

lemma ncAt_apoState (a : Rays d) {w : Pair} {ρ : ℝ} (hw : w.1 ≠ 0) (hp : ρ ≠ 0) :
    NCAt (fun x => apoState x.1 x.2.1 x.2.2) (a, w, ρ) := by
  unfold apoState
  nc

lemma ncAt_raw (h : Admissible v.2.2.1 v.2.2.2) {ρ : ℝ} (hp : 0 < ρ) :
    NCAt (fun z => raw z.1 z.2) (v, ρ) := by
  have ha : NCAt (fun z => reduced 0 z.1.2.2.1 z.1.2.2.2.1) (v, ρ) := by nc [h.reducedOK]
  exact (ha.pair (NCAt.id.fst.snd.snd.snd.snd.pair NCAt.id.snd)).andThen
    (ncAt_apoState _ h.outer.ne' hp.ne')

private lemma invert {f : ℝ → ℝ} {x : ℝ} (h : deriv f x ≠ 0) :
    (fderiv ℝ f x).IsInvertible := by
  rw [← toSpanSingleton_deriv]
  exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ h), rfl⟩

variable (hd : d = 2 ∨ d = 3)
include hd

namespace Good
variable (g : c.Good v)
include g

lemma eventually : ∀ᶠ v' in 𝓝 v, c.Good v' := by
  refine g.eventually_of_trial (fun _ hp => (ncAt_raw g.adm hp).continuousAt) ?_
  have a : NCAt (fun v => Center.area d v.2.2.2.1) v := by nc
  have b : ContinuousAt (fun v => v.2.2.1) v := continuousAt_snd.snd.fst
  have r : ContinuousAt (fun v => v.2.2.2.2.1) v := continuousAt_snd.snd.snd.snd.fst
  have m : ∀ᶠ v' in 𝓝 v, ∀ i, 0 < v'.1 i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (g.mass i))
  filter_upwards [m, a.continuousAt.abs.eventually_lt b g.adm.area,
    r.eventually (lt_mem_nhds g.adm.outer)] with w hm ha hr
  exact ⟨hm, ⟨hr, ha⟩, trial_stop hd _ _⟩

lemma ncRadius : NCAt c.radius v := by
  have hr := ncAt_raw g.adm g.radius_pos
  have he := (NCAt.id.fst.fst.pair hr).andThen (c.split.ncAt_H g.mass g.isApo.dom)
  have hf : NCAt (fun z => c.energy z.1 z.2 - z.1.2.1) (v, c.radius v) :=
    he.sub NCAt.id.fst.snd.fst
  have de := (g.deriv_pos (Set.Ioo_subset_Icc_self g.radius_mem)).2
  have hi : (fderiv ℝ (fun r => c.energy v r - v.2.1) (c.radius v)).IsInvertible := by
    apply invert
    rw [deriv_sub_const]
    exact de.ne'
  obtain ⟨r, rv, hn, hr, -⟩ := hf.exists_implicit (sub_eq_zero.mpr g.hasRadius.2) hi
  apply hn.congr
  filter_upwards [g.eventually hd, hr, hn.continuousAt.eventually
    (isOpen_Ioo.mem_nhds (rv.symm ▸ g.radius_mem))] with w gw eq mem
  exact (gw.radius_eq ⟨mem, sub_eq_zero.mp eq⟩).symm

lemma ncDecode : NCAt c.decode v :=
  (NCAt.id.pair (g.ncRadius hd)).andThen (ncAt_raw g.adm g.radius_pos)

lemma ncDecodeA : NCAt c.decodeA v :=
  (NCAt.id.fst.andThen (c.split.ncAt_change .A g.mass d)).clm_apply (g.ncDecode hd)

end Good

omit hd in
lemma ncAt_vars (x : EpochLoc d) : NCAt vars x := by unfold vars; nc

lemma open_good (c : EpochCut) : IsOpen {v : Vars d | c.Good v} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Good.eventually hd h

lemma open_valid (c : EpochCut) : IsOpen {x : EpochLoc d | c.Valid x} :=
  (open_good hd c).preimage (continuous_iff_continuousAt.mpr fun x => (ncAt_vars x).continuousAt)

lemma open_at (c : EpochCut) : IsOpen {x : Loc d | c.At x} :=
  (open_valid hd c).preimage (continuous_const.prodMk continuous_id')

lemma Valid.ncState {x : EpochLoc d} (hx : c.Valid x) : NCAt c.state x :=
  (ncAt_vars x).andThen (Good.ncDecodeA hd hx)

lemma At.ncHere {x : Loc d} (hx : c.At x) : NCAt c.here x :=
  (show NCAt (fun x => (-1 / 2, x) : Loc d → EpochLoc d) x by nc).andThen (Valid.ncState hd hx)

end OAI.MathematicalPhysics.NewtonianGravity.Two.EpochCut

/-!
## Primitive and form

The homogeneous primitive for a vector pair separates into radial and
angular parts; the latter is just the usual Liouville primitive. On an
apocenter cut the inner radial term vanishes identically (even varying
energy). Thus the primitive computation reduces directly to that for the
geographic coordinates.

We also give the passage from equality of these primitives to equality
of the pulled-back forms.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter Geographic Symp
open scoped RealInnerProductSpace Topology
variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x u : X}

namespace Triple

private lemma same_dx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : X → F} {df dg} (hf : Dx x u f df) (hg : Dx x u g dg)
    (h : f =ᶠ[𝓝 x] g) : df = dg :=
  hf.eq.symm.trans (hg.congr_of_eventuallyEq h).eq

private lemma unit_dx {n : X → V d} {dn} (hn : Dx x u n dn)
    (he : ∀ᶠ y in 𝓝 x, ‖n y‖ = 1) : ⟪n x, dn⟫ = 0 := by
  have h := same_dx hn.norm_sq (Dx.const x u (1:ℝ)) (he.mono fun _ e =>
    (congrArg (· ^ 2) e).trans (one_pow _))
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

private lemma polar_alg {v δq δv n l δn : V d} {r δr δp : ℝ}
    (tangent : ⟪n, δn⟫ = 0)
    (hl : l = r • (v - ⟪n, v⟫ • n))
    (hq : δq = δr • n + r • δn) (hp : δp = ⟪δn, v⟫ + ⟪n, δv⟫) :
    -⟪v, δq⟫ - 2 * ⟪r • n, δv⟫ =
      -(⟪n, v⟫ * δr) - 2 * (r * δp) + ⟪l, δn⟫ := by
  have liou : ⟪l, δn⟫ = r * ⟪δn, v⟫ := by
    rw [hl, real_inner_smul_left, inner_sub_left, real_inner_smul_left, tangent, mul_zero,
      sub_zero, real_inner_comm v]
  rw [liou, real_inner_comm δq v, hq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, hp, mul_comm δr]
  rw [mul_add, two_mul, two_mul]
  abel

private lemma polar
    {q v : X → V d} {δq δv} (hq : Dx x u q δq) (hv : Dx x u v δv)
    {A : X → Ray d} {δA} (ha : Dx x u A δA)
    {rp : X → Pair} {δrp} (hr : Dx x u rp δrp)
    (near : ∀ᶠ y in 𝓝 x, IsRay (A y) ∧ ray (q y) (v y) = A y ∧ radial (q y) (v y) = rp y) :
    -⟪v x, δq⟫ - 2 * ⟪q x, δv⟫ =
      -((rp x).2 * δrp.1) - 2 * ((rp x).1 * δrp.2) + ⟪(A x).2, δA.1⟫ := by
  have ht := unit_dx ha.fst (near.mono fun _ h => h.1.1)
  have hpos : ∀ᶠ y in 𝓝 x, q y = (rp y).1 • (A y).1 :=
    near.mono fun _ h => by rw [← h.2.1, ← h.2.2, pos_ray]
  have hvel : ∀ᶠ y in 𝓝 x, (rp y).2 = ⟪(A y).1, v y⟫ :=
    near.mono fun _ h => by rw [← h.2.1, ← h.2.2]; rfl
  rw [hpos.self_of_nhds, hvel.self_of_nhds]
  have pos := same_dx hq (hr.fst.smul ha.fst) hpos
  refine polar_alg ht ?_ pos
    (same_dx hr.snd (ha.fst.inner hv) hvel)
  rw [← near.self_of_nhds.2.1, ← near.self_of_nhds.2.2]
  rfl

lemma homPrim_rays {z : X → Pt d} {δz} (hz : Dx x u z δz)
    {A : X → Rays d} {δA} (ha : Dx x u A δA)
    {rp : X → Pair} {δrp} (hr : Dx x u rp δrp)
    {ρ : X → ℝ} {δρ} (hρ : Dx x u ρ δρ)
    (near : ∀ᶠ y in 𝓝 x, IsRays (A y) ∧ rays (z y) = A y ∧
      outerRad (z y) = rp y ∧ innerRad (z y) = (ρ y, 0)) :
    homPrim (z x) δz = -((rp x).2 * δrp.1) - 2 * ((rp x).1 * δrp.2)
      + (⟪(A x).1.2, δA.1.1⟫ + ⟪(A x).2.2, δA.2.1⟫) := by
  have ho := polar hz.fst.fst hz.snd.fst ha.fst hr <|
    near.mono fun _ h => ⟨h.1.1, congrArg Prod.fst h.2.1, h.2.2.1⟩
  have hi := polar hz.fst.snd hz.snd.snd ha.snd (hρ.prodMk (Dx.const x u (0 : ℝ))) <|
    near.mono fun _ h => ⟨h.1.2, congrArg Prod.snd h.2.1, h.2.2.2⟩
  dsimp only at ho hi
  rw [zero_mul, neg_zero, mul_zero, mul_zero, sub_zero, zero_add] at hi
  rw [homPrim, pairing_apply, pairing_apply, neg_add, mul_add, ← sub_add_sub_comm, ho, hi,
    add_assoc]

end Triple

/-! ### Primitive and pullback -/

namespace Two
open Triple

namespace Apo

open ContinuousLinearMap
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private def weight (B : Bil Q) : Bil (Q × Q) :=
  -(B.bilinearComp (snd ℝ Q Q) (fst ℝ Q Q))
    - (2 : ℝ) • (B.bilinearComp (fst ℝ Q Q) (snd ℝ Q Q))

private lemma weight_apply (B : Bil Q) (u v) :
    weight B u v = -B u.2 v.1 - 2 * B u.1 v.2 := by
  simp only [weight, sub_apply, neg_apply, smul_apply, bilinearComp_apply, coe_fst', coe_snd',
    smul_eq_mul]

private lemma isLiouville_weight (B : Bil Q) (h : ∀ x y, B x y = B y x) :
    IsLiouville (weight B) (ofPairing B) := by
  intro u v
  rw [weight_apply, weight_apply, ofPairing_apply, h u.2 v.1, h v.2 u.1, two_mul, two_mul]
  abel

private def port (d : ℕ) : Bil (Port d) :=
  prodForm (centerLiouville d) (weight (innerSL ℝ))

private lemma port_apply (x y : Port d) :
    port d x y = apoForm x y := by
  rw [port, prodForm_apply, centerLiouville_apply, real_inner_comm, weight_apply, add_comm, apoForm,
    innerSL_apply_apply, innerSL_apply_apply, Real.inner_apply, Real.inner_apply]

private lemma isLiouville_port (d) : IsLiouville (port d) (portForm d) :=
  (isLiouville_center d).prod (isLiouville_weight _ (fun a b : ℝ => real_inner_comm b a))

private lemma form_of_hom {f : EpochCut.Vars d → Pt d} {x}
    (hf : ContDiffAt ℝ 2 f x)
    (hp : ∀ᶠ y in 𝓝 x, ∀ u, homPrim (f y) (fderiv ℝ f y u) =
      apoForm y.2.2.2 u.2.2.2)
    (u v) :
    form d (fderiv ℝ f x u) (fderiv ℝ f x v) =
      portForm d u.2.2.2 v.2.2.2 := by
  let g : EpochCut.Vars d →L[ℝ] Port d := snd ℝ _ _ ∘L snd ℝ _ _ ∘L snd ℝ _ _
  have hw : IsLiouville (weight (pairing d)) (form d) := isLiouville_weight _ pairing_comm
  suffices Preserves (pull (portForm d) g) (form d) (fderiv ℝ f x) from
    (this u v).trans (pull_apply ..)
  refine ((isLiouville_port d).pull g).preserves hw hf (hp.mono fun y h z => ?_)
  rw [pull_apply, port_apply, weight_apply]
  exact h z

end Apo
end Two
end OAI.MathematicalPhysics.NewtonianGravity

/-!
## Epoch construction: symplectic and final assembly
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Triple Geographic Final NC Symp Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace EpochCut
variable {d : ℕ} (hd : d = 2 ∨ d = 3) {v : Vars d} {c : EpochCut}
include hd

namespace Good
variable (g : c.Good v)
include g

lemma hom (w : Vars d) :
    homPrim (c.decode v) (fderiv ℝ c.decode v w) = apoForm v.2.2.2 w.2.2.2 := by
  have ok := g.adm.reducedOK
  have ha : NCAt (fun v => reduced 0 v.2.2.1 v.2.2.2.1) v := by nc
  have dz := Dx.fderiv (g.ncDecode hd).analyticAt.differentiableAt w
  have dρ := Dx.fderiv (g.ncRadius hd).analyticAt.differentiableAt w
  have da := Dx.fderiv ha.analyticAt.differentiableAt w
  have dw := (Dx.id v w).snd.snd
  have h := homPrim_rays dz da dw.snd.snd dρ ((g.eventually hd).mono fun _ h =>
    ⟨isRays_reduced hd .., h.rays_eq hd, (h.trialFacts hd).outer, (h.trialFacts hd).inner⟩)
  have a := primitive_reduced hd (Dx.const v w 0) dw.fst dw.snd.fst ok da
  rw [raysLiouville_apply, liouville_apply, liouville_apply, zero_mul, zero_add,
    centerLiouville_apply] at a
  rw [h, apoForm]
  congr 1
  -- symmetry in each pairing
  exact ((congrArg₂ (· + ·) (real_inner_comm ..) (real_inner_comm ..)).trans a).trans
    (real_inner_comm ..)

lemma form_eq (w u : Vars d) :
    form d (fderiv ℝ c.decode v w) (fderiv ℝ c.decode v u) =
      portForm d w.2.2.2 u.2.2.2 := by
  exact Apo.form_of_hom (g.ncDecode hd).analyticAt.contDiffAt
    ((g.eventually hd).mono fun _ hx => hx.hom hd) w u

lemma regular : c.Regular v := by
  have t := g.trialFacts hd
  exact {
    has := g.hasRadius
    unique := g.radius_eq
    ncRadius := g.ncRadius hd
    nc := g.ncDecode hd
    ncA := g.ncDecodeA hd
    norm := congrArg Prod.fst t.inner
    apo := g.isApo
    outer := t.outer
    rays := t.rays
    J_eq := t.J
    hom := g.hom hd
    form_eq := g.form_eq hd
    readable := t.readable
    lon := t.lon
    read_eq := t.read_eq }

end Good

omit hd in
private lemma hom_change (s t : Split) {m : M} (hm : m.Pos) (z w : Pt d) :
    homPrim (s.change t m z) (s.change t m w) = homPrim z w := by
  simp only [homPrim, Split.change_apply, s.pairing_changeQ t hm]

variable {x : EpochLoc d}

lemma state_deriv (g : c.Good (vars x)) {u : EpochLoc d} (hu : u.2.1.2 = 0) :
    fderiv ℝ c.state x u =
      c.split.change .A (vars x).1
        (fderiv ℝ c.decode (vars x) (0, u.1, u.2.1.1, pcRead d u.2.2)) := by
  have dx := Dx.id x u
  have dp : Dx x u (fun y => ((0, y.2.1.2) : Param)) 0 :=
    (Dx.const x u 0).prodMk (dx.snd.fst.snd.congr hu)
  have dm : Dx x u (fun y => (vars y).1) 0 :=
    ((Dx.fderiv (Param.analyticAt_mass _).differentiableAt _).comp dp).congr (map_zero _)
  have dc := ((Dx.fderiv (c.split.ncAt_change .A g.mass d).analyticAt.differentiableAt _).comp
    (f := fun y => (vars y).1) dm).congr
    (map_zero _)
  have dv : Dx x u vars (0, u.1, u.2.1.1, pcRead d u.2.2) :=
    dm.prodMk (dx.fst.prodMk (dx.snd.fst.fst.prodMk (dx.snd.snd.clm_comp (pcRead d))))
  have dz := (Dx.fderiv (g.ncDecode hd).analyticAt.differentiableAt _).comp dv
  exact (dc.clm_apply dz).eq.trans (zero_add _)

lemma state_facts (hx : c.Valid x) : c.StateFacts x := by
  have g : c.Good (vars x) := hx
  have h := g.regular hd
  refine {
    regular := h
    dom := (c.split.change_mem_dom .A g.mass).mpr g.isApo.dom
    H := (c.split.H_change .A g.mass _).trans g.H
    J := (c.split.J_change .A g.mass _).trans h.J_eq
    nc := hx.ncState hd
    hom := fun v hv => ?_
    form_eq := fun v w hv hw => ?_ }
  · rw [state_deriv hd g hv, state, decodeA, hom_change _ _ g.mass,
      g.hom hd, epochPrim_beta hd]; rfl
  · rw [state_deriv hd g hv, state_deriv hd g hw, Split.form_change _ _ g.mass,
      g.form_eq hd]
    exact portForm_pcRead hd _ _

/-! ### Regularized slice -/

private noncomputable def data (u : Two.Vars (PC d)) : Vars d :=
  (u.1, u.2.1, u.2.2.1, pcRead d u.2.2.2)

variable {u : Two.Vars (PC d)}

omit hd in
private lemma ncAt_data (u : Two.Vars (PC d)) : NCAt data u := by unfold data; nc

private lemma near (g : c.Good (data u)) : ∀ᶠ u' in 𝓝 u, c.Good (data u') :=
  (ncAt_data u).continuousAt.eventually (g.eventually hd)

private lemma ncSlice (g : c.Good (data u)) : NCAt c.slice u := by
  have z := (ncAt_data u).andThen (g.ncDecode hd)
  unfold slice
  simpa only [data] using
    ((ncAt_data u).fst.pair z).andThen (c.split.ncAt_ord g.mass g.isApo.dom)

lemma Valid.ncReg (hx : c.Valid x) : NCAt c.reg x :=
  (show NCAt repack x by unfold repack; nc).andThen (ncSlice hd hx)

lemma At.ncStation {x : Loc d} (hx : c.At x) : NCAt c.station x :=
  (show NCAt (fun x => (-1 / 2, x) : Loc d → EpochLoc d) x by nc).andThen (Valid.ncReg hd hx)

variable {m : M} {h : ℝ} {z : ℝ × PC d}

private lemma slice_pull (g : c.Good (data (m, h, z))) :
    pull2 (regForm d) (fun p => c.slice (m, h, p)) z =
      pull (std d) (ContinuousLinearMap.snd ℝ ℝ (PC d)) := by
  let u := data (m, h, z)
  let a := c.decode u
  have hm : m.Pos := g.mass
  have ha : a ∈ c.split.dom m := g.isApo.dom
  have ds (v) : Dx z v (fun p => c.slice (m, h, p))
      (fderiv ℝ (c.split.ord m) a (fderiv ℝ c.decode u (0, 0, v.1, pcRead d v.2))) := by
    have dz := Dx.id z v
    have du : Dx z v (fun p => data (m, h, p)) (0, 0, v.1, pcRead d v.2) :=
      (Dx.const z v m).prodMk ((Dx.const z v h).prodMk (dz.fst.prodMk (dz.snd.clm_comp _)))
    have da := (Dx.fderiv (g.ncDecode hd).analyticAt.differentiableAt _).comp
      (f := fun p => data (m, h, p)) du
    exact (Dx.fderiv (c.split.analyticAt_ord hm ha).differentiableAt _).comp
      (f := fun p => c.decode (data (m, h, p))) da
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [pull2_apply, (ds v).eq, (ds w).eq,
    show c.slice (m, h, z) = c.split.ord m a from rfl, ← pull2_apply,
    c.split.pull2_ord hm ha, pull_apply]
  exact (g.form_eq hd _ _).trans (portForm_pcRead hd v.2 w.2)

private lemma slice_at (g : c.Good (data (m, h, z))) :
    SliceAt ω m h (std d) (fun p => c.slice (m, h, p)) z := by
  have e (x : ℝ × PC d) : AnalyticAt ℝ (fun p => (m, h, p)) x :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have ev := (e z).continuousAt.eventually (near hd g)
  have hm : m.Pos := g.mass
  refine {
    one_le := le_top
    pos := hm
    symp := (isSymp_canon _).pull (pcIso d).bijective
    hd := hd
    j_ne := fun _ => g.adm.pos.ne'
    dim := ?_
    smooth := ev.mono fun p gp => ?_
    eventually_good := ev.mono fun p gp => ?_
    eventually_J := ev.mono fun p gp => ?_
    eventually_pull := ev.mono fun _ gp => slice_pull hd gp }
  · rw [(pcIso d).toLinearEquiv.finrank_eq, Module.finrank_prod]
    simp [two_mul]
  · exact ((ncSlice hd gp).analyticAt.comp (f := fun p => (m, h, p)) (e p)).contDiffAt
  · exact (c.split.good_ord hm).mpr ⟨gp.isApo.dom, gp.H⟩
  · exact (c.split.regJ_ord hm gp.isApo.dom).trans (gp.regular hd).J_eq

private lemma slice_family (g : c.Good (data u)) :
    SliceFamilyAt ω (std d) c.slice u where
  smooth := (near hd g).mono fun _ g => (ncSlice hd g).analyticAt.contDiffAt
  eventually_slice := (near hd g).mono fun _ g => slice_at hd g

lemma api : API d where
  open_good := open_good hd
  open_valid := open_valid hd
  open_at := open_at hd
  regular := Good.regular hd
  facts := state_facts hd
  ncHere := At.ncHere hd
  slice hx := slice_family hd hx
  ncSlice hx := ncSlice hd hx
  ncReg := Valid.ncReg hd
  ncStation := At.ncStation hd
  decode_inj_rot := decode_inj_rot hd
  state_inj_rot := state_inj_rot hd
  read_open := read_open d
  read_nc := read_nc hd
  read_facts := read_facts hd
  trial_exists_cut := trial_exists_cut hd
  trial := trial_facts hd

end EpochCut

theorem epochAPI : EpochAPI where
  atDim := EpochCut.api
  valid_up c x := (c.equivariance_up x).1
  valid_flip c x := (c.equivariance_flip x).1
  state_up {_ _} _ := (EpochCut.equivariance_up _ _).2
  state_flip {_ _} _ := (EpochCut.equivariance_flip _ _).2

end OAI.MathematicalPhysics.NewtonianGravity.Two
