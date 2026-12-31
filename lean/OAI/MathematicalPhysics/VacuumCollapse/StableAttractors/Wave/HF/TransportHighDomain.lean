module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHFDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportGainDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Endpoint estimates (V A5.3)

First versions purely in terms of spatial sets at endpoints and the HF
relation on full-torus states. Then specialize to rays staying in a domain.
Only need gain bounds on limiting configurations.

Strategy:

* If gain ≤ b when a ray endpoint or intermediate point projects
  into `cluster`, for every relaxed bound a > b we construct a single
  periodic smooth cutoff at that time. It is one on neighborhoods
  of all closed cells (eventually), while suppressing rays of gain ≥ a:
  the spatial projection of these rays is closed modulo periods by
  compactness on normalized phases.
* Cut the terminal state to estimate `out`, or the initial state in
  `supp` (in which case cutting changes nothing), treating the cutoff
  itself as a masked propagation step. No spatial pseudolocal estimate
  uniform in the slack or in varying domains is needed.
* Under outflow for the appropriate side, terminal (resp. initial)
  membership in the closed cell implies membership at all intermediate
  times (`Ready.ray_back`, `Ready.ray_forward`); thus the gain hypothesis
  may be restricted to rays staying over the domain. See `proj`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open CAt.Extensions

open Set Filter Topology Torus Ray

/-- Upper limit of periodic open cells. -/
def cluster (d : ℋ (Set (X 3))) : Set (X 3) :=
  {x | ∃ y : ℋ (X 3), Ev (y ∈ cell d) ∧ Conv y x}

variable {d : ℋ (Set (X 3))}

theorem cluster_const (d : Set (X 3)) : cluster d = closure (cell d) := /-impl-/ by
  ext x
  constructor
  · rintro ⟨y, hy, hc⟩
    exact isClosed_closure.mem_of_tendsto hc (hy.mono fun h => subset_closure h)
  · intro hx
    obtain ⟨y, hc, hy⟩ := exists_follows (mem_closure_iff_frequently.mp hx)
    exact ⟨y, hy, hc⟩

theorem cluster_mono {d' : ℋ (Set (X 3))} (h : Ev (cell d ⊆ cell d')) :
    cluster d ⊆ cluster d' := /-impl-/ by
  rintro x ⟨y, hy, hc⟩
  exact ⟨y, (hy.and h).mono (fun g => g.2 g.1), hc⟩

-- begin internal

/-- A compact set missing the cluster has a periodic open neighborhood
eventually disjoint even from the closed cells. -/
private theorem avoid {K : Set (X 3)} (hk : IsCompact K) (hav : K ⊆ (cluster d)ᶜ) :
    ∃ U, K ⊆ cell U ∧ Ev (closure (cell d) ⊆ (cell U)ᶜ) := by
  -- Spillover at each point, then tube lemma
  have he : ∀ᶠ z in (curU : Filter Cur) ×ˢ 𝓝ˢ K, z.2 ∉ cell (@d z.1) := by
    refine hk.mem_prod_nhdsSet_of_forall fun x hx => cur_prod fun y hy => ?_
    exact Ev.not_iff.mpr fun g => hav hx ⟨y, g, hy⟩
  obtain ⟨t, ht, U, hU, sub⟩ := mem_prod_iff.mp he
  refine ⟨U, (subset_interior_iff_mem_nhdsSet.mpr hU).trans (interior_subset_cell U), ?_⟩
  refine Ev.mono (p := (inferInstance : Cur) ∈ t) ht fun ht =>
    closure_minimal (subset_compl_comm.mpr ?_) (isOpen_cell U).isClosed_compl
  exact orbit_subset ((per_cell d).comp Not)
    (fun x hx => sub (a := (inferInstance, x)) ⟨ht, interior_subset hx⟩)

private theorem mask {K : Set (X 3)} (hk : IsCompact K) (hav : K ⊆ (cluster d)ᶜ) :
    ∃ χ : X 3 → ℝ, COn ⊤ χ univ ∧ Per χ ∧
      Ev (∀ x ∈ closure (cell d), χ =ᶠ[𝓝 x] 1) ∧
      (∀ x, |χ x| ≤ 1) ∧ ∀ x ∈ orbit K, χ x = 0 := by
  obtain ⟨U, hU, he⟩ := avoid hk hav
  obtain ⟨f, hp, hf, hb, hs, h1⟩ := exists_per_cutoff (per_orbit K) (isClosed_orbit hk)
    (per_cell U) (isOpen_cell U) (orbit_subset (per_cell U) hU)
  refine ⟨1 - f, fun _ _ => contDiffAt_const.sub hf.contDiffAt,
    (per_const _).sub hp, he.mono (fun h x hx => ?_), fun x => ?_, fun x hx => ?_⟩
  · have hz : x ∉ tsupport f := fun g => h hx (hs g)
    simpa only [sub_zero] using
      (EventuallyEq.refl _ 1).sub (notMem_tsupport_iff_eventuallyEq.mp hz)
  · exact abs_sub_le_of_nonneg_of_le zero_le_one le_rfl (hb x).1 (hb x).2
  · exact sub_eq_zero.mpr (h1 x hx).symm

-- end internal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L : LinearEq ι} {j s t : ℝ}
variable {x y : ℋ (State ι)} {b C : ℝ}

-- begin internal

/-! ### Continuity and reduction to compact phase sets -/

open scoped Matrix.Norms.Elementwise

omit [DecidableEq ι] in
private theorem cost_cont {S : Set ℝ} (h : Ready L S) (ht : t ∈ S)
    {p : Phase 3} (hp : p.2 ≠ 0) : ContinuousAt (cost L t) p := by
  have hd := (continuousAt_fst (p := p)).thenPost (h.reg ht p.1).right.continuousAt
  exact (hd.prodMk continuousAt_snd).thenPost (penalty_cont (ι := ι) (h.good ht p.1) hp)

-- end internal

/-- Continuity off zero frequency. -/
theorem ready_cont (h : Ready L (uIcc s t)) (j : ℝ)
    {p : Phase 3} (hp : p.2 ≠ 0) :
    ContinuousAt (traj L.prin true s t) p ∧ ContinuousAt (gain L j s t) p := /-impl-/ by
  have ht := h.track hp true
  have hr : ContinuousAt (traj L.prin true s t) p :=
    (ht.toRayPath.cAt (k := 1) ht.c2).right.right.continuousAt
  have hw := (ht.weight_cAt ht.c2 ht.reg j).right.right.continuousAt
  have h₁ := cost_cont h left_mem_uIcc hp
  have h₂ := hr.thenPost (cost_cont h right_mem_uIcc ht.end_ne)
  exact ⟨hr, ((h₁.mul h₂).mul hw.norm : _)⟩

open Real in
/-- Reduce initial phase to a compact set without changing gain,
and just translating the whole spatial trajectory by a period. -/
theorem reduce_packet (h : Ready L (uIcc s t)) (j : ℝ) (a : X 3)
    {p : Phase 3} (hp : p.2 ≠ 0) :
    ∃ q ∈ Metric.closedBall a π ×ˢ Metric.sphere 0 1, gain L j s t q = gain L j s t p ∧
      ∃ k, ∀ u ∈ uIcc s t,
        (traj L.prin true s u q).1 = (traj L.prin true s u p).1 + step k := /-impl-/ by
  let r := ‖p.2‖⁻¹
  let z := dil r p
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hp)
  have hz : z.2 ≠ 0 := smul_ne_zero hr.ne' hp
  obtain ⟨k, hk⟩ := (existsUnique_cube (z.1 - a)).exists
  have ha : z.1 + step k ∈ Metric.closedBall a π := by
    rw [Metric.mem_closedBall, dist_eq_norm_sub, add_sub_right_comm]
    simpa using cube_subset_ball _ hk
  let q := (z.1 + step k, z.2)
  have shift {u} (hu : u ∈ uIcc s t) :
      gain L j s u q = gain L j s u p ∧
      (traj L.prin true s u q).1 = (traj L.prin true s u p).1 + step k := by
    have ht := (h.mono (uIcc_subset_uIcc_left hu)).track hp true
    obtain ⟨hx, -, hw⟩ := h.backdrop.periodic (by decide) (uIcc_subset_uIcc_left hu) hz true k
    simp only [gain, q, hx, hw]
    simp only [z, ht.traj_dil hr, ht.weight_dil hr]
    simp only [dil, event, penalty_smul _ _ hr, h.per left_mem_uIcc _ k, h.per hu _ k, and_self]
  refine ⟨q, ⟨ha, ?_⟩, (shift right_mem_uIcc).1, k, fun _ hu => (shift hu).2⟩
  simp [q, z, dil, norm_smul, r, hp]

-- begin internal

/-- Given gain ≤ b over the cluster, construct a fixed cutoff which is
eventually wide enough for the domain and tight enough to restrict
the gain (up to arbitrarily small loss). -/
private theorem cutoff (h : Ready L (uIcc s t)) {u : ℝ} (hu : u ∈ uIcc s t)
    {a : ℝ} (ha : 0 ≤ a) (hba : b < a)
    (hg : ∀ p : Phase 3, p.2 ≠ 0 → (traj L.prin true s u p).1 ∈ cluster d → gain L j s t p ≤ b) :
    ∃ χ : X 3 → ℝ, COn ⊤ χ univ ∧ Per χ ∧
      Ev (∀ x ∈ closure (cell d), χ =ᶠ[𝓝 x] 1) ∧
      ∀ p : Phase 3, p.2 ≠ 0 → |χ (traj L.prin true s u p).1| * gain L j s t p ≤ a := by
  let pos := fun p => (traj L.prin true s u p).1
  let packets : Set (Phase 3) := Metric.closedBall 0 Real.pi ×ˢ Metric.sphere 0 1
  let K := pos '' (packets ∩ gain L j s t ⁻¹' Ici a)
  have hne {p : Phase 3} (hp : p ∈ packets) : p.2 ≠ 0 := Metric.ne_of_mem_sphere hp.2 one_ne_zero
  have hk : IsCompact K := by
    have hc : IsCompact packets := (isCompact_closedBall ..).prod (isCompact_sphere ..)
    have hcont : ContinuousOn (gain L j s t) packets :=
      fun _ hp => (ready_cont h j (hne hp)).2.continuousWithinAt
    refine (hc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici)
      inter_subset_left).image_of_continuousOn ?_
    exact fun _ hp => (ready_cont (h.mono (uIcc_subset_uIcc_left hu)) j
      (hne hp.1)).1.fst.continuousWithinAt
  have hav : K ⊆ (cluster d)ᶜ := by
    rintro _ ⟨p, ⟨hp, hg'⟩, rfl⟩ hp'
    exact hba.not_ge (le_trans hg' (hg p (hne hp) hp'))
  obtain ⟨χ, hc, hp, h1, hb, hz⟩ := mask hk hav
  refine ⟨χ, hc, hp, h1, fun p hne => ?_⟩
  rcases le_total a (gain L j s t p) with hg'|hg'
  · obtain ⟨q, hq, he, k, hk⟩ := reduce_packet h j 0 hne
    rw [hz _ ⟨k, q, ⟨hq, hg'.trans he.ge⟩, hk u hu⟩, abs_zero, zero_mul]
    exact ha
  · exact (mul_le_mul_of_nonneg_left hg' (abs_nonneg _)).trans
      (mul_le_of_le_one_left ha (hb _))

/-! ### Localizing the endpoint states -/

private theorem scalar_cut {d : Set (X 3)} {u : D 3} (hu : Slow u)
    {χ : X 3 → ℝ} (ht : Test (fun p => (χ p : ℂ)))
    (h1 : ∀ x ∈ closure (cell d), χ =ᶠ[𝓝 x] 1) :
    EqIn (mulD (fcr χ) u) u d ∧ (EqIn u 0 (outside d) → mulD (fcr χ) u = u) := by
  rw [mulD_comm]
  constructor
  · refine eqIn_mulD_one hu ht fun x hx => ?_
    have he := (h1 x (subset_closure (interior_subset_cell d hx))).self_of_nhds
    simpa using congrArg Complex.ofReal he
  · intro h
    -- Testing the difference against f tests u against χf−f, supported outside.
    rw [← eqIn_univ]
    intro f hf _
    rw [fcr, pair_mulD_test hu ht hf, ← sub_eq_zero,
      ← pair_sub (hu.compat (ht.mul hf).fast) (hu.compat hf.fast),
      ← fc_sub (ht.mul hf).integrable hf.integrable]
    rw [h _ ((ht.mul hf).sub hf) ?_, zero_pair]
    rw [cell_outside]
    intro x hx hc
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [h1 x hc] with y hy
    simp [hy]

omit [DecidableEq ι] in
private theorem state_cut {d : Set (X 3)} {u : State ι} (hu : (Y ι).Has j u)
    {χ : X 3 → ℝ} (hc : COn ⊤ χ univ) (hp : Per χ)
    (h1 : ∀ x ∈ closure (cell d), χ =ᶠ[𝓝 x] 1) :
    (State.map (mulD (fcr χ)) u).EqIn u d ∧
    (u.SuppIn d → State.map (mulD (fcr χ)) u = u) := by
  have ht := test_real hc hp
  have h₁ (i) := scalar_cut (hu.y1 i).slow ht h1
  have h₂ (i) := scalar_cut (hu.y2 i).slow ht h1
  exact ⟨⟨fun i => (h₁ i).1, fun i => (h₂ i).1⟩, fun h =>
    Prod.ext (funext fun i => (h₁ i).2 (h.1 i)) (funext fun i => (h₂ i).2 (h.2 i))⟩

omit [DecidableEq ι] in
private theorem ready_single {S : Set ℝ} (h : Ready L S) (ht : t ∈ S) :
    Ready L (uIcc t t) := h.mono (by simpa using ht)

omit [DecidableEq ι] in
private theorem op_std (hx : Weak (Y ι) j x) {f : ℋ (State ι → State ι)}
    (ho : Ev ((Y ι).Op j (Y ι) j f C)) (he : Ev (f x = y)) :
    std ((Y ι).norm j y) ≤ C * std ((Y ι).norm j x) := by
  have hb : Ev ((Y ι).norm j y ≤ C * (Y ι).norm j x) := by
    evt [ho, he, hx.has] with ho he hx
    exact he ▸ ho.norm_le hx
  have ht := hx.cv_norm.const_mul C
  have hup := ht.eventually (ge_mem_nhds (lt_add_one _))
  exact le_of_tendsto_of_tendsto (cv_compact isCompact_Icc
    ((hb.and hup).mono fun g => ⟨(Y ι).norm_nonneg .., g.1.trans g.2⟩)) ht hb

@[elab_without_expected_type]
private theorem relax {r : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f b)
    (h : ∀ a > b, r ≤ f a) : r ≤ f b :=
  ge_of_tendsto (hf.continuousWithinAt (s := Ioi b))
    (eventually_mem_nhdsWithin.mono h)

-- end internal

/-- Terminal restriction estimate: if gain ≤ b on rays ending over
the cluster, limiting Sobolev norm grows by a factor at most any a > b,
on replacing the terminal state with a representative which agrees
on the terminal domain. -/
theorem out (h : HF L j s t x y) (hb : 0 ≤ b)
    (hg : ∀ z : Phase 3, z.2 ≠ 0 → (traj L.prin true s t z).1 ∈ cluster d →
      gain L j s t z ≤ b) {a : ℝ} (hba : b < a) :
    ∃ w : ℋ (State ι), Weak (Y ι) j w ∧ Ev (w.EqIn y d) ∧
      std ((Y ι).norm j w) ≤ a * std ((Y ι).norm j x) := /-impl-/ by
  have h0 := hb.trans hba.le
  obtain ⟨χ, hc, hp, h1, hg'⟩ := cutoff h.ready right_mem_uIcc h0 hba hg
  have hm := Masked.compose h (Masked.cut (ready_single h.ready right_mem_uIcc) h.right χ hc hp)
  refine ⟨_, hm.right, (h.right.has.and h1).mono ?_, hm.bound h0 ?_⟩
  · exact fun g => (state_cut g.1 hc hp g.2).1
  · simpa only [Pi.one_apply, one_mul] using hg'

/-- Estimate for projected terminal state via `out`. -/
theorem proj_out (h : HF L j s t x y) (hb : 0 ≤ b)
    (hg : ∀ z : Phase 3, z.2 ≠ 0 → (traj L.prin true s t z).1 ∈ cluster d →
      gain L j s t z ≤ b)
    {c : ℋ (ConeCover 3)} (hc : Ev (c.Valid d)) (hC : 0 ≤ C)
    (ho : Ev ((Y ι).Op j (Y ι) j (Boundary.out.proj c d) C)) :
    std ((Y ι).norm j (Boundary.out.proj c d y)) ≤ C * b * std ((Y ι).norm j x) := /-impl-/ by
  rw [mul_assoc]
  refine relax (((continuousAt_id' b).mul_const _).const_mul C) fun a ha => ?_
  obtain ⟨w, hw, he, hn⟩ := out h hb hg ha
  refine le_trans (op_std hw ho ?_) (mul_le_mul_of_nonneg_left hn hC)
  evt [hc, he, hw.has, h.right.has] with hc he hw hy
  exact (Boundary.out_eq_iff hc hw.reg hy.reg).mpr he

/-- For inputs supported in the initial domain, if gain ≤ b
on rays starting over its cluster, the limiting Sobolev norm
grows by a factor at most b. -/
theorem supp (h : HF L j s t x y) (hb : 0 ≤ b)
    (hg : ∀ z : Phase 3, z.2 ≠ 0 → z.1 ∈ cluster d → gain L j s t z ≤ b)
    (hx : Ev (x.SuppIn d)) :
    std ((Y ι).norm j y) ≤ b * std ((Y ι).norm j x) := /-impl-/ by
  refine relax ((continuousAt_id' b).mul_const _) fun a hba => ?_
  have h0 := hb.trans hba.le
  obtain ⟨χ, hc, hp, h1, hg'⟩ := cutoff h.ready (d := d) (j := j) left_mem_uIcc h0 hba
    (by simpa only [traj_self] using hg)
  have cut := Masked.cut (ready_single h.ready left_mem_uIcc) h.left χ hc hp
  have cut' : Masked L j s s (fun p => χ p.1) x x := by
    refine cut.congr ?_ ?_
    · simpa only [sub_self] using Small.zero (Y ι) j
    · refine (Small.zero (Y ι) j).congr ?_
      evt [h.left.has, hx, h1] with hx hs h1
      rw [(state_cut hx hc hp h1).2 hs, sub_self]
  refine (cut'.compose h).bound h0 ?_
  simpa only [traj_self, Pi.one_apply, mul_one] using hg'

/-! ### Restriction to rays staying over a domain -/

variable {D : ℝ → Set (X 3)}

-- begin internal

omit [DecidableEq ι] in
private theorem causal_back (h : Ready L (Icc s t)) (hst : s ≤ t)
    (ho : Outflow L.prin (Icc s t) D)
    (e : Bool) {z : Phase 3} (hz : z.2 ≠ 0)
    {a b : ℝ} (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    let Z := fun r => (traj L.prin e s r z).1
    (Z b ∈ cell (D b) → Z a ∈ cell (D a)) ∧
    (Z b ∈ closure (cell (D b)) → Z a ∈ closure (cell (D a))) := by
  have ht := ((uIcc_of_le hst).symm ▸ h : Ready L (uIcc s t)).track hz e
  have hp : Energy.Regular L.prin (slab (Icc s t)) :=
    ⟨fun p hp => ((h.backdrop.reg p hp).lower (by decide)).fst, h.backdrop.good⟩
  let X := fun r => event r (traj L.prin e s r z)
  have hx : MapsTo X (Icc a b) (slab (Icc s t)) := fun _ hr => Icc_subset_Icc ha hb hr
  have hv (r) (hr : r ∈ Icc a b) :
      ∃ v, HasDerivWithinAt X v (Icc a b) r ∧ Future (L.prin (X r)).metric dtCov v := by
    obtain ⟨v, d, h₁, h₂⟩ := (ht.mono (Icc_subset_uIcc (hx hr))).deriv_event
    exact ⟨v, d.hasDerivWithinAt, h₁.le, h₂.le⟩
  simpa only [tube, mem_ofPred_eq, X, event, StableAttractors.X.cons_zero, StableAttractors.X.tail_cons] using
    And.intro (ho.back_cell hp ordConnected_Icc hab hx hv)
      (ho.back_closure hp ordConnected_Icc hab hx hv)

-- end internal

omit [DecidableEq ι] in
/-- For outflow: terminal membership in the closed cell forces
membership in all closed cells. -/
theorem Ready.ray_back (h : Ready L (Icc s t)) (hst : s ≤ t)
    (ho : Outflow L.prin (Icc s t) D)
    (e : Bool) {z : Phase 3} (hz : z.2 ≠ 0)
    (hy : (traj L.prin e s t z).1 ∈ closure (cell (D t))) :
    ∀ r ∈ Icc s t, (traj L.prin e s r z).1 ∈ closure (cell (D r)) := /-impl-/
  fun _ hr => (causal_back h hst ho e hz hr.1 hr.2 le_rfl).2 hy

omit [DecidableEq ι] in
/-- For outflow of the outside region: initial membership in the
closed cell forces membership in all closed cells. -/
theorem Ready.ray_forward (h : Ready L (Icc s t)) (hst : s ≤ t)
    (ho : Outflow L.prin (Icc s t) (fun r => outside (D r)))
    (e : Bool) {z : Phase 3} (hz : z.2 ≠ 0) (hx : z.1 ∈ closure (cell (D s))) :
    ∀ r ∈ Icc s t, (traj L.prin e s r z).1 ∈ closure (cell (D r)) := /-impl-/ by
  intro r hr
  have g := (causal_back h hst ho e hz le_rfl hr.1 hr.2).1
  simp only [cell_outside, traj_self] at g
  exact of_not_not fun hn => g hn hx

/-- Specialization with fixed limiting configuration of domains.
Gain only required on rays staying over the periodic closed slices. -/
theorem proj (h : HF L j s t x y) (hst : s ≤ t) {bc : Boundary}
    (hout : Outflow L.prin (Icc s t) (fun r => bc.side (D r)))
    (hb : 0 ≤ b)
    (hg : ∀ z : Phase 3, z.2 ≠ 0 →
      (∀ r ∈ Icc s t, (traj L.prin true s r z).1 ∈ closure (cell (D r))) →
      gain L j s t z ≤ b)
    {d₀ : ℋ (Set (X 3))} (hs : cluster d₀ ⊆ closure (cell (D s)))
    (ht : cluster d ⊆ closure (cell (D t))) (hx : bc = .supp → Ev (x.SuppIn d₀))
    {c : ℋ (ConeCover 3)} (hc : Ev (c.Valid d)) (hC : 0 ≤ C)
    (ho : Ev ((Y ι).Op j (Y ι) j (bc.proj c d) C)) :
    std ((Y ι).norm j (bc.proj c d y)) ≤ C * b * std ((Y ι).norm j x) := /-impl-/ by
  have hr : Ready L (Icc s t) := h.ready.mono Icc_subset_uIcc
  cases bc with
  | out =>
    exact proj_out h hb (fun z hz hy =>
      hg z hz (hr.ray_back hst hout true hz (ht hy))) hc hC ho
  | supp =>
    have g := supp h hb (fun z hz hx =>
      hg z hz (hr.ray_forward hst hout true hz (hs hx))) (hx rfl)
    rw [mul_assoc]
    exact le_trans (op_std h.right ho (Ev.all rfl)) (mul_le_mul_of_nonneg_left g hC)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
