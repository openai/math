module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GlossLabel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsManMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus

/-!
# Marking viewed in drum coordinates

Here we prove the test for the Dirichlet condition in `LabelAPI`.
Given the Dirichlet condition, the marking on the wall has
local inverse branches: this is also useful expressed just on
the cylinder in `V 4` (`label_inverse`).

We also give the corresponding stability lemmas `ViewChange`. If a
varying label converges with derivatives along the wall on a compact,
and the reference marking gives a good patch, the transition from
reference to disturbed marking tends to the identity in cylinder
coordinates. Inverse function stability then gives injectivity
persistence and convergence of the inverse marking.

See the marked reflecting problem and ADf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {d : Drum} {U : Set (V 4)} {W : Wall (flat 4)} {k : ℕ∞ω} {p : V 4}

/-! ## Cylinder -/

/-- Project a vector onto the cylinder. -/
def uncyl (z : V 4) : cyl := (z 0, sph.toSph (sp z))

lemma uncyl_map (q : cyl) : uncyl (cylMap q) = q := by
  unfold uncyl cylMap
  rw [sp_tx]
  exact Prod.ext rfl (sph.toSph_incl _)

lemma cyl_uncyl {z : V 4} (hz : z ∈ range cylMap) : cylMap (uncyl z) = z := by
  obtain ⟨q, rfl⟩ := hz
  rw [uncyl_map]

lemma cd_uncyl_sp (k : ℕ∞ω) {z : V 4} (hz : sp z ≠ 0) :
    CdAt (flat 4) cyl k uncyl z :=
  ((cdAt_iff_contDiffAt (flat 4) line).mpr (contDiff_apply ..).contDiffAt).prodMk
    ((sph.cdAt_toSph hz).comp z cd_sp.cdAt)

lemma cd_uncyl (k : ℕ∞ω) {z : V 4} (hz : z ∈ range cylMap) :
    CdAt (flat 4) cyl k uncyl z := by
  obtain ⟨q, rfl⟩ := hz
  apply cd_uncyl_sp
  rw [cylMap, sp_tx]
  exact sph.incl_ne_zero _

lemma jac_Ω {f : V 4 → ℝ} (v : V 4) (i : Fin 1) :
    (jac (flat 4) line f p *ᵥ v) i = fderiv ℝ f p v := by
  rw [jac_mulVec]
  rfl

lemma jac_Ω_ne {f : V 4 → ℝ} :
    jac (flat 4) line f p ≠ 0 ↔ fderiv ℝ f p ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · ext v
    rw [← jac_Ω v 0, h, Matrix.zero_mulVec]
    rfl
  · apply Matrix.ext_of_mulVec_single
    intro j
    funext i
    rw [jac_Ω, h, Matrix.zero_mulVec]
    rfl

/-! ## Identifying the wall and side -/

lemma view_face (b : W.Basic k U) (h : RelOpen U d.tube) :
    W.face U = U ∩ d.wall := by
  rw [b.face_eq, h.interior_eq, d.interior_tube]
  have := h.subset
  grind

/-- A transverse function with zero trace, nonnegative towards the interior. -/
lemma side_of_transverse {f : V 4 → ℝ} (hp : p ∈ d.wall)
    (hc : ContDiffAt ℝ 2 f p) (hn : fderiv ℝ f p ≠ 0)
    (hz : ∀ᶠ q in 𝓝[d.wall] p, f q = 0) (hs : ∀ᶠ q in 𝓝[d.tube] p, 0 ≤ f q) :
    (∀ᶠ q in 𝓝 p, 0 ≤ f q → q ∈ d.tube) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ v : V 4, fderiv ℝ f p v = c * (d.conormal p ⬝ᵥ v) := by
  -- Divide by the depth function and evaluate the Jacobian.
  let r := d.depth ∘ sp
  have rr (q) : r q = 0 ↔ q ∈ d.wall := Drum.mem_rim.symm
  have cr : ContDiffAt ℝ 2 r p :=
    (Drum.contDiffAt_depth (show sp p ∈ d.rim from hp)).comp p contDiff_sp.contDiffAt
  have nr : jac (flat 4) line r p ≠ 0 := by
    rw [jac_Ω_ne]
    intro h
    have t := Drum.fderiv_depth_sp hp (d.conormal p)
    rw [Drum.conormal_unit hp, h] at t
    exact zero_ne_one t
  have d2 {g : V 4 → ℝ} (c : ContDiffAt ℝ 2 g p) := c.eventually (by decide)
  have cd2 {g : V 4 → ℝ} (c : ContDiffAt ℝ 2 g p) :=
    (d2 c).mono fun _ => (cdAt_iff_contDiffAt (flat 4) line).mpr
  have hr := (rr p).mpr hp
  have sup : ∃ᶠ q in 𝓝 p, 0 < r q := by
    have h := Drum.wall_subset_tube d hp
    rw [← d.closure_interior_tube, d.interior_tube, mem_closure_iff_frequently] at h
    exact h.mono fun _ => Drum.diff_base.mp
  obtain ⟨a, ca, he⟩ := exists_pos_div (k := 1) le_rfl (by decide)
    (Eventually.of_forall reg_flat) (cd2 cr) (cd2 hc)
    nr (jac_Ω_ne.mpr hn) hr
    ((eventually_nhdsWithin_iff.mp hz).mono fun q h hq => h ((rr q).mp hq))
    ((sup.and_eventually (eventually_nhdsWithin_iff.mp hs)).mono fun _ h =>
      ⟨h.1, h.2 (Drum.mem_base.mpr h.1.le)⟩)
  refine ⟨he.mono fun q h hf => Drum.mem_base.mpr ?_, _, he.self_of_nhds.1, fun v => ?_⟩
  · rw [h.2] at hf
    exact nonneg_of_mul_nonneg_right hf h.1
  · rw [← jac_Ω v 0, jac_of_mul ((cd2 cr).self_of_nhds.of_le (by decide))
      ca.self_of_nhds hr (he.mono fun _ h => h.2),
      Matrix.smul_mulVec, Pi.smul_apply, jac_Ω, Drum.fderiv_depth_sp hp]
    rfl

lemma face_nhds (b : W.Basic k U) (h : RelOpen U d.tube)
    (hp : p ∈ W.face U) : 𝓝[W.face U] p = 𝓝[d.wall] p := by
  rw [view_face b h] at hp ⊢
  apply le_antisymm (nhdsWithin_mono _ inter_subset_right)
  refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
  exact inter_mem (nhdsWithin_mono _ d.wall_subset_tube (h.mem _ hp.1)) self_mem_nhdsWithin

lemma view_normal (b : W.Basic k U) (h : RelOpen U d.tube)
    (hp : p ∈ W.face U) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V 4, fderiv ℝ W.Ω p v = c * (d.conormal p ⬝ᵥ v) := by
  have hp' := (view_face b h ▸ hp).2
  have hz : ∀ᶠ q in 𝓝[d.wall] p, W.Ω q = 0 := by
    rw [← face_nhds b h hp]
    filter_upwards [self_mem_nhdsWithin] with _ h using h.2
  exact (side_of_transverse hp'
    ((cdAt_iff_contDiffAt (flat 4) line).mp ((b.cdNear.cdAt hp.1).of_le b.low))
    (jac_Ω_ne.mp (b.transverse _ hp)) hz
    (mem_of_superset (h.mem _ hp.1) fun _ => b.nonneg)).2

lemma view_basic
    (h : RelOpen U d.tube) (low : 2 ≤ k) (high : k ≤ ∞)
    (regular : ∃ O, U ⊆ O ∧ W.h.Regular k O)
    (cd : CdNear (flat 4) line k W.Ω U)
    (pos : ∀ p ∈ U \ d.wall, 0 < W.Ω p)
    (zero : ∀ p ∈ U ∩ d.wall, W.Ω p = 0)
    (transverse : ∀ p ∈ U ∩ d.wall, fderiv ℝ W.Ω p ≠ 0) :
    W.Basic k U := by
  have nonneg : U ⊆ {p | 0 ≤ W.Ω p} := by
    intro p hp
    by_cases hw : p ∈ d.wall
    · exact (zero _ ⟨hp, hw⟩).ge
    exact (pos _ ⟨hp, hw⟩).le
  refine ⟨low, high, ⟨nonneg, ?_⟩, regular, cd, ?_⟩
  · intro p hp
    rw [mem_nhdsWithin_iff_eventually]
    have su : ∀ᶠ q in 𝓝 p, 0 ≤ W.Ω q → q ∈ d.tube := by
      by_cases hw : p ∈ d.wall
      · exact (side_of_transverse hw
          ((cdAt_iff_contDiffAt (flat 4) line).mp ((cd.cdAt hp).of_le low))
          (transverse _ ⟨hp, hw⟩)
          (mem_of_superset
            (inter_mem (nhdsWithin_mono _ d.wall_subset_tube (h.mem _ hp)) self_mem_nhdsWithin)
            fun _ => zero _)
          (mem_of_superset (h.mem _ hp) nonneg)).1
      filter_upwards [Drum.tube_mem_nhds (h.subset hp) hw] with _ h _ using h
    filter_upwards [su, mem_nhdsWithin_iff_eventually.mp (h.mem _ hp)] with _ hs hu hf
    exact hu (hs hf)
  · intro p hp
    refine jac_Ω_ne.mpr (transverse _ ⟨hp.1, ?_⟩)
    by_contra hw
    exact (pos _ ⟨hp.1, hw⟩).ne' hp.2

/-! ## Wall marking and label -/

/-- The marking extended by retraction. -/
def faceLink (d : Drum) (W : Wall (flat 4)) : V 4 → cyl := W.mark ∘ d.retract

lemma faceLink_eq (W : Wall (flat 4)) (hp : p ∈ d.wall) :
    faceLink d W p = W.mark p := congrArg W.mark (Drum.retract_eq hp)

lemma faceLink_cd :
    CdAt (flat 4) cyl k (faceLink d W) p ↔ ContDiffAt ℝ k (label d W) p := by
  constructor
  · intro h
    change ContDiffAt ℝ k (cylMap ∘ faceLink d W) p
    exact cdAt_flat_iff.mp (cd_cylMap.cdAt.comp (M := flat 4) p h)
  · intro h
    have hz : label d W p ∈ range cylMap := ⟨_, rfl⟩
    have he : uncyl ∘ label d W = faceLink d W := funext fun _ => uncyl_map _
    rw [← he]
    exact (cd_uncyl k hz).comp p (cdAt_flat_iff.mpr h)

lemma jac_label (c : CdAt (flat 4) cyl 1 (faceLink d W) p) (v : V 4) :
    fderiv ℝ (label d W) p v =
      jac cyl (flat 4) cylMap (faceLink d W p) *ᵥ
        jac (flat 4) cyl (faceLink d W) p *ᵥ v := by
  rw [Matrix.mulVec_mulVec, ← jac_comp _ cd_cylMap.cdAt c, jac_flat_mulVec]
  rfl

lemma bil_cylMap (q : cyl) (v w : V 3) :
    bil (eta 4) (jac cyl (flat 4) cylMap q *ᵥ v) (jac cyl (flat 4) cylMap q *ᵥ w)
      = bil (cylMetric q) v w := by
  rw [jac_cylMap, jac_cylMap, bil_eta_tx, bil_cylMetric, ← sph.dot_round]
  rfl

lemma vertical_tangent (d : Drum) (p : V 4) :
    d.conormal p ⬝ᵥ tx 1 0 = 0 := by rw [d.conormal_dot, sp_tx, dotProduct_zero]

lemma tends_face (b : W.Basic k U) (h : RelOpen U d.tube)
    (hp : p ∈ W.face U) : Tendsto d.retract (𝓝 p) (𝓝[W.face U] p) := by
  rw [face_nhds b h hp]
  rw [view_face b h] at hp
  exact Drum.tendsto_retract hp.2

lemma cd_faceLink (b : W.Dirichlet k U) (h : RelOpen U d.tube) (hp : p ∈ W.face U) :
    CdAt (flat 4) cyl k (faceLink d W) p := by
  have hp' := (view_face b.toBasic h ▸ hp).2
  apply CdWithinAt.cdAt _ (tends_face b.toBasic h hp self_mem_nhdsWithin)
  unfold faceLink
  exact (b.cd_mark _ (by rw [Drum.retract_eq hp']; exact hp)).comp _
    (cdAt_flat_iff.mpr (Drum.contDiffAt_retract hp')).cdWithinAt (fun _ => id)

/-- Tangential conformal condition.

Use a local parametrization `f` respecting the marking. Following
the extended marking with `f` gives the retraction, so the differential
gives exactly the tangent-space inverse of the parametrization. -/
lemma labelOK_of_dirichlet (b : W.Dirichlet k U) (h : RelOpen U d.tube)
    (hp : p ∈ W.face U) (ht : W.h.time p (tx 1 0)) : LabelOK d W k p := by
  have hw := (view_face b.toBasic h ▸ hp).2
  obtain ⟨D, f, hf, hq, hfp⟩ := b.through hp
  rw [← faceLink_eq _ hw] at hq hfp
  have c := cd_faceLink b h hp
  have c1 := c.of_le b.one_le
  have e : f ∘ faceLink d W =ᶠ[𝓝 p] d.retract := by
    filter_upwards [tends_face b.toBasic h hp ((hf.relOpen b.toBasic).mem _ ⟨_, hq, hfp⟩)]
      with _ hw using (hf.inv hw).2
  have tangent (v : V 4) (hv : d.conormal p ⬝ᵥ v = 0) :
      jac cyl (flat 4) f (faceLink d W p) *ᵥ jac (flat 4) cyl (faceLink d W) p *ᵥ v = v := by
    rw [Matrix.mulVec_mulVec, ← jac_comp _ ((hf.cdAt hq).of_le b.one_le) c1,
      jac_congr e, jac_flat_mulVec, Drum.fderiv_retract_eq_tang hw, Drum.tang_mulVec_eq hv]

  refine ⟨faceLink_cd.mp c, ?_, ?_⟩
  · obtain ⟨K, hK, he⟩ := hf.conformal _ hq
    change pull (W.h.mat (f _)) _ = _ at he
    rw [hfp] at he
    refine ⟨K, hK, fun v w hv hw => ?_⟩
    rw [jac_label c1, jac_label c1, bil_cylMap, ← smul_bil, ← he,
      bil_pull, tangent v hv, tangent w hw]
  · rw [jac_label c1, jac_cylMap, tx_zero]
    refine ((Cone.ofSlice_time ..).mp ((hf.time_iff b.toBasic hq _).mp ?_)).2
    rwa [tangent _ (vertical_tangent ..), hfp]

/-! ## Inverting the label -/

lemma omega_tangent (b : W.Basic k U) (h : RelOpen U d.tube) (hp : p ∈ W.face U)
    {v : V 4} (hv : jac (flat 4) line W.Ω p *ᵥ v = 0) :
    d.conormal p ⬝ᵥ v = 0 := by
  obtain ⟨_, hc, he⟩ := view_normal b h hp
  have h0 := congrFun hv 0
  rw [jac_Ω, he, Pi.zero_apply] at h0
  exact (mul_eq_zero.mp h0).resolve_left hc.ne'

/-- Invertibility when pairing the extended marking with the defining function. -/
lemma stamp_regular (b : W.Basic k U) (h : RelOpen U d.tube) (hp : p ∈ W.face U)
    (ht : W.h.time p (tx 1 0)) (hl : LabelOK d W k p) :
    let g : V 4 → line ×ᵐ cyl := fun x => (W.Ω x, faceLink d W x)
    CdAt (flat 4) (line ×ᵐ cyl) k g p ∧ (jac (flat 4) (line ×ᵐ cyl) g p).det ≠ 0 := by
  have co := b.cdNear.cdAt hp.1
  have cm := faceLink_cd.mpr hl.cd
  refine ⟨co.prodMk cm, mulVec_injective_iff_det_ne.mp ?_⟩
  intro v w he
  by_contra hvw
  have h0 := sub_eq_zero.mpr he
  rw [← Matrix.mulVec_sub, jac_prodMk (co.of_le b.one_le) (cm.of_le b.one_le),
    vstack_mulVec, map_eq_zero_iff _ (vprod _ _).injective] at h0
  have ht' := omega_tangent b h hp (v := v - w) (congrArg Prod.fst h0)
  have hm : fderiv ℝ (label d W) p (v - w) = 0 := by
    have h0' : jac (flat 4) cyl (faceLink d W) p *ᵥ (v - w) = 0 := congrArg Prod.snd h0
    rw [jac_label (cm.of_le b.one_le), h0', Matrix.mulVec_zero]
  obtain ⟨_, -, he'⟩ := hl.conformal
  have e (x : V 4) (hx : d.conormal p ⬝ᵥ x = 0) :
      bil (W.h.mat p) x (v - w) = 0 := by rw [he' _ _ hx ht', hm, bil_zero_right, mul_zero]
  have good := b.good hp.1
  exact (good.perp_pos (good.neg ht) (e _ (vertical_tangent ..))
    (sub_ne_zero.mpr hvw)).ne' (e _ ht')

/-- Conversely, under the label test, any local smooth inverse into the
face is a parametrization as required for Dirichlet. -/
lemma param_of_label (b : W.Basic k U) (h : RelOpen U d.tube)
    (time : ∀ p ∈ W.face U, W.h.time p (tx 1 0))
    (l : ∀ p ∈ W.face U, LabelOK d W k p)
    {D : Set cyl} {f : cyl → V 4} (ho : IsOpen D)
    (cf : ∀ q ∈ D, CdAt cyl (flat 4) k f q)
    (hm : MapsTo f D (W.face U))
    (he : ∀ q ∈ D, faceLink d W (f q) = q) :
    W.IsParam k U D f := by
  suffices aux : ∀ q ∈ D, (∃ a : ℝ, 0 < a ∧ W.h.first cyl f q = a • cylMetric q) ∧
      W.h.time (f q) (jac cyl (flat 4) f q *ᵥ Pi.single 0 1) by
    exact ⟨ho, hm,
      fun q hq => (faceLink_eq _ (view_face b h ▸ hm hq).2).symm.trans (he q hq),
      fun q hq => (cf q hq).cdWithinAt,
      fun q hq => (aux q hq).1, fun q hq => (aux q hq).2⟩

  intro q hq
  have hl := l _ (hm hq)
  have cf1 := (cf q hq).of_le b.one_le
  have cl1 := (faceLink_cd.mpr hl.cd).of_le b.one_le
  have e0 : W.Ω ∘ f =ᶠ[𝓝 q] fun _ => 0 :=
    (ho.eventually_mem hq).mono fun _ hy => (hm hy).2
  have e1 : faceLink d W ∘ f =ᶠ[𝓝 q] id := (ho.eventually_mem hq).mono he
  let m := jac cyl (flat 4) f q
  have co1 := (b.cdNear.cdAt (hm hq).1).of_le b.one_le
  have tangent (v : V 3) : d.conormal (f q) ⬝ᵥ m *ᵥ v = 0 := by
    apply omega_tangent b h (hm hq)
    rw [Matrix.mulVec_mulVec, ← jac_comp q co1 cf1, jac_congr e0, jac_const, Matrix.zero_mulVec]
  have left (v : V 3) :
      fderiv ℝ (label d W) (f q) (m *ᵥ v) = jac cyl (flat 4) cylMap q *ᵥ v := by
    rw [jac_label cl1, Matrix.mulVec_mulVec v _ m,
      ← jac_comp q cl1 cf1, jac_congr e1, jac_id, Matrix.one_mulVec, he q hq]
  obtain ⟨a, ha, he'⟩ := hl.conformal
  have met (v w : V 3) :
      bil (W.h.mat (f q)) (m *ᵥ v) (m *ᵥ w) = a * bil (cylMetric q) v w := by
    rw [he' _ _ (tangent v) (tangent w), left, left, bil_cylMap]
  refine ⟨⟨a, ha, ?_⟩, ?_⟩
  · change pull (W.h.mat (f q)) m = _
    ext i j
    rw [← bil_single (pull _ _), bil_pull, met, bil_single]
    rfl
  · refine ((b.good (hm hq).1).time_iff (time _ (hm hq))).mpr ⟨?_, ?_⟩
    · rw [met, bil_single, cylMetric_zero_zero, mul_neg_one]
      exact neg_neg_of_pos ha
    · rw [he' _ _ (vertical_tangent ..) (tangent _), left, jac_cylMap_time,
        bil_eta, tx_zero, sp_tx, dotProduct_zero, add_zero, mul_one]
      exact mul_neg_of_pos_of_neg ha (neg_neg_of_pos hl.pos)

/-- The label test implies Dirichlet. Indeed we can find the required
inverse by inverting the pair (defining function, extended marking).
That inverse has regularity k at points corresponding to the face nearby,
which suffices for the regularity of the local parametrization. -/
lemma dirichlet_of_label (b : W.Basic k U) (h : RelOpen U d.tube)
    (time : ∀ p ∈ W.face U, W.h.time p (tx 1 0))
    (l : ∀ p ∈ W.face U, LabelOK d W k p) : W.Dirichlet k U := by
  refine ⟨b, fun p hp => ?_⟩
  let g : V 4 → line ×ᵐ cyl := fun x => (W.Ω x, faceLink d W x)
  let i : cyl → line ×ᵐ cyl := fun q => (0, q)
  have ci (q) : CdAt cyl (line ×ᵐ cyl) k i q :=
    cdAt_const.prodMk reg_cyl.id.cdAt
  have reg x hx := stamp_regular b h hx (time x hx) (l x hx)
  obtain ⟨e, hep, he, -⟩ := (reg p hp).1.local_inverse' b.one_le (reg p hp).2
  change g = _ at he
  let q := faceLink d W p
  let f := e.symm ∘ i
  have iq : i q = e p := by rw [← he]; exact Prod.ext hp.2.symm rfl
  have hs : i q ∈ e.target := iq ▸ e.map_source hep
  have fp : f q = p := by unfold f; rw [Function.comp_apply, iq, e.left_inv hep]

  have ht : Tendsto f (𝓝 q) (𝓝 p) :=
    fp ▸ (e.symm.continuousAt hs).tendsto.comp (ci q).continuousAt.tendsto
  have ev : ∀ᶠ z in 𝓝 q, CdAt cyl (flat 4) k f z ∧ f z ∈ W.face U ∧ faceLink d W (f z) = z := by
    filter_upwards [ht.eventually (b.eventually_face hp.1),
      (ci q).continuousAt.eventually (e.open_target.eventually_mem hs)] with z hface hz
    have efg : g (f z) = i z := by rw [he]; exact e.right_inv hz
    have hm := hface.mpr (congrArg Prod.fst efg)
    have cg : CdAt (line ×ᵐ cyl) (flat 4) k e.symm (g (f z)) := by
      apply (reg _ hm).1.cdAt_left_inverse b.one_le (reg _ hm).2
      change ∀ᶠ y in 𝓝 (f z), e.symm (g y) = y
      rw [he]
      exact e.eventually_left_inverse (e.map_target hz)
    rw [efg] at cg
    exact ⟨cg.comp _ (ci z), hm, congrArg Prod.snd efg⟩
  obtain ⟨D, hD, ho, hq⟩ := mem_nhds_iff.mp ev
  exact ⟨D, f, param_of_label b h time l ho (fun _ hz => (hD hz).1)
    (fun _ hz => (hD hz).2.1) (fun _ hz => (hD hz).2.2), ⟨q, hq, fp⟩⟩

theorem makeLabelAPI : LabelAPI where
  face := view_face
  normal b h := view_normal b h
  basic := view_basic
  iff b h ht := ⟨fun hb _ hp => labelOK_of_dirichlet hb h hp (ht _ hp),
    dirichlet_of_label b h ht⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.makeLabelAPI

/-- Invert near a face point. -/
lemma label_inverse (b : W.Dirichlet k U) (h : RelOpen U d.tube) (hp : p ∈ W.face U) :
    ∃ y : V 4 → V 4, ContDiffAt ℝ k y (cylMap (W.mark p)) ∧
      (∀ᶠ x in 𝓝[d.wall] p, y (cylMap (W.mark x)) = x) ∧
      (∀ᶠ z in 𝓝[range cylMap] (cylMap (W.mark p)),
        y z ∈ W.face U ∧ cylMap (W.mark (y z)) = z) := by
  obtain ⟨_, f, hf, hm, he⟩ := b.through hp
  have c := cd_uncyl k (mem_range_self (W.mark p))
  rw [← uncyl_map (W.mark p)] at hm
  refine ⟨f ∘ uncyl, ?_, ?_, ?_⟩
  · apply cdAt_flat_iff.mp
    exact (hf.cdAt hm).comp (M := flat 4) (N := cyl) (f := uncyl) _ c
  · rw [← face_nhds b.toBasic h hp]
    rw [uncyl_map] at hm
    filter_upwards [(hf.relOpen b.toBasic).mem _ ⟨_, hm, he⟩] with x hx
    rw [Function.comp_apply, uncyl_map, (hf.inv hx).2]
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [c.continuousAt.eventually (hf.isOpen.eventually_mem hm)] with _ hz hr
    exact ⟨hf.maps hz, (congrArg cylMap (hf.mark _ hz)).trans (cyl_uncyl hr)⟩

/-! ## Stability of the marking and its inverse -/

variable {ι : Type*} {l : Filter ι} {W' : ι → Wall (flat 4)} {K : Set (V 4)}

lemma tends_faceLink
    (ht : TendsCAt k l (fun i => label d (W' i)) (label d W) p) :
    TendsMCAt (flat 4) cyl k l (fun i => faceLink d (W' i)) (faceLink d W) p := by
  have t := tendsMCAt_flat_iff.mpr ht
  refine (t.post (cd_uncyl k ⟨_, rfl⟩)).congr ?_ ?_
  · exact .of_forall fun _ => uncyl_map _
  · exact .of_forall fun _ => uncyl_map _

/-- Setting for comparing markings on compact sets. -/
structure ViewChange (d : Drum) (k : ℕ∞ω) (l : Filter ι)
    (W : Wall (flat 4)) (W' : ι → Wall (flat 4)) (K U : Set (V 4)) : Prop where
  compact : IsCompact K
  sub : K ⊆ U
  tube : RelOpen U d.tube
  base : W.Good k U
  limit : ∀ p ∈ K ∩ d.wall, TendsCAt k l (fun i => label d (W' i)) (label d W) p

namespace ViewChange

variable (h : ViewChange d k l W W' K U)
include h

lemma face : W.face U = U ∩ d.wall := view_face h.base.toBasic h.tube

lemma faceK : W.face K = K ∩ d.wall := by
  have he : W.face K = K ∩ W.face U :=
    Set.ext fun _ => ⟨fun hp => ⟨hp.1, h.sub hp.1, hp.2⟩, fun hp => ⟨hp.1, hp.2.2⟩⟩
  rw [he, h.face, ← inter_assoc, inter_eq_self_of_subset_left h.sub]

lemma compact_dom : IsCompact (W.dom K) := by
  have hc : IsCompact (W.face K) := h.faceK ▸ h.compact.inter_right d.isClosed_wall
  exact hc.image_of_continuousOn (h.base.cd_mark.continuousOn.mono (Wall.face_mono h.sub))

lemma transition :
    TendsMCOn cyl cyl k l (fun i => (W' i).mark ∘ W.param U) id (W.dom K) := by
  rintro _ ⟨p, hp, rfl⟩
  have hp' := Wall.face_mono h.sub hp
  have hq : W.mark p ∈ W.dom U := ⟨_, hp', rfl⟩
  have hf := (h.base.isParam.cdAt hq).tendsMCAt (l := l)
  have hg := tends_faceLink (h.limit _ (h.faceK ▸ hp))
  rw [← h.base.param_mark hp'] at hg
  have e y (hy : y ∈ W.dom U) : W.param U y ∈ d.wall :=
    (h.face ▸ h.base.isParam.maps hy).2
  have ev := h.base.dom_open.eventually_mem hq
  refine (hf.andThen hg).congr ?_ ?_
  · exact (tendsto_snd.eventually ev).mono fun _ hy => faceLink_eq _ (e _ hy)
  · exact ev.mono fun _ hy => (faceLink_eq _ (e _ hy)).trans (h.base.isParam.mark _ hy)

lemma map_transition :
    map (fun z => (z.1, (W' z.1).mark (W.param U z.2))) (l ×ˢ 𝓝ˢ (W.dom K))
      = l ×ˢ 𝓝ˢ (W.dom K) := by
  have e := h.transition.map_eq h.base.one_le h.compact_dom
    (fun _ _ => by rw [jac_id, Matrix.det_one]; exact one_ne_zero)
  rw [image_id] at e
  exact e

/-- Marking injective on a common wall neighborhood. -/
lemma mark_inj :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ᶠ i in l, InjOn (W' i).mark (O ∩ d.wall) := by
  obtain ⟨S, hS, hi⟩ := h.transition.eventually_injOn h.base.one_le h.compact_dom
    (fun _ _ _ _ => id) (fun _ _ => by rw [jac_id, Matrix.det_one]; exact one_ne_zero)
  let A := {p | p ∈ d.wall → p ∈ W.face U ∧ W.mark p ∈ S}
  refine ⟨interior A, isOpen_interior, ?_, hi.mono ?_⟩
  · intro p hp
    rw [mem_interior_iff_mem_nhds]
    by_cases hw : p ∈ d.wall
    · have hf : p ∈ W.face K := h.faceK ▸ ⟨hp, hw⟩
      have hfu := Wall.face_mono h.sub hf
      apply eventually_nhdsWithin_iff.mp
      rw [← face_nhds h.base.toBasic h.tube hfu]
      exact inter_mem self_mem_nhdsWithin
        (h.base.cd_mark.continuousOn _ hfu (mem_nhdsSet_iff_forall.mp hS _ ⟨_, hf, rfl⟩))
    · exact mem_of_superset (d.isClosed_wall.isOpen_compl.mem_nhds hw)
        (fun _ hn hw => (hn hw).elim)
  · intro i hi p hp q hq e
    obtain ⟨hp', hpS⟩ := interior_subset hp.1 hp.2
    obtain ⟨hq', hqS⟩ := interior_subset hq.1 hq.2
    refine h.base.injOn hp' hq' (hi hpS hqS ?_)
    rwa [Function.comp_apply, Function.comp_apply,
      h.base.param_mark hp', h.base.param_mark hq']

lemma domain (hg : ∀ᶠ i in l, (W' i).Good k U) :
    ∃ O, IsOpen O ∧ W.dom K ⊆ O ∧ ∀ᶠ i in l, O ⊆ (W' i).dom U := by
  have hn : ∀ᶠ z in l ×ˢ 𝓝ˢ (W.dom K), z.2 ∈ (W' z.1).dom U := by
    rw [← h.map_transition, eventually_map]
    have hs := h.base.dom_open.mem_nhdsSet.mpr (Wall.dom_mono h.sub)
    filter_upwards [prod_mem_prod hg hs] with z hz
    refine ⟨_, ?_, rfl⟩
    rw [view_face hz.1.toBasic h.tube, ← h.face]
    exact h.base.isParam.maps hz.2
  obtain ⟨_, hl, S, hS, he⟩ := mem_prod_iff.mp hn
  refine ⟨interior S, isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hS x hx),
    mem_of_superset hl fun i hi x hx => he (a := (i, x)) ⟨hi, interior_subset hx⟩⟩

lemma param (hg : ∀ᶠ i in l, (W' i).Good k U) :
    TendsMCOn cyl (flat 4) k l (fun i => (W' i).param U) (W.param U) (W.dom K) := by
  intro q hq
  have hqu := Wall.dom_mono h.sub hq
  have t : TendsMCAt cyl cyl k l (fun i => W.mark ∘ (W' i).param U) id q := by
    refine (h.transition q hq).inverse h.base.one_le
      (by rw [jac_id, Matrix.det_one]; exact one_ne_zero) ?_ (.of_forall fun _ => rfl)
    filter_upwards [prod_mem_prod hg (h.base.dom_open.mem_nhds hqu)] with z hz
    have hm := h.base.isParam.maps hz.2
    rw [h.face, ← view_face hz.1.toBasic h.tube] at hm
    rw [Function.comp_apply, Function.comp_apply, hz.1.param_mark hm,
      h.base.isParam.mark _ hz.2]
  refine (t.post (h.base.isParam.cdAt hqu)).congr ?_ (.of_forall fun _ => rfl)
  obtain ⟨O, ho, hO, hg'⟩ := h.domain hg
  filter_upwards [prod_mem_prod (hg.and hg') (ho.mem_nhds (hO hq))] with z hz
  have hm := hz.1.1.isParam.maps (hz.1.2 hz.2)
  rw [view_face hz.1.1.toBasic h.tube, ← h.face] at hm
  exact h.base.param_mark hm

lemma mark (hg : ∀ᶠ i in l, (W' i).Good k U) (hp : p ∈ W.face K)
    {x : ι → V 4} (hx : Tendsto x l (𝓝 p)) (hf : ∀ᶠ i in l, x i ∈ (W' i).face U) :
    Tendsto (fun i => (W' i).mark (x i)) l (𝓝 (W.mark p)) := by
  rw [h.faceK] at hp
  rw [← faceLink_eq _ hp.2]
  refine ((tends_faceLink (h.limit _ hp)).tendsto_apply hx).congr' ?_
  filter_upwards [hg, hf] with i hi hf
  rw [view_face hi.toBasic h.tube] at hf
  exact faceLink_eq _ hf.2

end ViewChange

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
