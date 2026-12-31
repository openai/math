module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone

/-!
# Coordinates adapted to a temporal function

A sliced metric (`Sliced g`) has Lorentzian signature with spacelike
coordinate slices (first-coordinate covector timelike). This file provides:

* equivalent formulations
* slicing the cone (`Cone.ofSlice`)
* lapse, shift, metric splitting
* openness, continuity, speed bounds
* Minkowski examples.

We use coordinate 0 for time throughout.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open Extensions

open _root_.Filter Set _root_.Matrix
open scoped Topology

variable {m n : ℕ} [NeZero n]
variable {g : Mat n n} {u v : V n}

section Slicing

lemma Cone.ofSlice_g (g : Mat n n) : (Cone.ofSlice g).g = g := rfl

lemma Cone.ofSlice_time (g : Mat n n) (v : V n) :
    (Cone.ofSlice g).time v ↔ bil g v v < 0 ∧ 0 < v 0 := Iff.rfl

lemma Cone.ofSlice_eq (g : Mat n n) :
    Cone.ofSlice g = Cone.ofTemporal g (Pi.single 0 1) := by
  simp only [Cone.ofSlice, Cone.ofTemporal, single_one_dotProduct]

lemma sliced_iff_spacelikeKer :
    Sliced g ↔ Lorentz g ∧ SpacelikeKer g (Pi.single 0 1) := by
  constructor
  · intro h
    exact ⟨h.toLorentz, h.spacelikeKer_iff.mpr ((bil_single ..).trans_lt h.inv_neg)⟩
  · rintro ⟨h, hs⟩
    exact ⟨h, by simpa only [bil_single] using h.spacelikeKer_iff.mp hs⟩

namespace Sliced

variable (h : Sliced g)
include h

lemma ker : SpacelikeKer g (Pi.single 0 1) :=
  (sliced_iff_spacelikeKer.mp h).2

lemma bil_neg_single : bil g⁻¹ (Pi.single 0 1) (Pi.single 0 1) < 0 :=
  (bil_single ..).trans_lt h.inv_neg

lemma bil_pos (hv : v 0 = 0) (hv0 : v ≠ 0) : 0 < bil g v v :=
  h.ker ((single_one_dotProduct ..).trans hv) hv0

lemma spacelikeTime (v : V n) (hv : bil g v v ≤ 0) (hv' : v 0 = 0) : v = 0 :=
  by_contra fun hn => (h.bil_pos hv' hn).not_ge hv

lemma good : (Cone.ofSlice g).Good := by
  rw [Cone.ofSlice_eq]
  exact h.good_ofTemporal h.bil_neg_single

lemma temporal : (Cone.ofSlice g).temporal (Pi.single 0 1) := by
  rw [Cone.ofSlice_eq]
  exact Cone.ofTemporal_self h.toLorentz h.bil_neg_single

lemma causal_iff : (Cone.ofSlice g).causal v ↔ bil g v v ≤ 0 ∧ 0 ≤ v 0 := by
  rw [h.good.causal_iff_temporal h.temporal, single_one_dotProduct, Cone.ofSlice_g]

lemma causal_pos (hv : (Cone.ofSlice g).causal v) (hv0 : v ≠ 0) : 0 < v 0 := by
  simpa only [single_one_dotProduct] using h.temporal v hv hv0

lemma causal_nonneg (hv : (Cone.ofSlice g).causal v) : 0 ≤ v 0 :=
  (h.causal_iff.mp hv).2

lemma inv_col_time : (Cone.ofSlice g).time (-g⁻¹.col 0) := by
  simpa only [Cone.ofSlice_g, mulVec_single_one] using h.good.temporal_iff.mp h.temporal

protected lemma smul {r : ℝ} (hr : 0 < r) : Sliced (r • g) := by
  refine ⟨h.toLorentz.smul hr, ?_⟩
  rw [mat_inv_real_smul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) h.inv_neg

end Sliced

lemma sliced_of_pos (hg : g.IsSymm) (hu : bil g u u < 0)
    (hp : ∀ v, v 0 = 0 → v ≠ 0 → 0 < bil g v v) : Sliced g := by
  have hs : SpacelikeKer g (Pi.single 0 1) :=
    fun {v} hv => hp v (by rwa [single_one_dotProduct] at hv)
  exact sliced_iff_spacelikeKer.mpr ⟨hs.lorentz hg ⟨u, hu⟩, hs⟩

lemma sliced_iff_pos :
    Sliced g ↔ Lorentz g ∧ ∀ v, v 0 = 0 → v ≠ 0 → 0 < bil g v v := by
  rw [sliced_iff_spacelikeKer]
  simp only [SpacelikeKer, single_one_dotProduct]

lemma Cone.Good.sliced {c : Cone n} (h : c.Good) (hp : c.temporal (Pi.single 0 1)) :
    Sliced c.g :=
  sliced_iff_spacelikeKer.mpr ⟨h.toLorentz, h.temporal_spacelikeKer hp⟩

lemma Cone.Good.slice_eq {c : Cone n} (h : c.Good) (hp : c.temporal (Pi.single 0 1)) :
    Cone.ofSlice c.g = c := by
  rw [Cone.ofSlice_eq, h.ofTemporal_eq hp]

lemma sliced_smul_iff {r : ℝ} (hr : 0 < r) : Sliced (r • g) ↔ Sliced g :=
  ⟨fun h => inv_smul_smul₀ hr.ne' g ▸ h.smul (inv_pos.mpr hr), fun h => h.smul hr⟩

lemma Cone.ofSlice_smul {r : ℝ} (hr : 0 < r) (g : Mat n n) :
    Cone.ofSlice (r • g) = (Cone.ofSlice g).scale r := by
  have h (a : ℝ) : r * a < 0 ↔ a < 0 := by rw [← mul_lt_mul_iff_right₀ hr (b := a), mul_zero]
  simp only [Cone.ofSlice, smul_bil, h, Cone.scale]

lemma Sliced.pull_of_zero {A : Mat n n} (h : Sliced g) (ha : A.det ≠ 0)
    (he : ∀ v, v 0 = 0 → (A *ᵥ v) 0 = 0) : Sliced (pull g A) := by
  refine sliced_iff_pos.mpr ⟨h.toLorentz.pull ha, fun v hv hv0 => ?_⟩
  rw [bil_pull]
  exact h.bil_pos (he v hv) (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr ha) hv0)

lemma Cone.ofSlice_pull (g : Mat n n) {A : Mat n n}
    (he : ∀ v, 0 < (A *ᵥ v) 0 ↔ 0 < v 0) :
    Cone.ofSlice (SmoothBranching.pull g A) = (Cone.ofSlice g).pull A := by
  simp only [Cone.ofSlice, Cone.pull, bil_pull, he]

end Slicing

section Lapse

/-- Lapse, positive. -/
def sliceLapse (g : Mat n n) : ℝ := (√(-g⁻¹ 0 0))⁻¹

/-- Normal evolution, with unit coordinate time. -/
def sliceFlow (g : Mat n n) : V n := (g⁻¹ 0 0)⁻¹ • g⁻¹.col 0

lemma sliceNormal_eq (g : Mat n n) :
    sliceNormal g = -sliceLapse g • g⁻¹.col 0 := rfl

lemma sliceFlow_apply (g : Mat n n) (i : Fin n) :
    sliceFlow g i = g⁻¹ i 0 / g⁻¹ 0 0 := by
  rw [div_eq_inv_mul]; rfl

namespace Sliced

variable (h : Sliced g)
include h

lemma lapse_pos : 0 < sliceLapse g :=
  inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr h.inv_neg))

lemma lapse_sq : sliceLapse g ^ 2 = -(g⁻¹ 0 0)⁻¹ := by
  rw [sliceLapse, inv_pow, Real.sq_sqrt (neg_nonneg.mpr h.inv_neg.le), _root_.inv_neg]

lemma sliceFlow_eq : sliceFlow g = sliceLapse g • sliceNormal g := by
  rw [sliceFlow, sliceNormal_eq, smul_smul, mul_neg, ← sq, h.lapse_sq, neg_neg]

lemma sliceFlow_zero : sliceFlow g 0 = 1 := by
  rw [sliceFlow_apply, div_self h.inv_neg.ne]

lemma sliceNormal_zero : sliceNormal g 0 = (sliceLapse g)⁻¹ := by
  have e := h.sliceFlow_zero
  rw [h.sliceFlow_eq, Pi.smul_apply, smul_eq_mul] at e
  rw [← mul_right_inj' h.lapse_pos.ne', e, mul_inv_cancel₀ h.lapse_pos.ne']

lemma sliceNormal_zero' : sliceNormal g 0 = √(-g⁻¹ 0 0) := by
  rw [h.sliceNormal_zero, sliceLapse, inv_inv]

lemma lower_sliceNormal :
    g *ᵥ sliceNormal g = -sliceLapse g • Pi.single 0 1 := by
  rw [sliceNormal_eq, mulVec_smul, ← mulVec_single_one, mulVec_inv_mulVec₀ h.det_ne]

lemma bil_sliceNormal (v : V n) :
    bil g (sliceNormal g) v = -sliceLapse g * v 0 := by
  rw [bil_eq_dot h.isSymm, h.lower_sliceNormal, smul_dotProduct, single_one_dotProduct]; rfl

lemma sliceNormal_unit : bil g (sliceNormal g) (sliceNormal g) = -1 := by
  rw [h.bil_sliceNormal, h.sliceNormal_zero, neg_mul, mul_inv_cancel₀ h.lapse_pos.ne']

lemma sliceNormal_time : (Cone.ofSlice g).time (sliceNormal g) := by
  rw [sliceNormal_eq, neg_smul, ← smul_neg]
  exact h.good.time_smul h.lapse_pos h.inv_col_time

lemma sliceFlow_time : (Cone.ofSlice g).time (sliceFlow g) := by
  rw [h.sliceFlow_eq]
  exact h.good.time_smul h.lapse_pos h.sliceNormal_time

lemma bil_sliceFlow (v : V n) :
    bil g (sliceFlow g) v = -(sliceLapse g ^ 2) * v 0 := by
  rw [h.sliceFlow_eq, bil_smul_left, h.bil_sliceNormal, ← mul_assoc, mul_neg, sq]

lemma sliceFlow_sq : bil g (sliceFlow g) (sliceFlow g) = (g⁻¹ 0 0)⁻¹ := by
  rw [h.bil_sliceFlow, h.sliceFlow_zero, mul_one, h.lapse_sq, neg_neg]

lemma sliceNormal_unique (hv : (Cone.ofSlice g).time v) (hu : bil g v v = -1)
    (hp : ∀ w, w 0 = 0 → bil g v w = 0) : v = sliceNormal g := by
  -- The two normals have the same hyperplane as orthogonal complement.
  let r := v 0 * sliceLapse g
  have hr := mul_pos hv.2 h.lapse_pos
  have hw : (v - r • sliceNormal g) 0 = 0 := by
    rw [Pi.sub_apply, Pi.smul_apply, h.sliceNormal_zero, smul_eq_mul]
    exact sub_eq_zero.mpr (mul_inv_cancel_right₀ h.lapse_pos.ne' (v 0)).symm
  have e : v = r • sliceNormal g := by
    apply sub_eq_zero.mp
    refine h.spacelikeTime _ ?_ hw
    rw [bil_sub_left, bil_smul_left, hp _ hw, h.bil_sliceNormal, hw, mul_zero, mul_zero, sub_zero]
  rw [e, bil_smul_smul, h.sliceNormal_unit, mul_neg_one, neg_inj, sq_eq_one_iff] at hu
  rw [e, hu.resolve_right (ne_of_gt ((neg_lt_zero.mpr one_pos).trans hr)), one_smul]

end Sliced
end Lapse

section Spatial

/-- Shift vector; sign chosen so coordinate time derivative =
lapse times unit normal + shift. -/
def sliceShift (g : Mat (m+1) (m+1)) : V m := -sp (sliceFlow g)

lemma sliceShift_apply (g : Mat (m+1) (m+1)) (i : Fin m) :
    sliceShift g i = -(g⁻¹ i.succ 0 / g⁻¹ 0 0) := by
  rw [← sliceFlow_apply]; rfl

variable {g : Mat (m+1) (m+1)}

lemma sliced_iff_sliceMetric :
    Sliced g ↔ Lorentz g ∧ (sliceMetric g).PosDef := by
  rw [sliced_iff_spacelikeKer, ← pull_sliceIncl]
  have e : (sliceIncl m)ᵀ *ᵥ Pi.single 0 1 = 0 := by
    rw [mulVec_single_one]
    exact funext sliceIncl_apply_zero
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨h, h.spacelike_of_covector sliceIncl_injective (h.spacelikeKer_iff.mp hs) e⟩
  · rintro ⟨h, ha⟩
    refine ⟨h, h.spacelikeKer_iff.mpr (h.covector_of_spacelike ha ?_ e)⟩
    intro he
    exact one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun he 0)

lemma sliced_of_sliceMetric (hg : g.IsSymm) (ha : (sliceMetric g).PosDef)
    {u : V (m+1)} (hu : bil g u u < 0) : Sliced g :=
  sliced_iff_sliceMetric.mpr
    ⟨lorentz_of_spacelike hg ((pull_sliceIncl g).symm ▸ ha) hu, ha⟩

namespace Sliced

variable (h : Sliced g)
include h

lemma sliceMetric_posDef : (sliceMetric g).PosDef :=
  (sliced_iff_sliceMetric.mp h).2

lemma sliceIncl_posDef : (pull g (sliceIncl m)).PosDef := by
  rw [pull_sliceIncl]
  exact h.sliceMetric_posDef

lemma isUnitNormal : IsUnitNormal g (sliceIncl m) (sliceNormal g) :=
  ⟨h.isSymm, h.sliceIncl_posDef.det_ne, h.sliceNormal_unit,
    fun _ => by rw [h.bil_sliceNormal, sliceIncl_mulVec, tx_zero, mul_zero]⟩

lemma sliceFlow_eq_tx : sliceFlow g = tx 1 (-sliceShift g) := by
  rw [sliceShift, neg_neg]
  simpa only [h.sliceFlow_zero] using (tx_sp (sliceFlow g)).symm

lemma proj_eq (v : V (m+1)) :
    proj g (sliceIncl m) *ᵥ v = sp v + v 0 • sliceShift g := by
  have hv : sliceIncl m *ᵥ proj g (sliceIncl m) *ᵥ v = v - v 0 • sliceFlow g := by
    have e := h.isUnitNormal.decomp v
    rw [h.bil_sliceNormal, neg_mul, neg_smul, sub_neg_eq_add] at e
    rw [h.sliceFlow_eq, smul_smul, mul_comm (v 0), eq_sub_iff_add_eq]
    exact e
  rw [sliceIncl_mulVec] at hv
  rw [sliceShift, smul_neg, ← sub_eq_add_neg]
  exact congrArg sp hv

lemma bil_decomp (v w : V (m+1)) :
    bil g v w = bil (sliceMetric g)
      (sp v + v 0 • sliceShift g) (sp w + w 0 • sliceShift g) -
      (sliceLapse g ^ 2) * (v 0 * w 0) := by
  rw [h.isUnitNormal.bil_decomp, pull_sliceIncl, h.proj_eq, h.proj_eq, h.bil_sliceNormal,
      h.bil_sliceNormal, mul_mul_mul_comm, neg_mul_neg, sq]

lemma bil_tx (t s : ℝ) (x y : V m) :
    bil g (tx t x) (tx s y) = bil (sliceMetric g)
      (x + t • sliceShift g) (y + s • sliceShift g) - (sliceLapse g ^ 2) * (t * s) := by
  rw [h.bil_decomp, sp_tx, sp_tx, tx_zero, tx_zero]

lemma inv_decomp :
    g⁻¹ = sliceIncl m * (sliceMetric g)⁻¹ * (sliceIncl m)ᵀ -
      vecMulVec (sliceNormal g) (sliceNormal g) := by
  rw [← pull_sliceIncl]
  exact h.isUnitNormal.inv_decomp

lemma bil_inv_decomp (p q : V (m+1)) :
    bil g⁻¹ p q =
      bil (sliceMetric g)⁻¹ (sp p) (sp q) - (p ⬝ᵥ sliceNormal g) * (q ⬝ᵥ sliceNormal g) := by
  rw [h.isUnitNormal.bil_inv_decomp, pull_sliceIncl, sliceIncl_transpose_mulVec,
      sliceIncl_transpose_mulVec]

lemma inv_sliceMetric :
    (sliceMetric g)⁻¹ =
      sliceMetric g⁻¹ + vecMulVec (sp (sliceNormal g)) (sp (sliceNormal g)) := by
  refine bil_ext fun p q => ?_
  have e := h.isUnitNormal.bil_inv_decomp (sliceIncl m *ᵥ p) (sliceIncl m *ᵥ q)
  rw [← bil_pull, pull_sliceIncl, pull_sliceIncl, mulVec_mulVec, mulVec_mulVec,
      sliceIncl_transpose_mul_self, one_mulVec, one_mulVec, ← dot_transpose_mulVec,
      ← dot_transpose_mulVec, sliceIncl_transpose_mulVec] at e
  rw [add_bil, bil_vecMulVec, dotProduct_comm _ p, dotProduct_comm _ q, e, sub_add_cancel]

lemma inv_sliceMetric_apply (i j : Fin m) :
    (sliceMetric g)⁻¹ i j =
      g⁻¹ i.succ j.succ - g⁻¹ 0 i.succ * g⁻¹ 0 j.succ / g⁻¹ 0 0 := by
  rw [h.inv_sliceMetric, Matrix.add_apply, sliceMetric_apply, vecMulVec_apply,
      sp_apply, sp_apply, sliceNormal_eq, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_mul_mul_comm, neg_mul_neg, ← sq, h.lapse_sq,
      neg_mul, sub_eq_add_neg, div_eq_inv_mul, h.isSymm.inv.apply i.succ 0,
      h.isSymm.inv.apply j.succ 0]
  rfl

end Sliced
end Spatial

section Topology
open Cone.Extensions

variable {X : Type*} {l : Filter X} {G : X → Mat n n}

lemma Sliced.eventually_symm (h : Sliced g) :
    ∀ᶠ g' in 𝓝 g, g'.IsSymm → Sliced g' := by
  have he : ∀ᶠ g' in 𝓝 g, g'⁻¹ 0 0 < 0 :=
    ((tendsto_id.matrix_inv h.det_ne).matrix_elem 0 0).eventually_lt tendsto_const_nhds h.inv_neg
  exact (h.toLorentz.eventually_symm.and he).mono fun _ hx hs => ⟨hx.1 hs, hx.2⟩

lemma isOpen_sliced : IsOpen {g : Mat n n | g.IsSymm → Sliced g} :=
  isOpen_symm_imp fun _ => Sliced.eventually_symm

protected lemma Extensions.Filter.Tendsto.eventually_sliced (h : Tendsto G l (𝓝 g))
    (hg : Sliced g) (hs : ∀ᶠ x in l, (G x).IsSymm) : ∀ᶠ x in l, Sliced (G x) :=
  (hs.and (h.eventually hg.eventually_symm)).mono fun _ hx => hx.2 hx.1

protected lemma Extensions.Filter.Tendsto.cone_ofSlice (h : Tendsto G l (𝓝 g))
    (hg : Sliced g) (hs : ∀ᶠ x in l, (G x).IsSymm) :
    Tendsto (fun x => Cone.ofSlice (G x)) l (𝓝 (Cone.ofSlice g)) := by
  simp only [Cone.ofSlice_eq]
  exact h.cone_ofTemporal tendsto_const_nhds hg.toLorentz hg.bil_neg_single hs

protected lemma Extensions.ContinuousOn.cone_ofSlice [TopologicalSpace X] {s : Set X}
    (h : ContinuousOn G s) (hg : ∀ x ∈ s, Sliced (G x)) :
    ContinuousOn (fun x => Cone.ofSlice (G x)) s :=
  fun x hx => (h x hx).tendsto.cone_ofSlice (hg x hx)
    (eventually_mem_nhdsWithin.mono fun _ hy => (hg _ hy).isSymm)

protected lemma Extensions.Continuous.cone_ofSlice [TopologicalSpace X]
    (h : Continuous G) (hg : ∀ x, Sliced (G x)) :
    Continuous (fun x => Cone.ofSlice (G x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (h.tendsto x).cone_ofSlice (hg x) (Eventually.of_forall fun _ => (hg _).isSymm)

protected lemma Extensions.Filter.Tendsto.sliceLapse (h : Tendsto G l (𝓝 g))
    (hg : Sliced g) :
    Tendsto (fun x => sliceLapse (G x)) l (𝓝 (sliceLapse g)) :=
  ((h.matrix_inv hg.det_ne).matrix_elem 0 0).neg.sqrt.inv₀
    (Real.sqrt_pos.mpr (neg_pos.mpr hg.inv_neg)).ne'

protected lemma Extensions.Filter.Tendsto.sliceNormal (h : Tendsto G l (𝓝 g))
    (hg : Sliced g) :
    Tendsto (fun x => sliceNormal (G x)) l (𝓝 (sliceNormal g)) :=
  (h.sliceLapse hg).neg.smul ((h.matrix_inv hg.det_ne).matrix_col 0)

protected lemma Extensions.Filter.Tendsto.sliceFlow (h : Tendsto G l (𝓝 g))
    (hg : Sliced g) :
    Tendsto (fun x => sliceFlow (G x)) l (𝓝 (sliceFlow g)) :=
  (((h.matrix_inv hg.det_ne).matrix_elem 0 0).inv₀ hg.inv_neg.ne).smul
    ((h.matrix_inv hg.det_ne).matrix_col 0)

protected lemma Extensions.Filter.Tendsto.sliceMetric
    {G : X → Mat (m+1) (m+1)} {g : Mat (m+1) (m+1)} (h : Tendsto G l (𝓝 g)) :
    Tendsto (fun x => sliceMetric (G x)) l (𝓝 (sliceMetric g)) :=
  h.matrix_submatrix Fin.succ Fin.succ

lemma Sliced.eventually_speed_abs (h : Sliced g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g' in 𝓝 g, ∀ v, bil g' v v ≤ 0 → ‖v‖ ≤ C * |v 0| := by
  obtain ⟨C, hC, he⟩ := h.ker.eventually_speed
  refine ⟨C, hC, ?_⟩
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he] with _ hx v hv
  simpa only [single_one_dotProduct] using hx v hv

lemma Sliced.eventually_speed (h : Sliced g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g' in 𝓝 g, ∀ v, 0 ≤ v 0 → bil g' v v ≤ 0 → ‖v‖ ≤ C * v 0 := by
  obtain ⟨C, hC, he⟩ := h.eventually_speed_abs
  refine ⟨C, hC, he.mono fun _ hx v hv hv' => ?_⟩
  simpa only [abs_of_nonneg hv] using hx v hv'

lemma exists_uniform_speed {K : Set (Mat n n)} (hK : IsCompact K) (h : ∀ g ∈ K, Sliced g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝ˢ K, ∀ v, bil g v v ≤ 0 → ‖v‖ ≤ C * |v 0| := by
  have he : ∀ᶠ z in atTop ×ˢ 𝓝ˢ K, ∀ v, bil z.2 v v ≤ 0 → ‖v‖ ≤ z.1 * |v 0| := by
    refine hK.mem_prod_nhdsSet_of_forall fun g hg => ?_
    obtain ⟨C, _, he⟩ := (h g hg).eventually_speed_abs
    have hh := (eventually_ge_atTop C).prod_mk he
    exact hh.mono fun _ hz v hv => (hz.2 v hv).trans (mul_le_mul_of_nonneg_right hz.1 (abs_nonneg _))
  exact ((eventually_gt_atTop 0).and he.curry).exists

end Topology

section Minkowski

lemma isSymm_eta (n : ℕ) : (eta n).IsSymm := isSymm_diagonal _

lemma eta_mul_eta (n : ℕ) : eta n * eta n = 1 := by
  rw [eta, diagonal_mul_diagonal]
  convert diagonal_one using 2
  funext i
  split <;> simp

lemma inv_eta (n : ℕ) : (eta n)⁻¹ = eta n :=
  inv_eq_left_inv (eta_mul_eta n)

lemma eta_apply (i j : Fin n) :
    eta n i j = if i = j then (if i = 0 then -1 else 1) else 0 := by
  simp only [eta, diagonal_apply, Fin.val_eq_zero_iff]

lemma eta_zero (n : ℕ) [NeZero n] : eta n 0 0 = -1 := by
  rw [eta_apply, ite_eq_left rfl, ite_eq_left rfl]

lemma eta_col_zero (n : ℕ) [NeZero n] : (eta n).col 0 = -Pi.single 0 1 := by
  funext i
  simp only [col_apply, eta_apply, Pi.neg_apply, Pi.single_apply]
  split <;> simp_all

lemma sliceMetric_eta (m : ℕ) : sliceMetric (eta (m+1)) = 1 := by
  ext i j
  simp only [sliceMetric_apply, eta_apply, Fin.succ_inj, ite_eq_right (Fin.succ_ne_zero _), one_apply]

lemma eta_mulVec_apply (v : V n) (i : Fin n) :
    (eta n *ᵥ v) i = if i = 0 then -v i else v i := by
  simp only [eta, mulVec_diagonal, Fin.val_eq_zero_iff]
  split <;> simp

lemma bil_eta_single_zero (v : V n) : bil (eta n) (Pi.single 0 1) v = -v 0 := by
  rw [bil_single_left, eta_mulVec_apply, ite_eq_left rfl]

lemma bil_eta (v w : V (m+1)) :
    bil (eta (m+1)) v w = -(v 0 * w 0) + sp v ⬝ᵥ sp w := by
  rw [bil, dotProduct, Fin.sum_univ_succ]
  simp only [eta_mulVec_apply, Fin.succ_ne_zero, ↓reduceIte, dotProduct, sp_apply, mul_neg]

lemma bil_eta_tx (t s : ℝ) (x y : V m) :
    bil (eta (m+1)) (tx t x) (tx s y) = -(t * s) + x ⬝ᵥ y := by
  rw [bil_eta, tx_zero, tx_zero, sp_tx, sp_tx]

lemma sliced_eta (n : ℕ) [NeZero n] : Sliced (eta n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    refine sliced_of_sliceMetric (isSymm_eta _) (by rw [sliceMetric_eta]; exact PosDef.one)
      (u := Pi.single 0 1) ?_
    rw [bil_single, eta_zero]
    exact neg_lt_zero.mpr one_pos

lemma lorentz_eta (n : ℕ) [NeZero n] : Lorentz (eta n) := (sliced_eta n).toLorentz

lemma sliceLapse_eta (n : ℕ) [NeZero n] : sliceLapse (eta n) = 1 := by
  rw [sliceLapse, inv_eta, eta_zero, neg_neg, Real.sqrt_one, _root_.inv_one]

lemma sliceNormal_eta (n : ℕ) [NeZero n] :
    sliceNormal (eta n) = Pi.single 0 1 := by
  rw [sliceNormal_eq, sliceLapse_eta, inv_eta, eta_col_zero, neg_one_smul, neg_neg]

lemma sliceFlow_eta (n : ℕ) [NeZero n] :
    sliceFlow (eta n) = Pi.single 0 1 := by
  rw [(sliced_eta n).sliceFlow_eq, sliceNormal_eta, sliceLapse_eta, one_smul]

lemma sliceShift_eta (m : ℕ) : sliceShift (eta (m+1)) = 0 := by
  funext i
  rw [sliceShift, sliceFlow_eta, Pi.neg_apply, sp_apply,
      Pi.single_eq_of_ne i.succ_ne_zero, neg_zero, Pi.zero_apply]

lemma eta_speed (h : bil (eta n) v v ≤ 0) : ‖v‖ ≤ |v 0| := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [bil_eta, neg_add_eq_sub, sub_nonpos, ← sq] at h
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (Fin.cases le_rfl fun i => ?_)
    rw [Real.norm_eq_abs, ← sq_le_sq, sq (v _)]
    exact (Finset.single_le_sum (f := fun i => sp v i * sp v i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans h

namespace Cone

lemma minkowski_g (n : ℕ) [NeZero n] : (minkowski n).g = eta n := rfl

lemma minkowski_time : (minkowski n).time v ↔ bil (eta n) v v < 0 ∧ 0 < v 0 := Iff.rfl

lemma minkowski_causal : (minkowski n).causal v ↔ bil (eta n) v v ≤ 0 ∧ 0 ≤ v 0 :=
  (sliced_eta n).causal_iff

lemma minkowski_speed (h : (minkowski n).causal v) : ‖v‖ ≤ v 0 :=
  (eta_speed h.1).trans (abs_of_nonneg (minkowski_causal.mp h).2).le

lemma good_minkowski (n : ℕ) [NeZero n] : (minkowski n).Good := (sliced_eta n).good

lemma minkowski_time_single_zero (n : ℕ) [NeZero n] :
    (minkowski n).time (Pi.single 0 1) := by
  rw [← sliceNormal_eta]
  exact (sliced_eta n).sliceNormal_time

end Cone

lemma eventually_eta_speed {r : ℝ} (hr : 1 < r) :
    ∀ᶠ g in 𝓝 (eta n), ∀ v, bil g v v ≤ 0 → ‖v‖ ≤ r * |v 0| := by
  have he : ∀ᶠ g in 𝓝 (eta n), ∀ v, bil g v v ≤ 0 → ‖v‖ = 1 → ‖v‖ < r * |v 0| := by
    apply eventually_forall_bil_unit (G := id) tendsto_id
    intro v hv hv'
    have ht : Tendsto Prod.snd (𝓝 (eta n) ×ˢ 𝓝 v) (𝓝 v) := tendsto_snd
    refine ht.norm.eventually_lt (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ht) 0).abs) ?_
    have h0 : 0 < |v 0| := (one_pos.trans_eq hv'.symm).trans_le (eta_speed hv)
    exact (eta_speed hv).trans_lt (lt_mul_of_one_lt_left h0 hr)
  refine he.mono fun g hg v hv => ?_
  obtain rfl | hn := eq_or_ne v 0
  · rw [norm_zero, Pi.zero_apply, abs_zero, mul_zero]
  obtain ⟨t, ht, he⟩ := exists_pos_smul_unit hn
  have h := hg _ (bil_smul_nonpos hv t) he
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht, mul_left_comm r,
      norm_smul_of_nonneg ht.le, mul_lt_mul_iff_right₀ ht] at h
  exact h.le

end Minkowski

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
