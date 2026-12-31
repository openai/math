module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRGrid

-- internal

/-!
# Domains with horizontal cone fields

We get Lipschitz geometry, also on slabs and slices, and a common
cone cover for all slices (in the unit tube). On a past half-slab or
full axis we can take past-reading cones for CK extension.

See also `Second.Aug.Barrier` on obtaining wave outflow.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false

open Set Filter Topology

variable {D : Set (X 4)} {δ ε : ℝ}

namespace HCones

lemma mono (h : HCones D δ) (hle : ε ≤ δ) : HCones D ε := by
  intro x
  obtain ⟨v, hv, h⟩ := h x
  exact ⟨v, hv, fun t => (h t).mono hle⟩

lemma at_event (h : HCones D δ) (x : X 4) :
    ∃ v : X 3, ‖v‖ ≤ 1 ∧ InwardAt D x (X.cons 0 v) δ := by
  obtain ⟨v, hv, h⟩ := h x.tail
  exact ⟨v, hv, by simpa only [X.cons_tail] using h (x 0)⟩

lemma common (h : HCones D δ) : CommonCones {D} δ := by
  intro x
  obtain ⟨v, hv, h⟩ := h.at_event x
  refine ⟨X.cons 0 v, by simpa [X.norm_cons] using hv, ?_⟩
  rintro _ rfl
  exact h

lemma lip (h : HCones D δ) (hd : 0 < δ) : LipDomain D :=
  h.common.lipDomain hd rfl

private lemma place (t : ℝ) : Continuous (X.cons (d := 3) t) :=
  X.continuous_cons.comp (continuous_const.prodMk continuous_id)

private lemma dist_place (t : ℝ) (x y : X 3) : dist (X.cons t x) (X.cons t y) = dist x y := by
  rw [dist_eq_norm, ← X.cons_sub, sub_self, X.norm_cons, norm_zero,
    max_eq_right (norm_nonneg _), dist_eq_norm]

private lemma place_add (t : ℝ) (x : X 3) (s : ℝ) (v : X 3) :
    X.cons t (x + s • v) = X.cons t x + s • X.cons 0 v := by
  rw [← X.cons_smul, mul_zero, ← X.cons_add, add_zero]

lemma common_slice (h : HCones D δ) :
    CommonCones (range (fun t => X.cons t ⁻¹' D)) δ := by
  intro x
  obtain ⟨v, hv, h⟩ := h x
  refine ⟨v, hv, ?_⟩
  rintro _ ⟨t, rfl⟩ y hy hyx w hw s hs
  apply preimage_interior_subset_interior_preimage (place t)
  rw [mem_preimage, place_add]
  exact h t _ ((place t).closure_preimage_subset D hy)
    (by rwa [dist_place]) _ (by rwa [dist_place]) s hs

lemma lip_slice (h : HCones D δ) (hd : 0 < δ) (t : ℝ) : LipDomain (X.cons t ⁻¹' D) :=
  h.common_slice.lipDomain hd (mem_range_self _)

private lemma shrink (x v : X 3) :
    Tendsto (fun s : ℝ => x + s • v) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun s : ℝ => x + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (by simpa only [zero_smul, add_zero] using hc.tendsto 0 :
    Tendsto (fun s : ℝ => x + s • v) _ _).mono_left nhdsWithin_le_nhds

lemma closure_slice (h : HCones D δ) (hd : 0 < δ) (t : ℝ) :
    closure (X.cons t ⁻¹' D) = X.cons t ⁻¹' closure D := by
  refine Subset.antisymm ((place t).closure_preimage_subset D) fun x hx => ?_
  obtain ⟨v, _, h⟩ := h x
  refine mem_closure_of_tendsto (shrink x v) ?_
  filter_upwards [((h t).inward hd).ray hx] with s hs
  rw [mem_preimage, place_add]
  exact interior_subset hs

lemma interior_slice (h : HCones D δ) (hd : 0 < δ) (t : ℝ) :
    interior (X.cons t ⁻¹' D) = X.cons t ⁻¹' interior D := by
  refine Subset.antisymm ?_ (preimage_interior_subset_interior_preimage (place t))
  intro x hx
  obtain ⟨v, _, h⟩ := h x
  by_contra he
  change X.cons t x ∉ interior D at he
  have hc : X.cons t x ∈ closure Dᶜ := by rwa [closure_compl]
  obtain ⟨s, hs, hr⟩ := (((shrink x (-v)).eventually (mem_interior_iff_mem_nhds.mp hx)).and
    (((h t).inward hd).compl.ray hc)).exists
  rw [place_add] at hs
  have e : X.cons 0 (-v) = -X.cons 0 v := by rw [← X.cons_neg, neg_zero]
  exact interior_subset hr (by rwa [e] at hs)

/-! ## Slabs -/

variable {I : Set ℝ}

private lemma ck_of_time (h : HCones D δ) (hd : 0 < δ) (hd' : δ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ δ) {S : Set ℝ}
    (ht : ∀ t : ℝ, ∃ u : ℝ, |u| ≤ δ/2 ∧ ∀ z : ℝ, |z-u| ≤ δ/4 →
      z ∈ S ∧ ∀ b ∈ closure I, |b-t| ≤ r → ∀ s ∈ Ioc 0 r, b + s*z ∈ interior I) :
    CKCones {x ∈ D | x 0 ∈ I} {w | w 0 ∈ S} r (δ/4) := by
  refine ⟨hr, by positivity, hr'.trans hd', by linarith only [hd'], fun x => ?_⟩
  obtain ⟨u, hu, hu'⟩ := ht (x 0)
  obtain ⟨v, hv, hv'⟩ := h.at_event x
  refine ⟨X.cons u v, ?_, fun w hw => ?_⟩
  · rw [X.norm_cons, Real.norm_eq_abs]
    exact max_le (hu.trans ((half_lt_self hd).le.trans hd')) hv
  have hw0 := (dist_le_pi_dist _ _ 0).trans hw
  rw [X.cons_zero, Real.dist_eq] at hw0
  obtain ⟨hwS, hw'⟩ := hu' _ hw0
  refine ⟨hwS, fun y hy hyx s hs => ?_⟩
  change y ∈ closure (D ∩ (fun x => x 0) ⁻¹' I) at hy
  change _ ∈ interior (D ∩ _)
  erw [interior_inter]
  constructor
  · refine hv' _ (closure_mono inter_subset_left hy) (hyx.trans hr') _ ?_ _
      ⟨hs.1, hs.2.trans hr'⟩
    refine (dist_triangle _ (X.cons u v) _).trans
      ((add_le_add hw (show _ ≤ δ/2 from ?_)).trans (by linarith only [hd]))
    rw [dist_eq_norm, ← X.cons_sub, sub_zero, sub_self, X.norm_cons]
    exact max_le hu (by rw [norm_zero]; positivity)
  · have hc : Continuous (fun x : X 4 => x 0) := continuous_apply _
    exact preimage_interior_subset_interior_preimage hc (hw' (y 0)
      (hc.closure_preimage_subset _ (closure_mono inter_subset_right hy))
      ((dist_le_pi_dist y x 0).trans hyx) s hs)

private lemma between (hI : I.OrdConnected) {a b t : ℝ}
    (ha : a ∈ closure I) (hb : b ∈ closure I) (h1 : a < t) (h2 : t < b) :
    t ∈ interior I := by
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.mp ha (Iio t) isOpen_Iio h1
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hb (Ioi t) isOpen_Ioi h2
  exact interior_maximal (Ioo_subset_Icc_self.trans (hI.out hx' hy')) isOpen_Ioo ⟨hx, hy⟩

/-- Slab CK extension geometry with fixed aperture independent of duration. -/
lemma ck_slab (h : HCones D δ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hI : I.OrdConnected) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    CKCones {x ∈ D | x 0 ∈ I} univ (min δ ((b-a)/8)) (δ/4) := by
  refine h.ck_of_time hd hd' (lt_min hd (div_pos (sub_pos.mpr hab) (by norm_num)))
    (min_le_left ..) (S := univ) (fun t => ?_)
  have hpos := half_pos hd
  have hm := min_le_right δ ((b-a)/8)
  rcases le_total t ((a+b)/2) with ht | ht
  · refine ⟨δ/2, (abs_of_pos hpos).le, fun z hz => ⟨trivial, fun y hy hy' s hs => ?_⟩⟩
    obtain ⟨h₁, h₂⟩ := abs_le.mp hz
    have hz' : 0 < z := by linarith only [h₁, hd]
    have hz'' : z ≤ 1 := by linarith only [h₂, hd']
    refine between hI hy (subset_closure hb)
      (lt_add_of_pos_right _ (mul_pos hs.1 hz')) ?_
    linarith only [ht, hab, (abs_le.mp (hy'.trans hm)).2, hs.2.trans hm,
      mul_le_mul_of_nonneg_left hz'' hs.1.le]
  · refine ⟨-(δ/2), by rw [abs_neg, abs_of_pos hpos],
      fun z hz => ⟨trivial, fun y hy hy' s hs => ?_⟩⟩
    obtain ⟨h₁, h₂⟩ := abs_le.mp hz
    have hz' : z < 0 := by linarith only [h₂, hd]
    have hz'' : -1 ≤ z := by linarith only [h₁, hd']
    refine between hI (subset_closure ha) hy ?_
      (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hs.1 hz'))
    linarith only [ht, hab, (abs_le.mp (hy'.trans hm)).1, hs.2.trans hm,
      mul_le_mul_of_nonneg_left hz'' hs.1.le]

/-- For all past-reading extensions. -/
lemma ck_lower (h : HCones D δ) (hd : 0 < δ) (hd' : δ ≤ 1) (hI : IsLowerSet I) :
    CKCones {x ∈ D | x 0 ∈ I} {w | w 0 < 0} δ (δ/4) := by
  refine h.ck_of_time hd hd' hd le_rfl (S := Iio 0) (fun t =>
    ⟨-(δ/2), by rw [abs_neg, abs_of_pos (half_pos hd)], fun z hz => ?_⟩)
  have hz' : z < 0 := by linarith only [(abs_le.mp hz).2, hd]
  refine ⟨hz', fun b hb _ s hs => ?_⟩
  have h' := add_lt_of_neg_right b (mul_neg_of_pos_of_neg hs.1 hz')
  obtain ⟨c, hc, hc'⟩ := mem_closure_iff.mp hb _ isOpen_Ioi h'
  exact interior_maximal (fun _ hy => hI (show _ < c from hy).le hc') isOpen_Iio hc

lemma ck_upper (h : HCones D δ) (hd : 0 < δ) (hd' : δ ≤ 1) (hI : IsUpperSet I) :
    CKCones {x ∈ D | x 0 ∈ I} {w | 0 < w 0} δ (δ/4) := by
  refine h.ck_of_time hd hd' hd le_rfl (S := Ioi 0) (fun t =>
    ⟨δ/2, (abs_of_pos (half_pos hd)).le, fun z hz => ?_⟩)
  have hz' : 0 < z := by linarith only [(abs_le.mp hz).1, hd]
  refine ⟨hz', fun b hb _ s hs => ?_⟩
  have h' := lt_add_of_pos_right b (mul_pos hs.1 hz')
  obtain ⟨c, hc, hc'⟩ := mem_closure_iff.mp hb _ isOpen_Iio h'
  exact interior_maximal (fun _ hy => hI (show c < _ from hy).le hc') isOpen_Ioi hc

lemma ck (h : HCones D δ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    CKCones D {w | w 0 < 0} δ (δ/4) := by
  simpa using h.ck_lower hd hd' isLowerSet_univ

lemma lip_slab (h : HCones D δ) (hd : 0 < δ) (hI : I.OrdConnected)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    LipDomain {x ∈ D | x 0 ∈ I} := /-impl-/
  ((h.mono (min_le_left δ 1)).ck_slab (lt_min hd one_pos)
    (min_le_right ..) hI ha hb hab).lipDomain

end HCones

/-! ## Geometry and fixed covers for slices -/

lemma norm_slice (hs : D ⊆ Cyl.tube 1) {t : ℝ} {x : X 3} (hx : X.cons t x ∈ D) :
    ‖x‖ ≤ 1 :=
  (norm_le_len _).trans (by simpa only [Cyl.tube, mem_ofPred, Cyl.rad, X.tail_cons] using hs hx)

lemma HCones.hGeom_slice (h : HCones D δ) (hd : 0 < δ) (hs : D ⊆ Cyl.tube 1) (t : ℝ) :
    HGeom (X.cons t ⁻¹' D) (max 1 δ⁻¹) :=
  h.common_slice.hGeom hd (mem_range_self _) (le_max_left ..) (le_max_right ..)
    (fun _ hx => (norm_slice hs hx).trans (le_max_left ..))

open Torus
open scoped Real

private def familyCover (S : Set (Set (X 3))) (δ : ℝ) : ConeCover 3 := /-impl-/
  grid S (δ/2)

private lemma familyCover_valid {S : Set (Set (X 3))} (h : CommonCones S δ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hs : ∀ s ∈ S, ∀ x ∈ s, ‖x‖ ≤ 1)
    {s} (hm : s ∈ S) :
    (familyCover S δ).Valid s := /-impl-/ by
  have hp : 1 ≤ π - δ := by linarith only [Real.two_le_pi, hd']
  exact grid_valid (h.cells (fun s h x hx => (hs s h x hx).trans hp) (half_lt_self hd))
    (half_pos hd) ((half_lt_self hd).le.trans hd') hm

/-- A fixed cone cover for all slices. -/
def sliceCover (D : Set (X 4)) (δ : ℝ) : ConeCover 3 :=
  familyCover (range fun t => X.cons t ⁻¹' D) δ

lemma HCones.sliceCover_valid (h : HCones D δ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hs : D ⊆ Cyl.tube 1) (t : ℝ) :
    (sliceCover D δ).Valid (X.cons t ⁻¹' D) :=
  familyCover_valid h.common_slice hd hd' (by
    rintro _ ⟨_, rfl⟩ _ hx
    exact norm_slice hs hx) (mem_range_self t)

lemma sliceCover_cost (k : ℕ) :
    ∃ C > (0:ℝ), ∀ (D : Set (X 4)) (δ : ℝ), 0 < δ → δ ≤ 1 →
      (sliceCover D δ).cost k ≤ C * δ⁻¹ ^ 5 := /-impl-/ by
  obtain ⟨C, hC, h⟩ := grid_cost 3 k
  refine ⟨C * 2^5, by positivity, fun D δ hd hd' => ?_⟩
  refine (h _ _ (half_pos hd) ((half_lt_self hd).le.trans hd')).trans ?_
  rw [inv_div, div_eq_mul_inv, mul_pow, ← mul_assoc]

private lemma all_times {P : Cur × ℝ → Prop} :
    (∀ᶠ i in comap Prod.fst curU, P i) ↔ Ev (∀ t, P (inferInstance, t)) := by
  rw [eventually_comap]
  exact ⟨fun h => h.mono (fun i hi t => hi (i, t) rfl),
    fun h => Eventually.mono h (by rintro i hi ⟨j, t⟩ rfl; exact hi t)⟩

/-- One fixed cover for every slice in a sequence with uniform cones. -/
lemma exists_uniform_cover {D : ℋ (Set (X 4))} (hd : 0 < δ)
    (hc : Ev (HCones D δ)) (hs : Ev (D ⊆ Cyl.tube 1)) :
    ∃ c : ConeCover 3, Ev (∀ t, c.Valid (X.cons t ⁻¹' D)) := by
  let K := {x : X 3 | ‖x‖ ≤ 1}
  have hk : IsCompact K := by simpa [Metric.closedBall, K] using isCompact_closedBall (0 : X 3) 1
  let l : Filter (Cur × ℝ) := comap Prod.fst curU
  let s := fun i : Cur × ℝ => X.cons i.2 ⁻¹' @D i.1
  have hb : ∀ᶠ i in l, s i ⊆ K :=
    all_times.mpr (hs.mono fun h _ _ hx => norm_slice h hx)
  have inward (x : X 3) : ∃ ε > 0, ∃ v ∈ K, ∀ᶠ i in l, InwardAt (s i) x v ε := by
    have e : Ev (∃ v ∈ K, ∀ t, InwardAt (X.cons t ⁻¹' D) x v δ) := by
      evt [hc]
      obtain ⟨v, hv, h⟩ := hc.common_slice x
      exact ⟨v, hv, fun _ => h _ (mem_range_self _)⟩
    obtain ⟨v, hv⟩ := Ev.exists_iff.mp e
    obtain ⟨w, hw, lim⟩ := hk.ultrafilter_le_nhds (curU.map @v)
      (le_principal_iff.mpr (Ev.and_iff.mp hv).1)
    have near : Ev (dist v w ≤ δ/2) :=
      lim (Metric.closedBall_mem_nhds _ (half_pos hd))
    refine ⟨δ/2, half_pos hd, w, hw, all_times.mpr ?_⟩
    evt [hv, near]
    intro t
    refine (hv.2 t).move ?_ ?_
    · rw [dist_self, add_zero]
      exact (half_lt_self hd).le
    · rw [dist_comm]
      exact (add_le_add le_rfl near).trans (add_halves δ).le
  obtain ⟨ε, hε, u, hu, hc⟩ := CommonCones.exists_near l s hk hb (fun x _ => inward x)
  let u' := {i ∈ u | s i ⊆ K}
  have hc' : CommonCones (s '' u') (min ε 1) :=
    (hc.subset (image_mono inter_subset_left)).mono (min_le_left ..)
  let c := familyCover (s '' u') (min ε 1)
  refine ⟨c, (all_times (P := fun i => c.Valid (s i))).mp
    ((Eventually.and (show ∀ᶠ i in l, i ∈ u from hu) hb).mono fun i hi =>
      familyCover_valid hc' (lt_min hε one_pos) (min_le_right ..) ?_
        (mem_image_of_mem s (show i ∈ u' from hi)))⟩
  rintro _ ⟨i, hi, rfl⟩ _ hx
  exact hi.2 hx

lemma closed_slab {I : Set ℝ} (hc : IsClosed D) (hI : IsClosed I) :
    IsClosed {x ∈ D | x 0 ∈ I} :=
  hc.inter (hI.preimage (continuous_apply _))

lemma compact_slab {I : Set ℝ} (hc : IsClosed D) (hs : D ⊆ Cyl.tube 1)
    (hI : IsCompact I) :
    IsCompact {x ∈ D | x 0 ∈ I} := by
  refine ((hI.prod (isCompact_closedBall (0 : X 3) 1)).image X.continuous_cons)
    |>.of_isClosed_subset (closed_slab hc hI.isClosed) (fun x hx => ?_)
  exact ⟨(x 0, x.tail), ⟨hx.2, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_len _).trans (hs hx.1)⟩, X.cons_tail _⟩

lemma compact_slice (hc : IsClosed D) (hs : D ⊆ Cyl.tube 1) (t : ℝ) :
    IsCompact (X.cons t ⁻¹' D) :=
  (isCompact_closedBall (0 : X 3) 1).of_isClosed_subset (hc.preimage (HCones.place t))
    (fun x hx => by rw [Metric.mem_closedBall, dist_zero_right]; exact norm_slice hs hx)

namespace Stage.Valid

variable {s : Stage} (h : s.Valid)
include h

lemma compact_slab {I : Set ℝ} (hI : IsCompact I) : IsCompact (s.slab I) :=
  Aug.compact_slab h.closed h.small hI

lemma compact_slice (t : ℝ) : IsCompact (s.slice t) :=
  Aug.compact_slice h.closed h.small t

lemma lip : LipDomain s.D := by
  obtain ⟨_, hd, h⟩ := h.cones
  exact h.lip hd

lemma lip_slab {I : Set ℝ} (hI : I.OrdConnected) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) : LipDomain (s.slab I) := by
  obtain ⟨_, hd, h⟩ := h.cones
  exact h.lip_slab hd hI ha hb hab

lemma lip_Icc {a b : ℝ} (hab : a < b) : LipDomain (s.slab (Icc a b)) :=
  h.lip_slab ordConnected_Icc (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

lemma lip_block : LipDomain (s.slab s.block) := h.lip_Icc h.pos

lemma lip_slice (t : ℝ) : LipDomain (s.slice t) := by
  obtain ⟨_, hd, h⟩ := h.cones
  exact h.lip_slice hd _

lemma interior_slice (t : ℝ) : interior (s.slice t) = X.cons t ⁻¹' interior s.D := by
  obtain ⟨_, hd, h⟩ := h.cones
  exact h.interior_slice hd _

lemma periodic_D : Cyl.Periodic (fun x => x ∈ s.D) s.L := by
  intro x
  rw [← X.cons_tail x, ← X.cons_add, add_zero]
  exact congrArg (fun d => x.tail ∈ d) (h.echo (x 0))

end Stage.Valid

/-! ## Rays and periodic copies -/

lemma HCones.closure_cell (h : HCones D δ) (hd : 0 < δ)
    (hc : IsClosed D) (hs : D ⊆ Cyl.tube 1) (t : ℝ) :
    closure (cell (X.cons t ⁻¹' D)) = orbit (X.cons t ⁻¹' D) := /-impl-/ by
  have hk := compact_slice hc hs t
  rw [cell, closure_orbit (hk.isBounded.subset interior_subset),
    (h.lip_slice hd _).closure_interior, hk.isClosed.closure_eq]

/-- A path through the periodic closed slices agrees, up to one fixed
period shift, with a path through the actual domain. Which shift can
be detected even from approximate location at a single time. -/
lemma path_copy (hc : IsClosed D) (hs : D ⊆ Cyl.tube 1)
    {I : Set ℝ} (hI : I.OrdConnected) {y : ℝ → X 3} (hy : ContinuousOn y I)
    (hm : ∀ t ∈ I, y t ∈ closure (cell (X.cons t ⁻¹' D)))
    {t : ℝ} (ht : t ∈ I) {k : Z 3} (hk : ‖y t + step k‖ ≤ π + 1/2) :
    ∀ r ∈ I, X.cons r (y r + step k) ∈ D := /-impl-/ by
  have claim (r) (hr : r ∈ I) (hn : ‖y r + step k‖ ≤ π + 1/2) :
      X.cons r (y r + step k) ∈ D := by
    obtain ⟨l, hl⟩ := closure_minimal (orbit_mono interior_subset)
      (isClosed_orbit (compact_slice hc hs r)) (hm r hr)
    have : k = l := by
      by_contra he
      have hlo := norm_step_ge (sub_ne_zero.mpr he)
      have hhi := (norm_sub_le _ _).trans (add_le_add hn (norm_slice hs hl))
      rw [add_sub_add_left_eq_sub, ← step_sub] at hhi
      linarith only [hlo.trans hhi, Real.two_le_pi]
    subst l
    exact hl
  intro r hr
  apply claim r hr
  by_contra! hn
  obtain ⟨a, ha, he⟩ := hI.isPreconnected.intermediate_value ht hr
    (hy.add continuousOn_const).norm ⟨hk, hn.le⟩
  change ‖y a + step k‖ = _ at he
  linarith only [norm_slice hs (claim a ha he.le), he, Real.two_le_pi]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
