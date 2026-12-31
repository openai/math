module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Linear algebra of the future cone

For a time-oriented Lorentzian metric `c : Cone n`, use the propositions
* `c.time v`: v is future timelike.
* `c.causal v`: v is future causal (includes zero).
* `c.temporal p`: p is a covector strictly positive on nonzero future causal vectors.
* `c.mono p`: p is nonnegative on the future cone.

Here we give their basic algebraic theory, including convexity (with strictness),
self-duality and functoriality. Most of it lives on `h : c.Good`.
In particular
* `h.causal_iff hu` for a future timelike anchor u;
* `h.causal_iff_forall_time` to test against all future timelike vectors;
* `h.temporal_iff`: the negative dual vector is future timelike;
* `h.mono_iff`: the negative dual vector is future causal.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Filter Set Matrix
open scoped Topology

variable {m n : ℕ} {c d : Cone n} {u v w p q : V n} {r : ℝ}

namespace Cone

protected lemma eq (hg : c.g = d.g) (ht : ∀ v, c.time v ↔ d.time v) : c = d :=
  Cone.ext hg (funext fun v => propext (ht v))

lemma causal_zero (c : Cone n) : c.causal 0 :=
  ⟨(bil_zero_left ..).le, fun _ _ => (bil_zero_right ..).le⟩

lemma causal.smul (hv : c.causal v) (hr : 0 ≤ r) : c.causal (r • v) := by
  refine ⟨bil_smul_nonpos hv.1 _, fun u hu => ?_⟩
  rw [bil_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos hr (hv.2 u hu)

lemma causal_smul_iff (c : Cone n) (hr : 0 < r) : c.causal (r • v) ↔ c.causal v :=
  ⟨fun hv => inv_smul_smul₀ hr.ne' v ▸ hv.smul (inv_nonneg.mpr hr.le),
   fun hv => hv.smul hr.le⟩

lemma temporal.mono (hp : c.temporal p) : c.mono p := by
  intro v hv
  obtain rfl | hv0 := eq_or_ne v 0
  · exact (dotProduct_zero ..).ge
  exact (hp v hv hv0).le

lemma mono_zero (c : Cone n) : c.mono 0 := fun _ _ => (zero_dotProduct ..).ge

lemma mono.add (hp : c.mono p) (hq : c.mono q) : c.mono (p + q) := by
  intro v hv
  rw [add_dotProduct]
  exact add_nonneg (hp v hv) (hq v hv)

lemma temporal.add_mono (hp : c.temporal p) (hq : c.mono q) : c.temporal (p + q) := by
  intro v hv hv0
  rw [add_dotProduct]
  exact add_pos_of_pos_of_nonneg (hp v hv hv0) (hq v hv)

lemma mono.add_temporal (hp : c.mono p) (hq : c.temporal q) : c.temporal (p + q) :=
  add_comm q p ▸ hq.add_mono hp

lemma temporal.add (hp : c.temporal p) (hq : c.temporal q) : c.temporal (p + q) :=
  hp.add_mono hq.mono

lemma mono.smul (hp : c.mono p) (hr : 0 ≤ r) : c.mono (r • p) := by
  intro v hv
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_nonneg hr (hp v hv)

lemma temporal.smul (hp : c.temporal p) (hr : 0 < r) : c.temporal (r • p) := by
  intro v hv hv0
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_pos hr (hp v hv hv0)

lemma mono_smul_iff (c : Cone n) (hr : 0 < r) : c.mono (r • p) ↔ c.mono p :=
  ⟨fun hp => inv_smul_smul₀ hr.ne' p ▸ hp.smul (inv_nonneg.mpr hr.le),
   fun hp => hp.smul hr.le⟩

lemma temporal_smul_iff (c : Cone n) (hr : 0 < r) : c.temporal (r • p) ↔ c.temporal p :=
  ⟨fun hp => inv_smul_smul₀ hr.ne' p ▸ hp.smul (inv_pos.mpr hr),
   fun hp => hp.smul hr⟩

namespace Good
open Extensions

variable (h : c.Good)
include h

/-! ### Orientation -/

lemma bil_time (hu : c.time u) (hv : c.time v) : bil c.g u v < 0 :=
  ((h.time_iff hu).mp hv).2

lemma neg (hv : c.time v) : bil c.g v v < 0 :=
  h.bil_time hv hv

lemma ne_zero (hv : c.time v) : v ≠ 0 :=
  ne_zero_of_bil_neg (h.neg hv)

lemma not_time_zero : ¬ c.time 0 :=
  fun hz => h.ne_zero hz rfl

lemma causal_of_time (hv : c.time v) : c.causal v :=
  ⟨(h.neg hv).le, fun _ hu => (h.bil_time hu hv).le⟩

lemma causal_iff (hu : c.time u) :
    c.causal v ↔ bil c.g v v ≤ 0 ∧ bil c.g u v ≤ 0 :=
  ⟨fun hv => ⟨hv.1, hv.2 u hu⟩,
   fun ⟨hv, huv⟩ => ⟨hv, fun _ hw =>
    h.aligned (h.neg hu) (h.neg hw).le hv (h.bil_time hu hw).le huv⟩⟩

lemma bil_time_causal (hu : c.time u) (hv : c.causal v) (hv0 : v ≠ 0) :
    bil c.g u v < 0 :=
  lt_of_le_of_ne (hv.2 u hu) (h.bil_ne (h.neg hu) hv.1 hv0)

lemma bil_causal_time (hv : c.causal v) (hu : c.time u) (hv0 : v ≠ 0) :
    bil c.g v u < 0 :=
  h.bil_comm u v ▸ h.bil_time_causal hu hv hv0

lemma time_of_causal (hv : c.causal v) (hv' : bil c.g v v < 0) : c.time v := by
  obtain ⟨u, hu⟩ := h.exists_time
  exact (h.time_iff hu).mpr ⟨hv', h.bil_time_causal hu hv (ne_zero_of_bil_neg hv')⟩

lemma time_iff_causal :
    c.time v ↔ c.causal v ∧ bil c.g v v < 0 :=
  ⟨fun hv => ⟨h.causal_of_time hv, h.neg hv⟩, fun hv => h.time_of_causal hv.1 hv.2⟩

lemma bil_zero (hv : c.causal v) (hnt : ¬ c.time v) : bil c.g v v = 0 :=
  le_antisymm hv.1 (le_of_not_gt (mt (h.time_of_causal hv) hnt))

lemma bil_causal (hv : c.causal v) (hw : c.causal w) : bil c.g v w ≤ 0 := by
  obtain ⟨u, hu⟩ := h.exists_time
  exact h.aligned (h.neg hu) hv.1 hw.1 (hv.2 u hu) (hw.2 u hu)

lemma causal_or_neg (hv : bil c.g v v ≤ 0) : c.causal v ∨ c.causal (-v) := by
  obtain ⟨u, hu⟩ := h.exists_time
  rw [h.causal_iff hu, h.causal_iff hu, bil_neg_neg, bil_neg_right]
  exact (le_total ..).imp (fun h => ⟨hv, h⟩) (fun h => ⟨hv, neg_nonpos.mpr h⟩)

lemma time_or_neg (hv : bil c.g v v < 0) : c.time v ∨ c.time (-v) :=
  (h.causal_or_neg hv.le).imp (fun hc => h.time_of_causal hc hv)
    (fun hc => h.time_of_causal hc (by rwa [bil_neg_neg]))

lemma eq_zero (hv : c.causal v) (hn : c.causal (-v)) : v = 0 := by
  obtain ⟨u, hu⟩ := h.exists_time
  have he := hn.2 u hu
  rw [bil_neg_right, neg_nonpos] at he
  exact by_contra fun hv0 => (h.bil_time_causal hu hv hv0).not_ge he

lemma not_time_neg (hv : c.causal v) : ¬ c.time (-v) := by
  intro ht
  apply h.ne_zero ht
  rw [h.eq_zero hv (h.causal_of_time ht), neg_zero]

lemma not_causal_neg (hv : c.time v) : ¬ c.causal (-v) :=
  fun hn => h.ne_zero hv (h.eq_zero (h.causal_of_time hv) hn)

lemma causal_of_bil_neg (hv : c.causal v) (hw : bil c.g w w ≤ 0)
    (hvw : bil c.g v w < 0) : c.causal w :=
  (h.causal_or_neg hw).resolve_right fun hn => by
    have he := h.bil_causal hv hn
    rw [bil_neg_right] at he
    exact hvw.not_ge (neg_nonpos.mp he)

lemma time_iff_of_causal (hu : c.causal u) (hu0 : u ≠ 0) :
    c.time v ↔ bil c.g v v < 0 ∧ bil c.g u v < 0 :=
  ⟨fun hv => ⟨h.neg hv, h.bil_causal_time hu hv hu0⟩,
   fun ⟨hv, huv⟩ => h.time_of_causal (h.causal_of_bil_neg hu hv.le huv) hv⟩

lemma eq_of_causal (hd : d.Good) (hg : c.g = d.g)
    (hu : c.causal u) (hu' : d.causal u) (hu0 : u ≠ 0) : c = d := by
  refine Cone.eq hg fun _ => ?_
  rw [h.time_iff_of_causal hu hu0, hd.time_iff_of_causal hu' hu0, hg]

lemma eq_of_time (hd : d.Good) (hg : c.g = d.g)
    (hu : c.time u) (hu' : d.time u) : c = d :=
  h.eq_of_causal hd hg (h.causal_of_time hu) (hd.causal_of_time hu') (h.ne_zero hu)

/-! ### Convexity -/

lemma time_smul (hr : 0 < r) (hv : c.time v) : c.time (r • v) :=
  h.time_of_causal ((h.causal_of_time hv).smul hr.le) (bil_smul_neg (h.neg hv) hr.ne')

lemma time_smul_iff (hr : 0 < r) : c.time (r • v) ↔ c.time v :=
  ⟨fun hv => inv_smul_smul₀ hr.ne' v ▸ h.time_smul (inv_pos.mpr hr) hv,
   h.time_smul hr⟩

lemma time_timeUnit (hv : c.time v) : c.time (timeUnit c.g v) :=
  h.time_smul (inv_pos.mpr (Real.sqrt_pos_of_pos (neg_pos.mpr (h.neg hv)))) hv

lemma exists_time_unit : ∃ v, c.time v ∧ bil c.g v v = -1 := by
  obtain ⟨u, hu⟩ := h.exists_time
  exact ⟨timeUnit c.g u, h.time_timeUnit hu, bil_timeUnit (h.neg hu)⟩

lemma causal_add (hv : c.causal v) (hw : c.causal w) : c.causal (v + w) := by
  constructor
  · rw [bil_add_self h.isSymm]
    exact add_nonpos (add_nonpos hv.1
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (h.bil_causal hv hw))) hw.1
  · intro u hu
    rw [bil_add_right]
    exact add_nonpos (hv.2 u hu) (hw.2 u hu)

lemma time_add_causal (hv : c.time v) (hw : c.causal w) : c.time (v + w) := by
  refine h.time_of_causal (h.causal_add (h.causal_of_time hv) hw) ?_
  rw [bil_add_self h.isSymm]
  exact add_neg_of_neg_of_nonpos (add_neg_of_neg_of_nonpos (h.neg hv)
    (mul_nonpos_of_nonneg_of_nonpos zero_le_two (hw.2 v hv))) hw.1

lemma causal_add_time (hv : c.causal v) (hw : c.time w) : c.time (v + w) :=
  add_comm w v ▸ h.time_add_causal hw hv

lemma time_add (hv : c.time v) (hw : c.time w) : c.time (v + w) :=
  h.time_add_causal hv (h.causal_of_time hw)

lemma causal_sum {ι : Type*} {s : Finset ι} {v : ι → V n}
    (hv : ∀ i ∈ s, c.causal (v i)) : c.causal (∑ i ∈ s, v i) :=
  Finset.sum_induction _ _ (fun _ _ => h.causal_add) c.causal_zero hv

lemma time_sum {ι : Type*} {s : Finset ι} {v : ι → V n}
    (hv : ∀ i ∈ s, c.causal (v i)) (ht : ∃ i ∈ s, c.time (v i)) :
    c.time (∑ i ∈ s, v i) := by
  classical
  obtain ⟨i, hi, hit⟩ := ht
  rw [← s.add_sum_erase v hi]
  exact h.time_add_causal hit (h.causal_sum fun j hj => hv j (Finset.mem_of_mem_erase hj))

lemma convex_causal : Convex ℝ {v | c.causal v} :=
  fun _ hv _ hw _ _ ha hb _ => h.causal_add (causal.smul hv ha) (causal.smul hw hb)

lemma convex_time : Convex ℝ {v | c.time v} :=
  convex_iff_forall_pos.mpr fun _ hv _ hw _ _ ha hb _ =>
    h.time_add (h.time_smul ha hv) (h.time_smul hb hw)

lemma nonneg_of_causal_smul (hv : c.causal v) (hv0 : v ≠ 0)
    (hw : c.causal (r • v)) : 0 ≤ r := by
  obtain ⟨u, hu⟩ := h.exists_time
  have he := hw.2 u hu
  rw [bil_smul_right] at he
  exact le_of_not_gt fun hr =>
    (mul_pos_of_neg_of_neg hr (h.bil_time_causal hu hv hv0)).not_ge he

lemma eq_smul (hv : c.causal v) (hv0 : v ≠ 0) (hw : c.causal w)
    (he : bil c.g v w = 0) : ∃ r : ℝ, 0 ≤ r ∧ w = r • v := by
  obtain ⟨r, rfl⟩ := h.collinear hv.1 hv0 hw.1 he
  exact ⟨r, h.nonneg_of_causal_smul hv hv0 hw, rfl⟩

lemma eq_smul_pos (hv : c.causal v) (hv0 : v ≠ 0) (hw : c.causal w) (hw0 : w ≠ 0)
    (he : bil c.g v w = 0) : ∃ r : ℝ, 0 < r ∧ w = r • v := by
  obtain ⟨r, hr, rfl⟩ := h.eq_smul hv hv0 hw he
  exact ⟨r, lt_of_le_of_ne hr (by rintro rfl; exact hw0 (zero_smul ..)), rfl⟩

lemma sameRay (hv : c.causal v) (hw : c.causal w) (he : bil c.g v w = 0) :
    SameRay ℝ v w := by
  obtain rfl | hv0 := eq_or_ne v 0
  · exact SameRay.zero_left _
  obtain ⟨r, hr, rfl⟩ := h.eq_smul hv hv0 hw he
  exact SameRay.sameRay_nonneg_smul_right _ hr

lemma time_add_of_bil_neg (hv : c.causal v) (hw : c.causal w) (he : bil c.g v w < 0) :
    c.time (v + w) := by
  refine h.time_of_causal (h.causal_add hv hw) ?_
  rw [bil_add_self h.isSymm]
  exact add_neg_of_neg_of_nonpos (add_neg_of_nonpos_of_neg hv.1
    (mul_neg_of_pos_of_neg zero_lt_two he)) hw.1

lemma bil_zero_of_not_time_add (hv : c.causal v) (hw : c.causal w) (he : ¬ c.time (v + w)) :
    bil c.g v w = 0 :=
  le_antisymm (h.bil_causal hv hw) (le_of_not_gt (mt (h.time_add_of_bil_neg hv hw) he))

lemma sameRay_of_not_time_add (hv : c.causal v) (hw : c.causal w) (he : ¬ c.time (v + w)) :
    SameRay ℝ v w :=
  h.sameRay hv hw (h.bil_zero_of_not_time_add hv hw he)

lemma bil_neg_of_not_sameRay (hv : c.causal v) (hw : c.causal w)
    (hvw : ¬ SameRay ℝ v w) : bil c.g v w < 0 :=
  lt_of_le_of_ne (h.bil_causal hv hw) (mt (h.sameRay hv hw) hvw)

lemma sqrt_mul_le (hv : c.causal v) (hw : c.causal w) :
    √(-bil c.g v v) * √(-bil c.g w w) ≤ -bil c.g v w := by
  rw [← Real.sqrt_mul (neg_nonneg.mpr hv.1), neg_mul_neg, Real.sqrt_le_iff, neg_sq]
  exact ⟨neg_nonneg.mpr (h.bil_causal hv hw), h.cauchy hv.1 w⟩

lemma sqrt_add (hv : c.causal v) (hw : c.causal w) :
    √(-bil c.g v v) + √(-bil c.g w w) ≤ √(-bil c.g (v + w) (v + w)) := by
  apply Real.le_sqrt_of_sq_le
  rw [add_sq, Real.sq_sqrt (neg_nonneg.mpr hv.1), Real.sq_sqrt (neg_nonneg.mpr hw.1),
      mul_assoc, bil_add_self h.isSymm, neg_add, neg_add, ← mul_neg]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.sqrt_mul_le hv hw) zero_le_two)) le_rfl

lemma sqrt_le_of_unit (hu : c.time u) (hu' : bil c.g u u = -1) (hv : c.causal v) :
    √(-bil c.g v v) ≤ -bil c.g u v := by
  simpa only [hu', neg_neg, Real.sqrt_one, one_mul] using
    h.sqrt_mul_le (h.causal_of_time hu) hv

lemma sqrt_lt_of_unit (hu : c.time u) (hu' : bil c.g u u = -1) (hv : c.causal v)
    (hne : ¬ ∃ r : ℝ, v = r • u) :
    √(-bil c.g v v) < -bil c.g u v := by
  rw [Real.sqrt_lt (neg_nonneg.mpr hv.1) (neg_nonneg.mpr (hv.2 u hu)), neg_sq]
  simpa only [hu', neg_one_mul] using h.cauchy_lt (h.neg hu) hne

/-! ### Self-duality -/

lemma isOpen_time : IsOpen {v | c.time v} := by
  obtain ⟨u, hu⟩ := h.exists_time
  rw [show {v | c.time v} = {v | bil c.g v v < 0} ∩ {v | bil c.g u v < 0} from
    Set.ext fun _ => h.time_iff hu]
  exact (isOpen_lt (continuous_const.bil continuous_id' continuous_id') continuous_const).inter
    (isOpen_lt (continuous_const.bil continuous_const continuous_id') continuous_const)

lemma exists_time_perp (hv : 0 < bil c.g v v) : ∃ w, c.time w ∧ bil c.g w v = 0 := by
  obtain ⟨w, hw, he⟩ := h.exists_perp_neg hv
  rw [h.bil_comm] at he
  rcases h.time_or_neg hw with hw' | hw'
  · exact ⟨_, hw', he⟩
  · exact ⟨_, hw', by rw [bil_neg_left, he, neg_zero]⟩

lemma causal_iff_forall_time : c.causal v ↔ ∀ u, c.time u → bil c.g u v ≤ 0 := by
  refine ⟨And.right, fun hall => ⟨le_of_not_gt fun hv => ?_, hall⟩⟩
  obtain ⟨w, hw, he⟩ := h.exists_time_perp hv
  have ht : Tendsto (fun r : ℝ => w + r • v) (𝓝[>] 0) (𝓝 w) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have ht := (tendsto_const_nhds (x := w)).add (hid.smul (tendsto_const_nhds (x := v)))
    rwa [zero_smul, add_zero] at ht
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, c.time (w + r • v) := ht.eventually (h.isOpen_time.mem_nhds hw)
  obtain ⟨r, hrw, hr⟩ := (ev.and self_mem_nhdsWithin).exists
  have hh := hall _ hrw
  rw [bil_add_left, he, zero_add, bil_smul_left] at hh
  exact (mul_pos hr hv).not_ge hh

lemma causal_iff_forall_causal : c.causal v ↔ ∀ u, c.causal u → bil c.g u v ≤ 0 :=
  ⟨fun hv _ hu => h.bil_causal hu hv,
   fun hall => h.causal_iff_forall_time.mpr fun _ hu => hall _ (h.causal_of_time hu)⟩

lemma time_iff_forall_causal :
    c.time v ↔ ∀ u, c.causal u → u ≠ 0 → bil c.g u v < 0 := by
  refine ⟨fun hv _ hu => h.bil_causal_time hu hv, fun hall => ?_⟩
  have ht {u} (hu : c.time u) := hall u (h.causal_of_time hu) (h.ne_zero hu)
  have hv := h.causal_iff_forall_time.mpr fun _ hu => (ht hu).le
  refine h.time_of_causal hv (hall _ hv ?_)
  rintro rfl
  obtain ⟨u, hu⟩ := h.exists_time
  exact (ht hu).ne (bil_zero_right ..)

lemma mono_iff : c.mono p ↔ c.causal (-(c.g⁻¹ *ᵥ p)) := by
  rw [h.causal_iff_forall_causal]
  simp only [mono, bil_neg_right, h.bil_raise_right, neg_nonpos]

lemma mono_iff_forall_time : c.mono p ↔ ∀ v, c.time v → 0 ≤ p ⬝ᵥ v := by
  rw [h.mono_iff, h.causal_iff_forall_time]
  simp only [bil_neg_right, h.bil_raise_right, neg_nonpos]

lemma temporal_iff : c.temporal p ↔ c.time (-(c.g⁻¹ *ᵥ p)) := by
  rw [h.time_iff_forall_causal]
  simp only [temporal, bil_neg_right, h.bil_raise_right, neg_lt_zero]

lemma mono_neg_iff : c.mono (-p) ↔ c.causal (c.g⁻¹ *ᵥ p) := by
  rw [h.mono_iff, mulVec_neg, neg_neg]

lemma temporal_neg_iff : c.temporal (-p) ↔ c.time (c.g⁻¹ *ᵥ p) := by
  rw [h.temporal_iff, mulVec_neg, neg_neg]

lemma mono_lower : c.mono (-(c.g *ᵥ v)) ↔ c.causal v := by
  rw [h.mono_neg_iff, inv_mulVec_mulVec₀ h.det_ne]

lemma temporal_lower : c.temporal (-(c.g *ᵥ v)) ↔ c.time v := by
  rw [h.temporal_neg_iff, inv_mulVec_mulVec₀ h.det_ne]

lemma mono_iff_bil (hu : c.time u) :
    c.mono p ↔ bil c.g⁻¹ p p ≤ 0 ∧ 0 ≤ p ⬝ᵥ u := by
  rw [h.mono_iff, h.causal_iff hu, bil_neg_neg, h.bil_raise, bil_neg_right, h.bil_raise_right,
      neg_nonpos]

lemma temporal_iff_bil (hu : c.time u) :
    c.temporal p ↔ bil c.g⁻¹ p p < 0 ∧ 0 < p ⬝ᵥ u := by
  rw [h.temporal_iff, h.time_iff hu, bil_neg_neg, h.bil_raise, bil_neg_right, h.bil_raise_right,
      neg_lt_zero]

lemma temporal_bil_neg (hp : c.temporal p) : bil c.g⁻¹ p p < 0 := by
  obtain ⟨_, hu⟩ := h.exists_time
  exact ((h.temporal_iff_bil hu).mp hp).1

lemma temporal_ne_zero (hp : c.temporal p) : p ≠ 0 :=
  ne_zero_of_bil_neg (h.temporal_bil_neg hp)

lemma mono_bil_nonpos (hp : c.mono p) : bil c.g⁻¹ p p ≤ 0 := by
  obtain ⟨_, hu⟩ := h.exists_time
  exact ((h.mono_iff_bil hu).mp hp).1

lemma exists_temporal : ∃ p, c.temporal p := by
  obtain ⟨u, hu⟩ := h.exists_time
  exact ⟨_, h.temporal_lower.mpr hu⟩

lemma causal_iff_forall_temporal :
    c.causal v ↔ ∀ p, c.temporal p → 0 ≤ p ⬝ᵥ v := by
  refine ⟨fun hv _ hp => hp.mono _ hv, fun hall => h.causal_iff_forall_time.mpr fun u hu => ?_⟩
  have ht := hall _ (h.temporal_lower.mpr hu)
  rwa [neg_dotProduct, ← bil_eq_dot h.isSymm, neg_nonneg] at ht

lemma causal_iff_temporal (hp : c.temporal p) :
    c.causal v ↔ bil c.g v v ≤ 0 ∧ 0 ≤ p ⬝ᵥ v := by
  rw [h.causal_iff (h.temporal_iff.mp hp), bil_neg_left, h.bil_raise_left, neg_nonpos]

lemma time_iff_temporal (hp : c.temporal p) :
    c.time v ↔ bil c.g v v < 0 ∧ 0 < p ⬝ᵥ v := by
  rw [h.time_iff (h.temporal_iff.mp hp), bil_neg_left, h.bil_raise_left, neg_lt_zero]

lemma temporal_spacelikeKer (hp : c.temporal p) : SpacelikeKer c.g p :=
  h.spacelikeKer_iff.mpr (h.temporal_bil_neg hp)

lemma temporal_dot_pos (hp : c.temporal p) (hv : c.time v) : 0 < p ⬝ᵥ v :=
  hp _ (h.causal_of_time hv) (h.ne_zero hv)

lemma raise_ne_zero (hp : p ≠ 0) : c.g⁻¹ *ᵥ p ≠ 0 :=
  mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr h.inv.det_ne) hp

lemma mono_dot_pos (hp : c.mono p) (hp0 : p ≠ 0) (hv : c.time v) : 0 < p ⬝ᵥ v := by
  have ht := h.bil_time_causal hv (h.mono_iff.mp hp) (neg_ne_zero.mpr (h.raise_ne_zero hp0))
  rwa [bil_neg_right, h.bil_raise_right, neg_lt_zero] at ht

lemma time_iff_forall_mono :
    c.time v ↔ ∀ p, c.mono p → p ≠ 0 → 0 < p ⬝ᵥ v := by
  refine ⟨fun hv _ hp hp0 => h.mono_dot_pos hp hp0 hv,
          fun hall => h.time_iff_forall_causal.mpr fun u hu hu0 => ?_⟩
  have hu' := mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr h.det_ne) hu0
  have ht := hall _ (h.mono_lower.mpr hu) (neg_ne_zero.mpr hu')
  rwa [neg_dotProduct, ← bil_eq_dot h.isSymm, neg_pos] at ht

lemma eq_smul_lower (hv : c.causal v) (hv0 : v ≠ 0) (hp : c.mono (-p)) (hp0 : p ≠ 0)
    (he : p ⬝ᵥ v = 0) : ∃ r : ℝ, 0 < r ∧ p = r • (c.g *ᵥ v) := by
  obtain ⟨r, hr, he⟩ := h.eq_smul_pos hv hv0 (h.mono_neg_iff.mp hp) (h.raise_ne_zero hp0)
    (by rwa [h.bil_raise_right])
  exact ⟨r, hr, by rw [← mulVec_smul, ← he, mulVec_inv_mulVec₀ h.det_ne]⟩

lemma exists_time_dot_one (hp : c.temporal p) : ∃ v, c.time v ∧ p ⬝ᵥ v = 1 := by
  obtain ⟨u, hu⟩ := h.exists_time
  have hpu := h.temporal_dot_pos hp hu
  refine ⟨_, h.time_smul (inv_pos.mpr hpu) hu, ?_⟩
  rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hpu.ne']

lemma mono_or_neg (hp : bil c.g⁻¹ p p ≤ 0) : c.mono p ∨ c.mono (-p) := by
  rw [h.mono_iff, h.mono_neg_iff, or_comm]
  exact h.causal_or_neg (by rwa [h.bil_raise])

lemma temporal_or_neg (hp : bil c.g⁻¹ p p < 0) : c.temporal p ∨ c.temporal (-p) := by
  rw [h.temporal_iff, h.temporal_neg_iff, or_comm]
  exact h.time_or_neg (by rwa [h.bil_raise])

lemma mono_bil (hp : c.mono p) (hq : c.mono q) : bil c.g⁻¹ p q ≤ 0 := by
  have ht := hp _ (h.mono_iff.mp hq)
  rwa [dotProduct_neg, neg_nonneg] at ht

lemma temporal_bil (hp : c.temporal p) (hq : c.temporal q) : bil c.g⁻¹ p q < 0 := by
  have ht := h.temporal_dot_pos hp (h.temporal_iff.mp hq)
  rwa [dotProduct_neg, neg_pos] at ht

end Good

/-! ### Specifying the orientation -/

variable {g : Mat n n}

lemma ofTime_g (g : Mat n n) (u : V n) : (ofTime g u).g = g := rfl

lemma ofTime_time (g : Mat n n) (u v : V n) :
    (ofTime g u).time v ↔ bil g v v < 0 ∧ bil g u v < 0 := Iff.rfl

lemma ofTime_self (hu : bil g u u < 0) : (ofTime g u).time u := ⟨hu, hu⟩

lemma Good.ofTime_eq (h : c.Good) (hu : c.time u) : ofTime c.g u = c :=
  Cone.eq rfl fun _ => (h.time_iff hu).symm

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lorentz.good_ofTime (h : Lorentz g) (hu : bil g u u < 0) :
    (ofTime g u).Good := by
  have step {u v w : V n} (hu : bil g u u < 0) (hv : bil g v v < 0) (hw : bil g w w < 0)
      (huv : bil g u v < 0) (huw : bil g u w < 0) : bil g v w < 0 :=
    lt_of_le_of_ne (h.aligned hu hv.le hw.le huv.le huw.le)
      (h.bil_ne hv hw.le (ne_zero_of_bil_neg hw))
  refine ⟨h, ⟨u, ofTime_self hu⟩, ?_⟩
  simp only [ofTime_time, ofTime_g]
  rintro v w ⟨hv, huv⟩
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, step hu hv hw huv huw⟩,
    fun ⟨hw, hvw⟩ => ⟨hw, step hv hu hw (h.bil_comm u v ▸ huv) hvw⟩⟩

lemma ofTime_causal (h : Lorentz g) (hu : bil g u u < 0) :
    (ofTime g u).causal v ↔ bil g v v ≤ 0 ∧ bil g u v ≤ 0 :=
  (h.good_ofTime hu).causal_iff (ofTime_self hu)

lemma ofTemporal_g (g : Mat n n) (p : V n) : (ofTemporal g p).g = g := rfl

lemma ofTemporal_time (g : Mat n n) (p v : V n) :
    (ofTemporal g p).time v ↔ bil g v v < 0 ∧ 0 < p ⬝ᵥ v := Iff.rfl

lemma ofTemporal_eq_ofTime (h : Lorentz g) (p : V n) :
    ofTemporal g p = ofTime g (-(g⁻¹ *ᵥ p)) := by
  refine Cone.eq rfl fun v => ?_
  rw [ofTemporal_time, ofTime_time, bil_neg_left, h.bil_raise_left, neg_lt_zero]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lorentz.good_ofTemporal (h : Lorentz g) (hp : bil g⁻¹ p p < 0) :
    (ofTemporal g p).Good := by
  rw [ofTemporal_eq_ofTime h]
  exact h.good_ofTime (by rwa [bil_neg_neg, h.bil_raise])

lemma ofTemporal_self (h : Lorentz g) (hp : bil g⁻¹ p p < 0) :
    (ofTemporal g p).temporal p := by
  rw [(h.good_ofTemporal hp).temporal_iff, ofTemporal_g, ofTemporal_eq_ofTime h]
  exact ofTime_self (by rwa [bil_neg_neg, h.bil_raise])

lemma ofTemporal_causal (h : Lorentz g) (hp : bil g⁻¹ p p < 0) :
    (ofTemporal g p).causal v ↔ bil g v v ≤ 0 ∧ 0 ≤ p ⬝ᵥ v :=
  (h.good_ofTemporal hp).causal_iff_temporal (ofTemporal_self h hp)

lemma Good.ofTemporal_eq (h : c.Good) (hp : c.temporal p) : ofTemporal c.g p = c :=
  Cone.eq rfl fun _ => (h.time_iff_temporal hp).symm

/-! ### Reversing time -/

lemma reverse_g (c : Cone n) : c.reverse.g = c.g := rfl

lemma reverse_time (c : Cone n) (v : V n) : c.reverse.time v ↔ c.time (-v) := Iff.rfl

lemma reverse_reverse (c : Cone n) : c.reverse.reverse = c := by
  refine Cone.eq rfl fun _ => ?_
  rw [reverse_time, reverse_time, neg_neg]

lemma reverse_causal (c : Cone n) (v : V n) :
    c.reverse.causal v ↔ c.causal (-v) := by
  rw [causal, causal, reverse_g, bil_neg_neg]
  refine and_congr_right fun _ => ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · rw [bil_neg_right, ← bil_neg_left]
    exact h _ (by rwa [reverse_time, neg_neg])
  · rw [← bil_neg_neg]
    exact h _ hu

lemma reverse_mono (c : Cone n) (p : V n) : c.reverse.mono p ↔ c.mono (-p) := by
  refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · rw [neg_dotProduct, ← dotProduct_neg]
    exact h _ (by rwa [reverse_causal, neg_neg])
  · rw [← neg_dotProduct_neg]
    exact h _ ((c.reverse_causal _).mp hv)

lemma reverse_temporal (c : Cone n) (p : V n) :
    c.reverse.temporal p ↔ c.temporal (-p) := by
  refine ⟨fun h v hv hv0 => ?_, fun h v hv hv0 => ?_⟩
  · rw [neg_dotProduct, ← dotProduct_neg]
    exact h _ (by rwa [reverse_causal, neg_neg]) (neg_ne_zero.mpr hv0)
  · rw [← neg_dotProduct_neg]
    exact h _ ((c.reverse_causal _).mp hv) (neg_ne_zero.mpr hv0)

protected lemma Good.reverse (h : c.Good) : c.reverse.Good := by
  obtain ⟨u, hu⟩ := h.exists_time
  refine ⟨h.toLorentz, ⟨-u, by rwa [reverse_time, neg_neg]⟩, ?_⟩
  intro v w
  rw [reverse_time, reverse_time, reverse_g]
  intro hv
  rw [h.time_iff hv, bil_neg_neg, bil_neg_neg]

lemma reverse_good_iff : c.reverse.Good ↔ c.Good :=
  ⟨fun h => c.reverse_reverse ▸ h.reverse, Good.reverse⟩

lemma Good.reverse_ne (h : c.Good) : c.reverse ≠ c := by
  obtain ⟨u, hu⟩ := h.exists_time
  intro he
  apply h.not_time_neg (h.causal_of_time hu)
  rwa [← reverse_time, he]

lemma Good.eq_or_reverse (h : c.Good) (hd : d.Good) (hg : c.g = d.g) :
    c = d ∨ c = d.reverse := by
  obtain ⟨u, hu⟩ := h.exists_time
  exact (hd.time_or_neg (hg ▸ h.neg hu)).imp (h.eq_of_time hd hg hu)
    (h.eq_of_time hd.reverse hg hu)

/-! ### Conformal scaling -/

lemma scale_g (c : Cone n) (r : ℝ) : (c.scale r).g = r • c.g := rfl

lemma scale_time (c : Cone n) (r : ℝ) (v : V n) : (c.scale r).time v ↔ c.time v := Iff.rfl

lemma scale_one (c : Cone n) : c.scale 1 = c :=
  Cone.ext (one_smul ..) rfl

lemma scale_scale (c : Cone n) (r s : ℝ) : (c.scale r).scale s = c.scale (s * r) :=
  Cone.ext (smul_smul ..) rfl

lemma scale_reverse (c : Cone n) (r : ℝ) : c.reverse.scale r = (c.scale r).reverse := rfl

lemma scale_causal (c : Cone n) (hr : 0 < r) : (c.scale r).causal v ↔ c.causal v := by
  have hh (s : ℝ) : r * s ≤ 0 ↔ s ≤ 0 := smul_nonpos_iff_nonpos_of_pos_left hr
  simp only [causal, scale_g, scale_time, smul_bil, hh]

lemma scale_temporal (c : Cone n) (hr : 0 < r) :
    (c.scale r).temporal p ↔ c.temporal p := by
  simp only [temporal, c.scale_causal hr]

lemma scale_mono (c : Cone n) (hr : 0 < r) : (c.scale r).mono p ↔ c.mono p := by
  simp only [mono, c.scale_causal hr]

protected lemma Good.scale (h : c.Good) (hr : 0 < r) : (c.scale r).Good := by
  refine ⟨h.toLorentz.smul hr, h.exists_time, ?_⟩
  have hh (s : ℝ) : r * s < 0 ↔ s < 0 := smul_neg_iff_of_pos_left hr
  simp only [scale_time, scale_g, smul_bil, hh]
  exact fun {_ _} => h.time_iff

lemma scale_good_iff (hr : 0 < r) : (c.scale r).Good ↔ c.Good := by
  refine ⟨fun h => ?_, fun h => h.scale hr⟩
  have ht := h.scale (inv_pos.mpr hr)
  rwa [scale_scale, inv_mul_cancel₀ hr.ne', scale_one] at ht

/-! ### Pullback -/

section Pull

lemma pull_g (c : Cone n) (A : Mat n m) : (c.pull A).g = SmoothBranching.pull c.g A := rfl

lemma pull_time (c : Cone n) (A : Mat n m) (v : V m) :
    (c.pull A).time v ↔ c.time (A *ᵥ v) := Iff.rfl

protected lemma pull_one (c : Cone n) : c.pull 1 = c :=
  Cone.eq (SmoothBranching.pull_one c.g) fun _ => by rw [pull_time, one_mulVec]

protected lemma pull_mul {k : ℕ} (c : Cone n) (A : Mat n m) (B : Mat m k) :
    c.pull (A * B) = (c.pull A).pull B := by
  refine Cone.eq (SmoothBranching.pull_mul ..) fun _ => ?_
  rw [pull_time, pull_time, pull_time, mulVec_mulVec]

lemma pull_reverse (c : Cone n) (A : Mat n m) :
    c.reverse.pull A = (c.pull A).reverse := by
  refine Cone.eq rfl fun _ => ?_
  rw [pull_time, reverse_time, reverse_time, pull_time, mulVec_neg]

lemma pull_scale (c : Cone n) (r : ℝ) (A : Mat n m) :
    (c.scale r).pull A = (c.pull A).scale r :=
  Cone.ext (smul_pull ..) rfl

section Rectangular

variable {A : Mat n m}

lemma causal_pull_of {v : V m} (hv : c.causal (A *ᵥ v)) : (c.pull A).causal v := by
  simp only [causal, pull_g, pull_time, bil_pull]
  exact ⟨hv.1, fun _ hu => hv.2 _ hu⟩

lemma Good.pull_causal_of_exists_time (h : c.Good) (he : ∃ u, c.time (A *ᵥ u)) {v : V m} :
    (c.pull A).causal v ↔ c.causal (A *ᵥ v) := by
  obtain ⟨u, hu⟩ := he
  refine ⟨?_, causal_pull_of⟩
  rw [h.causal_iff hu]
  simp only [causal, pull_g, pull_time, bil_pull]
  exact fun hv => ⟨hv.1, hv.2 _ hu⟩

lemma Good.pull_of_exists_time (h : c.Good) (hA : Function.Injective A.mulVec)
    (he : ∃ u, c.time (A *ᵥ u)) : (c.pull A).Good := by
  refine ⟨h.pull_of_injective hA ?_, he, ?_⟩
  · obtain ⟨v, hv⟩ := he
    exact ⟨v, by rw [bil_pull]; exact h.neg hv⟩
  · simp only [pull_g, pull_time, bil_pull]
    exact fun {_ _} => h.time_iff

lemma Good.pull_of_lorentz (h : c.Good) (hA : Lorentz (SmoothBranching.pull c.g A)) : (c.pull A).Good := by
  obtain ⟨u, hu⟩ := hA.exists_neg
  rw [bil_pull] at hu
  refine h.pull_of_exists_time (injective_of_pull_det_ne hA.det_ne) ?_
  rcases h.time_or_neg hu with ht | ht
  · exact ⟨u, ht⟩
  · exact ⟨-u, by rwa [mulVec_neg]⟩

end Rectangular

section Square

variable {A : Mat n n}

protected lemma pull_pull_inv (c : Cone n) (hA : A.det ≠ 0) : (c.pull A).pull A⁻¹ = c := by
  rw [← Cone.pull_mul, mat_mul_inv hA, c.pull_one]

protected lemma pull_inv_pull (c : Cone n) (hA : A.det ≠ 0) : (c.pull A⁻¹).pull A = c := by
  rw [← Cone.pull_mul, mat_inv_mul hA, c.pull_one]

protected lemma pull_eq_iff (hA : A.det ≠ 0) : c.pull A = d.pull A ↔ c = d := by
  refine ⟨fun he => ?_, fun he => he ▸ rfl⟩
  rw [← c.pull_pull_inv hA, he, d.pull_pull_inv hA]

lemma pull_causal (c : Cone n) (hA : A.det ≠ 0) :
    (c.pull A).causal v ↔ c.causal (A *ᵥ v) := by
  refine ⟨fun hv => ?_, causal_pull_of⟩
  rw [← c.pull_pull_inv hA]
  exact causal_pull_of (by rwa [inv_mulVec_mulVec₀ hA])

lemma pull_mono (c : Cone n) (hA : A.det ≠ 0) :
    (c.pull A).mono (Aᵀ *ᵥ p) ↔ c.mono p := by
  simp only [mono, c.pull_causal hA, transpose_mulVec_dot]
  refine ⟨fun h v => ?_, fun h _ => h _⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_det_ne.mpr hA v
  exact h w

lemma pull_temporal (c : Cone n) (hA : A.det ≠ 0) :
    (c.pull A).temporal (Aᵀ *ᵥ p) ↔ c.temporal p := by
  simp only [temporal, c.pull_causal hA, transpose_mulVec_dot]
  constructor
  · intro h v hv hv0
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_det_ne.mpr hA v
    exact h _ hv (by rintro rfl; exact hv0 (mulVec_zero _))
  · exact fun h _ hv hv0 =>
      h _ hv (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr hA) hv0)

protected lemma Good.pull (h : c.Good) (hA : A.det ≠ 0) : (c.pull A).Good :=
  h.pull_of_lorentz (h.toLorentz.pull hA)

lemma pull_good_iff : (c.pull A).Good ↔ c.Good ∧ A.det ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨h, hA⟩ => h.pull hA⟩
  have hA := (pull_det_ne_iff.mp h.det_ne).2
  exact ⟨c.pull_pull_inv hA ▸ h.pull (mat_inv_det_ne hA), hA⟩

end Square

end Pull

end Cone

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
