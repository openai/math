module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Gronwall -- internal
import Mathlib.Analysis.Normed.Lp.ProdLp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bounds and continuation for null rays

* Continue in a compact region of spacetime by checking local non-exit along each ray.
* On a convex region subject to `Ray.size` (uniform temporality and two derivatives),
  exponential Lipschitz bound between rays: compare direction/projection and log frequency.
  The proof factors the vector fields through compact sets of metric jets, then Gronwall.
* For metrics bounded in this way globally (`Ray.Regular`) we get unconditional flow and
  Lipschitz bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est

open Function Set Filter Topology

variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {s t u : ℝ} {z : Phase n}

variable {D : Set (X (n+1))} {B C : ℝ}

/-! ## Continuation -/

-- begin internal

private lemma closed_segment (hD : IsCompact D) (hg : ∀ x ∈ D, TemporalAt 2 G x)
    (hf : ∃ᶠ v in 𝓝 t, Segment G s v z D) :
    Segment G s t z D := by
  -- Compactness of normalized directions gives uniform local existence.
  have localStep : ∀ᶠ r in 𝓝 (0:ℝ), ∀ q ∈ D ×ˢ shell n,
      Flows G 0 (q.1 0) (q.1 0 + r) (X.tail q.1, q.2) := by
    apply (hD.prod (isCompact_shell n)).eventually_forall_of_forall_eventually
    rintro ⟨x, p⟩ ⟨hx, hp⟩
    have a : Flows G 0 (x 0) (x 0 + 0) (X.tail x, p) := by
      rw [add_zero]
      apply Good.flows
      simp only [good_null, event, X.cons_tail]
      exact ⟨hg x hx, ne_zero_of_mem_shell hp⟩
    have c : ContinuousAt (fun q => (q.2.1 0, q.2.1 0 + q.1, X.tail q.2.1, q.2.2))
        ((0:ℝ), x, p) := by
      fun_prop
    exact c.eventually a.eventually
  have c : Tendsto (fun v => t-v) (𝓝 t) (𝓝 0) := by
    simpa using tendsto_const_nhds (x := t) |>.sub (tendsto_id (x := 𝓝 t))
  obtain ⟨v, k, b⟩ := (hf.and_eventually (c.eventually localStep)).exists
  have f := b (event v (dflow G s v z), (dflow G s v z).2)
    ⟨k.mem, k.flows.freq_dflow⟩
  simp only [event, X.cons_zero, add_sub_cancel, X.tail_cons, Prod.mk.eta] at f
  have g := k.flows.dtrans f
  refine ⟨g, fun u hu => ?_⟩
  -- Membership passes to the limit, sampling at the same fraction of each interval.
  have ct := (g.mono hu).hasDerivAt.continuousAt
  rw [← segment_eq_uIcc, segment_eq_image_lineMap] at hu
  obtain ⟨r, hr, rfl⟩ := hu
  have l : ContinuousAt (fun t => AffineMap.lineMap s t r) t :=
    continuousAt_const.lineMap continuousAt_id continuousAt_const
  refine hD.isClosed.mem_of_frequently_of_tendsto ?_ (tendsto_event l (ct.tendsto.comp l))
  exact hf.mono fun _ h => h.stays _ ((convex_Icc ..).lineMap_mem left_mem_uIcc right_mem_uIcc hr)

-- end internal

lemma continue_compact (hD : IsCompact D) (hg : ∀ x ∈ D, TemporalAt 2 G x)
    (hz : z.2 ≠ 0) (hx : event s z ∈ D)
    (step : ∀ u ∈ uIcc s t, Segment G s u z D →
      ∀ᶠ v in 𝓝[uIcc s t] u, event v (flow G 0 s v z) ∈ D) :
    Segment G s t z D := /-impl-/ by
  refine propagate (P := fun t => Segment G s t z D) ordConnected_uIcc
    left_mem_uIcc right_mem_uIcc (Segment.self (good_null.mpr ⟨hg _ hx, hz⟩) hx) ?_
  intro u hu
  by_cases h : Segment G s u z D
  · rw [eventually_nhdsWithin_iff]
    have a := eventually_nhdsWithin_iff.mp (step u hu h)
    have b := (tendsto_const_nhds.uIcc tendsto_id).eventually a.smallSets
    filter_upwards [b, isOpen_flows.mem_nhds h.flows] with v p f hv
    refine iff_of_true h ⟨f, fun w hw => ?_⟩
    rcases uIcc_subset_uIcc_union_uIcc (b := u) hw with k | k
    · exact h.stays w k
    · exact p w k (uIcc_subset_uIcc_left hv hw)
  · have b := mt (closed_segment hD hg) h
    rw [not_frequently] at b
    exact (b.mono (fun _ => iff_of_false h)).filter_mono nhdsWithin_le_nhds

-- begin internal

private lemma displacement {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E)
    (h : ∀ u ∈ uIcc s t, ∃ d, HasDerivAt f d u ∧ ‖d‖ ≤ B) :
    dist (f t) (f s) ≤ B * |t-s| := by
  choose d a b using h
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (a u hu).differentiableAt)
    (fun u hu => by rw [(a u hu).deriv]; exact b u hu)
    left_mem_uIcc right_mem_uIcc

-- end internal

lemma segment_cylinder {x : X n} {r : ℝ} (hz : z.2 ≠ 0) (hB : 0 ≤ B)
    (hg : ∀ u ∈ uIcc s t, ∀ y, dist y x ≤ r → TemporalAt 2 G (X.cons u y))
    (hv : ∀ u ∈ uIcc s t, ∀ w : Phase n, dist w.1 x ≤ r → w.2 ≠ 0 → ‖(rhs G 0 u w).1‖ ≤ B)
    (hr : dist z.1 x + B * |t-s| < r) :
    Segment G s t z {p | p 0 ∈ uIcc s t ∧ dist (X.tail p) x ≤ r} := /-impl-/ by
  refine continue_compact ?_ ?_ hz ?_ ?_
  · exact (X.consEquiv n).symm.toHomeomorph.isCompact_preimage.mpr
      ((isCompact_uIcc (a := s) (b := t)).prod (isCompact_closedBall x r))
  · rintro y ⟨a, b⟩
    simpa using hg _ a _ b
  · have d := (le_add_of_nonneg_right (mul_nonneg hB (abs_nonneg _))).trans hr.le
    simp [event, d]
  intro u hu h
  let f v := (flow G 0 s v z).1
  have a := displacement (s := s) (t := u) (B := B) f (by
    intro v k
    have d := h.flows.mono k
    exact ⟨_, d.hasDerivAt.fst, hv v (uIcc_subset_uIcc_left hu k) _
      (by simpa [event] using (h.stays v k).2) d.good.snd_ne⟩)
  rw [show f s = z.1 by simp [f]] at a
  have b : dist (f u) x < r := calc
    _ ≤ dist z.1 x + dist (f u) z.1 := by rw [add_comm]; exact dist_triangle ..
    _ ≤ dist z.1 x + B * |t-s| := by
      gcongr
      exact a.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hu) hB)
    _ < r := hr
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(h.flows.hasDerivAt.continuousAt.fst.dist continuousAt_const).eventually
    (gt_mem_nhds b)] with v d k
  simpa [event, k] using le_of_lt d

/-! ## Bounds via metric jets -/

/-- Metric split into direction and log frequency. -/
def logDist (z w : Phase n) : ℝ :=
  dist (dir z) (dir w) + |Real.log (freq z) - Real.log (freq w)|

-- begin internal

private abbrev Data (n : ℕ) :=
  Mat (n+1) × (X (n+1) →L[ℝ] Mat (n+1)) × X n

private def box (n : ℕ) (C : ℝ) : Set (Data n) :=
  {g | Temporal g ∧ temporalSize g ≤ C} ×ˢ
  Metric.closedBall 0 C ×ˢ shell n

private lemma compact_box (n : ℕ) (C : ℝ) : IsCompact (box n C) :=
  (isCompact_temporal n C).prod ((isCompact_closedBall ..).prod (isCompact_shell n))

private def field (q : Data n) : Phase n × Phase n × ℝ :=
  let v := rhsJet q.1 0 q.2.2 q.2.1 0
  let r := q.2.2 ⬝ᵥ v.2
  (v, v - r • ((0, q.2.2) : Phase n), r)

private def data (G : X (n+1) → Mat (n+1)) (t : ℝ) (z : Phase n) : Data n :=
  (G (event t z), fderiv ℝ G (event t z), z.2)

private lemma field_reg {q : Data n} (hq : q ∈ box n C) : CAt ⊤ field q := by
  have e := ne_zero_of_mem_shell hq.2.2
  have a : CAt ⊤ (fun q => rhsJet q.1 0 q.2.2 q.2.1 0) q :=
    (rhsJet_reg hq.1.1 ((radicand_zero_pos hq.1.1).mpr e) q.2.1 0).chain
      (f := fun q => (q.1, 0, q.2.2, q.2.1, 0)) (x := q) (by est)
  unfold field
  dsimp only
  est

private lemma parts {x} (hc : size G x ≤ C) :
    temporalSize (G x) ≤ C ∧ ‖fderiv ℝ G x‖ ≤ C ∧
    ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ C := by
  unfold size at hc
  have a : 0 ≤ temporalSize (G x) := by unfold temporalSize Mat.lapse; positivity
  have b := norm_nonneg (fderiv ℝ G x)
  have d := norm_nonneg (fderiv ℝ (fderiv ℝ G) x)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma Good.box_spec (h : Good G 0 t z) (hc : size G (event t z) ≤ C)
    (hz : freq z = 1) :
    data G t z ∈ box n C ∧ field (data G t z) = (rhs G 0 t z, drhs G t z, rate G t z) := by
  unfold data
  refine ⟨⟨⟨h.metric.temporal, (parts hc).1⟩, ?_, hz⟩, ?_⟩
  · simpa using (parts hc).2.1
  simp [field, drhs, rate, hz, h.rhs_eq]

private lemma unit_bounds (n : ℕ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (G : X (n+1) → Mat (n+1)) (t : ℝ) (z : Phase n),
      Good G 0 t z → size G (event t z) ≤ C → freq z = 1 →
      ‖rhs G 0 t z‖ ≤ B ∧ ‖drhs G t z‖ ≤ B ∧ |rate G t z| ≤ B := by
  obtain ⟨B, b⟩ := (compact_box n C).exists_bound_of_continuousOn
    (fun _ h => (field_reg h).continuousAt.continuousWithinAt)
  refine ⟨max B 1, by positivity, ?_⟩
  intro G t z h hc hz
  obtain ⟨p, e⟩ := h.box_spec hc hz
  have a := (b _ p).trans (le_max_left _ (1:ℝ))
  rwa [e, Prod.norm_def, max_le_iff, Prod.norm_def (drhs G t z, _), max_le_iff] at a

-- end internal

lemma rate_bounds (n : ℕ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (G : X (n+1) → Mat (n+1)) (t : ℝ) (z : Phase n),
      Good G 0 t z → size G (event t z) ≤ C →
        ‖(rhs G 0 t z).1‖ ≤ B ∧ ‖(rhs G 0 t z).2‖ ≤ B * freq z ∧ |rate G t z| ≤ B := /-impl-/ by
  obtain ⟨B, p, b⟩ := unit_bounds n C
  refine ⟨B, p, ?_⟩
  intro G t z h c
  have a := freq_pos.mpr h.snd_ne
  obtain ⟨r, _, d⟩ := b G t (dir z) (h.to_dil (inv_pos.mpr a)) c (freq_dir h.snd_ne)
  have e := rhs_dil G a t (dir z)
  have k := rate_dil G a t (dir z)
  rw [dil_dir] at e k
  rw [e, k]
  refine ⟨(norm_fst_le (rhs G 0 t (dir z))).trans r, ?_, d⟩
  simpa [dil, norm_smul, abs_of_pos a, mul_comm] using
    mul_le_mul_of_nonneg_left ((norm_snd_le _).trans r) a.le

lemma Regular.flows (h : Regular G C) (s t : ℝ) (hz : z.2 ≠ 0) :
    Flows G 0 s t z := /-impl-/ by
  obtain ⟨B, p, b⟩ := rate_bounds n C
  apply Segment.flows
  refine segment_cylinder (x := z.1) (r := B * |t-s| + 1) hz p.le
    (fun _ _ _ _ => (h _).1) ?_ (by simp)
  intro u _ w _ ne
  exact (b G u w (good_null.mpr ⟨(h _).1, ne⟩) (h _).2).1

lemma flow_bounds (n : ℕ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (G : X (n+1) → Mat (n+1)) (s t : ℝ) (z : Phase n),
      Flows G 0 s t z → (∀ u ∈ uIcc s t, size G (event u (flow G 0 s u z)) ≤ C) →
      dist (dflow G s t z) (dir z) + |Real.log (factor G s t z)| ≤ B * |t-s| ∧
      logDist (flow G 0 s t z) z ≤ B * |t-s| := /-impl-/ by
  obtain ⟨B, p, b⟩ := unit_bounds n C
  refine ⟨B+B, add_pos p p, ?_⟩
  intro G s t z h c
  have a (u) (hu : u ∈ uIcc s t) :=
    (b G u _ (h.mono hu).dgood (c u hu) (h.mono hu).freq_dflow).2
  have d := displacement (fun u => dflow G s u z)
    (fun u hu => ⟨_, (h.mono hu).deriv_dflow, (a u hu).1⟩)
  have f := displacement (fun u => Real.log (factor G s u z))
    (fun u hu => ⟨_, (h.mono hu).deriv_logFactor, (a u hu).2⟩)
  rw [dflow_self] at d
  rw [factor_self h.start.snd_ne, Real.log_one, dist_zero_right] at f
  rw [add_mul]
  refine ⟨add_le_add d f, ?_⟩
  rw [logDist, h.freq_flow, Real.log_mul h.factor_pos.ne' h.freq_start.ne',
    add_sub_cancel_right]
  exact add_le_add d f

/-! ## Stability -/

-- begin internal

private lemma data_lip (hd : Convex ℝ D)
    (hg : ∀ x ∈ D, TemporalAt 2 G x ∧ size G x ≤ C)
    {w : Phase n} (hz : event t z ∈ D) (hw : event t w ∈ D) :
    dist (data G t z) (data G t w) ≤ max C 1 * dist z w := by
  have d : ‖event t z - event t w‖ ≤ dist z w := by
    unfold event
    rw [← X.cons_sub, X.norm_cons, sub_self, norm_zero, dist_eq_norm]
    exact max_le (norm_nonneg _) (norm_fst_le (z-w))
  have a : C * ‖event t z - event t w‖ ≤ max C 1 * dist z w :=
    mul_le_mul (le_max_left _ _) d (norm_nonneg _) (by positivity)
  rw [data, data, Prod.dist_eq, Prod.dist_eq]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [dist_eq_norm]
    exact (hd.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hg x hx).1.smooth.diff (by decide))
      (fun x hx => (parts (hg x hx).2).2.1) hw hz).trans a
  · rw [dist_eq_norm]
    have b (x) (hx : x ∈ D) : CAt 1 (fderiv ℝ G) x := by est [(hg x hx).1.smooth]
    exact (hd.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (b x hx).diff1) (fun x hx => (parts (hg x hx).2).2.2) hw hz).trans a
  · apply le_trans _ (le_mul_of_one_le_left dist_nonneg (le_max_right _ _))
    rw [Prod.dist_eq]
    exact le_max_right ..

-- Use the ℓ¹ norm to sum separations in direction and log-frequency.

private lemma gron_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (g : ℝ → ℝ) {K : ℝ}
    (h : ∀ u ∈ uIcc s t, ∃ a b, HasDerivAt f a u ∧ HasDerivAt g b u ∧
      ‖a‖ + ‖b‖ ≤ K * (‖f u‖ + ‖g u‖)) :
    ‖f t‖ + ‖g t‖ ≤ Real.exp (K * |t-s|) * (‖f s‖ + ‖g s‖) := by
  let L := (WithLp.prodContinuousLinearEquiv 1 ℝ E ℝ).symm.toContinuousLinearMap
  have p := Ode.gronwall_const (s := s) (t := t) (K := K) (fun u => L (f u, g u)) (by
    intro u hu
    obtain ⟨a, b, d, e, q⟩ := h u hu
    refine ⟨_, L.hasFDerivAt.comp_hasDerivAt u (d.prodMk e), ?_⟩
    rw [WithLp.prod_norm_eq_of_L1, WithLp.prod_norm_eq_of_L1 (L (f u, g u))]
    exact q)
  simp only [WithLp.prod_norm_eq_of_L1] at p
  exact p

-- end internal

lemma segment_lipschitz (n : ℕ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (G : X (n+1) → Mat (n+1)) (D : Set (X (n+1))), Convex ℝ D →
      (∀ x ∈ D, TemporalAt 2 G x ∧ size G x ≤ C) →
      ∀ s t z w, Segment G s t z D → Segment G s t w D →
        dist (dflow G s t z) (dflow G s t w) +
          |Real.log (factor G s t z) - Real.log (factor G s t w)| ≤
        Real.exp (B * |t-s|) * dist (dir z) (dir w) := /-impl-/ by
  have p : LocallyLipschitzOn (box n C) field := by
    intro x hx
    have c : CAt 1 field x := (field_reg hx).lower le_top
    obtain ⟨k, d, a, b⟩ := c.exists_lipschitzOnWith
    exact ⟨k, d, mem_nhdsWithin_of_mem_nhds a, b⟩
  obtain ⟨L, lip⟩ := p.exists_lipschitzOnWith_of_compact (compact_box n C)
  let K := (L:ℝ) * max C 1 + 1
  have k : 0 < K := by unfold K; positivity
  refine ⟨K+K, add_pos k k, ?_⟩
  intro G D hd hg s t z w hz hw
  let f u := dflow G s u z - dflow G s u w
  let g u := Real.log (factor G s u z) - Real.log (factor G s u w)
  have init : dist (dir z) (dir w) = ‖f s‖ + ‖g s‖ := by
    simp [dist_eq_norm, f, g, dflow_self, factor_self hz.flows.start.snd_ne,
      factor_self hw.flows.start.snd_ne]
  rw [init, dist_eq_norm]
  apply gron_pair f g
  intro u hu
  have a := hz.flows.mono hu
  have b := hw.flows.mono hu
  refine ⟨_, _, a.deriv_dflow.sub b.deriv_dflow, a.deriv_logFactor.sub b.deriv_logFactor, ?_⟩
  have az : event u (dflow G s u z) ∈ D := hz.stays u hu
  have aw : event u (dflow G s u w) ∈ D := hw.stays u hu
  obtain ⟨bz, ez⟩ := a.dgood.box_spec (hg _ az).2 a.freq_dflow
  obtain ⟨bw, ew⟩ := b.dgood.box_spec (hg _ aw).2 b.freq_dflow
  have d := (lip.dist_le_mul _ bz _ bw).trans
    (mul_le_mul_of_nonneg_left (data_lip hd hg az aw) (by positivity))
  rw [ez, ew, ← mul_assoc, dist_eq_norm, dist_eq_norm, Prod.norm_def, max_le_iff] at d
  have e := d.2
  rw [Prod.norm_def, max_le_iff] at e
  rw [add_mul]
  have final : (L : ℝ) * max C 1 * ‖f u‖ ≤ K * (‖f u‖ + ‖g u‖) :=
    mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right (norm_nonneg _))
      (norm_nonneg _) k.le
  exact add_le_add (e.1.trans final) (e.2.trans final)

lemma regular_lipschitz (n : ℕ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (G : X (n+1) → Mat (n+1)), Regular G C →
      ∀ (s t : ℝ) (z w : Phase n), z.2 ≠ 0 → w.2 ≠ 0 →
        logDist (flow G 0 s t z) (flow G 0 s t w) ≤ Real.exp (B * |t-s|) * logDist z w := /-impl-/ by
  obtain ⟨B, p, b⟩ := segment_lipschitz n C
  refine ⟨B, p, ?_⟩
  intro G h s t z w hz hw
  have a := h.flows s t hz
  have d := h.flows s t hw
  have k := b G univ convex_univ (fun x _ => h x) s t z w
    ⟨a, fun _ _ => trivial⟩ ⟨d, fun _ _ => trivial⟩
  rw [logDist, logDist, a.freq_flow, d.freq_flow,
    Real.log_mul a.factor_pos.ne' a.freq_start.ne',
    Real.log_mul d.factor_pos.ne' d.freq_start.ne', add_sub_add_comm, mul_add]
  apply (add_le_add le_rfl (abs_add_le ..)).trans
  rw [← add_assoc]
  exact add_le_add k (le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp_iff.mpr (by positivity)))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
