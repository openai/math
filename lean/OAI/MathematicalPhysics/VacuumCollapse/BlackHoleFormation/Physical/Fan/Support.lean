module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Last cut: quadratic supports and artificial labels

We work locally in an angular chart. The cut is `u = φ z`; each minimizing
ray gives an active slope `p`. We only need uniform quadratic upper supports
and upper semicontinuity for the active slopes. This file sets up the
support calculus used to extract a two-dimensional fan.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

abbrev Ang := V 2
abbrev Label := (ℝ × Ang) × Ang

lemma sq_le_dot (v : Ang) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  suffices h : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) from
    (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).le
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs, sq_abs, pow_two]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

lemma dot_pos {v : Ang} (h : v ≠ 0) : 0 < v ⬝ᵥ v :=
  (pow_pos (norm_pos_iff.mpr h) 2).trans_le (sq_le_dot v)

lemma exists_dot_lt {p p' : Ang} (h : p ≠ p') :
    ∃ v, p ⬝ᵥ v < p' ⬝ᵥ v := by
  refine ⟨p' - p, sub_pos.mp ?_⟩
  rw [← sub_dotProduct]
  exact dot_pos (sub_ne_zero.mpr h.symm)

lemma tendsto_dot {ι : Type*} {F : Filter ι} {v w : ι → Ang} {V W : Ang}
    (hv : Tendsto v F (𝓝 V)) (hw : Tendsto w F (𝓝 W)) :
    Tendsto (fun i => v i ⬝ᵥ w i) F (𝓝 (V ⬝ᵥ W)) :=
  ((continuous_fst.dotProduct continuous_snd).tendsto _).comp (hv.prodMk_nhds hw)

/-- Quadratic homogeneous remainder. -/
def rem (C : ℝ) (z : Ang) := C * (z ⬝ᵥ z)

/-- Cost (increment of the test paraboloid). -/
def cost (C : ℝ) (p dz : Ang) := p ⬝ᵥ dz + rem C dz

variable {C : ℝ} {p p' dz z : Ang}

lemma rem_neg : rem C (-z) = rem C z := by simp only [rem, neg_dotProduct, dotProduct_neg, neg_neg]

lemma cost_linear_le (hc : 0 ≤ C) : p ⬝ᵥ dz + C * ‖dz‖ ^ 2 ≤ cost C p dz :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (sq_le_dot _) hc)

lemma cost_scale (C t : ℝ) (p v : Ang) :
    cost C p (t • v) = t * (p ⬝ᵥ v + t * rem C v) := by
  simp only [cost, rem, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma continuous_cost (C : ℝ) : Continuous fun x : Ang × Ang => cost C x.1 x.2 :=
  (continuous_fst.dotProduct continuous_snd).add
    (continuous_const.mul (continuous_snd.dotProduct continuous_snd))

/-- A secant condition on any two points with supports. -/
lemma monotone_pair {du : ℝ} (h : du ≤ cost C p dz) (h' : -du ≤ cost C p' (-dz)) :
    (p' - p) ⬝ᵥ dz ≤ 2 * rem C dz := by
  rw [cost] at h
  rw [cost, dotProduct_neg, rem_neg] at h'
  rw [sub_dotProduct]
  linear_combination h + h'

lemma cost_zero (C : ℝ) (p : Ang) : cost C p 0 = 0 := by simp [cost, rem]

/-- Exact recentering of a support. -/
lemma cost_recenter (C : ℝ) (p z dz : Ang) :
    cost C p (z + dz) = cost C p z + cost C (p + (2 * C) • z) dz := by
  simp only [cost, rem, dotProduct_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm dz z]
  ring

lemma line_lim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have h : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [zero_smul, add_zero] using h.tendsto 0

/-- A ray with a slope strictly less than a target slope violates the
target cost at a small positive angle. -/
lemma eventually_lt_cost {v : Ang} {a : ℝ} (C : ℝ) (h : a < p ⬝ᵥ v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t * a < cost C p (t • v) := by
  filter_upwards [self_mem_nhdsWithin,
    (line_lim (p ⬝ᵥ v) (rem C v)).eventually (lt_mem_nhds h)] with t ht h
  rw [cost_scale]
  exact mul_lt_mul_of_pos_left h ht

/-- Local cut geometry, in a single angle chart. `active z` is the set of
slopes of minimizing rays over `z`. -/
structure CutData (φ : Ang → ℝ) (active : Ang → Set Ang) : Prop where
  continuous : Continuous φ
  exists_active : ∀ z, (active z).Nonempty
  usc : ∀ {ι : Type} {u : Ultrafilter ι} {z : ι → Ang} {Z} {p : ι → Ang},
    Tendsto z u (𝓝 Z) → (∀ᶠ i in u, p i ∈ active (z i)) →
    ∃ P ∈ active Z, Tendsto p u (𝓝 P)
  cost_bound : ∀ z, ∃ (C : ℝ) (U : Set Ang), U ∈ 𝓝 z ∧
    ∀ z₁ ∈ U, ∀ z₂ ∈ U, ∀ p ∈ active z₁, φ z₂ - φ z₁ ≤ cost C p (z₂ - z₁)

/-- Gap in a 1D projection of an active set. -/
def Gap (D : Set Ang) (v : Ang) (r : ℝ) : Prop :=
  (∃ p ∈ D, p ⬝ᵥ v < r) ∧ (∃ p ∈ D, r < p ⬝ᵥ v) ∧ ∀ p ∈ D, p ⬝ᵥ v ≠ r

variable {φ : Ang → ℝ} {D : Ang → Set Ang} {v : Ang} {r : ℝ}

/-- Strict directional gain whenever every active slope beats the target.
Apply the upper support inequality in reverse and pass to limiting slopes.
In particular this lets us test differentiability when `D z` is a singleton. -/
lemma CutData.gain (d : CutData φ D) (h : ∀ p ∈ D z, r < p ⬝ᵥ v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t * r < φ (z + t • v) - φ z := by
  obtain ⟨C, U, hU, hc⟩ := d.cost_bound z
  have hz : z ∈ U := mem_of_mem_nhds hU
  choose p hp using fun t : ℝ => d.exists_active (z + t • v)
  refine ev_ultra fun u hu => ?_
  have he := (line_lim z v).mono_left hu
  obtain ⟨P, hP, ht⟩ := d.usc he (.of_forall hp)
  have hsmall : ∀ᶠ t in u, r + t * rem C (-v) < p t ⬝ᵥ v :=
    ((line_lim r _).mono_left hu).eventually_lt
      (tendsto_dot ht tendsto_const_nhds) (h _ hP)
  filter_upwards [show ∀ᶠ t : ℝ in u, 0 < t from hu self_mem_nhdsWithin,
    he.eventually hU, hsmall] with t ht he hs
  have he := hc _ he _ hz _ (hp t)
  rw [show z - (z + t • v) = t • -v by rw [smul_neg]; abel,
    cost_scale, dotProduct_neg] at he
  linear_combination he + mul_lt_mul_of_pos_left hs ht

/-- A low slope at one point forces a low chord slope in that direction. -/
lemma CutData.loss (d : CutData φ D) (h : ∃ p ∈ D z, p ⬝ᵥ v < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (z + t • v) - φ z < t * r := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨C, U, hU, hc⟩ := d.cost_bound z
  filter_upwards [self_mem_nhdsWithin, (line_lim z v).eventually hU,
    (line_lim (p ⬝ᵥ v) (rem C v)).eventually (gt_mem_nhds h)] with t ht he hs
  refine (hc z (mem_of_mem_nhds hU) _ he _ hp).trans_lt ?_
  rw [add_sub_cancel_left, cost_scale]
  exact mul_lt_mul_of_pos_left hs ht

/-- Labels of the artificial rays we will use. Slope `l.2` gives a
quadratic upper support with constant `C` on `U`, but is not active. -/
def labels (φ : Ang → ℝ) (D : Ang → Set Ang) (C : ℝ) (U : Set Ang) : Set Label :=
  {l | l.1.2 ∈ interior U ∧ l.2 ∉ D l.1.2 ∧ l.1.1 = φ l.1.2 ∧
    ∀ z ∈ U, φ z - l.1.1 ≤ cost C l.2 (z - l.1.2)}

lemma inactive_near (d : CutData φ D) {l : Label} (h : l.2 ∉ D l.1.2) :
    ∀ᶠ k in 𝓝 l, k.2 ∉ D k.1.2 := by
  refine ev_ultra fun u hu => Ultrafilter.eventually_not.mpr fun he => ?_
  have hk : Tendsto id u (𝓝 l) := tendsto_id'.mpr hu
  obtain ⟨p, hp, ht⟩ := d.usc hk.fst_nhds.snd_nhds he
  exact h (tendsto_nhds_unique ht hk.snd_nhds ▸ hp)

lemma gap_near (d : CutData φ D) (h : Gap (D z) v r) :
    ∀ᶠ y : Ang × ℝ in 𝓝 (z, r), ∀ p ∈ D y.1, p ⬝ᵥ v ≠ y.2 := by
  refine ev_all_ultra fun u hu p => Ultrafilter.eventually_imp.mpr fun hp => ?_
  have hy : Tendsto id u (𝓝 (z, r)) := tendsto_id'.mpr hu
  obtain ⟨P, hP, ht⟩ := d.usc hy.fst_nhds hp
  refine Ultrafilter.eventually_not.mpr fun he => h.2.2 _ hP ?_
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_dot ht tendsto_const_nhds) hy.snd_nhds he

lemma compact_labels (d : CutData φ D) {l : Label} {U : Set Ang} {W : Set Label}
    (hl : l ∈ labels φ D C U) (hw : W ∈ 𝓝 l) :
    ∃ K ∈ 𝓝 l, K ⊆ W ∧ IsCompact (K ∩ labels φ D C U) := by
  have h : ∀ᶠ k in 𝓝 l, k ∈ W ∧ k.1.2 ∈ interior U ∧ k.2 ∉ D k.1.2 := by
    refine Eventually.and hw (.and ?_ (inactive_near d hl.2.1))
    exact (continuous_fst.snd.tendsto l).eventually (isOpen_interior.mem_nhds hl.1)
  obtain ⟨K, hn, hs, hK⟩ := local_compact_nhds h
  refine ⟨K, hn, fun _ h => (hs h).1, ?_⟩
  let S := {k : Label | k.1.1 = φ k.1.2} ∩
    ⋂ z ∈ U, {k | φ z - k.1.1 ≤ cost C k.2 (z - k.1.2)}
  have E : K ∩ labels φ D C U = K ∩ S := by
    ext k
    refine and_congr_right fun hk => ?_
    obtain ⟨-, h1, h2⟩ := hs hk
    simp only [labels, S, mem_ofPred_eq, mem_inter_iff, mem_iInter, h1, h2, not_false_eq_true, true_and]
  rw [E]
  refine hK.inter_right (.inter (isClosed_eq continuous_fst.fst
    (d.continuous.comp continuous_fst.snd)) (isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (continuous_const.sub continuous_fst.fst)
        ((continuous_cost C).comp (continuous_snd.prodMk (continuous_const.sub continuous_fst.snd)))))

/-- At an interior maximizer along the horizontal line `v`, we can
interpolate active slopes to prescribe their `v`-component. -/
private lemma attain (d : CutData φ D)
    (maxi : ∀ᶠ t : ℝ in 𝓝 0, φ (z + t • v) - φ z ≤ t * r) :
    ∃ p, p ⬝ᵥ v = r ∧
      ∀ C dz a, (∀ q ∈ D z, a ≤ cost C q dz) → a ≤ cost C p dz := by
  have lo : ∃ p ∈ D z, p ⬝ᵥ v ≤ r := by
    by_contra! h
    obtain ⟨_, h, h'⟩ := ((d.gain h).and (maxi.filter_mono nhdsWithin_le_nhds)).exists
    exact h.not_ge h'
  have hi : ∃ p ∈ D z, r ≤ p ⬝ᵥ v := by
    by_contra! h
    have h : ∀ p ∈ D z, -r < p ⬝ᵥ (-v) := by
      simpa only [dotProduct_neg, neg_lt_neg_iff]
    have hm : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [neg_zero] using tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi 0) (continuous_neg.tendsto (0 : ℝ))
    obtain ⟨t, h, h'⟩ := ((d.gain h).and (hm.eventually maxi)).exists
    rw [smul_neg, mul_neg] at h
    rw [neg_smul, neg_mul] at h'
    exact h.not_ge h'
  obtain ⟨p, hp, lo⟩ := lo
  obtain ⟨q, hq, hi⟩ := hi
  let L (t : ℝ) := (1 - t) • p + t • q
  have hc : Continuous L :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hr : r ∈ Icc (L 0 ⬝ᵥ v) (L 1 ⬝ᵥ v) := by simpa [L] using And.intro lo hi
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one
    (hc.dotProduct continuous_const).continuousOn hr
  refine ⟨L t, e, fun C dz a h => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (h p hp) (sub_nonneg.mpr ht.2)
  have h2 := mul_le_mul_of_nonneg_left (h q hq) ht.1
  rw [cost] at h1 h2
  simp only [cost, L, add_dotProduct, smul_dotProduct, smul_eq_mul]
  linear_combination h1 + h2

-- The gap gives a (tilted) maximum along each nearby horizontal line
-- as we also perturb the tilt r.

private lemma maximizer (d : CutData φ D) (hg : Gap (D z) v r)
    {P : Ang → ℝ → Prop} (hp : ∀ᶠ y : Ang × ℝ in 𝓝 (z, r), P y.1 y.2) :
    ∀ᶠ y : Ang × ℝ in 𝓝 (z, r), ∃ t : ℝ,
      P (y.1 + t • v) y.2 ∧
      ∀ᶠ s : ℝ in 𝓝 0, φ ((y.1 + t • v) + s • v) - φ (y.1 + t • v) ≤ s * y.2 := by
  -- First choose endpoints within the prescribed neighborhood.
  have ha : Continuous fun x : (Ang × ℝ) × ℝ => (x.1.1 + x.2 • v, x.1.2) :=
    (continuous_fst.fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst.snd
  have ha : ∀ᶠ x : (Ang × ℝ) × ℝ in 𝓝 ((z, r), 0), P (x.1.1 + x.2 • v) x.1.2 := by
    have ha := ha.tendsto ((z, r), 0)
    simp only [zero_smul, add_zero] at ha
    exact ha.eventually hp
  rw [nhds_prod_eq] at ha
  obtain ⟨A, hA, B, hB, hP⟩ := eventually_prod_iff.mp ha
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp hB
  have hi : ∃ p ∈ D z, p ⬝ᵥ (-v) < -r := by
    simpa only [dotProduct_neg, neg_lt_neg_iff] using hg.2.1
  obtain ⟨a, hl, hr, ha, haε⟩ :=
    ((d.loss hi).and ((d.loss hg.1).and (eventually_mem_nhdsWithin.and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε))))).exists
  rw [smul_neg, ← neg_smul, mul_neg, ← neg_mul] at hl
  -- Strict comparison between center and endpoints persists.
  let f (y : Ang × ℝ) (t : ℝ) := φ (y.1 + t • v) - t * y.2
  have persist {a : ℝ} (ha : φ (z + a • v) - φ z < a * r) :
      ∀ᶠ y in 𝓝 (z, r), f y a < f y 0 := by
    have cf (a : ℝ) : Continuous (fun y => f y a) :=
      (d.continuous.comp (continuous_fst.add continuous_const)).sub
        (continuous_const.mul continuous_snd)
    refine ((cf _).tendsto _).eventually_lt ((cf _).tendsto _) ?_
    simp only [f, zero_smul, add_zero, zero_mul, sub_zero]
    linear_combination ha
  filter_upwards [hA, persist hl, persist hr] with y hy hl hr
  have hz : 0 ∈ Icc (-a) a := ⟨neg_nonpos.mpr ha.le, ha.le⟩
  have cf : Continuous (f y) :=
    (d.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      (continuous_id.mul continuous_const)
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_, hz⟩ cf.continuousOn
  refine ⟨t, hP hy (hB ?_), ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans_lt haε
  have hi : Icc (-a) a ∈ 𝓝 t := Icc_mem_nhds
    (ht.1.lt_of_ne <| ne_of_apply_ne _ (hl.trans_le (hm hz)).ne)
    (ht.2.lt_of_ne <| ne_of_apply_ne _ (hr.trans_le (hm hz)).ne')
  have he : Tendsto (fun s => t + s) (𝓝 0) (𝓝 t) := by
    simpa using tendsto_const_nhds (x := t) |>.add (tendsto_id (x := 𝓝 (0 : ℝ)))
  filter_upwards [he.eventually hi] with s hs
  have h : f y (t + s) ≤ f y t := hm hs
  simp only [f, add_smul, ← add_assoc] at h
  linear_combination h

private lemma transverse (hv : v ≠ 0) : ∃ w, w ≠ 0 ∧ w ⬝ᵥ v = 0 := by
  let w : Ang := ![-v 1, v 0]
  have e : w ⬝ᵥ w = v ⬝ᵥ v := by
    simp only [dotProduct, Fin.sum_univ_two]
    change -v 1 * -v 1 + v 0 * v 0 = _
    ring
  refine ⟨w, ?_, ?_⟩
  · intro hw
    exact (dot_pos hv).ne (by simpa [hw] using e)
  · simp only [dotProduct, Fin.sum_univ_two]
    change -v 1 * v 0 + v 0 * v 1 = 0
    ring

/-- Two coordinates read off the endpoint and the slope. -/
def readout (v w : Ang) (l : Label) : ℝ × ℝ := (l.2 ⬝ᵥ v, w ⬝ᵥ l.1.2)

lemma readout_cont (v w : Ang) : Continuous (readout v w) :=
  (continuous_snd.dotProduct continuous_const).prodMk (continuous_const.dotProduct continuous_fst.snd)

-- Prescribe (slope in direction v, coordinate of z transverse to v).
-- Apply maximizer on lines parallel to v and interpolate slopes there.

private lemma filling (d : CutData φ D) (hg : Gap (D z) v r) :
    ∃ C U w, (interior (readout v w '' labels φ D C U)).Nonempty := by
  have hv : v ≠ 0 := by
    obtain ⟨p, -, hp⟩ := hg.1
    obtain ⟨q, -, hq⟩ := hg.2.1
    rintro rfl
    simpa only [dotProduct_zero, lt_self_iff_false] using hp.trans hq
  obtain ⟨w, hw, ho⟩ := transverse hv
  obtain ⟨C, U, hU, hc⟩ := d.cost_bound z
  let P z r := z ∈ interior U ∧ ∀ p ∈ D z, p ⬝ᵥ v ≠ r
  have hp : ∀ᶠ y in 𝓝 (z, r), P y.1 y.2 :=
    ((continuous_fst.tendsto _).eventually (interior_mem_nhds.mpr hU)).and (gap_near d hg)
  let g (x : ℝ × ℝ) := z + ((x.2 - w ⬝ᵥ z) / (w ⬝ᵥ w)) • w
  have h : Continuous (fun x => (g x, x.1)) :=
    (continuous_const.add
      (((continuous_snd.sub continuous_const).div_const _).smul continuous_const)).prodMk
        continuous_fst
  have h := h.tendsto (r, w ⬝ᵥ z)
  rw [show g (r, w ⬝ᵥ z) = z by simp [g]] at h
  refine ⟨C, U, w, (r, w ⬝ᵥ z), mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [h.eventually (maximizer d hg hp)] with x hx
  obtain ⟨t, ⟨hz, hg⟩, hm⟩ := hx
  obtain ⟨p, e, prop⟩ := attain d hm
  let y := g x + t • v
  refine ⟨((φ y, y), p),
    ⟨hz, fun h => hg p h e, rfl, fun z h => prop _ _ _ (hc _ (interior_subset hz) _ h)⟩, ?_⟩
  have e' : w ⬝ᵥ y = x.2 := by
    simp only [y, g, dotProduct_add, dotProduct_smul, smul_eq_mul, ho, mul_zero, add_zero,
      div_mul_cancel₀ _ (dot_pos hw).ne', add_sub_cancel]
  exact Prod.ext e e'

-- Localize without losing interior, via the Baire theorem.

private lemma essential {S : Set Label} {f : Label → ℝ × ℝ}
    (h : (interior (f '' S)).Nonempty) :
    ∃ l ∈ S, ∀ W ∈ 𝓝 l, ¬ IsMeagre (f '' (W ∩ S)) := by
  by_contra! bad
  choose! W hW bad using bad
  obtain ⟨t, ht, hc, cover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (fun x hx => mem_nhdsWithin_of_mem_nhds (hW x hx))
  have meager : IsMeagre (⋃ x ∈ t, f '' (W x ∩ S)) :=
    isMeagre_biUnion hc fun x hx => bad x (ht hx)
  refine not_isMeagre_of_isOpen isOpen_interior h
    (meager.mono (interior_subset.trans ?_))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (cover hx)
  exact mem_iUnion₂.mpr ⟨y, hy, x, ⟨hxy, hx⟩, rfl⟩

/-- The scalar slope gap produces an artificial-ray label surrounded by
enough such labels to fill two dimensions of readout coordinates,
even if there are no regular ties. -/
theorem CutData.fan (d : CutData φ D) (hg : Gap (D z) v r) :
    ∃ C U w, ∃ l ∈ labels φ D C U, ∀ W ∈ 𝓝 l,
      ∃ K, IsCompact K ∧ K ⊆ W ∩ labels φ D C U ∧
        (interior (readout v w '' K)).Nonempty := by
  obtain ⟨C, U, w, h⟩ := filling d hg
  obtain ⟨l, hl, he⟩ := essential h
  refine ⟨C, U, w, l, hl, fun W hw => ?_⟩
  obtain ⟨K, hn, hs, hK⟩ := compact_labels d hl hw
  refine ⟨_, hK, inter_subset_inter_left _ hs, nonempty_iff_ne_empty.mpr fun hempty => ?_⟩
  have hclosed := (hK.image (readout_cont v w)).isClosed
  exact he _ hn (hclosed.isNowhereDense_iff.mpr hempty).isMeagre

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Fan
