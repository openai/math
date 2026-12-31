module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Bounds

/-!
# Bounded distributions

`DB`, `DNear` for distributional bounds and negligibility in a budget.
In particular:

* `DB.of_halo` for countably cofinal budgets;
* `DB.base_compact`: reduce budget to base by increasing the scale;
* `DB.pair_btest` and `DB.halo` for pairing bounds;
* differential algebra like `DB.clm_apply`, `DNear.fderiv`;
* `cb_tiny`: consolidate tiny coefficient errors for such a budget.

For the **base** budget also:

* `DNear.of_test`: given boundedness of (the difference of) distributions,
  to check negligibility just compare each *standard* test against them;
* `Weak.sample_dnear`: convergence as distributions means representatives
  get negligibly close to the distribution;
* `Weak.of_samples`, `Same.of_samples` in the reverse direction;
* `Weak.tends_of_samples`: with function bounds for representatives
  (even just late, locally), get smooth limit.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

section
open SmoothBranching.Extensions Ultra.Extensions
open scoped Ultra.Grow

open Ultra

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasureSpace E]

variable {x : E} {y : Hy E} {u v w : Hy (Sq (E → F))}

/-! ## Local hypotheses on distributions -/

section
omit [MeasureSpace E]

theorem HReps.eventually (h : HReps u x) : ∀ᶠ x' in 𝓝 x, HReps u x' :=
  local_eventually h

theorem HReps.ev (h : HReps u x) (hy : Near (𝓝 x) y) : Ev (Reps u y) :=
  local_ev h hy

theorem HReps.of_ev (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (Reps u y)) : HReps u x :=
  exists_set_of_near _ h

theorem Reps.hreps {u : Sq (E → F)} (h : Reps u x) : HReps u x :=
  .of_ev fun _ hy => hy.ev h.eventually

end

theorem HWeak.eventually (h : HWeak u x) : ∀ᶠ z in 𝓝 x, HWeak u z :=
  local_eventually h

theorem HWeak.ev (h : HWeak u x) (hy : Near (𝓝 x) y) : Ev (Weak u y) :=
  local_ev h hy

theorem HWeak.of_ev (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (Weak u y)) :
    HWeak u x :=
  exists_set_of_near _ h

theorem Weak.hweak {u : Sq (E → F)} (h : Weak u x) : HWeak u x :=
  .of_ev fun _ hy => hy.ev h.eventually

theorem HWeak.compact {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, HWeak u x) :
    Ev (∀ x ∈ K, Weak u x) :=
  ev_of_compact hc _ fun x hx _ => (h x hx).ev

theorem HSame.eventually (h : HSame x u v) : ∀ᶠ z in 𝓝 x, HSame z u v :=
  local_eventually h

theorem HSame.ev (h : HSame x u v) (hy : Near (𝓝 x) y) : Ev (Same y u v) :=
  local_ev (p := fun y => Same y u v) h hy

theorem HSame.of_ev (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (Same y u v)) :
    HSame x u v :=
  exists_set_of_near _ h

theorem Same.hsame {u v : Sq (E → F)} (h : Same x u v) : HSame x u v :=
  .of_ev fun _ hy => hy.ev h.eventually

theorem HSame.compact {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, HSame x u v) :
    Ev (∀ x ∈ K, Same x u v) :=
  ev_of_compact hc _ fun x hx _ => (h x hx).ev

theorem HSmooth.eventually (h : HSmooth u x) : ∀ᶠ z in 𝓝 x, HSmooth u z :=
  local_eventually h

theorem HSmooth.ev (h : HSmooth u x) (hy : Near (𝓝 x) y) : Ev (Smooth u y) :=
  local_ev h hy

theorem HSmooth.of_ev (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (Smooth u y)) :
    HSmooth u x :=
  exists_set_of_near _ h

theorem Smooth.hsmooth {u : Sq (E → F)} (h : Smooth u x) : HSmooth u x :=
  .of_ev fun _ hy => hy.ev h.eventually

theorem HSmooth.compact {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, HSmooth u x) :
    Ev (∀ x ∈ K, Smooth u x) :=
  ev_of_compact hc _ fun x hx _ => (h x hx).ev

theorem HWeak.reps (h : HWeak u x) : HReps u x :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.reps

theorem HSame.of_eq (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (∀ [RIdx], u y = v y)) :
    HSame x u v :=
  .of_ev fun _ hy => (ev_nhds_of_near (fun y => ∀ [RIdx], u y = v y) h hy).mono
    fun p => .of_eq p

theorem HSame.of_forall (h : Ev (∀ [RIdx], ∀ y, u y = v y)) : HSame x u v :=
  .of_ev fun _ _ => h.mono fun p => .of_forall p

theorem HSame.rfl : HSame x u u := .of_forall (.of_forall fun _ => Eq.refl _)

theorem HSame.symm (h : HSame x u v) : HSame x v u :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.symm

theorem HSame.weak_sub (h : HSame x u v) : HWeak (u - v) x :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.weak_sub

theorem HWeak.zero : HWeak (F := F) 0 x := Weak.zero.hweak

theorem HSm.hweak {f : Hy (E → F)} (h : HSm f x) : HWeak f x :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.weak

theorem HWeak.neg (h : HWeak u x) : HWeak (-u) x :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.neg

variable [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E]

theorem HWeak.fderiv (h : HWeak u x) : HWeak (fderiv ℝ u) x :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.fderiv

variable {u' v' : Hy (Sq (E → F))} {L : Hy (E → F →L[ℝ] G)}

theorem HSame.trans (h : HSame x u v) (g : HSame x v w) :
    HSame x u w :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.trans p.2

theorem HSame.weak (h : HSame x u v) (g : HWeak v x) :
    HWeak u x :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.weak p.2

theorem HWeak.add (h : HWeak u x) (g : HWeak v x) :
    HWeak (u + v) x :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.add p.2

theorem HWeak.sub (h : HWeak u x) (g : HWeak v x) :
    HWeak (u - v) x :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.sub p.2

theorem HSame.add (h : HSame x u v) (g : HSame x u' v') :
    HSame x (u + u') (v + v') :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.add p.2

theorem HSame.sub (h : HSame x u v) (g : HSame x u' v') :
    HSame x (u - u') (v - v') :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.sub p.2

theorem HWeak.clm_apply (h : HWeak u x) (g : HSm L x) :
    HWeak (fun z => L z (u z)) x :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.clm_apply p.2

theorem HSame.clm_apply (h : HSame x u v) (g : HSm L x) :
    HSame x (fun z => L z (u z)) (fun z => L z (v z)) :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.clm_apply p.2

theorem HSame.fderiv (h : HSame x u v) (g : HReps v x) :
    HSame x (fderiv ℝ u) (fderiv ℝ v) :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.fderiv p.2

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem HaloTest.ev_on {a : Hy (E → F)} (ha : HaloTest a x) {p : Hy (E → Prop)}
    (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (p y)) :
    Ev (∀ y ∈ tsupport a, p y) :=
  ev_forall.mpr fun y => ev_imp.mpr fun hy => h y (ha.near_of_mem hy)

section
omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E]

omit [MeasureSpace E] in
theorem HaloTest.ev_test {a : Hy (E → F)} (ha : HaloTest a x) :
    Ev (Test a (tsupport a)) :=
  (ha.support _ univ_mem).mono fun h => h.tsupp

variable {a : Hy (E → G)}

theorem HWeak.on (h : HWeak u x) (ha : HaloTest a x) :
    Ev (∀ y ∈ tsupport a, Weak u y) :=
  ha.ev_on fun _ => h.ev

theorem HSame.on (h : HSame x u v) (ha : HaloTest a x) :
    Ev (∀ y ∈ tsupport a, Same y u v) :=
  ha.ev_on fun _ => h.ev

end

/-! ## Criteria -/

variable {b : Budget} {r R : Hy ℝ}

section
omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E]

namespace DB

theorem eventually (h : DB b u x r) : ∀ᶠ y in 𝓝 x, DB b u y r := by
  obtain ⟨s, hs, hb⟩ := h.localBound
  filter_upwards [h.hweak.eventually, eventually_mem_nhds_iff.mpr hs] with y g hy
  exact ⟨g, s, hy, hb⟩

theorem mono (h : DB b u x r) (g : r ≲[b] R) : DB b u x R := by
  obtain ⟨_, hs, _, _, hC, hb⟩ := h.localBound
  exact ⟨h.hweak, _, hs, _, _, hC.trans g, hb⟩

theorem mono_budget (h : DB b u x r) {c} (g : b ≤ c) : DB c u x r := by
  obtain ⟨_, hs, _, _, hC, hb⟩ := h.localBound
  exact ⟨h.hweak, _, hs, _, _, hC.mono g, hb⟩

theorem of_base (h : DB .base u x r) (g : r ≲[b] R) : DB b u x R :=
  (h.mono_budget (Budget.base_le b)).mono g

theorem base (h : DB b u x r) : ∃ d : Hy ℝ, d ≲[b] r ∧ DB .base u x d := by
  obtain ⟨_, hs, _, _, hC, hb⟩ := h.localBound
  exact ⟨_, hC, h.hweak, _, hs, _, _, Budget.Bound.refl _, hb⟩

theorem base_compact {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, DB b u x r) :
    ∃ d : Hy ℝ, d ≲[b] r ∧ ∀ x ∈ K, DB .base u x d :=
  common_scale_compact (p := DB .base u) (adm := fun d => d ≲[b] r) hc
     ⟨r, Budget.Bound.refl _⟩ (fun _ _ _ p g => p.mono (Budget.of_bound _ g))
    (fun x hx => by obtain ⟨_, hd, hg⟩ := (h x hx).base; exact ⟨_, hd, hg.eventually⟩)

end DB

end

namespace DB

/-- Check DB just on smooth bounded tests concentrating on the halo.
The budget must have countable cofinality (e.g. base or polynomial). -/
theorem of_halo (hb : DCountable b) (hw : HWeak u x)
    (h : ∀ a : Hy (E → F →L[ℝ] ℝ), HaloTest a x → ‖pair u a‖ ≲[b] r) :
    DB b u x r := by
  refine ⟨hw, ?_⟩
  obtain ⟨_, hs, g⟩ := hw
  exact testBound_of_near hb hs (g.mono fun p _ => pair_smul p)
    (fun a ha hg => h a ⟨ha, hg⟩)

theorem bound_compact {K : Set E} (hc : IsCompact K) (h : ∀ x ∈ K, DB b u x r) :
    ∃ k, ∃ C : Hy ℝ, C ≲[b] r ∧ Ev (TestBound (pair (G := ℝ) u) K k C) := by
  obtain ⟨d, hd, g⟩ := base_compact hc h
  have hw := HWeak.compact hc (fun x hx => (g x hx).hweak)
  obtain ⟨_, _, hC, hb⟩ := testBound_compact hc (L := pair (G := ℝ) u) .base
    (hw.mono fun p _ _ => pair_add p)
    (hw.mono fun p _ => pair_smul p) (fun x hx => (g x hx).localBound)
  exact ⟨_, _, (hC.mono (Budget.base_le _)).trans hd, hb⟩

section

variable [FiniteDimensional ℝ G] {a : Hy (E → F →L[ℝ] G)} {s K : Set E}

theorem bound_compact_vector (hc : IsCompact K) (h : ∀ x ∈ K, DB b u x r) :
    ∃ k, ∃ C : Hy ℝ, C ≲[b] r ∧ Ev (TestBound (pair (G := G) u) K k C) := by
  obtain ⟨k, _, hC, hb⟩ := bound_compact hc h
  refine ⟨k, _, hC, ?_⟩
  filter_upwards [hb, HWeak.compact hc (fun x hx => (h x hx).hweak)]
    with _ hb hw using hb.pair_vector hw

theorem pair_bound (hc : IsCompact K) (h : ∀ x ∈ K, DB b u x r)
    (ha : Ev (Test a K))
    (hb : ∀ y : Hy E, Ev (y ∈ K) → ∀ k, jnorm k a y ≲[b] R) :
    ‖pair u a‖ ≲[b] r * R := by
  obtain ⟨_, _, hC, g⟩ := bound_compact_vector (G := G) hc h
  exact (bound_of_testBound_on g ha fun y hy => hb y hy _).trans
    (hC.mul (Budget.Bound.refl R))

theorem pair_cb (hc : IsCompact K) (h : ∀ x ∈ K, DB b u x r)
    (hs : Ev (Function.support a ⊆ K)) (ha : ∀ x ∈ K, CB b a x R) :
    ‖pair u a‖ ≲[b] r * R :=
  pair_bound hc h (ev_test hc hs fun x hx => (ha x hx).hsm)
    fun _ hy k => ((CB.sjet_compact hc ha hy).jet k).bound

theorem pair_btest (h : ∀ x ∈ s, DB b u x r) (ha : BTest a s) :
    ‖pair u a‖ ≲[b] r := by
  obtain ⟨_, hc, hs, he⟩ := ha.support
  simpa only [mul_one] using pair_bound hc (fun x hx => h x (hs hx)) he
    (fun y _ k => b.of_bound (ha.bound y k))

theorem halo (h : DB b u x r) (ha : HaloTest a x) :
    ‖pair u a‖ ≲[b] r :=
  pair_btest (fun _ p => p) (ha.btest h.eventually)

end

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] in
/-- Reduce scale-linear bounds to the base budget. -/
theorem via_base {v : Hy (Sq (E → G))} (h : DB b u x r)
    (g : ∀ d : Hy ℝ, DB .base u x d → DB .base v x d) :
    DB b v x r := by
  obtain ⟨d, hd, h⟩ := h.base
  exact (g d h).of_base hd

end DB

theorem Weak.db [FiniteDimensional ℝ F] {u : Sq (E → F)} (h : Weak u x) :
    DB .base u x 1 :=
  .of_halo .base h.hweak fun _ ha => Budget.of_bound _
    ((ha.btest h.eventually).bound_continuous (continuousTest_pair fun _ p => p))

theorem HSame.db (h : HSame x u v) (hv : DB b v x r) :
    DB b u x r :=
  hv.via_base fun _ hv => .of_halo .base (h.weak hv.hweak) fun _ ha =>
    bd_congr (by
      filter_upwards [h.on ha, hv.hweak.on ha, ha.ev_test]
        with _ h g ha using pair_congr h g ha) (hv.halo ha)

namespace DB

theorem congr (h : DB b u x r)
    (e : ∀ y : Hy E, Near (𝓝 x) y → Ev (∀ [RIdx], v y = u y)) :
    DB b v x r :=
  (HSame.of_eq e).db h

omit [BorelSpace E] in
theorem of_values {f : Hy (E → F)} (hf : HSm f x)
    (h : ∀ᶠ z in 𝓝 x, ∀ y : Hy E, Near (𝓝 z) y → ‖f y‖ ≲[b] r) :
    DB b f x r := by
  obtain ⟨K, ⟨hn, hc⟩, hz⟩ := (compact_basis_nhds x).mem_iff.mp h
  obtain ⟨M, hM, he⟩ := exists_uniform_cost (· ∈ K) (fun y => ‖f y‖)
    (b := b) (r := r) (fun y hy => by
      obtain ⟨_, hx, hy⟩ := hc.exists_near hy
      exact hz hx y hy)
  refine ⟨hf.hweak, K, hn, 0, M * volume.real K, ?_, ?_⟩
  · simpa only [mul_one] using hM.mul (b.of_bound (Bound.const (volume.real K)))
  · filter_upwards [he] with _ he
    rw [show pair (G := ℝ) f = eval f from funext (pair_const f)]
    exact testBound_eval hc ((abs_nonneg _).trans (he x (mem_of_mem_nhds hn)))
      (fun y hy => (le_abs_self _).trans (he y hy))

end DB

omit [BorelSpace E] in
theorem CB.db {f : Hy (E → F)} (h : CB b f x r) : DB b f x r :=
  .of_values h.hsm (h.eventually.mono fun _ p _ => p.val)

/-! ## Algebra -/

namespace DB

omit [BorelSpace E] in
theorem zero : DB b (F := F) 0 x r :=
  CB.zero.db

theorem add (h : DB b u x r) (g : DB b v x r) : DB b (u + v) x r := by
  have aux (d : Hy ℝ) (hd : d ≲[b] r) (h : DB .base u x d) (g : DB .base v x d) :
      DB b (u + v) x r := by
    refine of_base (of_halo .base (h.hweak.add g.hweak) (fun _ ha => ?_)) hd
    refine bd_congr ?_ (bd_add (h.halo ha) (g.halo ha))
    filter_upwards [h.hweak.on ha, g.hweak.on ha, ha.ev_test] with _ h g ha using add_pair h g ha
  obtain ⟨c, hc, h⟩ := h.base
  obtain ⟨d, hd, g⟩ := g.base
  rcases bound_total c d with e|e
  · exact aux d hd (h.mono (Budget.of_bound _ e)) g
  · exact aux c hc h (g.mono (Budget.of_bound _ e))

theorem clm_apply (h : DB b u x r) (hL : CB b L x R) :
    DB b (fun z => L z (u z)) x (R * r) := by
  obtain ⟨K, ⟨hn, hc⟩, hx⟩ :=
    (compact_basis_nhds x).mem_iff.mp (h.eventually.and hL.eventually)
  obtain ⟨k, C, hC, hb⟩ := bound_compact hc (fun _ hx' => (hx hx').1)
  obtain ⟨d, hd, hj⟩ := CB.base_compact hc (fun _ hx' => (hx hx').2) k
  have g : C * d ≲[b] R * r := by simpa only [mul_comm] using hC.mul hd
  refine of_base (of_halo .base (h.hweak.clm_apply hL.hsm) (fun a ha => ?_)) g
  refine bd_congr (.of_forall (clm_apply_pair ..)) (bound_of_testBound_on hb ?_ ?_)
  · filter_upwards [ha.support K hn, HSm.compact hc (fun _ hx' => (hx hx').2.hsm)]
      with _ ha hl using ha.clm_comp hl
  · intro y hy
    have hg := ((ha.btest hn).sjet y).jet k
    have hg' := JetAt.bilinear (.compL ℝ F G ℝ) hg (hj y hy) (.const _)
    simp only [one_mul] at hg'
    exact hg'.bound

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] in
theorem one_mul (h : DB b u x (1 * r)) : DB b u x r := by
  simpa only [_root_.one_mul] using h

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] in
theorem mul_one (h : DB b u x (r * 1)) : DB b u x r := by
  simpa only [_root_.mul_one] using h

theorem clm (h : DB b u x r) (ℓ : F →L[ℝ] G) :
    DB b (fun z => ℓ (u z)) x r :=
  (h.clm_apply (.const (b.of_bound (Bound.const _)))).one_mul

theorem bilinear (h : DB b u x r) {f : Hy (E → G)} (hg : CB b f x R)
    (B : G →L[ℝ] F →L[ℝ] H) :
    DB b (fun z => B (f z) (u z)) x (R * r) :=
  h.clm_apply (hg.clm B)

theorem smul (h : DB b u x r) {f : Hy (E → ℝ)} (hg : CB b f x R) :
    DB b (fun z => f z • u z) x (R * r) :=
  h.bilinear hg (.lsmul ℝ ℝ)

theorem const_smul (h : DB b u x r) {c : Hy ℝ} (hc : c ≲[b] R) :
    DB b (c • u) x (R * r) :=
  h.smul (.const (by ugrow [hc]))

theorem neg (h : DB b u x r) : DB b (-u) x r :=
  h.clm (-.id ℝ F)

theorem sub (h : DB b u x r) (g : DB b v x r) : DB b (u - v) x r := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem sum {ι : Type} {s : Finset ι} {f : Hy (Sq (ι → E → F))}
    (hf : ∀ i ∈ s, DB b (f i) x r) :
    DB b (fun y => ∑ i ∈ s, f i y) x r := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact DB.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih (fun _ h => hf _ (Finset.mem_insert_of_mem h)))

theorem prodMk {v : Hy (Sq (E → G))} (h : DB b u x r) (g : DB b v x r) :
    DB b (fun y => (u y, v y)) x r := by
  simpa only [Pi.add_def, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, zero_add, add_zero] using
    (h.clm (.inl _ _ G)).add (g.clm (.inr _ F _))

theorem pi {ι : Type} [Fintype ι] {u : Hy (Sq (E → ι → F))}
    (h : ∀ i, DB b (fun y => u y i) x r) : DB b u x r := by
  classical
  have g : DB b (fun y => ∑ i, Pi.single i (u y i)) x r :=
    DB.sum fun i _ => (h i).clm (.single _ (fun _ => F) i)
  simpa only [Finset.univ_sum_single] using g

theorem of_apply [FiniteDimensional ℝ G] {u : Hy (Sq (E → G →L[ℝ] F))}
    (h : ∀ y, DB b (fun z => u z y) x r) : DB b u x r := by
  obtain ⟨n, e, C, g⟩ := clm_frame G F
  have hw : DB b (fun z => ∑ i, C i (u z (e i))) x r :=
    DB.sum (f := fun i z => C i (u z (e i))) (fun i _ => (h (e i)).clm (C i))
  simpa only [g] using hw

theorem of_dual [FiniteDimensional ℝ F]
    (h : ∀ l : F →L[ℝ] ℝ, DB b (fun z => l (u z)) x r) :
    DB b u x r := by
  obtain ⟨n, e, l, g⟩ := exists_frame F
  have hw : DB b (fun z => ∑ i, l i (u z) • e i) x r :=
    DB.sum (f := fun i z => l i (u z) • e i)
      fun i _ => (h (l i)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (e i))
  simpa only [g] using hw

theorem fderiv_apply (h : DB b u x r) (v : E) : DB b (fun z => fderiv ℝ u z v) x r := by
  have hw : HWeak (fun z => fderiv ℝ u z v) x :=
    .of_ev fun _ hy => (h.hweak.ev hy).mono fun p => p.fderiv_apply v
  refine h.via_base fun _ h => .of_halo .base hw fun a ha => ?_
  have hg : HaloTest (fun z => fderiv ℝ a z v) x :=
    ha.fderiv.clm (.apply ℝ _ v)
  refine bd_congr (v := -pair u (fun z => fderiv ℝ a z v)) ?_ ?_
  · filter_upwards [h.hweak.on ha, ha.ev_test] with _ h ha using fderiv_apply_pair h ha v
  · simp only [norm_neg]
    exact h.halo hg

theorem fderiv (h : DB b u x r) : DB b (fderiv ℝ u) x r :=
  .of_apply h.fderiv_apply

end DB

section

variable {I : Type} [Fintype I] {u : Hy (Sq (E → I → ℝ))} {a : Hy (E → I → ℝ)}

theorem DB.of_dot (hb : DCountable b) (hw : HWeak u x)
    (h : ∀ a : Hy (E → I → ℝ), HaloTest a x → ‖dotPair u a‖ ≲[b] r) :
    DB b u x r :=
  .of_halo hb hw fun _ ha => by simpa only [dotPair_undual] using h _ ha.undual

theorem DB.dot_halo (h : DB b u x r) (ha : HaloTest a x) :
    ‖dotPair u a‖ ≲[b] r := by
  simp only [dotPair_eq]
  exact h.halo ha.dual

theorem DB.dot_btest {s : Set E} (h : ∀ x ∈ s, DB b u x r) (ha : BTest a s) :
    ‖dotPair u a‖ ≲[b] r := by
  simp only [dotPair_eq]
  exact DB.pair_btest h ha.dual

end

/-! ## Strong negligibility -/

namespace DNear

section
omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E]

theorem eventually (h : u ≈ᵈ[b, x] v) : ∀ᶠ y in 𝓝 x, u ≈ᵈ[b, y] v := by
  obtain ⟨_, hd, g⟩ := h
  exact g.eventually.mono fun _ p => ⟨_, hd, p⟩

theorem base (h : u ≈ᵈ[b, x] v) :
    ∃ d : Hy ℝ, d ≺[b] 1 ∧ DB .base (u - v) x d := by
  obtain ⟨_, hd, g⟩ := h
  obtain ⟨_, hc, g⟩ := g.base
  exact ⟨_, fun p => hd (p.trans hc), g⟩

theorem mono {c} (h : u ≈ᵈ[b, x] v) (hc : c ≤ b) :
    u ≈ᵈ[c, x] v := by
  obtain ⟨_, hd, g⟩ := h.base
  exact ⟨_, fun p => hd (p.mono hc), g.mono_budget (Budget.base_le _)⟩

theorem db_sub (h : u ≈ᵈ[b, x] v) : DB b (u - v) x 1 := by
  obtain ⟨_, hd, g⟩ := h
  exact g.mono hd.bound

theorem compact {K : Set E} (hc : IsCompact K) (h : ∀ x ∈ K, u ≈ᵈ[b, x] v) :
    ∃ d : Hy ℝ, d ≺[b] 1 ∧ ∀ x ∈ K, DB .base (u - v) x d :=
  common_scale_compact (adm := fun d => d ≺[b] 1) (p := DB .base (u - v)) hc
    ⟨0, by ugrow []⟩
    (fun _ _ _ g e => g.mono (Budget.of_bound _ e))
    (fun x hx => by obtain ⟨_, hd, g⟩ := (h x hx).base; exact ⟨_, hd, g.eventually⟩)

end

theorem db (h : u ≈ᵈ[b, x] v) (g : DB b v x 1) : DB b u x 1 := by
  simpa only [sub_add_cancel] using h.db_sub.add g

theorem hweak (h : u ≈ᵈ[b, x] v) (g : HWeak v x) : HWeak u x := by
  simpa only [sub_add_cancel] using h.db_sub.hweak.add g

end DNear

theorem HSame.dnear (h : HSame x u v) : u ≈ᵈ[b, x] v := by
  have g : HSame x (u - v) 0 := by simpa only [sub_self] using h.sub (.rfl (u := v))
  exact ⟨0, by ugrow [], g.db .zero⟩

namespace DNear

theorem rfl : u ≈ᵈ[b, x] u := HSame.rfl.dnear

theorem of_eq (h : ∀ y : Hy E, Near (𝓝 x) y → Ev (∀ [RIdx], u y = v y)) :
    u ≈ᵈ[b, x] v :=
  (HSame.of_eq h).dnear

theorem of_forall (h : Ev (∀ [RIdx], ∀ y, u y = v y)) : u ≈ᵈ[b, x] v :=
  (HSame.of_forall h).dnear

theorem congr_sub (h : u ≈ᵈ[b, x] v)
    (e : ∀ y : Hy E, Near (𝓝 x) y → Ev (∀ [RIdx], u' y - v' y = u y - v y)) :
    u' ≈ᵈ[b, x] v' := by
  obtain ⟨_, hd, g⟩ := h
  exact ⟨_, hd, g.congr e⟩

theorem symm (h : u ≈ᵈ[b, x] v) : v ≈ᵈ[b, x] u := by
  obtain ⟨_, hd, g⟩ := h
  exact ⟨_, hd, by simpa only [neg_sub] using g.neg⟩

theorem neg (h : u ≈ᵈ[b, x] v) : -u ≈ᵈ[b, x] -v :=
  h.symm.congr_sub fun _ _ => .of_forall (neg_sub_neg ..)

theorem add (h : u ≈ᵈ[b, x] v) (g : u' ≈ᵈ[b, x] v') :
    u + u' ≈ᵈ[b, x] v + v' := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, g⟩ := g
  rcases bound_total c d with e|e
  · exact ⟨_, hd, by simpa only [add_sub_add_comm] using (h.mono (b.of_bound e)).add g⟩
  · exact ⟨_, hc, by simpa only [add_sub_add_comm] using h.add (g.mono (b.of_bound e))⟩

theorem sub (h : u ≈ᵈ[b, x] v) (g : u' ≈ᵈ[b, x] v') :
    u - u' ≈ᵈ[b, x] v - v' := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem trans (h : u ≈ᵈ[b, x] v) (g : v ≈ᵈ[b, x] w) :
    u ≈ᵈ[b, x] w :=
  (h.add g).congr_sub fun _ _ => .of_forall (by simp [add_sub_add_comm])

instance : Trans (@DNear E F _ _ _ _ _ b x) (@DNear E F _ _ _ _ _ b x) (@DNear E F _ _ _ _ _ b x) :=
  ⟨DNear.trans⟩

theorem clm_apply (h : u ≈ᵈ[b, x] v) (hL : CB b L x 1) :
    (fun z => L z (u z)) ≈ᵈ[b, x] (fun z => L z (v z)) := by
  obtain ⟨_, hd, h⟩ := h
  exact ⟨_, hd, (h.clm_apply hL).one_mul.congr fun _ _ => .of_forall (map_sub _ _ _).symm⟩

theorem clm (h : u ≈ᵈ[b, x] v) (ℓ : F →L[ℝ] G) :
    (fun z => ℓ (u z)) ≈ᵈ[b, x] (fun z => ℓ (v z)) :=
  h.clm_apply (.const (b.of_bound (Bound.const _)))

theorem bilinear (h : u ≈ᵈ[b, x] v) {f : Hy (E → G)} (hf : CB b f x 1)
    (B : G →L[ℝ] F →L[ℝ] H) :
    (fun z => B (f z) (u z)) ≈ᵈ[b, x] (fun z => B (f z) (v z)) :=
  h.clm_apply (hf.clm B)

theorem smul (h : u ≈ᵈ[b, x] v) {f : Hy (E → ℝ)} (hf : CB b f x 1) :
    (fun z => f z • u z) ≈ᵈ[b, x] (fun z => f z • v z) :=
  h.bilinear hf (.lsmul ℝ ℝ)

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] in
theorem reps (h : u ≈ᵈ[b, x] v) (g : HReps v x) : HReps u x := by
  refine .of_ev fun _ hy => ?_
  filter_upwards [h.db_sub.hweak.reps.ev hy, g.ev hy] with _ p q
  simpa only [sub_add_cancel] using p.add q

theorem fderiv (h : u ≈ᵈ[b, x] v) (g : HReps v x) :
    fderiv ℝ u ≈ᵈ[b, x] fderiv ℝ v := by
  have hu := h.reps g
  obtain ⟨_, hd, h⟩ := h
  refine ⟨_, hd, h.fderiv.congr fun _ hy => ?_⟩
  filter_upwards [hu.ev hy, g.ev hy] with _ p q _
  exact (fderiv_sub (p.cd.differentiableAt (by simp)) (q.cd.differentiableAt (by simp))).symm

theorem sum {ι : Type} {s : Finset ι} {f g : Hy (Sq (ι → E → F))}
    (hf : ∀ i ∈ s, f i ≈ᵈ[b, x] g i) :
    (fun y => ∑ i ∈ s, f i y) ≈ᵈ[b, x] (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact .rfl
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih (fun _ h => hf _ (Finset.mem_insert_of_mem h)))

theorem prodMk {u' v' : Hy (Sq (E → G))} (h : u ≈ᵈ[b, x] v) (g : u' ≈ᵈ[b, x] v') :
    (fun y => (u y,u' y)) ≈ᵈ[b, x] (fun y => (v y,v' y)) := by
  simpa only [Pi.add_def, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, zero_add, add_zero] using
    (h.clm (.inl _ _ G)).add (g.clm (.inr _ F _))

theorem pi {ι : Type} [Fintype ι] {u v : Hy (Sq (E → ι → F))}
    (h : ∀ i, (fun y => u y i) ≈ᵈ[b, x] (fun y => v y i)) :
    u ≈ᵈ[b, x] v := by
  classical
  have g : (fun y => ∑ i, Pi.single i (u y i)) ≈ᵈ[b, x] (fun y => ∑ i, Pi.single i (v y i)) :=
    DNear.sum fun i _ => (h i).clm (.single _ (fun _ => F) i)
  simpa only [Finset.univ_sum_single] using g

theorem of_apply [FiniteDimensional ℝ G] {u v : Hy (Sq (E → G →L[ℝ] F))}
    (h : ∀ y, (fun z => u z y) ≈ᵈ[b, x] (fun z => v z y)) :
    u ≈ᵈ[b, x] v := by
  obtain ⟨n, e, C, g⟩ := clm_frame G F
  have hw : (fun z => ∑ i, C i (u z (e i))) ≈ᵈ[b, x] (fun z => ∑ i, C i (v z (e i))) :=
    DNear.sum (f := fun i z => C i (u z (e i))) (g := fun i z => C i (v z (e i)))
      (fun i _ => (h (e i)).clm (C i))
  simpa only [g] using hw

end DNear

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] in
theorem DB.dnear (h : DB b u x r) (hr : r ≺[b] 1) :
    u ≈ᵈ[b, x] 0 :=
  ⟨r, hr, by simpa only [sub_zero]⟩

section

variable [FiniteDimensional ℝ G] {a : Hy (E → F →L[ℝ] G)} {K s : Set E}

/-- Stability of pairings against tests with budget growth. -/
theorem DNear.pair_sub_tiny (hc : IsCompact K) (h : ∀ x ∈ K, u ≈ᵈ[b, x] v)
    (ha : Ev (Test a K))
    (hb : ∀ y : Hy E, Ev (y ∈ K) → ∀ k, jnorm k a y ≲[b] 1) :
    ‖pair (u - v) a‖ ≺[b] 1 := by
  obtain ⟨d, hd, g⟩ := DNear.compact hc h
  have e := DB.pair_bound hc (fun x hx => (g x hx).mono_budget (Budget.base_le b)) ha hb
  simp only [mul_one] at e
  exact fun p => hd (p.trans e)

theorem DNear.pair_tiny (hc : IsCompact K) (h : ∀ x ∈ K, u ≈ᵈ[b, x] v)
    (g : ∀ x ∈ K, HWeak v x)
    (ha : Ev (Test a K))
    (hb : ∀ y : Hy E, Ev (y ∈ K) → ∀ k, jnorm k a y ≲[b] 1) :
    ‖pair u a - pair v a‖ ≺[b] 1 := by
  intro p
  refine DNear.pair_sub_tiny hc h ha hb (p.trans (bd_congr ?_ (Budget.Bound.refl _)))
  filter_upwards [ha, HWeak.compact hc g, HWeak.compact hc
    (fun x hx => (h x hx).hweak (g x hx))] with _ ha g h
  exact (sub_pair h g ha).symm

theorem DNear.pair_btest (h : ∀ x ∈ s, u ≈ᵈ[b, x] v)
    (g : ∀ x ∈ s, HWeak v x) (ha : BTest a s) :
    ‖pair u a - pair v a‖ ≺[b] 1 := by
  obtain ⟨_, hc, hs, he⟩ := ha.support
  exact pair_tiny hc (fun x hx => h x (hs hx)) (fun x hx => g x (hs hx)) he
    fun y _ k => b.of_bound (ha.bound y k)

theorem DNear.halo (h : u ≈ᵈ[b, x] v) (g : HWeak v x) (ha : HaloTest a x) :
    ‖pair u a - pair v a‖ ≺[b] 1 :=
  pair_btest (fun _ p => p.1) (fun _ p => p.2) (ha.btest (h.eventually.and g.eventually))

end

/-! ## Coefficients -/

/-- Saturation including a tiny cost constraint. -/
theorem DCountable.sat_tiny {α : Type*} (hb : DCountable b)
    (p : Hy (ℕ → α → Prop)) (g : Hy (α → ℝ))
    (h : ∀ n, ∃ y : Hy α, g y ≺[b] 1 ∧ ∀ k ≤ n, Ev (p k y)) :
    ∃ y : Hy α, g y ≺[b] 1 ∧ ∀ k, Ev (p k y) := by
  obtain ⟨f, hf, cof⟩ := hb
  let q : Hy (ℕ → α → Prop) := fun k y => p k y ∧ |f k * g y| < |(1:ℝ)|
  have step (n : ℕ) : Ev (∃ y, ∀ k ≤ n, q k y) := by
    obtain ⟨y, ht, hy⟩ := h n
    have he : Ev (∀ k ∈ Finset.Iic n, q k y) :=
      (Finset.Iic n).eventually_all.mpr (fun k hk =>
        (hy k (Finset.mem_Iic.mp hk)).and
          (show f k * g y ≺[b] 1 by ugrow [hf k, ht]).strict.lt)
    exact he.mono fun p => ⟨y, fun k hk => p k (Finset.mem_Iic.mpr hk)⟩
  obtain ⟨y, hy⟩ := sat q step
  refine ⟨y, ?_, fun k => (hy k).left⟩
  rintro ⟨c, hc, -, ge⟩
  obtain ⟨k, hk⟩ := cof c (b.bound_one.mpr hc)
  apply ev_const.mp
  filter_upwards [ge, hk, (hy k).right] with _ ge hk lt
  rw [abs_mul] at lt
  exact lt.not_ge (ge.trans
    (mul_le_mul_of_nonneg_right (hk.trans (le_abs_self _)) (abs_nonneg _)))

section
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable {f : Hy (E → F)}

/-- Tiny jets can be made simultaneously tiny. -/
theorem cb_tiny (hb : DCountable b) (hf : HSm f x)
    (h : ∀ᶠ z in 𝓝 x, ∀ y : Hy E, Near (𝓝 z) y → ∀ k, jnorm k f y ≺[b] 1) :
    ∃ d : Hy ℝ, d ≺[b] 1 ∧ CB .base f x d := by
  obtain ⟨K, ⟨hn, hc⟩, hz⟩ := (compact_basis_nhds x).mem_iff.mp h
  let p : Hy (ℕ → ℝ → Prop) := fun k d => ∀ y ∈ K, jnorm k f y ≤ d
  have g (n : ℕ) : ∃ d : Hy ℝ, d ≺[b] 1 ∧ ∀ k ≤ n, Ev (p k d) := by
    obtain ⟨d, hd, -, he⟩ := b.uniform_little (α := E) (· ∈ K) (jnorm n f) (fun _ => 1)
      (fun y hy => by
        obtain ⟨_, hx, hy⟩ := hc.exists_near hy
        exact (hz hx y hy n).little)
    simp only [abs_one, mul_one] at he
    exact ⟨d, hd, fun k hk => he.mono fun he y hy =>
      (jnorm_mono hk).trans ((le_abs_self _).trans (he y hy))⟩
  obtain ⟨d, hd, he⟩ := hb.sat_tiny p id g
  refine ⟨d, hd, hf, K, hn, fun y hy k => .of_le (.of_forall (jnorm_nonneg ..)) ?_⟩
  filter_upwards [hy, he k] with _ hy he using he _ hy

theorem CNear.cb_tiny {f₀ : E → F} (h : CNear f f₀ x) :
    ∃ d : Hy ℝ, d ≺ 1 ∧ CB .base (f - f₀) x d := by
  have g : CNear (f - f₀) 0 x := by simpa only [sub_self] using h.sub h.sm.cnear
  obtain ⟨d, hd, hg⟩ := SmoothBranching.Distr.cb_tiny .base g.hsm
    (g.eventually.mono fun _ p _ hy k => Budget.strict_base.mpr (near_zero_iff.mp
      (by simpa only [jnorm_zero_fun] using p.jnorm k hy)))
  exact ⟨d, hd.strict, hg⟩

end

omit [BorelSpace E] in
theorem CNear.dnear {f : Hy (E → F)} {f₀ : E → F} (h : CNear f f₀ x) :
    f ≈ᵈ[.base, x] f₀ := by
  obtain ⟨d, hd, hg⟩ := h.cb_tiny
  exact ⟨d, Budget.strict_base.mpr hd, hg.db⟩

theorem DNear.clm_apply_var (h : u ≈ᵈ[b, x] v) (g : DB b v x 1) (hL : CB b L x 1)
    {L' : Hy (E → F →L[ℝ] G)} (e : CB b (L - L') x r) (hr : r ≺[b] 1) :
    (fun z => L z (u z)) ≈ᵈ[b, x] (fun z => L' z (v z)) :=
  (h.clm_apply hL).trans ⟨r, hr, (g.clm_apply e).mul_one⟩

theorem DNear.clm_apply_cnear (h : u ≈ᵈ[.base, x] v) (g : DB .base v x 1)
    {L₀} (e : CNear L L₀ x) :
    (fun z => L z (u z)) ≈ᵈ[.base, x] (fun z => L₀ z (v z)) := by
  obtain ⟨_, hd, he⟩ := e.cb_tiny
  exact h.clm_apply_var g e.cb he (Budget.strict_base.mpr hd)

/-! ## Primitive convergence versus DNear in base budget -/

section

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable [FiniteDimensional ℝ F]

theorem exists_near_test {a : Hy (E → F)} {k : ℕ} {K : Set E} (hc : IsCompact K)
    (ha : Ev (Test a K)) (hb : Ev (∀ x, jnorm (k+1) a x ≤ 1)) {ε : ℝ} (hp : 0 < ε) :
    ∃ g : E → F, Test g K ∧ Ev (∀ x, jnorm k (a - g) x ≤ ε) := by
  let f := cshadow a
  have h (x) : TendsCAt k uf @a f x := by
    refine TendsCAt.ascoli (p := ultra) (B := 1) ?_
    have h : ∀ᶠ i in uf, Test (@a i) K ∧ ∀ x, jnorm (k+1) (@a i) x ≤ 1 := ha.and hb
    exact (h.prod_inl _).mono fun _ p =>
      ⟨by simpa using (p.1.cdAt (k := k+1)), p.2 _⟩
  have e : Ev (∀ x ∈ K, jnorm k (f - a) x < ε) := by
    refine ev_of_compact hc _ fun x _ y hy => ?_
    have p := (h x).contDiffAt.tendsCAt.sub (h x)
    have g := hy.index_pair.map (p.tendsto_jnorm (k := k) le_rfl)
    exact g.ev_lt (.const _) (by simpa only [sub_self, jnorm_const, norm_zero] using hp)
  obtain ⟨g, hg, hclose⟩ : ∃ g, Test g K ∧ ∀ x ∈ K, jnorm k (f - g) x < ε :=
    ev_const.mp ((ha.and e).mono fun p => ⟨a, p⟩)
  have q : Ev (∀ x ∈ K, jnorm k (a - g) x < ε) := by
    refine ev_of_compact hc _ fun x hx y hy => ?_
    have p := (h x).sub hg.cdAt.tendsCAt
    have hn := hy.index_pair.map (p.tendsto_jnorm (k := k) le_rfl)
    exact hn.ev_lt (.const _) (hclose x hx)
  refine ⟨g, hg, ?_⟩
  filter_upwards [ha, q] with _ ha q x
  by_cases hx : x ∈ K
  · exact (q x hx).le
  · rw [(ha.sub hg).jnorm_zero _ hx]
    exact hp.le

theorem testBound_vanish {L : Hy ((E → F) → G)} {k : ℕ} {K : Set E} (hc : IsCompact K)
    {C : ℝ} (hl : Ev (ContinuousTest L K)) (hb : Ev (TestBound L K k C))
    (h : ∀ g : E → F, Test g K → Near (𝓝 0) (L g)) :
    ∃ d : Hy ℝ, d ≺ 1 ∧ Ev (TestBound L K (k+1) d) := by
  have hn : 0 ≤ C := ev_const.mp (hb.mono fun p => p.nonneg)
  have small (a : Hy (E → F))
      (ha : Ev (Test a K ∧ ∀ x, jnorm (k+1) a x ≤ 1)) :
      ‖L a‖ ≺₀[Budget.base] 1 := by
    refine (Budget.strict_base.mpr (near_zero_iff.mp ?_)).little
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hp => ?_
    change Ev (‖‖L a‖‖ < ε)
    have dp : 0 < ε / 2 / (C+1) := by positivity
    obtain ⟨g, hg, he⟩ := exists_near_test hc ha.left ha.right dp
    have hg' : Ev (‖L g‖ < ε / 2) := (h g hg).norm.ev_lt (.const _) (by rw [norm_zero]; positivity)
    filter_upwards [hl, hb, ha.left, he, hg'] with _ hl hb ha he hg'
    have ht : ‖L a - L g‖ ≤ ε / 2 := by
      rw [← hl.sub ha hg]
      refine (hb (ha.sub hg) he).trans ?_
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    rw [norm_norm, ← sub_add_cancel (L a) (L g)]
    exact (norm_add_le ..).trans_lt
      ((add_lt_add_of_le_of_lt ht hg').trans_eq (add_halves _))
  obtain ⟨d, hd, -, he⟩ := Budget.base.uniform_little
    (α := E → F) (fun a => Test a K ∧ ∀ x, jnorm (k+1) a x ≤ 1) (fun a => ‖L a‖) (fun _ => 1) small
  refine ⟨d, hd.strict, ?_⟩
  filter_upwards [he, hl] with _ he hl
  by_contra g
  obtain ⟨a, ha, h1, hg⟩ := exists_bad_test hl.smul g zero_lt_one
  exact hg.not_ge ((le_abs_self _).trans (by simpa only [abs_one] using he a ⟨ha, h1⟩))

end

section

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem DB.bound_std {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, DB .base u x 1) :
    ∃ k, ∃ C : ℝ, Ev (TestBound (pair (G := ℝ) u) K k C) := by
  obtain ⟨k, _, hC, hb⟩ := DB.bound_compact hc h
  obtain ⟨C, -, he⟩ := Budget.bound_base.mp hC
  refine ⟨k, C, ?_⟩
  filter_upwards [hb, he] with _ hb he
  rw [abs_one, _root_.mul_one] at he
  exact hb.le le_rfl ((le_abs_self _).trans he)

/-- For the base budget, given boundedness, it suffices to test convergence
against each fixed test individually. -/
theorem DNear.of_test {s} (hs : s ∈ 𝓝 x) (h : DB .base (u - v) x 1)
    (p : ∀ a : E → F →L[ℝ] ℝ, Test a s → Near (𝓝 0) (pair (u - v) a)) :
    u ≈ᵈ[.base, x] v := by
  obtain ⟨K, ⟨hn, hc⟩, hx⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem hs h.eventually)
  obtain ⟨k, _, hb⟩ := DB.bound_std hc fun _ hx' => (hx hx').2
  obtain ⟨d, hd, g⟩ := testBound_vanish hc
    ((HWeak.compact hc (fun _ hx' => (hx hx').2.hweak)).mono fun p => continuousTest_pair p) hb
    (fun a ha => p a (ha.mono fun _ hx' => (hx hx').1))
  exact ⟨d, Budget.strict_base.mpr hd, h.hweak, K, hn, k+1, d, Budget.Bound.refl _, g⟩

theorem DNear.of_pair {s} (hs : s ∈ 𝓝 x)
    (h : DB .base u x 1) (g : DB .base v x 1)
    (p : ∀ a : E → F →L[ℝ] ℝ, Test a s → Near (𝓝 0) (pair u a - pair v a)) :
    u ≈ᵈ[.base, x] v := by
  refine .of_test (inter_mem hs (h.eventually.and g.eventually)) (h.sub g)
    fun a ha => (p a (ha.mono inter_subset_left)).congr ?_
  filter_upwards [HWeak.compact ha.compact (fun _ hx => (ha.support hx).2.1.hweak),
    HWeak.compact ha.compact (fun _ hx => (ha.support hx).2.2.hweak)] with _ h g
  exact (sub_pair h g ha.tsupp).symm

theorem DNear.of_btest {s} (hs : s ∈ 𝓝 x) (hw : HWeak (u - v) x)
    (p : ∀ a : Hy (E → F →L[ℝ] ℝ), BTest a s → Near (𝓝 0) (pair (u - v) a)) :
    u ≈ᵈ[.base, x] v :=
  .of_test hs (.of_halo .base hw fun a ha =>
    Budget.of_bound _ (bound_near (p a (ha.btest hs)).norm))
    fun a ha => p a ha.btest

end

section

variable {f g : Hy (E → F)}

theorem DB.eval_halo [FiniteDimensional ℝ G] (h : DB b f x r)
    {a : Hy (E → F →L[ℝ] G)} (ha : HaloTest a x) :
    ‖eval f a‖ ≲[b] r :=
  bd_congr (.of_forall (pair_const ..).symm) (h.halo ha)

theorem DB.of_eval (hb : DCountable b) (hf : HSm f x)
    (h : ∀ a : Hy (E → F →L[ℝ] ℝ), HaloTest a x → ‖eval f a‖ ≲[b] r) :
    DB b f x r :=
  .of_halo hb hf.hweak fun a ha => bd_congr (.of_forall (pair_const ..)) (h a ha)

theorem DNear.of_eval [FiniteDimensional ℝ F] {s} (hs : s ∈ 𝓝 x)
    (h : DB .base (f - g) x 1)
    (p : ∀ a : E → F →L[ℝ] ℝ, Test a s → Near (𝓝 0) (eval (f - g) a)) :
    f ≈ᵈ[.base, x] g :=
  .of_test hs h fun a ha => (p a ha).congr (.of_forall (pair_const ..).symm)

theorem DNear.eval_sub [FiniteDimensional ℝ G] {s}
    (h : ∀ x ∈ s, f ≈ᵈ[.base, x] g)
    {a : Hy (E → F →L[ℝ] G)} (ha : BTest a s) :
    Near (𝓝 0) (eval (f - g) a) := by
  obtain ⟨_, hc, hs, he⟩ := ha.support
  have p := pair_sub_tiny hc (fun x hx => h x (hs hx)) he
    (fun y _ k => Budget.of_bound _ (ha.bound y k))
  simp only [pair_const] at p
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr p.strict)

end

/-! ## Representatives -/

instance : tail.IsCountablyGenerated := by unfold tail; infer_instance

/-- Read a representative by index. `sample u i` is like `@u i` but
doesn't block implicit lambda insertion. -/
abbrev sample {α : Sort*} (u : Sq α) (i : RIdx) : α := @u i

section

variable {u v : Sq (E → F)} {i : Hy RIdx}

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem Reps.sample_hsm (h : Reps u x) (i : Hy RIdx) : HSm (sample u i) x :=
  .of_ev fun _ hy => (hy.ev h.eventually).mono fun p => @Reps.sm _ _ _ _ _ _ _ _ p i

theorem Weak.sample_db [FiniteDimensional ℝ F] (h : Weak u x) (i : Hy RIdx) :
    DB .base (sample u i) x 1 := by
  obtain ⟨K, ⟨hn, hc⟩, hw⟩ := (compact_basis_nhds x).mem_iff.mp h.eventually
  obtain ⟨k, C, hb⟩ := testBound_reps (G := ℝ) hc hw
  refine ⟨(h.reps.sample_hsm i).hweak, K, hn, k, C, Budget.of_bound _ (Bound.const _),
    .of_forall (fun [_] => ?_)⟩
  rw [show pair (G := ℝ) (sample u i) = eval (sample u i) from funext (pair_const _)]
  exact @hb i

theorem Weak.sample_dnear [FiniteDimensional ℝ F] (h : Weak u x) (hi : Near tail i) :
    sample u i ≈ᵈ[.base, x] u := by
  refine .of_pair h.eventually (h.sample_db i) h.db fun a ha => ?_
  have p := hi.map (conv_pair (fun _ hx => hx) ha).tendsto
  simp only [pair_const]
  simpa only [sub_self] using p.sub (.const (pair u a))

theorem Same.sample_dnear [FiniteDimensional ℝ F] (h : u =ᵈ[x] v) (hi : Near tail i) :
    sample u i ≈ᵈ[.base, x] sample v i :=
  ((h.weak_sub.sample_dnear hi).trans (by
    have g := (h.sub (.rfl (u := v))).hsame.dnear (b := .base)
    simpa only [sub_self] using g : (u - v) ≈ᵈ[.base, x] 0)).congr_sub
      (fun _ _ => .of_forall (sub_zero _).symm)

theorem Weak.of_samples (hu : Reps u x)
    (h : ∀ᶠ y in 𝓝 x, ∀ i j : Hy RIdx, Near tail i → Near tail j →
      sample u i ≈ᵈ[.base, y] sample u j) : Weak u x := by
  refine ⟨hu, _, h.and hu.eventually, fun a ha => ?_⟩
  refine cauchy_map_iff_exists_tendsto.mp (cauchy_map_iff.mpr ⟨inferInstance, ?_⟩)
  rw [uniformity_eq_comap_nhds_zero_swapped]
  refine tendsto_comap_iff.mpr (tendsto_iff_near.mpr fun i hi => ?_)
  refine (DNear.eval_sub (fun _ hy => hy.1 _ _ (hi.map tendsto_fst)
    (hi.map tendsto_snd)) ha.btest).congr (.of_forall ?_)
  intro _
  exact sub_eval (fun _ hy => @Reps.sm _ _ _ _ _ _ _ _ hy.2 i.1)
    (fun _ hy => @Reps.sm _ _ _ _ _ _ _ _ hy.2 i.2) ha

theorem Same.of_samples (hu : Reps (u - v) x)
    (h : ∀ᶠ y in 𝓝 x, ∀ i : Hy RIdx, Near tail i →
      sample u i ≈ᵈ[.base, y] sample v i) : u =ᵈ[x] v :=
  ⟨hu, _, h, fun _ ha => tendsto_iff_near.mpr fun i hi =>
    DNear.eval_sub (f := sample u i) (g := sample v i) (fun _ hy => by exact hy i hi) ha.btest⟩

theorem DNear.same (h : u ≈ᵈ[b, x] v) : u =ᵈ[x] v := by
  have hw : Weak (u - v) x :=
    ev_const.mp (h.db_sub.hweak.ev (.const x))
  suffices (u - v) =ᵈ[x] 0 from by
    simpa only [sub_add_cancel, zero_add] using this.add (.rfl (u := v))
  refine .of_pair_eq_zero h.eventually hw (fun a ha => ?_)
  have ht := DNear.pair_sub_tiny ha.compact (fun _ hx => ha.support hx) ha.tsupp.btest.ev
    (fun y _ k => b.of_bound (ha.btest.bound y k))
  have p := near_zero_iff.mpr ht.strict
  exact norm_eq_zero.mp ((Near.const _).unique p)

theorem Same.of_tends (hu : Reps u x) {f : E → F}
    (h : ∀ᶠ y in 𝓝 x, TendsCAt ∞ tail @u f y) :
    u =ᵈ[x] f := by
  have hf : Sm f x := h.mono fun _ t => t.contDiffAt
  refine .of_samples (hu.sub hf.weak.reps) ?_
  filter_upwards [hu.eventually, h.eventually_nhds] with _ hu h i hi
  exact CNear.dnear ⟨hu.sample_hsm i, h.mono fun _ t => t.reindex hi.tendsto⟩

variable [FiniteDimensional ℝ F]

theorem Weak.smooth_of_sample (h : Weak u x) (hi : Near tail i)
    (hb : CB .base (sample u i) x 1) :
    Smooth u x ∧ CNear (sample u i) (value u) x := by
  have g := hb.cnear
  have e := ((h.sample_dnear hi).symm.trans g.dnear).same
  exact ⟨⟨_, g.sm, e⟩, CNear.of_pointwise hb
    ((e.value_eventuallyEq g.sm).and g.eventually |>.mono fun z hz => by
      rw [hz.1]; exact hz.2.near (.const z))⟩

theorem Weak.tends_of_samples (h : Weak u x)
    (hb : ∀ i : Hy RIdx, Near tail i → CB .base (sample u i) x 1) :
    Smooth u x ∧ TendsCAt ∞ tail @u (value u) x := by
  obtain ⟨i, hi⟩ := exists_near tail
  have g := (h.smooth_of_sample hi (hb i hi)).1
  exact ⟨g, TendsCAt.of_near g.sm_value.cd fun i hi =>
    (h.smooth_of_sample hi (hb i hi)).2.tends⟩

end

theorem exists_near_ev {α : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]
    (p : Hy (α → Prop)) (h : Ev (∀ᶠ x in l, p x)) :
    ∃ y : Hy α, Near l y ∧ Ev (p y) := by
  by_contra! g
  obtain ⟨_, hs, he⟩ := exists_set_of_near (fun x => ¬ p x) fun y hy => ev_not.mpr (g y hy)
  refine ev_const.mp ?_
  filter_upwards [h, he] with _ h he
  obtain ⟨x, hx, p⟩ := ((eventually_mem_set.mpr hs).and h).exists
  exact he x hx p

omit [NormedSpace ℝ G] in
theorem exists_sample_conv {f : Hy (Sq G)} {g : Hy G} (h : Ev (Conv f g)) :
    ∃ i : Hy RIdx, Near tail i ∧ ‖g‖ ≲ ‖sample f i‖ := by
  have e : Ev (∀ᶠ i in tail, ‖g‖ ≤ 2 * ‖sample f i‖) := by
    filter_upwards [h] with _ h
    rcases (norm_nonneg g).eq_or_lt with hp|hp
    · exact .of_forall fun _ => hp ▸ by positivity
    · exact ((h.tendsto.norm.const_mul 2).eventually (lt_mem_nhds
        (by rw [two_mul]; exact lt_add_of_pos_right _ hp))).mono fun _ hx => le_of_lt hx
  obtain ⟨i, hi, he⟩ := exists_near_ev _ e
  exact ⟨i, hi, (.trans (.of_le (.of_forall (norm_nonneg _)) he) (.const_mul 2 .rfl))⟩

theorem exists_sample_pair [FiniteDimensional ℝ G]
    {a : Hy (E → F →L[ℝ] G)} {s : Hy (Set E)}
    (ha : Ev (Test a s)) (h : Ev (∀ y ∈ s, Weak u y)) :
    ∃ i : Hy RIdx, Near tail i ∧ ‖pair u a‖ ≲ ‖eval (sample u i) a‖ :=
  exists_sample_conv (f := eval u a) ((ha.and h).mono fun p => conv_pair p.2 p.1)

theorem DB.of_samples (hb : DCountable b) (hw : HWeak u x)
    (h : ∀ i : Hy RIdx, Near tail i → DB b (sample u i) x r) :
    DB b u x r := by
  refine .of_halo hb hw fun a ha => ?_
  obtain ⟨i, hi, g⟩ := exists_sample_pair ha.ev_test (hw.on ha)
  exact (b.of_bound g).trans ((h i hi).eval_halo ha)

/-! ## Zero scale and normalization -/

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem Test.bound_jnorm {a : E → F} {s} (ha : Test a s) (k : ℕ) :
    ∃ C, ∀ x, jnorm k a x ≤ C := by
  have hg : Continuous (jnorm k a) :=
    (ha.cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_jnorm
  obtain ⟨C, hC⟩ := (ha.compact.image hg).bddAbove
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport a
  · exact le_max_of_le_left (hC ⟨x, hx, rfl⟩)
  · rw [ha.tsupp.jnorm_zero k hx]
    exact le_max_right ..

theorem DB.same_zero (h : DB b u x r) (hr : Ev (r = 0)) :
    HSame x u 0 := by
  obtain ⟨s, hs, k, C, hC, hb⟩ := h.localBound
  have e : Ev (C = 0) := by
    obtain ⟨_, _, _, g⟩ := hC
    filter_upwards [g, hr] with _ g hr
    simpa only [hr, abs_zero, mul_zero, abs_nonpos_iff] using g
  refine .of_ev fun y hy => ?_
  filter_upwards [h.hweak.ev hy, hy.ev (eventually_mem_nhds_iff.mpr hs), e, hb] with _ hw hy e hb
  refine .of_pair_eq_zero hy hw fun a ha => ?_
  obtain ⟨_, hg⟩ := ha.bound_jnorm k
  simpa only [e, zero_mul, norm_le_zero_iff] using hb ha hg

theorem DB.normalized (h : DB b u x r) : DB b (r⁻¹ • u) x 1 :=
  (h.const_smul (Budget.Bound.refl _)).mono (.of_abs_le (.of_forall (fun [_] => by
    by_cases h : r = 0
    · simp [h]
    · exact le_of_eq (by rw [inv_mul_cancel₀ h]))))

/-- Even at scale zero. -/
theorem DB.same_normalized (h : DB b u x r) :
    HSame x u (r • (r⁻¹ • u)) := by
  by_cases hr : Ev (r = 0)
  · refine (h.same_zero hr).trans (.of_forall ?_)
    filter_upwards [hr] with _ hr _ _
    simp [hr]
  · refine .of_forall ?_
    filter_upwards [ev_not.mpr hr] with _ hr _ _
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

theorem DB.of_normalized (h : DB b (r⁻¹ • u) x 1) (hr : Ev (r ≠ 0)) :
    DB b u x r :=
  ((h.const_smul (Budget.Bound.refl r)).mul_one).congr fun _ _ => by
    filter_upwards [hr] with _ hr _
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

/-! ## Internally smooth distributions -/

theorem HSmooth.hweak (h : HSmooth u x) : HWeak u x :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.weak

omit [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ E] in
theorem HSm.hsmooth {f : Hy (E → F)} (h : HSm f x) :
    HSmooth f x :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.smooth

theorem HSame.hsmooth (h : HSame x u v) (g : HSmooth v x) :
    HSmooth u x :=
  .of_ev fun _ hy => ((h.ev hy).and (g.ev hy)).mono fun p => p.1.smooth p.2

variable [FiniteDimensional ℝ F]

theorem HSmooth.same (h : HSmooth u x) : HSame x u (value u) :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.same

theorem HSmooth.hsm_value (h : HSmooth u x) : HSm (value u) x :=
  .of_ev fun _ hy => (h.ev hy).mono fun p => p.sm_value

theorem HSame.eq {f g : Hy (E → F)} (h : HSame x f g) (hy : Near (𝓝 x) y) :
    Ev (f y = g y) :=
  (h.ev hy).mono fun p => p.eq

theorem HSame.value_eq {f : Hy (E → F)} (h : HSame x u f) (g : HSm f x)
    (hy : Near (𝓝 x) y) :
    Ev (value u y = f y) :=
  ((h.ev hy).and (g.ev hy)).mono fun p => p.1.value_eq p.2

end

open Ultra

/-! ## Interface for transport -/

/-- Transport of distributional bounds.
Here we allow the zeroth-order coefficient to be bounded more weakly
than in `Operations.db_transport`. -/
class Transport : Prop where
  db_transport' : ∀ₘ E, ∀ₙ F,
    ∀ {u : Hy (Sq (E → F))} {V : Hy (E → E)} {C : Hy (E → F →L[ℝ] F)} {x : ℝ → E}
      {V₀ b} {r : Hy ℝ} {s : Set ℝ} {t t'},
    DCountable b → IsPreconnected s → t ∈ s → t' ∈ s →
    (∀ q ∈ s, CNear V V₀ (x q)) →
    (∀ q ∈ s, CB b C (x q) 1) →
    (∀ q ∈ s, ∀ y : Hy E, Near (𝓝 (x q)) y → ‖C y‖ ≲ 1) →
    (∀ q ∈ s, HasDerivAt x (V₀ (x q)) q) →
    (∀ q ∈ s, HWeak u (x q)) →
    (∀ q ∈ s, DB b (fun y => fderiv ℝ u y (V y) + C y (u y)) (x q) r) →
    DB b u (x t) r →
    DB b u (x t') r

export Transport (db_transport')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
