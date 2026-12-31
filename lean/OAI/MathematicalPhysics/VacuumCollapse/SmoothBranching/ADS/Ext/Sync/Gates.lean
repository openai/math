module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Divergence

/-!
# Cutting back the density request

Part of simultaneous correction, in particular the vacuum half-step.
Compare ADS breact ("One simultaneous improvement", through its use in
"Localization and successive passes"). We do the optical placement first;
then we read the actual new effective vacuum density, cut, and use it as a
request. For compatibility, we want a better price on the *divergence*
of that request than on the request itself.

Simple calculus here, including

* `gate`: width-controlled scalar cutoffs with especially flat plateaus
  (`K` modulo negligible). Used to cut the optical request too.
* Transporting a div-price to the nominal metric.
* Differentiating cutoffs in the request; estimating in the collar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Gates -/

/-- Gate with transition interval from (k−1)% to k%. -/
@[expose] def gate (k x : K) : K := K.smoothTransition (k - 100 * x)

lemma gate_price (k x : K) : Price 0 (gate k x) :=
  .smoothTransition _

lemma gate_range (k x : K) : gate k x ∈ Set.Icc (0:K) 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

section

variable {k x y : K}

lemma gate_one_near (h : 100 * x ≤ k - 1) (hy : High 0 (y - x)) :
    gate k y = 1 := by
  refine le_antisymm (gate_range ..).2 (le_trans ?_
    (K.smoothTransition.monotone (by linarith : 1 - 100 * (y-x) ≤ k - 100*y)))
  refine le_of_eq (K.smoothTransition.one_of_small ?_).symm
  rw [sub_sub_cancel]
  simpa only [zero_add] using (Price.ofNat 100).mul_high hy

lemma gate_zero_near (h : k ≤ 100 * x) (hy : High 0 (y - x)) :
    gate k y = 0 := by
  refine le_antisymm (le_trans
    (K.smoothTransition.monotone (by linarith : k - 100*y ≤ 100 * (x-y))) ?_) (gate_range ..).1
  refine le_of_eq (K.smoothTransition.zero_of_small ?_)
  simpa only [zero_add] using (Price.ofNat 100).mul_high hy.sub_symm

lemma gate_one (h : 100 * x ≤ k - 1) : gate k x = 1 :=
  gate_one_near h (by simp)

lemma gate_zero (h : k ≤ 100 * x) : gate k x = 0 :=
  gate_zero_near h (by simp)

end

lemma gate_lifts (k : K) : Lifts (gate k) :=
  ((LiftsOn.const _).sub ((LiftsOn.const _).mul .id)).smoothTransition

lemma gate_arc [ElemTheory] (k : K) {f : K → K} (hf : Arc f)
    (hp : ∀ t ∈ delta, Price 0 (f t)) :
    Arc (fun t => gate k (f t)) := by
  refine ((Arc.const _).sub ((Arc.const _).mul hf)).smoothTransition ?_
  intro t ht
  rw [sub_sub_sub_cancel_left, ← mul_sub]
  simpa only [zero_add] using (Price.ofNat 100).mul ((hp _ (mem_delta.mpr .zero)).sub (hp t ht))

lemma gate_uniform [ElemTheory] (k : K)
    {X R : Type} [Reps X R] [Sub X] [Prices X] [Arcs X]
    {w : ℝ} {f : X → K} (hf : UniformZ w f) (hp : Price 0 f) :
    UniformZ w (fun x => gate k (f x)) where
  lifts := hf.lifts.post (gate_lifts k)
  hol x _ ha hx := gate_arc _ (hf.hol x ha hx) (fun _ _ => hp _)

/-! ## Divergence -/

open Filter

variable [ArcTheory] [ElemTheory]

/-- Cutting the density request with both the waste and the trim masks.

Outside the waste region, retain the price on the divergence. We need
suitable price of the density itself in the trim zone there (not
throughout the support of the cut request). -/
lemma price_div_gate {w q : ℝ} {W T : K4 → K} {k : K}
    (hW : UniformZ w W) (pW : Price 0 W) (hT : UniformZ w T) (pT : Price 0 T)
    {g E : MF} {x : K4} (hw : 100 * W x ≤ k - 1)
    (hE : HolAt E x) (h : Price q (Raw.div g E x))
    (hr : k - 1 < 100 * T x → 100 * T x < k → Price (q + w) (E x)) :
    Price q (Raw.div g (fun y => (-(gate k (W y) * gate k (T y))) • E y) x) := by
  refine Raw.price_div_cut
    ((gate_uniform k hW pW).mul' (gate_uniform k hT pT)).neg'
    (fun y => ?_) hE h ?_
  · simpa only [zero_add] using ((gate_price k (W y)).mul (gate_price k (T y))).neg
  · rcases lt_or_ge (k - 1) (100 * T x) with lo | lo
    · rcases lt_or_ge (100 * T x) k with hi | hi
      · exact .inl (hr lo hi)
      · right; refine ⟨0, ?_⟩
        filter_upwards [disc_mem_nhdsZ w] with y hy
        rw [gate_zero_near hi (hT.mapsTo_disc pT x hy), mul_zero, neg_zero]
    · right; refine ⟨-1, ?_⟩
      filter_upwards [disc_mem_nhdsZ w] with y hy
      rw [gate_one_near hw (hW.mapsTo_disc pW x hy),
          gate_one_near lo (hT.mapsTo_disc pT x hy), one_mul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync
