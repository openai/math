module

public import OAI.Analysis.AsymptoticField.Flow.Peano
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.MVT
public import OAI.Analysis.AsymptoticField.Integral
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.Analysis.AsymptoticField.KSet
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Stable linear dynamics

Linearity reduces uniqueness to the a priori stability bound, and existence
follows from Peano. We derive a Duhamel formula and show that stability persists
under small perturbations, triangular couplings, and affine reparametrizations.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace Flow

open Set Function Filter
open scoped Topology

variable [Scale]

namespace LinStable

/-! ### Propagator on the stability triangle

It need not be invertible (a sufficiently long decay can give zero).
-/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {A : 𝓡 → X → X} {a b s t : 𝓡} {M : ℝ} {y z : 𝓡 → X}

theorem weaken {N : ℝ} (h : LinStable A a b M) (le : M ≤ N) : LinStable A a b N :=
  ⟨h.nonneg.trans le, h.ni, h.linear, fun s hs t ht y hy =>
    (h.bound s hs t ht y hy).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

theorem right (h : LinStable A a b M) (hs : s ∈ uIcc a b) : LinStable A s b M :=
  have sub := uIcc_subset_uIcc_right hs
  ⟨h.nonneg, h.ni.mono (prod_mono sub Subset.rfl),
    fun _ hr => h.linear _ (sub hr),
    fun _ hr => h.bound _ (sub hr)⟩

theorem left (h : LinStable A a b M) (ht : t ∈ uIcc a b) : LinStable A a t M := by
  have sub := uIcc_subset_uIcc_left ht
  refine ⟨h.nonneg, h.ni.mono (prod_mono sub Subset.rfl), fun _ hr => h.linear _ (sub hr), ?_⟩
  intro s hs r hr
  have ht' := seam_between ht hs right_mem_uIcc
  exact h.bound s (sub hs) r (uIcc_subset_uIcc_left ht' hr)

theorem end_bound (h : LinStable A a b M) (hy : CTraj A y (uIcc a b)) :
    ‖y b‖ ≤ M * ‖y a‖ :=
  h.bound a left_mem_uIcc b right_mem_uIcc y hy

variable [ModelVectorSpace X X₀]

theorem sub_traj (h : LinStable A a b M)
    (hy : CTraj A y (uIcc a b)) (hz : CTraj A z (uIcc a b)) :
    CTraj A (fun t => y t - z t) (uIcc a b) := by
  refine ⟨hy.ni.sub hz.ni, fun t ht => ?_⟩
  obtain ⟨_, he⟩ := h.linear t ht
  rw [he, map_sub, ← he]
  exact (hy.deriv t ht).sub (hz.deriv t ht)

theorem smul_traj (h : LinStable A a b M) (c : 𝓡) (hy : CTraj A y (uIcc a b)) :
    CTraj A (fun t => c • y t) (uIcc a b) := by
  refine ⟨(NearlyInternalOn.const c).smul hy.ni, fun t ht => ?_⟩
  obtain ⟨_, he⟩ := h.linear t ht
  rw [he, map_smul, ← he]
  exact (hy.deriv t ht).const_smul c

theorem unique (h : LinStable A a b M)
    (hy : CTraj A y (uIcc a b)) (hz : CTraj A z (uIcc a b)) (hi : y a = z a) :
    y b = z b := by
  have e := h.end_bound (h.sub_traj hy hz)
  simpa [hi, sub_eq_zero] using e

theorem cflow_eq (h : LinStable A a b M) (hy : CTraj A y (uIcc a b)) :
    cflow A a b (y a) = y b := by
  obtain ⟨z, hz, hi, he⟩ := cflow_spec ⟨y, hy, rfl⟩
  exact he.symm.trans (h.unique hz hy hi)

theorem good (h : LinStable A a b M) (x : X) : GoodFlow A a b x where
  exists_traj := NearlyInternalOn.exists_traj_of_bound h.ni (B := M * ‖x‖) (by
    intro t ht y hy hi
    simpa only [hi] using (h.left ht).end_bound hy)
  unique t ht y hy hi := hi ▸ ((h.left ht).cflow_eq hy).symm

theorem traj (h : LinStable A a b M) (x : X) :
    CTraj A (fun t => cflow A a t x) (uIcc a b) :=
  (h.good x).traj

theorem cflow_deriv (h : LinStable A a b M) (ht : t ∈ uIcc a b) (x : X) :
    HasDerivWithinAt (fun r => cflow A a r x) (A t (cflow A a t x)) (uIcc a b) t :=
  (h.traj x).deriv t ht

theorem cflow_bound (h : LinStable A a b M) (x : X) :
    ‖cflow A a b x‖ ≤ M * ‖x‖ := by
  simpa using h.end_bound (h.traj x)

theorem cflow_comp (h : LinStable A a b M) (ht : t ∈ uIcc a b) (x : X) :
    cflow A t b (cflow A a t x) = cflow A a b x :=
  (h.right ht).cflow_eq ((h.traj x).mono (uIcc_subset_uIcc_right ht))

theorem cflow_sub (h : LinStable A a b M) (x z : X) :
    cflow A a b (x - z) = cflow A a b x - cflow A a b z := by
  simpa using h.cflow_eq (h.sub_traj (h.traj x) (h.traj z))

theorem cflow_add (h : LinStable A a b M) (x z : X) :
    cflow A a b (x + z) = cflow A a b x + cflow A a b z :=
  sub_eq_iff_eq_add.mp (by rw [← h.cflow_sub, add_sub_cancel_right])

theorem cflow_smul (h : LinStable A a b M) (c : 𝓡) (x : X) :
    cflow A a b (c • x) = c • cflow A a b x := by
  simpa using h.cflow_eq (h.smul_traj c (h.traj x))

/-- Endpoint propagator as a continuous linear map. -/
def prop (h : LinStable A a b M) : X →L[𝓡] X :=
  let L : X →ₗ[𝓡] X := ⟨⟨_, h.cflow_add⟩, h.cflow_smul⟩
  L.mkContinuous M h.cflow_bound

theorem prop_apply (h : LinStable A a b M) (x : X) :
    h.prop x = cflow A a b x := rfl

/-- Near-internality at arbitrary forward subintervals. -/
theorem niOn_cflow (h : LinStable A a b M) {P : Type} {P₀ : ℕ → Type} [Model P P₀]
    {S : Set P} {l r : P → 𝓡} {x : P → X}
    (hl : NearlyInternalOn l S) (hr : NearlyInternalOn r S) (hx : NearlyInternalOn x S)
    (hsl : ∀ p ∈ S, l p ∈ uIcc a b)
    (hsr : ∀ p ∈ S, r p ∈ uIcc (l p) b) :
    NearlyInternalOn (fun p => cflow A (l p) (r p) (x p)) S := by
  refine NearlyInternalOn.cflow (v := fun _ => A) ?_ hl hr hx
    (fun p hp => ((h.right (hsl p hp)).left (hsr p hp)).good _)
  refine h.ni.comp NearlyInternalOn.id.snd (fun z hz => ⟨?_, mem_univ _⟩)
  exact uIcc_subset_uIcc_right (hsl _ hz.1) (uIcc_subset_uIcc_left (hsr _ hz.1) hz.2)

/-! ### Variation of constants

Even without invertibility, exhibit near-internal divided differences in
the stable direction using the composition law.
-/

private def triangle (a b : 𝓡) : Set (𝓡 × 𝓡) :=
  {p | p.1 ∈ uIcc a b ∧ p.2 ∈ uIcc p.1 b}

private lemma triangle_total (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    (s, t) ∈ triangle a b ∨ (t, s) ∈ triangle a b := by
  rcases uIcc_subset_uIcc_union_uIcc (b := s) ht with h | h
  · exact Or.inr ⟨ht, seam_between hs h right_mem_uIcc⟩
  · exact Or.inl ⟨hs, h⟩

private lemma deriv_of_triangle {g : 𝓡 → X} {d : 𝓡 × 𝓡 → X}
    (hd : NearlyInternalOn d (triangle a b))
    (hg : ∀ s t, (s, t) ∈ triangle a b → g t - g s = (t - s) • d (s, t))
    (hs : s ∈ uIcc a b) :
    HasDerivWithinAt g (d (s, s)) (uIcc a b) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp
    (hd.continuousOn (s, s) ⟨hs, left_mem_uIcc⟩) ε he
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds s hδ)]
    with t ht hb
  have hne : t ≠ s := ht.2
  rcases triangle_total hs ht.1 with hp | hp
  · rw [slope_def_module, hg s t hp, inv_smul_smul₀ (sub_ne_zero.mpr hne)]
    exact h hp (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simpa, hb⟩)
  · rw [slope_comm, slope_def_module, hg t s hp, inv_smul_smul₀ (sub_ne_zero.mpr hne.symm)]
    exact h hp (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hb, by simpa⟩)

/-- Backward equation for the propagator.

Compare starting at `p` vs starting at `q` between `p` and `b`. Their difference
already at `q` is an integral, so it factors through `q - p` with NI quotient;
now transport this linearly from `q` to `b`. -/
theorem cflow_start_deriv (h : LinStable A a b M) (hs : s ∈ uIcc a b) (x : X) :
    HasDerivWithinAt (fun r => cflow A r b x) (-cflow A s b (A s x)) (uIcc a b) s := by
  let f := fun p r => A r (cflow A p r x)
  let v := fun p q => intervalIntegral 0 1 (fun τ => f p (p + τ * (q - p)))
  let D := fun z : 𝓡 × 𝓡 => -cflow A z.2 b (v z.1 z.2)
  have hv : NearlyInternalOn (uncurry v) (triangle a b) := by
    let T := triangle a b ×ˢ uIcc (0 : 𝓡) 1
    let r := fun z : (𝓡 × 𝓡) × 𝓡 => z.1.1 + z.2 * (z.1.2 - z.1.1)
    have nr : NearlyInternalOn r T := by unfold r; fun_prop
    have mr : ∀ z ∈ T, r z ∈ uIcc z.1.1 b := by
      intro z hz
      have hz' : z.2 ∈ Icc (0 : 𝓡) 1 := by simpa using hz.2
      exact (convex_uIcc _ _).add_smul_sub_mem left_mem_uIcc hz.1.2 hz'
    refine NearlyInternalOn.intervalIntegral_const ?_
    exact h.ni.comp (nr.prod (h.niOn_cflow NearlyInternalOn.id.fst.fst nr (NearlyInternalOn.const x)
      (fun _ hz => hz.1.1) mr))
      (fun _ hz => ⟨uIcc_subset_uIcc_right hz.1.1 (mr _ hz), mem_univ _⟩)
  have hD : NearlyInternalOn D (triangle a b) :=
    (h.niOn_cflow NearlyInternalOn.id.snd (NearlyInternalOn.const b) hv
      (fun _ hz => uIcc_subset_uIcc_right hz.1 hz.2) (fun _ _ => right_mem_uIcc)).neg
  rw [show -cflow A s b (A s x) = D (s, s) by simp [D, v, f]]
  refine deriv_of_triangle hD ?_ hs
  intro p q hp
  have hpb := h.right hp.1
  have hpq := hpb.left hp.2
  have hqb := hpb.right hp.2
  have e : cflow A p q x - x = (q - p) • v p q := by
    have hy := hpq.traj x
    have nf : NearlyInternalOn (f p) (uIcc p q) :=
      hpq.ni.comp (NearlyInternalOn.id.prod hy.ni) (fun _ hh => ⟨hh, mem_univ _⟩)
    simpa using (intervalIntegral_eq_sub hy.ni hy.deriv).symm.trans (intervalIntegral_unit nf)
  rw [← hpb.cflow_comp hp.2 x]
  dsimp only [D]
  rw [smul_neg, ← hqb.cflow_smul, ← e, hqb.cflow_sub, neg_sub]

theorem along_start_deriv (h : LinStable A a b M) (hs : s ∈ uIcc a b)
    {y : 𝓡 → X} {v : X} (hd : HasDerivWithinAt y v (uIcc a b) s) :
    HasDerivWithinAt (fun r => cflow A r b (y r))
      (cflow A s b (v - A s (y s))) (uIcc a b) s := by
  have hn : NearlyInternalOn (fun z => cflow A z.1 b z.2) (uIcc a b ×ˢ univ) :=
    h.niOn_cflow NearlyInternalOn.id.fst (NearlyInternalOn.const b) NearlyInternalOn.id.snd
      (fun _ hz => hz.1) (fun _ _ => right_mem_uIcc)
  have tend : Tendsto (fun r => cflow A r b (slope y s r))
      (𝓝[uIcc a b \ {s}] s) (𝓝 (cflow A s b v)) := by
    have hc := hn.continuousOn (s, v) ⟨hs, mem_univ _⟩
    refine hc.tendsto.comp (f := fun r => (r, slope y s r)) ?_
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact (tendsto_id'.mpr (nhdsWithin_mono _ sdiff_subset)).prodMk
      (hasDerivWithinAt_iff_tendsto_slope.mp hd)
  rw [hasDerivWithinAt_iff_tendsto_slope, (h.right hs).cflow_sub, sub_eq_add_neg]
  apply (tend.add (hasDerivWithinAt_iff_tendsto_slope.mp
    (h.cflow_start_deriv hs (y s)))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_module, slope_def_module, slope_def_module,
    (h.right ht.1).cflow_smul, (h.right ht.1).cflow_sub, ← smul_add, sub_add_sub_cancel]

variable {f : 𝓡 → X}

private lemma along_ni (h : LinStable A a b M) (hy : NearlyInternalOn y (uIcc a b)) :
    NearlyInternalOn (fun r => cflow A r b (y r)) (uIcc a b) :=
  h.niOn_cflow NearlyInternalOn.id (NearlyInternalOn.const b) hy
    (fun _ hp => hp) (fun _ _ => right_mem_uIcc)

private lemma along_deriv (h : LinStable A a b M)
    (hd : ∀ r ∈ uIcc a b, HasDerivWithinAt y (A r (y r) + f r) (uIcc a b) r)
    (r) (hr : r ∈ uIcc a b) :
    HasDerivWithinAt (fun r => cflow A r b (y r)) (cflow A r b (f r)) (uIcc a b) r := by
  simpa using h.along_start_deriv hr (hd r hr)

theorem duhamel (h : LinStable A a b M) (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ r ∈ uIcc a b, HasDerivWithinAt y (A r (y r) + f r) (uIcc a b) r) :
    y b = cflow A a b (y a) + intervalIntegral a b (fun r => cflow A r b (f r)) := by
  rw [intervalIntegral_eq_sub (h.along_ni hy) (h.along_deriv hd)]
  simp

theorem error (h : LinStable A a b M) (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ r ∈ uIcc a b, HasDerivWithinAt y (A r (y r) + f r) (uIcc a b) r)
    {C : ℝ} (hf : ∀ r ∈ uIcc a b, ‖f r‖ ≤ C) :
    ‖y b - cflow A a b (y a)‖ ≤ ‖b - a‖ * (M * C) := by
  simpa using (h.along_ni hy).norm_sub_le' (h.along_deriv hd) (fun r hr =>
    ((h.right hr).cflow_bound _).trans (mul_le_mul_of_nonneg_left (hf r hr) h.nonneg))

theorem forced_bound (h : LinStable A a b M) (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ r ∈ uIcc a b, HasDerivWithinAt y (A r (y r) + f r) (uIcc a b) r)
    {C : ℝ} (hf : ∀ r ∈ uIcc a b, ‖f r‖ ≤ C) :
    ‖y b‖ ≤ max (M * ‖y a‖) (‖b - a‖ * (M * C)) := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact um_pass (le_max_of_le_right (h.error hy hd hf))
    (le_max_of_le_left (h.cflow_bound _))

theorem affine_good (h : LinStable A a b M) (hf : NearlyInternalOn f (uIcc a b)) (x : X) :
    GoodFlow (fun t z => A t z + f t) a b x := by
  obtain ⟨C, hC⟩ := hf.interval_bounded
  have nc := (norm_nonneg _).trans (hC a left_mem_uIcc)
  have nv : NearlyInternalOn (uncurry (fun t z => A t z + f t)) (uIcc a b ×ˢ univ) :=
    h.ni.add (hf.comp NearlyInternalOn.id.fst fun _ hp => hp.1)
  obtain ⟨y, hy, hi⟩ := NearlyInternalOn.exists_traj_of_bound nv (x := x)
    (B := max (M * ‖x‖) (‖b - a‖ * (M * C))) (by
      intro t ht y hy hi
      rw [← hi]
      have sub := uIcc_subset_uIcc_left ht
      apply ((h.left ht).forced_bound hy.ni hy.deriv (fun r hr => hC r (sub hr))).trans
      exact max_le_max le_rfl (mul_le_mul_of_nonneg_right (col_span sub) (mul_nonneg h.nonneg nc)))
  refine .of_traj hy hi (fun t ht z hz zi => ?_)
  have hy' := hy.mono (uIcc_subset_uIcc_left ht)
  rw [(h.left ht).duhamel hz.ni hz.deriv, (h.left ht).duhamel hy'.ni hy'.deriv, hi, zi]

/-- The Duhamel expression is a trajectory. -/
theorem duhamel_traj (h : LinStable A a b M) (hf : NearlyInternalOn f (uIcc a b)) (x : X) :
    CTraj (fun t z => A t z + f t)
      (fun t => cflow A a t x + intervalIntegral a t (fun r => cflow A r t (f r))) (uIcc a b) := by
  obtain ⟨y, hy, rfl⟩ := (h.affine_good hf x).exists_traj
  refine hy.congr (fun t ht => ?_)
  have hy' := hy.mono (uIcc_subset_uIcc_left ht)
  exact ((h.left ht).duhamel hy'.ni hy'.deriv).symm

/-! ### Robustness of stability

If a forcing is bounded by a constant plus a sufficiently small multiple
of the solution, it can be absorbed in the Duhamel bound. If that forcing
bound even holds locally, use the intermediate value property to bootstrap.
-/

/-- The gain in the forcing estimate. -/
def gain (a b : 𝓡) (M : ℝ) := ‖b - a‖ * M

omit [ModelVectorSpace X X₀] in
theorem gain_nonneg (h : LinStable A a b M) : 0 ≤ gain a b M :=
  mul_nonneg (norm_nonneg _) h.nonneg

omit [ModelVectorSpace X X₀] in
theorem gain_mono (h : LinStable A a b M) {s t} (hs : uIcc s t ⊆ uIcc a b) :
    gain s t M ≤ gain a b M :=
  mul_le_mul_of_nonneg_right
    (col_span hs) h.nonneg

variable {C ε R : ℝ}

theorem absorb (h : LinStable A a b M) (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y (A t (y t) + f t) (uIcc a b) t)
    (he : 0 ≤ ε) (hsmall : gain a b M * ε < 1) (hc : 0 ≤ C)
    (hf : ∀ t ∈ uIcc a b, ‖f t‖ ≤ max C (ε * ‖y t‖)) :
    ∀ t ∈ uIcc a b, ‖y t‖ ≤ max (M * ‖y a‖) (gain a b M * C) := by
  obtain ⟨t, ht, m⟩ := kSet_uIcc.exists_max_norm nonempty_uIcc hy
  suffices ‖y t‖ ≤ max (M * ‖y a‖) (gain a b M * C) from fun _ hs => (m _ hs).trans this
  have sub := uIcc_subset_uIcc_left ht
  have g := (h.left ht).forced_bound (hy.mono sub)
    (fun s hs => (hd s (sub hs)).mono sub)
    (fun s hs => (hf s (sub hs)).trans
      (max_le_max le_rfl (mul_le_mul_of_nonneg_left (m s (sub hs)) he)))
  rw [← mul_assoc] at g
  rcases le_max_iff.mp g with l | l
  · exact le_max_of_le_left l
  have l' := l.trans (mul_le_mul_of_nonneg_right (h.gain_mono sub) (le_max_of_le_left hc))
  rw [mul_max_of_nonneg _ _ h.gain_nonneg, ← mul_assoc] at l'
  rcases le_max_iff.mp l' with k | k
  · exact le_max_of_le_right k
  by_cases hp : 0 < ‖y t‖
  · exact False.elim (k.not_gt (by simpa using mul_lt_mul_of_pos_right hsmall hp))
  · exact le_max_of_le_right ((not_lt.mp hp).trans (mul_nonneg h.gain_nonneg hc))

theorem absorb_local (h : LinStable A a b M) (hy : NearlyInternalOn y (uIcc a b))
    (hd : ∀ t ∈ uIcc a b, HasDerivWithinAt y (A t (y t) + f t) (uIcc a b) t)
    (he : 0 ≤ ε) (hsmall : gain a b M * ε < 1) (hc : 0 ≤ C)
    (hf : ∀ t ∈ uIcc a b, ‖y t‖ ≤ R → ‖f t‖ ≤ max C (ε * ‖y t‖))
    (hR : max (M * ‖y a‖) (gain a b M * C) < R) :
    ∀ t ∈ uIcc a b, ‖y t‖ ≤ max (M * ‖y a‖) (gain a b M * C) := by
  have hi : ‖y a‖ ≤ R := by
    apply le_trans _ hR.le
    apply le_max_of_le_left
    exact (h.left left_mem_uIcc).end_bound (y := y) cTraj_self
  have hh : ∀ t ∈ uIcc a b, ‖y t‖ < R := hy.bootstrap hi (by
    intro t ht m
    have sub := uIcc_subset_uIcc_left ht
    have l := h.gain_mono sub
    refine lt_of_le_of_lt ((h.left ht).absorb (hy.mono sub)
      (fun s hs => (hd s (sub hs)).mono sub) he
      ((mul_le_mul_of_nonneg_right l he).trans_lt hsmall) hc
      (fun s hs => hf s (sub hs) (m _ hs)) t right_mem_uIcc) ?_
    exact lt_of_le_of_lt (max_le_max le_rfl (mul_le_mul_of_nonneg_right l hc)) hR)
  exact h.absorb hy hd he hsmall hc (fun _ hs => hf _ hs (hh _ hs).le)

/-- Stability persists for a small perturbation with the same constant. -/
theorem perturb (h : LinStable A a b M) (he : 0 ≤ ε) (hsmall : gain a b M * ε < 1)
    {B : 𝓡 → X → X} (hn : NearlyInternalOn (uncurry B) (uIcc a b ×ˢ univ))
    (hl : ∀ t ∈ uIcc a b, ∃ L : X →L[𝓡] X, B t = ⇑L)
    (hc : ∀ t ∈ uIcc a b, ∀ x, ‖B t x - A t x‖ ≤ ε * ‖x‖) :
    LinStable B a b M := by
  refine ⟨h.nonneg, hn, hl, ?_⟩
  intro s hs t ht y hy
  have sub := (uIcc_subset_uIcc_left ht).trans (uIcc_subset_uIcc_right hs)
  refine le_trans (((h.right hs).left ht).absorb (f := fun r => B r (y r) - A r (y r))
    hy.ni ?_ he
    ((mul_le_mul_of_nonneg_right (h.gain_mono sub) he).trans_lt hsmall)
    (le_refl 0) (fun r hr => le_max_of_le_right (hc _ (sub hr) _)) t right_mem_uIcc) ?_
  · simpa using hy.deriv
  · simp [mul_nonneg h.nonneg (norm_nonneg (y s))]

end LinStable

/-! ### Triangular systems -/

section

variable {P X : Type} {P₀ X₀ : ℕ → Type} [Model P P₀] [Model X X₀]
  [NormedAddCommGroup P] [NormedSpace 𝓡 P] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelVectorSpace P P₀] [ModelVectorSpace X X₀]

theorem linStable_zero {a b : 𝓡} : LinStable (fun _ _ => (0 : X)) a b 1 :=
  ⟨zero_le_one, NearlyInternalOn.const _, fun _ _ => ⟨0, rfl⟩,
    fun _ _ _ _ _ hy => by rw [hy.ni.eq_of_deriv_zero hy.deriv, one_mul]⟩

theorem LinStable.triangular {a b M N} {A : 𝓡 → P → P} {B : 𝓡 → X → X}
    (hA : LinStable A a b M) (hB : LinStable B a b N)
    (J : 𝓡 → (P × X) →L[𝓡] (P × X))
    (hn : NearlyInternalOn (fun q => J q.1 q.2) (uIcc a b ×ˢ univ))
    (h₁ : ∀ t ∈ uIcc a b, ∀ z, (J t z).1 = A t z.1)
    (h₂ : ∀ t ∈ uIcc a b, ∀ x, (J t (0, x)).2 = B t x) :
    ∃ K, LinStable (fun t z => J t z) a b K := by
  obtain ⟨C, hC, bnd⟩ := kSet_uIcc.op_bound hn
  refine ⟨max M (max N (‖b - a‖ * N * C * M)), le_max_of_le_left hA.nonneg,
    hn, fun t _ => ⟨J t, rfl⟩, ?_⟩
  intro s hs t ht y hy
  have sub := (uIcc_subset_uIcc_left ht).trans (uIcc_subset_uIcc_right hs)
  have traj : CTraj A (fun r => (y r).1) (uIcc s t) :=
    ⟨hy.ni.fst, fun r hr => by rw [← h₁ _ (sub hr)]; exact (hy.deriv r hr).fst⟩
  have bd r (hr : r ∈ uIcc s t) : ‖(y r).1‖ ≤ M * ‖y s‖ :=
    (((hA.right hs).left ht).bound s left_mem_uIcc r hr _
      (traj.mono (uIcc_subset_uIcc_left hr))).trans
        (mul_le_mul_of_nonneg_left (le_max_left ..) hA.nonneg)
  have cf : ∀ r ∈ uIcc s t, ‖(J r ((y r).1, 0)).2‖ ≤ C * (M * ‖y s‖) := by
    intro r hr
    refine (norm_snd_le _).trans (((J r).le_of_opNorm_le (bnd r (sub hr)) _).trans
      (mul_le_mul_of_nonneg_left ?_ hC))
    simpa [Prod.norm_def] using bd r hr
  have d := ((hB.right hs).left ht).forced_bound hy.ni.snd
    (f := fun r => (J r ((y r).1, 0)).2) (fun r hr => by
      rw [← h₂ r (sub hr), ← Prod.snd_add, ← map_add]
      simp
      exact (hy.deriv r hr).snd) cf
  rw [max_mul_of_nonneg _ _ (norm_nonneg (y s)), max_mul_of_nonneg _ _ (norm_nonneg (y s))]
  apply max_le_max (bd t right_mem_uIcc)
  apply d.trans (max_le_max (mul_le_mul_of_nonneg_left (le_max_right ..) hB.nonneg) ?_)
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (col_span sub)
    (mul_nonneg hB.nonneg (mul_nonneg hC (mul_nonneg hA.nonneg (norm_nonneg _))))

end

/-! ### Sub-trajectories -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {v w : 𝓡 → X → X} {a b t : 𝓡} {x : X} {M : ℝ} {y z : 𝓡 → X}

theorem LinStable.congr (h : LinStable v a b M) (e : EqOn w v (uIcc a b)) :
    LinStable w a b M := by
  refine ⟨h.nonneg, h.ni.congr (fun _ hp => congrFun (e hp.1) _), ?_, ?_⟩
  · intro t ht
    rw [e ht]
    exact h.linear t ht
  intro s hs t ht y hy
  have sub := (uIcc_subset_uIcc_left ht).trans (uIcc_subset_uIcc_right hs)
  exact h.bound _ hs _ ht _ (hy.congr_field (fun _ hr => by rw [e (sub hr)]))

theorem LinStable.clin_congr (h : LinStable (clin v y) a b M) (e : EqOn z y (uIcc a b)) :
    LinStable (clin v z) a b M :=
  h.congr (fun _ ht => by unfold clin; rw [e ht])

namespace StableFlow

theorem left (h : StableFlow v a b x) (ht : t ∈ uIcc a b) :
    StableFlow v a t x :=
  let ⟨_, hy, i, _, l⟩ := h
  ⟨_, hy.mono (uIcc_subset_uIcc_left ht), i, _, l.left ht⟩

theorem canonical (h : StableFlow v a b x) (g : GoodFlow v a b x) :
    ∃ M, LinStable (clin v (fun t => cflow v a t x)) a b M :=
  let ⟨_, hy, i, _, l⟩ := h
  ⟨_, l.clin_congr (g.eq hy i).symm⟩

theorem right (h : StableFlow v a b x) (g : GoodFlow v a b x) (ht : t ∈ uIcc a b) :
    StableFlow v t b (cflow v a t x) :=
  let ⟨_, l⟩ := h.canonical g
  ⟨_, g.traj.mono (uIcc_subset_uIcc_right ht), rfl, _, l.right ht⟩

theorem congr (h : StableFlow v a b x) (e : EqOn w v (uIcc a b)) :
    StableFlow w a b x :=
  let ⟨_, hy, i, _, l⟩ := h
  ⟨_, hy.congr_field (fun _ ht => congrFun (e ht) _), i, _,
   l.congr (fun _ ht => by unfold clin; rw [e ht])⟩

end StableFlow

/-! ### Affine reparametrization -/

variable {c d : 𝓡}

/-- Pull-back of the vector field along `t ↦ c + t • d`. -/
def timeChange (v : 𝓡 → X → X) (c d t : 𝓡) (x : X) : X :=
  d • v (c + t * d) x

theorem CTraj.time_change
    (hy : CTraj v y (uIcc (c + a * d) (c + b * d))) :
    CTraj (timeChange v c d) (fun t => y (c + t * d)) (uIcc a b) := by
  refine ⟨hy.ni.comp (by fun_prop) affine_uIcc, fun t ht => ?_⟩
  exact (hy.deriv _ (affine_uIcc ht)).scomp t (h := fun t => c + t * d)
    (dc_affine c d t).hasDerivWithinAt affine_uIcc

theorem clin_timeChange :
    clin (timeChange v c d) (fun t => y (c + t * d)) = timeChange (clin v y) c d := by
  funext t x
  unfold clin
  change fderiv 𝓡 (d • v (c + t * d)) _ _ = _
  rw [fderiv_const_smul_field]
  rfl

private theorem inv_aff (hd : d ≠ 0) (c t : 𝓡) :
    -(c * d⁻¹) + (c + t * d) * d⁻¹ = t := by field_simp; ring

private theorem inv_change (hd : d ≠ 0) :
    timeChange (timeChange v c d) (-(c * d⁻¹)) d⁻¹ = v := by
  funext t x
  unfold timeChange
  rw [inv_smul_smul₀ hd, show c + (-(c * d⁻¹) + t * d⁻¹) * d = t by field_simp; ring]

theorem CTraj.of_time_change (hd : d ≠ 0)
    (hy : CTraj (timeChange v c d) y (uIcc a b)) :
    ∃ z, CTraj v z (uIcc (c + a * d) (c + b * d)) ∧ y = fun t => z (c + t * d) := by
  have h := CTraj.time_change (c := -(c * d⁻¹)) (d := d⁻¹)
    (a := c + a * d) (b := c + b * d) (v := timeChange v c d) (y := y)
    (by simpa only [inv_aff hd] using hy)
  rw [inv_change hd] at h
  exact ⟨_, h, by simp only [inv_aff hd]⟩

variable [ModelVectorSpace X X₀]

/-- Preservation with the same constant. -/
theorem LinStable.time_change
    (h : LinStable v (c + a * d) (c + b * d) M) :
    LinStable (timeChange v c d) a b M := by
  refine ⟨h.nonneg, (NearlyInternalOn.const d).smul (h.ni.comp
    (S := uIcc a b ×ˢ (univ : Set X)) (f := fun q => (c + q.1 * d, q.2)) (by fun_prop)
    (fun _ h => ⟨affine_uIcc h.1, h.2⟩)), ?_, ?_⟩
  · intro t ht
    obtain ⟨L, e⟩ := h.linear _ (affine_uIcc ht)
    exact ⟨d • L, funext fun x => by unfold timeChange; rw [e]; rfl⟩
  intro s hs t ht y hy
  rcases eq_or_ne d 0 with rfl | ne
  · have e := hy.ni.eq_of_deriv_zero (by simpa [timeChange] using hy.deriv)
    rw [e]
    exact (h.left left_mem_uIcc).end_bound (y := fun _ => y s) cTraj_self
  · obtain ⟨z, hz, rfl⟩ := hy.of_time_change ne
    exact h.bound _ (affine_uIcc hs) _ (affine_uIcc ht) _ hz

theorem StableFlow.time_change
    (hs : StableFlow v (c + a * d) (c + b * d) x) :
    StableFlow (timeChange v c d) a b x :=
  let ⟨_, hy, i, _, l⟩ := hs
  ⟨_, hy.time_change, i, _, by rw [clin_timeChange]; exact l.time_change⟩

theorem StableFlow.of_time_change
    (hd : d ≠ 0) (hs : StableFlow (timeChange v c d) a b x) :
    StableFlow v (c + a * d) (c + b * d) x := by
  rw [← inv_change (v := v) (c := c) hd]
  apply StableFlow.time_change
  simpa only [inv_aff hd] using hs

omit [ModelVectorSpace X X₀] in
theorem stableFlow_self (hv : Regular (v a)) : StableFlow v a a x := by
  refine ⟨fun _ => x, cTraj_self, rfl, 1, zero_le_one, ?_, fun _ _ => ⟨_, rfl⟩, ?_⟩
  · refine ((hv.tangent uniqueDiffOn_univ).ni.comp
      ((NearlyInternalOn.const x).prod NearlyInternalOn.id.snd)
      (fun _ _ => ⟨trivial, trivial⟩)).congr ?_
    rintro ⟨t, z⟩ ⟨ht, _⟩
    obtain rfl : t = a := by simpa using ht
    simp [uncurry, clin]
  · simp

omit [ModelVectorSpace X X₀] in
theorem CTraj.toUnit (hy : CTraj v y (uIcc a b)) :
    CTraj (timeChange v a (b - a)) (fun t => y (a + t * (b - a))) (uIcc 0 1) := by
  apply CTraj.time_change
  simpa using hy

theorem LinStable.toUnit (h : LinStable v a b M) :
    LinStable (timeChange v a (b - a)) 0 1 M := by
  apply LinStable.time_change
  simpa using h

theorem stableFlow_toUnit (hv : Regular (v a)) :
    StableFlow (timeChange v a (b - a)) 0 1 x ↔ StableFlow v a b x := by
  constructor
  · intro h
    rcases eq_or_ne b a with rfl | ne
    · exact stableFlow_self hv
    · simpa using h.of_time_change (sub_ne_zero.mpr ne)
  · intro h
    apply StableFlow.time_change
    simpa using h

end Flow

end

end OAI.Analysis.AsymptoticField
