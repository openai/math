module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Statement
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Statement

/-!
# Common envelopes: transport, viscosity-dependent Hölder control and event fields
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Transport of common envelopes

* Parabolic/viscosity scaling
* Restart at a regular time

We speak of a hit (`Hits`) if the lifespan is the specified time
and one has the envelope estimate with the specified point.
-/

open Set Filter
open scoped Real Topology

namespace ViscosityControl

open scoped FastVector FastLp FastSob

local notation "H" => Sobolev 3 R3

namespace Events

theorem three : 2 ≤ 3 := by decide

theorem order3 : 2 ≤ (Weight.polynomial 3).order := three

theorem eq_of_after {T : EReal} {a b : ℝ} (hab : a < b)
    (h : ∀ t : ℝ, a ≤ t → ((t : EReal) < T ↔ t < b)) : T = b := by
  apply le_antisymm
  · exact le_of_not_gt (fun hlt => lt_irrefl _ ((h b hab.le).mp hlt))
  · by_contra! hlt
    have ha := (h a le_rfl).mpr hab
    obtain ⟨t, ht, ht'⟩ := EReal.exists_between_coe_real hlt
    exact ht.asymm ((h t (EReal.coe_le_coe_iff.mp (ha.trans ht).le)).mpr
      (EReal.coe_lt_coe_iff.mp ht'))

/-- New event when the new solution evaluates the old one at
`(r*t,s*x+b)`. -/
def move (r s : ℝ) (b : R3) (e : Event) : Event := (e.1 / r, s⁻¹ • (e.2 - b))

open StableCascade.Envelope (fee)

variable {r s : ℝ}

/-- Scaling event data with the solution. -/
def push (r s : ℝ) (b : R3) (f : H) : H := SobolevSolution.rescale (r / s) s b f

variable {ν μ : ℝ}

theorem resize (hν : 0 < ν) (hr : 0 < r) (hs : 0 < s)
    (vis : μ * s ^ 2 = r * ν) : SobolevSolution.Resize ν 1 μ 1 (r / s) r s :=
  ⟨hν, (div_pos hr hs).ne', hr, hs, vis, by simp [hs.ne']⟩

variable {C D : ℝ} {f : H} {e : Event}

/-- Transport of hits by parabolic and viscosity scaling; `fee` is one
possible constant after scaling. -/
theorem hits_push (hν : 0 < ν) (hr : 0 < r) (hs : 0 < s)
    (vis : μ * s ^ 2 = r * ν) (b : R3) (hd : Envelope.fee C r s b ≤ D)
    (h : Hits C ν f e) : Hits D μ (push r s b f) (move r s b e) := by
  refine ⟨(h.toEnvelope.resize hr hs b hd).congr ?_,
    eq_of_after (a := 0) (div_pos h.time_pos hr) ?_⟩
  · intro t ht
    have hl : ((r * t : ℝ) : EReal) < SobolevSolution.lifespan ν 1 f := by
      rw [h.life]
      exact EReal.coe_lt_coe ((lt_div_iff₀' hr).mp ht.2)
    funext x
    dsimp only
    rw [push, (resize hν hr hs vis).solution_eq three _ ht.1.le hl,
      SobolevSolution.rescale_apply three _ hs]
  · intro t _
    rw [push, (resize hν hr hs vis).lifespan_iff three, h.life, EReal.coe_lt_coe_iff]
    exact (lt_div_iff₀' hr).symm

theorem upper_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {v : X → ℝ} (hv : Continuous v) : ∃ B > 0, ∀ x, v x ≤ B := by
  obtain ⟨b, hb⟩ := (isCompact_range hv).bddAbove
  exact ⟨max 1 b, zero_lt_one.trans_le (le_max_left ..), fun x =>
    le_max_of_le_right (hb (mem_range_self x))⟩

theorem uniform_fee {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (C : ℝ) {r s : X → ℝ} {b : X → R3}
    (cr : Continuous r) (cs : Continuous s) (cb : Continuous b)
    (pr : ∀ x, 0 < r x) (ps : ∀ x, 0 < s x) :
    ∃ D > 0, ∀ x, Envelope.fee C (r x) (s x) (b x) ≤ D :=
  upper_bound (Envelope.continuous_fee C cr cs cb pr ps)

theorem push_amp (r : ℝ) (f : H) : push r 1 0 f = r • f := by
  rw [push, div_one, SobolevSolution.rescale_one three]

theorem move_amp (r : ℝ) (e : Event) : move r 1 0 e = (e.1 / r, e.2) := by simp [move]

/-! ### Restarting -/

variable {δ : ℝ}

theorem restart_hits (hν : 0 < ν) (hδ : 0 ≤ δ)
    (through : δ < SobolevSolution.lifespan ν 1 f) (hd : δ + C ≤ D)
    (speed : ∀ t ∈ Icc 0 δ, ∀ x, ‖SobolevSolution.solution ν 1 f t x‖ ≤ D)
    (h : Hits C ν (SobolevSolution.solution ν 1 f δ) e) :
    Hits D ν f (δ + e.1, e.2) := by
  have life : SobolevSolution.lifespan ν 1 f = ((δ + e.1 : ℝ) : EReal) := by
    refine eq_of_after (a := δ) (lt_add_of_pos_right _ h.time_pos) ?_
    intro t ht
    obtain ⟨s, hs, rfl⟩ := exists_nonneg_add_of_le ht
    rw [SobolevSolution.restart_lifespan order3 hν hδ through hs, h.life, EReal.coe_lt_coe_iff,
      add_lt_add_iff_left]
  refine ⟨Envelope.prepend hδ (h.toEnvelope.congr ?_) hd
    (fun t ht => speed t ⟨ht.1.le, ht.2⟩), life⟩
  intro t ht
  have hl : ((δ + t : ℝ) : EReal) < SobolevSolution.lifespan ν 1 f := by
    rw [life, EReal.coe_lt_coe_iff, add_lt_add_iff_left]
    exact ht.2
  dsimp only
  rw [SobolevSolution.restart order3 hν hδ ht.1.le hl]

theorem restart_global (hν : 0 < ν) (hδ : 0 ≤ δ)
    (through : δ < SobolevSolution.lifespan ν 1 f)
    (h : SobolevSolution.lifespan ν 1 (SobolevSolution.solution ν 1 f δ) = ⊤) :
    SobolevSolution.lifespan ν 1 f = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro t
  rcases le_total t δ with ht | ht
  · exact (EReal.coe_le_coe ht).trans_lt through
  obtain ⟨s, hs, rfl⟩ := exists_nonneg_add_of_le ht
  rw [SobolevSolution.restart_lifespan order3 hν hδ through hs, h]
  exact EReal.coe_lt_top _

end Events

/-!
## Hölder control on families with common envelopes

This follows Paper V, "Uniform dependence on the viscosity".
We do not need to assume Sobolev boundedness of the data in
the lemma: uniform (sup) boundedness follows from the envelope.

* `Hits.first`, `fixed_holder`: transfer IV's results on mild solutions.
  The latter gives ordinary event distance (no square on space), at the
  cost of unspecified positive exponent.
* `normalize`: common envelopes are preserved by the change to viscosity
  one, uniformly on compact viscosity ranges.
* `comparison`: apply `fixed_holder` after normalizing; estimate input
  distance in terms of unnormalized distance (`input_bound`), and output
  distance the other way around (`output_bound`). Cap the exponent at 1.
  This still gives a bound for ordinary distance. `Comparison.holder`
  recovers (holder).
* `eventField`: instantiate this on the product of a set of data with a
  compact viscosity set, getting all event-field properties from mere
  existence of hits with uniform constant.
-/

/-- Paper IV's target implies the stable singularity
hypothesis of Paper V. -/
theorem stable_of_IV (h : StableCascade.StableFirstSingularities) : StableSingularity := by
  obtain ⟨p, _, _, sol, smooth, compact, _, _, _, C, _, ball, _⟩ := h 1 zero_lt_one 0
  obtain ⟨r, hr, e, hits, _⟩ := ball
  refine ⟨p, ⟨sol, smooth, compact⟩, r, hr, C, fun f hf => ?_⟩
  have hit := hits f hf.1 (by rw [← dist_eq_norm]; exact hf.2)
  exact ⟨e f, hit.envelope, hit.lifespan⟩

open Events

variable {C ν : ℝ} {f : H} {e : Event}

theorem First.unique {D : ℝ} {d : Event} (h : First C ν f e) (h' : Hits D ν f d) : e = d := by
  have t : e.1 = d.1 := EReal.coe_eq_coe_iff.mp (h.life.symm.trans h'.life)
  have sing := (h.singular_iff _).mpr rfl
  rw [t] at sing
  exact Prod.ext t (h'.eq_of_singular sing)

theorem Hits.eq_mild (h : Hits C ν f e) (hν : 0 < ν) :
    EqOn (fun t => (SobolevSolution.solution ν 1 f t : R3 → R3))
      (BoundedMild.velocity ν (f.toLp ⊤)) (Ioo 0 e.1) := by
  intro t ht
  have hl : t < SobolevSolution.lifespan ν 1 f := by rw [h.life]; exact EReal.coe_lt_coe ht.2
  exact (BoundedMild.velocity_toLp (SobolevSolution.good_polynomial three) hν ht.1.le hl).symm

theorem Hits.mild (h : Hits C ν f e) (hν : 0 < ν) :
    BoundedMild.lifespan ν (f.toLp ⊤) = e.1 ∧
      Envelope C e.1 e.2 (BoundedMild.velocity ν (f.toLp ⊤)) :=
  ⟨(BoundedMild.lifespan_toLp (SobolevSolution.good_polynomial three) hν _).trans h.life,
    h.congr (h.eq_mild hν)⟩

section

variable [StableCascade.EventTheory]

theorem Hits.first (h : Hits C ν f e) (hν : 0 < ν) : First C ν f e := by
  obtain ⟨life, env⟩ := h.mild hν
  have sing := (EventTheory.unique_site hν _ life env _).mpr rfl
  exact ⟨h, fun z => ⟨fun hz => h.eq_of_singular hz,
    fun he => he.symm ▸ sing.congr (h.eq_mild hν).symm⟩⟩

theorem fixed_holder (hν : 0 < ν) (C : ℝ) :
    ∃ α > (0 : ℝ), ∃ K > 0, ∀ (f g : H) (e d : Event),
      Hits C ν f e → Hits C ν g d →
      dist e d ≤ K * ‖f.toBoundedContinuous - g.toBoundedContinuous‖ ^ α := by
  obtain ⟨α, ha, K, hk, h⟩ := EventTheory.event_holder ν C hν
  refine ⟨α, ha, K, hk, fun f g e d hf hg => ?_⟩
  rw [← map_sub, ← HartleySpace.norm_toLp_top order3, map_sub]
  exact h _ _ _ _ (hf.mild hν).1 (hf.mild hν).2 (hg.mild hν).1 (hg.mild hν).2

end

namespace Events

/-- Distance on the input side. -/
def gap (ν : ℝ) (f : H) (μ : ℝ) (g : H) := ‖f.toBoundedContinuous - g.toBoundedContinuous‖ + |ν - μ|

variable {μ : ℝ} {g : H} {d : Event}

theorem visc_gap (ν : ℝ) (f : H) (μ : ℝ) (g : H) : |ν - μ| ≤ gap ν f μ g :=
  le_add_of_nonneg_left (norm_nonneg _)

theorem gap_nonneg (ν : ℝ) (f : H) (μ : ℝ) (g : H) : 0 ≤ gap ν f μ g := by
  unfold gap; positivity

theorem dist_bound (hf : Hits C ν f e) (hg : Hits C μ g d) : dist e d ≤ 2 * C := by
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  refine max_le (abs_le.mpr ⟨?_, ?_⟩) ?_
  · linarith only [hf.pos, hf.time_pos, hg.upper]
  · linarith only [hf.pos, hg.time_pos, hf.upper]
  · simpa only [two_mul] using norm_sub_le_of_le hf.loc hg.loc

def atLaunch (C : ℝ) := C * (1 + 1 / √(C⁻¹ / 2))

theorem launch_bound (hf : Hits C ν f e) (hν : 0 < ν) :
    ‖f.toBoundedContinuous‖ ≤ atLaunch C := by
  have lwp := SobolevSolution.lwp ℝ order3 hν 1
  have cp := hf.pos
  have hm : 0 < C⁻¹ / 2 := by positivity
  have he := (half_lt_self (inv_pos.mpr cp)).trans_le hf.lower
  have hl : ((C⁻¹ / 2 : ℝ) : EReal) < SobolevSolution.lifespan ν 1 f := by
    rw [hf.life]; exact EReal.coe_lt_coe he
  have hc := (HartleySpace.toBoundedContinuous.continuous.comp_continuousOn (lwp.continuous hl)).norm
  have lim := ((hc 0 (left_mem_Icc.mpr hm.le)).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioc_mem_nhdsGT hm) Ioc_subset_Icc_self)).tendsto
  simp only [Function.comp_apply, lwp.solution_zero f] at lim
  apply le_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT hm] with t ht
  unfold atLaunch
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  rw [HartleySpace.toBoundedContinuous_apply order3]
  apply (hf.speed t ⟨ht.1, ht.2.trans_lt he⟩ x).trans
  gcongr
  refine le_add_of_le_of_nonneg (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl ht.2).trans
    ((add_halves _).trans_le hf.lower))

/-- If `ν u` and `μ v` are close, then so are `u` and `v`. Used
for both initial velocities and event times. -/
theorem change_units {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {A B M : ℝ} (hν : 0 < ν) (ha : ν⁻¹ ≤ A) (hb : ‖v‖ ≤ B)
    (h : ‖ν • u - μ • v‖ ≤ M) :
    ‖u - v‖ ≤ A * (M + |ν - μ| * B) := by
  rw [← inv_mul_cancel_left₀ hν.ne' ‖u - v‖, ← norm_smul_of_nonneg hν.le, smul_sub]
  refine mul_le_mul ha ?_ (norm_nonneg _) ((inv_pos.mpr hν).le.trans ha)
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add h ?_)
  rw [norm_sub_rev, ← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

def normalized (ν : ℝ) (e : Event) : Event := (ν * e.1, e.2)

theorem input_bound {A B : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (f : H)
    (ha : ν⁻¹ ≤ A) (hb : ‖(μ⁻¹ • g).toBoundedContinuous‖ ≤ B) :
    ‖(ν⁻¹ • f).toBoundedContinuous - (μ⁻¹ • g).toBoundedContinuous‖ ≤ A * (1 + B) * gap ν f μ g := by
  have b : 0 ≤ B := (norm_nonneg _).trans hb
  have a : 0 ≤ A := (inv_pos.mpr hν).le.trans ha
  apply (change_units (μ := μ) (M := gap ν f μ g) hν ha hb ?_).trans
  · rw [mul_assoc A (1 + B), add_mul, one_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (visc_gap ..) b)) a
  · rw [map_smul, map_smul, smul_inv_smul₀ hν.ne', smul_inv_smul₀ hμ.ne']
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem output_bound (hν : 0 < ν) {A : ℝ} (ha : ν⁻¹ ≤ A) (a : 1 ≤ A)
    (hd : Hits C μ g d) (e : Event) :
    dist e d ≤ A * (dist (normalized ν e) (normalized μ d) + |ν - μ| * C) := by
  rw [Prod.dist_eq, dist_eq_norm]
  apply max_le
  · refine change_units hν ha ((Real.norm_of_nonneg hd.time_pos.le).trans_le hd.upper) ?_
    rw [Prod.dist_eq, dist_eq_norm]
    exact le_max_left ..
  · have := hd.pos
    apply le_trans _ (le_mul_of_one_le_left (by positivity) a)
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [Prod.dist_eq]
    exact le_max_right ..

theorem truncate {A B M x y α : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hm : 0 < M) (hp : 0 < α) (hx : 0 ≤ x)
    (hy : y ≤ 2 * C) (h : y ≤ A * (M * (B * x) ^ α + x * C)) :
    y ≤ max (2 * C) (A * (M * B ^ α + C)) * x ^ (min α 1) := by
  rcases le_total 1 x with hx' | hx'
  · exact (hy.trans (le_max_left ..)).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hx' (by positivity)))
  · calc
      y ≤ A * (M * (B * x) ^ α + x * C) := h
      _ ≤ A * (M * B ^ α + C) * (x ^ (min α 1)) := by
        rw [Real.mul_rpow hb.le hx, ← mul_assoc M,
          mul_assoc A (M * _ + C), add_mul, mul_comm x C]
        gcongr 3
        · exact Real.rpow_le_rpow_of_exponent_ge_of_imp hx hx' (min_le_left ..)
            (fun _ h => absurd h hp.ne')
        · exact (Real.rpow_one x).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_ge_of_imp hx hx' (min_le_right ..)
              (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

structure Comparison (C : ℝ) (K : Set ℝ) (M γ : ℝ) : Prop where
  coef : 0 < M
  expo : γ ∈ Ioc (0 : ℝ) 1
  bound (ν μ : K) {f g : H} {e d : Event} :
    Hits C ν f e → Hits C μ g d → dist e d ≤ M * gap ν f μ g ^ γ

variable {K : Set ℝ}

section
variable [CompactSpace K] (hK : K ⊆ Ioi 0)
include hK

theorem normalize (C : ℝ) :
    ∃ D > 0, ∀ ν : K, ∀ {f : H} {e : Event}, Hits C ν f e →
      Hits D 1 (ν.val⁻¹ • f) (normalized ν e) := by
  have p (ν : K) : 0 < ν.val := hK ν.property
  obtain ⟨D, hd, fee⟩ := uniform_fee C (b := fun _ => 0)
    (continuous_subtype_val.inv₀ (fun ν => (p ν).ne'))
    continuous_const continuous_const (fun ν => inv_pos.mpr (p ν)) (fun _ => zero_lt_one)
  refine ⟨D, hd, fun ν f e h => ?_⟩
  have vis : 1 * 1 ^ 2 = ν.val⁻¹ * ν.val := by rw [inv_mul_cancel₀ (p ν).ne']; ring
  have t := hits_push (p ν) (inv_pos.mpr (p ν)) zero_lt_one vis 0 (fee ν) h
  rwa [push_amp, move_amp, div_inv_eq_mul, mul_comm] at t

variable [StableCascade.EventTheory]

/-- Joint event estimate, via unit viscosity. -/
theorem comparison (hc : 0 < C) : ∃ M γ, Comparison C K M γ := by
  have p (ν : K) : 0 < ν.val := hK ν.property
  obtain ⟨a, ha, ha'⟩ := upper_bound (continuous_subtype_val.inv₀ (fun ν => (p ν).ne'))
  let A := max a 1
  have av : 0 < A := by unfold A; positivity
  obtain ⟨D, hd, scale⟩ := normalize hK C
  obtain ⟨α, hp, M, hm, cmp⟩ := fixed_holder zero_lt_one D
  let B := A * (1 + atLaunch D)
  have bv : 0 < B := by unfold B atLaunch; positivity
  refine ⟨max (2 * C) (A * (M * B ^ α + C)), min α 1, by positivity,
    ⟨by positivity, min_le_right ..⟩, ?_⟩
  intro ν μ f g e d hf hg
  have an : ν.val⁻¹ ≤ A := le_max_of_le_left (ha' ν)
  have he := scale ν hf
  have hd' := scale μ hg
  have size := input_bound (p ν) (p μ) f an (launch_bound hd' zero_lt_one)
  have pair := cmp _ _ _ _ he hd'
  have both := pair.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (norm_nonneg _) size hp.le) hm.le)
  apply truncate av bv hc hm hp (gap_nonneg ..) (dist_bound hf hg)
  apply (output_bound (p ν) an (le_max_right ..) hg e).trans
  exact mul_le_mul_of_nonneg_left (add_le_add both
    (mul_le_mul_of_nonneg_right (visc_gap ..) hc.le)) av.le

end

variable {M γ : ℝ}

theorem Comparison.holder (h : Comparison C K M γ)
    (ν μ : K) (hf : Hits C ν f e) (hg : Hits C μ g d) :
    EventEstimate ((1 + 2 * C) * M) γ ν f e μ g d := by
  have de := h.bound ν μ hf hg
  have db := dist_bound hf hg
  have p := hf.pos
  have comp : ‖e.2 - d.2‖ ≤ dist e d := by
    rw [Prod.dist_eq, ← dist_eq_norm]
    exact le_max_right ..
  calc
    _ ≤ dist e d + (2 * C) * dist e d := by
      rw [sq]
      refine add_le_add ?_ (mul_le_mul (comp.trans db) comp (norm_nonneg _) (by positivity))
      rw [Prod.dist_eq, Real.dist_eq]
      exact le_max_left ..
    _ = (1 + 2 * C) * dist e d := by ring
    _ ≤ _ := by
      rw [mul_assoc (1 + 2 * C)]
      exact mul_le_mul_of_nonneg_left de (by positivity)

theorem Comparison.threshold (h : Comparison C K M γ) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ ν : K, ∀ {f g : H} {e d : Event},
      Hits C ν f e → Hits C ν g d → dist f g < r → dist e d < ε := by
  have hc : Continuous (fun x : H => M * ‖x.toBoundedContinuous‖ ^ γ) :=
    continuous_const.mul
      (HartleySpace.toBoundedContinuous.continuous.norm.rpow_const (fun _ => Or.inr h.expo.1.le))
  have hz : M * ‖(0 : H).toBoundedContinuous‖ ^ γ < ε := by simpa [h.expo.1.ne']
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto 0) (gt_mem_nhds hz))
  refine ⟨r, hr, fun ν f g e d hf hg hfg => (h.bound ν ν hf hg).trans_lt ?_⟩
  rw [gap, sub_self, abs_zero, add_zero, ← map_sub]
  exact sub (by simpa only [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] using hfg)

theorem Comparison.cont (h : Comparison C K M γ) (U : Set H)
    (sel : H → K → Event) (ok : ∀ f ∈ U, ∀ ν : K, Hits C ν f (sel f ν)) :
    ContinuousOn (fun x : H × K => sel x.1 x.2) (U ×ˢ univ) := by
  intro x hx
  let rhs (y : H × K) := M * gap y.2 y.1 x.2 x.1 ^ γ
  have hc : Continuous rhs :=
    continuous_const.mul ((show Continuous (fun y : H × K => gap y.2 y.1 x.2 x.1) by
      unfold gap; fun_prop).rpow_const (fun _ => Or.inr h.expo.1.le))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hz : rhs x < ε := by simpa [rhs, gap, h.expo.1.ne']
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((hc.tendsto x) (gt_mem_nhds hz))] with y hy hr
  exact (h.bound y.2 x.2 (ok _ hy.1 y.2) (ok _ hx.1 x.2)).trans_lt hr

variable [StableCascade.EventTheory]

theorem eventField [CompactSpace K] (hK : K ⊆ Ioi 0) {U : Set H}
    (hc : 0 < C) (hex : ∀ f ∈ U, ∀ ν : K, ∃ e, Hits C ν f e) :
    ∃ curve : H → C(K, Event), EventField U curve := by
  classical
  obtain ⟨M, γ, h⟩ := comparison hK hc
  choose! sel ok using hex
  have cont (f : H) (hf : f ∈ U) : Continuous (sel f) :=
    (h.cont U sel ok).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hf, trivial⟩)
  let curve (f : H) : C(K, Event) :=
    if hf : f ∈ U then ⟨sel f, cont f hf⟩ else 0
  have hit (f : H) (hf : f ∈ U) (ν : K) : Hits C ν f (curve f ν) := by
    dsimp only [curve]
    rw [dite_eq_left hf]
    exact ok f hf ν
  refine ⟨curve, ⟨C, hc, fun f hf ν => (hit f hf ν).first (hK ν.property)⟩,
    h.cont U _ hit, (1 + 2 * C) * M, mul_pos (by positivity) h.coef,
    γ, h.expo, ?_⟩
  exact fun f hf g hg ν μ => h.holder ν μ (hit f hf ν) (hit g hg μ)

end Events

variable {K : Set ℝ} {U : Set H} {curve : H → C(K, Event)}

theorem EventField.continuous_curves (h : EventField U curve) :
    ContinuousOn curve U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact h.continuous.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun x => ⟨x.1.property, trivial⟩)

theorem EventField.unique (h : EventField U curve) (hf : f ∈ U)
    (ν : K) (hit : Hits C ν f e) : curve f ν = e := by
  obtain ⟨_, _, first⟩ := h.first
  exact (first f hf ν).unique hit

theorem EventField.mono (h : EventField U curve) {V : Set H} (sub : V ⊆ U) :
    EventField V curve := by
  obtain ⟨C, hc, first⟩ := h.first
  obtain ⟨M, hm, γ, hp, est⟩ := h.holder
  exact ⟨⟨C, hc, fun f hf => first f (sub hf)⟩,
    h.continuous.mono (prod_mono sub Subset.rfl),
    M, hm, γ, hp, fun f hf g hg => est f (sub hf) g (sub hg)⟩

end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
