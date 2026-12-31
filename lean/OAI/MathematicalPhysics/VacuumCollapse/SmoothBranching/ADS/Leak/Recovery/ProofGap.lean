module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastFrontEpochCold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch.Channel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.ProofDock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsTail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsPitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Stretch
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Critical residual at the scale of a leakage gap

Compare ADS, Y Leak on the working gradient. At a given time window,
suppose our sliced pair is within a certain error of a narrow field
in the pair norm. When tested at high output, the critical estimate on
the gradient residual (after removing the hard potential and soft term)
can also be made to pay this gap, with a gain.

* `Starter.sliced_gap`: assume baseline crude and narrow-field
  estimates. We have both the narrow proxy and a very accurate local
  representative in boot bandwidths. Real-segment variation estimates
  apply where close enough to the representative and still in those
  broader bands. To get all the way to the sliced pair (with only
  a temporal frequency ceiling), we can afford a remainder estimated
  by Cauchy on a large complex circle.
* Also: tools for projecting and constructing the high tests. The
  wave component must be suitable for the critical estimate; we show
  the needed blindness to narrow fields even after this projection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Recovery

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Shared infrastructure dependencies among internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped Ultra.Auction
section

open Years Front Action RM Ultra Micro Null Front.Epoch
open scoped FastInstances FastInstances.Normed

/-! ### One complex variable -/

section
variable {f : ℂ → ℂ}

private theorem exists_large_deriv (hf : Differentiable ℂ f) :
    ∃ r : ℝ, (0 ≤ r ∧ r ≤ 1) ∧ ‖f 1 - f 0‖ ≤ 2 * ‖deriv f r‖ := by
  by_contra! hn
  have bd (z : ℂ) (hz : z ∈ segment ℝ (0 : ℂ) 1) : ‖deriv f z‖ ≤ ‖f 1 - f 0‖ / 2 := by
    rw [segment_eq_image'] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    simp only [sub_zero, Complex.real_smul, mul_one, zero_add]
    linarith only [hn r hr]
  have h := (convex_segment (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hf z) bd (left_mem_segment ..) (right_mem_segment ..)
  rw [sub_zero, norm_one, mul_one] at h
  linarith only [h, hn 0 ⟨le_rfl, zero_le_one⟩, norm_nonneg (deriv f (0 : ℝ))]

private theorem exists_large_value (hf : Differentiable ℂ f) {r : ℝ} (hr : 1 ≤ r) :
    ∃ z : ℂ, ‖z‖ = r ∧ ‖f 1 - f 0 - deriv f 0‖ ≤ 4 * ‖f z‖ / r ^ 2 := by
  have ne : (Metric.sphere (0 : ℂ) r).Nonempty :=
    ⟨r, by simp [abs_of_nonneg (zero_le_one.trans hr)]⟩
  obtain ⟨z, hz, b⟩ := (isCompact_sphere _ _).exists_isMaxOn ne hf.continuous.norm.continuousOn
  exact ⟨z, by simpa using hz, taylor_cauchy (fun w e => b (by simp [e])) hf.differentiableOn hr⟩

end

section
variable {b : Budget} {f : Hy (ℂ → ℂ)} {A r : Hy ℝ}

private theorem price_increment (hf : Ev (Differentiable ℂ f))
    (h : ∀ s : Hy ℝ, Ev (0 ≤ s ∧ s ≤ 1) → ‖deriv f s‖ ≲[b] A) :
    ‖f 1 - f 0‖ ≲[b] A := by
  have hg : Ev (∃ s : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ ‖f 1 - f 0‖ ≤ 2 * ‖deriv f s‖) :=
    hf.mono fun he => exists_large_deriv he
  obtain ⟨s, hs⟩ := ev_exists.mp hg
  aprice [hs, h s (hs.mono fun p => p.1)]

private theorem price_remainder (hf : Ev (Differentiable ℂ f)) (hr : Ev (1 ≤ r))
    (h : ∀ z : Hy ℂ, Ev (‖z‖ = r) → ‖f z‖ ≲[b] A) :
    ‖f 1 - f 0 - deriv f 0‖ ≲[b] A / r ^ 2 := by
  have hg : Ev (∃ z : ℂ, ‖z‖ = r ∧ ‖f 1 - f 0 - deriv f 0‖ ≤ 4 * ‖f z‖ / r ^ 2) :=
    (hf.and hr).mono fun p => exists_large_value p.1 p.2
  obtain ⟨z, hz⟩ := ev_exists.mp hg
  aprice [hz, h z (hz.mono fun p => p.1)]

end

private theorem deriv_scaled {F : RunField → ℂ} (x y : RunField)
    (hf : Differentiable ℂ (fun z : ℂ => F (x + z • y))) (s a : ℝ) (ha : 0 < a) :
    ‖deriv (fun z : ℂ => F (x + z • y)) s‖ =
      a * ‖deriv (fun z : ℂ => F (x + s • y + z • (a⁻¹ • y))) 0‖ := by
  have hd : HasDerivAt (fun z : ℂ => (s : ℂ) + z * (a⁻¹ : ℝ)) ((a⁻¹ : ℝ) : ℂ) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℂ)).mul_const
      ((a⁻¹ : ℝ) : ℂ)).const_add (s : ℂ)
  have he := ((hf _).hasDerivAt.comp 0 hd).deriv
  simp only [Function.comp_def, zero_mul, add_zero, add_smul, mul_smul, Complex.coe_smul,
    ← add_assoc] at he
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  rw [mul_comm a, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem plus_transfer {b : Budget} {u v : Hy ℂ} {C : Hy ℝ}
    (he : ‖u-v‖ ≲[b] C) (hv : ‖v‖ ≲[b] C) : ‖u‖ ≲[b] C :=
  (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_sub_add _ _)))
    (he.add hv))

variable [Request] [Design] [Scene]

structure Close [Kit] (x y : Hy RunField) (A : Hy ℝ) : Prop where
  dom : Ev (Drawable (x - y))
  bound : DNorm (x - y) ≲[faint] A

namespace Close

variable [Kit] {x y z : Hy RunField} {A B : Hy ℝ}

theorem mk' (hx : Ev (Drawable x)) (hy : Ev (Drawable y))
    (h : DNorm (x - y) ≲[faint] A) : Close x y A :=
  ⟨(hx.and hy).mono fun p => p.1.sub p.2, h⟩

theorem mono (h : Close x y A) (g : A ≲[faint] B) : Close x y B :=
  ⟨h.dom, h.bound.trans g⟩

theorem symm (h : Close x y A) : Close y x A where
  dom := h.dom.mono fun hd => neg_sub x y ▸ hd.neg
  bound := .trans (.of_ev_eq (.of_forall (by intro; rw [← neg_sub x y, DNorm_neg]))) h.bound

theorem trans (h : Close x y A) (g : Close y z A) : Close x z A where
  dom := (h.dom.and g.dom).mono fun p => sub_add_sub_cancel x y z ▸ p.1.add p.2
  bound := by
    have le : Ev (DNorm (x-z) ≤ DNorm (x-y) + DNorm (y-z)) :=
      (h.dom.and g.dom).mono fun p => by
        rw [← sub_add_sub_cancel x y z]
        exact DNorm_add_le p.1 p.2
    exact (.trans (.of_le (.of_forall (DNorm_nonneg _)) le) (h.bound.add g.bound))

theorem lerp (h : Close y x A) {s : Hy ℝ} (hs : s ≲[faint] 1) :
    Close (x + s • (y - x)) x A where
  dom := h.dom.mono fun hd => by simpa using hd.rsmul s
  bound := by simp only [add_sub_cancel_left, DNorm_rsmul]; aprice [hs, h.bound]

end Close

/-! ### Rate arithmetic -/

-- Dispersion on the hot window.

def glint [Moment] : ℝ := N ^ (-eps)

omit [Scene] in
theorem glint_pos [Moment] : 0 < glint := Real.rpow_pos_of_pos N_pos _

omit [Scene] in
theorem credit_pos [Moment] : 0 < credit := Real.rpow_pos_of_pos N_pos _

omit [Scene] in
theorem brim_pos [Moment] [Tempo] [Horizon] (t : ℝ) : 0 < brim t :=
  mul_pos (amp_pos _) (Real.rpow_pos_of_pos N_pos _)

namespace Lite

@[scoped price_rule faint 0] theorem widen : faint ≤ coarse := Budget.subpow_le_poly ..

attribute [scoped price_rule P] P_pos
attribute [scoped price_rule W] W_pos
attribute [scoped price_rule allowance] allowance_pos
attribute [scoped price_rule brim] brim_pos
attribute [scoped price_rule glint] glint_pos
attribute [scoped price_rule credit] credit_pos

attribute [scoped price_def] Significant

end Lite

/-! ### Critical estimate prices -/

structure Rain [Pace] [Span] (i : HPane) (β : Hy ℝ) : Prop where
  base : W (mark i) * (allowance (mark i) * price (P (mark i)) (allowance (mark i)) *
    (N ^ (-nullGain) + β ^ 2)) ≲[faint] glint * credit
  slope : price (P (mark i)) (allowance (mark i)) * (N ^ (-nullGain) + β)
    ≲[faint] credit

namespace Rain

attribute [local price_def] bootL bootP credit glint nullGain brim

open scoped Years.TimePrice Front.Epoch.Rates

variable [Sparse]

theorem credit_poly : credit ≐[coarse] 1 := by price []

theorem glint_le : glint ≲[faint] 1 := by price []

variable [Pace] [Timing] [Span] [GoodSpan]

theorem brim_poly (t : Hy ℝ) : brim t ≐[coarse] 1 := by price [amp_coarse t]

theorem brim_room (t : Hy ℝ) : brim t ≲[faint] allowance t := by price []

theorem room (t : Hy ℝ) : m ≲[faint] allowance t := by price [amp_low t]

theorem brim_le (t : Hy ℝ) : brim t ≲[faint] 1 := by price [Timing.amp_upper t]

theorem P_large (t : Hy ℝ) : 1 ≺[faint] P t := by price [Timing.P_lower t]

theorem pay (t : Hy ℝ) : 1 ≲[faint] P t * credit := by price [Timing.P_lower t]

theorem axle (t : Hy ℝ) : bootL t ≲[faint] N ^ 20 := by price [Stretch.shift t]

theorem n20 : (1 ≲[faint] N ^ 20) ∧ (N ^ 20 ≲[coarse] 1) := by price []

theorem wheel (t : Hy ℝ) : bootP t ≺[faint] P t := by price []

theorem wet (i : HPane) : Rain i glint := by
  have hp : price (P (mark i)) (allowance (mark i)) ≲[faint] N ^ (1000 * Years.eta) := by
    unfold price
    price [Timing.daylight (mark i)]
  exact ⟨by price [hp, Timing.W_amp (mark i)], by price [hp]⟩

theorem dry {i : HPane} (h : ¬ Hot i) : Rain i 1 := by
  have hp : price (P (mark i)) (allowance (mark i)) ≲[faint] N ^ (-8 * eps) := by
    unfold price
    price [cool h]
  exact ⟨by price [hp, Timing.W_amp (mark i)], by price [hp]⟩

end Rain

/-! ### Working fields

`Suit`: localized, aligned, under some working temporal ceiling,
and with the basic norm cap. `Slab`: also within the broad boot
bandwidths. `Slim`: below a sliding leakage threshold.
-/

variable [Pace] [Kit]

section
variable [Span]

structure Suit (i : HPane) (x : Hy RunField) : Prop
    extends Sized i x (brim (mark i)) where
  thin : Thin i x
  aligned : Ev (Aligned 0.2 x)

abbrev Broad (i : HPane) (x : Hy RunField) : Prop :=
  Bw (bootL (mark i)) (bootP (mark i)) x

structure Slab (i : HPane) (x : Hy RunField) : Prop extends Suit i x where
  broad : Broad i x

structure Slim (i : HPane) (a : Slide) (x : Hy RunField) : Prop extends Slab i x where
  lean : LeanBw a i x

end

open scoped Lite

variable [Sparse] [Timing] [BandAPI] [RatioAPI] [BaseAPI] [GalaxyAPI]
  [BrightSky] [ConAPI] [JointAPI] [AlignedAPI] [SplitAPI] [GraphAPI] [RoughAPI]

section
variable [Span] [GoodSpan] {i : HPane} {x y : Hy RunField} {s g : Hy ℝ}

theorem thin_of_dim {u : Slide} (hx : Dim (seam u (mark i)) x) : Thin i x := by
  obtain ⟨v, hv⟩ := exists_gt u
  refine ⟨seam v (mark i), .of_forall (seam_pos ..), RatioAPI.seam_lt_P _ _, ?_⟩
  apply Moot.dom_ev (hx _ (RatioAPI.seam_lt hv _))
  refine .of_forall fun j => ?_
  split
  · next h =>
    rw [projOp_apply]
    simp only [Set.mem_ofPred_eq, abs_of_pos (seam_pos ..), h.le, ite_true]
    exact le_rfl
  · simp

theorem acceptable_of_aligned (hm : Motif 8 x) (ha : Ev (Aligned 0.2 x)) :
    Acceptable x :=
  acceptable hm (ha.mono fun h => (AlignedAPI.mono h (by norm_num : (0.2:ℝ) ≤ 0.3)).cone)
    (ha.mono fun h => h.tt)

namespace Suit

theorem sub (hx : Suit i x) (hy : Suit i y) : Suit i (x-y) :=
  ⟨hx.toSized.sub hy.toSized, hx.thin.sub hy.thin, (hx.aligned.and hy.aligned).mono fun h =>
    h.1.sub h.2⟩

theorem player (hx : Suit i x) : Player i x :=
  (hx.toSized.mono (Rain.brim_le _)).player

theorem scaled_mirror (hx : Suit i x) (s : Hy ℝ) : Reflected (s • x) :=
  hx.aligned.mono fun h => (h.smul _).mirror

theorem test_unit (hx : Suit i x) (h : DNorm x ≲[faint] g) (hg : 1 ≲[coarse] g) :
    Tested i (g⁻¹ • x) :=
  ((hx.toSized.refine h).unit hg).tested (hx.thin.rsmul (by aprice [hg]))

end Suit

theorem d_of_motif (hx : Acceptable x) (hm : MotifOver 6 faint g x) :
    DNorm x ≲[faint] g :=
  DNorm_le_temp (by norm_num) hx.cone (by
    simpa only [Nat.cast_one] using (hm.lower (by decide : 1 ≤ 6)).temp)

theorem close_of_motif (hx : Acceptable x) (hy : Acceptable y)
    (hm : MotifOver 6 faint g (x-y)) : Close x y g := by
  have h := acceptable_sub hx hy
  exact ⟨h.drawable, d_of_motif h hm⟩

theorem six (hx : Sized i x g) (hw : Broad i x) (hg : 1 ≲[coarse] g) :
    MotifOver 6 faint (P (mark i)^6*g) x :=
  (hw.motif_amp hx.ball hg 6).mono (((Rain.wheel _).bound.pow _).mul .rfl)

theorem broad_rsmul (hw : Broad i x) (hs : s ≲[coarse] 1) : Broad i (s • x) := by
  have hc : ‖(s : ℂ)‖ ≲[coarse] 1 := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    aprice [hs]
  simpa only [Complex.coe_smul] using hw.smul hc

theorem broader (hw : Broad i x) :
    ∃ p : Hy ℝ, Ev (0 < p) ∧ p ≺[faint] P (mark i) ∧ Bw (N^20) p x :=
  ⟨_, .of_forall (bootP_pos _), Rain.wheel _, hw.widen
    ⟨Rain.n20.1, Rain.n20.2, hw.axes.p_lo, hw.axes.p_hi⟩ (Rain.axle _) .rfl⟩

namespace Slab

theorem make (ha : Ev (Aligned 0.2 x)) (hn : Around x i) (hw : Broad i x)
    (hb : DNorm x ≲[faint] brim (mark i)) :
    Slab i x :=
  ⟨⟨⟨acceptable_of_aligned (hw.motif _) ha, hn, hb⟩,
    .of_bw hw (.of_forall (bootP_pos _)) (Rain.wheel _), ha⟩, hw⟩

theorem lerp (hx : Slab i x) (hy : Slab i y) (hs : s ≲[faint] 1) :
    Slab i (x + s • (y-x)) := by
  have hc := hs.mono Lite.widen
  have hd := hy.toSuit.sub hx.toSuit
  have h := hx.toSized.add ((hd.toSized.rsmul hc).mono (by aprice [hs]))

  exact make ((hx.aligned.and hd.aligned).mono fun p => p.1.add (p.2.smul s))
    h.around (hx.broad.add (broad_rsmul (hy.broad.sub hx.broad) hc)) h.bound

end Slab

theorem Slim.make {a : Slide} (ha : Ev (Aligned 0.2 x)) (hn : Around x i) (hw : LeanBw a i x)
    (hb : DNorm x ≲[faint] brim (mark i)) :
    Slim i a x :=
  ⟨.make ha hn (hw.widen (RatioAPI.boot_axes _).toAxes
    (RatioAPI.axle_lt_boot _ _).bound (RatioAPI.wheel_lt_boot _ _).bound) hb, hw⟩

end

theorem scale_acceptable {x : Hy RunField} {z : Hy ℂ} (hx : Acceptable x)
    (hz : ‖z‖ ≲[coarse] 1) : Acceptable (z • x) where
  motif := by simpa only [one_mul] using hx.motif.smul hz
  cone := hx.cone.mono fun h => by rw [map_smul]; exact h.smul _
  tt := hx.tt.mono fun h => by rw [map_smul]; exact h.smul _
  drawable := hx.drawable.mono fun h => h.smul _

theorem slant [Span] [GoodSpan] {i : HPane} {x d : Hy RunField} {g : Hy ℝ} {z : Hy ℂ}
    (hx : Slab i x) (hd : Suit i d) (hm : MotifOver 6 faint (P (mark i)^6*g) d)
    (hg : 1 ≲[coarse] g) (hz : Ev (‖z‖ = g⁻¹)) :
    Sized i (x + z • d) (P (mark i)^6) ∧ MotifOver 6 faint (P (mark i)^6) (x + z • d) := by
  have hc : ‖z‖ ≲[coarse] 1 := by aprice [hg, hz]
  have h := acceptable_add hx.toAcceptable (scale_acceptable hd.toAcceptable hc)
  have hm' : MotifOver 6 faint (P (mark i)^6) (x + z • d) :=
    ((six (Sized.of_player hx.player) hx.broad .rfl).mono (by aprice [])).add
      ((hm.smul (.of_ev_eq hz)).mono (by aprice []))
  exact ⟨⟨h, hx.around.add (hd.around.smul hc), d_of_motif h hm'⟩, hm'⟩

/-! ### Stellar fillers and test estimates -/

variable [Dial] [Fleet] [Vessel] [Bench] [Tow] [Cargo] [Meter]
  [RawKit] [Stage] [Null.Tie] [RakeData] [Potentials] [Press]
  [Channel] [Critical] [FloorAPI] [TailAPI]
variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp]

/-- The filler condition, including the approximation needed for dispersion. -/
structure Fresh (i : HPane) (x : Hy RunField) : Prop extends Slab i x where
  close : Close x (Wide i pairX) (glint / W (mark i))

variable {i : HPane} {x y d : Hy RunField} {F : Hy RawField} {s A : Hy ℝ}

namespace Fresh

theorem lerp (hx : Fresh i x) (hy : Fresh i y) (hs : s ≲[faint] 1) :
    Fresh i (x + s • (y-x)) :=
  ⟨hx.toSlab.lerp hy.toSlab hs,
    ((hy.close.trans hx.close.symm).lerp hs).trans hx.close⟩

theorem target (hx : Fresh i x) (hF : GoodForce F) :
    ∃ β : Hy ℝ, Rain i β ∧ Target i F x (allowance (mark i)) β := by
  have hb (β : Hy ℝ) (h : Stellar i ((allowance (mark i))⁻¹ • x) β) :
      Target i F x (allowance (mark i)) β :=
    ⟨hF, .of_forall (allowance_pos _), allowance_coarse _, Rain.room _, h⟩
  by_cases hi : Hot i
  · refine ⟨glint, .wet _, hb _ ?_⟩
    exact Channel.star hi (.of_forall glint_pos.le) .rfl Rain.glint_le hx.around
      (broader hx.broad) (hx.aligned.mono fun h => h.mirror) hx.cone hx.tt
      (by aprice [hx.close.bound])

  · refine ⟨1, .dry hi, hb _ (.of_tested ?_ (hx.scaled_mirror _) (broader (broad_rsmul hx.broad ?_)))⟩
    · exact hx.test_unit (hx.bound.trans (Rain.brim_room _)) (allowance_coarse _).2
    · aprice [allowance_coarse (mark i)]

end Fresh

/-- Two baseline estimates and slot properties for a given test. -/
structure Starter (i : HPane) (a : Slide) (F : Hy RawField) (t : Hy RunField) : Prop where
  force : GoodForce F
  tested : Tested i t
  low {x : Hy RunField} (hx : Slim i a x) : ‖residual F x t‖ ≺[coarse] 1
  crude {x : Hy RunField} (hx : Sized i x (P (mark i)^6))
      (hm : MotifOver 6 faint (P (mark i)^6) x) :
    ‖residual F x t‖ ≲[faint] P (mark i)^1000

variable {a : Slide} {t : Hy RunField}

namespace Starter
variable (h : Starter i a F t)
include h

theorem base (hx : Fresh i x) : ‖residual F x t‖ ≲[faint] credit * (glint / W (mark i)) := by
  obtain ⟨β, hr, hb⟩ := hx.target h.force
  aprice [hr.base, Critical.basic hb h.tested]

omit h in
theorem diff (F : Hy RawField) (t x d : Hy RunField) :
    Ev (Differentiable ℂ (fun z : ℂ => residual F (x + z • d) t)) :=
  Critical.differentiable.mono fun hd => hd F x d t

theorem slope (hx : Fresh i (x + s • d)) (hd : Suit i d) (hb : DNorm d ≲[faint] A)
    (hp : Ev (0 < A)) (ha : 1 ≲[coarse] A) :
    ‖deriv (fun z : ℂ => residual F (x + z • d) t) s‖ ≲[faint] credit * A := by
  obtain ⟨β, hr, hx'⟩ := hx.target h.force
  have hvar := (Critical.variation hx' h.tested (hd.test_unit hb ha)
    (hd.scaled_mirror _)).trans hr.slope
  have he : Ev (‖deriv (fun z : ℂ => residual F (x + z • d) t) s‖ = A *
      ‖deriv (fun z : ℂ => residual F (x + s • d + z • (A⁻¹ • d)) t) 0‖) :=
    (hp.and (diff F t x d)).mono fun p =>
      deriv_scaled (F := fun y => residual F y t) x d p.2 s _ p.1
  aprice [he, hvar]

theorem along (hx : Fresh i x) (hy : Fresh i y) (hc : Close y x A)
    (hp : Ev (0 < A)) (ha : 1 ≲[coarse] A) :
    ‖residual F y t - residual F x t‖ ≲[faint] credit * A := by
  have he := price_increment (b := faint) (A := credit*A) (diff F t x (y-x))
    (fun r hr => h.slope (hx.lerp hy (by aprice [hr])) (hy.toSuit.sub hx.toSuit)
      hc.bound hp ha)
  simpa only [one_smul, zero_smul, add_sub_cancel, add_zero] using he

/-- Read the value at a fresh filler via the estimate itself, or at
smaller targets via variations interpolating from a slimmer filler. -/
theorem value (hx : Fresh i x) {q : Hy RunField} (hq : Slim i a q)
    (hc : Close x q A) (hp : Ev (0 < A)) (ha : 1 ≲[coarse] A) :
    ‖residual F x t‖ ≲[faint] credit * A := by
  rcases faint.total A (glint / W (mark i)) with hlo | hhi
  · have hf : Fresh i q := ⟨hq.toSlab, (hc.symm.mono hlo).trans hx.close⟩
    exact plus_transfer (h.along hf hx hc hp ha) (by aprice [h.low hq, ha, Rain.credit_poly])
  · exact (h.base hx).trans (.mul .rfl hhi)

/-- Continue to a filler not necessarily broad. Read the value and first
derivative at a fresh filler and pay for a second-order remainder
using some extra derivatives on the field. -/
theorem onward {g : Hy ℝ} (hx : Fresh i x) (hy : Suit i y)
    (hc : Close y x A) (hp : Ev (0 < A)) (ha : 1 ≲[coarse] A)
    (hm : MotifOver 6 faint (P (mark i)^6*g) (y-x))
    (hg : 1 ≲[coarse] g) (hs : Ev (1 ≤ g⁻¹)) (hpays : P (mark i)^1000 / (g⁻¹)^2 ≲[faint] credit*A) :
    ‖residual F y t - residual F x t‖ ≲[faint] credit * A := by
  have hm' := price_remainder (diff F t x (y-x)) hs (fun z hz =>
    let hz' := slant hx.toSlab (hy.sub hx.toSuit) hm hg hz
    h.crude hz'.1 hz'.2)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hm'
  refine plus_transfer (hm'.trans hpays) ?_
  simpa only [Complex.ofReal_zero] using h.slope (x := x) (s := 0)
    (by simpa using hx) (hy.sub hx.toSuit) hc.bound hp ha

end Starter

/-- Comparing the sliced field, a fresh filler and a slimmer filler. -/
structure Gap (i : HPane) (a : Slide) (y z q : Hy RunField) (g A : Hy ℝ) : Prop where
  sliced : Suit i y
  broad : Fresh i z
  slim : Slim i a q
  motif : MotifOver 6 faint g (y-z)
  close : Close y q A
  positive : Ev (0 < A)
  floor : 1 ≲[coarse] A
  pay : P (mark i)^1000 / (g⁻¹)^2 ≲[faint] credit*A

  room : g ≲[faint] glint / W (mark i)
  poly : 1 ≲[coarse] g
  small : Ev (1 ≤ g⁻¹)

namespace Gap
variable {z q : Hy RunField} {g : Hy ℝ}

/-- We can always find a fresh filler to expand at. -/
theorem choice (H : Gap i a y z q g A) :
    ∃ x : Hy RunField, Fresh i x ∧ Close y x A ∧ MotifOver 6 faint (P (mark i)^6*g) (y-x) := by
  have hc := close_of_motif H.sliced.toAcceptable H.broad.toAcceptable H.motif
  have hm : MotifOver 6 faint (P (mark i)^6*g) (y-z) :=
    H.motif.mono (by aprice [Rain.P_large (mark i)])
  rcases faint.total g A with hlo | hhi
  · exact ⟨z, H.broad, hc.mono hlo, hm⟩
  · have hz := hc.symm.trans (H.close.mono hhi)
    refine ⟨q, ⟨H.slim.toSlab, (hz.symm.mono H.room).trans H.broad.close⟩, H.close, ?_⟩
    have hm' := six ((H.broad.toSized.sub H.slim.toSized).refine hz.bound)
      (H.broad.broad.sub H.slim.broad) H.poly
    simpa only [sub_add_sub_cancel] using hm.add hm'

theorem recover (H : Gap i a y z q g A) (h : Starter i a F t) :
    ‖residual F y t‖ ≲[faint] credit * A := by
  obtain ⟨x, hx, hc, hm⟩ := H.choice
  exact plus_transfer (h.onward hx H.sliced hc H.positive H.floor hm H.poly H.small H.pay)
    (h.value hx H.slim (hc.symm.trans H.close) H.positive H.floor)

end Gap

/-! ### Global cap -/

structure Sheltered (x : Hy RunField) : Prop where
  motif : Motif 8 x
  aligned : Ev (Aligned 0.2 x)
  cap (i : HPane) : DNorm (Wide i x) ≲[faint] brim (mark i)

namespace Sheltered

theorem acceptable (hx : Sheltered x) : Acceptable x :=
  acceptable_of_aligned hx.motif hx.aligned

theorem sized (hx : Sheltered x) (i : HPane) : Sized i (Wide i x) (brim (mark i)) :=
  sized_wide i le_rfl hx.motif (hx.aligned.mono fun h => h.cone) hx.acceptable.tt (hx.cap i)

open scoped Years.TimePrice in
theorem pair : Sheltered pairX := by
  have h := FloorAPI.manifest
  exact ⟨h.motifX.lower (by price []),
    h.aligned.mono fun g => AlignedAPI.mono g (by norm_num), h.cap⟩

theorem sliced {f : Hy ℝ} (hf : Wager f) (u : Slide) : Sheltered (slice u pairX) := by
  have h := TailAPI.report hf u
  exact ⟨h.motif, h.aligned.mono fun g => AlignedAPI.mono g (by norm_num), h.cap⟩

private theorem brim_halo {j : HPane} (h : Halo i j) :
    brim (mark i) ≲[faint] brim (mark j) := by
  have hd := Timing.drift (mark i) (mark j) (by
    change |foldTime (mark i - mark j)| ≲ d ^ (-2 : ℝ) at h
    price [h])
  have he : Ev (0 < amp (mark i) ∧ amp (mark i) ≤ 2 * amp (mark j)) :=
    hd.mono fun p => ⟨amp_pos _, p.2.2.1⟩
  exact (.mul (by aprice [he]) .rfl)

theorem localize (hx : Suit i x) : Sheltered x := by
  refine ⟨hx.motif, hx.aligned, fun j => ?_⟩
  by_cases h : Halo i j
  · exact ((DNorm_Wide hx.drawable j).mono faint.base_le).trans
      (hx.bound.trans (brim_halo h))
  have hm : Moot (Wide j x) := by
    have ha (k : HPane) (hk : Halo j k) : Agree x 0 k :=
      hx.around.away (fun g => h (g.trans hk.symm))
    simpa only [sub_zero] using moot_Wide ha
  have hcone : Ev (InCone 0.3 (wavePart (Wide j x))) :=
    hx.aligned.mono fun g =>
      (AlignedAPI.mono (AlignedAPI.aligned_Wide g j) (by norm_num : _ ≤ (0.3:ℝ))).cone
  have h1 : Motif 1 (Wide j x) :=
    (hx.motif.lower (by decide : 1 ≤ 8)).rough₁ ((smooth_Wide _ j).rough.tt le_rfl)
  have hsmall := DNorm_moot (by norm_num) hcone (by simpa using h1.temp) hm
  aprice [hsmall, Rain.brim_poly (mark j)]

end Sheltered

/-! ### Upgrade for the sliced field -/

variable {f r : Hy ℝ}

theorem suit_sliced (hf : Wager f) (u : Slide) (i : HPane) :
    Suit i (Wide i (slice u pairX)) := by
  have h := TailAPI.report hf u
  exact ⟨(Sheltered.sliced hf u).sized i, thin_of_dim (h.dim i),
    h.aligned.mono fun g => AlignedAPI.mono (AlignedAPI.aligned_Wide g i) (by norm_num)⟩

theorem Starter.sliced_gap (h : Starter i a F t) (hf : Wager f) (ht : Tab f r) (u : Slide)
    (hi : Significant i) :
    W (mark i) * ‖residual F (Wide i (slice u pairX)) t‖ ≲[faint] credit*r := by
  obtain ⟨g, z, hp⟩ := (TailAPI.report hf u).preview hi
  obtain ⟨q, ha, hn, hw, hb, he⟩ := ht.memo i a u
  have hz := Slab.make (hp.aligned.mono fun g => AlignedAPI.mono g (by norm_num))
    hp.around hp.bw hp.cap
  have hr : g ≲[faint] glint / W (mark i) := by unfold glint; aprice [hp.close]
  have hfresh : Fresh i z :=
    ⟨hz, (close_of_motif ((Sheltered.pair.sized i).toAcceptable)
      hz.toAcceptable hp.original).symm.mono hr⟩
  have hy := suit_sliced hf u i
  have hq := Slim.make ha hn hw hb
  have hp' := Rain.P_large (mark i)
  have hg : Gap i a (Wide i (slice u pairX)) z q g (r / W (mark i)) :=
    { sliced := hy
      broad := hfresh
      slim := hq
      motif := hp.sliced
      close := .mk' hy.drawable hq.drawable (by aprice [he])
      positive := by aprice [ht.pos]
      floor := by aprice [ht.poly, W_high (mark i)]
      pay := by aprice [hp.square, ht.floor, hp', Rain.pay (mark i)]
      room := hr
      poly := hp.poly.2
      small := by aprice [hp.small, hp.pos, hp'] }
  aprice [hg.recover h]

end

open Years Front Action RM Ultra Micro Null Front.Epoch
open scoped FastInstances FastInstances.Normed Lite

/-! ### Transfers and probe calculus -/

section

variable {I J : Type} [Period]

/-- Support for time-frequency ceilings. -/
def Same (T : COp I J) : Prop :=
  ∀ j i, T.get j i ≠ 0 → |tau j.1.1| = |tau i.1.1|

namespace Same

theorem dag {T : COp I J} (h : Same T) : Same T† := by
  intro i j he
  exact (h _ _ (by simpa [MatOp.dag_get] using he)).symm

theorem left : Same (sumLeft (I := I) (J := J)) := by
  intro j i h
  classical
  simp [sumLeft, MatOp.reindex_get, unit_apply] at h
  subst i
  rfl

theorem right : Same (sumRight (I := I) (J := J)) := by
  intro j i h
  classical
  simp [sumRight, MatOp.reindex_get, unit_apply] at h
  subst i
  rfl

theorem pin [JointAPI] (p : Pin) : Same p.op := by
  intro j i h
  rw [Pin.op, projectTT_eq, coneBump, csp_eq, cjoint_mul] at h
  rw [(cjoint_support _ h).1]

end Same

end

variable [Request] [Design] [Scene]

structure Ceiling {I : Type} (i : HPane) (r : Hy ℝ) (x : Hy (CField I)) : Prop where
  motif : Motif 8 x
  near : RM.Near x i
  dim : Dim r x

variable [RoughAPI] [BaseAPI] [GalaxyAPI] [BrightSky] [ConAPI] [DimAPI]

namespace Ceiling

variable {I J : Type} [Fintype I] [Fintype J]
  {i : HPane} {r : Hy ℝ} {x y : Hy (CField I)}

theorem add (hx : Ceiling i r x) (hy : Ceiling i r y) :
    Ceiling i r (x+y) :=
  ⟨hx.motif.add hy.motif, hx.near.add hy.near, hx.dim.add hy.dim⟩

theorem map (hx : Ceiling i r x) {T : Hy (COp I J)} (h : Pass T) (hs : Ev (Same T)) :
    Ceiling i r (T x) :=
  ⟨h.motif hx.motif, h.near hx.motif hx.near, hx.dim.dim_op hx.motif.ball h.omb hs⟩

end Ceiling

section

variable {I : Type} [Fintype I] [Swap I]
  {i : HPane} {x y z : Hy (CField I)}

theorem cbar_oball (hx : OBall coarse 1 x 1) : OBall coarse 1 (cbar x) 1 := by
  obtain ⟨r, hb, hr⟩ := hx
  exact ⟨r, hb.mono (fun h => h.cbar .one), hr⟩

open scoped Matrix.Norms.Elementwise in
theorem cbar_near (hx : OBall coarse 1 x 1) (hn : RM.Near x i) : RM.Near (cbar x) i := by
  classical
  have hs : Coeff coarse 1 (fun _ => Swap.matrix (I := I)) := .const (.const _)
  simp only [cbar_eq, swapOp_eq]
  refine hn.bar.op (deep_matrixOp hs.memLp) ((hs.rough_matrixOp (i := .T)).shift.l2) ?_
  obtain ⟨r, hb, hr⟩ := hx
  exact ⟨r, hb.mono (fun h => bar_ball .one h), hr⟩

theorem cbra_agree (hx : OBall coarse 1 x 1) (hn : RM.Near x i)
    (hy : OBall coarse 1 y 1) (hz : OBall coarse 1 z 1) (ha : Agree y z i) :
    ‖cbra x y - cbra x z‖ ≺[coarse] 1 := by
  simp only [cbra, ← pair_sub_right]
  exact ha.pair (cbar_near hx hn) (hy.sub hz) (cbar_oball hx)

end

/-- A negligible complex error. -/
abbrev Dust (z : Hy ℂ) : Prop := ‖z‖ ≺[coarse] 1

namespace Dust

omit [RoughAPI] [BaseAPI] [GalaxyAPI] [BrightSky] [ConAPI] [DimAPI]
variable {x y z : Hy ℂ}

theorem congr (hx : Dust x) (h : Ev (x = y)) : Dust y := by
  have he : Ev (‖x‖ = ‖y‖) := h.mono fun g => congrArg _ g
  aprice [hx, he]

theorem zero : Dust 0 := by simp only [Dust, norm_zero]; aprice []

theorem neg (hx : Dust x) : Dust (-x) := by simpa only [Dust, norm_neg]

theorem add (hx : Dust x) (hy : Dust y) : Dust (x+y) := by
  have h : Ev (‖x+y‖ ≤ ‖x‖+‖y‖) := .of_forall (norm_add_le ..)
  aprice [hx, hy, h]

theorem sub (hx : Dust x) (hy : Dust y) : Dust (x-y) := by
  simpa only [sub_eq_add_neg] using add hx (neg hy)

theorem of_sub (h : Dust (x-y)) (hy : Dust y) : Dust x := by
  simpa only [sub_add_cancel] using add h hy

theorem mul (hx : Dust x) (hy : ‖y‖ ≲[coarse] 1) : Dust (y*x) := by
  simp only [Dust, norm_mul]
  aprice [hx, hy]

theorem drop {w : Hy ℝ} (h : Dust (x-y)) (hw : 1 ≲[coarse] w)
    (hy : ‖y‖ ≲[faint] w) : ‖x‖ ≲[faint] w :=
  plus_transfer (by aprice [h, hw]) hy

end Dust

variable [Pace] [Span] [Kit]

/-- A probe after wave projection. It kills even conormal-band fields,
without an additional localization. -/
structure Probe (i : HPane) (a u : Slide) (t : Hy RunField) : Prop extends Tested i t where
  near : RM.Near t i
  dim : Dim (seam u (mark i)) t
  blind {x : Hy RunField} (hx : LeanBw a i x) : Dust (cbra t x)

variable [Sparse] [Timing] [RatioAPI] [BandAPI] [GoodSpan]
variable {i : HPane} {a u : Slide} {t : Hy RunField}

open scoped Years.TimePrice Front.Epoch.Rates in
theorem Probe.low (ht : Probe i a u t) : LowBlind i t := by
  intro y hy
  right
  apply ht.blind
  refine hy.widen (RatioAPI.axes _ _ _).toAxes ?_ ?_
  · simp only [axle]
    price [Stretch.shift (mark i), a.property.1]
  · simp only [wheel]
    price [a.property.1]

variable [SplitAPI] [SplitDeepAPI] [JointAPI] [GraphAPI] [ConeAPI] [ConeDeep]
  [AlignedAPI]

theorem Probe.blind_wave (ht : Probe i a u t) {x : Hy WaveField} (hx : LeanBw a i x) :
    Dust (cbra (wavePart t) x) := by
  have hb : LeanBw a i (waveIn x) := hx.smooth_base smooth_sumLeft.dag
  refine Dust.congr (ht.blind hb) ?_
  filter_upwards [ht.motif.ball.fits, hb.fits] with _ hf hg
  rw [cbra_parts hf hg, wave_waveIn, ell_waveIn]
  simp only [cbra, pair_zero_right, add_zero]

/-! ### Projecting wave probes -/

def focus : Pin := ⟨0.05, 0.1, by norm_num, by norm_num, by norm_num⟩

def aim [Period] (x : RunField) : RunField :=
  sumPair (focus.op (wavePart x)) (ellPart x)

namespace Aim

theorem ceiling (ht : ProbeReady i a u t) :
    Ceiling i (seam u (mark i)) (aim t) := by
  have hc : Ceiling i (seam u (mark i)) t := ⟨ht.motif, ht.near, ht.dim⟩
  have hp : Pass focus.op := ⟨(focus.rough ..).mono_budget (Budget.base_le _), focus.deep⟩
  exact (((hc.map wave_pass (.of_forall Same.left)).map hp (.of_forall (.pin _))).map
    waveIn_pass (.of_forall (.dag .left))).add
    ((hc.map ell_pass (.of_forall .right)).map ellIn_pass (.of_forall (.dag .right)))

theorem draw (ht : Prepared i u t) : Ev (Drawable t) :=
  (ht.full 1).and (ell_pass.motif ht.motif).ball.fits

theorem steady_pin (p : Pin) : Steady .base 1 p.op := by
  simpa only [one_mul, Pin.op] using steady_projectTT.mul (steady_cone p.pos p.gap p.lt)

theorem bound (ht : ProbeReady i a u t) : DNorm (aim t) ≲[faint] DNorm t := by
  have h := DNorm_of_parts (y := aim t) (S := 1) (draw ht.toPrepared)
    (.of_forall (sumLeft_sumPair ..))
    (.of_forall (by intro; rw [MatOp.one_ap]; exact sumRight_sumPair ..))
    (steady_pin focus) (.of_mbd (.of_forall .one))
  simpa only [one_mul] using h.mono faint.base_le

theorem accepted (ht : ProbeReady i a u t) : Acceptable (aim t) :=
  acceptable (ceiling ht).motif
    (.of_forall (by
      intro
      rw [aim, sumLeft_sumPair]
      exact (focus.cone _).mono (by norm_num [focus])))
    (.of_forall (by intro; rw [aim, sumLeft_sumPair]; exact focus.tt _))

theorem shift [UIdx] {x y : WaveField} (hx : Fits 1 x) (hy : Fits 1 y) :
    cbra (focus.op x) y = cbra x (focus.op y) := by
  rw [cbra, focus.real_ap, focus.mbd.maps.law (hx.cbar .one) (by simpa using hy),
    focus.dag]
  rfl

theorem blind_local (ht : ProbeReady i a u t) {y : Hy RunField}
    (hy : LeanBw a i y) (hn : Around y i) : Dust (cbra (aim t) y) := by
  have hp := (Pad.left ⟨hy, hn⟩).rough_base (focus.rough ..) focus.deep
  have hw := ht.wave _ hp.around (hy.left.rough_base (focus.rough ..))
  have he := ht.ell _ (Pad.right ⟨hy, hn⟩).around hy.right
  refine Dust.congr (Dust.add hw he) ?_
  filter_upwards [(ceiling ht).motif.ball.fits, hy.fits, (wave_pass.motif ht.motif).ball.fits,
    hy.left.fits] with _ h₁ h₂ h₃ h₄
  rw [cbra_parts h₁ h₂, aim, sumLeft_sumPair, sumRight_sumPair, shift h₃ h₄]

theorem probe (ht : ProbeReady i a u t) (hb : DNorm t ≲[faint] 1) :
    Probe i a u (aim t) := by
  have hc := ceiling ht
  refine ⟨⟨⟨accepted ht, hc.near.around, (bound ht).trans hb⟩, thin_of_dim hc.dim⟩,
    hc.near, hc.dim, ?_⟩
  intro y hy
  have hw := hy.smooth_base (smooth_Wide _ i)
  exact Dust.of_sub (cbra_agree hc.motif.ball hc.near hy.oball hw.oball
    (agree_Wide i hy.oball).symm)
    (blind_local ht hw (around_Wide i hy.oball))

theorem exact_wave (ht : ProbeReady i a u t)
    {y : Hy WaveField} (hy : Ev (Fits 1 y))
    (hc : Ev (InCone 0.05 y)) (h : Ev (IsTT y)) :
    Ev (cbra (wavePart (aim t)) y = cbra (wavePart t) y) := by
  filter_upwards [(wave_pass.motif ht.motif).ball.fits, hy, hc, h] with _ hf hy hc h
  rw [aim, sumLeft_sumPair, shift hf hy, focus.fixed hc h]

private theorem cut [UIdx] (x : WaveField) :
    projectTT (coneCut 0.01 (focus.op x)) = projectTT (coneCut 0.01 x) := by
  have ec : coneCut 0.01 ⊚ focus.op = focus.op ⊚ coneCut 0.01 := by
    rw [Pin.op, projectTT_eq, coneBump, coneCut, spectralCut]
    simp only [csp_eq]
    rw [cjoint_mul]
    exact cjoint_comm ..
  have et : projectTT ⊚ focus.op = focus.op ⊚ projectTT := by
    rw [Pin.op, projectTT_eq, coneBump, csp_eq, cjoint_mul]
    exact cjoint_comm ..
  rw [← (rowFin_coneCut _).mul_ap, ec, focus.rowFin.mul_ap,
    ← rowFin_projectTT.mul_ap, et, focus.rowFin.mul_ap]
  exact focus.fixed ((inCone_coneCut 0.01 x).project.mono (by norm_num [focus]))
    (isTT_projectTT _)

theorem inject [RunAPI] (ht : ProbeReady i a u t) :
    Ev (injectPair (aim t) = injectPair t) :=
  inject_of_proj (ceiling ht).motif.conorm ht.motif.conorm
    (.of_forall (sumRight_sumPair ..))
    (.of_forall (by intro; rw [aim, sumLeft_sumPair, cut]))

end Aim

/-! ### Probes supported in just one component; rescaling -/

theorem ready_ell {x : Hy EllField} (hx : Ceiling i (seam u (mark i)) x)
    (hl : ∀ y : Hy EllField, Around y i → LeanBw a i y → Dust (cbra x y)) :
    ProbeReady i a u (ellIn x) := by
  have hc := hx.map ellIn_pass (.of_forall (.dag .right))
  refine ⟨⟨hc.motif, ?_, ?_, hc.near, hc.dim⟩, ?_, ?_⟩
  · simp only [wave_ellIn]
    exact .zero
  · simp only [wave_ellIn]
    exact .zero
  · intro y _ _
    simp only [wave_ellIn, linear_cbra.one.map_zero]
    exact Dust.zero
  · intro y hn hw
    simp only [ell_ellIn]
    exact hl y hn hw

theorem sob_coarse {l p : Hy ℝ} {x : Hy WaveField} (hb : FullBw l p x) (n : ℕ) :
    OBall coarse (full n) x 1 := by
  obtain ⟨A, hA, hw⟩ := hb.reg_width
  have hx : OBall faint 1 x (max 1 |A|) := hw.ball.trans (by aprice [])
  exact ((hb.full_ball hx (by aprice []) n).mono Lite.widen).trans
    (by aprice [hA, hb.axes.p_hi.pow n])

theorem ready_wave {x : Hy WaveField} (hn : RM.Near x i)
    (hb : FullBw (seam u (mark i)) (seam u (mark i)) x)
    (hl : ∀ y : Hy WaveField, Around y i → Fine none a i y → Dust (cbra x y)) :
    ProbeReady i a u (waveIn x) := by
  have hc : Ceiling i (seam u (mark i)) x :=
    ⟨hb.bw.motif 8, hn, .of_bw hb.bw⟩
  have hc' := hc.map waveIn_pass (.of_forall (.dag .left))
  refine ⟨⟨hc'.motif, ?_, ?_, hc'.near, hc'.dim⟩, ?_, ?_⟩
  · simp only [wave_waveIn]
    exact hb.full
  · simp only [wave_waveIn]
    simpa using sob_coarse hb 8
  · intro y ha hw
    simp only [wave_waveIn]
    exact hl y ha hw
  · intro y _ _
    simp only [ell_waveIn, linear_cbra.one.map_zero]
    exact Dust.zero

theorem ready_scale (ht : ProbeReady i a u t) {z : Hy ℂ} (hz : ‖z‖ ≲[coarse] 1) :
    ProbeReady i a u (z • t) where
  motif := by simpa only [one_mul] using ht.motif.smul hz
  full := by
    simp only [map_smul]
    exact ht.full.smul z
  sob := by simpa only [one_mul, map_smul] using ht.sob.smul hz
  near := ht.near.smul hz
  dim := ht.dim.smul hz
  wave y hn hw := by
    simp only [map_smul, linear_cbra.one.map_smul]
    exact Dust.mul (ht.wave y hn hw) hz
  ell y hn hw := by
    simp only [map_smul, linear_cbra.one.map_smul]
    exact Dust.mul (ht.ell y hn hw) hz

theorem ready_unit (ht : ProbeReady i a u t) {A : Hy ℝ} (ha : 1 ≲[coarse] A)
    (hb : DNorm t ≲[faint] A) :
    ProbeReady i a u (((A⁻¹ : ℝ) : ℂ) • t) ∧ DNorm (((A⁻¹ : ℝ) : ℂ) • t) ≲[faint] 1 := by
  refine ⟨ready_scale ht ?_, ?_⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    aprice [ha]
  · simp only [DNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    aprice [hb]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Recovery
