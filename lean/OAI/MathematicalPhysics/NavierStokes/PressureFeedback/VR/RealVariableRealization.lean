module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Negative
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.PacketAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.FixedTimePacketBounds
import OAI.Analysis.VectorCalculus.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.VR.Lab

open Filter Set Function ChamberPackets
open scoped ContDiff Real FastNormed FastVector FastPacket

variable {p : CostBounds} {c : Camera p}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ}

/-! ## Through an aperture

Extract packet quality control (QC) from Gevrey bounds in
shutter slots and a global value bound. This includes one
interpolation step (`interp_log`, using values also over
the shutter slot). It matters that one projects to a mode
before doing this sharpening. It doesn't matter that the
shutter parametrization has redundancy.
-/

section

open ContinuousLinearMap Metric

variable {f : World → E} {A B r : ℝ}

variable [p.Ready]

theorem jac_move (sf : ContDiff ℝ ∞ f) (x : World) (z) (v) :
    ChamberPackets.jac f (x + displacement c z v) =
      (fderiv ℝ (fun w => f (x + displacement c z w)) v).comp (enter p) := by
  set y := x + displacement c z v
  have hf := (sf.differentiable (by simp) y).hasFDerivAt
  have hs : HasFDerivAt (fun u => (u, y.2)) (inl ℝ R3 _) y.1 :=
    (hasFDerivAt_id ..).prodMk (hasFDerivAt_const ..)
  change fderiv ℝ (f ∘ fun u => (u, y.2)) y.1 =
    (fderiv ℝ (f ∘ fun w => x + displacement c z w) v).comp _
  rw [(hf.comp y.1 hs).fderiv,
    (hf.comp v ((displacement c z).hasFDerivAt.const_add x)).fderiv]
  ext u
  simp only [ContinuousLinearMap.comp_apply, displacement_enter]
  rfl

/-- A spatial derivative costs `V` and a factor four of aperture. -/
theorem aperture_jac (sf : ContDiff ℝ ∞ f) (h : Aperture c r f A)
    (hr : 4 ≤ r) :
    Aperture c (r / 4) (ChamberPackets.jac f) (p.V * A) := by
  intro z x hx k v hv
  let L := (compL ℝ R3 Shutter E).flip (enter p)
  have hl : ‖L‖ ≤ p.V := by
    refine opNorm_le_bound _ p.V_pos.le fun X => (X.opNorm_comp_le _).trans ?_
    rw [mul_comm p.V]
    exact mul_le_mul_of_nonneg_left enter_le (norm_nonneg _)
  have j := h z x hx (k + 1) v (closedBall_subset_closedBall (by linarith) hv)
  simp only [jac_move sf]
  have j' := (j.fderiv_quarter (by linarith)).weaken (show 4 * A / r ≤ A by spend [hr, j.nonneg])
  exact (j'.map L).weaken (mul_le_mul_of_nonneg_right hl j.nonneg)

omit [p.Ready] in
theorem aperture_weaken {r' : ℝ} (h : Aperture c r f A) (d : r' ≤ r) (e : A ≤ B) :
    Aperture c r' f B :=
  fun _ _ hx k => (((h _ _ hx k).shrink d).weaken e).subset (closedBall_subset_closedBall d)

omit [p.Ready] in
theorem aperture_mode (sf : ContDiff ℝ ∞ f) (h : Aperture c r f A) (m) :
    Aperture c r (mode m f) (2 * A) := by
  intro z x hx k v hv
  simp only [mode]
  refine kernel_jet (g := fun s w => f (probeShift s (x + displacement c z w))) m
    (sf.comp <| probeShift_smooth.comp
      (contDiff_fst.prodMk (contDiff_const.add ((displacement c z).contDiff.comp contDiff_snd)))) ?_
  intro s _
  have j := h z (probeShift s x) hx k v hv
  simpa only [probeShift_offset, ← add_assoc] using j

/-- Interpolate in the shutter slot, then pay for Gevrey order one. -/
theorem sharpen (h : Aperture c (p.a 700.03) f (2 * p.x 2))
    (hs : ∀ x, ‖f x‖ ≤ B) (hb : (p.x 2)⁻¹ ≤ B) (z) (x : World) (hx : x.1 ∈ strip p z) :
    JetBoundAt (400 + 1 + p.T ^ 4) 1 (p.a 700.02)
      (fun v => f (x + displacement c z v)) 0 (12 * B) := by
  have hole : 2 * p.x 2 ≤ B * Real.exp (p.S ^ ((4 : ℚ) : ℝ)) := by
    rw [← CostBounds.Ready.x_eq]
    spend [hb]
  push_cast at hole
  have h' (k) := ((h z x hx k).shrink (show p.a 700.03 / 2 ≤ _ by spend [])).subset
    (closedBall_subset_closedBall (show 2 * (p.a 700.03 / 2) ≤ _ by linarith))
  refine ((interp_log h' (by spend []) (by spend []) hole fun _ _ => hs _).lower _).shrink ?_
  push_cast
  spend []

omit [p.Ready] in
theorem gen (z : ℝ) (i : Gen) (d : ℝ) :
    displacement c z (0, Pi.single i d) = d • c.gen (c.lane z) i := by
  rw [displacement_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- The aperture and value tests imply `Super` control. -/
theorem quality (sf : ContDiff ℝ ∞ f) (h : Aperture c (p.a 700.03) f (2 * p.x 2))
    (hs : ∀ x, ‖f x‖ ≤ B) (hb : (p.x 2)⁻¹ ≤ B) :
    Super c 400 f (5000 * B) := by
  intro z
  apply (QC.of_jet Shutter p.V_pos (A := 12 * B) (by spend [hb]) (convex_strip ..) sf ?_).weaken
  · push_cast
    linarith only [show 0 ≤ B by spend [hb]]
  intro b _ x hx
  refine ⟨p.a 700.02, displacement c z, enter p, by spend [], ?_,
    displacement_enter c z, ?_, fun i => ?_⟩
  · exact sharpen h hs hb z (x, b) hx
  · spend [enter_le (p := p), norm_nonneg (enter p)]
  · refine ⟨_, gen z i _, ?_⟩
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Pi.norm_single]
    push_cast
    rw [Real.norm_of_nonneg (by spend [])]
    spend []

omit [p.Ready] in
theorem weaker (h : Super c 400 f A) (e : A ≤ B) : Super c 400 f B :=
  fun z => (h z).weaken e

theorem ultra (h : Super c 400 f A) : Ultra c 400 f A :=
  fun z => ((h z).depth (Nat.le_self_pow (by decide) _)).unscale (by spend [])

/-- Application without projection: the two tests for markers
follow directly, once for the cutoff and once for its gradient. -/
public theorem mask (c : Camera p) (g : R3 → ℝ) (sg : ContDiff ℝ ∞ g)
    (h : Aperture c (p.a 700.04) (blank g) (p.x 1))
    (hs : ∀ x, ‖g x‖ ≤ p.a 814.5) (hs' : ∀ x, ‖fderiv ℝ g x‖ ≤ p.a 814.5) :
    Ultra c 400 (blank g) (p.a 815) ∧
    Ultra c 400 (blank (fderiv ℝ g)) (p.a 815) ∧
    Super c 400 (blank g) (p.a 878.3) := by
  have s : ContDiff ℝ ∞ (blank g) := sg.comp contDiff_fst
  have t := quality s (aperture_weaken h (by spend []) (by spend []))
    (fun x => hs x.1) (by spend [])
  have t' := quality (smooth_jac s)
    (aperture_weaken (aperture_jac s h (by spend [])) (by spend []) (by spend []))
    (fun x => hs' x.1) (by spend [])
  exact ⟨(ultra t).weaken (by spend []), (ultra t').weaken (by spend []), weaker t (by spend [])⟩

end

section

variable {j : ℕ} {f : ℝ → World → E}

/-! ## Film-level bounds

Apply the aperture results mode by mode. Low passing and
time clamping yield paired staff credentials.
-/

/-- Input budget (`Light`), before combining components. -/
def thin (p : CostBounds) (m : ℕ) := p.a 878 * (p.a 878 / √p.G) ^ m

/-- A film records the tests simultaneously in time.
We'll use these for the basic fields as well as
for their derivatives (some gated). -/
structure Roll (c : Camera p) (n : ℕ) (f : ℝ → World → E) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry f)
  cyclic (t) : Cyclic (f t)
  zoned (t) : Zoned (f t) (c.A 0)
  aperture (t) : Aperture c (p.a 700.03) (f t) (p.x 2)
  light (t) (m) : m ≤ n → ∀ x, ‖mode m (f t) x‖ ≤ 27 * thin p m

/-- Joint smoothness after low passing. -/
theorem smooth_low (sf : ContDiff ℝ ∞ (uncurry f)) (j) :
    ContDiff ℝ ∞ (fun x : ℝ × World => lowPass j (f x.1) x.2) := by
  unfold lowPass
  apply ContDiff.sum
  intro m _
  exact kernel_smooth_integral (g := fun s (x : ℝ × World) => f x.1 (probeShift s x.2)) m
    (sf.comp (contDiff_snd.fst.prodMk
      (probeShift_smooth.comp (contDiff_fst.prodMk contDiff_snd.snd))))

/-- Bounded playing time. -/
structure Timing (τ : ℝ → ℝ) : Prop where
  cont : Continuous τ
  compact : ∃ K, IsCompact K ∧ ∀ t, τ t ∈ K

theorem clipped (a b) : Timing (clip a b) where
  cont := continuous_clip
  compact := ⟨_, isCompact_Icc, fun _ => ⟨left_le_clip, max_le_max le_rfl (min_le_right _ _)⟩⟩

theorem still (r) : Timing (fun _ => r) :=
  ⟨continuous_const, {r}, isCompact_singleton, fun _ => rfl⟩

open Entry

/-! ### Prices -/

section
variable (p) [p.Ready]

theorem minor : (p.minor : ℝ) ≤ p.S :=
  (Nat.ceil_lt_add_one (by spend [])).le.trans (by spend [])

theorem thin_pos (m) : 0 < thin p m :=
  mul_pos (by spend []) (pow_pos (by spend []) m)

theorem thin_floor {m} (hm : m ≤ p.minor) : (p.x 2)⁻¹ ≤ 27 * thin p m := by
  have hx : p.x 1 ^ m ≤ p.x 2 := by
    rw [CostBounds.Ready.x_eq, CostBounds.Ready.x_eq, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    spend [minor p, show (m : ℝ) ≤ p.minor by exact_mod_cast hm]
  unfold thin
  have h : (p.x 1)⁻¹ ^ m ≤ (p.a 878 / √p.G) ^ m :=
    pow_le_pow_left₀ (by spend []) (by spend []) _
  rw [inv_pow] at h
  spend [h, hx, show 0 < p.x 1 ^ m from pow_pos (by spend []) _]

theorem thin_carat {m} (hm : m ≠ 0) :
    27 * thin p m * carat p m ≤ (p.a 863)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left (carat_bound p m) ?_).trans ?_
  · spend [thin_pos p m]
  · unfold thin
    rw [mul_assoc, mul_assoc, ← mul_pow]
    spend [pow_le_of_le_one (n := m) (show 0 ≤ p.a 878 / √p.G * (√p.G / p.a 878.4)
      by spend []) (by spend []) hm]

end

/-! ### Roll consequences -/

theorem sum_modes {g : World → E} (ht : Through p.minor g) {A B : ℝ}
    (h : ∀ m, Super c 400 (mode m g) A) (hs : (p.minor + 1 : ℝ) * A ≤ B) :
    Super c 400 g B := by
  rw [← ht]
  intro z
  unfold lowPass
  exact (QC.sum (fun m _ => h m z)).weaken (by simpa)

namespace Roll

variable (h : Roll c n f)

include h

theorem smoothAt (t) : ContDiff ℝ ∞ (f t) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

variable [CompleteSpace E]

theorem through (t) : Through j (lowPass j (f t)) :=
  through_lowPass (h.smoothAt t).continuous (h.cyclic t) _

theorem weak (t) (hj : j ≤ p.minor) : Through p.minor (lowPass j (f t)) :=
  (h.through t).weaken (cont_lowPass (h.smoothAt t).continuous _) ((h.cyclic t).lowPass _) hj

variable [p.Ready]

/-- Bounds for modes of either low pass: sharpen **separately**
at the mode's value rate before any summing. Every nonzero
mode has room to pay even for a small B, so the threshold
is set by the mean. We reserve a factor S² for summation. -/
theorem billed (hn : n ≤ p.minor) (hj : j ≤ n) (t)
    {B} (hb : (p.a 862)⁻¹ ≤ B)
    (hs : ∀ x, ‖mode 0 (f t) x‖ ≤ B / p.S ^ 2) :
    Super c 400 (lowPass j (f t)) B ∧
    Priced p 400 (caratW p t) (lowPass j (f t)) B := by
  have q (m) : Super c 400 (mode m (lowPass j (f t)))
      (5000 * (B / p.S ^ 2 / carat p m)) := by
    rw [mode_lowPass (h.smoothAt t).continuous (h.cyclic t)]
    split
    next hm =>
      let M := B / p.S ^ 2 / carat p m
      have both : (∀ x, ‖mode m (f t) x‖ ≤ M) ∧ (p.x 2)⁻¹ ≤ M := by
        unfold M
        by_cases e : m = 0
        · subst m
          rw [carat, ite_eq_left rfl, div_one]
          exact ⟨hs, by spend [hb]⟩
        · have le : 27 * thin p m ≤ B / p.S ^ 2 / carat p m := by
            spend [hb, one_le_carat p m, thin_pos p m, thin_carat p e]
          exact ⟨fun x => (h.light t m (hm.trans hj) x).trans le,
            (thin_floor p (hm.trans (hj.trans hn))).trans le⟩
      exact quality (smooth_mode (h.smoothAt t) _)
        (aperture_mode (h.smoothAt t) (h.aperture t) _) both.1 both.2
    next =>
      exact fun _ => QC.zero.weaken (by spend [hb, one_le_carat p m])
  constructor
  · exact sum_modes (h.weak _ (hj.trans hn)) (A := 5000 * (B / p.S ^ 2))
      (fun m => weaker (q m) (by spend [hb, one_le_carat p m])) (by spend [hb, minor p])
  · intro z m b
    apply ((ultra (q m)).eOn z b).weaken
    unfold caratW; spend [hb, one_le_carat p m]

variable {τ : ℝ → ℝ}

theorem tender (hn : n ≤ p.minor) (hj : j ≤ n) (hτ : Timing τ) :
    Staff.Tender c (fun t => lowPass j (f (τ t))) := by
  have hs t x : ‖mode 0 (f t) x‖ ≤ p.a 878.3 / p.S ^ 2 :=
    (h.light t _ (Nat.zero_le _) x).trans (by rw [thin, pow_zero]; spend [])
  have bill t := h.billed hn hj t (by spend []) (hs t)
  exact {
    good := by
      obtain ⟨K, hk, hK⟩ := hτ.compact
      exact Good.of_cxOn (f := fun t => lowPass j (f t))
        (cxOn_of_contDiff (smooth_low h.smooth j)) hk
        (fun _ _ => hτ.cont.continuousAt.continuousWithinAt) hK
    cyclic t := (h.cyclic _).lowPass _
    zoned t := (h.zoned _).lowPass _
    through t := h.weak _ (hj.trans hn)
    wide t := (bill (τ t)).1
    priced t := (bill (τ t)).2
  }

theorem duplex (hn : n ≤ p.minor) (hτ : Timing τ) :
    Staff.Duplex c (fun t => lowPass n (f (τ t))) (fun t => lowPass 0 (f (τ t))) where
  rich := h.tender hn le_rfl hτ
  thin := h.tender hn (Nat.zero_le _) hτ
  mean t := by
    rw [mode_lowPass (h.smoothAt _).continuous (h.cyclic _), ite_eq_left (Nat.zero_le _)]
    funext
    simp [lowPass]

/-- The small-mean variant for the lens. The per-mode gain on all
nonzero modes also pays the carat weight. -/
theorem coat (hn : n ≤ p.minor) (t)
    (hs : ∀ x, ‖mode 0 (f t) x‖ ≤ 27 * (p.a 864)⁻¹) :
    Packet c 390 (caratW p) p.minor (fun _ => lowPass n (f t)) (p.a 862)⁻¹ (p.a 862)⁻¹ := by
  have bill := h.billed hn le_rfl t le_rfl fun x => (hs x).trans (by spend [])
  exact {
    nonneg := by spend []
    good := Good.of_contDiff
      ((smooth_low h.smooth n).comp (contDiff_const.prodMk contDiff_id))
    cyclic := fun _ => (h.cyclic t).lowPass _
    through := fun _ => h.weak _ hn
    priced := fun _ => bill.2.order (by decide)
    ultra := fun _ => (ultra bill.1).order (by decide)
  }

end Roll

end

/-! ## Frames of a negative

Rejoin scalar data into vector-valued spacetime footage.
Produce films for the field, gradient, and gated second
spatial derivatives. For their values, use mode projection
against continuous linear measurements (components and
columns). For their apertures, stay at vector level.
-/

open Reel

variable {d : ℕ}

/-- Reassemble before low passing. `show_eq` gets back to
the interface's componentwise definition. -/
def frame (v : Fin d → Reel) (t : ℝ) (x : World) : V d :=
  WithLp.toLp 2 fun i => v i (t, x)

def column (L : E →L[ℝ] ℝ) (j : Fin 3) : (R3 →L[ℝ] E) →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.apply ℝ E (unitVec j))

variable {f : ℝ → World → E}

theorem jac_smooth (sf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (uncurry (ChamberPackets.jac ∘ f)) :=
  ContDiff.fderiv (f := fun x : ℝ × World => slice (f x.1) x.2.2)
    (sf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd)))
    contDiff_snd.fst (by simp)

/-- The spatial slope test converts to a column test. -/
theorem column_jac (sf : ContDiff ℝ ∞ (uncurry f)) (L : E →L[ℝ] ℝ) (j) :
    column L j ∘ uncurry (ChamberPackets.jac ∘ f) = spatial j (L ∘ uncurry f) := by
  funext x
  let I := (0 : R3 →L[ℝ] ℝ).prod (ContinuousLinearMap.inl ℝ R3 ChamberPackets.Ang)
  have hi : HasFDerivAt (fun y => (x.1, y, x.2.2)) I x.2.1 :=
    (hasFDerivAt_const ..).prodMk ((hasFDerivAt_id ..).prodMk (hasFDerivAt_const ..))
  have hx := (sf.differentiable (by simp) x).hasFDerivAt
  change L (fderiv ℝ (uncurry f ∘ fun y => (x.1, y, x.2.2)) x.2.1 (unitVec j)) = _
  rw [(hx.comp x.2.1 hi).fderiv, spatial, (L.hasFDerivAt.comp x hx).fderiv]
  rfl

theorem measurement [CompleteSpace E] (sf : ContDiff ℝ ∞ (uncurry f))
    (L : E →L[ℝ] ℝ) (t) (x) (m) :
    L (mode m (f t) x) = mode m (atTime (L ∘ uncurry f) t) x :=
  congrFun (mode_map L m (f := f t)
    (sf.continuous.comp (continuous_const.prodMk continuous_id))).symm x

/-! Pass from finitely many measurements to norm bounds. -/

theorem entries (hd : d ≤ 3) {v : V d} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i, ‖v i‖ ≤ A) : ‖v‖ ≤ 3 * A := by
  refine (norm_le_sum_coord v).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) ha

theorem columns {v : R3 →L[ℝ] E} {A : ℝ}
    (h : ∀ i, ‖v (unitVec i)‖ ≤ A) : ‖v‖ ≤ 3 * A := by
  simpa using norm_clm_le h

/-! ### The base frame -/

section Frames

variable {v : Fin d → Reel} (h : ∀ i, Exposed c n (v i))
include h

theorem frame_smooth : ContDiff ℝ ∞ (uncurry (frame v)) :=
  (contDiff_piLp _).mpr fun i => (h i).smooth

theorem frame_mode (hd : d ≤ 3) (t x m) {A : ℝ} (ha : 0 ≤ A)
    (he : ∀ i, ‖mode m (atTime (v i) t) x‖ ≤ A) :
    ‖mode m (frame v t) x‖ ≤ 27 * A := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 27) ha)
  refine entries hd ha fun i => ?_
  change ‖EuclideanSpace.proj i (mode m (frame v t) x)‖ ≤ _
  rw [measurement (frame_smooth h)]
  exact he i

theorem frame_ap (t) :
    Aperture c (p.a 700.04) (frame v t) (d * p.x 1) := by
  intro z x hx k y hy
  have j := JetBoundAt.sum (s := Finset.univ) fun i _ =>
    ((h i).aperture t z x hx k y hy).smul (JetBoundAt.const (unitVec i : V d))
  refine (j.weaken (by simp)).congr ?_
  exact .of_forall fun w => (sum_unitVec (frame v t _)).symm

theorem show_eq (j) (t) :
    (fun x => showFrame v j (t, x)) = lowPass j (frame v t) := by
  ext x i
  let L : V d →L[ℝ] ℝ := EuclideanSpace.proj i
  change lowPass j (atTime (v i) t) x = L (lowPass j (frame v t) x)
  rw [lowPass, lowPass, map_sum]
  exact Finset.sum_congr rfl fun m _ => (measurement (frame_smooth h) L _ _ m).symm

theorem show_at (j) (y) : showFrame v j y = lowPass j (frame v y.1) y.2 :=
  congrFun (show_eq h j y.1) y.2

theorem show_smooth (j) : ContDiff ℝ ∞ (showFrame v j) := by
  rw [funext (show_at h j)]
  exact smooth_low (frame_smooth h) j

theorem frame_film [p.Ready] (hd : d ≤ 3) : Roll c n (frame v) where
  smooth := frame_smooth h
  cyclic t x b b' hb := by ext i; exact (h i).cyclic t x _ _ hb
  zoned t x hx b b' := by ext i; exact (h i).zoned t x hx b b'
  aperture t := aperture_weaken (frame_ap h t) (by spend [])
    (by spend [show (d : ℝ) ≤ 3 by exact_mod_cast hd])
  light t m hm x := frame_mode h hd t x m (thin_pos p m).le fun i => (h i).light m hm t x

theorem frame_duplex [p.Ready] (hd : d ≤ 3) (hn : n ≤ p.minor) {τ : ℝ → ℝ}
    (hτ : Timing τ) :
    Staff.Duplex c (fun t x => showFrame v n (τ t, x)) (fun t x => showFrame v 0 (τ t, x)) := by
  simp_rw [show_at h]
  exact (frame_film h hd).duplex hn hτ

theorem jac_show (j) (t) :
    ChamberPackets.jac (fun x => showFrame v j (t, x)) =
      lowPass j (ChamberPackets.jac (frame v t)) := by
  rw [show_eq h, lowPass_jac]
  exact (frame_smooth h).comp (contDiff_const.prodMk contDiff_id)

omit h

/-! ### Spatial derivatives -/

theorem aperture_smul {g : World → ℝ} {u : World → E} {A B r : ℝ}
    (hg : Aperture c r g A) (hu : Aperture c r u B) :
    Aperture c r (fun x => g x • u x) (A * B) :=
  fun _ _ hx _ => (hg _ _ hx _).smul (hu _ _ hx _)

section

variable [p.Ready] {v : Fin 3 → Reel} (hc : ∀ i, Coarse c n (v i))
include hc

omit [p.Ready] in
theorem exposed (i) : Exposed c n (v i) := (hc i).toExposed

theorem jac_film (hf : c.FlatOk) : Roll c n (ChamberPackets.jac ∘ frame v) := by
  have b := frame_film (exposed hc) le_rfl
  exact {
    smooth := jac_smooth b.smooth
    cyclic := fun t => (b.cyclic t).deriv_spatial
    zoned := fun t => (b.zoned t).deriv_spatial (hf.A.closed 0)
    aperture := fun t => aperture_weaken (aperture_jac (b.smoothAt t)
      (frame_ap (exposed hc) t) (by spend [])) (by spend []) (by push_cast; spend [])
    light := by
      intro t m hm x
      refine le_trans (columns (A := 3 * thin p m) fun j =>
        entries le_rfl (thin_pos p m).le fun i => ?_) (by linarith only [thin_pos p m])
      let L := column (EuclideanSpace.proj (𝕜 := ℝ) i) j
      change ‖L (mode m ((ChamberPackets.jac ∘ frame v) t) x)‖ ≤ _
      rw [measurement (jac_smooth b.smooth)]
      unfold L
      rw [column_jac b.smooth]
      exact (hc i).slope j m hm t x
  }

theorem jac_duplex (hf : c.FlatOk) (hn : n ≤ p.minor) {τ : ℝ → ℝ}
    (hτ : Timing τ) :
    Staff.Duplex c (fun t => ChamberPackets.jac (fun x => showFrame v n (τ t, x)))
      (fun t => ChamberPackets.jac (fun x => showFrame v 0 (τ t, x))) := by
  simp_rw [jac_show (exposed hc)]
  exact (jac_film hc hf).duplex hn hτ

/-- Gated Hessian. -/
def topFrame (v : Fin 3 → Reel) (g : R3 → ℝ) (t : ℝ) (x : World) :=
  g x.1 • ChamberPackets.jac (ChamberPackets.jac (frame v t)) x

variable {g : R3 → ℝ}

omit [p.Ready] in
theorem top_column (i j k) :
    column (column (EuclideanSpace.proj i) k) j ∘ uncurry (topFrame v g) =
      (fun x => g x.2.1 * spatial j (spatial k (v i)) x) := by
  have sf := frame_smooth (exposed hc)
  have h := column_jac (jac_smooth sf) (column (EuclideanSpace.proj i) k) j
  rw [column_jac sf] at h
  funext x
  simp only [comp_apply, uncurry, topFrame, map_smul]
  exact congrArg (g x.2.1 * ·) (congrFun h x)

/-- Like `jac_film`. For the aperture use two derivative steps
from the original frame (so we have enough radius). -/
theorem top_film (hf : c.FlatOk) (hg : Gate c g)
    (hl : ∀ i j k, Light p n (fun x => g x.2.1 * spatial j (spatial k (v i)) x)) :
    Roll c n (topFrame v g) := by
  have d := jac_film hc hf
  have sf : ContDiff ℝ ∞ (uncurry (topFrame v g)) :=
    (hg.smooth.comp contDiff_snd.fst).smul (jac_smooth d.smooth)
  exact {
    smooth := sf
    cyclic := fun t x _ _ hab =>
      congrArg (g x • ·) ((d.cyclic t).deriv_spatial x _ _ hab)
    zoned := fun t => ((d.zoned t).deriv_spatial (hf.A.closed _)).mask g
    aperture := fun t => by
      have b := frame_film (exposed hc) le_rfl
      have ap := aperture_jac (d.smoothAt t)
        (aperture_jac (b.smoothAt t) (frame_ap (exposed hc) t) (by spend [])) (by spend [])
      exact aperture_weaken
        (aperture_smul (aperture_weaken hg.aperture (by spend []) le_rfl) ap)
        (by spend []) (by push_cast; spend [])
    light := by
      intro t m hm x
      rw [show 27 * thin p m = 3 * (3 * (3 * thin p m)) by ring]
      refine columns fun j => columns fun k => entries le_rfl (thin_pos p m).le fun i => ?_
      change ‖column (column (EuclideanSpace.proj i) k) j (mode m (topFrame v g t) x)‖ ≤ _
      rw [measurement sf, top_column hc]
      exact hl i j k m hm t x
  }

omit [p.Ready] in
theorem top_show (hg : Gate c g) (t j) (x : World) (hx : x.1 ∈ c.A 900 ∪ c.B 900) :
    ChamberPackets.jac (ChamberPackets.jac (fun y => showFrame v j (t, y))) x =
      lowPass j (topFrame v g t) x := by
  have sf : ContDiff ℝ ∞ (frame v t) :=
    (frame_smooth (exposed hc)).comp (contDiff_const.prodMk contDiff_id)
  rw [jac_show (exposed hc), ← lowPass_jac (smooth_jac sf)]
  simp only [lowPass, mode, topFrame, probeShift, hg.on _ hx, one_smul]

end

/-! ### Exact claims after projection -/

open _root_.MeasureTheory

theorem unit_time {f g : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f))
    (hg : Continuous (uncurry g)) (h : ∀ t s, HasDerivAt (fun r => f r s) (g t s) t) (t) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..1, f r s) (∫ s in (0 : ℝ)..1, g t s) t := by
  obtain ⟨K, hk, ht⟩ := exists_compact_mem_nhds t
  obtain ⟨B, hb⟩ := (hk.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hg.continuousOn
  have cf (r) : Continuous (f r) := hf.comp (continuous_const.prodMk continuous_id)
  have cg : Continuous (g t) := hg.comp (continuous_const.prodMk continuous_id)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le ht
    (.of_forall fun r => (cf r).aestronglyMeasurable) (cf t).integrableOn_Ioc
    cg.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs r hr => hb (r, s) ⟨hr, hs.1.le, hs.2⟩)
    (integrable_const B) (.of_forall fun s r _ => h r s)).2

theorem time_mode {f : Reel} (sf : ContDiff ℝ ∞ f) (m t x) :
    HasDerivAt (fun r => mode m (atTime f r) x) (mode m (atTime (velocity f) t) x) t := by
  have cv := (smooth_gdir (1, 0) sf).continuous
  have c : Continuous (fun y : ℝ × ℝ => (y.1, probeShift y.2 x)) :=
    continuous_fst.prodMk ((probeShift_cont x).comp continuous_snd)
  exact unit_time
    (f := fun r s => probeKernel m s • f (r, probeShift s x))
    (g := fun r s => probeKernel m s • velocity f (r, probeShift s x))
    (((kernel_cont m).comp continuous_snd).smul (sf.continuous.comp c))
    (((kernel_cont m).comp continuous_snd).smul (cv.comp c))
    (fun r s => HasDerivAt.const_smul (probeKernel m s)
      (((sf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (probeShift s x))))) t

include h in
theorem show_time (j t x) :
    HasDerivAt (fun r => showFrame v j (r, x)) (showFrame (velocity ∘ v) j (t, x)) t := by
  have deriv : HasDerivAt (fun r i => lowPass j (atTime (v i) r) x)
      (fun i => lowPass j (atTime (velocity (v i)) t) x) t :=
    hasDerivAt_pi.mpr fun i => HasDerivAt.fun_sum fun m _ => time_mode (h i).smooth m t x
  exact (PiLp.continuousLinearEquiv 2 ℝ _).symm.hasFDerivAt.comp_hasDerivAt t deriv

theorem annihilate {g : World → E} [CompleteSpace E]
    (cg : Continuous g) (T : E →L[ℝ] ℝ) (hz : ∀ x, T (g x) = 0) (j x) :
    T (lowPass j g x) = 0 := by
  rw [lowPass, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← congrFun (mode_map T m cg) x, funext hz, mode_zero_fun]

/-- Solenoidality: the preprojection spatial Jacobian
is killed by trace; this persists after low passing. -/
theorem closed {v : Fin 3 → Reel} (h : ∀ i, Exposed c n (v i))
    (hz : ∀ y, (∑ i, spatial i (v i) y) = 0) (j t β) :
    coordDivergence (slice (fun x => showFrame v j (t, x)) β) = 0 := by
  let col i : (R3 →L[ℝ] R3) →L[ℝ] ℝ := column (EuclideanSpace.proj i) i
  funext x
  change (∑ i, col i (ChamberPackets.jac (fun z => showFrame v j (t, z)) (x, β))) = 0
  rw [jac_show h, ← sum_apply]
  have sf : ContDiff ℝ ∞ (frame v t) :=
    (frame_smooth h).comp (contDiff_const.prodMk contDiff_id)
  apply annihilate (smooth_jac sf).continuous
  intro y
  rw [sum_apply]
  exact Eq.trans (Finset.sum_congr rfl fun i _ =>
    congrFun (column_jac (frame_smooth h) (EuclideanSpace.proj i) i) (t, y)) (hz (t, y))

theorem lives {S : Set R3} (t j) (hv : ∀ i, Lives (atTime (v i) t) S) :
    Lives (fun x => showFrame v j (t, x)) S := by
  intro x hx β
  ext i
  exact (hv i).lowPass j x hx β

theorem horizontal {i} (hv : v i = 0) (j y) : showFrame v j y i = 0 := by
  change lowPass j (atTime (v i) _) _ = _
  rw [hv]
  change lowPass j (fun _ => (0 : ℝ)) _ = _
  simp [lowPass]

end Frames

/-! ## Development -/

section

variable {v : Negative} (h : v.Print c n)
include h

theorem vel : ∀ i, Coarse c n ((velocity ∘ v.pos) i) := h.vel

theorem shot (j) : (v.shot j).Ok where
  smooth := show_smooth (exposed h.pos) j
  smooth_dot := show_smooth (exposed (vel h)) j
  smooth_eta := (show_smooth (exposed h.eta) j).comp (contDiff_const.prodMk contDiff_id)
  time := show_time (exposed h.pos) j
  closed := closed (exposed h.eta) h.eta_closed j 0

variable [p.Ready] (hn : n ≤ p.minor) (hf : c.FlatOk)
include hn hf

theorem coated (m) : ((v.develop n).aim m).Coated c := by
  have heq : ((v.develop n).aim m).δ = lowPass n (frame v.residual 0) :=
    show_eq h.residual n 0
  have f := frame_film h.residual (by decide)
  constructor
  · rw [heq]
    exact f.coat hn 0 fun x =>
      frame_mode h.residual (by decide) 0 x 0 (by spend []) fun i => h.residual_small i (0, x)
  · rw [heq]
    exact ((f.zoned 0).lowPass n).mono
      (((hf.A.mono (by norm_num)).trans hf.AW).trans (hf.W.mono (by norm_num)))

theorem slate (a b Y Yt Yo Yot launch R) :
    ((v.develop n).staff a b Y Yt Yo Yot launch R).Slate c := by
  have t := clipped a b
  have u := (frame_duplex (exposed h.u) le_rfl hn t).thin
  exact {
    y := frame_duplex (exposed h.pos) le_rfl hn t
    F := jac_duplex h.pos hf hn t
    yt := frame_duplex (exposed (vel h)) le_rfl hn t
    Ft := jac_duplex (vel h) hf hn t
    eta := frame_duplex (exposed h.eta) le_rfl hn (still 0)
    eta_grad := jac_duplex h.eta hf hn (still 0)
    F_grad := ⟨_, _, (top_film h.pos hf h.gate h.pos_fine).duplex hn t, fun r z hz =>
      ⟨top_show h.pos h.gate (clip a b r) n z hz, top_show h.pos h.gate (clip a b r) 0 z hz⟩⟩
    live := lives 0 n (fun i => h.eta_lives i 0)
    horizontal := fun z => horizontal h.eta_horizontal n (0, z)
    u_cyclic := u.cyclic
    u_live := fun r => lives (clip a b r) 0 (fun i => h.u_lives i _)
    u_horizontal := fun r z => horizontal h.u_horizontal 0 (clip a b r, z)
    u_wide := u.wide
    u_grad := (jac_duplex h.u hf hn t).thin.wide
    mask := h.mask
  }

end

public theorem develop [p.Ready] (v : Negative) (n) (h : v.Good p n) : (v.develop n).Ok p := by
  have base := h.print 0 0 0 0 0
  exact {
    window := h.window
    full := shot base n
    mute := shot base 0
    u := show_smooth (exposed base.u) 0
    slate := fun a b Y Yt Yo Yot launch R e i edge r w =>
      slate (h.print e i edge r w) h.minor (h.window.flat ..) a b Y Yt Yo Yot launch R
    frame := fun m e i edge r w => (h.print e i edge r w).frame m
    coated := fun m e i edge r w =>
      coated (h.print e i edge r w) h.minor (h.window.flat ..) m
  }

end PressureFeedback.VR.Lab

end

end OAI.MathematicalPhysics.NavierStokes
