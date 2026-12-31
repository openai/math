module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Optical.SingleRegularizedKernelExperiment

/-!
# Moving a regularized kernel on parallel sections — completion

The crucial analytic test for the kernel on the angular sheet moves
both observer and sources.

* `track`: pair geometry, including a relative Jacobian test in
  physical coordinates on a lane.
* `ray`: pay for an integral thanks to a synchronized relabeling.
* `upwards`: for the vertical test this relabeling is a translation.
* For the horizontal-angular test use a phase-chart translation on
  a local patch (`SlideOK`). `patch_test` uses that relabeling near,
  then late-angle cancellation far (`tail`).
* Assemble the results; prove `Optics`, `Recorder`.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open SmoothRepresentative
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Optical
open Analysis.AsymptoticField MovingDomain NonlinearStack Set
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

open PressureLaw (labelIntegral)

variable [Scale] [p : Params] [HarmonicTransfer.FarApart]
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
  {b : Banner I J} {W : Set AsymptoticVector3} {Z : ℝ}

open Geo Metric
variable [CollarTheory]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FD E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F]
  [NormedSpace 𝓡 F] [ModelVectorSpace F F₀] [FD F]

/-! ## Changing labels -/

/-- A relabeling of a patch `O`. -/
structure Relabel (O : Set AsymptoticVector3) (r : AsymptoticVector3 → AsymptoticVector3) : Prop where
  has : OpenRep O
  reg : RegularOn r O
  bij : BijOn r O O
  vol : ∀ x ∈ O, (jacobianWithin univ r x).det = 1

namespace Relabel
variable {O : Set AsymptoticVector3} {r : AsymptoticVector3 → AsymptoticVector3} (d : Relabel O r)
include d

omit p [HarmonicTransfer.FarApart] [CollarTheory] in
lemma map : MapsTo r O O := d.bij.mapsTo

omit p [HarmonicTransfer.FarApart] [CollarTheory] in
lemma move : IsChange O r :=
  ⟨d.has, d.reg, d.bij.injOn, fun x hx => by rw [d.vol x hx]; simp⟩

omit [FD E] p [HarmonicTransfer.FarApart] [CollarTheory] in
/-- Change of variables. -/
lemma relabel {f : AsymptoticVector3 → E} (h : Spaceable (W.indicator f)) (sub : O ⊆ W)
    {S} (stock : MovingDomain.Inset O S) (reach : MovingDomain.Inside W S f) :
    Spaceable (O.indicator (fun p => f (r p))) ∧
    labelIntegral O (fun p => f (r p)) = labelIntegral W f := by
  obtain ⟨L, k, u, v⟩ := stock
  have m := d.move
  let g := Function.invFunOn r O
  have rg : RegularOn g O := by simpa [d.bij.image_eq] using m.regularOn_invFunOn
  have Ch : g '' L ⊆ O :=
    image_subset_iff.mpr (fun _ h => d.bij.surjOn.mapsTo_invFunOn (v h))
  have support : Function.support (W.indicator f) ⊆ r '' (g '' L) := by
    intro y hy
    have yL := u (reach.indicator.support hy)
    exact ⟨_, ⟨y, yL, rfl⟩, d.bij.surjOn.rightInvOn_invFunOn (v yL)⟩
  have e : O.indicator (fun p => f (r p)) = pullVol O r (W.indicator f) :=
    indicator_congr fun _ hx => by
      rw [indicator_of_mem (sub (d.map hx)), d.vol _ hx, abs_one, one_smul]
  unfold labelIntegral
  rw [e]
  have k' := k.image (rg.ni.mono v)
  exact ⟨m.spaceable_pullVol k' Ch h.ni support, m.spaceIntegral_pullVol k' Ch h.ni support⟩

end Relabel

omit p [HarmonicTransfer.FarApart] [CollarTheory] [FD E] in
lemma total_disc {f : 𝓡 → AsymptoticVector3 → E} (w : ∀ z, ‖z‖ < 1 → Spaceable (W.indicator (f z)))
    (d : ∀ q ∈ W, Disc (fun z => f z q)) : Disc (fun z => labelIntegral W (f z)) := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  refine Disc.spaceIntegral (fun q => ?_) w
  by_cases h : q ∈ W
  · simpa [h] using d q h
  · simpa [h] using Disc.const (0 : E)

/-! ## Tracking observer-source separation -/

namespace Raw
variable (s : Raw b W Z E F)

/-- Admissible source move. -/
structure Short (σ τ : Yaw I) (q y : AsymptoticVector3) : Prop where
  step : y - q ∈ step Z
  height : y 2 = q 2 ∨ s.tall
  angle : turned ((b.theta y + τ) - (b.theta q + σ))

/-- Horizontal Jacobian error. -/
def JacSmall (B : AsymptoticMatrix3) : Prop :=
  ‖B - 1‖ ≤ (rate 390)⁻¹ ∧ ∀ j, (B - 1) 2 j = 0

/-- The move on a broader patch. -/
structure LocalMove (σ τ : Yaw I) (x : AsymptoticVector3)
    (r : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn r (ball x patchSize)
  cue : ∀ q ∈ ball x patchSize, s.Short σ τ q (r q)
  safe : ∀ q ∈ ball x patchSize, JacSmall (jacobianWithin univ r q)

variable {s} {σ τ : Yaw I} {x : AsymptoticVector3} {r : AsymptoticVector3 → AsymptoticVector3}

namespace Lane
variable (l : s.Lane x)

omit [HarmonicTransfer.FarApart] [CollarTheory]
  [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
lemma tiny {q} (hq : q ∈ l.U) {y} (c : s.Short σ τ q y) :
    ‖s.Y τ y - s.Y σ q‖ ≤ (rate 390 * l.R)⁻¹ := by
  have h := l.stay' hq c.step
  rw [l.agree _ h, l.agree _ hq]
  exact (l.rose.fee (l.site hq) (l.site h) c.step c.height c.angle).1

omit [HarmonicTransfer.FarApart] [CollarTheory]
  [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
lemma jac_error {y} (hy : y ∈ b.W) {B} (h : JacSmall B) :
    ‖jacobianWithin univ (l.ext τ) y * (B - 1)‖ ≤ rate 366 / l.R * (rate 390)⁻¹ := by
  refine (Matrix.norm_le_iff (by trop [l.pos])).mpr fun i j => ?_
  let v := (B - 1).col j
  have k : ‖v‖ ≤ (rate 390)⁻¹ :=
    (norm_le_pi_norm (B - 1)ᵀ j).trans ((B - 1).norm_transpose.trans_le h.1)
  exact (norm_le_pi_norm _ i).trans ((l.lateral τ hy (v := v) (h.2 j)).trans
    (mul_le_mul_of_nonneg_left k (by trop [l.pos])))

omit [CollarTheory] [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
/-- Relative derivative bound. The correction from the label Jacobian
gets multiplied horizontally (hence doesn't spoil the estimate). -/
lemma guard {q} (hq : q ∈ b.W) {y} (hy : y ∈ b.W) (c : s.Short σ τ q y)
    {B} (h : JacSmall B) :
    ‖jacobianWithin univ (l.ext τ) y * B * (jacobianWithin univ (l.ext σ) q)⁻¹‖ ≤ 1 := by
  have a := (l.rose.fee hq hy c.step c.height c.angle).2
  have k := l.jac_error (τ := τ) hy h
  rw [← sub_add_cancel B 1, mul_add, mul_one, add_mul]
  have m := norm_matMul_le (jacobianWithin univ (l.ext τ) y * (B - 1))
    ((jacobianWithin univ (l.ext σ) q)⁻¹)
  trop [a, m, k, l.rose.inverse σ q hq, l.pos]

omit [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
/-- During the move, track distance within a lane, initially close:
short physical path stays within the patch, where the derivative
bound suffices. -/
lemma close {q} (hq : q ∈ l.U) (m : s.LocalMove σ τ x r)
    (near : ‖s.Y σ x - s.Y σ q‖ < patchSize / (rate 366 * l.R)) :
    ‖s.Y τ (r x) - s.Y τ (r q)‖ ≤ ‖s.Y σ x - s.Y σ q‖ := by
  have px : x ∈ ball x patchSize := mem_ball_self patchSize_pos
  have pq : q ∈ ball x patchSize :=
    mem_ball_iff_norm.mpr (lt_of_not_ge (fun g => near.not_ge
      (l.sep patchSize_pos le_rfl (l.sub hq) g σ)))
  rw [l.agree _ l.loc, l.agree _ hq] at near ⊢
  rw [l.agree _ (l.stay' l.loc (m.cue _ px).step), l.agree _ (l.stay' hq (m.cue _ pq).step)]
  have chart := l.chart le_rfl τ
  have map : MapsTo r (ball x patchSize) (ball x patchSize) :=
    fun y hy => ball_shift hy ((m.cue y hy).step.1.trans (by trop []))
  refine (CollarTheory.near (f := l.ext τ ∘ r) zero_le_one (l.chart le_rfl σ)
    (chart.reg.comp m.reg map) ?_ px pq (l.cover patchSize_pos le_rfl σ) near).trans_eq (one_mul _)
  intro y hy
  rw [jacobianWithin_comp (chart.reg.regAt (isOpen_ball.mem_nhds (map hy))).diff
    (m.reg.regAt (isOpen_ball.mem_nhds hy)).diff]
  exact l.guard (l.patch le_rfl hy) (l.patch le_rfl (map hy)) (m.cue y hy) (m.safe y hy)

end Lane

omit [CollarTheory] [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
lemma tiny {q y} (hq : q ∈ W) (c : s.Short σ τ q y) :
    ‖s.Y τ y - s.Y σ q‖ ≤ (rate 310)⁻¹ := by
  obtain ⟨l⟩ := s.lane hq
  trop [l.tiny l.loc c, l.rose.deep]

omit p [HarmonicTransfer.FarApart] [CollarTheory] in
lemma small_move {x y q z : AsymptoticVector3} {e}
    (a : ‖y - x‖ ≤ e) (b : ‖z - q‖ ≤ e) (c : e ≤ ‖x - q‖) :
    ‖y - z‖ ≤ ‖x - q‖ := by
  exact um_trans' (um_trans (a.trans c) le_rfl) (b.trans c)

omit [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
/-- Pair geometry in general: observer and source changing on a common
section won't increase physical separation. For separated pairs use
size bounds on each physical movement. -/
lemma track (hx : x ∈ W) (m : s.LocalMove σ τ x r)
    {q} (hq : q ∈ W) (c : s.Short σ τ q (r q)) :
    ‖s.Y τ (r x) - s.Y τ (r q)‖ ≤ ‖s.Y σ x - s.Y σ q‖ := by
  obtain ⟨l⟩ := s.lane hx
  have cx := m.cue x (mem_ball_self patchSize_pos)
  by_cases e : q ∈ l.U
  · rcases lt_or_ge ‖s.Y σ x - s.Y σ q‖ (patchSize / (rate 366 * l.R)) with h | h
    · exact l.close e m h
    · exact small_move (l.tiny l.loc cx) (l.tiny e c) (by trop [l.pos, h])
  · exact small_move (tiny hx cx) (tiny hq c) (l.outside σ q hq e)

/-! ## Paying the complementary tail -/

abbrev radius : ℝ := (rate 322)⁻¹

omit [FD F] in
/-- For an observer movement covered by the lane movement hypotheses,
the complementary tail passes the kernel analytic test. -/
lemma tail (hx : x ∈ W) (c : Mask x radius)
    {τ : 𝓡 → Yaw I} {v : 𝓡 → AsymptoticVector3} (center : v 0 = x)
    (move : ∀ z, ‖z‖ < 1 → s.Short (τ 0) (τ z) x (v z))
    (dy : Disc (fun z => s.Y (τ z) (v z))) :
    Disc (fun z => s.part c.tail (τ z) (s.Y (τ z) (v z))) := by
  let y z := s.Y (τ z) (v z)
  have wid : band b 0 ≤ radius := (s.frame.band_small _).trans (by trop [])
  have w := c.stamp s.frame wid
  -- At each observer, the tail contribution doesn't depend on source offsets.
  have e (z) (hz : ‖z‖ < 1) : s.part c.tail (τ z) (y z) = s.part c.tail (τ 0) (y z) := by
    have v := (move z hz).step
    refine s.far (s.frame.live hx v) w (fun q ne => wid.trans (le_of_not_gt ?_)) (.zero _ _)
    intro h
    exact (c.far ne).not_gt (mem_ball_iff_norm.mp (ball_shift (mem_ball_iff_norm.mpr
      (v.1.trans (by trop []))) h))
  have : IsUltrametricDist F := ModelVectorSpace.ultraDist
  -- Thus freeze the sources at offset τ(0). Safe: observer movement is
  -- small compared to the physical distance from the active sources.
  refine (total_disc (fun z _ =>
    (s.wrap w.reg (τ 0) (y z)).space s.frame.w.region) ?_).congr fun z hz => (e z hz).symm
  intro q hq
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  refine s.integrand_disc (fun _ _ => hq) dy (.const _) (.const _) (.const _) ?_
  intro _ _ ne _ z hz
  obtain ⟨l⟩ := s.lane hx
  unfold y
  rw [center]
  refine small_move (l.tiny l.loc (move z hz)) (by rw [sub_self]; trop [l.pos]) ?_
  exact (l.sep (by trop []) (by trop []) hq (c.far ne) (τ 0)).trans' (by trop [l.pos])

end Raw

/-! ## Synchronizing source and observer -/

/-- A synchronized ray of tests at each source. -/
structure Scan (b : Banner I J) (Z : ℝ) (τ : 𝓡 → Yaw I) (e : Yaw I)
    (x : AsymptoticVector3) (v : 𝓡 → AsymptoticVector3) : Prop where
  center : v 0 = x
  step : ∀ z, ‖z‖ < 1 → v z - x ∈ step Z
  disc : Disc v
  small : e ∈ yaw I
  sync : ∀ z, ‖z‖ < 1 → Same (b.theta (v z) + τ z) (b.theta x + τ 0 + z • e)

section
variable {s : Raw b W Z E F}
variable {τ : 𝓡 → Yaw I} {e : Yaw I} {x : AsymptoticVector3} {v : 𝓡 → AsymptoticVector3}

omit [HarmonicTransfer.FarApart] [CollarTheory]
  [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
lemma Scan.cue (d : Scan b Z τ e x v) {z : 𝓡} (hz : ‖z‖ < 1)
    (k : v z 2 = x 2 ∨ s.tall) : s.Short (τ 0) (τ z) x (v z) := by
  refine ⟨d.step z hz, k, _, yaw_ray (yaw_le d.small) (b.theta x + τ 0) hz, ?_⟩
  exact (d.sync z hz).sub (.refl _)

omit [CollarTheory] in
lemma Scan.read (d : Scan b Z τ e x v) (a : Frame b W Z)
    {f : Field I E} (h : Good b W Z f) (hx : x ∈ W) :
    Disc (fun z => f (τ z) (v z)) := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  exact (a.disc h hx (b.theta x + τ 0) d.disc d.step (Disc.line _ _)
    (fun _ hz => yaw_ray (yaw_le d.small) _ hz)).congr
    fun z hz => (a.readout h (a.live hx (d.step z hz)) (d.sync z hz)).symm

namespace Raw

omit [FD F] [CollarTheory] in
/-- Pay the integral by a synchronized movement. Source contributions
(with cutoff) analytic at *moving* labels — at fixed labels, angles may
shift far too much between sections. -/
lemma ray {O} (hx : x ∈ O) (sub : O ⊆ W) {r : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (d : ∀ z, ‖z‖ < 1 → Relabel O (r z))
    (scan : ∀ q ∈ O, Scan b Z τ e q (fun z => r z q))
    (safe : ∀ q ∈ O, ∀ z, ‖z‖ < 1 →
      ‖s.Y (τ z) (r z x) - s.Y (τ z) (r z q)‖ ≤ ‖s.Y (τ 0) x - s.Y (τ 0) q‖)
    {m : AsymptoticVector3 → 𝓡} (reg : RegularOn m W)
      (buf : MovingDomain.Inset O (s.K ∩ Function.support m))
    (trace : ∀ q ∈ O, Disc (fun z => m (r z q))) :
    Disc (fun z => s.part m (τ z) (s.Y (τ z) (r z x))) := by
  have pose q hq := (scan q hq).read s.frame s.pane (sub hq)
  have : IsUltrametricDist F := ModelVectorSpace.ultraDist
  -- For each z separately, restrict the label integral to O and change variables.
  have h (z) (hz : ‖z‖ < 1) := (d z hz).relabel
    ((s.wrap reg (τ z) (s.Y (τ z) (r z x))).space s.frame.w.region) sub buf
    (((s.support_integrand _ _).smul _).inter
      (fun _ _ ne e => ne (by dsimp; rw [e, zero_smul])))
  -- Integrate the analytic family.
  refine (total_disc (fun z hz => (h z hz).1) ?_).congr fun z hz => (h z hz).2
  intro q hq
  refine s.integrand_disc (fun z hz => sub ((d z hz).map hq))
    (pose _ hx) (trace q hq) (pose q hq) ((scan q hq).read s.frame s.good (sub hq)) ?_
  intro _ _ _ _ z hz
  rw [(scan _ hx).center, (scan _ hq).center]
  exact safe q hq z hz

/-! ## Vertical movement -/

omit p [HarmonicTransfer.FarApart] [CollarTheory] in
lemma jac_plus (u x : AsymptoticVector3) : jacobianWithin univ (fun q => q + u) x = 1 :=
  (jacobianWithin_add_const id u).trans (jacobianWithin_id _)

omit [Fintype I] [DecidableEq I] [CollarTheory] in
lemma is_relabel (a : Frame b W Z) {u} (h : u ∈ step Z) :
    Relabel W (fun q => q + u) where
  has := a.w.region
  reg := .add .id (.const _)
  bij := by
    refine ⟨fun _ hx => a.w.move _ hx _ h, fun _ _ _ _ => add_right_cancel, ?_⟩
    intro x hx
    exact ⟨_, a.w.move _ hx _ (step_sub a.zero_step h), by simp⟩
  vol _ _ := by rw [jac_plus, Matrix.det_one]

omit [FD F] in
/-- Test vertical movements, tilted to follow an offset section (so the
observed angle changes too, a little). Translate every source. -/
lemma upwards (s : Raw b W Z E F) (hx : x ∈ W) (θ) (h : 𝓡) (hh : ‖h‖ < Z⁻¹) :
    Disc (fun z => s.screen s.output (x + z • up h, θ + z • (h • axial s.frame.t))) := by
  let σ := θ - b.theta x
  let e := h • axial s.frame.t
  let r (z : 𝓡) q := q + z • up h
  have scan q (hq : q ∈ b.W) : Scan b Z (fun _ => σ) e q (fun z => r z q) :=
    ⟨by simp [r], fun _ hz => s.frame.step_ray (s.frame.up_mem hh) q hz,
      Disc.line q _, climb_yaw s.frame _ hh, fun z hz => by
        simpa using up_same s.frame hq hh (b.theta q + σ) hz⟩
  have bx := s.frame.w.sub hx
  have d z (hz : ‖z‖ < 1) : Relabel W (r z) :=
    is_relabel s.frame (by simpa [r] using (scan x bx).step z hz)
  have : IsUltrametricDist F := ModelVectorSpace.ultraDist
  refine (ray (s := s) hx Subset.rfl d (fun q hq => scan q (s.frame.w.sub hq)) ?_
    (.const 1) (s.stock.mono Subset.rfl inter_subset_left) (fun _ _ => .const _)).congr
    (fun z hz => (s.part_one _ _).trans (s.read_screen ((d z hz).map hx)
      (up_same s.frame bx hh θ hz)).symm)
  intro q hq z hz
  -- Either general pair geometry applies, or vertical criterion directly.
  by_cases t : s.tall
  · obtain ⟨l⟩ := s.lane hx
    have cue y hy : s.Short σ σ y (r z y) := (scan y hy).cue hz (.inr t)
    exact track hx ⟨.add .id (.const _), fun y hy => cue y (l.patch le_rfl hy),
      fun y _ => by rw [jac_plus]; simp [JacSmall, rate, Real.exp_nonneg]⟩
      hq (cue q (s.frame.w.sub hq))
  · obtain ⟨un, k⟩ := s.low t
    rw [un σ ((d z hz).map hx), un σ ((d z hz).map hq), un σ hx, un σ hq]
    simpa [r] using ((k x hx q hq h hh).norm_eq (MovingDomain.slit_of_norm_lt hz)).le

end Raw

end

/-! ## Local phase-chart slide for a horizontal label movement -/

open Ticket Raw
namespace Wave

variable {x} (w : Wave b x)

section

omit [Fintype I] [DecidableEq I] [CollarTheory]

lemma u_lip {q y} (hq : q ∈ front x) (hy : y ∈ front x) :
    ‖w.u y - w.u q‖ ≤ ‖y - q‖ * rate 301 := by
  exact (w.c.reg.lip_of_cjet isOpen_ball (fun _ => seg_ball' hq hy)
    (by trop []) w.c.jet).trans (by trop [])

lemma v_lip {q y} (hq : q ∈ back (w.u x)) (hy : y ∈ back (w.u x)) :
    ‖w.v y - w.v q‖ ≤ ‖y - q‖ * rate 301 := by
  exact (w.c.reg'.lip_of_cjet isOpen_ball (fun _ => seg_ball' hq hy)
    (by trop []) w.c.jet').trans (by trop [])

lemma there {q} (hq : q ∈ front x) : w.u q ∈ back (w.u x) :=
  mem_ball_iff_norm.mpr (by trop [w.u_lip (infront _) hq, mem_ball_iff_norm.mp hq])

end

/-- To send y to z, translate in chart coordinates. -/
def slide (y z q) := w.v (w.u q + (w.u z - w.u y))

omit [Fintype I] [DecidableEq I] [CollarTheory] in
lemma v_disc : RigOn w.v (back (w.u x)) :=
  rigOn_ball_of_cjet (by trop []) w.c.reg' fun q h => (w.c.jet' q h).mono_set
    (by rw [um_box_eq]; exact closedBall_subset_closedBall (by trop []))

end Wave

abbrev patchBall (x : AsymptoticVector3) := ball x patchSize

omit [HarmonicTransfer.FarApart] [CollarTheory] in
lemma here (x) : x ∈ patchBall x := mem_ball_self patchSize_pos

omit [CollarTheory] in
lemma front_of {x q} (h : q ∈ patchBall x) : q ∈ front x := ball_subset_ball (by trop []) h

/-- Hypotheses for this relabeling around x. -/
structure SlideOK {x} (w : Wave b x) (y z : AsymptoticVector3) : Prop where
  src : y ∈ patchBall x
  dst : z ∈ patchBall x
  near : ‖z - y‖ < H⁻¹
  flat : z 2 = y 2

namespace SlideOK
variable {x} {w : Wave b x} {y z} (h : SlideOK w y z)
include h

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] [CollarTheory] in
lemma symm : SlideOK w z y := ⟨h.dst, h.src, by rw [norm_sub_rev]; exact h.near, h.flat.symm⟩

section

omit [Fintype I] [DecidableEq I] [CollarTheory]

lemma small : ‖w.u z - w.u y‖ ≤ H⁻¹ * rate 301 := by
  trop [w.u_lip (front_of h.src) (front_of h.dst), h.near]

lemma there {q} (hq : q ∈ front x) : w.u q + (w.u z - w.u y) ∈ back (w.u x) := by
  refine ball_shift (w.there hq) ?_
  rw [add_sub_cancel_left]
  trop [h.small]

lemma reg : RegularOn (w.slide y z) (front x) :=
  w.c.reg'.comp (w.c.reg.add (.const _)) (fun _ hq => h.there hq)

lemma coarse {q} (hq : q ∈ front x) :
    ‖w.slide y z q - q‖ ≤ H⁻¹ * rate 302 := by
  have k := w.v_lip (w.there hq) (h.there hq)
  rw [w.c.left _ hq, add_sub_cancel_left] at k
  exact k.trans (by trop [h.small])

lemma onward {q} (hq : q ∈ front x) : w.slide y z q ∈ front x :=
  ball_shift hq (by trop [h.coarse hq])

lemma project {q} (hq : q ∈ front x) :
    w.u (w.slide y z q) = w.u q + (w.u z - w.u y) :=
  w.c.right _ (h.there hq)

lemma undo {q} (hq : q ∈ front x) : w.slide z y (w.slide y z q) = q := by
  rw [Wave.slide, h.project hq, add_assoc, sub_add_sub_cancel, sub_self, add_zero, w.c.left _ hq]

lemma mark : w.slide y z y = z := by
  rw [Wave.slide, add_sub_cancel, w.c.left _ (front_of h.dst)]

lemma height {q} (hq : q ∈ front x) : w.slide y z q 2 = q 2 := by
  rw [← w.c.height _ (h.onward hq), h.project hq, Pi.add_apply, Pi.sub_apply,
      w.c.height _ hq, w.c.height _ (front_of h.dst), w.c.height _ (front_of h.src),
      h.flat, sub_self, add_zero]

lemma diff {q} (hq : q ∈ front x) : DifferentiableAt 𝓡 (w.slide y z) q :=
  (h.reg.regAt (isOpen_ball.mem_nhds hq)).diff

lemma vol {q} (hq : q ∈ front x) : (jacobianWithin univ (w.slide y z) q).det = 1 := by
  have e : jacobianWithin univ (w.u ∘ w.slide y z) q =
    jacobianWithin univ (fun p => w.u p + (w.u z - w.u y)) q :=
    jacobianWithin_congr (Filter.eventually_of_mem
      (isOpen_ball.mem_nhds hq) (fun _ hp => h.project hp))
  rw [jacobianWithin_comp ((w.c.reg.regAt (isOpen_ball.mem_nhds (h.onward hq))).diff) (h.diff hq),
    jacobianWithin_add_const] at e
  simpa [Matrix.det_mul, w.c.vol _ hq, w.c.vol _ (h.onward hq)] using congrArg Matrix.det e

/-- Derivative of label displacement small *on the horizontal cap scale*,
up to very mild losses. Use coarse value bound over a larger patch
and analyticity. -/
lemma fee {q} (hq : q ∈ front x) (v) :
    ‖dirDerivWithin univ v (fun p => w.slide y z p - p) q‖ ≤ ‖v‖ * (H⁻¹ * rate 306) := by
  have s := w.v_disc.comp (w.u_disc.add (.const _)) (fun _ hp => h.there hp)
  have r : DiscRegion 𝓡 (front x) (closedBall 0 (rate 305)⁻¹) := by
    rw [← um_box_eq]
    exact discRegion_ball (by trop []) (by trop [])
  have j := ((s.sub .id).discMap (fun _ hp => h.coarse hp) r).cjet r (h.reg.sub .id).ni hq
  exact (j.dirDerivWithin_ball (by trop []) v).norm.trans (by trop [])

/-- Hence the exact Cartesian cap on the movement, everywhere in our
patch: just compare to the cap at y. -/
lemma step (a : Frame b W Z) {q} (hq : q ∈ patchBall x) : w.slide y z q - q ∈ step Z := by
  refine ⟨?_, by simp [h.height (front_of hq), a.pos]⟩
  have d := um_trans_lt (mem_ball_iff_norm.mp hq) (um_symm_lt (mem_ball_iff_norm.mp h.src))
  have lip := walk (h.reg.sub .id) (front_of h.src) (front_of hq)
    (fun _ hp => h.fee hp _)
  change ‖w.slide y z q - q - (w.slide y z y - y)‖ ≤ _ at lip
  rw [h.mark] at lip
  rw [← sub_add_cancel (_ - q) (z - y)]
  trop [lip, h.near, d]

lemma jac_small {q} (hq : q ∈ front x) : JacSmall (jacobianWithin univ (w.slide y z) q) := by
  unfold JacSmall
  rw [← jacobianWithin_id q, ← jacobianWithin_sub (h.diff hq) differentiableAt_id]
  constructor
  · refine (Matrix.norm_le_iff (by trop [])).mpr fun i j => (norm_le_pi_norm _ i).trans
      ((h.fee hq (asymptoticUnitVec j)).trans ?_)
    rw [norm_asymptoticUnitVec]
    trop []
  · intro j
    have d := (h.diff hq).sub differentiableAt_id
    refine (congrFun (jacobianWithin_row d 2) j).trans ?_
    refine (MovingDomain.dirDerivWithin_congr (g := fun _ => 0) ?_ _).trans (dirDerivWithin_const ..)
    filter_upwards [isOpen_ball.mem_nhds hq] with p hp
    exact sub_eq_zero.mpr (h.height hp)

lemma map (a : Frame b W Z) :
    MapsTo (w.slide y z) (W ∩ patchBall x) (W ∩ patchBall x) :=
  fun _ hq => ⟨a.live hq.1 (h.step a hq.2), ball_shift hq.2
    ((h.step a hq.2).1.trans (by trop []))⟩

lemma is_relabel (a : Frame b W Z) : Relabel (W ∩ patchBall x) (w.slide y z) where
  has := a.w.region.inter (.ball ..)
  reg := h.reg.mono (fun _ hq => front_of hq.2)
  bij := Set.InvOn.bijOn ⟨fun _ hq => h.undo (front_of hq.2),
      fun _ hq => h.symm.undo (front_of hq.2)⟩ (h.map a) (h.symm.map a)
  vol _ hq := h.vol (front_of hq.2)

end

omit [DecidableEq I] [CollarTheory] in
/-- All sources in the patch see the same phase change. -/
lemma angle {q} (hq : q ∈ patchBall x) :
    Same (b.theta (w.slide y z q) - b.theta q) (b.theta z - b.theta y) := by
  have f := front_of hq
  refine ((w.same (h.onward f)).sub (w.same f)).trans ?_
  have e : w.tone (w.slide y z q) - w.tone q = w.tone z - w.tone y := by
    ext k
    simp [Wave.tone, h.project f, dotProduct_add, dotProduct_sub]
  rw [e]
  exact ((w.same (front_of h.dst)).sub (w.same (front_of h.src))).symm

end SlideOK

namespace Raw
variable (s : Raw b W Z E F)

/-! ## Horizontal and angle test -/

omit [CollarTheory] [ModelVectorSpace E E₀] [FD E] [ModelVectorSpace F F₀] [FD F] in
lemma buffer {x} (c : Mask x radius) :
    MovingDomain.Inset (W ∩ patchBall x) (s.K ∩ Function.support c.m) := by
  obtain ⟨L, k, u, v⟩ := exists_kSet_between_balls x (show radius < patchSize by trop [])
  have i : MovingDomain.Inset (patchBall x) (Function.support c.m) := ⟨_, k,
    fun _ ne => u (mem_closedBall.mpr (by rw [dist_eq_norm]; exact c.near ne)), v⟩
  exact i.preimage (.ball ..) s.frame.w.region NearlyInternalOn.id s.stock

omit [FD F] in
/-- Apply relabeling on a single patch: beam from a source region buffered
inside the patch (there use the relabeling), plus tail. -/
lemma patch_test {x} (hx : x ∈ W) {τ : 𝓡 → Yaw I} {e : Yaw I}
    {r : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (d : ∀ z, ‖z‖ < 1 → Relabel (W ∩ patchBall x) (r z))
    (scan : ∀ q ∈ patchBall x, Scan b Z τ e q (fun z => r z q))
    (m : ∀ z, ‖z‖ < 1 → s.LocalMove (τ 0) (τ z) x (r z)) :
    Disc (fun z => s.output (τ z) (s.Y (τ z) (r z x))) := by
  obtain ⟨c⟩ := mask x (r := radius) (by trop [])
  have atx := scan x (here x)
  have far := tail hx c atx.center (fun z hz => (m z hz).cue x (here x))
    (atx.read s.frame s.pane hx)
  have : IsUltrametricDist F := ModelVectorSpace.ultraDist
  refine ((ray (O := W ∩ patchBall x) ⟨hx, here x⟩ inter_subset_left d (fun q hq => scan q hq.2) ?_
    c.regOn (s.buffer c) ?_).add far).congr fun _ _ => (s.split c.regOn _ _).symm
  · intro q hq z hz
    exact track hx (m z hz) hq.1 ((m z hz).cue q hq.2)
  · intro q hq
    refine c.disc (scan q hq.2).disc (fun z hz => ?_)
    rw [(scan q hq.2).center]
    exact ((scan q hq.2).step z hz).1.le.trans (by trop [])

omit [FD F] in
/-- Finish the kernel test. Horizontal observer movement `y`:
synchronize on observer patch using local phase-chart slide `r`, with
phase offset `τ` set by desired angular movement at that observer. -/
lemma clear : s.ClearTest s.output := by
  refine ⟨s.watcher, s.tag, ?_, fun _ => s.upwards⟩
  intro x hx θ v hv flat e he
  obtain ⟨w⟩ := wave s.frame.t (s.frame.w.sub hx)
  let y (z : 𝓡) := x + z • v
  let r z := w.slide x (y z)
  let τ z := θ + z • e - b.theta (y z)
  have beat z (hz : ‖z‖ < 1) : SlideOK w x (y z) := by
    have near := (s.frame.step_ray hv x hz).1
    exact ⟨here x, mem_ball_iff_norm.mpr (near.trans (by trop [])), near, by simp [y, flat]⟩
  have scan q (hq : q ∈ patchBall x) : Scan b Z τ e q (fun z => r z q) := by
    refine ⟨by simpa [r, y, Wave.slide] using (w.c.left q (front_of hq)),
      fun z hz => (beat z hz).step s.frame hq, ?_, he, ?_⟩
    · exact w.v_disc ((Disc.const _).add ((w.u_disc (Disc.line x v)
        (fun z hz => front_of (beat z hz).dst)).sub (.const _)))
        (fun z hz => (beat z hz).there (front_of hq))
    · intro z hz
      convert ((beat z hz).angle hq).add (.refl (b.theta q + τ z)) using 1
      · abel
      · simp only [τ, y, zero_smul, add_zero]; abel
  have m z (hz : ‖z‖ < 1) : s.LocalMove (τ 0) (τ z) x (r z) :=
    ⟨(beat z hz).reg.mono (fun _ => front_of),
      fun q hq => (scan q hq).cue hz (.inl ((beat z hz).height (front_of hq))),
      fun _ hq => (beat z hz).jac_small (front_of hq)⟩
  have : IsUltrametricDist F := ModelVectorSpace.ultraDist
  refine (s.patch_test hx (fun z hz => (beat z hz).is_relabel s.frame) scan m).congr
    (fun z hz => ?_)
  rw [(beat z hz).mark]
  rfl

end Raw

/-! ## Assembling the calculus -/

lemma Frame.rules (a : Frame b W Z) {f : Field I E} (h : Good b W Z f) :
    SeatRules b W Z f where
  seat_reg := a.seat_reg h
  joint := a.joint h
  reg := a.reg h
  cd := a.deriv h
  improve := a.improve h
  shift := a.shift h
  kernel pane stock support := by
    rcases pane.rigged with l | ⟨l, k⟩
    · exact KernelInput.push ⟨a, _, pane.good, pane.change, True, l,
        fun n => (n trivial).elim, f, h, _, stock, support⟩ Raw.clear
    · exact KernelInput.push ⟨a, _, pane.good, pane.change, False, l, fun _ => k,
        f, h, _, stock, support⟩ Raw.clear

lemma Frame.lens (a : Frame b W Z) : Eyepiece b W Z where
  ticket := a.t
  width := a.w
  sheet := a.sheet
  book := ⟨a.rules, a.base, a.integrate, a.approx⟩
  sharpen := a.sharpen

end PressureFeedback.VorticityClearance.Optical
end

public section
namespace PressureFeedback.VorticityClearance.Optical
open Analysis.AsymptoticField MovingDomain

theorem optics [Geo.CollarTheory] :
    WStep (HarmonicTransfer.FarApart) (: Optics) := by
  refine Filter.Eventually.of_forall ?_
  intro p s f
  exact ⟨fun t w => Frame.lens ⟨t, w⟩⟩

theorem recorder [EpochAPI] :
    WStep (HarmonicTransfer.FarApart Optics) (: Recorder) := by
  refine Filter.Eventually.of_forall ?_
  intro p s f o
  exact ⟨fun u => u.record⟩

end PressureFeedback.VorticityClearance.Optical

end

end OAI.MathematicalPhysics.NavierStokes
