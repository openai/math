module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Amp.Local
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Amp.ResponseEstimate
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Raw.Projection


open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.Amp

variable {p : TierBudgets}

open scoped Note

section Decode

variable {B : Packet} {d : R3 → ℂ} {s : Setting p} {o : Bool} {w : Note p} {g : Snap s o}
variable [LPGood p] [OK s]

/-! ## Product estimate -/

lemma cross_diff (a b a' b' : C3) :
    ‖cross a b - cross a' b'‖ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by
  apply err_via (cross a' b)
  rw [← cross_sub_left, ← cross_sub_right]
  exact add_le_add (norm_cross_le ..) (norm_cross_le ..)

lemma pull_cross (r : ℝ) (a b : C3) :
    r • cross a b = cross (r • a) b := by
  rw [← Complex.coe_smul, ← cross_smul_left, Complex.coe_smul]

lemma continuous_cross {a b : R3 → C3} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => cross (a y) (b y)) :=
  ((crossCLM ℂ).continuous.comp ha).clm_apply hb

omit [LPGood p] in
lemma pin_real_smul (p : TierBudgets) (k a) (f : Packet) (y) :
    a • pin p k f y = pin p k (fun z => (a : ℝ) • f z) y := by
  simp only [pin, TierBudgets.py, TierBudgets.px, funext (p.band_real_smul 0 k a f)]
  exact (p.band_real_smul ..).symm

namespace Fields
variable (f : Fields g) {z : R3} {N : Packet}

def Saw (w : Note p) (B : Packet) :=
  ∀ y ∈ g.patch, ‖proj p w.k 1 f.W y - B y‖ ≤ p.hard ^ 70 * w.tol y

/-- Pay the nonlocal pressure error against a local small factor, giving
accuracy at the local tolerance. -/
lemma product (h : g.Deep ∨ g.Shallow) (hk : w.High)
    (hc : Coupling p w.k B N) (hs : Sender p w.k B o d)
    (hz : dist z g.x ≤ 4) (hw : f.Saw w B) :
    ‖s.μ⁻¹ • cross (proj p w.k 1 f.u z) (proj p w.k 1 f.W z) -
      response s g.F o g.x g.t • cross (waveVec w.k o d z) (B z)‖ ≤
      power s g.F o g.x g.t * (p.hard ^ 140 * w.tol g.x / w.K) +
        p.V ^ (-0.004 : ℝ) := by
  have hp := f.pressure h hk hs hz (fun y hy => by payfund [hw y hy])
  have hz' : z ∈ g.patch := hz.trans_lt (by payfund [])
  have hb := ramp_ratio p ((PiLp.dist_apply_le z g.x 1).trans (hz.trans (by norm_num)))
  rw [pull_cross, pull_cross]
  apply (cross_diff ..).trans
  payfund [hp, norm_le_norm_sub_add (proj p w.k 1 f.W z) (B z),
    hc.receiver z, hw z hz', hb, hk.1,
    g.response_le, hs.small z, norm_waveVec w.k o d z]

lemma match_source (h : g.Deep ∨ g.Shallow) (hk : w.High)
    (hc : Coupling p w.k B N) (hs : Sender p w.k B o d)
    (hb : Continuous B)
    (hz : z ∈ closedBall g.x 2) (hw : f.Saw w B) :
    ‖matchSource s w.k f.u f.W z -
      response s g.F o g.x g.t • received p w.k o d B z‖ ≤
      power s g.F o g.x g.t * (p.hard ^ 150 * w.tol g.x / w.K) +
        p.V ^ (-0.003 : ℝ) := by
  rw [matchSource, Pi.smul_apply, received, pin_real_smul, pin_real_smul]
  refine (Raw.norm_pin_sub_le p _
    ((continuous_cross (Raw.continuous_proj p _ _ f.physics.smooth_u.continuous)
      (Raw.continuous_proj p _ _ f.physics.smooth_W.continuous)).const_smul s.μ⁻¹)
    ((continuous_cross (hs.vec_cont hk) hb).const_smul (response s g.F o g.x g.t))
    (fun t u ht hu => f.product h hk hc hs ?_ hw)).trans ?_
  · have hb : z + u • unitVec 1 + t • unitVec 0 ∈ closedBall z 1 := by
      rw [mem_closedBall, add_assoc, dist_eq_norm, add_sub_cancel_left]
      apply (norm_add_le ..).trans
      simp only [norm_smul, Real.norm_eq_abs, norm_unitVec, mul_one]
      exact (add_le_add hu ht).trans (by norm_num)
    exact Raw.cb_subset (t := 4) hz (by norm_num) hb
  · payfund [g.response_le]

end Fields

end Decode

section Communication

variable {w : Note p} {A : Set R3} {B N : Packet} {x y z : R3}

lemma Near.neighborhood (hx : Near p A x) : closedBall x 2 ⊆ A :=
  fun _ hy => hx ((mem_closedBall.mp hy).trans (by payfund []))

/-! ## Nominal signals as test functions -/

variable [LPGood p]

lemma Shape.band {C} {n} {f : Packet} (hf : Shape (box p x (n + 1)) f C) (i k) :
    Shape (box p x n) (p.band i k f) (p.hard * C) where
  cont := p.continuous_band i k hf.cont
  small y hy := p.norm_band_le i k (fun _ hz =>
    hf.small _ (box_step hy (closedBall_subset_closedBall (by norm_num) hz)))
  lip y hy z hz := by
    rw [mul_assoc]
    have hc (v) : Continuous (fun t : ℝ => f (v + t • unitVec i)) :=
      hf.cont.comp (continuous_const.add (continuous_id.smul continuous_const))
    rw [TierBudgets.band, TierBudgets.band, ← p.band1_sub k (hc y) (hc z)]
    apply p.norm_band1_le
    intro t ht
    have hstep (v : R3) : v + t • unitVec i ∈ closedBall v 1 := by
      simpa [norm_smul] using ht.trans (by norm_num : (1 : ℝ) / 8 ≤ 1)
    simpa only [add_sub_add_right_eq_sub] using
      hf.lip _ (box_step hy (hstep _)) _ (box_step hz (hstep _))

lemma Shape.delivery {o d}
    (hb : Shape (box p x 33) B (p.D ^ (-0.004 : ℝ)))
    (hk : w.High) (hs : Sender p w.k B o d) :
    Shape (box p x 31) (received p w.k o d B) (p.D ^ (-0.01 : ℝ)) := by
  have hr : Shape (box p x 33) (fun y => cross (waveVec w.k o d y) (B y))
      (p.D ^ (-0.008 : ℝ)) := by
    refine ⟨continuous_cross (hs.vec_cont hk) hb.cont, ?_, ?_⟩
    · intro y hy
      apply (norm_cross_le ..).trans
      payfund [norm_waveVec w.k o d y, hs.small y, hb.small y hy, hk.2]
    intro y hy z hz
    apply (cross_diff ..).trans
    payfund [hs.vec_rate hk y z, hb.small y hy, hb.lip y hy z hz,
      norm_waveVec w.k o d z, hs.small z, hk.2]
  exact ((hr.band 0 (2 * w.k)).band 1 0).mono le_rfl (by payfund [])

/-! ## Calibration -/

variable {s : Setting p} [OK s] {F : Motion} {o : Bool}

omit [LPGood p] in
lemma calibration {l r}
    (hc : (cart p s.h).Comm s (axisTalk o) F l r)
    (hx : x ∈ (cart p s.h).dom) :
    ContinuousOn (response s F o x) (Icc l r) ∧ ContinuousOn (power s F o x) (Icc l r) ∧
    |(∫ t in l..r, response s F o x t) - 1| ≤ p.D ^ 10 ∧
    (∫ t in l..r, power s F o x t) ≤ p.hard := by
  have cont (C) := Readout.continuous
    (Screen.regular_cart p (by payfund [])) hx p F (axisTalk o) C
  have frac (C) := (continuous_const (y := s.N0) |>.mul (cont C)).div_const s.μ
  have hm : 0 < s.μ := by payfund []
  unfold response power
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (frac .comm).continuousOn
  · -- Explicit intensity reduction as in `Snap.power_eq`.
    simpa only [Pi.mul_apply, Screen.power, Readout.intensity, Readout.pick] using
      ((frac .heat).continuousOn (s := Icc l r))
  · rw [intervalIntegral.integral_div, div_sub_one hm.ne', abs_div, abs_of_pos hm]
    payfund [hc.cal x hx]
  · rw [intervalIntegral.integral_div, div_le_iff₀ hm]
    exact hc.power x hx

/-! ## Communication interval -/

def Prepared (w : Note p) (A) (U B : Packet) :=
  ∀ x, Room p A x → Match p A x 33 U B (p.D ^ (-0.004 : ℝ)) (p.hard ^ 60 * w.tol x)

namespace Air

variable {a c b : ℝ} {Z : ℝ → Pair} {u : ℝ → R3 → R3}
variable (air : Air s A a c b w.k Z u F)
  (hp : Prepared w A (proj p w.k 1 (Z a).W) B)
include air hp

omit [LPGood p] [OK s] in
lemma receiver_bound (hy : Room p A y) {t} (ht : t ∈ Icc a b) :
    ‖proj p w.k 1 (Z t).W y - B y‖ ≤ p.hard ^ 70 * w.tol y :=
  ((hp y hy).keep (air.raw _ ht) (by payfund [])).center.trans (by payfund [])

variable (hk : w.High) (hc : Coupling p w.k B N)
include hk hc

/-- Test the projected quadratic source at one time in one orientation. -/
lemma instant {t d} (ht : t ∈ Icc (left a c o) (right c b o))
    (hs : Sender p w.k B o d) (hx : Near p A x) :
    |response s F o x t| ≤ power s F o x t ∧
    Close (closedBall x 2)
      (read s w.k (fun y => cross (u t y) ((Z t).W y)))
      (response s F o x t • received p w.k o d B)
      (power s F o x t * (p.hard ^ 160 * w.tol x / w.K) + p.D ^ 9) := by
  have ht' : t ∈ Icc a b := by
    cases o
    · exact ⟨ht.1, ht.2.trans air.times.2⟩
    · exact ⟨air.times.1.trans ht.1, ht.2⟩
  obtain ⟨q, hv, ho, hβ, hh, hr, hd⟩ := (air.geometry o).view t ht
  -- One velocity comparison, freezing at x. Have room at
  -- every point needed to test vorticity.
  have room (y) (hy : y ∈ ball x (p.V ^ (0.34 : ℝ))) : Room p A y :=
    hx.room_of ((mem_ball.mp hy).le.trans (by payfund []))
  have hz : ball x (p.V ^ (0.34 : ℝ)) ⊆ A := fun y hy => (room y hy).self
  let g : Snap s o := ⟨x, hz.trans air.inside, F, t, q, hv, ho, hβ, hh, hr⟩
  have hg : g.Deep ∨ g.Shallow := hd.imp (fun h => g.deep_of h) (fun h => h)
  obtain ⟨v, hv'⟩ := air.physics t ht' q hv
  let f : Fields g := ⟨_, _, v, A, hz, hv'⟩
  have hw : f.Saw w B := fun y hy =>
    air.receiver_bound hp (room y hy) ht'
  have hr' : |response s F o x t| ≤ power s F o x t := g.response_le
  refine ⟨hr', ?_⟩
  intro y hy
  have hs' : ‖matchSource s w.k (u t) (Z t).W y -
      (response s F o x t • received p w.k o d B) y‖ ≤
      power s F o x t * (p.hard ^ 150 * w.tol x / w.K) + p.V ^ (-0.003 : ℝ) :=
    f.match_source hg hk hc hs (hp x hx.room).shape.cont hy hw
  apply err_via (matchSource s w.k (u t) (Z t).W y)
  payfund [air.match_leak t ht' _ (hx.neighborhood hy), hs', hr']

/-- Duhamel through communication, and last heat. -/
lemma final_heat {U : Packet} (ht : Transmits p A p.heatY (read s w.k (Z b).m) U)
    (hx : Near p A x) :
    ‖U x - N x‖ ≤ p.hard ^ 190 * w.tol x / w.K := by
  obtain ⟨d, hs, hn⟩ := hc.transfer
  let packet := fun o => received p w.k o (d o) B
  let m := packet false + packet true
  have hb (o) := (hp x hx.room).shape.delivery hk (hs o)
  -- Test the same packets and rates by Duhamel throughout radius one.
  have hclose : Close (closedBall x 1) (read s w.k (Z b).m) m
      (p.hard ^ 180 * w.tol x / w.K) := by
    intro y hy
    have r : closedBall y 1 ⊆ closedBall x 2 := Raw.cb_subset hy (by norm_num)
    have tp (o) : Test p y (packet o) :=
      (hb o).mono (box_step (box_step box_self hy)) (by payfund [])
    have hood := r.trans hx.neighborhood
    refine (air.duhamel y (hood (mem_closedBall_self zero_le_one))
      (fun z hz => air.inlet z (hood hz)) packet tp
      (p.hard ^ 160 * w.tol x / w.K) (by payfund []) ?_).trans (by payfund [])
    intro o
    obtain ⟨hr, hpow, h1, h2⟩ := calibration (air.geometry o) (air.inside hx.room.self)
    refine ⟨_, _, hr, hpow, h1, h2, fun t ht => ?_⟩
    obtain ⟨hle, hfit⟩ := air.instant hp hk hc ht (hs o) hx
    exact ⟨hle, fun z hz => hfit z (r hz)⟩
  -- Test through final heat.
  have hm : Test p x m :=
    ((hb false).add (hb true)).mono (box_step box_self) (by payfund [])
  have he := ht x hx.room.self m hm _ (by payfund []) hclose
  exact err_chain he (hn x) (by payfund [])

end Air

end Communication

/-! ## Assembly and wiring -/

variable [LPGood p] {s : Setting p} [OK s]

theorem Note.Tracks.sort_high
    {w : Note p} {odd : Bool} {A : Set R3} {z z' : Pair} {M N : Packet} {x : R3}
    (h : w.Tracks A (proj p w.k 1 z.m) M)
    (hk : w.k ≠ 0) (story : StorySort s odd w.k M N)
    (raw : RawSort s A odd w.k z z') (hx : Near p A x) :
    TracksAt p (2 * w.k) (signal s (2 * w.k) 0) (w.i + 1) z' N x := by
  obtain ⟨a, c, b, Z, u, F, start, air, last, finish⟩ := raw.high hk
  obtain ⟨narrow, couple⟩ := story.high hk
  have hi := w.high hk
  have hp : Prepared w A (proj p w.k 1 (Z a).W) (recv s odd M) :=
    fun _ hy => h.prepare hy start
      (fun _ => ⟨hi, narrow_err raw.entrance story.regular narrow⟩)
  have he := air.final_heat hp hi couple last hx
  unfold TracksAt
  rw [signal, ite_eq_right
    (mul_ne_zero (by norm_num) hk), Setting.level, pow_zero, mul_one, w.tol_next]
  apply err_via (read s w.k z'.m x)
  rw [norm_sub_rev]
  have hK : max 1 |2 * w.k| ≤ 2 * w.K :=
    max_le (by payfund []) (by payfund [hi.1])
  payfund [he, finish x hx.room.self, hK, le_max_left (1 : ℝ) |2 * w.k|]

/-- Maintaining tracks through the sorting operation; this is where
the carrier frequency doubles. -/
theorem sorting {A odd k z z' M N i} (hsize : Snapped p k)
    (story : StorySort s odd k M N) (raw : RawSort s A odd k z z')
    (hi : i ≤ count p)
    (ht : ∀ x ∈ A, TracksAt p k 1 i z M x)
    (x) (hx : Near p A x) :
    TracksAt p (2 * k) (signal s (2 * k) 0) (i + 1) z' N x := by
  let w : Note p := ⟨i, hi, k, hsize⟩
  have h : w.Tracks A (proj p k 1 z.m) M := ⟨ht, story.regular⟩
  by_cases hk : k = 0
  · exact h.sort_zero hk story raw hx
  · exact h.sort_high hk story raw hx

/-- Maintaining tracks through each of the (many) enhancer modules. -/
theorem amplifier {A odd k z z' M N j i} (hsize : Snapped p k)
    (story : StoryAmp s odd k M N)
    (raw : RawAmp s A odd k (signal s k j) z z')
    (hi : i ≤ count p)
    (ht : ∀ x ∈ A, TracksAt p k (signal s k j) i z M x)
    (x) (hx : Near p A x) :
    TracksAt p k (signal s k (j + 1)) (i + 1) z' N x := by
  let w : Note p := ⟨i, hi, k, hsize⟩
  have h : w.Tracks A (proj p k (signal s k j) z.m) M := ⟨ht, story.regular⟩
  exact h.amp story raw hx

end VorticityPreparation.LayerGeneration.Purify.Amp

end

end OAI.MathematicalPhysics.NavierStokes
