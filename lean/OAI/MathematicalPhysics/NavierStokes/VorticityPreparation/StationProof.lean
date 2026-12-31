module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ControlHypothesesForLensEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Rescaling
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Algebra
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Score
import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
import OAI.Analysis.VectorCalculus.PlanarTurns
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Issuing events

* A station supplies many rigs. When the target fits in a local seat,
  synthesis may leave the seat but still controls all exterior labels.
  We can measure this on a round sleeve centered on the station even
  though the target may be off-center.
* A booth is more permissive. It accepts an entire performance (in the
  centered coordinates of a station), or a unit-slot motion from a
  different device, dressed by rotation and scaling.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set Metric
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Lens
open Motion PotentialSynthesis

/-- The basic tether construction: when synthesizing `G` in response
to a command `F`, use `G ∘ F⁻¹`. Exactly the right label correspondence
outside the seat, rest-to-rest by endpoint agreement. -/
lemma issue {F G : Motion} {Q ε : ℝ} (p : ControlBudget)
    (fm : F.IsMove) (gm : G.IsMove) (eq : G 1 = F 1)
    (fs : F.SupportedIn p.S) (gs : G.SupportedIn p.S)
    (fb : F.Bound Q) (gb : G.Bound Q)
    (sc : ∃ w, IsScore G p.β p.S p.A Q ε w)
    (act : F.SupportedIn p.seat)
    (pose : ∀ t, p.pose (F.symm.trans G t) ((F.symm.trans G).symm t))
    (le : 8 * Q ^ 3 ≤ p.P) (error : ε ≤ p.ε) :
    p.Event 0 1 G ∧ G.Bound p.P := by
  obtain ⟨_, w⟩ := sc
  have cost : Q ≤ p.P := by pay [gb.one_le, le]
  refine ⟨⟨gm, zero_le_one, gs, gb.velBound.mono (by pay [gb.one_le]) le,
    ⟨_, w.mono gb.pos cost error⟩, _, ⟨?_, fs.symm.trans gs,
      (fb.symm.trans gb).mono (by pay [gb.one_le, le]), pose⟩, ?_⟩, gb.mono cost⟩
  · intro t ht
    funext x; rw [Motion.trans_apply]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht
    · rw [gm.start _ ht, fm.symm.start _ ht, id_eq]
    · rw [gm.stop _ ht, fm.symm.stop _ ht, eq, Motion.apply_symm_apply, id_eq]
  · intro t x hx; rw [Motion.trans_apply, act.symm t x hx]

/-! ## Changing origin at a station -/

namespace Station
variable {s : Station} {A B : Set R3} {z c d : R3} {F : Motion} {a b Q ε : ℝ}

variable {fields : Set (R3 → R3)}

/-- At the origin the local and ambient field classes coincide. -/
public lemma budgetFor_zero_fields : (s.budgetFor fields 0 A).A = fields := by
  simp only [budgetFor, sub_zero]
  ext; exact Iff.rfl

/-- A station at the origin allows exactly the four basic instruments on its workspace. -/
public lemma allowed_eq_BasicOn : (s.budget 0 A).A = BasicOn (ball 0 s.W) :=
  budgetFor_zero_fields

/-- A field agreeing with a harmonic gradient on the workspace agrees with
that gradient on each smaller concentric ball. -/
public lemma budgetFor_zero_subset_HarmOn (harm : fields ⊆ HarmOn (ball 0 s.W))
    {r} (hr : r ≤ s.W) : (s.budgetFor fields 0 A).A ⊆ HarmOn (ball 0 r) := by
  rw [budgetFor_zero_fields]
  intro f hf
  obtain ⟨v, hv, e⟩ := harm hf
  exact ⟨v, hv, e.mono (ball_subset_ball hr)⟩

/-- On each smaller concentric ball, every field allowed by the instrument budget
agrees with the gradient of a harmonic polynomial of degree at most three. -/
public lemma allowed_subset_HarmOn {r} (hr : r ≤ s.W) : (s.budget 0 A).A ⊆ HarmOn (ball 0 r) :=
  budgetFor_zero_subset_HarmOn (BasicOn_subset_HarmOn _) hr

def carry (u : ℝ → R3 → R3) (z : R3) : ℝ → R3 → R3 :=
  fun t x => u t (x - z)

lemma jet_carry {u : ℝ → R3 → R3} {r M} {k : ℕ}
    (h : ∀ x, JetBoundAt k 2 r (Function.uncurry u) x M) (z x) :
    JetBoundAt k 2 r (Function.uncurry (carry u z)) x M := by
  change JetBoundAt _ _ _ (fun y : ℝ × R3 => u y.1 (y.2 - z)) _ _
  simpa only [Function.uncurry, Prod.fst_add, Prod.snd_add, zero_add, sub_eq_neg_add]
    using (h ((0, -z) + x)).shift

abbrev priced (s : Station) (fields : Set (R3 → R3)) (c : R3) (A : Set R3)
    (Q ε : ℝ) : ControlBudget :=
  { s.budgetFor fields c A with P := Q, ε }

lemma shift (h : (s.priced fields c A Q ε).Event a b F)
    (hz : z + d = c) (hm : MapsTo (· + z) A B) :
    (s.priced fields d B Q ε).Event a b (F.shifted z) := by
  have m : MapsTo (· + z) (s.budgetFor fields c A).S (s.budgetFor fields d B).S := by
    intro x hx
    change ‖x + z + d‖ ≤ _
    rw [add_assoc, hz]; exact hx

  have eq : (F.shifted z).velocity = carry F.velocity z :=
    funext fun _ => funext fun _ => Motion.velocity_shifted ..
  refine ⟨h.shifted _, h.order, h.supp.shifted m, ?_, ?_, ?_⟩
  · intro k; rw [eq]
    exact jet_carry (h.vel k) z
  · obtain ⟨w, g⟩ := h.wave
    refine ⟨carry w z, g.pulsed.map (fun v x => v (x - z)) (fun _ _ => rfl), ?_, ?_, ?_,
      g.smooth.comp (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const (c := z)))), ?_⟩
    · exact fun t x hx => g.support t (x - z) (fun y => hx (sub_add_cancel x z ▸ m y))
    · intro t; funext x
      unfold carry
      simp only [sub_eq_add_neg, coordDivergence_op.comp_add_right, g.solenoidal, Pi.zero_apply]
    · intro t
      change (fun y => w t (y - d - z)) ∈ fields
      simp only [sub_sub, add_comm d z, hz]
      exact g.allowed t
    · intro k; rw [eq]
      exact jet_carry (g.error k) z
  · obtain ⟨U, g, e⟩ := h.tether
    refine ⟨U.shifted z, ⟨fun t ht => Motion.shifted_id (g.rest t ht) _, g.supp.shifted m,
      g.bound.shifted _, ?_⟩, ?_⟩
    · intro t
      change Snapshot ..
      simp only [Motion.symm_shifted, Motion.shifted_apply, add_assoc, sub_sub, add_comm d z, hz]
      exact g.pose t
    · intro t x hx
      rw [Motion.shifted_apply, Motion.shifted_apply, e t (x - z)
        (fun y => hx (sub_add_cancel x z ▸ hm y))]

/-- Translate the motion and the protected region together. The fields allowed
in station coordinates and the cost of the schedule are unchanged. -/
public lemma translate {f : MotionSchedule} (h : f.Performs (s.budgetFor fields c A))
    (hz : z + d = c) (hm : MapsTo (· + z) A B) :
    (f.shifted z).Performs (s.budgetFor fields d B) := by
  obtain ⟨F, g, e⟩ := MotionSchedule.performs_iff.mp h
  refine MotionSchedule.performs_iff.mpr ⟨_, shift g hz hm, fun t ht => ?_⟩
  funext x
  change f.H t (x - z) = _
  rw [e t ht]
  exact tsum_congr fun _ => by rw [Motion.velocity_shifted, add_sub_right_comm]; rfl

/-! ## Supply from a funded station -/

open ContinuousLinearMap

lemma frozen (hQ : 1 ≤ Q) (h : SpatialBound F univ Q) (t) :
    (F.freeze t).Bound Q := by
  have hn : ‖snd ℝ ℝ R3‖ * Q⁻¹ ≤ Q⁻¹ :=
    mul_le_of_le_one_left (inv_nonneg.mpr (zero_le_one.trans hQ)) (by
      refine opNorm_le_bound _ zero_le_one (fun x => ?_)
      rw [one_mul]; exact norm_snd_le x)
  refine ⟨hQ, fun k z => ?_, fun k z => ?_⟩
  · rw [one_div]
    exact (h.fwd t k _ trivial).precomp _ hn
  · rw [one_div]
    exact (h.bwd t k _ trivial).precomp _ hn

namespace Funded

variable {n : ℕ} (h : s.Funded n)
include h

lemma low : 1 ≤ s.N := h.scales.2.2.1

lemma high : s.N ≤ s.H := (le_max_left ..).trans h.scales.2.2.2

lemma scale {X} (le : s.N ≤ X) : s.N ≤ s.device.L * X ^ n :=
  have one := h.low.trans le
  le.trans ((le_self_pow₀ one h.degree).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans one) n) h.good.one_le))

lemma wide : s.r ≤ 8 * s.W := by
  pay [h.scales]

/-- Pose of the exterior excursion, including fixed-time spatial
bounds cheaper than the joint ones. -/
lemma pose (hf : Device.Input s.r s.N F) (t : ℝ) :
    let U := F.symm.trans (s.device.refMotion F)
    (s.budget 0 A).pose (U t) (U.symm t) := by
  have g := h.good.spec hf
  change Snapshot ..
  simp only [sub_zero, add_zero]
  have hx := h.scale (le_max_left _ s.W)
  have space := (((hf.bound.symm.mono hx).freeze t).trans
    (frozen (h.low.trans hx) g.spatial t)).mono h.space
  refine ⟨?_, ?_, fun k => space.jetNorm_slice k t,
    fun k => space.symm.jetNorm_slice k t⟩
  · intro x
    simpa only [Motion.apply_symm_apply, Motion.trans_apply] using g.radial t (F.symm t x)
  · obtain ⟨k, hk, twist⟩ := g.exterior t
    refine ⟨k, hk, fun x hx => ?_⟩
    have hn : x ∉ ball 0 s.r := by
      have le := le_mul_of_one_le_left (zero_le_one.trans h.scales.1) (by norm_num : (1 : ℝ) ≤ 2)
      exact fun h => (mem_ball_zero_iff.mp h).not_ge (le.trans hx.1)
    rw [Motion.trans_apply, hf.supp.symm t x hn]
    exact twist x hx.1 hx.2

/-- Issue first in station coordinates; then translate with the seat. -/
lemma grant (hf : Device.Input s.r s.N F)
    (seat : F.SupportedIn {x | x + -c ∈ A}) (le : s.cost ≤ Q) :
    ((s.budget c A).bid Q).Event 0 1 ((s.device.refMotion F).shifted (-c)) ∧
    ((s.device.refMotion F).shifted (-c)).Bound Q := by
  let B := {x | x + -c ∈ A}
  let p := (s.budget 0 B).bid Q
  have g := h.good.spec hf
  have sub : ball (0 : R3) (8 * s.W) ⊆ p.S := by
    intro x hx
    change ‖x + 0‖ ≤ _
    rw [add_zero]; exact (mem_ball_zero_iff.mp hx).le
  have cost := h.joint.trans le
  have err : s.device.ε ≤ p.ε := by
    change _ ≤ Q * ((s.P * _) / s.P)
    rw [mul_div_cancel_left₀ _ (one_pos.trans_le h.pulse).ne']
    apply le_mul_of_one_le_left h.good.nonneg
    pay [cost, g.bound.one_le]
  obtain ⟨ev, b⟩ := issue p hf.move g.move g.endpoint
    (hf.supp.mono ((ball_subset_ball h.wide).trans sub)) (g.supp.mono sub)
    (hf.bound.mono (h.scale h.high)) g.bound
    ⟨_, g.score.subset sub (allowed_eq_BasicOn (A := B)).ge⟩
    seat (h.pose (A := B) hf) cost err
  exact ⟨shift ev (neg_add_cancel c) (fun _ hx => hx), b.shifted _⟩

variable {seat : ℝ}

omit h in
lemma local_input (fits : seat + ‖c‖ < s.r)
    (motion : F.IsMove) (support : F.SupportedIn (closedBall 0 seat)) (bound : F.Bound s.N) :
    Device.Input s.r s.N (F.shifted c) := by
  refine ⟨motion.shifted _, support.shifted ?_, bound.shifted _⟩
  intro x hx
  exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt
    ((add_le_add_left (mem_closedBall_zero_iff.mp hx) _).trans_lt fits))

lemma fits_support (hs : 1 ≤ seat) (fits : seat + ‖c‖ < s.r) :
    (s.budget c A).S ⊆ closedBall 0 (10 * s.W) := by
  intro x hx
  have le : ‖c‖ ≤ s.r :=
    (le_add_of_nonneg_left (zero_le_one.trans hs)).trans fits.le
  have last : 8 * s.W + ‖c‖ ≤ 10 * s.W := by linarith only [le, h.scales.2.1, h.scales.1]
  have bound : ‖x + c‖ ≤ 8 * s.W := hx
  rw [mem_closedBall_zero_iff, ← add_sub_cancel_right x c]
  exact (norm_sub_le ..).trans ((add_le_add_left bound _).trans last)

lemma reach {f g} (ph : (s.budget c A).pose f g) (x) (hx : ‖x‖ ≤ seat) :
    ‖f x‖ ≤ room c seat := by
  change Snapshot .. at ph
  have abs := (abs_le.mp (ph.radial (x + c))).2
  rw [add_sub_cancel_right] at abs
  rw [← add_sub_cancel_right (f x) c]
  unfold room
  linarith only [norm_sub_le (f x + c) c, norm_add_le x c, hx,
    abs.trans (inv_le_one_of_one_le₀ (h.low.trans h.high))]

end Funded

variable {seat work scope margin speed : ℝ}

public lemma Good.pay (g : s.Good) (c A) : (s.budget c A).Good := by
  obtain ⟨_, h⟩ := g
  refine ⟨profile_envelope, h.pulse, mul_nonneg (zero_le_one.trans h.pulse) h.good.nonneg,
    zero_mem_BasicOn _, fun a f hf => smul_mem_BasicOn a (v := fun x => f (x - c)) hf, ?_⟩
  obtain ⟨U, t, -⟩ := (h.grant (F := Motion.refl) (c := c) (A := A)
    ⟨Motion.refl_isMove, Motion.supportedIn_refl,
      Motion.refl_bound.mono h.low⟩ Motion.supportedIn_refl le_rfl).1.tether
  have he := t.pose 0
  have hi := t.rest 0 left_notMem_Ioo
  rw [Motion.symm_eq_of_eq (G := Motion.refl) (s := 0) hi, hi] at he
  exact he

public lemma Good.valid (g : s.Good) {p : Cell}
    (eq : p.L = s.L) (hs : 1 ≤ seat) (fits : seat + ‖c‖ < s.r)
    (hw : room c seat ≤ work) (hw' : work ≤ 10 * s.W)
    (hb : ∀ x ∈ p.badge, ∀ k, work < ‖x + perShift p.L k‖) :
    (s.rig c seat work scope margin speed).Good p := by
  obtain ⟨n, h⟩ := g
  refine ⟨hs, ?_, hw', rfl, eq.symm ▸ h.fits, eq.symm, Good.pay ⟨n, h⟩ .., hb,
    h.fits_support hs fits, ?_⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans
      ((le_add_of_nonneg_right zero_le_one).trans hw)
  · intro f j ph x hx
    exact mem_closedBall_zero_iff.mpr ((h.reach ph x (mem_closedBall_zero_iff.mp hx)).trans hw)

public lemma Good.does (g : s.Good) {p : ℝ} (hp : p ≤ s.N) (le : s.cost ≤ Q)
    (fits : seat + ‖c‖ < s.r) :
    (s.rig c seat work scope margin speed).Does p Q where
  act {f} motion support bound := by
    obtain ⟨_, h⟩ := g
    have i := Funded.local_input fits motion support (bound.mono hp)
    obtain ⟨ev, b⟩ := h.grant (c := c) (A := closedBall 0 seat) i
      (support.shifted (fun x hx => show x + c + -c ∈ _ by rwa [add_neg_cancel_right])) le
    refine ⟨ev, b, ?_⟩
    funext x; rw [rig, Motion.shifted_apply,
      (h.good.spec i).endpoint, Motion.shifted_apply, sub_neg_eq_add,
      add_sub_cancel_right, add_neg_cancel_right]

end Station

namespace Booth

public lemma valid {b : Booth} (seat) (h : b.Good) : (b.budget seat).Good where
  prof := profile_envelope
  one_le := h.one_le
  nonneg := h.nonneg
  zero := zero_mem_HarmOn _
  scale a _ := smul_mem_HarmOn a
  id_pose x := by simpa using (inv_pos.mpr h.high).le

lemma widen {b : Booth} {A A'} (h : A ≤ A') :
    ControlBudget.Covers (b.budget A) (b.budget A') :=
  ⟨rfl, le_rfl, le_rfl, rfl, Subset.rfl, Subset.rfl, closedBall_subset_closedBall h, fun g => g⟩

/-- If the station fits the booth, the booth can replay its events and schedules
whenever each local field agrees on the workspace with the gradient of a
harmonic polynomial of degree at most three. -/
public lemma Admits.covers {b : Booth} {s : Station} (h : b.Admits s)
    {fields : Set (R3 → R3)} (harm : fields ⊆ HarmOn (ball 0 s.W)) (A) :
    ControlBudget.Covers (s.budgetFor fields 0 (closedBall 0 A)) (b.budget A) where
  len := h.length
  cost := h.cost
  error := h.error
  profile := rfl
  supp := by
    intro x hx
    change ‖x + 0‖ ≤ _ at hx
    rw [add_zero] at hx
    exact mem_closedBall_zero_iff.mpr (hx.trans h.support)
  harm := Station.budgetFor_zero_subset_HarmOn harm h.harmonic
  seat := Subset.rfl
  pose := by
    intro f g hg x
    change Station.Snapshot .. at hg
    simp only [sub_zero, add_zero] at hg
    exact (hg.radial x).trans (inv_anti₀ h.radial.1 h.radial.2)

/-! ## Dressed commands -/

section
variable {F G : Motion} {Q R W ε A : ℝ} {b : Booth} (O : Axes)

abbrev fit (R) (F : Motion) := (F.conjOrtho O).dilate R

lemma fit_support (h : F.SupportedIn (ball 0 W)) (hr : 0 < R) :
    (fit O R F).SupportedIn (ball 0 (R * W)) := by
  apply SupportedIn.dilate_ball _ hr
  apply (h.conjOrtho O).mono
  rintro _ ⟨x, hx, rfl⟩
  simpa using hx

lemma fit_radius (h : ∀ t x, |‖G t x‖ - ‖F t x‖| ≤ ε) (hr : 0 < R) (t x) :
    |‖fit O R G t x‖ - ‖fit O R F t x‖| ≤ R * ε := by
  simp only [fit, Motion.dilate_apply _ hr.ne', Motion.conjOrtho_apply, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (h ..) hr.le

/-- Place the fitted motion in the middle third of the slot. -/
lemma book {O : Axes} {a z}
    (good : b.Good) (large : 100 ≤ Q) (cash : Q ^ 1000 ≤ b.P)
    (dt : Q⁻¹ ≤ z - a)
    (h : (((b.budget A).bid (Q ^ 10)).Event 0 1 (fit O R G)) ∧ (fit O R G).Bound (Q ^ 10)) :
    (b.budget A).Event a z (dress G O R a z) ∧ (dress G O R a z).Bound b.P := by
  let u := a + (z - a) / 3
  let v := a + 2 * ((z - a) / 3)
  have uv : v - u = (z - a) / 3 := by unfold u v; ring
  have pos : 0 < z - a := by pay [large, dt]
  have eq : dress G O R a z = (fit O R G).slot u v := by
    apply Motion.ext
    intro t x
    rw [dress, Motion.slot_apply, Motion.reparam_apply, Motion.slot_apply, uv]
    rw [show 3 * ((t - a) / (z - a)) - 1 = (t - u) / ((z - a) / 3) by unfold u; field_simp; ring]
  rw [eq]
  have hp := valid A good
  constructor
  · have le : Q ^ 10 ≤ b.P := by pay [large, cash]
    have time : Q ^ 10 ≤ (v - u) * b.P := by rw [uv]; pay [large, dt, cash]
    exact (h.1.cash hp le time).pad hp
      (by unfold u; linarith only [pos]) (by unfold v; linarith only [pos])
  have lt : u < v := sub_pos.mp (by rw [uv]; positivity)
  have rate : (v - u)⁻¹ ≤ Q ^ 2 := by rw [uv]; pay [large, dt]
  exact (h.2.slot (by pay [large]) lt rate).mono (by pay [large, cash])

end
end Booth

namespace EventAPI

open Booth
export Booth (valid)

public theorem widen {b : Booth} {s t A A' F}
    (h : (b.budget A).Event s t F) (le : A ≤ A') : (b.budget A').Event s t F :=
  (Booth.widen le).event h

/-- Replay a station event in any booth that admits the station. In local
coordinates each field must agree on the workspace with the gradient of a
harmonic polynomial of degree at most three. -/
public theorem promote {b : Booth} {c : Station} {A s t F}
    (w : b.Admits c) {fields : Set (R3 → R3)} (harm : fields ⊆ HarmOn (ball 0 c.W)) :
    (c.budgetFor fields 0 (closedBall 0 A)).Event s t F → (b.budget A).Event s t F :=
  (w.covers harm _).event

variable {F G : Motion} {Q R W ε A : ℝ} {b : Booth}

/-- Admit one replay from any device that fits inside our budget
after rotation and scaling. -/
public theorem dress (O : Axes) {C r N H L w} {a z : ℝ}
    (good : b.Good) (fi : Device.Input r N F) (gi : Device.Spec C r W N H L ε F G w)
    (hr : 0 < R) (hh : 0 < H) (he : 0 ≤ ε) (hle : r ≤ W)
    (large : 100 ≤ Q) (hn : N ≤ Q) (hc : L * H ^ C ≤ Q) (hs : R ≤ Q) (hi : R⁻¹ ≤ Q)
    (dt : Q⁻¹ ≤ z - a) (hrw : b.r ≤ R * W) (hw : R * (8 * W) ≤ b.W) (hH : R * b.H ≤ H)
    (hA : R * r ≤ A) (cash : Q ^ 1000 ≤ b.P) (err : b.P * ε ≤ b.ε) :
    (b.budget A).Event a z (dress G O R a z) ∧ (dress G O R a z).Bound b.P := by
  apply book good large cash dt
  have fm := (fi.move.conjOrtho O).dilate R
  have gm := (gi.move.conjOrtho O).dilate R
  have bound {F} (h : F.Bound Q) : (fit O R F).Bound (Q * Q) :=
    (h.conjOrtho O).dilate (by pay [large]) hr.ne' (by pay [hs, hr]) (by pay [hi, hr])
  have gb := bound (gi.bound.mono hc)
  have fs := fit_support O fi.supp hr
  have rw : R * r ≤ b.W := by pay [good.rad, hrw, hr, hle, hw]
  have gs : (fit O R G).SupportedIn (b.budget A).S :=
    (fit_support O gi.supp hr).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hw))
  refine issue _ fm gm ?_
    (fs.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall rw))) gs
    (bound (fi.bound.mono hn)) gb (ε := R * ε) ?_
    (fs.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hA)))
    ?_ (show _ ≤ Q ^ 10 by pay [large])
    (show _ ≤ Q ^ 10 * (b.ε / b.P) by pay [he, hr, hs, err, large, cash])
  · funext x
    rw [Motion.dilate_apply _ hr.ne', Motion.dilate_apply _ hr.ne',
      Motion.conjOrtho_apply, Motion.conjOrtho_apply, gi.endpoint]
  · have vel (t x) :
        (fit O R G).velocity t x = R⁻¹⁻¹ • O (G.velocity t (R⁻¹ • O.symm x)) := by
      rw [fit, Motion.velocity_dilate _ hr.ne', Motion.velocity_conjOrtho, map_smul, inv_inv]
    exact ⟨_, (gi.score.subset ball_subset_closedBall (BasicOn_subset_HarmOn _)).zoom O
      (inv_pos.mpr hr) gi.bound.pos (by pay [hc, large])
      (by pay [hc, hi, large, hr, gi.bound.one_le]) (by rw [inv_inv])
      (mapsTo_HarmOn_rescale O (inv_pos.mpr hr) ((inv_mul_le_iff₀ hr).mpr hrw))
      ((le_inv_mul_iff₀ hr).mpr hw) vel⟩
  · intro t x
    have rad := fit_radius O gi.radial hr t ((fit O R F).symm t x)
    rw [Motion.apply_symm_apply] at rad
    exact rad.trans (by pay [hr, hh, good.high, hH])

end EventAPI

end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
