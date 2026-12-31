module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Play
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Jacobi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorConformal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.FlightCv

-- internal

/-!
# Diagonal design with full marker rank

Main theorem `SimpleTask.soluble`. We solve the abstract optical
design problem (`Third.Transmit.Play`; cf. Kit.3 of the manuscript).
Using physical Jacobi variables lets us shrink **one transverse
axis at a time**, preserving an invariant and simultaneously
controlling the response off the front (for full rank).

The plays designed here are realized in `PlayTaskAPI`; both results
are used in `Planner`.

Guide (namespace `Transmit.Design`):

* `Setup.shear_play`: any pure physical drift with positive duration
  can be approximated by zigzags with linear lenses.
* `Setup.shrink`: use this to shrink the two axes as desired.
* `Setup.full`: such a shrink can be done with full rank. Key is
  `span` (markers placed at variable scales span all readings).
* `Boundary`: endpoint gauges; so the actual task reduces to
  precisely such a shrink.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

-- begin internal

namespace Design
open scoped Entries

open Set Filter Topology
open Play
open scoped Cache

/-! ## Fixed physical setting -/

structure Setup where
  J : ℕ
  jpos : 0 < J
  g : Met
  D : District
  span : ℝ
  ambient : Ambient g
  ok : D.Ok g
  pos : 0 < span
  vacuum {x : X 4} : x ∈ D.region → ric g x = 0

lemma speed_conf (g : Mat 4) (p : X 3) {c : ℝ} (hc : 0 < c) :
    Ray.speed (c • g) 0 p = Ray.speed g 0 p := by
  rw [Ray.speed, Ray.speed, Ray.vel_conf g _ hc, Ray.clock_conf g _ hc, mul_zero, X.tail_smul,
    smul_smul, mul_right_comm, mul_inv_cancel₀ hc.ne', one_mul]

def setup {G : Met} {D : District} {span : ℝ} {J : ℕ} (τ : ℝ)
    (h : Ground G D span) (hj : 0 < J) : Setup where
  J := J
  jpos := hj
  g := physical G τ
  D := D
  span := span
  ambient := by
    have hw : Flowing G := .of_regular h.regular.choose_spec
    have : Ambient G := ⟨Ev.all hw, hw, fun x => .fixed (h.smooth x)⟩
    exact this.phys τ
  ok := { h.district with
    velocity t := by
      have e : District.vel (physical G τ (D.event t)) = District.vel (G (D.event t)) :=
        funext fun _ => speed_conf _ _ (Real.exp_pos _)
      rw [e]
      exact h.district.velocity t }
  pos := h.pos
  vacuum := h.vacuum τ

namespace Setup

variable (C : Setup)

lemma flowing : Flowing C.g := C.ambient.limit

lemma ne {t : ℝ} {z : Pose} (h : Admitted C.D t z) : z.2 ≠ 0 := by
  intro e
  exact C.ok.corridor.ne _ h.1 (e ▸ h.2)

/-- Prescribe affine rate `r` on the two short flights. -/
structure Directions (s r f : ℝ) (p q : X 3) : Prop where
  fraction : f ∈ Ioo (0 : ℝ) 1
  left : Admitted C.D s (C.D.line s, p)
  right : Admitted C.D s (C.D.line s, q)
  tick_left : Ray.tick C.g 0 s (C.D.line s, p) = r
  tick_right : Ray.tick C.g 0 s (C.D.line s, q) = r
  independent (c : ℝ) : q ≠ c • p
  velocity : f • Ray.speed (C.g (C.D.event s)) 0 p +
    (1-f) • Ray.speed (C.g (C.D.event s)) 0 q = deriv C.D.line s

lemma directions (s : ℝ) {r : ℝ} (hr : 0 < r) : ∃ f p q, C.Directions s r f p q := by
  obtain ⟨p, hp, q, hq, hpq, f, hf, h⟩ := C.ok.velocity s
  have he := C.ok.line s
  let g := C.g (C.D.event s)
  have ren (p : X 3) (hp : p ∈ C.D.corridor (C.D.event s)) :
      ∃ a : ℝ, 0 < a ∧ Ray.clock g 0 (a • p) = r := by
    have ha : Admitted C.D s (C.D.line s, p) := ⟨he, hp⟩
    have ht : 0 < Ray.clock g 0 p := (C.flowing.flows s s (C.ne ha)).start.tick_pos
    refine ⟨_, div_pos ht hr, ?_⟩
    rw [Ray.clock_dil_null _ (div_pos ht hr).le]
    field_simp
  obtain ⟨a, ha, hap⟩ := ren p hp
  obtain ⟨b, hb, hbq⟩ := ren q hq
  refine ⟨f, a • p, b • q, hf, ⟨he, C.ok.corridor.smul he hp ha⟩,
    ⟨he, C.ok.corridor.smul he hq hb⟩, hap, hbq, ?_, ?_⟩
  · intro c hc
    rw [smul_smul] at hc
    exact hpq (b⁻¹ * (c*a)) (by rw [← smul_smul, ← hc, inv_smul_smul₀ hb.ne'])
  · rw [Ray.speed_dil_null _ ha, Ray.speed_dil_null _ hb]
    exact h

/-! ## A pair of velocities gives a submersion -/

section velocity

variable {g : Mat 4} (hg : Temporal g) {p q : X 3} (hp : p ≠ 0) (hq : q ≠ 0)
include hg hp

lemma speed_diff : DifferentiableAt ℝ (Ray.speed g 0) p := by
  have h : CAt ⊤ (fun x => (g, (0 : ℝ), x)) p :=
    (CAt.const _).prodMk ((CAt.const _).prodMk contDiffAt_id)
  exact (h.thenPost (Ray.speed_reg hg ((Ray.radicand_zero_pos hg).mpr hp))).diff le_top

lemma semidef (w : X 3) :
    0 ≤ w ⬝ᵥ fderiv ℝ (Ray.speed g 0) p w ∧
    (w ⬝ᵥ fderiv ℝ (Ray.speed g 0) p w = 0 → ∃ a : ℝ, w = a • p) := by
  by_cases h : ∃ a : ℝ, w = a • p
  · refine ⟨?_, fun _ => h⟩
    obtain ⟨_, rfl⟩ := h
    have hr := (Ray.radicand_zero_pos hg).mpr hp
    have e : g.slice.inv.bil p p = Ray.radicand g 0 p := (add_zero _).symm
    rw [map_smul, Ray.fderiv_speed hg hr, e, div_self hr.ne', one_smul, sub_self,
      smul_zero, smul_zero, dotProduct_zero]
  · have h := Ray.speed_pos hg hp (not_exists.mp h)
    exact ⟨h.le, fun e => (h.ne' e).elim⟩

include hq

lemma speed_mix {f : ℝ} (hf : f ∈ Ioo (0 : ℝ) 1) (hi : ∀ c : ℝ, q ≠ c • p) :
    Function.Surjective (fderiv ℝ (fun v =>
      f • Ray.speed g 0 (p+v) + (1-f) • Ray.speed g 0 (q+v)) 0) := by
  have hs {p : X 3} (hp : p ≠ 0) : HasFDerivAt (fun v => Ray.speed g 0 (p+v))
      (fderiv ℝ (Ray.speed g 0) p) 0 := by
    have hs : HasFDerivAt (Ray.speed g 0) (fderiv ℝ (Ray.speed g 0) p) (p+0) := by
      rw [add_zero]; exact (speed_diff hg hp).hasFDerivAt
    exact hs.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) _).const_add p)
  erw [(((hs hp).const_smul f).add ((hs hq).const_smul (1-f))).fderiv]
  apply LinearMap.surjective_of_injective
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro w hw
  change f • (fderiv ℝ (Ray.speed g 0) p w) + (1-f) • (fderiv ℝ (Ray.speed g 0) q w) = 0 at hw
  have eq := congrArg (w ⬝ᵥ ·) hw
  simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at eq
  have hf' := sub_pos.mpr hf.2
  have Hp := semidef hg hp w
  have Hq := semidef hg hq w
  have hm := (add_eq_zero_iff_of_nonneg (mul_nonneg hf.1.le Hp.1)
    (mul_nonneg hf'.le Hq.1)).mp eq
  obtain ⟨a, ha⟩ := Hp.2 ((mul_eq_zero.mp hm.1).resolve_left hf.1.ne')
  obtain ⟨b, hb⟩ := Hq.2 ((mul_eq_zero.mp hm.2).resolve_left hf'.ne')
  by_cases h : b = 0
  · rw [hb, h, zero_smul]
  exact (hi (b⁻¹*a) (by rw [← smul_smul, ← ha, hb, inv_smul_smul₀ h])).elim

end velocity

/-! ## Two short flights -/

abbrev go (s t : ℝ) (z : Pose) := Ray.flow C.g 0 s t z

def hop (s t : ℝ) (z : Pose) : X 3 :=
  (slopeAt (fun w : ℝ × ℝ × Pose => C.go w.1 w.2.1 w.2.2)
    (s, s, z) (0, 1, 0) (t-s)).1

lemma flow_cat {s t : ℝ} {z : Pose} (hz : z.2 ≠ 0) :
    CAt 2 (fun w => C.go w.1 w.2.1 w.2.2) (s, t, z) :=
  (C.ambient.flowMap hz).cat

lemma hop_zero {s : ℝ} {z : Pose} (hz : z.2 ≠ 0) :
    C.hop s s z = Ray.speed (C.g (Ray.event s z)) 0 z.2 := by
  have h : HasDerivAt (fun t : ℝ => (s, t, z)) (0, 1, 0) s :=
    (hasDerivAt_const ..).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..))
  have d := ((C.flow_cat hz).diff (by decide)).hasFDerivAt.comp_hasDerivAt _ h
  have e := C.flowing.flows s s hz
  rw [hop, sub_self, slopeAt_zero, d.unique e.hasDerivAt, Ray.flow_self]
  exact e.start.rhs_fst

lemma hop_delta (s t : ℝ) (z : Pose) :
    (t-s) • C.hop s t z = (C.go s t z).1 - z.1 := by
  simpa [hop, go, Ray.flow_self] using congrArg Prod.fst
    (smul_slopeAt (fun w : ℝ × ℝ × Pose => C.go w.1 w.2.1 w.2.2)
      (s, s, z) (0, 1, 0) (t-s))

lemma hop_cat {s t : ℝ} {z : Pose} (hz : z.2 ≠ 0) :
    CAt 1 (fun w => C.hop w.1 w.2.1 w.2.2) (s, t, z) := by
  unfold hop
  apply ContDiffAt.fst
  refine contDiffAt_slopeAt (by fun_prop) (by fun_prop) (by fun_prop) (C.flow_cat hz) ?_
  simpa using! (C.flow_cat (s := s) (t := t) hz)

def mid (f s t : ℝ) : ℝ := s + f * (t-s)

section shoot

variable (f : ℝ) (p q : X 3)

def start (s : ℝ) (v : X 3) : Pose := (C.D.line s, p + v)

def bounce (s t : ℝ) (v : X 3) : Pose :=
  ((C.go s (mid f s t) (C.start p s v)).1, q + v)

/-- Two-flight spatial displacement, divided by elapsed time. -/
def shoot (s t : ℝ) (v : X 3) : X 3 :=
  f • C.hop s (mid f s t) (C.start p s v) +
    (1-f) • C.hop (mid f s t) t (C.bounce f p q s t v)

lemma shoot_delta (s t : ℝ) (v : X 3) :
    (C.go (mid f s t) t (C.bounce f p q s t v)).1 =
      C.D.line s + (t-s) • C.shoot f p q s t v := by
  rw [shoot, smul_add, smul_smul, smul_smul,
    show (t-s)*f = mid f s t - s by unfold mid; ring,
    show (t-s)*(1-f) = t - mid f s t by unfold mid; ring,
    hop_delta, hop_delta]
  dsimp only [bounce, start]
  abel

variable {p q} {s t : ℝ} {v : X 3}

lemma start_cat :
    CAt 1 (fun w : ℝ × ℝ × X 3 => C.start p w.1 w.2.2) (s, t, v) := by
  have h := C.ok.smooth
  change ContDiffAt ℝ 1 (fun w : ℝ × ℝ × X 3 => (C.D.line w.1, p + w.2.2)) _
  fun_prop

lemma mid_cat : CAt 1 (fun w : ℝ × ℝ × X 3 => mid f w.1 w.2.1) (s, t, v) := by
  unfold CAt mid
  fun_prop

lemma bounce_cat (hp : p+v ≠ 0) :
    CAt 1 (fun w => C.bounce f p q w.1 w.2.1 w.2.2) (s, t, v) := by
  have hs : CAt 1 Prod.fst (s, t, v) := contDiffAt_fst
  have hi : CAt 1 (fun w => (w.1, mid f w.1 w.2.1, C.start p w.1 w.2.2)) (s, t, v) :=
    hs.prodMk ((mid_cat f).prodMk C.start_cat)
  have hz : (C.start p s v).2 ≠ 0 := hp
  exact (hi.thenPost ((C.flow_cat hz).lower (by decide))).fst.prodMk
    (contDiffAt_const.add contDiffAt_snd.snd)

lemma shoot_cat (hp : p+v ≠ 0) (hq : q+v ≠ 0) :
    CAt 1 (fun w => C.shoot f p q w.1 w.2.1 w.2.2) (s, t, v) := by
  have hs : CAt 1 Prod.fst (s, t, v) := contDiffAt_fst
  have hu := mid_cat (s := s) (t := t) (v := v) f
  have hz : (C.start p s v).2 ≠ 0 := hp
  have hw : (C.bounce f p q s t v).2 ≠ 0 := hq
  have hl := CAt.thenPost (hs.prodMk (hu.prodMk (C.start_cat (p := p)))) (C.hop_cat hz)
  have hr := CAt.thenPost (hu.prodMk (contDiffAt_snd.fst.prodMk (C.bounce_cat f (q := q) hp)))
    (C.hop_cat hw)
  exact ((CAt.const f).smul hl).add ((CAt.const (1-f)).smul hr)

lemma shoot_zero (hp : p+v ≠ 0) (hq : q+v ≠ 0) :
    C.shoot f p q s s v =
      f • Ray.speed (C.g (C.D.event s)) 0 (p+v) + (1-f) • Ray.speed (C.g (C.D.event s)) 0 (q+v) := by
  simp only [shoot, mid, bounce, go, start, sub_self, mul_zero, add_zero, Ray.flow_self]
  rw [hop_zero, hop_zero]
  · rfl
  · exact hq
  · exact hp

/-- Use submersion to steer: solve first with given initial displacement
and no spatial momentum perturbations; then hit the residual target
by perturbing both launch momenta. -/
lemma steer (hp : p+v ≠ 0) (hq : q+v ≠ 0) (h : s < t)
    (rank : Function.Surjective (fderiv ℝ (C.shoot f p q s t) v))
    (x y : X 3) :
    ∃ a, steers C.g s (mid f s t) (C.start p s v) x a ∧
         steers C.g (mid f s t) t (C.bounce f p q s t v) a y := by
  let u := mid f s t
  let z := C.start p s v
  let w := C.bounce f p q s t v
  let A := fly C.g s u z
  let B := fly C.g u t w
  let b := (A (x, 0)).1
  obtain ⟨d, hd⟩ := rank ((t-s)⁻¹ • (y - (B (b, 0)).1))
  let c := (A (0, d)).1
  have add (p) : Moves (fun v => p+v) v d (p+v) d := by
    simpa using (Moves.const v d p).add (Moves.id v d)
  have hz : Moves (C.start p s) v d z (0, d) := (Moves.const ..).pair (add p)
  have hw : Moves (C.bounce f p q s t) v d w (c, d) := by
    have hl := hz.trans (.of_diff (C.flowing.flows s u (z := z) hp).differentiableAt)
    exact hl.fst.pair (add q)
  have left := (hw.trans (.of_diff (C.flowing.flows u t (z := w) hq).differentiableAt)).fst
  have hi : CAt 1 (fun x => (s, t, x)) v :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have hs : DifferentiableAt ℝ (C.shoot f p q s t) v :=
    (hi.thenPost (C.shoot_cat f hp hq)).diff le_rfl
  have right := (Moves.const v d (C.D.line s)).add ((Moves.const v d (t-s)).smul (.of_diff hs))
  have e : (B (c, d)).1 = y - (B (b, 0)).1 := by
    have e := left.eq right (Eventually.of_forall (C.shoot_delta f p q s t))
    rw [zero_add, zero_smul, add_zero, hd, smul_inv_smul₀ (sub_pos.mpr h).ne'] at e
    exact e
  refine ⟨b+c, ⟨d, ?_⟩, d, ?_⟩
  · rw [show (x, d) = (x, 0)+(0, d) by simp, map_add]; rfl
  · change (B (b+c, d)).1 = _
    rw [show (b+c, d) = (b, 0)+(c, d) by simp, map_add, Prod.fst_add, e, add_sub_cancel]

end shoot

lemma rank_open {L : X 3 →L[ℝ] X 3} (h : Function.Surjective L) :
    ∀ᶠ A : X 3 →L[ℝ] X 3 in 𝓝 L, Function.Surjective A := by
  have hd : L.det ≠ 0 := (L.toLinearMap.isUnit_det
    ((LinearMap.isUnit_iff_range_eq_top _).mpr (LinearMap.range_eq_top.mpr h))).ne_zero
  filter_upwards [ContinuousLinearMap.continuous_det.continuousAt.eventually_ne hd] with A hA
  exact (A.toLinearMap.equivOfDetNeZero hA).surjective

lemma cv_line_quot {s t : ℋ ℝ} {a : ℝ} (hs : Cv s a) (ht : Cv t a) :
    Cv (slopeAt C.D.line s 1 (t-s)) (deriv C.D.line a) := by
  have h : CAt 0 (fun w : ℝ × ℝ => slopeAt C.D.line w.1 1 (w.2-w.1)) (a, a) :=
    contDiffAt_slopeAt contDiffAt_fst contDiffAt_const (contDiffAt_snd.sub contDiffAt_fst)
      C.ok.smooth.contDiffAt C.ok.smooth.contDiffAt
  simpa [slopeAt_zero] using Cv.post (hs.prodMk_nhds ht) h.continuousAt

/-- Zigzag hitting the exact line via shooting (IFT in the short-time
limit, using positivity of the momentum Hessian off its kernel). -/
lemma shoot_solve {s t : ℋ ℝ} {a : ℝ} (hs : Cv s a) (ht : Cv t a)
    {f r : ℝ} {p q : X 3} (d : C.Directions a r f p q) :
    ∃ v : ℋ (X 3), Cv v 0 ∧
      Ev ((C.go (mid f s t) t (C.bounce f p q s t v)).1 = C.D.line t ∧
        Function.Surjective (fderiv ℝ (C.shoot f p q s t) v)) := by
  have hp : p ≠ 0 := C.ne d.left
  have hq : q ≠ 0 := C.ne d.right
  let g := C.g (C.D.event a)
  have eq : C.shoot f p q a a =ᶠ[𝓝 0]
      fun v => f • Ray.speed g 0 (p+v) + (1-f) • Ray.speed g 0 (q+v) := by
    have h {p : X 3} (hp : p ≠ 0) : ∀ᶠ v in 𝓝 (0 : X 3), p+v ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by simpa)
    filter_upwards [h hp, h hq] with v hv hv' using C.shoot_zero f hv hv'
  have rank : Function.Surjective (fderiv ℝ (C.shoot f p q a a) 0) := by
    rw [eq.fderiv_eq]
    exact speed_mix (C.flowing.temporal _) hp hq d.fraction d.independent
  have hy : Cv (slopeAt C.D.line s 1 (t-s)) (C.shoot f p q a a 0) := by
    rw [eq.self_of_nhds]
    simp only [g, add_zero, d.velocity]
    exact C.cv_line_quot hs ht
  have hi : Reg 1 (fun v => (lay s a, lay t a, v)) (0 : X 3) :=
    (Reg.const (show Close (lay s a) from hs)).pair
      ((Reg.const (show Close (lay t a) from ht)).pair .id)
  have hr : Reg 1 (C.shoot f p q (lay s a) (lay t a)) 0 :=
    hi.smooth (C.shoot_cat f (by simpa) (by simpa))
  obtain ⟨v, hv, he⟩ := hr.solve rank hy
  have hc := (hr.der (m := 0) (by decide)).close (show Close (lay v 0) from hv)
  refine ⟨v, hv, ?_⟩
  evt [he, hc.cv.ev (rank_open rank)] with he hr
  change C.shoot f p q s t v = _ at he
  refine ⟨?_, hr⟩
  rw [shoot_delta, he, smul_slopeAt]
  simp

/-! ## Choosing convergent frames -/

structure Framed (a : ℝ) (z : Pose) (F : Mat 4) : Prop where
  admitted : Admitted C.D a z
  null : NullFrame (C.g (Ray.event a z)) F
  col : F.tp 0 = Ray.velocity C.g 0 a z
  det : 0 < F.det

lemma framed {a : ℝ} {z : Pose} (h : Admitted C.D a z) :
    ∃ F, C.Framed a z F := by
  have hw := (C.flowing.flows a a (C.ne h)).start
  have he : Ray.velocity C.g 0 a z ≠ 0 := fun e => hw.velocity_pos.ne' (congrFun e 0)
  obtain ⟨F, hF⟩ := (C.flowing.temporal (Ray.event a z)).lorentz.exists_nullFrame
    (by simpa using hw.bil_velocity) he
  exact ⟨F, h, hF.1, hF.2.1, hF.2.2⟩

lemma Framed.valid {C : Setup} {a : ℝ} {z : Pose} {F : Mat 4} (h : C.Framed a z F) : Valid F :=
  ⟨h.det.ne', show 0 < F.tp 0 0 by
    rw [h.col]
    exact (C.flowing.flows a a (C.ne h.admitted)).start.velocity_pos⟩

section

variable {s t : ℋ ℝ} {a : ℝ} {z : ℋ Pose} {w : Pose}

lemma event_cv (hs : Cv s a) (hz : Cv z w) : Cv (Ray.event s z) (Ray.event a w) :=
  Cv.post (hs.prodMk_nhds hz) (Ray.event_reg a w).continuousAt

lemma admitted_ev (hs : Cv s a) (hz : Cv z w) (hw : Admitted C.D a w) : Ev (Admitted C.D s z) :=
  ((event_cv hs hz).prodMk_nhds (hz.post continuousAt_snd)) (C.ok.corridor.isOpen.mem_nhds hw)

lemma framed_cv (hs : Cv s a) (hz : Cv z w) {F : Mat 4} (h : C.Framed a w F) :
    ∃ E : ℋ (Mat 4), Cv E F ∧ Ev (C.Framed s z E) := by
  have hw := (C.flowing.flows a a (C.ne h.admitted)).start
  have hv := Cv.post (hs.prodMk_nhds hz) hw.reg_velocity.continuousAt
  have hg := (event_cv hs hz).post (C.ambient.reg _).cat.continuousAt
  obtain ⟨B, hB, hr, hl⟩ := h.null.local_family
  have e : F.col 0 = _ := h.col
  rw [e] at hB hr hl
  let E : ℋ (Mat 4) := B (C.g (Ray.event s z)) (Ray.velocity C.g 0 s z)
  have hc : Cv E F := by rw [← hB]; exact Cv.post (hg.prodMk_nhds hv) hr.continuousAt
  refine ⟨E, hc, ?_⟩
  evt [C.admitted_ev hs hz h.admitted, Cv.ev (hg.prodMk_nhds hv) hl,
    (hc.post Mat.continuous_det.continuousAt).ev (lt_mem_nhds h.det)] with ha hl hd
  obtain ⟨hn, hc⟩ := hl (C.flowing.temporal _).lorentz.symm
    (by simpa using (C.flowing.flows s s (C.ne ha)).start.bil_velocity)
  exact ⟨ha, hn, hc, hd⟩

lemma between {u : ℋ ℝ} (hs : Cv s a) (ht : Cv t a) (hu : Ev (u ∈ Icc s t)) : Cv u a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hs ht
    (hu.mono fun h => h.1) (hu.mono fun h => h.2)

lemma short_flight (hs : Cv s a) (ht : Cv t a) (hst : Ev (s ≤ t)) (hz : Cv z w)
    (hw : Admitted C.D a w) {E : ℋ (Mat 4)} (he : Ev (C.Framed s z E)) :
    Ev (Flight C.g C.D C.span s t z E) := by
  have hp : Ev (∀ u ∈ Icc s t, Admitted C.D u (C.go s u z)) := by
    refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
    have hc := between hs ht hu
    have hd := Cv.post (hs.prodMk_nhds (hc.prodMk_nhds hz))
      (C.flow_cat (C.ne hw)).continuousAt
    simp only [go, Ray.flow_self] at hd
    exact C.admitted_ev hc hd hw
  evt [hp, hst, he, Cv.ev (ht.sub hs) (gt_mem_nhds (show a-a < C.span by simpa using C.pos))]
    with hp hst he h
  exact ⟨he.admitted, hst, h, he.null, he.det, he.col, hp⟩

end

end Setup

/-! ## Shears and kicks -/

def screen : Mat 3 := nullMink.slice
def trace (K : Mat 3) : ℝ := K 0 0 + K 1 1

def run : Op :=
  (screen.clm.comp (.snd ..)).prod 0

def shear (t : ℝ) : Op := 1 + t • run

lemma shear_apply (t : ℝ) (v : Pose) : shear t v = (v.1 + t • screen.mv v.2, v.2) := by
  refine Prod.ext rfl ?_
  change v.2 + t • (0 : X 3) = v.2
  simp

lemma shear_mul (t s : ℝ) : shear t * shear s = shear (s+t) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, shear_apply, shear_apply, shear_apply, add_smul]
  simp [add_assoc]

lemma shear₀ : shear 0 = 1 := by simp [shear]

lemma shear_cont : Continuous shear := continuous_const.add (continuous_id.smul continuous_const)

def pulse (K : Mat 3) : Op :=
  ContinuousLinearMap.prod 0 (K.clm.comp (.fst ..))

def kick (K : Mat 3) : Op := 1 + pulse K

lemma kick_apply (K : Mat 3) (v : Pose) : kick K v = (v.1, v.2 + K.mv v.1) :=
  Prod.ext (show v.1 + _ = v.1 from add_zero _) rfl

lemma pulse_smul (K : Mat 3) (c : ℝ) : pulse (c • K) = c • pulse K :=
  ContinuousLinearMap.ext fun _ =>
    Prod.ext (show 0 = c • (0 : X 3) from (smul_zero c).symm) (Mat.smul_mv ..)

/-! ## Tidal and short-time estimates -/

namespace Setup

variable (C : Setup)

lemma drift_zero {F : Mat 4} (hv : Valid F) (a : ℝ) (z : Pose) :
    drift C.g a a z F = 1 := by
  have h : Ray.flow C.g 0 a a = id := funext fun _ => Ray.flow_self
  rw [drift, Ray.transport_self, Mat.one_mm, fly, h, fderiv_id]
  exact ContinuousLinearMap.ext fun v => Ray.jcoord_unjcoord hv.jbase v

lemma drift_cat {F : Mat 4} {a : ℝ} {z : Pose} (h : C.Framed a z F) :
    CAt 1 (fun w => drift C.g w.1 w.2.1 w.2.2.1 w.2.2.2) (a, a, z, F) := by
  have hi : Reg 1 (fun w => w) (a, a, z, F) := .id
  have hn := C.ne h.admitted
  have hi₁ := C.ambient.fromJac hi.fst hi.snd.snd.fst hi.snd.snd.snd hn h.valid
  have hi₂ := C.ambient.fly hi.fst hi.snd.fst hi.snd.snd.fst hn
  have hl := C.ambient.flow hi.fst hi.snd.fst hi.snd.snd.fst hn
  have ht := C.ambient.transport hi.fst hi.snd.fst hi.snd.snd.fst hn
  have hi₃ := C.ambient.toJac hi.snd.fst hl (ht.mm hi.snd.snd.snd)
    (by simpa [tip, Ray.flow_self]) (by simpa [tip, Ray.transport_self, Mat.one_mm] using h.valid)
  exact (hi₃.op_comp (hi₂.op_comp hi₁)).cat

def tide (a : ℝ) (z : Pose) (F : Mat 4) := Ray.tidal C.g (Ray.event a z) F

lemma tide_ok {a : ℝ} {z : Pose} {F : Mat 4} (h : C.Framed a z F) :
    (C.tide a z F).Symm ∧ trace (C.tide a z F) = 0 := by
  have hg := (C.flowing.good (Ray.event a z)).metricAt
  refine ⟨Ray.tidal_symm hg F, ?_⟩
  have ht := Ray.tidal_trace hg h.det.ne'
  rw [show _ = nullMink from h.null, nullMink_inv, C.vacuum h.admitted.1,
    Mat.zero_bil, neg_zero] at ht
  suffices ∀ K : Mat 3, trace K = (screen.mm K).tr by rw [this]; exact ht
  intro K
  entries (defs := [trace, screen, nullMink, Mat.slice])

lemma drift_D {F : Mat 4} {a : ℝ} {z : Pose} (h : C.Framed a z F) :
    fderiv ℝ (fun w => drift C.g w.1 w.2.1 w.2.2.1 w.2.2.2) (a, a, z, F) (0, 1, 0, 0) =
      Ray.tick C.g 0 a z • (run + pulse (C.tide a z F)) := by
  have hi : HasDerivAt (fun t => (a, t, z, F)) (0, 1, 0, 0) a :=
    (hasDerivAt_const ..).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..))
  have hd := (C.drift_cat h).diff1.hasFDerivAt.comp_hasDerivAt _ hi
  refine ContinuousLinearMap.ext fun v => ?_
  have left := (ContinuousLinearMap.apply ℝ Pose v).hasFDerivAt.comp_hasDerivAt _ hd
  have right : HasDerivAt (fun t => drift C.g a t z F v)
      (Ray.tick C.g 0 a (Ray.flow C.g 0 a a z) •
        Ray.jrhs C.g (Ray.event a (Ray.flow C.g 0 a a z))
        ((Ray.transport C.g 0 a a z).mm F) (drift C.g a a z F v)) a :=
    Ray.Flows.jcoord_deriv (m := 0) (C.flowing.flows a a (C.ne h.admitted)) h.det.ne' h.col
      (fromJac C.g a z F v)
  rw [Ray.flow_self, Ray.transport_self, Mat.one_mm, C.drift_zero h.valid,
    Ray.jrhs, show _ = nullMink from h.null, nullMink_inv] at right
  refine Eq.trans (left.unique right) ?_
  simp [run, pulse, screen, tide]

lemma drift_cv {s t : ℋ ℝ} {z : ℋ Pose} {E : ℋ (Mat 4)} {a : ℝ} {w : Pose} {F : Mat 4}
    (h : C.Framed a w F) (hs : Cv s a) (ht : Cv t a) (hz : Cv z w) (he : Cv E F) :
    Cv (drift C.g s t z E) 1 :=
  C.drift_zero h.valid a w ▸ Cv.post (hs.prodMk_nhds (ht.prodMk_nhds (hz.prodMk_nhds he)))
    (C.drift_cat h).continuousAt

lemma drift_slope {s t : ℋ ℝ} {z : ℋ Pose} {E : ℋ (Mat 4)} {a : ℝ} {w : Pose} {F : Mat 4}
    (h : C.Framed a w F) (hs : Cv s a) (ht : Cv t a) (hz : Cv z w) (he : Cv E F)
    (hv : Ev (C.Framed s z E)) :
    ∃ B : ℋ Op, Cv B (Ray.tick C.g 0 a w • (run + pulse (C.tide a w F))) ∧
      Ev ((t-s) • B = drift C.g s t z E - 1) := by
  let f := fun q : ℝ × ℝ × Pose × Mat 4 => drift C.g q.1 q.2.1 q.2.2.1 q.2.2.2
  let d : ℝ × ℝ × Pose × Mat 4 := (0, 1, 0, 0)
  refine ⟨slopeAt f (s, s, z, E) d (t-s), ?_, ?_⟩
  · have hr : CAt 0 (fun x => slopeAt f x.1 d x.2) ((a, a, w, F), 0) := by
      refine contDiffAt_slopeAt contDiffAt_fst contDiffAt_const contDiffAt_snd (C.drift_cat h) ?_
      simpa using! C.drift_cat h
    have hd : Cv (t-s) 0 := by simpa using ht.sub hs
    simpa [slopeAt_zero, d, f, C.drift_D h] using Cv.post ((hs.prodMk_nhds
      (hs.prodMk_nhds (hz.prodMk_nhds he))).prodMk_nhds hd) hr.continuousAt
  · evt [hv]
    rw [smul_slopeAt]
    simp [d, f, C.drift_zero hv.valid]

end Setup

/-! ## Linear lenses -/

lemma lensForce_cat (α : ℝ) (j : ℕ) (x : ℂ × X 3) :
    CAt ⊤ (fun p => lensForce α j p.1 p.2) x := by
  unfold lensForce coordinate
  refine CAt.pi_iff.mpr fun i => ?_
  have hi (k : Fin 3) : CAt ⊤ (fun p : ℂ × X 3 => (p.2 k : ℂ)) x :=
    CAt.clm (CAt.pi_iff.mp contDiffAt_snd k) Complex.ofRealCLM
  have hc := ((hi 0).add ((CAt.const Complex.I).mul (hi 1))).add
    ((CAt.const (α : ℂ)).mul (hi 2))
  exact CAt.clm ((contDiffAt_fst.mul (hc.pow _)).mul contDiffAt_const) Complex.reCLM

namespace Setup

variable (C : Setup)

def Force (x : X 4) (f : X 3 → X 3) : Prop :=
  Play (J := C.J) C.g C.D C.span x x (fun _ w => (w.1, w.2 + f w.1)) (fun _ w => w.1 ≠ 0) Eq

lemma lens {x : X 4} (hx : x ∈ C.D.region) (α : ℝ) (c : ℂ) :
    C.Force x (lensForce α 1 c) :=
  Play.lens hx α le_rfl C.jpos (fun _ => CAt.const c)

lemma lens_add {x : X 4} (hx : x ∈ C.D.region) (α : ℝ) (c : ℂ) {g : X 3 → X 3}
    (hg : C.Force x g) : C.Force x (lensForce α 1 c + g) := by
  let f := lensForce α 1 c
  have hd : DifferentiableAt ℝ (fun v : Pose => v.2 + f v.1) 0 := by
    have hi : CAt ⊤ (fun v : Pose => (c, v.1)) 0 := contDiffAt_const.prodMk contDiffAt_fst
    exact differentiableAt_snd.add ((hi.thenPost (lensForce_cat α 1 _)).diff le_top)
  have eq : (fun _ : Tests C.J => fun w : Pose => (w.1, w.2 + (f+g) w.1)) =
      fun _ w => (w.1, w.2 + f w.1 + g w.1) := by simp [add_assoc]
  unfold Force; rw [eq]
  refine Play.restrict (Play.thenPlay (C.lens hx α c) hg) (fun _ w hw => ⟨hw, ?_⟩)
    (fun u _ h => ⟨u, rfl, h⟩)
  rw [((hasFDerivAt_fst ..).prodMk hd.hasFDerivAt).fderiv]
  exact hw

lemma force_span (K : Mat 3) (hs : K.Symm) (ht : trace K = 0) :
    ∃ a b c : ℂ, K.mv = lensForce 0 1 a + (lensForce 1 1 b + lensForce (-1) 1 c) := by
  refine ⟨⟨K 0 0 - K 2 2, -K 0 1⟩, ⟨(K 2 2 + K 0 2)/2, -K 1 2/2⟩,
    ⟨(K 2 2 - K 0 2)/2, K 1 2/2⟩, ?_⟩
  have he : K 1 1 = -K 0 0 := by unfold trace at ht; linarith
  ext v i
  fin_cases i <;>
    simp [lensForce, line, coordinate, Mat.mv_apply, Fin.sum_univ_succ,
      he, hs 1 0, hs 2 0, hs 2 1] <;> ring

lemma play_kick {x : X 4} (hx : x ∈ C.D.region) (K : Mat 3) (hs : K.Symm) (ht : trace K = 0) :
    Play (J := C.J) C.g C.D C.span x x (fun _ w => kick K w) (fun _ w => w.1 ≠ 0) Eq := by
  simp only [kick_apply]
  change C.Force x K.mv
  obtain ⟨a, b, c, h⟩ := force_span K hs ht
  rw [h]
  exact C.lens_add hx _ _ (C.lens_add hx _ _ (C.lens hx _ _))

end Setup

/-! ## Approximating pure shears

Analyze linear responses in the additional time-dependent gauge moving by
the desired shear. The error measure `size` is submultiplicative, yielding
control over arbitrarily many pieces.
-/

lemma cv {α : Type*} [TopologicalSpace α] (x : α) : Cv x x := cv_const

def moving (r s t : ℝ) (M : Op) : Op :=
  shear (-(r*t)) * M * shear (r*s)

lemma moving_comp (r s t u : ℝ) (M N : Op) :
    moving r s u (N * M) = moving r t u N * moving r s t M := by
  simp only [moving, mul_assoc]
  rw [← mul_assoc (shear (r*t)), shear_mul, neg_add_cancel, shear₀, one_mul]

lemma moving_back (r s t : ℝ) (M : Op) :
    shear (r*t) * moving r s t M * shear (-(r*s)) = M := by
  unfold moving
  rw [← mul_assoc, ← mul_assoc, shear_mul, neg_add_cancel, shear₀, one_mul,
    mul_assoc, shear_mul, neg_add_cancel, shear₀, mul_one]

lemma moving_shear (r s t : ℝ) :
    moving r s t (shear (r*(t-s))) = 1 := by
  rw [moving, shear_mul, shear_mul]
  convert shear₀ using 2
  ring

def size (M : Op) : ℝ := 1 + ‖M-1‖

lemma size_mul (M N : Op) : size (M*N) ≤ size M * size N := by
  have e : M*N - 1 = (M-1)+(N-1)+(M-1)*(N-1) := by rw [sub_mul, mul_sub, mul_one, one_mul]; abel
  have hm := (norm_add_le _ _).trans
    (add_le_add (norm_add_le (M-1) (N-1)) (norm_mul_le (M-1) (N-1)))
  unfold size; rw [e]
  linarith

def safe (ε r s t : ℝ) (w : Pose) : Prop :=
  ∀ u ∈ Icc s t, ∀ M : Op,
    size (moving r s u M) ≤ Real.exp (ε*(u-s) + ε) → (M w).1 ≠ 0

namespace Setup

variable (C : Setup)

def Reach (ε r s t : ℝ) (x y : X 4) (R : X 3 → X 3 → Prop) : Prop :=
  ∃ M : Op, size (moving r s t M) ≤ Real.exp (ε*(t-s)) ∧
    Play (J := C.J) C.g C.D C.span x y (fun _ w => M w) (fun _ => safe ε r s t) R

lemma Reach.trans {C : Setup} {ε r s t u : ℝ} {x y z : X 4} {R S T : X 3 → X 3 → Prop}
    (h : C.Reach ε r s t x y R) (h' : C.Reach ε r t u y z S)
    (hst : s ≤ t) (htu : t ≤ u)
    (hc : ∀ a b, T a b → ∃ c, R a c ∧ S c b) :
    C.Reach ε r s u x z T := by
  obtain ⟨M, hM, p⟩ := h
  obtain ⟨N, hN, q⟩ := h'
  have next {v : ℝ} {L : Op} {b : ℝ}
      (hL : size (moving r t v L) ≤ Real.exp b) :
      size (moving r s v (L*M)) ≤ Real.exp (b + ε*(t-s)) := by
    rw [moving_comp r s t, Real.exp_add]
    exact (size_mul ..).trans (mul_le_mul hL hM (by unfold size; positivity) (by positivity))
  refine ⟨N*M, ?_, Play.restrict (p.thenPlay q) ?_ hc⟩
  · exact (next hN).trans (Real.exp_le_exp.mpr (le_of_eq (by ring)))
  · intro _ w hw
    refine ⟨fun _ hv => hw _ ⟨hv.1, hv.2.trans htu⟩, ?_⟩
    rw [M.hasFDerivAt.fderiv]
    exact fun v hv L hL => hw v ⟨hst.trans hv.1, hv.2⟩ (L*M)
      ((next hL).trans (Real.exp_le_exp.mpr (le_of_eq (by ring))))

lemma reach_flight {ε r s t : ℝ} {z : Pose} {E : Mat 4} (h : Flight C.g C.D C.span s t z E)
    {K : Mat 3} (hs : K.Symm) (ht : trace K = 0)
    (hM : size (moving r s t (kick K * drift C.g s t z E)) ≤ Real.exp (ε*(t-s)))
    (hp : ∀ u ∈ Icc s t,
      size (moving r s u (drift C.g s u z E)) ≤ Real.exp (ε*(u-s) + ε)) :
    C.Reach ε r s t (Ray.event s z) (Ray.event t (C.go s t z)) (steers C.g s t z) := by
  have hh : t ∈ Icc s t := ⟨h.ordered, le_rfl⟩
  refine ⟨_, hM, ?_⟩
  have p := (Play.flight h).thenPlay (C.play_kick (h.path t hh).1 K hs ht)
  refine Play.restrict p ?_ (fun _ _ h => ⟨_, h, rfl⟩)
  intro _ w hw
  refine ⟨fun u hu => hw _ hu _ (hp u hu), ?_⟩
  rw [(drift C.g s t z E).hasFDerivAt.fderiv]
  exact hw _ hh _ (hp _ hh)

/-- In the moving frame (transfer `M ↦ Q M P`), the corrected short
flight has zero limiting linear term. Here `N` is the raw transfer,
`U` the pure-shear generator, `V` the tidal one. -/
lemma corrected {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    {δ : ℋ ℝ} {N B P Q : ℋ R} {ε r : ℝ} {p q U V : R} (hε : 0 < ε)
    (hN : Cv N 1) (hP : Cv P p) (hQ : Cv Q q)
    (hB : Cv B (r • (U + V))) (h : Ev (δ • B = N - 1))
    (hi : Ev (Q * (1 + (r * δ) • U) * P = 1)) (hδ : Ev (0 ≤ δ)) :
    Ev (1 + ‖Q * ((1 + (-(r * δ)) • V) * N) * P - 1‖ ≤ Real.exp (ε * δ)) := by
  have he : Cv (Q * (B - r • (U + V * N)) * P) 0 := by
    simpa using (hQ.mul (hB.sub ((cv r).smul ((cv U).add ((cv V).mul hN))))).mul hP
  evt [h, hi, hδ, Cv.ev he.norm (gt_mem_nhds (show ‖(0 : R)‖ < ε by simpa))] with h hi hδ hn
  have e : (1 + (-(r * δ)) • V) * N - (1 + (r * δ) • U) =
      δ • (B - r • (U + V * N)) := by
    rw [add_mul, one_mul, smul_mul_assoc, neg_smul, smul_sub, h, smul_smul, smul_add, mul_comm r]
    abel
  apply le_trans _ (Real.add_one_le_exp _)
  rw [add_comm]
  refine add_le_add_left ?_ _
  conv_lhs => arg 1; rhs; rw [← hi]
  rw [← sub_mul, ← mul_sub, e, mul_smul_comm, smul_mul_assoc, norm_smul,
    Real.norm_of_nonneg hδ, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hn.le hδ

lemma cv_moving {s t : ℋ ℝ} {M : ℋ Op} {s₀ t₀ : ℝ} {M₀ : Op}
    (r : ℝ) (hs : Cv s s₀) (ht : Cv t t₀) (hm : Cv M M₀) :
    Cv (moving r s t M) (moving r s₀ t₀ M₀) :=
  ((Cv.post (ht.const_mul r).neg shear_cont.continuousAt).mul hm).mul
    (Cv.post (hs.const_mul r) shear_cont.continuousAt)

lemma reach_flight_ev {a ε r : ℝ} (hε : 0 < ε) {s t : ℋ ℝ} (hs : Cv s a) (ht : Cv t a)
    (hst : Ev (s ≤ t)) {z : ℋ Pose} {w : Pose} (hz : Cv z w) (hw : Admitted C.D a w)
    (hr : Ray.tick C.g 0 a w = r) :
    Ev (C.Reach ε r s t (Ray.event s z) (Ray.event t (C.go s t z)) (steers C.g s t z)) := by
  obtain ⟨F, h⟩ := C.framed hw
  obtain ⟨E, he, hf⟩ := C.framed_cv hs hz h
  obtain ⟨B, hB, heq⟩ := C.drift_slope h hs ht hz he hf
  rw [hr] at hB
  let K := C.tide a w F
  obtain ⟨hk₁, hk₂⟩ := C.tide_ok h
  have hc := corrected hε (C.drift_cv h hs ht hz he)
    (Cv.post (hs.const_mul r) shear_cont.continuousAt)
    (Cv.post (ht.const_mul r).neg shear_cont.continuousAt)
    hB heq (.all (moving_shear ..)) (hst.mono fun h => sub_nonneg.mpr h)
  -- Looser bound suffices along the flight, for safety.
  have hp : Ev (∀ u ∈ Icc s t,
      size (moving r s u (drift C.g s u z E)) ≤ Real.exp (ε*(u-s) + ε)) := by
    refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
    have cu := between hs ht hu
    have h₀ := cv_moving r hs cu (C.drift_cv h hs cu hz he)
    have cl : Cv (size (moving r s u (drift C.g s u z E))) 1 := by
      simpa [size, moving, shear_mul, shear₀] using ((cv 1).add (h₀.sub (cv 1)).norm)
    evt [hu, cl.ev (gt_mem_nhds (Real.one_lt_exp_iff.mpr hε))] with hu hx
    exact hx.le.trans (Real.exp_le_exp.mpr
      (le_add_of_nonneg_left (mul_nonneg hε.le (sub_nonneg.mpr hu.1))))
  evt [C.short_flight hs ht hst hz hw hf, hp, hc] with h hp hc
  refine C.reach_flight h (K := (-(r * (t-s))) • K) (hk₁.smul _) ?_ ?_ hp
  · change _ * K 0 0 + _ * K 1 1 = 0
    rw [← mul_add, show K 0 0 + K 1 1 = 0 from hk₂, mul_zero]
  · rw [kick, pulse_smul]
    exact hc

/-! ## Chaining over an arbitrary interval -/

def Done (ε r s t : ℝ) : Prop :=
  s < t → C.Reach ε r s t (C.D.event s) (C.D.event t) (fun _ _ => True)

lemma close_done {ε r a : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {s t : ℋ ℝ} (hs : Cv s a) (ht : Cv t a) :
    Ev (C.Done ε r s t) := by
  refine Ev.imp_iff.mpr fun hst => ?_
  obtain ⟨f, p, q, d⟩ := C.directions a hr
  obtain ⟨v, hv, h⟩ := C.shoot_solve hs ht d
  have hm : Ev (mid f s t ∈ Icc s t) := by
    evt [hst]
    have hp := sub_pos.mpr hst
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg d.fraction.1.le hp.le)
    · unfold mid
      linarith only [mul_nonneg (sub_nonneg.mpr d.fraction.2.le) hp.le]
  have cm := between hs ht hm
  have cp : Cv (C.start p s v) (C.D.line a, p) := by
    simpa [start] using Cv.post (hs.prodMk_nhds (ht.prodMk_nhds hv))
      (C.start_cat (p := p)).continuousAt
  have hp : p ≠ 0 := C.ne d.left
  have cq : Cv (C.bounce f p q s t v) (C.D.line a, q) := by
    simpa [bounce, mid, go, start, Ray.flow_self] using Cv.post (hs.prodMk_nhds (ht.prodMk_nhds hv))
      (C.bounce_cat f (p := p) (q := q) (by simpa)).continuousAt
  have hl := C.reach_flight_ev hε hs cm (hm.mono fun h => h.1) cp d.left d.tick_left
  have hr := C.reach_flight_ev hε cm ht (hm.mono fun h => h.2) cq d.right d.tick_right
  evt [hl, hr, hm, h, hst, C.admitted_ev hs cp d.left, C.admitted_ev cm cq d.right]
    with hl hr hm h hst hp hq
  have e : Ray.event t (C.go (mid f s t) t (C.bounce f p q s t v)) = C.D.event t :=
    congrArg (X.cons t) h.1
  rw [e] at hr
  exact hl.trans hr hm.1 hm.2 fun x y _ => C.steer f (C.ne hp) (C.ne hq) hst h.2 x y

lemma Done.trans {C : Setup} {ε r s t u : ℝ} (h : C.Done ε r s t) (g : C.Done ε r t u)
    (hst : s ≤ t) (htu : t ≤ u) : C.Done ε r s u := by
  rcases hst.eq_or_lt with rfl | hl
  · exact g
  rcases htu.eq_or_lt with rfl | hr
  · exact h
  exact fun _ => (h hl).trans (g hr) hl.le hr.le fun _ _ _ => ⟨0, trivial, trivial⟩

/-- Go as far as possible; we reach that supremum (one last short
step), so must be done (or we could take another step). -/
lemma done {ε r s t : ℝ} (hε : 0 < ε) (hr : 0 < r) (hst : s ≤ t) :
    C.Done ε r s t := by
  let A := {u | u ∈ Icc s t ∧ C.Done ε r s u}
  have hn : s ∈ A := ⟨⟨le_rfl, hst⟩, fun h => (lt_irrefl _ h).elim⟩
  have hb : t ∈ upperBounds A := fun _ h => h.1.2
  let b := sSup A
  have hu : IsLUB A b := isLUB_csSup ⟨_, hn⟩ ⟨_, hb⟩
  have h : C.Done ε r s b := by
    have hl : ∀ᶠ u in 𝓝 b, C.Done ε r u b :=
      eventually_of_follows fun _ h => C.close_done hε hr h cv_const
    obtain ⟨u, hm, hl⟩ := ((hu.frequently_mem ⟨_, hn⟩).and_eventually
      (hl.filter_mono nhdsWithin_le_nhds)).exists
    exact hm.2.trans hl hm.1.1 (hu.1 hm)
  rcases (hu.2 hb).eq_or_lt with e | e
  · exact e ▸ h
  exfalso
  have hl : ∀ᶠ u in 𝓝 b, C.Done ε r b u :=
    eventually_of_follows fun _ h => C.close_done hε hr cv_const h
  obtain ⟨u, hm, hl⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT e)).and
    (hl.filter_mono nhdsWithin_le_nhds)).exists
  exact hm.1.not_ge (hu.1 ⟨⟨(hu.1 hn).trans hm.1.le, hm.2⟩, h.trans hl (hu.1 hn) hm.1.le⟩)

lemma moving_cv {r s b : ℝ} {u h : ℋ ℝ} {M : ℋ Op} (cu : Cv u b) (ch : Cv h 0)
    (hm : Ev (size (moving r s u M) ≤ Real.exp h)) :
    Cv M (shear (r*(b-s))) := by
  have hc : Cv (moving r s u M) 1 := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (show Cv (Real.exp h - 1) 0 by simpa using ch.rexp.sub (cv 1)))
    exact hm.mono fun h => le_sub_iff_add_le'.mpr h
  have cu' := Cv.post ((cv r).mul cu) shear_cont.continuousAt
  have ce := (cu'.mul hc).mul (cv (shear (-(r*s))))
  rw [show r*(b-s) = -(r*s) + r*b by ring]
  simpa [moving_back, shear_mul] using ce

lemma safe_ev {r s t : ℝ} {ε : ℋ ℝ} {w : ℋ Pose} {w₀ : Pose}
    (cε : Cv ε 0) (cw : Cv w w₀)
    (hn : ∀ u ∈ Icc s t, (shear (r*(u-s)) w₀).1 ≠ 0) : Ev (safe ε r s t w) := by
  refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => Ev.forall_iff.mpr fun M =>
    Ev.imp_iff.mpr fun hm => ?_
  obtain ⟨b, hb, cu⟩ := exists_cv_mem isCompact_Icc hu
  have h := moving_cv cu (by simpa using (cε.mul (cu.sub (cv s))).add cε) hm
  exact Cv.ev (Cv.post (h.clm_apply cw) continuousAt_fst) (compl_singleton_mem_nhds (hn b hb))

/-- Drift certificate: full steering with response converging to any
positive physical shear, safe on variations that are safe for the shear. -/
lemma shear_play {s t d : ℝ} (hst : s < t) (hd : 0 < d) :
    ∃ (M : ℋ Op) (P : ℋ (Pose → Prop)), Cv M (shear d) ∧
      Ev (Play (J := C.J) C.g C.D C.span (C.D.event s) (C.D.event t)
        (fun _ w => M w) (fun _ => P) (fun _ _ => True)) ∧
      ∀ {w : ℋ Pose} {v : Pose}, Cv w v →
        (∀ r ∈ Icc 0 d, (shear r v).1 ≠ 0) → Ev (P w) := by
  let r := d / (t-s)
  have hr : 0 < r := div_pos hd (sub_pos.mpr hst)
  have he : r*(t-s) = d := div_mul_cancel₀ _ (sub_pos.mpr hst).ne'
  obtain ⟨ε, cε, hε⟩ : ∃ ε : ℋ ℝ, Cv ε 0 ∧ Ev (0 < ε) :=
    exists_follows (frequently_gt_nhds _)
  obtain ⟨M, hM⟩ := Ev.exists_iff.mp (hε.mono fun he => C.done he hr hst.le hst)
  refine ⟨M, safe ε r s t, ?_, hM.mono And.right, fun cw hn => safe_ev cε cw ?_⟩
  · rw [← he]
    exact moving_cv cv_const (by simpa using cε.mul (cv (t-s))) (hM.mono And.left)
  · intro u hu
    apply hn
    exact ⟨mul_nonneg hr.le (sub_nonneg.mpr hu.1),
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 s) hr.le).trans he.le⟩

end Setup

/-! ## Available responses -/

namespace Setup

def can (s t : ℝ) (x y : X 3) : Prop := s = t → x = y

variable (C : Setup)

/-- Nominal response made available from actual plays in the limit.
The two gauge maps `P` and `Q` mark the front by their action on the
horizontal. Actual plays are in physical coordinates. -/
structure Available (s t : ℝ) (P Q : Op) (f : Response C.J) : Prop where
  smooth (x) : CAt ⊤ (Function.uncurry f) x
  front (y : X 3) : f 0 (horizontal y) = horizontal y
  reach : ∃ (F : 𝕊 (Response C.J)) (safe : ℋ (Tests C.J → Pose → Prop)),
    Ev (Play C.g C.D C.span (C.D.event s) (C.D.event t) (row F) safe (can s t)) ∧
    (∀ x, Reg ⊤ (Function.uncurry F) x) ∧
    (∀ a w, tip F a (P w) = Q (f a w)) ∧
    (∀ {a : ℋ (Tests C.J)} {v : ℋ Pose} {y : X 3},
      Cv a 0 → Cv v (P (horizontal y)) → y ≠ 0 → Ev (safe a v))

variable {C} {s t u : ℝ} {P Q R : Op} {f g : Response C.J}

lemma Available.congr (h : C.Available s t P Q f) (e : ∀ a w, f a w = g a w) :
    C.Available s t P Q g := (show f = g from funext fun _ => funext fun _ => e _ _) ▸ h

lemma Available.trans (h : C.Available s t P Q f) (h' : C.Available t u Q R g) :
    C.Available s u P R (fun a w => g a (f a w)) where
  smooth x :=
    CAt.thenPost (contDiffAt_fst.prodMk (h.smooth x)) (h'.smooth _)
  front y := by rw [h.front, h'.front]
  reach := by
    obtain ⟨F, U, p, r, e, k⟩ := h.reach
    obtain ⟨G, V, p', r', e', k'⟩ := h'.reach
    refine ⟨fun a w => G a (F a w),
      fun a w => U a w ∧ V a (fderiv ℝ (row F a) 0 w), ?_, ?_, ?_, ?_⟩
    · evt [p, p']
      refine Play.restrict (p.thenPlay p') (fun _ _ => id) ?_
      intro x y hc
      by_cases ht : s = t
      · exact ⟨x, fun _ => rfl, fun he => hc (ht.trans he)⟩
      · exact ⟨y, fun he => (ht he).elim, fun _ => rfl⟩
    · exact fun x => (Reg.id.fst.pair (r x)).chain (r' _)
    · intro a w
      change tip G a (tip F a (P w)) = _
      rw [e, e']
    · intro a v y ha hv hy
      refine (k ha hv hy).and (k' ha ?_ hy)
      -- Derivatives transmit input sheet variations, just by differentiating `front`.
      have hi : Close (lay a 0, (0 : Pose)) :=
        (show Close (lay a 0) from ha).pair (.fixed _)
      have hd : Cv (fderiv ℝ (row F a) 0) (fderiv ℝ (tip F 0) 0) :=
        (((r _).slice (m := 0) le_top).close hi).cv
      let L := P.comp horizontal
      let M := Q.comp horizontal
      have hr : DifferentiableAt ℝ (tip F 0) (L 0) :=
        (CAt.thenPost ((CAt.const 0).prodMk contDiffAt_id) (r _).cat).diff le_top
      have de := hr.hasFDerivAt.comp 0 L.hasFDerivAt
      have he : tip F 0 ∘ L = (M : X 3 → Pose) := funext fun x =>
        (e ..).trans (congrArg Q (h.front x))
      rw [he, map_zero] at de
      have he : fderiv ℝ (tip F 0) 0 (P (horizontal y)) = Q (horizontal y) :=
        DFunLike.congr_fun (de.unique M.hasFDerivAt) y
      exact he ▸ hd.clm_apply hv

lemma fixed {F : Response C.J}
    (play : Play C.g C.D C.span (C.D.event s) (C.D.event s) F (fun _ w => w.1 ≠ 0) Eq)
    (cat : ∀ x, CAt ⊤ (Function.uncurry F) x)
    (clear : ∀ y : X 3, y ≠ 0 → (P (horizontal y)).1 ≠ 0)
    (smooth : ∀ x, CAt ⊤ (Function.uncurry f) x)
    (front : ∀ y : X 3, f 0 (horizontal y) = horizontal y)
    (e : ∀ a w, F a (P w) = Q (f a w)) :
    C.Available s s P Q f where
  smooth := smooth
  front := front
  reach := ⟨F, fun _ w => w.1 ≠ 0, Ev.all (play.restrict (fun _ _ => id)
    (fun _ _ h => h rfl)), fun x => .fixed (cat x), e, fun _ hv hy =>
      (hv.post continuousAt_fst).ev (compl_singleton_mem_nhds (clear _ hy))⟩

lemma glide {d : ℝ} (hst : s < t) (hd : 0 < d)
    {L : Op} (hf : ∀ y : X 3, L (horizontal y) = horizontal y)
    (e : ∀ w, shear d (P w) = Q (L w))
    (clear : ∀ y : X 3, y ≠ 0 → ∀ r ∈ Icc 0 d, (shear r (P (horizontal y))).1 ≠ 0) :
    C.Available s t P Q (fun _ w => L w) where
  smooth _ := CAt.clm contDiffAt_snd L
  front := hf
  reach := by
    obtain ⟨M, U, hM, p, k⟩ := C.shear_play hst hd
    refine ⟨fun _ w => lay M (shear d) w, fun _ => U, p.mono (fun p => p.restrict
      (fun _ _ => id) (fun _ _ _ => trivial)), fun _ => ?_, fun _ => e,
      fun _ hv hy => k hv (clear _ hy)⟩
    exact (Reg.const (show Close (lay M (shear d)) from hM)).eval Reg.id.snd

end Setup

/-! ## Diagonal gauges -/

def diag (d : X 2) (r : ℝ) : Mat 3 :=
  ![![d 0, 0, 0], ![0, d 1, 0], ![0, 0, r]]

lemma ext3 {x y : X 3} (hd : ∀ i : Fin 2, x i.castSucc = y i.castSucc)
    (hr : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact hd 0
  · exact hd 1
  · exact hr

@[local simp] lemma diag_i (d : X 2) (r : ℝ) (x : X 3) (i : Fin 2) :
    (diag d r).mv x i.castSucc = d i * x i.castSucc := by
  revert i; entries (defs := [diag])

@[local simp] lemma diag_2 (d : X 2) (r : ℝ) (x : X 3) :
    (diag d r).mv x 2 = r * x 2 := by
  entries (defs := [diag])

lemma diag_symm (d : X 2) (r : ℝ) : (diag d r).Symm := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

lemma screen_eq : screen = diag 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[local simp] lemma horizontal_fst (x : X 3) : (horizontal x).1 = x := rfl
@[local simp] lemma horizontal_snd (x : X 3) : (horizontal x).2 = 0 := rfl

/-- Gauge shear with two diagonal coefficients. -/
def slide (H : X 2) : Op :=
  (ContinuousLinearMap.fst .. + (diag H 0).clm.comp (.snd ..)).prod (.snd ..)

lemma slide_apply (H : X 2) (v : Pose) :
    slide H v = (v.1 + (diag H 0).mv v.2, v.2) := rfl

lemma slide_h (H : X 2) (y : X 3) : slide H (horizontal y) = horizontal y :=
  Prod.ext (by simp [slide_apply, Mat.mv_zero]) rfl

lemma slide_add (H H' : X 2) (v : Pose) :
    slide H' (slide H v) = slide (H+H') v := by
  refine Prod.ext (ext3 (fun i => ?_) ?_) rfl <;>
    simp [slide_apply, add_mul, add_assoc]

lemma slide_zero (v : Pose) : slide 0 v = v := by
  refine Prod.ext (ext3 (fun i => ?_) ?_) rfl <;> simp [slide_apply]

/-- Gauge input values in physical Jacobi coordinates. -/
def port (d : X 2) (S : Mat 3) : Op :=
  (kick S).comp (((diag d 1).clm.comp (.fst ..)).prod ((diag d⁻¹ 1).clm.comp (.snd ..)))

lemma port_apply (d : X 2) (S : Mat 3) (w : Pose) :
    port d S w = ((diag d 1).mv w.1, (diag d⁻¹ 1).mv w.2 + S.mv ((diag d 1).mv w.1)) :=
  kick_apply S _

structure Mark (k : ℝ) (d : X 2) (S : Mat 3) : Prop where
  pos (i : Fin 2) : 0 < d i
  symm : S.Symm
  invariant : trace S * d 0 * d 1 = -2*k

lemma port_clear {d : X 2} (hd : ∀ i, 0 < d i) (S : Mat 3) (y : X 3) (hy : y ≠ 0) :
    (port d S (horizontal y)).1 ≠ 0 := by
  intro h
  apply hy
  refine ext3 (fun i => ?_) ?_
  · have hi := congrFun h i.castSucc
    simpa [port_apply, (hd i).ne'] using hi
  · simpa [port_apply] using congrFun h 2

lemma mark_exists (k : ℝ) {d : X 2} (hd : ∀ i, 0 < d i) : ∃ S, Mark k d S := by
  refine ⟨diag ![-2*k / (d 0 * d 1), 0] 0, hd, diag_symm _ _, ?_⟩
  change (-2*k / (d 0 * d 1) + 0) * d 0 * d 1 = _
  rw [add_zero, mul_assoc, div_mul_cancel₀ _ (mul_pos (hd _) (hd _)).ne']

namespace Setup

variable (C : Setup) {s t : ℝ} {d e : X 2} {S T : Mat 3} {k : ℝ}

lemma adjust (s : ℝ) (h : Mark k d S) (h' : Mark k d T) :
    C.Available s s (port d S) (port d T) (fun _ w => w) := by
  have e : trace T = trace S := mul_right_cancel₀ (h.pos 0).ne'
    (mul_right_cancel₀ (h.pos 1).ne' (h'.invariant.trans h.invariant.symm))
  have tr : trace (T-S) = 0 := by
    simp only [trace, Pi.sub_apply] at e ⊢
    linear_combination e
  refine fixed (C.play_kick (C.ok.line s) _ (h'.symm.sub h.symm) tr)
    (fun _ => CAt.clm contDiffAt_snd _) (port_clear h.pos S) (fun _ => contDiffAt_snd)
    (fun _ => rfl) ?_
  intro a w
  rw [kick_apply, port_apply, port_apply]
  refine Prod.ext rfl ?_
  simp only [Mat.sub_mv]; abel

/-! ## The elementary shrink -/

/-- Shrinking linearly from scales `d` to `e` in affine duration `u`:
optical slope (= velocity divided by scale) when current scales are `b`. -/
def bend (d e : X 2) (u : ℝ) (b : X 2) : Mat 3 :=
  diag (fun i => (e i - d i) / (u * b i)) 0

def shift (d e : X 2) (u : ℝ) : X 2 :=
  fun i => u / (e i * d i)

lemma shrink_aux (hst : s < t) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) {u : ℝ} (hu : 0 < u) :
    C.Available s t (port d (bend d e u d)) (port e (bend d e u e))
      (fun _ w => slide (shift d e u) w) := by
  refine glide hst hu (slide_h _) (fun w => ?_) ?_
  · rw [shear_apply, port_apply, port_apply, slide_apply, screen_eq]
    apply Prod.ext <;> entries (defs := [bend, shift, diag])
      [hu.ne', fun i => (hd i).ne', fun i => (he i).ne']
  · intro y hy r hr h
    rw [shear_apply, port_apply, horizontal_snd, Mat.mv_zero] at h
    apply hy
    refine ext3 (fun i => ?_) ?_
    · have hi := congrFun h i.castSucc
      simp only [horizontal_fst, screen_eq, bend, zero_add, Pi.add_apply, diag_i,
        Pi.smul_apply, Pi.one_apply, one_mul, smul_eq_mul, Pi.zero_apply] at hi
      have hp : 0 < (u-r)*d i + r*e i := by
        rcases hr.1.eq_or_lt with e | p
        · simpa [← e] using mul_pos hu (hd i)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) (hd i).le)
            (mul_pos p (he i))
      have := hd i
      apply (mul_eq_zero.mp _).resolve_left hp.ne'
      linear_combination (norm := (field_simp; ring)) u * hi
    · simpa [screen_eq] using congrFun h 2

lemma one_axis (hst : s < t) (h : Mark k d S) (h' : Mark k e T)
    (axis : (e 0 - d 0)*(e 1 - d 1) = 0)
    {u : ℝ} (hu : 0 < u)
    (eq : (e 0 - d 0)*d 1 + (e 1 - d 1)*d 0 = -2*k*u) :
    C.Available s t (port d S) (port e T) (fun _ w => slide (shift d e u) w) := by
  have mark (b : X 2) (hb : ∀ i, 0 < b i)
      (h : (e 0 - d 0)*b 1 + (e 1 - d 1)*b 0 = -2*k*u) :
      Mark k b (bend d e u b) := by
    refine ⟨hb, diag_symm _ _, ?_⟩
    change ((e 0 - d 0)/(u * b 0) + (e 1 - d 1)/(u * b 1)) * b 0 * b 1 = _
    have := hb 0; have := hb 1
    linear_combination (norm := (field_simp; ring)) h / u
  have h₁ := mark d h.pos eq
  have h₂ := mark e h'.pos (by linear_combination eq + 2*axis)
  exact ((C.adjust s h h₁).trans (C.shrink_aux hst h.pos h'.pos hu)).trans (C.adjust t h₂ h')

/-- Shear from shrinking first coordinate then second. -/
def gain (k : ℝ) (d e : X 2) : X 2 :=
  ![(2*d 1/e 0 - d 1/d 0 - e 1/e 0)/(2*k),
    (d 0/d 1 + e 0/e 1 - 2*e 0/d 1)/(2*k)]

lemma shrink (hst : s < t) (hk : 0 < k) (h : Mark k d S) (h' : Mark k e T)
    (lt : ∀ i, e i < d i) :
    C.Available s t (port d S) (port e T) (fun _ w => slide (gain k d e) w) := by
  have d₀ := h.pos 0; have d₁ := h.pos 1
  have e₀ := h'.pos 0; have e₁ := h'.pos 1
  let f : X 2 := ![e 0, d 1]
  let u := (d 0-e 0)*d 1/(2*k)
  let v := (d 1-e 1)*e 0/(2*k)
  have hu : 0 < u := div_pos (mul_pos (sub_pos.mpr (lt _)) d₁) (by positivity)
  have hv : 0 < v := div_pos (mul_pos (sub_pos.mpr (lt _)) e₀) (by positivity)
  obtain ⟨U, hU⟩ := mark_exists k (d := f) (by intro i; fin_cases i; exact e₀; exact d₁)
  obtain ⟨m, hm, hm'⟩ := exists_between hst
  have hl := C.one_axis hm h hU (by simp [f]) hu (by entries +zeta [hk.ne'])
  have hr := C.one_axis hm' hU h' (by simp [f]) hv (by entries +zeta [hk.ne'])
  have eq : shift d f u + shift f e v = gain k d e := by
    entries +zeta (defs := [shift, gain]) [d₀.ne', d₁.ne', e₀.ne', e₁.ne']
  exact (hl.trans hr).congr (fun _ _ => by rw [slide_add, eq])

end Setup

/-! ## A Vandermonde probe family -/

def ray (J : ℕ) (z : ℝ) : Fin 3 → ℂ :=
  ![1, Complex.I * z, (z : ℂ)^(J+2)]

/-- The complex coordinate in anisotropic gauge.
`impulse` is the kick generated by its `(j+1)`st power. -/
def coord (J : ℕ) (z : ℝ) : X 3 →L[ℝ] ℂ :=
  ∑ i, ray J z i • (Complex.ofRealCLM.comp (.proj i))

def impulse (J j : ℕ) (z : ℝ) (c : ℂ) (y : X 3) : X 3 :=
  fun i => (c * coord J z y ^ j * ray J z i).re

/-- Response inserting one marker with variable real amplitude `φ`. -/
def mark {J : ℕ} (j : ℕ) (z : ℝ) (c : ℂ) (φ : Tests J →L[ℝ] ℝ) : Response J :=
  fun a w => (w.1, w.2 + φ a • impulse J j z c w.1)

lemma impulse_cat (J j : ℕ) (z : ℝ) (c : ℂ) (y : X 3) :
    CAt ⊤ (impulse J j z c) y :=
  CAt.pi_iff.mpr fun _ => CAt.clm
    (((CAt.const c).mul ((coord J z).contDiff.contDiffAt.pow _)).mul contDiffAt_const)
    Complex.reCLM

lemma coord_eq (J : ℕ) (z : ℝ) (x : X 3) :
    coord J z x = ∑ i, ray J z i * x i := by
  simp [coord]

namespace Setup

/-- Lens kick in the diagonal gauge, at aspect `z`. The longitudinal
coefficient is chosen to produce Vandermonde powers. -/
lemma marker_force (J j : ℕ) (y : X 3) {d : X 2} (hd : ∀ i, 0 < d i)
    {z α : ℝ} (hz : z = d 1 / d 0) (ha : α = d 0 * z^(J+2))
    {b c : ℂ} {r : ℝ} (hb : b * (d 0 : ℂ)^(j+1) = r • c) :
    lensForce α j b ((diag d 1).mv y) = (diag d⁻¹ 1).mv (r • impulse J j z c y) := by
  have h : d 1 = z * d 0 := ((eq_div_iff (hd 0).ne').mp hz).symm
  have hc : coordinate α ((diag d 1).mv y) = d 0 * coord J z y := by
    erw [coordinate, diag_i d 1 y 0, diag_i d 1 y 1, diag_2]
    simp [ha, coord_eq, ray, Fin.sum_univ_succ, h]
    ring
  have aux (i : Fin 3) (D : ℝ) (hi : D * line α i = d 0 * ray J z i) :
      D * lensForce α j b ((diag d 1).mv y) i = r * impulse J j z c y i := by
    rw [lensForce, hc, mul_pow, impulse, ← smul_eq_mul D, ← smul_eq_mul r,
      ← Complex.smul_re, ← Complex.smul_re]
    apply congrArg Complex.re
    simp only [Complex.real_smul, pow_succ] at hb ⊢
    linear_combination b * (d 0 : ℂ)^j * (coord J z y)^j * hi +
      (coord J z y)^j * ray J z i * hb
  refine ext3 (fun i => ?_) ?_
  · rw [diag_i, Pi.inv_apply, eq_inv_mul_iff_mul_eq₀ (hd i).ne']
    apply aux
    fin_cases i
    · rfl
    · simp [line, ray, h]
      ring
  · rw [diag_2, one_mul]
    simpa only [one_mul] using! aux 2 1 (by simp [line, ray, ha])

lemma marker (C : Setup) (s : ℝ) {d : X 2} (hd : ∀ i, 0 < d i) (S : Mat 3)
    {z : ℝ} (hz : z = d 1 / d 0)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ C.J) (c : ℂ) (φ : Tests C.J →L[ℝ] ℝ) :
    C.Available s s (port d S) (port d S) (mark j z c φ) := by
  let α := d 0 * z^(C.J+2)
  let b := fun a => (φ a) • c / (d 0 : ℂ)^(j+1)
  have hb (a) : CAt ⊤ b a :=
    (φ.contDiff.contDiffAt.smul contDiffAt_const).div_const _
  refine fixed (Play.lens (C.ok.line s) α hj hj' hb) ?_ (port_clear hd S) ?_ ?_ ?_
  · intro x
    have hi : CAt ⊤ (fun v => (b v.1, v.2.1)) x :=
      ((hb _).chain contDiffAt_fst).prodMk contDiffAt_snd.fst
    exact contDiffAt_snd.fst.prodMk
      (contDiffAt_snd.snd.add (hi.thenPost (lensForce_cat α j _)))
  · intro x
    have hi : CAt ⊤ (fun v => v.2.1) x := contDiffAt_snd.fst
    exact hi.prodMk (contDiffAt_snd.snd.add
      ((CAt.clm contDiffAt_fst φ).smul (hi.thenPost (impulse_cat C.J j z c _))))
  · intro y
    rw [mark, map_zero, zero_smul, add_zero]
  · intro a w
    rw [lensMap, port_apply, port_apply, mark]
    refine Prod.ext rfl ?_
    suffices h : lensForce α j (b a) ((diag d 1).mv w.1) =
        (diag d⁻¹ 1).mv (φ a • impulse C.J j z c w.1) by
      simp only [h, Mat.mv_add]; abel
    exact marker_force _ _ _ hd hz rfl
      (div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast (hd 0).ne')))

end Setup

/-! ## A Vandermonde lemma

A vector whose coordinates are distinct powers of the variable spans.
Scale the variable slightly and subtract to darken one competitor at a
time. Only a neighborhood of a positive value is needed.
-/

lemma isolate {ι : Type} [DecidableEq ι] (P : Submodule ℝ (ι → ℝ))
    (i : ι) (m : ι → ℕ) (s : Finset ι) (hs : ∀ k ∈ s, m i ≠ m k)
    {z : ℝ} (hz : 0 < z) (a : ι → ℝ) (ha : a i ≠ 0)
    (dark : ∀ k, k ≠ i → k ∉ s → a k = 0)
    (lit : ∀ᶠ t in 𝓝 z, (fun k => t ^ m k * a k) ∈ P) :
    Pi.single i 1 ∈ P := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have h := P.smul_mem (z ^ m i * a i)⁻¹ lit.self_of_nhds
    convert h using 1
    ext k
    by_cases e : k = i
    · subst k
      simpa using (inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero (m i) hz.ne') ha)).symm
    · simp [e, dark k e (by simp)]
  | @insert k s _ ih =>
    obtain ⟨r, hr, hl⟩ : ∃ r : ℝ, 1 < r ∧
        ∀ᶠ t in 𝓝 (r*z), (fun j => t ^ m j * a j) ∈ P := by
      have h : Tendsto (· * z) (𝓝[>] 1) (𝓝 z) := by
        simpa using (show Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1) from nhdsWithin_le_nhds).mul_const z
      exact ((eventually_mem_nhdsWithin).and (h.eventually lit.eventually_nhds)).exists
    refine ih (fun _ h => hs _ (Finset.mem_insert_of_mem h))
      (fun j => (r ^ m j - r ^ m k) * a j) ?_ ?_ ?_
    · exact mul_ne_zero (sub_ne_zero.mpr
        ((pow_right_strictMono₀ hr).injective.ne (hs k (by simp)))) ha
    · intro j hj hm
      by_cases h : j = k
      · simp [h]
      · simp [dark j hj (by simp [h, hm])]
    · filter_upwards [lit, (tendsto_id.const_mul r).eventually hl] with t ht ht'
      have h := P.sub_mem ht' (P.smul_mem (r ^ m k) ht)
      convert h using 1
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_pow, id_eq]
      ring

/-! ## Word readings of a marker -/

def power (J : ℕ) (w : List (Fin 3)) : ℕ := w.count 1 + (J+2)*w.count 2

lemma coord_axis (J : ℕ) (z : ℝ) (i : Fin 3) :
    coord J z (axis (X 3) i) = ray J z i := by
  rw [coord_eq, show axis (X 3) i = Pi.single i 1 from rfl]
  simp [Pi.single_apply, apply_ite (Complex.ofReal)]

lemma pds_power (J j : ℕ) (z : ℝ) (w : List (Fin 3)) (c : ℂ) :
    pds w (fun x => c * coord J z x ^ j) 0 =
      if j = w.length then j.factorial * c * (w.map (ray J z)).prod else 0 := by
  induction w using List.reverseRecOn generalizing j c with
  | nil => cases j <;> simp [pds_nil]
  | append_singleton w i ih =>
    cases j with
    | zero =>
      simp only [pow_zero, mul_one]
      rw [pds_const_of_ne_nil]
      · simp
      · simp
    | succ j =>
      rw [pds_append, pds_cons, pds_nil]
      have e : pd i (fun x => c * coord J z x ^ (j+1)) =
          fun x => (j.succ * c * ray J z i) * coord J z x ^ j := by
        ext x
        rw [pd_of i (((coord J z).hasFDerivAt.pow (j+1)).const_mul c)]
        simp [coord_axis]
        ring
      rw [e, ih]
      simp [Nat.factorial_succ]
      ring_nf

lemma ray_prod (J : ℕ) (z : ℝ) (w : List (Fin 3)) :
    (w.map (ray J z)).prod = (z : ℂ)^power J w * Complex.I^(w.count 1) := by
  induction w with
  | nil => simp [power]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    fin_cases i <;> simp [ray, power] <;> ring

variable {J : ℕ}

def ping (z : ℝ) (j : ℕ) (c : ℂ) (w : Word J) (i : Fin 3) : ℝ :=
  pds w.seq (fun y => impulse J j z c y i) 0

def coeff (j : ℕ) (c : ℂ) (w : Word J) (i : Fin 3) : ℝ :=
  if j = w.seq.length then
    (j.factorial * c * Complex.I ^ ((w.seq ++ [i]).count 1)).re else 0

lemma ping_eq (z : ℝ) (j : ℕ) (c : ℂ) (w : Word J) (i : Fin 3) :
    ping z j c w i = z^power J (w.seq ++ [i]) * coeff j c w i := by
  have e : (fun y => impulse J j z c y i) =
      fun y => Complex.reCLM ((c * ray J z i) * coord J z y ^ j) := by
    funext y; rw [impulse, mul_right_comm]; rfl
  rw [ping, e, pds_clm, pds_power, coeff]
  · split
    · have hr := ray_prod J z (w.seq ++ [i])
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_singleton] at hr
      rw [Complex.reCLM_apply, ← smul_eq_mul (z^_), ← Complex.smul_re]
      congr 1
      rw [Complex.real_smul, Complex.ofReal_pow]
      linear_combination (j.factorial : ℂ) * c * hr
    · simp
  · exact contDiffAt_const.mul ((coord J z).contDiff.contDiffAt.pow _)

lemma count_sum (w : List (Fin 3)) :
    w.count 0 + w.count 1 + w.count 2 = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => fin_cases i <;> simp <;> omega

lemma power_perm {u v : List (Fin 3)} (hu : u.length ≤ J+1)
    (hl : u.length = v.length) (h : power J u = power J v) : u.Perm v := by
  unfold power at h
  have h₁ := count_sum u
  have h₂ := count_sum v
  have he : u.count 1 = v.count 1 := by
    have he := congrArg (· % (J+2)) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show u.count 1 < J+2 by omega),
      Nat.mod_eq_of_lt (show v.count 1 < J+2 by omega)] at he
    exact he
  rw [he] at h
  have := Nat.eq_of_mul_eq_mul_left (show 0 < J+2 by omega) (Nat.add_left_cancel h)
  apply List.perm_iff_count.mpr
  intro i; fin_cases i
  · change u.count 0 = v.count 0; omega
  · exact he
  · exact this

lemma bright (w : Word J) (i : Fin 3) :
    ∃ c : ℂ, coeff w.seq.length c w i ≠ 0 := by
  let f := (w.seq.length.factorial : ℂ)
  let p := Complex.I ^ ((w.seq ++ [i]).count 1)
  have hf : f ≠ 0 := by unfold f; exact_mod_cast Nat.factorial_ne_zero _
  have hp : p ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  refine ⟨(f*p)⁻¹, ?_⟩
  rw [coeff, ite_eq_left rfl, show f * (f*p)⁻¹ * p = 1 by field_simp]
  simp

/-- Vandermonde fills a slot of readings by varying `z`, degree and
coefficient. The power encodes both counts of indices 1 and 2;
degree encodes total length. -/
lemma fill {ι : Type} [Fintype ι] (P : Submodule ℝ (ι → ℝ))
    (w : ι → Word J) (i : ι → Fin 3)
    (sep : ∀ a b, List.Perm ((w a).seq ++ [i a]) ((w b).seq ++ [i b]) → a = b)
    {z : ℝ} (hz : 0 < z)
    (hp : ∀ᶠ r in 𝓝 z, ∀ j, 1 ≤ j → j ≤ J → ∀ c, (fun a => ping r j c (w a) (i a)) ∈ P)
    (v : ι → ℝ) : v ∈ P := by
  classical
  let m := fun a => power J ((w a).seq ++ [i a])
  have col (a) : Pi.single a 1 ∈ P := by
    obtain ⟨c, hc⟩ := bright (w a) (i a)
    let j := (w a).seq.length
    have jw : 1 ≤ j ∧ j ≤ J := (w a).property.2
    refine isolate P a m {b | m a ≠ m b} (fun _ h => (Finset.mem_filter.mp h).2)
      hz (fun b => coeff j c (w b) (i b)) hc ?_ ?_
    · intro b h ne
      have he : m a = m b := by simpa using ne
      rw [coeff, ite_eq_right]
      intro hl
      apply h
      exact (sep a b (power_perm (by simpa using jw.2) (by simpa using hl) he)).symm
    · filter_upwards [hp] with r hr
      simpa only [ping_eq] using hr j jw.1 jw.2 c
  have e : v = ∑ a, v a • Pi.single a (1 : ℝ) := by ext; simp [Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem P (fun _ _ => P.smul_mem _ (col _))

/-! ## Horizontal rank calculation -/

lemma scr_cast (x : X 3) (i : Fin 2) : scr x i = x i.castSucc := by fin_cases i <;> rfl

lemma read (J : ℕ) {v : X 3 → Pose} (h : CAt ⊤ v 0) :
    linearTest J v =
      (fun w i => pds w.seq (fun y => (v y).1 i.castSucc) 0,
       fun w => pds w.val.1.seq (fun y => (v y).2 w.val.2) 0) := by
  have hs : CAt ⊤ (fun y => scr (v y).1) 0 := by
    refine CAt.pi_iff.mpr fun i => ?_
    simp only [scr_cast]
    exact CAt.pi_iff.mp h.fst _
  refine Prod.ext (funext fun w => funext fun i => ?_) rfl
  simpa only [linearTest, scr_cast] using (pds_apply w.seq (hs.lower le_top) i).symm

/-- Rank contribution from inserting a marker before the gauge shear `slide H`. -/
def signal (J : ℕ) (z : ℝ) (j : ℕ) (c : ℂ) (H : X 2) : Tests J :=
  (fun w i => H i * ping z j c w i.castSucc,
   fun w => ping z j c w.val.1 w.val.2)

lemma pds_affine (w : List (Fin 3)) {v g : X 3 → ℝ}
    (hv : CAt ⊤ v 0) (hg : CAt ⊤ g 0) (a : ℝ) :
    pds w (fun y => v y + a * g y) 0 = pds w v 0 + a * pds w g 0 := by
  rw [pds_add w (hv.lower le_top) (contDiffAt_const.mul (hg.lower le_top))]
  congr 1
  exact pds_clm (a • ContinuousLinearMap.id ℝ ℝ) w (hg.lower le_top)

lemma signal_eq (J : ℕ) (z : ℝ) (j : ℕ) (c : ℂ) (H : X 2)
    {v : X 3 → Pose} (hv : CAt ⊤ v 0) (a : ℝ) :
    linearTest J (fun y => v y + a • slide H (0, impulse J j z c y)) =
      linearTest J v + a • signal J z j c H := by
  have hg := impulse_cat J j z c 0
  have hh := CAt.clm ((CAt.const 0).prodMk hg) (slide H)
  erw [read _ (hv.add ((CAt.const a).smul hh)), read _ hv]
  refine Prod.ext (funext fun w => funext fun i => ?_) (funext fun w => ?_)
  · simpa [signal, ping, slide_apply, ← mul_assoc] using
      pds_affine w.seq (CAt.pi_iff.mp hv.fst i.castSucc) (CAt.pi_iff.mp hg i.castSucc) (a*H i)
  · exact pds_affine _ (CAt.pi_iff.mp hv.snd w.val.2) (CAt.pi_iff.mp hg w.val.2) _

def probe (f : Response J) : Probe J := fun x => f x.1 (horizontal x.2)

/-- First variation function for the probe. -/
def var (f : Response J) (h : Tests J) (y : X 3) : Pose :=
  fderiv ℝ (fun a => f a (horizontal y)) 0 h

section variation

variable {f : Response J} (hf : ∀ x, CAt ⊤ (Function.uncurry f) x)
include hf

lemma var_eq (h : Tests J) (y : X 3) :
    var f h y = fderiv ℝ (Function.uncurry f) (0, horizontal y) (h, 0) :=
  ((Moves.pair (Moves.id 0 h) (Moves.const _ _ (horizontal y))).trans
    (Moves.of_diff ((hf _).diff le_top))).velocity

lemma var_cat (h : Tests J) : CAt ⊤ (var f h) 0 := by
  rw [show var f h = _ from funext (var_eq hf h)]
  have hi : CAt ⊤ (fun y => ((0 : Tests J), horizontal y)) 0 :=
    contDiffAt_const.prodMk horizontal.contDiff.contDiffAt
  have hd : CAt ⊤ (fderiv ℝ (Function.uncurry f)) (0, horizontal 0) :=
    (hf _).fderiv_right (by simp)
  exact (hi.thenPost hd).clm_apply contDiffAt_const

variable {H : X 2} (nom : ∀ w, f 0 w = slide H w)
include nom

lemma vart (w v : Pose) :
    fderiv ℝ (Function.uncurry f) (0, w) (0, v) = slide H v :=
  ((Moves.pair (Moves.const w v 0) (Moves.id w v)).trans
    (Moves.of_diff ((hf _).diff le_top))).eq
      (Moves.of_has (slide H).hasFDerivAt) (Eventually.of_forall nom)

lemma rank_mark (z : ℝ) (j : ℕ) (c : ℂ) (φ : Tests J →L[ℝ] ℝ) (h : Tests J) :
    probeRankMap (probe (fun a w => f a (mark j z c φ a w))) h =
      probeRankMap (probe f) h + φ h • signal J z j c H := by
  refine Eq.trans (congrArg (linearTest J) (funext fun y => ?_))
    (signal_eq _ _ _ _ _ (var_cat hf h) (φ h))
  let g := impulse J j z c y
  have hm : Moves (fun a => mark j z c φ a (horizontal y)) 0 h (horizontal y)
      (φ h • ((0, g) : Pose)) := by
    have hm := (Moves.of_has φ.hasFDerivAt).smul (Moves.const 0 h g)
    simp only [map_zero, zero_smul, zero_add, smul_zero] at hm
    have hn := (Moves.const 0 h y).pair hm
    rw [Prod.smul_mk, smul_zero]
    simpa only [mark, horizontal_fst, horizontal_snd, zero_add] using! hn
  have d := ((Moves.pair (Moves.id 0 h) hm).trans
    (Moves.of_diff ((hf _).diff le_top))).velocity
  refine d.trans ?_
  rw [show (h, φ h • ((0, g) : Pose)) = (h, 0)+(0, φ h • ((0, g) : Pose)) by simp,
    map_add, ← var_eq hf, vart hf nom, map_smul]

end variation

/-! ## Markers at variable anisotropy span the readings -/

lemma quad {E : Type} [AddCommGroup E] [Module ℝ E] (P : Submodule ℝ E)
    {z : ℝ} (hz : 0 < z) {A B C : E}
    (h : ∀ᶠ t in 𝓝 z, A + t • B + t^2 • C ∈ P) :
    A ∈ P ∧ B ∈ P ∧ C ∈ P := by
  let L : X 3 →ₗ[ℝ] E :=
    { toFun := fun x => x 0 • A + x 1 • B + x 2 • C
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add, mul_smul] }
  have col (i : Fin 3) : L (Pi.single i 1) ∈ P := by
    refine isolate (P.comap L) i Fin.val {j | j ≠ i} ?_ hz 1 one_ne_zero ?_ ?_
    · exact fun j h => Fin.val_injective.ne (Finset.mem_filter.mp h).2.symm
    · intro k e h
      simp [e] at h
    · filter_upwards [h] with t ht
      simpa [L]
  exact ⟨by simpa [L] using col 0, by simpa [L] using col 1, by simpa [L] using col 2⟩

def pos (i : Fin 2) : (Word J → ℝ) →ₗ[ℝ] Tests J where
  toFun x := (fun w => Pi.single i (x w), 0)
  map_add' := by
    intro x y
    exact Prod.ext (funext fun _ => Pi.single_add ..) (add_zero _).symm
  map_smul' := by intro a x; ext <;> simp [Pi.single_apply]

def mom : (LastWord J → ℝ) →ₗ[ℝ] Tests J := .inr ..

lemma signal_split (z : ℝ) (j : ℕ) (c : ℂ) (H : X 2) :
    signal J z j c H =
      mom (fun w => ping z j c w.val.1 w.val.2) +
      H 0 • pos 0 (fun w => ping z j c w 0) +
      H 1 • pos 1 (fun w => ping z j c w 1) := by
  refine Prod.ext (funext fun w => funext fun i => ?_) ?_
  · fin_cases i <;> simp [signal, pos, mom]
  · simp [signal, pos, mom]

open Setup (gain)

/-- Vary overall scale at fixed aspect ratio. Remaining gauge shear
`gain + H` varies like `const + (a*t,b/t)`, so all three slots
of a probe signal are in the span separately. -/
lemma separate (P : Submodule ℝ (Tests J)) {d H : X 2} (hd : ∀ i, 0 < d i)
    {z s k : ℝ} (hz : 0 < z) (hs : 0 < s) (hk : 0 < k) {j : ℕ} {c : ℂ}
    (h : ∀ᶠ t in 𝓝 s, signal J z j c (gain k ![t/z, t] d + H) ∈ P) :
    (∀ i : Fin 2, pos i (fun w => ping z j c w i.castSucc) ∈ P) ∧
      mom (fun w => ping z j c w.val.1 w.val.2) ∈ P := by
  let V := pos (J := J) 0 (fun w => ping z j c w 0)
  let W := pos (J := J) 1 (fun w => ping z j c w 1)
  let M := mom (J := J) (fun w => ping z j c w.val.1 w.val.2)
  let a := (-z-d 1/d 0)/(2*k) + H 0
  let b := (1/z+d 0/d 1)/(2*k) + H 1
  have d₀ := hd 0
  have d₁ := hd 1
  have ev : ∀ᶠ t in 𝓝 s, (-d 0/k) • W + t • (M + a • V + b • W) +
      t^2 • ((1 / d 0 / k) • V) ∈ P := by
    filter_upwards [h, lt_mem_nhds hs] with t ht ht'
    rw [signal_split] at ht
    convert P.smul_mem t ht using 1
    dsimp [gain, a, b, V, W, M]
    match_scalars <;> field_simp <;> ring
  obtain ⟨hw, hv, hu⟩ := quad P hs ev
  have hW : W ∈ P := (P.smul_mem_iff (div_ne_zero (neg_ne_zero.mpr d₀.ne') hk.ne')).mp hw
  have hV : V ∈ P := (P.smul_mem_iff (by positivity)).mp hu
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i
    · exact hV
    · exact hW
  · have := P.sub_mem (P.sub_mem hv (P.smul_mem b hW)) (P.smul_mem a hV)
    simpa only [add_sub_cancel_right] using this

lemma pos_sep (i : Fin 3) (u v : Word J) (h : (u.seq ++ [i]).Perm (v.seq ++ [i])) :
    u = v :=
  Subtype.ext (((List.perm_append_right_iff _).mp h).eq_of_pairwise
    (fun _ _ _ _ => le_antisymm) u.property.1 v.property.1)

lemma mom_sep (u v : LastWord J)
    (h : (u.val.1.seq ++ [u.val.2]).Perm (v.val.1.seq ++ [v.val.2])) :
    u = v := by
  have sorted (w : LastWord J) : (w.val.1.seq ++ [w.val.2]).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨w.val.1.property.1, by simp, ?_⟩
    simpa using w.property
  obtain ⟨a, b⟩ := List.append_singleton_inj.mp
    (h.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (sorted _) (sorted _))
  exact Subtype.ext (Prod.ext (Subtype.ext a) b)

lemma span (P : Submodule ℝ (Tests J)) {d H : X 2} (hd : ∀ i, 0 < d i) (hd' : ∀ i, d i < 1)
    {k : ℝ} (hk : 0 < k)
    (h : ∀ e : X 2, (∀ i, d i < e i) → (∀ i, e i < 1) →
      ∀ z, z = e 1 / e 0 → ∀ j, 1 ≤ j → j ≤ J → ∀ c, signal J z j c (gain k e d + H) ∈ P) :
    P = ⊤ := by
  obtain ⟨s, h₀, h₁⟩ := exists_between (max_lt (hd' 0) (hd' 1))
  obtain ⟨h₀, h₂⟩ := max_lt_iff.mp h₀
  have hall : ∀ᶠ z in 𝓝 (1 : ℝ), ∀ j, 1 ≤ j → j ≤ J → ∀ c,
      (∀ i : Fin 2, pos i (fun w => ping z j c w i.castSucc) ∈ P) ∧
      mom (fun w => ping z j c w.val.1 w.val.2) ∈ P := by
    have hs : Tendsto (fun z => s/z) (𝓝 1) (𝓝 s) := by
      simpa using! ((tendsto_const_nhds (x := s)).div tendsto_id one_ne_zero)
    filter_upwards [lt_mem_nhds zero_lt_one, hs (Ioo_mem_nhds h₀ h₁)] with z hz hs
    intro j hj hj' c
    refine separate (H := H) P hd hz ((hd 0).trans h₀) hk ?_
    filter_upwards [Ioo_mem_nhds h₂ h₁, (tendsto_id.div_const z)
      (Ioo_mem_nhds hs.1 hs.2)] with t ht ht'
    refine h _ ?_ ?_ _ ?_ _ hj hj' c
    · intro i; fin_cases i; exact ht'.1; exact ht.1
    · intro i; fin_cases i; exact ht'.2; exact ht.2
    · have := (hd 1).trans ht.1
      change z = t / (t/z); field_simp
  have left (i : Fin 2) (x : Word J → ℝ) : pos i x ∈ P :=
    fill (P.comap (pos i)) id (fun _ => i.castSucc) (pos_sep _) zero_lt_one
      (hall.mono (fun _ h j hj hj' c => (h j hj hj' c).1 i)) x
  have right (x : LastWord J → ℝ) : mom x ∈ P :=
    fill (P.comap mom) _ _ mom_sep zero_lt_one
      (hall.mono (fun _ h j hj hj' c => (h j hj hj' c).2)) x
  refine top_unique fun x _ => ?_
  have eq : x = pos 0 (fun w => x.1 w 0) + pos 1 (fun w => x.1 w 1) + mom x.2 := by
    refine Prod.ext (funext fun w => funext fun i => ?_) ?_
    · fin_cases i <;> simp [pos, mom]
    · simp [pos, mom]
  rw [eq]
  exact P.add_mem (P.add_mem (left _ _) (left _ _)) (right _)

/-! ## Maximum rank argument -/

/-- Maximize an attainable probe rank. Any one-parameter probe
increase must contribute a signal already in the achieved range. -/
lemma maximize {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (p : (E →ₗ[ℝ] E) → Prop) (h : ∃ L, p L) :
    ∃ L, p L ∧ (∀ v : E, (∀ φ : E →ₗ[ℝ] ℝ, p (L + φ.smulRight v)) →
      v ∈ LinearMap.range L) := by
  obtain ⟨L, hL, hmax⟩ := (wellFounded_gt.onFun (f := LinearMap.range)).has_min {L | p L} h
  refine ⟨L, hL, ?_⟩
  intro v hv
  by_cases hi : Function.Injective L
  · exact LinearMap.injective_iff_surjective.mp hi v
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨x, hx, hx'⟩ := hi
  obtain ⟨φ, hi⟩ := Module.Projective.exists_dual_eq_one ℝ hx'
  let M := L + φ.smulRight v
  let P := LinearMap.range M
  have hvp : v ∈ P := ⟨x, show L x + φ x • v = v by rw [hx, hi, one_smul, zero_add]⟩
  have he : LinearMap.range L ≤ P := by
    rintro _ ⟨y, rfl⟩
    have : L y + φ y • v ∈ P := ⟨y, rfl⟩
    simpa using P.sub_mem this (P.smul_mem (φ y) hvp)
  rw [he.eq_or_lt.resolve_right (hmax M (hv φ))]
  exact hvp

namespace Setup

variable (C : Setup)

/-- Achievable probe rank map for an interval of the line; also
records nominal gauge shear `slide H`. -/
def Load (s t : ℝ) (P Q : Op) (H : X 2) (L : Tests C.J →ₗ[ℝ] Tests C.J) : Prop :=
  ∃ f, C.Available s t P Q f ∧ (∀ w, f 0 w = slide H w) ∧
    (∀ h, probeRankMap (probe f) h = L h)

variable {d e H : X 2} {S T : Mat 3} {k : ℝ}

lemma load₀ (t : ℝ) (m : Mark k d S) : C.Load t t (port d S) (port d S) 0 0 := by
  refine ⟨_, C.adjust t m m, fun w => (slide_zero w).symm, ?_⟩
  intro h
  have e : scr 0 = 0 := by ext i; fin_cases i <;> rfl
  ext <;> simp [probeRankMap, probe, linearTest, e]

variable {C} {L : Tests C.J →ₗ[ℝ] Tests C.J} {Q : Op} {s t u : ℝ}

lemma Load.prepend (h : C.Load t u (port d S) Q H L)
    (hst : s < t) (hk : 0 < k) (m' : Mark k e T) (m : Mark k d S)
    (lt : ∀ i, d i < e i) :
    C.Load s u (port e T) Q (gain k e d + H) L := by
  obtain ⟨f, h, nom, r⟩ := h
  refine ⟨_, (C.shrink hst hk m' m lt).trans h, fun w => ?_, fun a => ?_⟩
  · rw [nom, slide_add]
  · unfold probe; simp only [slide_h]
    exact r _

lemma Load.mark (h : C.Load t u (port d S) Q H L)
    (hd : ∀ i, 0 < d i) {z : ℝ} (hz : z = d 1 / d 0)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ C.J) (c : ℂ) (φ : Tests C.J →L[ℝ] ℝ) :
    C.Load t u (port d S) Q H (L + φ.toLinearMap.smulRight (signal C.J z j c H)) := by
  obtain ⟨f, h, nom, r⟩ := h
  refine ⟨_, (C.marker t hd S hz hj hj' c φ).trans h, fun w => ?_, fun a => ?_⟩
  · rw [Design.mark, map_zero, zero_smul, add_zero, nom]
  · rw [rank_mark h.smooth nom, r]
    rfl

/-- Any final mark strictly smaller in both axes is reachable
with full-rank aperture controls. -/
lemma full (C : Setup) (hsu : s < u) (hk : 0 < k)
    (m : Mark k 1 S) (m' : Mark k e T) (lt : ∀ i, e i < 1) :
    ∃ f, C.Available s u (port 1 S) (port e T) f ∧ Function.Surjective (probeRankMap (probe f)) := by
  let p := fun L => ∃ t d B H, s < t ∧ Mark k d B ∧ (∀ i, d i < 1) ∧
    C.Load t u (port d B) (port e T) H L
  obtain ⟨L, ⟨t, d, B, H, hst, md, hd, hL⟩, hmax⟩ := maximize p
    ⟨_, _, _, _, _, hsu, m', lt, C.load₀ u m'⟩
  have htop : LinearMap.range L = ⊤ := by
    refine Design.span _ (H := H) md.pos hd hk ?_
    intro d' hg hd' z hz j hj hj' c
    apply hmax
    intro φ
    obtain ⟨s', hs, ht⟩ := exists_between hst
    obtain ⟨B', mB⟩ := mark_exists k (fun i => (md.pos i).trans (hg i))
    exact ⟨_, _, _, _, hs, mB, hd',
      (hL.prepend ht hk mB md hg).mark mB.pos hz hj hj' c φ.toContinuousLinearMap⟩
  obtain ⟨f, h, _, r⟩ := hL.prepend hst hk m md hd
  refine ⟨f, h, ?_⟩
  rw [show probeRankMap (probe f) = _ from funext r]
  exact LinearMap.range_eq_top.mp htop

end Setup

/-! ## Conformal boundary gauges -/

namespace Boundary

variable {G : Met} {e : Endpt}

lemma gamma (he : e.Raw G) (hg : TemporalAt 1 G e.event) (τ : ℝ) :
    Ray.Γdot G 0 e.time e.z - Ray.Γdot (physical G τ) 0 e.time e.z =
      (-e.sketch 0 0) • (G e.event).slice := by
  let g := G e.event
  let p := Ray.momentum G 0 e.time e.z
  let v := e.sketch.tp 0
  let Ω := fun x : X 4 => Real.exp (x 0 - τ)
  have hp : p = g.mv v := by
    change Ray.cov g 0 e.z.2 = _
    rw [← Ray.mv_vel hg.temporal, he.lower,
      Ray.vel_tail (v := e.sketch.tp 0) hg.temporal _ he.future.le]
    simpa [nullMink] using! he.nullFrame.bil_col 0 0
  have pdΩ (i) : pd i Ω e.event = if i = 0 then Ω e.event else 0 := by
    have h := (((ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt (x := e.event)).sub_const τ).exp
    exact (pd_of i h).trans (by
      simp [show axis (X 4) i = Pi.single i 1 from rfl, Pi.single_apply, eq_comm, Ω])
  have dot : p ⬝ᵥ gradVec G Ω e.event = v 0 * Ω e.event := by
    have hs := hg.temporal.lorentz.symm.inv.tp_eq
    rw [gradVec, ← hs, Mat.dot_tp_mv, hp, Mat.inv_mv_mv]
    · simp [dotProduct, gradCov, pdΩ, mul_comm]
    · exact hg.temporal.lorentz.det_neg.ne
  have phys : physical G τ = fun x => (Ω x)⁻¹ ^ 2 • G x := by
    funext x; simp [physical, Ω, Real.exp_sub, two_mul, Real.exp_add, sq]
  have hΩ : CAt 1 Ω e.event := by unfold Ω CAt; fun_prop
  have hn : Ω e.event ≠ 0 := Real.exp_ne_zero _
  ext i j
  unfold Ray.Γdot
  rw [Pi.sub_apply, Pi.sub_apply, physical_momentum, ← Finset.sum_sub_distrib]
  let r := g i.succ j.succ
  refine Eq.trans (b := -r / Ω e.event * (p ⬝ᵥ gradVec G Ω e.event)) ?_ ?_
  · rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change p k * christ G e.event k _ _ - p k * christ (physical G τ) e.event k _ _ = _
    rw [phys, christ_conformal hg.metricAt hΩ hn, pdΩ, pdΩ,
      ite_eq_right (Fin.succ_ne_zero _), ite_eq_right (Fin.succ_ne_zero _)]
    dsimp only [r, g]
    ring
  · rw [dot]
    change _ = (-v 0) * r
    field_simp

lemma zoom_mul (x y : ℝ) : (zoom x).mm (zoom y) = zoom (x*y) := by
  entries (defs := [zoom, stripe])

lemma zoom_one : zoom 1 = Mat.one 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma zoom_tp (x : ℝ) : (zoom x).tp = zoom x := (diag_symm (fun _ => x) 1).tp_eq

lemma zoom_cancel {x : ℝ} (hx : x ≠ 0) : (zoom x⁻¹).mm (zoom x) = Mat.one 3 := by
  rw [zoom_mul, inv_mul_cancel₀ hx, zoom_one]

lemma zoom_inv {x : ℝ} (hx : x ≠ 0) : (zoom x).inv = zoom x⁻¹ :=
  Mat.inv_eq_left_inv (zoom_cancel hx)

def B (e : Endpt) := Ray.jbase e.sketch
def Bp (e : Endpt) (τ : ℝ) := Ray.jbase (e.physicalFrame τ)

def c (e : Endpt) (τ : ℝ) := Real.exp (τ-e.time)

lemma cp (e : Endpt) (τ : ℝ) : 0 < c e τ := Real.exp_pos _

lemma Bp_eq (e : Endpt) (τ : ℝ) : Bp e τ = (zoom (c e τ)).mm (B e) := by
  unfold Bp B Ray.jbase Endpt.physicalFrame
  have h {x : ℝ} (hx : x ≠ 0) : (weight x).inv = weight x⁻¹ :=
    Mat.inv_eq_left_inv (by entries (defs := [weight]) [hx])
  rw [Mat.inv_mm, h (Real.exp_ne_zero _), ← Real.exp_neg, neg_sub]
  entries (defs := [Mat.slice, weight, zoom, stripe, c])

variable (he : e.Raw G)
include he

lemma B_det : (B e).det ≠ 0 := (show Valid e.sketch from ⟨he.det.ne', he.future⟩).jbase

lemma Bp_det (τ : ℝ) : (Bp e τ).det ≠ 0 := by
  rw [Bp_eq, Mat.det_mm]
  exact mul_ne_zero (Mat.det_ne_of_left_inv (zoom_cancel (cp _ _).ne')) (B_det he)

/-- Optical slope imposed at an endpoint by the conformal change. -/
def slope (G : Met) (e : Endpt) (τ : ℝ) : Mat 3 :=
  ((-e.sketch 0 0) • (G e.event).slice).pull (Bp e τ).inv

lemma change (hg : TemporalAt 1 G e.event) (τ : ℝ) (w : Pose) :
    e.changeIn G τ w = port (fun _ => c e τ) (slope G e τ) w := by
  rw [port_apply]
  let x := (B e).inv.mv w.1
  let y := (zoom (c e τ)).mv w.1
  let v := (B e).tp.mv w.2 + (Ray.Γdot G 0 e.time e.z).mv x
  have hv : v - (Ray.Γdot (physical G τ) 0 e.time e.z).mv x =
      (B e).tp.mv w.2 + ((-e.sketch 0 0) • (G e.event).slice).mv x := by
    rw [← gamma he hg τ, Mat.sub_mv]
    unfold v; abel
  have hx : (Bp e τ).mv x = y := by
    rw [Bp_eq, Mat.mm_mv]
    unfold x y; rw [Mat.mv_inv_mv (B_det he)]
  refine Prod.ext hx ?_
  change (Bp e τ).inv.tp.mv (v - (Ray.Γdot (physical G τ) 0 e.time e.z).mv x) =
    (zoom (c e τ)⁻¹).mv w.2 + (slope G e τ).mv y
  rw [hv, Mat.mv_add, slope, Mat.pull, Mat.mm_mv, Mat.mm_mv, ← hx, Mat.inv_mv_mv (Bp_det he _)]
  congr 1
  rw [← Mat.mm_mv, ← Mat.tp_mm, Bp_eq, Mat.inv_mm, ← Mat.mm_assoc,
    Mat.mm_inv (B_det he), Mat.one_mm, zoom_inv (cp _ _).ne', zoom_tp]

lemma change_inv (τ : ℝ) (w : Pose) :
    e.changeOut G τ (e.changeIn G τ w) = w := by
  simp only [Endpt.changeOut, Endpt.changeIn, ContinuousLinearMap.comp_apply, Endpt.ofPhysical,
    Endpt.toPhysical, toJac_apply, fromJac_apply]
  rw [Ray.unjcoord_jcoord, Ray.jcoord_unjcoord]
  · exact B_det he
  · exact Bp_det he _

lemma screen_bil (x : X 3) (h : (B e).mv x 2 = 0) :
    (G e.event).slice.bil x x = ((B e).mv x 0)^2 + ((B e).mv x 1)^2 := by
  let y := e.sketch.inv.mv (X.cons 0 x)
  have hx : (B e).mv x = X.tail y := Ray.jbase_mv ..
  have h₂ : y 3 = 0 := by rw [hx] at h; exact h
  rw [← Mat.bil_slice, ← he.nullFrame.pull_inv, Mat.pull_bil, hx]
  rw [nullMink_bil y y, h₂]
  simp only [mul_zero, zero_mul, zero_add, add_zero, sq]
  rfl

lemma slope_diag (τ : ℝ) (i : Fin 2) :
    slope G e τ i.castSucc i.castSucc = (-e.sketch 0 0) * (c e τ)⁻¹^2 := by
  let x := (Bp e τ).inv.mv (axis (X 3) i.castSucc)
  rw [← Mat.bil_axis_axis (slope G e τ), slope, Mat.pull_bil, Mat.smul_bil]
  have hx : (B e).mv x = (zoom (c e τ)⁻¹).mv (axis (X 3) i.castSucc) := by
    unfold x; rw [Bp_eq, Mat.inv_mm, zoom_inv (cp _ _).ne', Mat.mm_mv, Mat.mv_inv_mv (B_det he)]
  rw [screen_bil he x, hx]
  · fin_cases i <;> simp [Mat.mv_axis_apply, zoom, stripe]
  · rw [hx, Mat.mv_axis_apply]
    fin_cases i <;> rfl

lemma mark (hg : TemporalAt 1 G e.event) (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    Mark (e.sketch 0 0 * r^2) (fun _ => c e τ * r) (slope G e τ) := by
  refine ⟨fun _ => mul_pos (cp _ _) hr,
    ((Mat.slice_symm hg.temporal.lorentz.symm).smul _).pull _, ?_⟩
  have tr : trace (slope G e τ) = -2 * e.sketch 0 0 * (c e τ)⁻¹^2 := by
    convert congrArg₂ (·+·) (slope_diag he τ 0) (slope_diag he τ 1) using 1
    rfl
    ring
  rw [tr]
  have := cp e τ; field_simp

omit he in
lemma port_zoom (r : ℝ) (S : Mat 3) (w : Pose) :
    port (fun _ => r) S w =
      ((zoom r).mv w.1, (zoom r⁻¹).mv w.2 + S.mv ((zoom r).mv w.1)) :=
  port_apply _ _ _

lemma out (hg : TemporalAt 1 G e.event) (τ : ℝ) {r : ℝ} (hr : 0 < r) (w : Pose) :
    align (zoom r) (e.changeOut G τ (port (fun _ => c e τ*r) (slope G e τ) w)) = w := by
  let v : Pose := ((zoom r).mv w.1, (zoom r⁻¹).mv w.2)
  have h : port (fun _ => c e τ*r) (slope G e τ) w = e.changeIn G τ v := by
    rw [change he hg, port_zoom, port_zoom, mul_inv, ← zoom_mul, ← zoom_mul, Mat.mm_mv, Mat.mm_mv]
  rw [h, change_inv he]
  change ((zoom r).inv.mv ((zoom r).mv w.1), (zoom r).tp.mv ((zoom r⁻¹).mv w.2)) = w
  have hd := Mat.det_ne_of_left_inv (zoom_cancel hr.ne')
  rw [zoom_tp, ← zoom_inv hr.ne', Mat.mv_inv_mv hd, Mat.inv_mv_mv hd]

end Boundary

end Design

open scoped Cache
open Design
open Design.Boundary (c)

-- end internal

/-- Regular solutions in the limit for the abstract sheet matching task. -/
public theorem SimpleTask.soluble {G : Met} {D : District} {span : ℝ} {t : Task} {J : ℕ}
    (ht : SimpleTask G D t) (hg : Ground G D span) (hj : 0 < J) :
    Soluble G D span t J := /-impl-/ by
  -- Endpoint gauges satisfy the shrink hypothesis.
  let l := t.1.1
  let r := t.1.2
  let k := l.sketch 0 0
  let τ := l.time
  let q := ratio l r
  let C := setup τ hg hj
  have h₁ : l.Raw G := ht.left.toRaw
  have h₂ : r.Raw G := ht.right.toRaw
  have hg' (x) : TemporalAt 1 G x :=
    (Flowing.good (.of_regular hg.regular.choose_spec) x).of_le (by decide)
  have cl : c l τ = 1 := by simp [c, τ]
  have hp : 0 < k := h₁.future
  have hp' : 0 < r.sketch 0 0 := h₂.future
  have hq : 0 < q := Real.sqrt_pos.2 (div_pos hp hp')
  have he : r.sketch 0 0 * q^2 = k := by
    rw [show q = Real.sqrt (k / r.sketch 0 0) from rfl,
      Real.sq_sqrt (div_pos hp hp').le]
    field_simp
  have hd : c r τ * q < 1 := by
    have h : Real.exp (t.1.2.time - t.1.1.time) = (c r τ)⁻¹ := by
      rw [c, ← Real.exp_neg, neg_sub]
    exact (lt_inv_mul_iff₀ (Boundary.cp _ _)).mp (by rw [mul_one, ← h]; exact ht.shrink)
  have m : Mark k 1 (Boundary.slope G l τ) := by
    simpa [cl] using! Boundary.mark h₁ (hg' _) τ zero_lt_one
  have m' := Boundary.mark h₂ (hg' _) τ hq
  rw [he] at m'
  obtain ⟨f, h, surj⟩ := C.full ht.time hp m m' (fun _ => hd)
  -- Translate the response back into the task certificate.
  obtain ⟨F, U, p, g, eq, clear⟩ := h.reach
  have in_eq (w) : l.changeIn G τ w = port 1 (Boundary.slope G l τ) w := by
    rw [Boundary.change h₁ (hg' _), cl]; rfl
  have pf (x) : taskProbe G τ t (tip F) x = probe f x := by
    change align t.2 (r.changeOut G τ (tip F x.1 (l.changeIn G τ _))) = _
    rw [in_eq, eq, ht.scalar]
    exact Boundary.out h₂ (hg' _) τ hq _
  refine ⟨τ, row F, U, probe f, ?_, ?_, ?_, h.front, surj⟩
  · rw [ht.left.line, ht.right.line]
    exact p.mono fun p => p.restrict (fun _ _ => id) (fun _ _ _ e => (ht.time.ne e).elim)
  · intro a y z ha hy hz
    apply clear ha _ hz
    rw [← in_eq]
    exact Cv.post (hy.post horizontal.continuous.continuousAt)
      (l.changeIn G τ).continuous.continuousAt
  · have hi : Reg ⊤ (fun x => (x.1, l.changeIn G τ (horizontal x.2))) (0 : Tests C.J × X 3) :=
      Reg.id.fst.pair ((Reg.id.snd.clm horizontal).clm _)
    refine (((hi.chain (g _)).clm (r.changeOut G τ)).clm (align t.2)).congr_fun ?_
    intro s x
    cases s with
    | now => rfl
    | top => exact pf x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
