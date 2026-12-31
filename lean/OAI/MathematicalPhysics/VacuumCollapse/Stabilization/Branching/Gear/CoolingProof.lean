module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear.HeatProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.RackProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.WaveEscape
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.WC
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Geometry.Manifold.PartitionOfUnity
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear

open scoped Names

open_stabilization_methods

/-!
# Paying for torus rays, cooling and renewal

Implementation of `TurnAPI`, `BandedLaw` and `CoolingAPI` (Ha–He; see Cooling).
Complete chamber trapping modulo lattice is honest complete trapping,
by the one-way rims; this gives an ordinary lift on which one can stay
within the chamber and use the sharp transport bounds. Also a local
version along fixed directions requiring jet agreement only on the ray
itself. For renewal the actual torus symbol need only match on bridge
footprints to transfer chamber geometry.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Gear

open _root_.Filter _root_.Set SmoothBranching.Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.He SmoothBranching.WJ
open SmoothBranching.Micro hiding ray
open Branching.Micro hiding ray

local notation "Fields " I:arg => ℝ → WC 3 I
local notation "Coeffs " I:arg => Ground (LC I ℝ)

section

variable {I : Type} [Fintype I] {w : Fields I} {g : Met} {K : Set (V 3)}
  {s t P ν : ℝ} {z y : Phase}

omit [Fintype I] in
lemma backdrop_tx (w : Fields I) (t x) : backdrop w (tx t x) = ((w t).a x)⁻¹ := by
  simp [backdrop, topPart]

lemma backdrop_regular (h : WC.Region univ 200000 w) (z : V 4) :
    Bichar.Regular (backdrop w) z := by
  have k : Bichar.Regular (backdrop w) (tx (z 0) (sp z)) :=
    h.regular (by decide) trivial _
  simpa using k

lemma backdrop_ray (h : WC.Region univ 200000 w) (hz : z.2 ≠ 0) :
    Micro.ray (He.ham w) s z t = ray (backdrop w) s z t :=
  h.ray_bichar (by decide) trivial hz trivial

namespace Reel
open SmoothBranching.Gear.Reel

variable (hw : Reel P w)
include hw

lemma hamilton : Hamilton univ 1 (He.ham w) :=
  (hw.region.of_le (show 1 + 1 ≤ _ from by decide)).hamilton le_rfl false

lemma rate_path [DecidableEq I] (j) : HPath univ 1 0 (rate w j) :=
  (hw.region.of_le (show 1 + 1 ≤ _ from by decide)).path_rate j false

lemma lives (hz : z.2 ≠ 0) : Lives (backdrop w) s z t :=
  hw.region.lives (by decide) trivial hz trivial

lemma nz (hz : z.2 ≠ 0) : (Micro.ray (He.ham w) s z t).2 ≠ 0 :=
  hw.hamilton.ray_ne trivial hz trivial

lemma lattice (k : Λ 3) (s x) :
    backdrop w (tx s (x + grid k)) = backdrop w (tx s x) := by
  rw [backdrop_tx, backdrop_tx, WC.a, WC.a, hw.region.per trivial x k]

lemma sky_ray (hz : z.2 ≠ 0) (he : sky y = sky z) :
    sky (Micro.ray (He.ham w) s y t) = sky (Micro.ray (He.ham w) s z t) := by
  obtain ⟨r, hr, k, rfl⟩ := (sky_eq_iff hz).mp he
  have hd : (dilPhase r z).2 ≠ 0 := smul_ne_zero hr.ne' hz
  rw [hw.hamilton.ray_deck trivial hd trivial k,
    hw.hamilton.ray_dil trivial hz trivial hr, sky_deck, sky_dil _ hr]

lemma sky_amp [DecidableEq I] (j) (hz : z.2 ≠ 0) (he : sky y = sky z) :
    rayAmp (He.ham w) (rate w j) s y t = rayAmp (He.ham w) (rate w j) s z t := by
  obtain ⟨r, hr, k, rfl⟩ := (sky_eq_iff hz).mp he
  have hd : (dilPhase r z).2 ≠ 0 := smul_ne_zero hr.ne' hz
  rw [hw.hamilton.amp_deck (hw.rate_path j) trivial hd trivial k,
    hw.hamilton.amp_dil (hw.rate_path j) trivial hz trivial hr]

lemma ray_period (hz : z.2 ≠ 0) (s t) :
    Micro.ray (He.ham w) s z t =
      Micro.ray (He.ham w) (s + P) z (t + P) := by
  refine hw.hamilton.ray_eq (γ := fun u => Micro.ray (He.ham w) (s + P) z (u + P))
    isPreconnected_univ Subset.rfl ?_ trivial hz (Micro.ray_self ..) trivial
  intro u _
  have e : He.ham w (u + P) = He.ham w u := by rw [He.ham, He.ham, hw.period]
  rw [← e]
  exact ((hw.hamilton.ray_deriv trivial hz trivial).comp_add_const u P).hasDerivWithinAt

lemma rate_period [DecidableEq I] (j) : Function.Periodic (rate w j) P := by
  intro u
  have hd : Ground.dt w (u + P) = Ground.dt w u := by
    funext x
    rw [Ground.dt, Ground.dt, ← deriv_comp_add_const]
    simp_rw [hw.period _]
  rw [rate, rate, hw.period, hd]

lemma amp_period [DecidableEq I] (j) (hz : z.2 ≠ 0) (s t) :
    rayAmp (He.ham w) (rate w j) s z t =
      rayAmp (He.ham w) (rate w j) (s + P) z (t + P) := by
  refine hw.hamilton.amp_eq (hw.rate_path j) trivial hz trivial
    (g := fun u => rayAmp (He.ham w) (rate w j) (s + P) z (u + P)) ?_ (rayAmp_self ..)
  intro u _
  rw [hw.ray_period hz, ← hw.rate_period j u]
  exact ((hw.hamilton.amp_deriv (hw.rate_path j) trivial hz trivial).comp_add_const u P).hasDerivWithinAt

lemma forward (hz : z.2 ≠ 0) (n : ℕ) :
    (hop P (He.ham w))^[n] z = Micro.ray (He.ham w) 0 z (n * P) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hn : (hop P (He.ham w) z).2 ≠ 0 := hw.nz hz
    rw [Function.iterate_succ_apply, ih hn, hw.ray_period hn, zero_add,
      hop, hw.hamilton.ray_ray trivial hz trivial trivial,
      Nat.cast_succ, add_mul, one_mul]

lemma back (hz : z.2 ≠ 0) (n : ℕ) :
    (hopBack P (He.ham w))^[n] z = Micro.ray (He.ham w) 0 z (- (n : ℝ) * P) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hn : (hopBack P (He.ham w) z).2 ≠ 0 := hw.nz hz
    rw [Function.iterate_succ_apply, ih hn, hopBack,
      hw.hamilton.ray_ray trivial hz trivial trivial, hw.ray_period hz 0, zero_add]
    rw [Nat.cast_succ, neg_mul, neg_mul, add_mul, one_mul, neg_add, add_assoc, neg_add_cancel, add_zero]

lemma haul_eq [DecidableEq I] (j) (hz : z.2 ≠ 0) (n : ℕ) :
    haul P (He.ham w) (rate w j) z n =
      rayAmp (He.ham w) (rate w j) 0 z (n * P) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hn : (hop P (He.ham w) z).2 ≠ 0 := hw.nz hz
    rw [haul_cons, ih hn, hw.amp_period j hn, zero_add, hop, pay]
    rw [hw.hamilton.amp_amp (hw.rate_path j) trivial hz trivial trivial,
      Nat.cast_succ, add_mul, one_mul]

lemma pay_pow [DecidableEq I] (j) (hz : z.2 ≠ 0)
    (he : sky (hop P (He.ham w) z) = sky z) (n : ℕ) :
    pay P (He.ham w) (rate w j) z ^ n = haul P (He.ham w) (rate w j) z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (hop P (He.ham w) z).2 ≠ 0 := hw.nz hz
    rw [pow_succ, ih, haul_cons, hw.haul_eq j hz, hw.haul_eq j hn, hw.sky_amp j hz he]

/-! ## Centering the lift -/

lemma center (hz : z.2 ≠ 0) (hb : Basin (backdrop w) K) (hs : z.1 ∈ K)
    (ht : sky (ray (backdrop w) s z t) ∈ inflate K) :
    (ray (backdrop w) s z t).1 ∈ K := by
  obtain ⟨-, k, hk⟩ := sky_mem_inflate_iff.mp ht
  have e := hb.no_shift (hw.lives hz) (hw.lattice k) hs hk
  have hk0 : k = 0 := by_contra fun h => e.not_ge (one_le_norm_grid h)
  simpa [hk0] using hk

lemma seam {E : Set Sky} (h : Trapped P (He.ham w) E z) (n : ℤ) :
    sky (Micro.ray (He.ham w) 0 z (n * P)) ∈ E := by
  obtain ⟨m, rfl|rfl⟩ := Int.eq_nat_or_neg n
  · simpa [hw.forward h.nz] using h.forward m
  · simpa [hw.back h.nz] using h.back m

lemma captive (hp : 0 < P) (hb : Basin (backdrop w) K)
    {E : Set Sky} (he : E ⊆ inflate K)
    (hz : z.2 ≠ 0) (hs : z.1 ∈ K)
    (h : ∀ n : ℤ, sky (ray (backdrop w) 0 z (n * P)) ∈ E) :
    Captive P (backdrop w) K E z := by
  refine ⟨hb.all ?_ ?_, h⟩
  · intro u
    obtain ⟨n, hn⟩ := exists_int_lt (u / P)
    exact ⟨_, (lt_div_iff₀ hp).mp hn, hw.lives hz, hw.center hz hb hs (he (h n))⟩
  · intro u
    obtain ⟨n, hn⟩ := exists_int_gt (u / P)
    exact ⟨_, (div_lt_iff₀ hp).mp hn, hw.lives hz, hw.center hz hb hs (he (h n))⟩

lemma backdrop_lifts' (hp : 0 < P) (hb : Basin (backdrop w) K) :
    Lifts P w (backdrop w) K := by
  intro E he z h
  obtain ⟨y, ⟨hs, hy⟩, e⟩ := he h.mem
  change rad y.2 = 1 at hy
  have hn := rad_pos_iff.mp (hy.symm ▸ zero_lt_one)
  refine ⟨y, hy, e.symm, hw.captive hp hb he hn hs (fun n => ?_), fun n => ?_⟩
  · rw [← backdrop_ray hw.region hn, hw.sky_ray h.nz e]
    exact hw.seam h n
  · rw [hw.forward h.nz, ← backdrop_ray hw.region hn, hw.sky_ray h.nz e]

end Reel

namespace Rotates
open SmoothBranching.Gear.Rotates

variable (hw : Rotates P K g w) (hg : Zephyr P ν g K)
include hw hg

lemma ray_eq' (hz : Through g (sp ⁻¹' K) s z t) :
    Micro.ray (He.ham w) s z t = ray g s z t :=
  (backdrop_ray hw.region hz.lives.start.2).trans (hz.conformal_closure
    (by rw [hg.basin.closure_sp])
    (fun x _ => backdrop_regular hw.region x) (hw.conformal hg)).2.1

lemma conformal' (x : V 4) (hx : sp x ∈ K) :
    ∃ r : ℝ, 0 < r ∧ g x = r • backdrop w x := by
  obtain ⟨r, hr, e⟩ := hw.conformal hg x hx
  exact ⟨_, inv_pos.mpr hr, by rw [e, inv_smul_smul₀ hr.ne']⟩

lemma stays' (hn : z.2 ≠ 0) (hz : z.1 ∈ K)
    (ht : sky (Micro.ray (He.ham w) s z t) ∈ inflate K) :
    Through g (sp ⁻¹' K) s z t := by
  have hb := hw.basin hg
  rw [backdrop_ray hw.region hn] at ht
  have through := hb.through (hw.toReel.lives hn) hz (hw.toReel.center hn hb hz ht)
  exact (through.conformal_closure (by rw [hb.closure_sp]) hg.reg (hw.conformal' hg)).1

lemma lifts' : Lifts P w g K := by
  intro E he z h
  obtain ⟨y, hy, e, hc, f⟩ :=
    hw.toReel.backdrop_lifts' (zero_lt_one.trans_le hg.one) (hw.basin hg) he h
  have tr (t) := (hc.through t).conformal (isOpen_interior.preimage continuous_sp)
    (fun x hx => hg.reg x (interior_subset hx))
    (fun x hx => hw.conformal' hg x (interior_subset hx))
  refine ⟨y, hy, e, ⟨fun t => (tr t).1, fun n => ?_⟩, fun n => ?_⟩
  · rw [(tr _).2]
    exact hc.seam n
  · rw [(tr _).2, f n]

end Rotates

/-! ## Paying for haul -/

variable {l : Coeffs I} {v : ℝ}

omit [Fintype I] in
lemma JetPair.matchLC {x : V 4} (h : JetPair w l x) :
    WC.MatchLC w l.uncurry x :=
  ⟨h.value, h.jet, congrFun h.lower⟩

namespace Rated
open SmoothBranching.Gear.Rated

variable [DecidableEq I] (hr : Rated P K g l v) (hg : Zephyr P ν g K)
include hr hg

lemma met_regular (x : V 4) (hx : sp x ∈ interior K) :
    Bichar.Regular (LC.met l.uncurry) x := by
  refine regular_met (hg.reg x (interior_subset hx)) ?_
  exact mem_of_superset (continuous_sp.continuousAt (mem_interior_iff_mem_nhds.mp hx))
    (fun y hy => hr.principal y hy)

lemma met_conf (x : V 4) (hx : sp x ∈ interior K) :
    ∃ r : ℝ, 0 < r ∧ LC.met l.uncurry x = r • g x := by
  rw [LC.met, hr.principal x (interior_subset hx)]
  exact symbol_inv (hg.reg x (interior_subset hx)).sliced

lemma met_ray (hz : Through g (sp ⁻¹' interior K) s z t) :
    Through (LC.met l.uncurry) (sp ⁻¹' interior K) s z t ∧
      ray (LC.met l.uncurry) s z t = ray g s z t :=
  hz.conformal (isOpen_interior.preimage continuous_sp)
    (hr.met_regular hg) (hr.met_conf hg)

variable (hw : Reel P w)
include hw

/-- Matching along a segment identifies transport through the chamber. -/
lemma through_pay (hz : Through g (sp ⁻¹' interior K) s z t)
    (he : ∀ u ∈ uIcc s t, JetPair w l (tx u (ray g s z u).1)) :
    Micro.ray (He.ham w) s z t = ray g s z t ∧
      ∀ j, rayAmp (He.ham w) (rate w j) s z t =
        Real.exp (-Real.log (mult g s z t) * (j - 1/2)) •
          (LC.transportHalf l.uncurry s z t).map Complex.ofReal := by
  obtain ⟨hm, e⟩ := hr.met_ray hg hz
  have m : ∀ u ∈ uIcc s t, WC.MatchLC w l.uncurry
      (tx u (ray (LC.met l.uncurry) s z u).1) := by
    intro u hu
    rw [(hr.met_ray hg (hz.sub hu)).2]
    exact (he u hu).matchLC
  refine ⟨(hw.region.ray_lc (by decide) trivial trivial hm.lives m).trans e, fun j => ?_⟩
  refine (hw.region.amp_lc_shift (by decide) trivial trivial hm.lives m j).trans ?_
  rw [e, show rad (ray g s z t).2 / rad z.2 = (mult g s z t)⁻¹ from by rw [mult, inv_div],
    Real.rpow_def_of_pos (inv_pos.mpr hz.lives.mult_pos), Real.log_inv]

lemma handoff {E : Set Sky} (hc : Captive P (backdrop w) K E z)
    (he : ∀ t, JetPair w l (tx t (ray (backdrop w) 0 z t).1)) :
    Captive P g K E z ∧ ∀ t, ray (backdrop w) 0 z t = ray g 0 z t := by
  have hm (t) : tx t (ray (backdrop w) 0 z t).1 ∈ sp ⁻¹' interior K :=
    (hc.through t).mem t right_mem_uIcc
  have hn := (hc.through 0).lives.start.2
  have eq (t) : Micro.ray (fun u => (w u).p false) 0 z t = ray (backdrop w) 0 z t :=
    backdrop_ray hw.region hn
  have met (t) : Lives (LC.met l.uncurry) 0 z t ∧
      ray (LC.met l.uncurry) 0 z t = ray (backdrop w) 0 z t := by
    obtain ⟨hl, m⟩ := hw.region.along_lc (l := l.uncurry)
      (by decide) (mem_univ 0) (mem_univ t) hn
      (fun u _ => eq u ▸ hr.met_regular hg _ (hm u))
      (fun u _ => eq u ▸ (he u).matchLC)
    rw [← eq t]
    exact ⟨hl, (hw.region.ray_lc (by decide) trivial trivial hl m).symm⟩
  have through (t) : Through g (sp ⁻¹' interior K) 0 z t := by
    apply (through_conformal (isOpen_interior.preimage continuous_sp)
      (fun x hx => hg.reg x (interior_subset hx))
      (hr.met_regular hg) (hr.met_conf hg)).mp
    exact ⟨(met t).1, fun u _ => by rw [(met u).2]; exact hm u⟩
  have e (t) := (met t).2.symm.trans (hr.met_ray hg (through t)).2
  exact ⟨⟨through, fun n => by rw [← e]; exact hc.seam n⟩, e⟩

lemma haul_bound (hy : ∀ t, Through g (sp ⁻¹' interior K) 0 y t)
    (he : ∀ t, JetPair w l (tx t (ray g 0 y t).1))
    (hz : z.2 ≠ 0) (hzy : sky z = sky y)
    (j δ D : ℝ)
    (h : ∀ n : ℕ, -Real.log (mult g 0 y (n * P)) * (j - 1/2) ≤ D + δ * n * P) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖haul P (He.ham w) (rate w j) z n‖ ≤ C * Real.exp ((v + δ) * n * P) := by
  obtain ⟨C, hc⟩ := hr.thermal
  refine ⟨Real.exp D * C, fun n => ?_⟩
  have hp := zero_le_one.trans hg.one
  have through := hy (n * P)
  have therm := hc _ _ _ (mul_nonneg (Nat.cast_nonneg n) hp) (hr.met_ray hg through).1
  rw [sub_zero] at therm
  rw [hw.haul_eq j hz, ← hw.sky_amp j hz hzy.symm,
    (hr.through_pay hg hw through (fun t _ => he t)).2 j, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _),
    Matrix.norm_map_eq _ _ Complex.norm_real]
  refine (mul_le_mul (Real.exp_le_exp.mpr (h n)) therm
    (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
  rw [add_mul, add_mul, ← mul_assoc v, Real.exp_add, Real.exp_add]
  exact le_of_eq (by ring)

end Rated

theorem cold_aux [DecidableEq I] (hg : Zephyr P ν g K)
    (hr : Rated P K g l v) (hw : Realizes P K l w)
    {j α : ℝ} (ha : v + ν * |j - 1/2| < α) :
    Cold P w j (inflate K) α := by
  refine ⟨compact_inflate hg.basin.compact, fun {z} hz => ?_⟩
  obtain ⟨y, -, hzy, hy, -⟩ := (hw.rotates hr).lifts' hg Subset.rfl hz
  obtain ⟨D, hd⟩ := mild_iff.mp hg.mild
  refine ⟨_, ha, hr.haul_bound hg hw.toReel hy.through
    (fun t => hw.jet ((hy.through t).mem t right_mem_uIcc)) hz.nz hzy
    _ _ (D * |j - 1/2|) (fun n => ?_)⟩
  have h := hd _ _ _ ((hy.through (n * P)).mono (preimage_mono interior_subset))
  rw [sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans hg.one))] at h
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)

lemma sky_normed (z : Phase) : sky (normed z) = sky z := by
  obtain ⟨r, hr, e⟩ := exists_rescale z
  rw [e]
  exact sky_dil _ hr

variable {k : ℝ}

lemma Loop.nz (hz : Loop P g z k) : z.2 ≠ 0 :=
  (hz.through 0).lives.start.2

lemma Loop.repeatMult (hz : Loop P g z k) (hg : Zephyr P ν g disk)
    (n : ℕ) :
    Bichar.mult g 0 z (n * P) = Real.exp (n * P * k) := by
  have per : Bichar.shift P g = g := funext hg.period
  induction n with
  | zero => simp [mult_self g 0 hz.nz]
  | succ n ih =>
    have step := mult_shift P g 0 z (n * P)
    rw [per, ih, zero_add] at step
    rw [Nat.cast_succ, add_mul, one_mul,
      ← (hz.through P).lives.mult_p_comp (hz.through (n * P + P)).lives,
      hz.fixed, hz.mult, ← step, add_mul, Real.exp_add, mul_comm]

theorem Loop.rate' [DecidableEq I] (hz : Loop P g z k) (hg : Zephyr P ν g disk)
    (hr : Rated P disk g l v) (hw : Reel P w)
    (hj : ∀ t, JetPair w l (tx t (ray g 0 z t).1))
    {j α : ℝ} (ha : v - k * (j - 1/2) < α) :
    Rate P (He.ham w) (rate w j) α z := by
  have he : sky (hop P (He.ham w) z) = sky z := by
    rw [hop, (hr.through_pay hg hw (hz.through P) (fun t _ => hj t)).1]
    exact (sky_normed _).symm.trans (congrArg sky hz.fixed)
  rw [sub_eq_add_neg v] at ha
  refine ⟨hz.nz, he, _, ha, ?_⟩
  simp_rw [hw.pay_pow j hz.nz he]
  apply hr.haul_bound hg hw hz.through hj hz.nz rfl _ _ 0
  intro n
  rw [hz.repeatMult hg, Real.log_exp]
  exact le_of_eq (by ring)

/-! ## Damping -/

namespace Rack.Baffled
open SmoothBranching.Gear.Rack SmoothBranching.Gear.Rack.Baffled

variable {r : Rack} {θ : Turf} {d : Damp}
  (hb : r.Baffled θ P g d) (hw : Rotates P disk g w)
include hb hw

lemma reference :
    d.Baffle P (3 * θ.Λ) (fun t => (w t).a) {y | Continuous y ∧ y ∈ r.paths g} := by
  obtain ⟨δ,hδ,h⟩ := hb.margin
  apply h
  · intro t _ x hx _ hd
    have hm : x ∈ disk :=
      (hb.pad x hx (subset_tsupport _ hd)).le.trans (by norm_num)
    have he : (w t).a x = symbol (g (tx t x)) := by
      simpa [topPart] using hw.principal (tx t x) (by rwa [sp_tx])
    rwa [he, dist_self]
  · exact fun y hy => ⟨hy.1.continuousOn, y, hy.2, fun _ _ => by simpa⟩

lemma damp_rate [DecidableEq I] (hg : Zephyr P ν g disk)
    (hz : z ∈ r.bridges g) (hl : Loop P g z 0)
    {j α : ℝ} (hr : Rate P (He.ham w) (rate w j) α z) :
    Rate P (He.ham w) (d.full w j) (α - 3 * θ.Λ) z := by
  have hc : Continuous (Micro.ray (He.ham w) 0 z) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (hw.toReel.hamilton.ray_deriv trivial hr.nz trivial).continuousAt
  refine (hb.reference hw).rate hb.good hw.toReel.regular (zero_le_one.trans hg.one)
    hr ⟨hc.fst, ?_⟩ (fun _ _ => ⟨hw.toReel.nz hr.nz, hc.continuousAt⟩)
    ((hw.toReel.hamilton.cont_along (hw.toReel.rate_path j) trivial hr.nz).mono (subset_univ _))
  obtain ⟨n, hn, rfl⟩ := hz
  refine ⟨n, hn, funext fun t => ?_⟩
  rw [hw.ray_eq' hg ((hl.through t).mono (preimage_mono interior_subset))]

end Rack.Baffled

public theorem turn_provider : TurnAPI where
  backdrop_lifts := Reel.backdrop_lifts'
  lifts := Rotates.lifts'
  ray_eq hw hg _ _ _ hz := hw.ray_eq' hg hz
  stays hw hg _ _ _ hn hz ht := hw.stays' hg hn hz ht
  cold hg _ _ hr hw _ _ ha := cold_aux hg hr hw ha
  loop_rate hz hg _ _ hr hw hj _ _ ha := hz.rate' hg hr hw hj ha
  eta_nonneg hb hw _ ht _ hz := (hb.reference hw).nonneg hb.good hw.toReel.regular ht hz

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Gear.turn_provider

/-! ## Blockwise estimate -/

public theorem banded_provider [EAlg.Reduced.TransportAPI] : BandedLaw where
  sharp h hg hn hv hv' _ hw := by
    obtain ⟨C,hc,hs⟩ := sharp_transport h hg hn hv'
    refine ⟨C,hc, fun s z t ht => ?_⟩
    let : ThermalLaw := thermalLaw
    have hr := (ThermalLaw.rated h hg hn hv hv').1
    obtain ⟨e, pay⟩ := hr.through_pay hg hw.toReel ht (fun u hu => hw.jet (ht.mem u hu))
    rw [e, pay, sub_self, mul_zero, Real.exp_zero, one_smul]
    exact hs ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Gear.banded_provider

end

open SmoothBranching.Ultra

variable {I : Type} [Fintype I] {w : Fields I} {l : Coeffs I}
    {P κ : ℝ} {src : Phase} {θ : Turf} {r : Rack} {g : Met}
    {e : Enclosure} {E : Set Sky} {z y : Phase} {v j α : ℝ}

/-! ## Capturing landings -/

lemma Reel.fixed_lands (hw : Reel P w) (hl : Lands P (He.ham w) z y) (hn : y.2 ≠ 0) :
    sky (hop P (He.ham w) y) = sky y := by
  have hd : Descends (fun x => sky (hop P (He.ham w) x)) := by
    refine ⟨fun {x} hx => ?_, fun hx he => hw.sky_ray hx he⟩
    have hc : ContinuousAt (fun x => ((0:ℝ), x, P)) x :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    exact (continuousAt_sky (hw.nz hx)).comp (f := hop P (He.ham w))
      ((hw.hamilton.cd_ray trivial hx trivial).continuousAt.comp (f := fun u => ((0:ℝ), u, P)) hc)
  unfold Lands at hl
  apply tendsto_nhds_unique (hd.tendsto hn hl)
  simpa only [Function.comp_def, Function.iterate_succ_apply'] using
    hl.comp (tendsto_add_atTop_nat 1)

lemma Reel.captive_fixed (hw : Reel P w) (hp : 0 < P) (hb : Basin (backdrop w) disk)
    (he : E ⊆ inflate disk)
    (hn : z.2 ≠ 0) (hz : z.1 ∈ disk)
    (hf : sky (hop P (He.ham w) z) = sky z) (hs : sky z ∈ E) :
    Captive P (backdrop w) disk E z := by
  refine hw.captive hp hb he hn hz (fun n => ?_)
  rw [← backdrop_ray hw.region hn]
  apply hw.seam
  have back : sky (hopBack P (He.ham w) z) = sky z := by
    rw [hopBack, ← hw.sky_ray hn hf, hop, hw.hamilton.ray_back trivial hn trivial]
  have all (s t) (eq : sky (Micro.ray (He.ham w) s z t) = sky z) (m : ℕ) :
      sky ((fun x => Micro.ray (He.ham w) s x t)^[m] z) ∈ E := by
    suffices sky ((fun x => Micro.ray (He.ham w) s x t)^[m] z) = sky z by rwa [this]
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hw.sky_ray hn ih, eq]
  exact ⟨hn, all _ _ hf, all _ _ back⟩

omit [Fintype I] in
lemma Enclosure.Laws.land (he : e.Laws P κ src g r)
    (hy : Captive P g disk E y)
    (lift : ∀ n : ℕ, sky ((hop P (He.ham w))^[n] z) = sky (ray g 0 y (n * P))) :
    ∃ x, (x = src ∨ x = e.sink ∨ x ∈ r.bridges g) ∧ Lands P (He.ham w) z x := by
  obtain ⟨x,hx,h⟩ := he.trapped y (fun t _ =>
    (hy.through t).mono (preimage_mono interior_subset))
  have hn : x.2 ≠ 0 := by
    rcases hx with rfl|rfl|h
    · exact he.source_loop.nz
    · exact he.sink_loop.nz
    · exact (he.bridge_loop x h).nz
  refine ⟨x,hx, ((continuousAt_sky hn).tendsto.comp h).congr (fun n => ?_)⟩
  rw [lift n, Function.comp_apply, pRay, sky_normed]

lemma sink_lt (he : e.Laws P κ src g r)
    (hj : 1/2 ≤ j) (ha : v - κ * (j - 1/2) < α) :
    v - e.k * (j - 1/2) < α :=
  lt_of_le_of_lt (sub_le_sub_left
    (mul_le_mul_of_nonneg_right he.k_gt.le (sub_nonneg.mpr hj)) _) ha

section

variable [Climate] [ClimateAPI] [EnclosureAPI]
    (hg : Warm θ P κ src g r)
include hg

lemma trimming [DecidableEq I]
    (hr : Rated P disk g l v) (hw : Reel P w) (hb : Basin (backdrop w) disk)
    (hc : IsCompact E) (hs : E ⊆ inflate disk)
    (he : ∀ z, Captive P (backdrop w) disk E z →
      ∀ t, JetPair w l (tx t (ray (backdrop w) 0 z t).1))
    (hj : 1/2 ≤ j) (ha : v - κ * (j - 1/2) < α)
    (hgap : v < α ∨ ∀ z ∈ r.bridges g, sky z ∉ E) :
    Captured P (He.ham w) (rate w j) E α := by
  obtain ⟨e, ho⟩ := hg.enclosure
  have hp := zero_lt_one.trans_le hg.zephyr.one
  refine ⟨hc, fun {z} hz => ?_⟩
  obtain ⟨y,-,-,hy, lift⟩ := hw.backdrop_lifts' hp hb hs hz
  obtain ⟨hc', eq⟩ := hr.handoff hg.zephyr hw hy (he y hy)
  obtain ⟨x,hx,h⟩ := ho.laws.land hc'
    (fun n => (lift n).trans (congrArg sky (eq _)))
  have hm := hc.isClosed.mem_of_tendsto h (.of_forall hz.forward)
  refine ⟨x, ?_, h⟩
  suffices ∃ k : ℝ, Loop P g x k ∧ v - k * (j - 1/2) < α by
    obtain ⟨k,hl,hk⟩ := this
    have hx := hw.captive_fixed hp hb hs hl.nz hl.start (hw.fixed_lands h hl.nz) hm
    refine hl.rate' hg.zephyr hr hw (fun t => ?_) hk
    rw [← (hr.handoff hg.zephyr hw hx (he x hx)).2]
    exact he x hx t
  rcases hx with rfl|rfl|hx
  · exact ⟨_, ho.laws.source_loop, ha⟩
  · exact ⟨_, ho.laws.sink_loop, sink_lt ho.laws hj ha⟩
  · have ha' := hgap.resolve_right (fun h => h x hx hm)
    exact ⟨_, ho.laws.bridge_loop x hx, by simpa⟩

lemma spiraling (he : e.OK θ P κ src g r)
    (hw : Rotates P disk g w) :
    Spiral P (He.ham w) g r src e.sink where
  lands h := by
    obtain ⟨y,-,-,hc,lift⟩ := hw.lifts' hg.zephyr Subset.rfl h
    exact he.laws.land hc lift
  lift {z n} hs ht := by
    have hn := (sky_mem_inflate_iff.mp hs).1
    obtain ⟨y, ⟨hy,hr⟩, e⟩ := hs
    change rad y.2 = 1 at hr
    rw [hw.toReel.forward hn, ← hw.toReel.sky_ray hn e] at ht
    have through := hw.stays' hg.zephyr (rad_pos_iff.mp (hr.symm ▸ zero_lt_one)) hy ht
    refine ⟨y, through, fun i hi => ?_⟩
    have hp := zero_le_one.trans hg.zephyr.one
    have hu : i * P ∈ uIcc 0 (n * P) := mem_uIcc_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hp)
    rw [hw.toReel.forward hn, ← hw.toReel.sky_ray hn e,
      hw.ray_eq' hg.zephyr (through.sub hu), pRay, sky_normed]

end

/-! ## Gusts on bridge neighborhoods -/

variable {U : Set (V 4)}

structure Window (U : Set (V 4)) (w : Fields I) (g : Met) : Prop where
  reg : WC.Region univ 200000 w
  slice : ∀ x ∈ U, Bichar.Regular g x
  matchTop : ∀ x ∈ U, topPart w x = symbol (g x)

namespace Window

variable (h : Window U w g)
include h

lemma reel : Reel 0 w := ⟨h.reg, fun _ => by simp⟩

lemma conf (x) (hx : x ∈ U) : ∃ a : ℝ, 0 < a ∧ backdrop w x = a • g x := by
  rw [backdrop, h.matchTop x hx]
  exact symbol_inv (h.slice x hx).sliced

lemma ray_eq (ho : IsOpen U) {t : ℝ} (ht : Through g U 0 z t) :
    Micro.ray (He.ham w) 0 z t = ray g 0 z t :=
  (backdrop_ray h.reg ht.lives.start.2).trans
    (ht.conformal ho (fun x _ => backdrop_regular h.reg x) h.conf).2

lemma ham_eq (k : Λ 3) {t : ℝ} (hz : tx t (z.1 + grid k) ∈ U) :
    Bichar.ham (g (tx t (z.1 + grid k))) z.2 = He.ham w t z := by
  obtain ⟨a, ha, e⟩ := h.conf _ hz
  refine Eq.trans ?_ (h.reg.p_bichar (mem_univ t) z).symm
  change _ = Bichar.ham (backdrop w _) _
  rw [← h.reel.lattice k, e, ham_scale ha]

end Window

lemma Loop.ray_fixed (hz : Loop P g z 0) : ray g 0 z P = z := by
  have hl := (hz.through P).lives
  have hr : rad z.2 = 1 := by rw [← hz.fixed]; exact hl.rad_pRay
  have k := hz.mult
  rw [mul_zero, Real.exp_zero, Bichar.mult, div_eq_one_iff_eq hl.rad_pos.ne', hr] at k
  exact (normed_eq k.symm).symm.trans hz.fixed

variable {w' : Hy (Fields I)} {g' : Hy Met}

lemma ham_convergence (ho : IsOpen U)
    (h : Window U w g) (h' : Ev (Window U w' g'))
    (ht : TendsCOn 100000 uf (@g') g U)
    {t : ℝ} (hn : z.2 ≠ 0) {k : Λ 3} (hz : tx t (z.1 + grid k) ∈ U) :
    TendsCAt 100000 uf (fun i => Function.uncurry (He.ham (@w' i)))
      (Function.uncurry (He.ham w)) (t, z) := by
  let f (p : ℝ × Phase) := tx p.1 (p.2.1 + grid k)
  have hf : ContDiffAt ℝ 100000 f (t,z) :=
    contDiffAt_fst.tx (contDiffAt_snd.fst.add contDiffAt_const)
  have hm : ∀ᶠ p in 𝓝 (t,z), f p ∈ U :=
    hf.continuousAt.tendsto.eventually (ho.eventually_mem hz)
  refine (((hf.tendsCAt.andThen (ht _ hz)).prodMk tendsCAt_snd.snd).post
    (cd_ham (h.slice _ hz).sliced hn)).congr ?_ (hm.mono fun _ hp => h.ham_eq k hp)
  exact ((tendsto_fst.eventually h').and (tendsto_snd.eventually hm)).mono
    fun _ hp => hp.1.ham_eq k hp.2

/-- Any matching window containing the bridge suffices. -/
lemma Nearby.gust (h : Nearby θ P κ src g r uf (@g'))
    (hw : WC.Region univ 200000 w) (hw' : Ev (WC.Region univ 200000 w'))
    (ho : IsOpen U) (hu : U ⊆ interior r.keep)
    (he : ∀ x ∈ U, topPart w x = symbol (g x))
    (he' : Ev (∀ x ∈ U, topPart w' x = symbol (g' x)))
    (hz : Loop P g z 0) (ht : Through g U 0 z P) :
    Gust P (He.ham w) (He.ham w') g' z := by
  have hu' := hu.trans interior_subset
  have f : Window U w g := ⟨hw, fun x hx => h.laws.regular x (hu' hx), he⟩
  have f' : Ev (Window U w' g') := by
    have hr : Ev (∀ x ∈ r.keep, Bichar.Regular g' x) :=
      h.laws.compact.eventually_all h.reg
    exact (hr.and (hw'.and he')).mono
      (fun h => ⟨h.2.1, fun x hx => h.1 x (hu' hx), h.2.2⟩)
  refine ⟨(f.ray_eq ho ht).trans hz.ray_fixed, ?_, ?_⟩
  · intro y hn hy t ht'
    replace ht' : t ∈ uIcc 0 P := mem_uIcc_of_le ht'.1 ht'.2
    obtain ⟨-,k,e⟩ := of_sky_eq (f.reel.sky_ray (s := 0) (t := t) hz.nz hy).symm
    refine ham_convergence ho f f' (fun x hx =>
      (h.tends x (hu' hx)).of_le (by decide)) (f.reel.nz hn) (k := k) ?_
    rw [← e, f.ray_eq ho (ht.sub ht')]
    exact ht.mem t ht'
  · intro y hn hy x hx
    have hxn : Ev (x.2 ≠ 0) := hx.tendsto.snd_nhds.eventually (eventually_ne_nhds hn)
    obtain ⟨e, hn, hs⟩ := near_sky_lift (a := sky x) hz.nz
      (by rw [← hy]; exact (continuousAt_sky hn).tendsto.comp hx)
      (hxn.mono (fun h => live h))
    have ht' := ht.mono hu
    have k := h.lite.tendsto_ray ht' tendsto_const_nhds hn tendsto_const_nhds
    rw [hz.ray_fixed] at k
    refine ⟨e, hn, k, ?_⟩
    have hg : Ev (Through g' U 0 e P) := by
      have hi := h.lite.eventually_through_sets ht' (W := fun _ => U) (fun t ht' =>
        tendsto_snd.eventually (ho.eventually_mem (ht.mem t ht')))
      exact (tendsto_id.prodMk ((tendsto_const_nhds.prodMk_nhds
        (hn.tendsto.prodMk_nhds tendsto_const_nhds)))).eventually hi
    refine (hg.and (hs.and f')).mono (fun h => ⟨h.2.1.symm, ?_⟩)
    rw [hop, ← h.2.2.ray_eq ho h.1]
    exact h.2.2.reel.sky_ray h.1.lives.start.2 h.2.1.symm

lemma WarmLaws.bridge_through (h : WarmLaws θ P κ src g r)
    (hz : z ∈ r.bridges g) : Through g (interior r.keep) 0 z P := by
  obtain ⟨_, hn, rfl⟩ := hz
  exact h.runs hn

section
variable [Climate] [ClimateAPI] [EnclosureAPI] {k : Hy ℝ} {d : Damp}

lemma Weather.gust (h : Weather θ P κ src g r k g')
    (hw : Rotates P disk g w) (hw' : Ev (WC.Region univ 200000 w'))
    (he : Ev (∀ x ∈ r.keep, topPart w' x = symbol (g' x))) :
    ∀ z ∈ r.bridges g, Gust P (He.ham w) (He.ham w') g' z :=
  fun _ hz => h.nearby.gust hw.region hw' isOpen_interior Subset.rfl
    (fun x hx => hw.principal x (interior_subset (h.warm.laws.keep (interior_subset hx))))
    (he.mono (fun h x hx => h x (interior_subset hx)))
    (h.warm.bridge hz) (h.warm.laws.bridge_through hz)

/-! ## Vortex criteria -/

section
variable [VortexAPI]

lemma renewing [DecidableEq I] (h : Weather θ P κ src g r k g')
    (hr : Rated P disk g l v) (hv : v ≤ 1)
    (hw : Realizes P disk l w)
    (hw' : Ev (WC.Region univ 200000 w'))
    (he : Ev (∀ z ∈ r.keep, topPart w' z = symbol (g' z)))
    (hj : 1/2 ≤ j) (ha : v - κ * (j - 1/2) < α)
    (hd : d.Good P)
    (hk : Ev (k = 0) ∨ Ev (1 ≤ k) ∧ r.Baffled θ P g d) :
    Law P w d k ∧ Renew P w j (inflate disk) α d k w' := by
  obtain ⟨e,ho⟩ := h.warm.enclosure
  have rot := hw.rotates hr
  have rate' {z : Phase} {c b} (hz : Loop P g z c) (hb : v - c * (j - 1/2) < b) :
      Rate P (He.ham w) (rate w j) b z :=
    hz.rate' h.warm.zephyr hr hw.toReel
      (fun t => hw.jet ((hz.through t).mem t right_mem_uIcc)) hb
  have bridge (z) (hz : z ∈ r.bridges g) :=
    rate' (b := 3/2) (h.warm.bridge hz)
      (by rw [zero_mul, sub_zero]; exact hv.trans_lt (by norm_num))
  obtain ⟨R,c,D,a,hc,hal,hD⟩ := VortexAPI.build h ho
    (spiraling h.warm ho rot) (h.gust rot hw' he)
    (rate' ho.laws.source_loop ha)
    (rate' ho.laws.sink_loop (sink_lt ho.laws hj ha))
    bridge
  rcases hk with hk | ⟨hk,hb⟩
  · exact ⟨⟨hd,.inl hk⟩, _,_,_,_,_,_,hc,hal,
      .inl ((hk.and hD).mono (fun h => h.2.1 h.1))⟩
  let : TurnAPI := turn_provider
  refine ⟨hb.law rot hk, _,_,_,_,_,_,hc,hal,
    .inr ⟨(hk.and hD).mono (fun h => ⟨h.1,h.2.2⟩), fun z hz => ?_⟩⟩
  exact (hb.damp_rate rot h.warm.zephyr hz (h.warm.bridge hz) (bridge z hz)).mono
    (by linarith only [h.warm.laws.large])

lemma exact_vortex {J : Type} [Fintype J] [DecidableEq J]
    (hg : Warm θ P κ src g r) (he : e.OK θ P κ src g r)
    (hw : Rotates P disk g w) {f : ℝ → Phase → Matrix J J ℂ}
    (hi : Rate P (He.ham w) f α src)
    (hj : Rate P (He.ham w) f α e.sink)
    (hb : ∀ z ∈ r.bridges g, Rate P (He.ham w) f (3/2) z) :
    ∃ R c a, Channel P (He.ham w) f (inflate disk) R (r.bridges g) c α ∧
      Aligned P (He.ham w) (r.bridges g) c θ.Λ 0 (He.ham w) a := by
  have h := hg.weather 0
  have gust := h.gust hw (w' := w) (.of_forall hw.region)
    (.of_forall (fun x hx => hw.principal x (interior_subset (hg.laws.keep hx))))
  obtain ⟨R,c,D,a,hc,hal,hD⟩ := VortexAPI.build h he (spiraling hg he hw) gust hi hj hb
  refine ⟨_,_,_,hc, { hal with
      nonneg := .of_forall le_rfl
      tiny := tendsto_const_nhds
      step := fun {_} hn hz {x} hx => ((hal.step hn hz (x := x) hx).and hD).mono (fun h => ?_) }⟩
  rw [← h.2.1 rfl]
  exact h.1

end

end

/-! ## One bridge

If the actual symbol is prescribed only near this one bridge,
modify a metric locally to recover a suitable nearby geometry on all
rack footprints. No detuning condition needed for this criterion.
-/

namespace Patch

def factor (M : Mat 4 4) : ℝ := (-(M⁻¹) 0 0)⁻¹

lemma factor_cd {M : Mat 4 4} (h : Sliced M) :
    ContDiffAt ℝ 200000 factor M := by
  have hi : ContDiffAt ℝ 200000 (fun M => M⁻¹) M :=
    contDiffAt_id.matrix_inv h.det_ne
  have he : ContDiffAt ℝ 200000 (fun M => M⁻¹ 0 0) M := by fun_prop
  exact he.neg.inv (neg_pos.mpr h.inv_neg).ne'

lemma factor_symbol {M : Mat 4 4} (h : Sliced M) :
    factor M • (symbol M)⁻¹ = M := by
  unfold factor symbol
  rw [mat_inv_real_smul,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_ne),
    inv_inv, inv_smul_smul₀ (neg_pos.mpr h.inv_neg).ne']

def edit (χ : V 4 → ℝ) (g : Met) (w v : Fields I) : Met :=
  fun x => g x + χ x • factor (g x) • (backdrop v x - backdrop w x)

variable {χ : V 4 → ℝ}

lemma matchTop {v : Fields I} (hv : WC.Region univ 200000 v)
    {x : V 4} (hs : Sliced (g x)) (hx : χ x = 1)
    (he : topPart w x = symbol (g x)) :
    topPart v x = symbol (edit χ g w v x) := by
  obtain ⟨_,h⟩ := hv.hyp (mem_univ (x 0))
  have hp : 0 < factor (g x) := inv_pos.mpr (neg_pos.mpr hs.inv_neg)
  rw [edit, hx, one_smul, smul_sub, backdrop, backdrop, he, factor_symbol hs,
    add_sub_cancel, symbol_smul _ hp, symbol, topPart,
    h.inv_inv, h.time, neg_neg, inv_one, one_smul]

lemma nearby (h : WarmLaws θ P κ src g r)
    (hw : Reel P w) (hw' : Ev (WC.Region univ 200000 w'))
    (ht : TendsCOn 200000 uf (fun i => topPart (@w' i)) (topPart w) U)
    (hc : ContDiff ℝ 200000 χ)
    (h₀ : ∀ᶠ x in 𝓝ˢ Uᶜ, χ x = 0) :
    Nearby θ P κ src g r uf (fun i => edit χ g w (@w' i)) := by
  let gi (i) := edit χ g w (@w' i)
  have ht' (x) (hx : x ∈ r.keep) : TendsCAt 200000 uf gi g x := by
    by_cases hu : x ∈ U
    · have hd : (topPart w x).det ≠ 0 := by
        have k := hw.region.det_dual (mem_univ (x 0)) (sp x)
        rw [WC.spDual_tx] at k
        exact k
      have b := (ht x hu).post (contDiffAt_id.matrix_inv hd)
      have f := (factor_cd (h.regular x hx).sliced).comp x (h.cd x hx)
      refine ((h.cd x hx).tendsCAt.add (hc.contDiffAt.tendsCAt.smul
        (f.tendsCAt.smul (b.sub b.contDiffAt.tendsCAt)))).congr
        (.of_forall (fun _ => rfl)) ?_
      exact .of_forall (fun _ => by simp)
    · refine (h.cd x hx).tendsCAt.congr ?_ (.of_forall (fun _ => rfl))
      filter_upwards [tendsto_snd.eventually
        (h₀.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hu)))] with y hy
      unfold gi; rw [edit, hy, zero_smul, add_zero]
  refine ⟨h, ht', fun x hx => ?_⟩
  have hs : ∀ᶠ y in uf ×ˢ 𝓝 x, Sliced (gi y.1 y.2) := by
    apply (ht' x hx).tendsto.eventually_sliced (h.regular x hx).sliced
    filter_upwards [tendsto_fst.eventually hw',
      tendsto_snd.eventually (h.regular x hx).sliced_near] with y hv hy
    exact hy.isSymm.add ((((backdrop_regular hv _).sliced.isSymm.sub
      (backdrop_regular hw.region _).sliced.isSymm).smul _).smul _)
  obtain ⟨A,hA,B,hB,e⟩ := mem_prod_iff.mp hs
  filter_upwards [(ht' x hx).eventually_contDiffAt (k := 2) (by decide) (by decide),
    tendsto_fst.eventually hA, tendsto_snd.eventually (eventually_eventually_nhds.mpr hB)]
    with y hc ha hb
  exact ⟨hc, hb.mono (fun z hz => e (show (y.1,z) ∈ A ×ˢ B from ⟨ha,hz⟩))⟩

end Patch

lemma localized [Climate] [ClimateAPI] [EnclosureAPI] [VortexAPI] [DecidableEq I]
    (hg : Warm θ P κ src g r)
    (hz : z ∈ r.bridges g)
    (hr : Rated P disk g l v) (hv : v ≤ 1)
    (hw : Reel P w)
    (hj : ∀ t : ℝ, JetPair w l (tx t (ray g 0 z t).1))
    (hw' : Ev (WC.Region univ 200000 w'))
    (ho : IsOpen U)
    (hu : Through g U 0 z P)
    (he : ∀ x ∈ U, topPart w x = symbol (g x))
    (ht : TendsCOn 200000 uf (fun i => topPart (@w' i)) (topPart w) U)
    (j α : ℝ) (d : Damp) (k : Hy ℝ) :
    Renew P w j {sky z} α d k w' := by
  have hl := hg.bridge hz
  have rate : Rate P (He.ham w) (rate w j) (3/2) z :=
    hl.rate' hg.zephyr hr hw hj (by rw [zero_mul, sub_zero]; exact hv.trans_lt (by norm_num))
  let S := (fun t => tx t (ray g 0 z t).1) '' uIcc 0 P
  have hc : IsCompact S :=
    isCompact_uIcc.image_of_continuousOn (fun t ht => (continuousAt_id.tx
      (hu.lives.sub ht).deriv.continuousAt.fst).continuousWithinAt)
  obtain ⟨χ,h₀,h₁,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ (V 4)) (n := 200000)
    ho.isClosed_compl hc.isClosed
    (disjoint_left.mpr (fun x hx ⟨t,ht,e⟩ => hx (e ▸ hu.mem t ht)))
  let g' : Hy Met := Patch.edit χ g w w'
  have hn : Nearby θ P κ src g r uf (@g') :=
    Patch.nearby hg.laws hw hw' ht χ.contMDiff.contDiff h₀
  have gust : Gust P (He.ham w) (He.ham w') g' z := by
    refine hn.gust hw.region hw' ((ho.inter isOpen_interior).inter
      (isOpen_interior (s := {x | χ x = 1}))) (fun _ hx => hx.1.2)
      (fun x hx => he x hx.1.1) ?_ hl ⟨hu.lives, fun t ht =>
        ⟨⟨hu.mem t ht, (hg.laws.bridge_through hz).mem t ht⟩, ?_⟩⟩
    · exact hw'.mono (fun h x hx => Patch.matchTop h
        (hg.laws.regular x (interior_subset hx.1.2)).sliced
        (show x ∈ {x | χ x = 1} from interior_subset hx.2) (he x hx.1.1))
    · exact mem_interior_iff_mem_nhds.mpr
        (h₁.filter_mono (nhds_le_nhdsSet (show _ ∈ S from ⟨t,ht,rfl⟩)))
  obtain ⟨_,_,hc,ha⟩ := VortexAPI.single hg hz hn.tends hn.reg gust rate α
  exact ⟨_,_,_,_,_,_,hc,ha,.inl (.of_forall rfl)⟩

public theorem cooling_provider [Climate] [ClimateAPI] [EnclosureAPI] [VortexAPI] :
    CoolingAPI where
  trim hg _ _ hr _ hw hb _ hc hs he _ _ hj ha hgap :=
    trimming hg hr hw hb hc hs he hj ha hgap
  spiral hg _ he _ hw := spiraling hg he hw
  renew h _ _ hr hv _ hw _ hw' he _ _ hj ha _ hd hk :=
    renewing h hr hv hw hw' he hj ha hd hk
  stationary hg _ he _ hw _ _ hi hj hb := exact_vortex hg he hw hi hj hb
  single hg _ hz _ _ hr hv _ hw hj _ hw' _ ho hu he ht :=
    localized hg hz hr hv hw hj hw' ho hu he ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Gear.cooling_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear
