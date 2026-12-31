module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shield.FundingEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shield.Shelf
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
import OAI.Analysis.Fourier.RectangularTorus.Periodize

/-!
# Attaching warehouses by holomorphic feedback

General attachment argument; the only storage premises are a priori
bounds for the passive passenger, in ambient scenarios. Throughout
one scenario we are transporting by the full active wind there.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Metric
open scoped ContDiff FastVector
namespace VorticityPreparation.LocalizedVorticity.Shield
open Transport
open Chamber (ViscousTheory)
open scoped Finance FastVorticity FastNormed

section

open Filter
open scoped Topology

variable {c : Caps} {S : MotionSchedule} {A B : Set R3} {e : Env} {f g : VF}
  {u v m s w : ℝ}

abbrev veer (c : Caps) (W : ℝ → VF) : ℝ → VF := fun t => biotSavart c.L (W t)

/-- Storage estimates in a single scenario. -/
structure Carried (c : Caps) (S : MotionSchedule) (B : Set R3)
    (u v m s w : ℝ) (W : ℝ → VF) : Prop where
  through : ∀ t ∈ S.I, Through c.L m s w (W t)
  gentle : Gentle B (1 / 4 * u) (1 / 4 * v) S.I (veer c W)

structure Offer (c : Caps) (S : MotionSchedule) (A B : Set R3) (e : Env)
    (f g : VF) (u v m s w : ℝ) : Prop where
  stage : Stage c S A
  closed : IsClosed B
  base : e.Regular c.toRoom S.I
  cargo : WellField c.L g
  speed : 0 ≤ u
  grad : 0 ≤ v
  busy : ∀ e', e.Bias c.toRoom S.I B u v e' → Busy c S A e' f
  cost : ∀ e', Busy c S A e' f → Carried c S B u v m s w (probe c.toRoom S e' f g)

namespace Offer

/-! ## Closure of bias charges -/

theorem grad_limit {F : ℕ → VF}
    (hF : ∀ n, Differentiable ℝ (F n))
    (hl : ∀ x, Tendsto (F · x) atTop (𝓝 (f x)))
    (hb : ∀ n, ∀ y ∈ A, ‖fderiv ℝ (F n) y‖ ≤ m)
    {x} (hx : A ∈ 𝓝 x) : ‖fderiv ℝ f x‖ ≤ m := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hx
  let M : NNReal := ⟨m, (norm_nonneg _).trans (hb 0 x (mem_of_mem_nhds hx))⟩
  apply norm_fderiv_le_of_lipschitzOn ℝ (C := M) (ball_mem_nhds x hr)
  intro y hy z hz
  apply le_of_tendsto' ((hl y).edist (hl z))
  intro n
  exact (convex_ball x r).lipschitzOnWith_of_nnnorm_fderiv_le (C := M)
    (fun _ _ => hF n _) (fun _ hy => hb n _ (sub hy)) hy hz

section

variable [KernelTheory] {w : ℝ → VF}

theorem focus {ws : ℕ → ℝ → VF}
    (hL : 0 < c.L) (hB : IsClosed B)
    (hws : ∀ n, CxPer ∞ c.L (ws n) S.I)
    (hw : CxPer ∞ c.L w S.I)
    (hl : Converges S.a S.b ws w)
    (h : ∀ n, Gentle B u v S.I (veer c (ws n))) :
    Gentle B u v S.I (veer c w) := by
  have htend t (ht : t ∈ S.I) x :
      Tendsto (fun n => veer c (ws n) t x) atTop (𝓝 (veer c w t x)) := by
    exact (Flux.bs_tendsto hL (fun n => ((hws n).slice t ht).of_le (by decide))
      ((hw.slice t ht).of_le (by decide)) (hl t ht)).tendsto_at x
  have diff t (ht : t ∈ S.I) n := (well_bs ((hws n).slice t ht) hL).diff
  exact {
    speed := fun _ ht x => le_of_tendsto' (htend _ ht x).norm (fun n => (h n).speed _ ht x)
    grad := fun hs ht hst x => grad_limit (diff _ ht)
      (htend _ ht) (fun n y _ => (h n).grad hs ht hst y) univ_mem
    far := fun hs ht hst x hx => grad_limit (diff _ ht)
      (htend _ ht) (fun n y hy => (h n).far hs ht hst y hy) (hB.isOpen_compl.mem_nhds hx) }

end

/-! ## Feedback model -/

variable [Wallet c] (h : Offer c S A B e f g u v m s w)
include h

local notation "r" => c.toRoom
local notation "ok" => e.Bias r S.I B u v

omit [Wallet c] in
theorem center : ok e :=
  (Env.Bias.refl h.base).weaken h.speed h.grad

variable [KernelTheory] [Chamber.ViscousTheory]

theorem feedback :
    Feedback r S e B u v (fun d => run r S d f) (f + g) (gainMax c) (1 / 4) :=
  have he := h.busy _ h.center
  have p {d} (hd : ok d) := (h.busy _ hd).prefix h.stage
  have hr := (p h.center).ride
  have hf : WellField c.L f := hr.start ▸ hr.slice hr.course.left
  have hb {d} (hd : ok d) t ht := ((h.busy _ hd).through t ht).size
  {
    pos := hr.course.pos
    le := h.stage.le
    score := (p h.center).H
    base := h.base
    visc := ⟨_, _, he.breeze.shine.near⟩
    speed := h.speed
    grad := h.grad
    datum := hf.add h.cargo
    reg hd := (p hd).reg.cxRPer (p hd).L isCompact_Icc
    bound := ⟨_, fun _ hd => hb hd⟩
    gain hd := (h.busy _ hd).gain
    hol hm hol := (RunPrefix.disk isOpen_ball (fun _ hz => p (hm hz))
      (fun _ hz => (h.busy _ (hm hz)).breeze.shine.near)
      (fun _ hz => (h.busy _ (hm hz)).breeze.speed)
      (fun _ hz => hb (hm hz)) hol (fun _ => differentiableOn_const _)).2.1
    tiny := by norm_num
    small := le_rfl
    charge {d} hd := (h.cost _ (h.busy _ hd)).gentle.congr (by
      intro t ht
      change biotSavart _ (probe r S d f (f + g) t - _) = biotSavart _ _
      rw [(p hd).probe_add hf h.cargo ht, ← (p hd).agree ht, add_sub_cancel_left])
  }

/-! ## Reconstructing a scenario -/

theorem attach :
    ∃ d, ok d ∧ Attachment c S e d f g m s w := by
  by_cases hg : g = 0
  · subst g
    have he := h.busy _ h.center
    have zero {t} (ht : t ∈ S.I) := (he.prefix h.stage).probe_zero ht
    refine ⟨e, h.center, fun _ => rfl, (add_zero f).symm ▸ he.plays, ?_,
      fun t ht => ?_, fun t ht => ?_, (h.cost _ he).through⟩
    · rw [add_zero]; exact eqOn_refl ..
    · rw [zero ht, add_zero, add_zero]
    · rw [zero ht, biotSavart_zero, sub_self]
  let V := wind r S e (f + g)
  let W := run r S e (f + g)
  let P := probe r S e (f + g) g
  let d := e.blow (veer c P)
  have hf := h.feedback
  have hL := hf.pos
  have hr : Ride c.L d.ν V S.a S.b (f + g) W := hf.arrive.1
  have hp : Ride c.L d.ν V S.a S.b g P := hr.course.ride h.cargo
  -- Charge the veer by approximation.
  have hd : ok d := by
    apply h.base.bias_blow ((hp.reg.biotSavart hL).cxRPer hL isCompact_Icc)
      (fun t ht => (well_bs (hp.reg.slice t ht) hL).div) hL
    obtain ⟨ds, hx, lim⟩ := hf.approximate h.cargo
    have hs n := h.busy _ (hx n)
    exact (focus hL h.closed
      (fun n => (((hs n).prefix h.stage).test h.cargo).reg)
      hp.reg lim (fun n => (h.cost _ (hs n)).gentle)).weaken
        (by pay [h.speed]) (by pay [h.grad])
  -- Remove the passenger. The remainder solves the active problem in d.
  have hq : Ride c.L d.ν V S.a S.b f (W - P) :=
    add_sub_cancel_right f g ▸ hr.sub hp
  have eq : EqOn (induced c.L (S.drift d) (W - P)) V S.I := by
    intro t ht
    change (_ + (e.w t + biotSavart c.L (P t))) + biotSavart c.L (W t - P t) = (_ + e.w t) + _
    rw [biotSavart_sub (hr.slice ht).cont (hp.slice ht).cont (.inl hL),
      ← add_assoc, add_assoc (_ + e.w t), add_comm (biotSavart c.L _), sub_add_cancel]
  have same : EqOn (run r S d f) (W - P) S.I :=
    (Chamber.eq_chamber hL hf.le hr.course.vis
      ((S.drift_regular hL hf.score hd.regular).of_le (by decide))
      .zero hq.reg₂ (hq.congr eq).pde hq.start).symm
  have wind_eq : EqOn (wind r S d f) V S.I := by
    intro t ht
    change _ + biotSavart c.L (run r S d f t) = _
    rw [same ht]
    exact eq ht
  have probe_eq : EqOn (probe r S d f g) P S.I := (hp.congr wind_eq).eq_move.symm
  refine ⟨_, hd, fun hz => (hg hz).elim, hr.toAdvects, wind_eq.symm,
    fun t ht => ?_, fun t ht => ?_, (h.cost _ (h.busy _ hd)).through⟩
  · rw [same ht, probe_eq ht, Pi.sub_apply, sub_add_cancel]
  · rw [probe_eq ht]; exact add_sub_cancel_left ..

end Offer

end

open scoped Accounts

/-!
# Impulse bound for stacks of storage tokens

The tokens are fields in label space. Trimming restricts to small
balls. We also take a small compact impulse for each trimmed field,
just using the sup norm. This gives joint estimates on the velocity,
without loss from the number of tokens, if the enlarged balls are
disjoint in label space. When passing to physical space we use
one-form transport of this impulse.
-/

section

open _root_.MeasureTheory

/-- Badge budgets. -/
abbrev mark (c : Caps) := c.V ^ (-0.7556 : ℝ)
abbrev brim (c : Caps) := c.V ^ (-0.72 : ℝ)
abbrev draft (c : Caps) := c.V ^ (-1.41 : ℝ)

abbrev ring (d : Port) (R : ℝ) := closedBall d.center (20 * R * d.h)

/-- Periodic impulse, controlling a single token or a stack.
Everything here is in label space; Z describes the zones occupied
in the periodicity box. -/
structure Sheet (c : Caps) (Z : Set R3) (f p : VF) (err : ℝ) : Prop where
  per : SpatiallyPeriodic 1 c.L p
  near : SupLe (f - curl p) err
  spot : ∀ x ∈ perBox c.L, ‖p x‖ ≤ c.V ^ (-1.42 : ℝ) ∧
    ‖curl p x‖ ≤ c.V ^ (-0.75 : ℝ) ∧ (x ∉ Z → p x = 0 ∧ curl p x = 0)

variable {c : Caps} [hW : Wallet c] {d : Port} {R : ℝ} {f : VF}

theorem Token.sheet [ImpulseTheory] (h : Token c d R f (mark c))
    (hd : Shape c d R) :
    ∃ p, Sheet c (ring d R) f p (tiny c) := by
  have hc := hd.center
  have hh := hd.h
  have hr := hd.rad
  let u := d.extract (4 * R) f
  have hu : IsPacket (4 * R) u := h.packet hd
  have hs := d.raw_sol hu.toSol
  have hb := h.sup hd
  have supp : Function.support (d.raw u) ⊆ closedBall d.center (d.h * (4 * R)) :=
    fun _ hx => le_of_not_gt fun he => hx (Port.raw_zero hd.pos hu.supp he)
  obtain ⟨p, hp⟩ := exists_impulse (by pay [hh, hr])
    (hs.smooth.of_le (by decide)) hs.div supp (fun _ => hb _)
  have zone : Function.support p ⊆ ring d R := fun _ hx =>
    closedBall_subset_closedBall (by pay [hh, hr]) (hp.support (subset_closure hx))
  have disk : Function.support p ⊆ closedBall 0 (c.L / 4) := by
    refine zone.trans (closedBall_subset_closedBall' ?_)
    rw [dist_zero_right]
    pay [hh, hr, hc]
  have hL : 0 < c.L := by pay []
  have le4 : c.L / 4 < c.L / 2 := by pay []
  have curl_eq : curl (periodize c.L p) = d.packet c.toRoom u := by
    rw [curl_periodize hL le4 disk, hp.curl_eq]
    rfl
  refine ⟨_, ⟨contDiff_periodize hL le4 disk hp.smooth, isPer_periodize _ _⟩,
    ?_, fun x hx => ?_⟩
  · rw [curl_eq]
    exact (h.reassemble hd).mono (by pay [])
  · rw [curl_eq, periodize_of_mem hL le4 disk hx]
    refine ⟨(hp.bound x).trans (by pay [hh, hr, hW.impulse]),
      (hd.fits_wide.sup_pack hu.supp hb x).trans (by pay []), fun he => ?_⟩
    refine ⟨by_contradiction (fun hn => he (zone hn)), hd.fits_wide.pack_eq_zero_box
      hu.supp hx (lt_of_le_of_lt ?_ (not_le.mp he))⟩
    change d.h * _ ≤ _
    pay [hh, hr]

variable {ι : Type} {B : Board ι}

abbrev zones (B : Board ι) := ⋃ i, ring (B.port i) (B.rad i)

abbrev dust (c : Caps) := c.V ^ (-4 : ℝ)

theorem stack [ImpulseTheory] [Fintype ι] {g : ι → VF}
    (hB : B.Apart) (hok : B.OK c)
    (ht : ∀ i, Token c (B.port i) (B.rad i) (g i) (mark c)) :
    ∃ p, Sheet c (zones B) (∑ i, g i) p (dust c) := by
  choose p hp using fun i => (ht i).sheet (hok.shape i)
  have eq : curl (∑ i, p i) = ∑ i, curl (p i) := by
    funext x
    rw [Finset.sum_apply, Finset.sum_fn]
    exact curl_op.sum fun i _ => (hp i).per.smooth.differentiable one_ne_zero x
  refine ⟨∑ i, p i, ?_, ?_, ?_⟩
  · rw [Finset.sum_fn]
    exact ⟨ContDiff.sum (fun i _ => (hp i).per.smooth), IsPer.sum (fun i _ => (hp i).per.per)⟩
  · rw [eq, ← Finset.sum_sub_distrib]
    refine (SupLe.sum fun i _ => (hp i).near).mono ?_
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    pay [hok.card]
  · intro x hx
    have h i := (hp i).spot x hx
    rw [eq, Finset.sum_apply, Finset.sum_apply]
    by_cases hit : x ∈ zones B
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hit
      have off j (hj : j ≠ i) := (h j).2.2 fun he =>
        (hB i j (Ne.symm hj)).not_ge ((dist_triangle_left ..).trans (add_le_add hi he))
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => (off j hj).1),
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => (off j hj).2)]
      exact ⟨(h i).1, (h i).2.1, fun n => (n hit).elim⟩
    · have off i := (h i).2.2 fun he => hit (mem_iUnion.mpr ⟨i, he⟩)
      rw [Finset.sum_eq_zero fun i _ => (off i).1,
        Finset.sum_eq_zero fun i _ => (off i).2, norm_zero]
      exact ⟨by pay [], by pay [], fun _ => ⟨rfl, rfl⟩⟩

/-! ## Physical velocity -/

abbrev Glows (c : Caps) := Through c.L (brim c) (draft c) (draft c)

theorem impulse [ImpulseTheory] {p : VF}
    (hc : SpatiallyPeriodic 1 c.L p) (hb : SupLe p (c.V ^ (-1.415 : ℝ)))
    (hs : SupLe (curl p) (brim c / 2)) :
    Through c.L (brim c / 2) (draft c / 2) (draft c / 2) (curl p) := by
  have hL : 0 < c.L := by pay []
  refine ⟨hs, fun x => ?_, (WeakSize.of_curl hL hc.per hc.smooth).mono ?_⟩
  · refine (biotSavart_curl_value hc.smooth (.inl ⟨hL, by linarith⟩)
      (by pay [] : 0 < c.L / c.V) (by pay [] : _ ≤ c.L)
      (fun y _ => hb y) (fun y _ => hs y)).trans ?_
    rw [div_div_cancel₀ hL.ne']
    pay [hW.direction]
  · have h := norm_setIntegral_le_of_norm_le_const (f := fun x => ‖p x‖)
      (volume_perBox_lt_top c.L) (fun x _ => (norm_norm _).trans_le (hb x))
    rw [real_volume_perBox hL] at h
    pay [h]

variable {S : MotionSchedule} {A badge Z : Set R3} {F G : Motion} {t : ℝ} {p : VF}

theorem box_sup {m} (hG : Rail c S G) (hp : IsPer c.L f)
    (h : ∀ y ∈ perBox c.L, ‖f (G t y)‖ ≤ m) :
    SupLe f m :=
  on_box t hG.per (hp.comp (‖·‖ ≤ m)) h

theorem Sheet.glows [ImpulseTheory]
    (h : Sheet c Z (pullVec (G t) f) p (dust c))
    (hG : Rail c S G) (hf : SpatiallyPeriodic 0 c.L f) :
    Glows c f := by
  let q := pullOne (G.symm t) p
  have hq : SpatiallyPeriodic 1 c.L q :=
    ⟨G.symm.contDiff_pullOne t h.per.smooth, hG.per.symm.pullOne t h.per.per⟩
  have eq : pullVec (G t) (curl q) = curl p := by
    unfold q
    rw [Motion.curl_pullOne _ _ h.per.smooth, G.pullVec_pullVec_symm]
  have hd : SupLe (f - curl q) (c.V ^ (-3 : ℝ)) := by
    refine box_sup (t := t) hG (hf.per.sub hq.per.curl) fun x _ =>
      (hG.push t _ x).trans ?_
    rw [pullVec_sub, eq]
    pay [h.near x]
  have hs : SupLe (curl q) (brim c / 2) := by
    refine box_sup (t := t) hG hq.per.curl fun x hx => (hG.push t _ x).trans ?_
    rw [eq]
    pay [(h.spot x hx).2.1]
  have hb : SupLe q (c.V ^ (-1.415 : ℝ)) := by
    refine box_sup (t := t) hG hq.per fun x hx => (G.symm.norm_pullOne ..).trans ?_
    rw [G.D_symm_apply, G.symm_apply_apply]
    pay [(h.spot x hx).1, hG.B t x]
  have hc := (contDiff_curl hq.smooth (by simp : 0 + 1 ≤ (1 : ℕ∞ω))).continuous
  exact ((impulse hq hb hs).perturb (by pay []) hf.smooth.continuous hc hd).mono
    (by pay []) (by pay [c.kernel_fee]) (by pay [])

theorem within (hF : Follows c S A F) (hok : B.OK c) (hb : Band c badge B)
    {z} (hz : ‖z‖ ≤ 1) {y} (hy : y ∈ perBox c.L) (h : y ∈ zones B) :
    F t y + z ∈ badge := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  apply hb.contains i
  have hr := hF.radial t y hy
  have he := abs_norm_sub_norm_le (F t y + z) (F t y)
  rw [add_sub_cancel_left] at he
  have hd : dist y (B.port i).center ≤ 1 :=
    (mem_closedBall.mp hi).trans (by pay [hok.rad i, hok.h i])
  rw [dist_eq_norm] at hd
  have diff := (abs_norm_sub_norm_le ..).trans hd
  have cost := (abs_sub_le ..).trans (add_le_add hr diff)
  exact ((abs_sub_le ..).trans (add_le_add (he.trans hz) cost)).trans (by norm_num)

theorem Sheet.away
    (h : Sheet c (zones B) (pullVec (F t) f) p (dust c))
    (hF : Follows c S A F)
    (hok : B.OK c) (hb : Band c badge B)
    (hf : IsPer c.L f) {x} (hx : x ∉ badge) (y) (hy : dist y x ≤ 1) :
    ‖f y‖ ≤ c.V ^ (-2 : ℝ) := by
  let z := x - y
  have hz : ‖z‖ ≤ 1 := (dist_eq_norm x y).symm.trans_le ((dist_comm x y).trans_le hy)
  let P a := a + z ∉ badge → ‖f a‖ ≤ c.V ^ (-2 : ℝ)
  have hp : IsPer c.L P := by
    intro i a
    unfold P
    rw [hf i, add_right_comm _ _ z]
    simp only [hb.periodic i]
  have hg := hF.toRail
  refine on_box t hg.per hp (fun a ha far => ?_) y (by simpa [z])
  have off : a ∉ zones B := fun hn => far (within hF hok hb hz ha hn)
  have d := h.near a
  rw [Pi.sub_apply, ((h.spot a ha).2.2 off).2, sub_zero] at d
  exact (hg.push ..).trans (by pay [d])

end

/-! # Paying for attachment -/

section

variable {ι : Type} [Fintype ι]

namespace Warehouse

variable {c : Caps} [hW : Wallet c] {S : MotionSchedule} {A badge : Set R3}
  {B : Board ι} {α : ι → ℂ} {x : ι → VF} {m δ : ℝ} {e : Env} {f : VF}
  (hs : Stage c S A) (hb : Busy c S A e f)

local notation "X" => probe c.toRoom S e f (B.load c α x)

theorem cargo (h : Warehouse c A B α x m) : WellField c.L (B.load c α x) :=
  h.ok.loose.well h.has _

include hs hb

variable [ImpulseTheory] [Chamber.ViscousTheory]

theorem manifest (h : Warehouse c A B α x m) {t} (ht : t ∈ S.I) :
    ∃ g : ι → VF, X t = ∑ i, g i ∧
      (∀ i, SupLe (g i) (c.V ^ (10 : ℝ) * m)) ∧
      ∀ i, Token c (B.port i) (B.rad i) (pullVec (companionFrame c S A t) (g i)) m := by
  have stock i := hb.stock hs (h.spare i) ((h.has i).smul _) (h.bound i)
  refine ⟨_, ?_, fun i => (stock i).1.through t ht, fun i => (stock i).2 t ht⟩
  rw [Board.load_eq]
  simp only [← Port.packet_smul]
  exact (hb.prefix hs).probe_sum
    (fun i _ => (h.spare i).well ((h.has i).smul _)) ht

theorem dark (h : Warehouse c A B α x (δ * c.V ^ (-100 : ℝ))) (hd : 0 < δ) :
    let a := δ * c.V ^ (-70 : ℝ)
    Carried c S ∅ δ δ a a a X := by
  intro a
  have sup t (ht : t ∈ S.I) : SupLe (X t) (δ * c.V ^ (-80 : ℝ)) := by
    obtain ⟨g, eq, b, _⟩ := h.manifest hs hb ht
    rw [eq]
    refine (SupLe.sum fun i _ => b i).mono ?_
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    pay [h.ok.card, hd]
  have thru t (ht : t ∈ S.I) : Through c.L a a a (X t) :=
    (Through.of_sup (by pay []) (sup t ht)).mono
      (by pay [hd]) (by pay [hd, c.kernel_fee]) (by pay [hd])
  have grad {s t} (h0 : s ∈ S.I) (ht : t ∈ S.I) (hst : s < t) (y) :
      ‖fderiv ℝ (veer c X t) y‖ ≤ 1 / 4 * δ * linger (t - s) :=
    hb.global_grad hs ((hb.prefix hs).test h.cargo) sup (by pay [hd]) h0 ht hst y
  exact ⟨thru, (fun t ht => (thru t ht).speed.mono (by pay [hd])), grad,
    fun h0 ht hst y _ => grad h0 ht hst y⟩

variable (h : Warehouse c A B α x (mark c)) (ha : B.Apart)
include h ha

theorem bands (band : Band c badge B) :
    Carried c S badge (c.V ^ (-1.1 : ℝ)) (c.V ^ (-0.5 : ℝ))
      (brim c) (draft c) (draft c) X := by
  have hr := (hb.prefix hs).test h.cargo
  have hF := hs.frame
  have sheet {t} (ht : t ∈ S.I) :
      ∃ p, Sheet c (zones B) (pullVec (companionFrame c S A t) (X t)) p (dust c) := by
    obtain ⟨g, eq, _, stock⟩ := h.manifest hs hb ht
    rw [eq, pullVec_sum]
    exact stack ha h.ok stock
  have per {t} (ht : t ∈ S.I) := (hr.reg.slice t ht).of_le bot_le
  have thru t (ht : t ∈ S.I) : Glows c (X t) :=
    let ⟨_, hp⟩ := sheet ht
    hp.glows hF.toRail (per ht)
  have size t ht := (thru t ht).size
  refine ⟨thru, (fun t ht => (thru t ht).speed.mono (by pay [])), ?_, ?_⟩
  · exact hb.global_grad hs hr size (by pay [])
  · intro s t h0 ht hst y hy
    obtain ⟨_, hp⟩ := sheet ht
    have off := hp.away hF h.ok band (hr.slice ht).per hy
    have short := hb.grad hs hr h0 ht hst
      (by pay [] : 0 < c.proxyRad) (by pay [])
      (fun z hz => off z ((mem_closedBall.mp hz).trans (by pay [])))
      (fun t ht => (thru t ht).size.mono (by pay []))
    have long := (hW.projection.jet (per ht) (thru t ht).weak
      1 y trivial).fderiv_le (by pay []) le_rfl
    have diff (r : ℝ) (hr' : 0 < r) : DifferentiableAt ℝ (biotSavart r (X t)) y :=
      (contDiff_biotSavart (hr.slice ht).smooth (.inl hr')).differentiable (by decide) y
    rw [Caps.project, fderiv_sub (diff _ (by pay [])) (diff _ (by pay []))] at long
    change ‖fderiv ℝ (biotSavart c.L (X t)) y‖ ≤ _
    unfold linger at *
    refine (norm_le_norm_sub_add _ (fderiv ℝ (biotSavart c.proxyRad (X t)) y)).trans ?_
    pay [sub_pos.mpr hst, short, long]

end Warehouse

end

/-! ## Conclusions -/

variable [ImpulseTheory] [Chamber.ViscousTheory]

public theorem Wallet.kit (c : Caps) [h : Wallet c] : Kit c := by
  refine ⟨interior, fun hs hb _ _ _ ha => outer hs hb ha, h.projection, save,
    fun hs hb hp hu hm => (hb.stock hs hp hu hm).1, ?_, ?_⟩
  · intro ι _ S A e f δ B α x hs he hd hw busy
    let := Fintype.ofFinite ι
    exact Offer.attach ⟨hs, isClosed_empty, he, hw.cargo, hd.le, hd.le, busy,
      fun _ hb => hw.dark hs hb hd⟩
  · intro ι _ S A e f badge B α x hs he hw ha band busy
    let := Fintype.ofFinite ι
    exact Offer.attach ⟨hs, band.closed, he, hw.cargo, by pay [], by pay [], busy,
      fun _ hb => hw.bands hs hb ha band⟩

end VorticityPreparation.LocalizedVorticity.Shield

end

end OAI.MathematicalPhysics.NavierStokes
