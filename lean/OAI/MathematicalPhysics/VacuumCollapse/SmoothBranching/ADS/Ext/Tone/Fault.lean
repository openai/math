module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Fiscal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# One-circle kernel calculation

Implementation of `QuakeTheory`. The equation for the generator
is only estimated on the cone. We will bootstrap that estimate
there after stripping the fast phase, using the fact that the
differential operator is a Poisson bracket with the Hamiltonian,
so tangent. To exploit tangency by Schwarz estimates, we first
construct an analytic retraction onto the cone. With a good estimate
for the generator, we can compute the flux by integration by parts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false

noncomputable section

section
open ZoomCalc
open OpticK
open Filter Set
open scoped Matrix

variable [Zoom]

namespace Rumble

/-! ## Common estimates -/

variable (S : Rumble)

/-- Real Hamiltonian. -/
def H (q : Phase 4) : K := form (S.B q.1) q.2 q.2

/-- Speed in the phase. -/
def rate (q : Phase 4) : K := 2 * form (S.B q.1) q.2 (S.k q.1)

def D : OH := fun q => (S.rate q : KC)

def cross (q : Phase 4) : K := form (S.B q.1) (S.k q.1) (S.k q.1)

theorem wide : Avg.Wide S.w S.zone := fun _ h => disc_subset h

theorem mem_zone : S.z ∈ S.zone := mem_disc_self

variable {S} {q : Phase 4}

theorem base (hq : q ∈ S.zone) : q.1 ∈ S.patch := ((disc_prod S.w S.z).subset hq).1

theorem pull {A T : Type} [Prices A] [Arcs A] [Reps A T] {w p} {f : K4 → A}
    (hf : Budget w p S.patch f) : Budget w p S.zone (fun q => f q.1) :=
  hf.comp (.fst .id) (fun _ _ => .fst .id) (fun _ => base)
    (fun z _ _ h => (disc_prod w z ▸ h).1)

namespace Good

variable (h : S.Good)
include h

theorem mem_cone : S.z ∈ S.cone := ⟨S.mem_zone, h.z⟩

theorem momentum : Budget S.w 0 S.zone Prod.snd := by
  refine ⟨⟨.snd .id, fun _ _ => .snd .id⟩, fun q hq => ?_⟩
  have j : High S.w (q.2 - S.z.2) := ((disc_prod S.w S.z).subset hq).2
  zprice [j, h.pos, h.mom]

theorem H_budget : Budget S.w (-S.w) S.zone S.H := by
  simpa only [add_zero, zero_add] using! (pull h.B).form h.momentum h.momentum

theorem Q_budget : Budget S.w (-S.w) S.zone S.Q := h.H_budget.ofK

theorem h_budget : Budget S.w (-S.w) S.zone S.h := by
  simpa only [add_zero, zero_add] using! ((pull h.A).form h.momentum h.momentum).ofK

theorem rate_budget : Budget S.w (-(2 * S.w)) S.zone S.rate := by
  rw [two_mul, neg_add]
  simpa only [zero_add] using!
    (Budget.const (Price.ofNat 2)).mul ((pull h.B).form h.momentum (pull h.k))

theorem D_budget : Budget S.w (-(2 * S.w)) S.zone S.D := h.rate_budget.ofK

theorem cross_budget : Budget S.w (-(3 * S.w)) S.zone S.cross := by
  rw [show -(3 * S.w) = -S.w + (-S.w + -S.w) by ring]
  exact (pull h.B).form (pull h.k) (pull h.k)

theorem rate_low (hq : q ∈ S.zone) : Low S.w (S.rate q) := by
  unfold rate
  zprice [h.clear _ hq]

theorem D_low (hq : q ∈ S.zone) : Low S.w (S.D q) := by
  unfold D
  zprice [h.rate_low hq]

theorem X_budget [ArcTheory] : Budget S.w (-S.w - S.w) S.zone (X S.H) :=
  (h.H_budget.grad_p S.wide).pair (h.H_budget.grad_x S.wide).neg

end Good

theorem H_zero (hq : q ∈ S.cone) : S.H q = 0 := (KC.ofK_eq_zero _).mp hq.2

/-! ## Retraction onto the cone

We move the momentum in direction `k`, so the equation is
quadratic with non-vanishing linear term. Use the familiar stable
form of the quadratic formula.
-/

def rad (a b c : K) : K := 1 - 4 * a * c / b ^ 2

def factor (a b c : K) : K := -2 / b / (1 + (rad a b c).sqrt)

theorem quadratic {a b c : K} (hb : b ≠ 0) (hr : 0 ≤ rad a b c) :
    let s := a * factor a b c
    a + b * s + c * s ^ 2 = 0 := by
  dsimp only [factor]
  have hn := (add_pos_of_pos_of_nonneg zero_lt_one (K.sqrt_nonneg (rad a b c))).ne'
  have eq := K.sq_sqrt hr
  generalize (rad a b c).sqrt = r at *
  unfold rad at eq
  field_simp at eq ⊢
  linear_combination a * eq

theorem denominator {r : K} (hr : r ∈ disc 0 1) :
    ExactPrice 0 (1 + r.sqrt) := by
  zprice +sign [hr]

theorem positive {r : K} (hr : r ∈ disc 0 1) : 0 < r := by
  zprice +sign [hr]

theorem rad_price {a b c : K} {w : ℝ} (hw : 0 < w) (ha : High (12*w) a)
    (hb : Low w b) (hc : Price (-(3*w)) c) : rad a b c ∈ disc 0 1 := by
  rw [mem_disc, rad, sub_sub_cancel_left]
  zprice [hw, ha, hb, hc]

theorem factor_price {a b c : K} {w : ℝ} (hb : Low w b)
    (hr : rad a b c ∈ disc 0 1) : Price (-w) (factor a b c) := by
  unfold factor
  zprice [hb, denominator hr]

variable [ArcTheory] [ElemTheory]

theorem hol_factor {X : Type} [Arcs X] {U : Set X} {a b c : X → K} {p : ℝ}
    (ha : Hol a U) (hb : Hol b U) (hc : Hol c U) (hp : ∀ x ∈ U, ExactPrice p (b x))
    (hr : ∀ x ∈ U, rad (a x) (b x) (c x) ∈ disc 0 1) :
    Hol (fun x => factor (a x) (b x) (c x)) U := by
  have r : Hol (fun x => rad (a x) (b x) (c x)) U := by
    simp only [rad, sq]
    exact .sub (.const 1) (.div (.mul (.mul (.const 4) ha) hc) (hb.mul hb)
      (fun x hx => (hp x hx).mul (hp x hx)))
  have d := (hol_sqrt ExactPrice.one.low).comp r (fun _ hx => hr _ hx)
  exact ((Hol.const (-2)).div hb hp).div ((Hol.const 1).add d)
    (fun x hx => denominator (hr x hx))

theorem Good.retract (h : S.Good) (hq : q ∈ S.cone) :
    ∃ F : Phase 4 → Phase 4,
      Hol F (disc (16*S.w) q) ∧
      MapsTo (fun x => x + S.H x • F x) (disc (16*S.w) q) S.cone := by
  let U := disc (16*S.w) q
  have wl : S.w ≤ 16*S.w := by price [h.pos]
  have include_small : U ⊆ disc S.w q := disc_anti wl
  have include_zone := include_small.trans (S.wide q hq.1)
  have small (x) (hx : x ∈ U) : High (12*S.w) (S.H x) := by
    have j := h.H_budget.jump S.wide hq.1 wl hx
    rw [H_zero hq, sub_zero] at j
    exact j.mono (by price [h.pos])
  obtain ⟨p, hp⟩ := exists_exact (h.rate_low hq.1).ne_zero
  have exact_rate (x) (hx : x ∈ U) : ExactPrice p (S.rate x) := by
    have j := h.rate_budget.jump S.wide hq.1 wl hx
    zprice [j, h.pos, hp, h.rate_low hq.1]
  have hr (x) (hx : x ∈ U) : rad (S.H x) (S.rate x) (S.cross x) ∈ disc 0 1 :=
    rad_price h.pos (small _ hx) (h.rate_low (include_zone hx))
      (h.cross_budget.value (include_zone hx))
  let f (x) := factor (S.H x) (S.rate x) (S.cross x)
  have hol : Hol f U :=
    hol_factor ((h.H_budget.hol hq.1).mono include_small)
      ((h.rate_budget.hol hq.1).mono include_small)
      ((h.cross_budget.hol hq.1).mono include_small)
      exact_rate hr
  refine ⟨fun x => (0, f x • S.k x.1),
    .pair (.const _) (hol.smul (((pull h.k).hol hq.1).mono include_small)), ?_⟩
  intro x hx
  have xz := include_zone hx
  have lo := h.rate_low xz
  constructor
  · have fp : Price (-S.w) (f x) := factor_price lo (hr x hx)
    refine S.wide x xz (add_mem_disc ?_)
    zprice [small _ hx, fp, h.k.value (base xz), h.pos]
  · change S.Q _ = 0
    simp only [Q, KC.ofK_eq_zero, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, ← mul_smul]
    rw [form_quad (h.B_symm _ (base xz))]
    exact quadratic lo.ne_zero (positive (hr x hx)).le

/-! ## Tangential estimate -/

variable {f : OH} {p : ℝ}

theorem Good.tangent (h : S.Good) (hf : Hol f S.zone)
    (hp : ∀ x ∈ S.cone, Price p (f x)) (hq : q ∈ S.cone) :
    Price (p - 18 * S.w) (difZ f q (X S.H q)) := by
  obtain ⟨F, hh, hm⟩ := h.retract hq
  let R (x) := x + S.H x • F x
  have hol : Hol R (disc (16*S.w) q) :=
    .add .id (.smul ((h.H_budget.hol hq.1).mono (disc_anti (by price [h.pos]))) hh)
  have fp := (hf.comp hol (fun _ hx => (hm hx).1)).price_difZ_disc
    (fun _ hx => hp _ (hm hx)) mem_disc_self (h.X_budget.value hq.1)
  have d : difZ R q (X S.H q) = X S.H q := by
    have ha := h.H_budget.holAt hq.1
    have hb := hh.at_disc mem_disc_self
    have he : difZ S.H q (X S.H q) = 0 := br_self ha
    rw [show R = (fun x => x + S.H x • F x) from rfl,
      HolAt.id.difZ_add (ha.smul hb), difZ_id,
      ha.difZ_smul hb, he, H_zero hq, zero_smul, zero_smul, add_zero, add_zero]
  have rq : R q = q := by simp [R, H_zero hq]
  have hfr : HolAt f (R q) := by rw [rq]; exact hf.at_disc hq.1
  rw [hfr.difZ_comp (hol.at_disc mem_disc_self), d, rq] at fp
  exact fp.mono (by price [])

/-- The tangential first jet estimate. Even if the price is only valid on
the cone, it suffices to price differentiation by the Hamilton field there. -/
theorem Good.jet_br (h : S.Good) (hf : Hol f S.zone)
    (hp : ∀ x ∈ S.cone, Jet p x f) (hq : q ∈ S.cone) :
    Jet (p - 18 * S.w) q (brC S.Q f) := by
  have a := h.H_budget.holAt hq.1
  have b := hf.at_disc hq.1
  have e : (fun x => difZ f x (X S.H x)) =ᶠ[nhdsZ q] brC S.Q f := by
    filter_upwards [a.eventually, b.eventually] with x ha hb using (brC_ofK_left ha hb).symm
  refine Jet.congr (Jet.of_dif (h.tangent hf (fun _ hx => (hp _ hx).val) hq) ?_) e
  intro v hv
  rw [difZ_difZ_field b (h.X_budget.holAt hq.1), b.difZ_comm]
  apply Price.add
  · exact h.tangent (hf.hol_difZ_const (.disc ..) v)
      (fun _ hx => (hp _ hx).dif0 (hf.at_disc hx.1) hv) hq
  · have v' := (h.X_budget.dif0 S.wide hv).value hq.1
    exact ((hp q hq).dif b v').mono (by price [h.pos])

end Rumble

namespace Rumble

/-! ## Stripping the phase

The strip is the pullback along the map that subtracts the
phase, with an anchor phase added back (so that at `z` nothing changes).
-/

variable (S : Rumble)

/-- Clock shift increment. -/
def increment (x : K4) : Clock Tick := (S.phase S.z.1 - S.phase x) • 1

/-- Stripped field. -/
def strip (F : OP Tick) : OP Tick :=
  fun z => F (z.1 + S.increment z.2.1, z.2)

theorem shifted (t : Clock Tick) (x) :
    t + S.increment x = S.back (t + S.phase S.z.1 • 1) x := by
  ext i
  simp [increment, Pulse.back, ← add_sub_assoc]

theorem central (F : OP Tick) (t) : S.strip F (t, S.z) = F (t, S.z) := by
  simp [strip, increment]

theorem tick_strip (F : OP Tick) (z) :
    tick (S.strip F) z = S.strip (tick F) z :=
  difZ_congr_line (Eventually.of_forall fun t => by
    simp [strip, add_right_comm])

variable {S} {F : OP Tick} {p : ℝ}
variable [ArcTheory]

/-- Regularity before and after stripping. -/
structure Fit (S : Rumble) (p : ℝ) (F : OP Tick) : Prop where
  budget : Budget S.c p (over S.zone) F
  hol (t) : Hol (freeze (S.strip F) t) S.zone
  periodic (q) : q ∈ S.zone → PeriodicZ (fun t => F (t, q))

omit [ArcTheory] in
theorem Good.cost (h : S.Good) : S.w ≤ S.c := by price [h.pos, h.fast, h.crude]

omit [ArcTheory] in
theorem Good.room (h : S.Good) : Avg.Wide S.c S.zone :=
  fun q hq => (disc_anti h.cost).trans (S.wide q hq)

variable {q : Phase 4}

namespace Fit

omit [ArcTheory] in
theorem holAt (hf : S.Fit p F) (hq : q ∈ S.zone) (t) :
    HolAt (freeze (S.strip F) t) q :=
  (hf.hol t).at_disc hq

omit [ArcTheory] in
theorem periodic_strip (hf : S.Fit p F) (hq : q ∈ S.zone) :
    PeriodicZ (fun t => S.strip F (t, q)) := by
  intro t k hk
  dsimp only [strip]
  rw [add_right_comm]
  exact hf.periodic q hq _ _ hk

theorem jet (hf : S.Fit p F) (h : S.Good) (hq : q ∈ S.zone) (t) :
    Jet (p - S.w) q (freeze (S.strip F) t) :=
  .of_dif ((hf.budget.value hq).mono (by price [h.pos])) fun v hv => by
    simpa only [add_zero] using
      (hf.hol t).price_difZ_disc (p := p) (fun _ hx => hf.budget.value hx) hq hv

theorem stripped (hf : S.Fit p F) (h : S.Good) :
    Budget S.c p (over S.zone) (S.strip F) := by
  refine ⟨⟨?_, ?_⟩, fun _ hx => hf.budget.value hx⟩
  · have l : LiftsOn (fun z : Clock Tick × Phase 4 => S.increment z.2.1) (over S.zone) :=
      .smul (.sub (.const _) (h.phase.lifts_disc.comp (.fst (.snd .id)) (fun _ hx => base hx)))
        (.const _)
    exact hf.budget.lifts.comp (.pair (.add (.fst .id) l) (.snd .id)) (fun _ hx => hx)
  · rintro ⟨t, q⟩ hq
    rw [disc_prod]
    apply hol_prod
    · exact fun _ _ => (hf.hol _).mono (h.room q hq)
    · intro x hx
      have hc := hf.budget.hol (x := (t + S.increment x.1, x)) (h.room q hq hx)
      refine hc.comp (.pair (.add .id (.const (S.increment x.1))) (.const x)) ?_
      rw [disc_prod]
      exact fun _ hu => ⟨by simpa only [mem_disc, add_sub_add_right_eq_sub] using hu,
        mem_disc_self⟩

end Fit

variable {f : Amplitude} {G : OP Tick}

omit [ArcTheory] in
theorem Plays.fit (b : S.Plays f G) : S.Fit (S.d - S.c) G := by
  refine ⟨b.budget, fun t => ?_, b.periodic⟩
  unfold freeze Rumble.strip
  simp only [shifted]
  exact b.strip _

omit [ArcTheory] in
theorem Fair.fit (a : S.Fair f) (h : S.Good) :
    S.Fit (S.d - S.w + -S.w) (S.wave f) := by
  constructor
  · have v : Budget S.c (S.d - S.w) (over S.zone)
        (fun z : Clock Tick × Phase 4 => f (z.1, z.2.1)) := by
      refine a.budget.comp (.pair (.fst .id) (.fst (.snd .id)))
        (fun _ _ => .pair (.fst .id) (.fst (.snd .id)))
        (fun _ hx => ⟨trivial, base hx⟩) ?_
      intro z _ y hy
      simp only [disc_prod, mem_prod] at hy ⊢
      exact ⟨hy.1, hy.2.1⟩
    exact v.mul (h.h_budget.widen h.cost).inflate
  · intro t
    unfold freeze Rumble.strip wave
    simp only [shifted]
    exact ((a.strip _).comp (.fst .id) (fun _ hx => base hx)).mul
      (h.h_budget.hol S.mem_zone)
  · intro x hx t k hk
    exact congrArg (· * S.h x) (a.periodic _ (base hx) t k hk)

/-! ### Derivative rules for the strip -/

namespace Good

variable (h : S.Good) (hq : q ∈ S.zone) {t : Clock Tick}
include h hq

theorem pull_phase :
    HolAt (fun x : Phase 4 => S.phase x.1) q :=
  (h.phase.at_disc (base hq)).comp (.fst .id)

theorem inc :
    HolAt (fun x : Phase 4 => S.increment x.1) q :=
  .smul (.sub (.const _) (h.pull_phase hq)) (.const _)

theorem inc_dif (v) :
    difZ (fun x : Phase 4 => S.increment x.1) q v = (-difZ S.phase q.1 v.1) • 1 := by
  have e : difZ (fun x : Phase 4 => S.phase x.1) q v = difZ S.phase q.1 v.1 :=
    difZ_congr_line (Eventually.of_forall fun _ => rfl)
  unfold increment
  rw [((HolAt.const _).sub (h.pull_phase hq)).difZ_smul (.const _),
    (HolAt.const _).difZ_sub (h.pull_phase hq), e,
    difZ_const, difZ_const, zero_sub, smul_zero, add_zero]

theorem strip_hol (hf : HolAt F (t + S.increment q.1, q)) :
    HolAt (freeze (S.strip F) t) q :=
  hf.comp (f := fun x : Phase 4 => (t + S.increment x.1, x))
    (.pair (.add (.const t) (h.inc hq)) .id)

theorem dif_strip (hf : HolAt F (t + S.increment q.1, q)) (v : Phase 4) :
    difZ (freeze (S.strip F) t) q v =
      difZ (freeze F (t + S.increment q.1)) q v -
        difZ S.phase q.1 v.1 • tick F (t + S.increment q.1, q) := by
  have ht := (HolAt.const t).add (h.inc hq)
  rw [dif_freeze F]
  unfold freeze strip
  dsimp only
  rw [hf.difZ_comp (f := fun x : Phase 4 => (t + S.increment x.1, x))
      (ht.pair .id),
    ht.difZ_pair .id, (HolAt.const t).difZ_add (h.inc hq),
    difZ_id, difZ_const, zero_add, h.inc_dif hq]
  have e (r : K) : ((-r) • 1, v) = (0, v) + (-r) • ((1, 0) : Clock Tick × Phase 4) :=
    Prod.ext (zero_add _).symm (by simp)
  rw [e, hf.difZ_dir_add, hf.difZ_dir_smul, neg_smul, ← sub_eq_add_neg]
  rfl

theorem dx_strip (hf : HolAt F (t + S.increment q.1, q)) (i) :
    OpticK.dx (freeze (S.strip F) t) q i =
      OpticK.dx (freeze F (t + S.increment q.1)) q i -
        ((S.r : KC) * S.k q.1 i) * tick F (t + S.increment q.1, q) := by
  unfold OpticK.dx
  rw [h.dif_strip hq hf, h.grad _ (base hq), KC.smul_def, KC.ofK_mul]

omit [ArcTheory] h hq in
theorem dp_strip :
    dp (freeze (S.strip F) t) q = dp (freeze F (t + S.increment q.1)) q :=
  funext fun _ => difZ_congr_line (Eventually.of_forall fun _ => by simp [freeze, strip])

omit h hq in
theorem probe_eq (hf : HolAt (freeze F t) q) (k : K4) :
    probe (0, k) F (t, q) = ∑ i, (k i : KC) * dp (freeze F t) q i := by
  unfold probe
  rw [difZ_eq_xp hf]
  simp [KC.smul_def]

theorem br_strip (hf : HolAt F (t + S.increment q.1, q))
    (hg : HolAt G (t + S.increment q.1, q)) :
    S.strip (Avg.br F G) (t, q) =
      Avg.br (S.strip F) (S.strip G) (t, q) +
        S.r * (probe (0, S.k q.1) (S.strip F) (t, q) * tick (S.strip G) (t, q) -
          tick (S.strip F) (t, q) * probe (0, S.k q.1) (S.strip G) (t, q)) := by
  rw [tick_strip, tick_strip, probe_eq (h.strip_hol hq hf), probe_eq (h.strip_hol hq hg)]
  rw [strip]
  simp only [Avg.br, brC]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dp_strip, dp_strip, h.dx_strip hq hf, h.dx_strip hq hg]
  simp only [strip]
  ring

end Good

/-! ### Momentum derivatives -/

section
omit [ArcTheory]

theorem poly_deriv (a b c : K) :
    HasDifZ (fun s => a + b * s + c * s^2) 0 1 b :=
  HasDifZ.congr_value
    (.add (.add (.const _) (.mul (.const _) .id)) (.mul (.const _) (.pow .id _)))
    (by simp)

theorem momentum_deriv {M : K4 → KMat 4 4} (hs : (M q.1).IsSymm) (v : K4) :
    HasDifZ (fun x : Phase 4 => (form (M x.1) x.2 x.2 : KC)) q (0, v)
      ((2 * form (M q.1) q.2 v : K) : KC) := by
  refine HasDifZ.linear (f := fun x : Phase 4 => form (M x.1) x.2 x.2) ?_
    (Algebra.linearMap K KC)
  rw [← hasDifZ_line_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, form_quad hs]
  exact poly_deriv _ _ _

theorem D_deriv (S : Rumble) (v : K4) :
    HasDifZ S.D q (0, v) ((2 * form (S.B q.1) v (S.k q.1) : K) : KC) := by
  refine HasDifZ.linear (f := S.rate) ?_ (Algebra.linearMap K KC)
  rw [← hasDifZ_line_iff]
  simp only [rate, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, form_add_smul]
  exact HasDifZ.congr_value
    (.mul (.const 2) (.add (.const _) (.mul .id (.const _)))) (by simp)

/-- Momentum derivative at the center for a wave after stripping. -/
theorem Good.wave_deriv (h : S.Good) (f : Amplitude) (v : K4) (t) :
    HasDifZ (freeze (S.strip (S.wave f)) t) S.z (0, v)
      (f (t, S.z.1) * ((2 * form (S.A S.z.1) S.z.2 v : K) : KC)) := by
  have d := (HasDifZ.const (f (t, S.z.1))).mul
    (momentum_deriv (q := S.z) (h.A_symm _ mem_disc_self) v)
  rw [zero_mul, zero_add] at d
  refine d.congr_line (Eventually.of_forall fun _ => ?_)
  simp [freeze, strip, wave, Rumble.h, increment]

/-- The derivative that produces the kernel. -/
theorem Good.response (h : S.Good) (f g : Amplitude) (t) :
    difZ (fun x =>
        S.strip (S.wave f) (t, x) * ((S.D x)⁻¹ * S.strip (S.wave g) (t, x)))
        S.z (0, S.k S.z.1) = -(2 * (f (t, S.z.1) * g (t, S.z.1)) * (S.value : KC)) := by
  have d := (h.wave_deriv f (S.k S.z.1) t).mul
    (((S.D_deriv _).inv (h.D_low S.mem_zone).ne_zero).mul (h.wave_deriv g _ t))
  refine d.difZ.trans ?_
  unfold freeze
  rw [central, central]
  simp [value, kernel, D, rate, wave, Rumble.h]
  ring

end

theorem Good.br_Q (h : S.Good) (hq : q ∈ S.zone) {t}
    (hg : HolAt G (t + S.increment q.1, q)) :
    S.strip (Avg.br (inert S.Q) G) (t, q) =
      brC S.Q (freeze (S.strip G) t) q + S.r * (S.D q * tick (S.strip G) (t, q)) := by
  have der : probe (0, S.k q.1) (S.strip (inert S.Q)) (t, q) = S.D q :=
    (momentum_deriv (h.B_symm _ (base hq)) _).difZ
  have z : tick (S.strip (inert S.Q)) (t, q) = 0 :=
    ((HasDifZ.const (x := q) (v := q) (S.Q q)).congr_line
      (Eventually.of_forall fun _ => by simp [strip, inert])).difZ
  rw [h.br_strip hq (h.Q_budget.inflate.holAt hq) hg, der, z, zero_mul, sub_zero]
  rfl

/-! ## The jet bootstrap

Rewrite the equation after stripping:

    r D tick G# = residual# − br(Q,G#) − wave#

Here `#` denotes the strip. Division is possible since D has controlled
low price (so its reciprocal also has a price bound). Compared with a
current bound on G#, the bracket costs a little, but the fast phase gives
us much more back. Thus we improve the estimate for tick G#, until
it has the size of the leading term. By periodicity, we can transfer
the improvement to G#. We run this argument in first jets on the cone.
-/

/-- When jets have a strong price bound, stripping only loses a couple
times the crude cost, assuming a budget. -/
theorem Good.strip_high (h : S.Good) (hq : q ∈ S.zone)
    (b : Budget S.c p (over S.zone) F) {r : ℝ} (hj : ∀ t, Jet r q (freeze F t)) (t) :
    Jet (r - 3 * S.c) q (freeze (S.strip F) t) := by
  have cp : 0 < S.c := h.pos.trans_le h.cost
  let s := t + S.increment q.1
  have base_jet := (hj s).mono (show r - 3 * S.c ≤ r by price [cp])
  refine ⟨base_jet.val, price_pi_iff.mpr fun i => ?_, ?_⟩
  · rw [h.dx_strip hq (b.holAt hq)]
    refine Price.sub (base_jet.dx.apply i) ?_
    have tp := b.tick_price hq (fun u => (hj u).val) (t + S.increment q.1)
    zprice [h.scale, h.k.value (base hq), tp, h.crude, h.cost]
  · rw [dp_strip]
    exact base_jet.dp

def residual (S : Rumble) (f : Amplitude) (G : OP Tick) : OP Tick :=
  Avg.br (inert S.Q) G + S.wave f

structure J (q : Phase 4) (p : ℝ) (u : OH) : Prop where
  jet : Jet p q u
  hol : HolAt u q

namespace J

variable {a b : ℝ} {u v : OH}

omit [ArcTheory] in
theorem mono (h : J q a u) (hle : b ≤ a) : J q b u :=
  ⟨h.jet.mono hle, h.hol⟩

omit [ArcTheory] in
theorem const {z : KC} (hz : Price a z) : J q a (fun _ => z) :=
  ⟨Jet.const hz, .const _⟩

theorem sub (h : J q a u) (l : J q a v) : J q a (fun x => u x - v x) :=
  ⟨h.jet.sub l.jet h.hol l.hol, h.hol.sub l.hol⟩

theorem mul (h : J q a u) (l : J q b v) : J q (a + b) (fun x => u x * v x) :=
  ⟨h.jet.mul l.jet h.hol l.hol, h.hol.mul l.hol⟩

omit [ArcTheory] in
theorem congr (h : J q a u) (eq : u =ᶠ[nhdsZ q] v) : J q a v :=
  ⟨h.jet.congr eq, h.hol.congr eq⟩

end J

namespace Good

variable (h : S.Good)
include h

theorem reciprocal (hq : q ∈ S.zone) : J q (-(5 * S.w)) (fun x => (S.D x)⁻¹) := by
  have hol := h.D_budget.holAt hq
  exact ⟨((h.D_budget.jet S.wide hq h.pos.le).inv hol (h.D_low hq)).mono (by price []),
    hol.inv (h.D_low hq).ne_zero⟩

theorem wave_jet (a : S.Fair f) (hq : q ∈ S.zone) (t) :
    J q (S.d - 3 * S.w) (freeze (S.strip (S.wave f)) t) :=
  ⟨((a.fit h).jet h hq t).mono (by price []), (a.fit h).holAt hq t⟩

variable (a : S.Fair f) (b : S.Plays f G)
include a b

theorem residual_jet (hq : q ∈ S.cone) (t) :
    J q (S.d + S.pitch) (freeze (S.strip (S.residual f G)) t) := by
  have rb : Budget S.c (S.d - 4 * S.c) (over S.zone) (S.residual f G) :=
    Budget.add
      ((((h.Q_budget.widen h.cost).inflate).bracket b.budget h.room).lower (by price [h.cost]))
      ((a.fit h).budget.lower (by price [h.pos, h.cost]))
  have j := h.strip_high hq.1 rb (fun t => b.error t q hq) t
  exact ⟨j.mono (by price [h.crude, h.pos, h.cost]), h.strip_hol hq.1 (rb.holAt hq.1)⟩

variable [ElemTheory]

/-- Given a provisional bound for G#, estimate its tick, corrected
for the leading term. -/
theorem corrected (t) (le : p ≤ S.d + S.pitch)
    (bound : ∀ x ∈ S.cone, Jet p x (freeze (S.strip G) t)) (hq : q ∈ S.cone) :
    J q (p - 23 * S.w)
      (fun x => S.r * tick (S.strip G) (t, x) + (S.D x)⁻¹ * S.strip (S.wave f) (t, x)) := by
  have bracket : J q (p - 18 * S.w) (brC S.Q (freeze (S.strip G) t)) :=
    ⟨h.jet_br (b.fit.hol t) bound hq,
      holAt_brC (h.Q_budget.holAt hq.1) (b.fit.holAt hq.1 t)⟩
  have diff := ((h.residual_jet a b hq t).mono
    (show p - 18 * S.w ≤ S.d + S.pitch by price [h.pos, le])).sub bracket
  refine (((h.reciprocal hq.1).mul diff).mono (by price [])).congr ?_
  filter_upwards [disc_mem_nhdsZ (x := q) S.w] with x hx
  have xz := S.wide q hq.1 hx
  have e : freeze (S.strip (S.residual f G)) t x =
      S.strip (Avg.br (inert S.Q) G) (t, x) + S.strip (S.wave f) (t, x) := rfl
  rw [e, h.br_Q xz (b.budget.holAt xz)]
  field_simp [(h.D_low xz).ne_zero]
  ring

theorem ticking (t)
    (bound : ∀ x ∈ S.cone, Jet p x (freeze (S.strip G) t)) (hq : q ∈ S.cone) :
    Jet (min (S.d + S.pitch - 8*S.w) (p + S.w)) q (freeze (tick (S.strip G)) t) := by
  have c := h.corrected a b t (min_le_right p _) (fun _ hx => (bound _ hx).mono (min_le_left ..))
    hq
  have m := (h.reciprocal hq.1).mul (h.wave_jet a hq.1 t)
  let goal := min (S.d + S.pitch - 8*S.w) (p + S.w)
  have d := (c.mono (b := goal - S.pitch) (by unfold goal; price [h.pos, h.fast])).sub
    (m.mono (by unfold goal; price []))
  have scalar : Price S.pitch (S.r : KC)⁻¹ := by zprice [h.scale]
  have r := (J.const scalar).mul d
  rw [add_sub_cancel] at r
  refine r.jet.congr (Eventually.of_forall fun x => ?_)
  dsimp only [freeze]
  rw [add_sub_cancel_right, inv_mul_cancel_left₀ (by zprice [h.scale])]

variable [IntegrationTheory] [GenericTheory]

theorem anchored (hq : q ∈ S.cone) (t) :
    Jet (S.d + S.pitch - 8*S.w) q (freeze (S.strip G) t) := by
  let P (p) := ∀ t x, x ∈ S.cone → Jet p x (freeze (S.strip G) t)
  refine Raw.bootstrap P h.pos ⟨_, fun t _ hx => b.fit.jet h hx.1 t⟩ ?_ t q hq
  intro p hp t x hx
  have n : ∀ᶠ y in nhdsZ x, y ∈ S.zone :=
    mem_of_superset (disc_mem_nhdsZ S.w) (S.wide x hx.1)
  refine (b.fit.stripped h).recover_jet h.room hx.1
    (n.mono (fun _ => b.fit.periodic_strip)) ?_
    (fun u => h.ticking a b u (hp u) hx) t
  filter_upwards [n] with y hy
  exact (unitZ_translate (S.increment y.1) (b.periodic y hy) (b.budget.lifts_clock hy)).trans
    (b.mean y hy)

end Good

/-! ## The integration by parts

In the bracket of the stripped fields, we can afford the ordinary
Poisson bracket. There are also terms with a tick derivative: schematically
`r (δF ∂G − ∂F δG)`, where `∂` is tick and `δ` is a momentum
derivative. We rewrite them

    δ(F r ∂G) − ∂(r F δG).

The second term should drop out in the circle mean. In the first term
we can use the leading term estimate including its first jet. This is
what produces the kernel.
-/

/-- Auxiliary field; its derivative averages to zero. -/
def aux (r : KC) (v : Phase 4) (F G : OP Tick) : OP Tick :=
  fun z => r * (F z * probe v G z)

theorem ibp (r : KC) {t} (hf : HolAt F (t, q)) (hg : HolAt G (t, q)) (v) :
    r * (probe v F (t, q) * tick G (t, q) - tick F (t, q) * probe v G (t, q)) +
        tick (aux r v F G) (t, q) =
      difZ (fun x => F (t, x) * (r * tick G (t, x))) q v := by
  refine Eq.trans ?_ (dif_freeze (fun z => F z * (r * tick G z)) t q v).symm
  unfold aux probe tick
  simp only [dif_freeze]
  have c := HolAt.const (x := (t, q)) r
  rw [hf.difZ_mul (c.mul (hg.holAt_difZ_const _)), c.difZ_mul (hg.holAt_difZ_const _),
    c.difZ_mul (hf.mul (hg.holAt_difZ_const _)), hf.difZ_mul (hg.holAt_difZ_const _),
    difZ_const, difZ_const, hg.difZ_comm]
  ring

variable [IntegrationTheory]

theorem Good.auxiliary (h : S.Good) {p' : ℝ}
    (hf : S.Fit p F) (hg : S.Fit p' G) (r : KC) (v : Phase 4) :
    let a := aux r v (S.strip F) (S.strip G)
    Lifts (fun t => tick a (t, S.z)) ∧ Clock.mean (tick a) S.z = 0 := by
  intro a
  have bf := hf.stripped h
  have bg := hg.stripped h
  obtain ⟨s, hs⟩ := exists_price r
  obtain ⟨e, he⟩ := exists_price (((0 : Clock Tick), v))
  have bp : Budget S.c (p' + e - S.c) (over S.zone) (probe v (S.strip G)) := by
    unfold probe
    simp only [dif_freeze]
    exact bg.dif (wide_over h.room) he
  have b : Budget S.c _ (over S.zone) a :=
    (Budget.const hs).mul (bf.mul bp)
  refine ⟨(b.ticked h.room).lifts_clock S.mem_zone, b.mean_tick h.room S.mem_zone ?_⟩
  have probe_period : PeriodicZ (fun t => probe v (S.strip G) (t, S.z)) :=
    periodic_probe ((eventually_high_nhdsZ S.w).mono (fun _ hx => hg.periodic_strip hx)) _
  intro t k hk
  dsimp only [a, aux]
  exact congrArg (r * ·) (congrArg₂ (· * ·) (hf.periodic_strip S.mem_zone t k hk)
    (probe_period t k hk))

variable [ElemTheory] [GenericTheory]

namespace Good

def product (S : Rumble) (f : Amplitude) (G : OP Tick) (t : Clock Tick) : OH :=
  fun x => S.strip (S.wave f) (t, x) * (S.r * tick (S.strip G) (t, x))

variable (h : S.Good) {g : Amplitude} (i : S.Fair f) (j : S.Fair g) (b : S.Plays g G)
include h i j b

theorem leading (t) :
    Price (2 * S.d + S.w)
      (difZ (product S f G t) S.z (0, S.k S.z.1) -
        2 * (f (t, S.z.1) * g (t, S.z.1)) * (S.value : KC)) := by
  have corr := h.corrected j b t (by price [h.pos])
    (fun _ hx => h.anchored j b hx t) h.mem_cone
  have err := (h.wave_jet i S.mem_zone t).mul corr
  have lead := (h.wave_jet i S.mem_zone t).mul
    ((h.reciprocal S.mem_zone).mul (h.wave_jet j S.mem_zone t))
  have v : Price (-S.w) ((0, S.k S.z.1) : Phase 4) := Price.zero.pair (h.k.value mem_disc_self)
  have p := err.jet.dif err.hol v
  have d := err.hol.difZ_sub lead.hol (0, S.k S.z.1)
  unfold freeze at d
  rw [h.response, sub_neg_eq_add] at d
  simp only [← mul_sub, add_sub_cancel_right] at d
  unfold product
  rw [d, add_sub_cancel_right]
  exact p.mono (by price [h.pos, h.fast])

theorem at_center (t) :
    Price (2 * S.d + S.w)
      (Avg.br (S.wave f) G (t, S.z) +
        tick (aux S.r (0, S.k S.z.1) (S.strip (S.wave f)) (S.strip G)) (t, S.z) -
        (2 * S.value) • (f (t, S.z.1) * g (t, S.z.1))) := by
  have a := i.fit h
  have e (u : KC) : (2 * S.value) • u = 2 * u * (S.value : KC) := by
    rw [KC.smul_def, KC.ofK_mul, KC.ofK_ofNat, mul_right_comm]
  rw [e, ← S.central (Avg.br (S.wave f) G),
    h.br_strip S.mem_zone (a.budget.holAt S.mem_zone) (b.budget.holAt S.mem_zone),
    add_assoc,
    ibp _ ((a.stripped h).holAt S.mem_zone) ((b.fit.stripped h).holAt S.mem_zone),
    add_sub_assoc]
  refine Price.add ?_ (h.leading i j b t)
  exact ((h.wave_jet i S.mem_zone t).jet.bracket (h.anchored j b h.mem_cone t)).mono
    (by price [h.pos, h.fast])

theorem conclude :
    Price (2 * S.d + S.w)
      (Clock.mean (Avg.br (S.wave f) G) S.z -
        2 * Clock.mean (f * g) S.z.1 * (S.value : KC)) := by
  have a := i.fit h
  obtain ⟨l, z⟩ := h.auxiliary a b.fit S.r (0, S.k S.z.1)
  have br := (a.budget.bracket b.budget h.room).lifts_clock S.mem_zone
  have pair_lifts : Lifts (fun t => f (t, S.z.1) * g (t, S.z.1)) :=
    (i.budget.mul j.budget).lifts.comp (.pair .id (.const _))
      (fun _ _ => ⟨trivial, mem_disc_self⟩)
  have p := price_unit
    ((br.add l).sub ((LiftsOn.const (2 * S.value)).smul pair_lifts)) (h.at_center i j b)
  unfold Clock.mean at z
  rw [integralZ_sub, integralZ_add, z, add_zero, integralZ_smul,
    KC.smul_def, KC.ofK_mul, KC.ofK_ofNat, mul_right_comm] at p
  exact p

end Good

end Rumble

omit [Zoom] in
public theorem provideQuake [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] :
    QuakeTheory :=
  ⟨fun h => h.conclude⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Tone.provideQuake

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
