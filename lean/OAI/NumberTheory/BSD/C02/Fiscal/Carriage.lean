module
public import OAI.NumberTheory.RankCircuits.Config.Cost
public import OAI.NumberTheory.BSD.C02.Fiscal.Echo
import OAI.NumberTheory.RankCircuits.Aero.Latch
import OAI.NumberTheory.RankCircuits.Aero.Float
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Archimedean sensor estimates

Adapted from RankCircuits.Aero Latch, Float, Ground, using the
same integral tilt bounds. We can use zero penalty, and our order of
limits allows the certificate an arbitrary error for each cutoff.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Mill.Sun.Echo
open Filter RankCircuits Lens NumberField
open scoped Classical Topology

variable {α β K : Type} [Field K]

section Ray

variable {a D : ℝ} {g : ℝ → ℝ}

open Aero.Warm (span MistOK raw)

def budget (a D : ℝ) (g : ℝ → ℝ) (d : Ix) :=
  D * span a d.t + Aero.Warm.shift a g D

def line (a D : ℝ) (g : ℝ → ℝ) (d : Ix) (j : Cell d) :=
  raw a D g (j.val / d.t)

def lightline (a D : ℝ) (g : ℝ → ℝ) (d : Ix) (j : Cell d) :=
  glow d.t (line a D g d j)

lemma ray (h : MistOK a g D) :
    Under (fun d => pool D (line a D g d)) (budget a D g) := by
  intro ε hε
  refine eventually_iff.mpr (.of_forall fun M => ?_)
  filter_upwards [Aero.Warm.mist_log h (r := M) (by positivity) hε tendsto_real
    tendsto_const_nhds (by simp)] with t ht
  rw [pool_pos_width h.2.1]
  have he : ⌊(M:ℝ) * t⌋₊ = (M : ℕ) * (t : ℕ) := by rw [← Nat.cast_mul, Nat.floor_natCast]
  unfold Aero.Warm.pool Aero.Segment at ht
  rw [he] at ht
  exact ht

variable [Finite α]

lemma ship_left (h : MistOK a g D) {x y z : ℝ} (hxy : dist x y = D)
    (A : BeamData α Cell Cell) :
    beam (scene.core x) (scene.core z)
      (fun d b j k => lightline a D g d j * A d b j k) ≤
      beam (scene.core y) (scene.core z) A + bill (budget a D g) := by
  have l := beam_send (axis x) (axis y) (scene.core z) (line a D g) A thin thin
  rw [dist_axis, hxy] at l
  exact l.trans (add_le_add le_rfl (ray h).bill_le)

lemma ship_right (h : MistOK a g D) {x y z : ℝ} (hxy : dist x y = D)
    (A : BeamData α Cell Cell) :
    beam (scene.core z) (scene.core x)
      (fun d b j k => lightline a D g d k * A d b j k) ≤
      beam (scene.core z) (scene.core y) A + bill (budget a D g) := by
  rw [beam_swap, beam_swap _ _ A]
  exact ship_left h hxy (fun d b k j => A d b j k)

lemma depart (A : BeamData α Cell Cell) (f : α → β) (x : ℝ)
    (he : ∀ d a b, f a = f b → A d a = A d b)
    (hc : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, ∀ a j k, Spot d.t (A d a j k) ε) :
    beam (scene.core x) (scene.core x) A ≤ stamp (scene.core x) f := by
  have l := beam_stamp (scene.core x) f A thin thin (c := 0)
  simp only [Pi.zero_apply, zero_add, map_zero, add_zero] at l
  exact l fun _ h => (hc h).mono fun d hd => ⟨he d, hd⟩

end Ray

open Aero.Warm (span MistOK raw mistOK_zero shift_zero)

lemma reach_log (b : Band) : Real.log (Aero.reach b) = -Real.log (mid b) := by
  rw [← Real.log_inv, mid, inv_div]; rfl

lemma normal_ge (z : Sensor K α) (hz : 0 ≤ z.size) (d) :
    2*z.size * span (mid z.band) d.t ≤ normalD z d :=
  mul_le_mul_of_nonneg_left (wire_ge ..) (by positivity)

lemma item_zero (σ : Arch K) (z : Sensor K α) :
    item σ z 0 = beam (scene.core z.plus) (scene.core z.minus)
      (fun (d : Ix) x (j k : Cell d) =>
        Aero.Warm.weightCell (σ (z.read x)) z.band z.size j.val k.val) := by
  unfold item plate
  congr 1
  funext d x j k
  have eq : d.t * score z 0 d (j,k) = -z.size * (z.band.a*j.val + z.band.b*k.val) := by
    simp only [score, plusScore, minusScore]
    cash only [show 0 < (d.t : ℝ) by positivity]
  rw [glow, eq, mul_comm]; rfl

lemma lightline_zero (a D : ℝ) (d : Ix) (j : Cell d) :
    lightline a D 0 d j = Aero.Warm.tail a D 0 d.t j.val := by
  unfold lightline glow line raw Aero.Warm.tail Aero.Warm.glow
  congr 2
  simp only [Pi.zero_apply]
  cash only [show 0 < (d.t : ℝ) by positivity]

section Held
open Aero.Warm (easing eased lamp lamp_eq lamp_bound)

public lemma net_held [Finite α] [Nonempty α] (σ : Arch K) (z : Sensor K α)
    {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ x, B + Real.log (max 1 ‖σ (z.read x)‖) ≤ z.size * z.band.a) :
    net σ z 0 ≤ stamp (scene.core z.plus) z.read + coin (100 * Real.exp (-B) / z.band.a) := by
  let a := eased z.band z.size B
  have hl : 1 ≤ z.size * z.band.a :=
    (hB.trans (le_add_of_nonneg_right (Real.log_nonneg (le_max_left ..)))).trans
      (hb (Classical.arbitrary _))
  obtain ⟨hs,ha,hlow⟩ := easing hB hl
  let A : BeamData α Cell Cell := fun _ x j k =>
    lamp (σ (z.read x)) z.band z.size B j.val k.val
  have dep : beam (scene.core z.plus) (scene.core z.plus) A ≤ stamp (scene.core z.plus) z.read := by
    refine depart A _ _ (fun _ _ _ e => by unfold A; rw [e]) (fun _ hε => .of_forall fun d x j k => ?_)
    rw [spot_iff]
    exact (lamp_bound hB (hb x) ..).trans (Real.one_le_exp (by positivity))
  have send : item σ z 0 ≤ stamp (scene.core z.plus) z.read + bill (budget a (2*z.size) 0) := by
    apply le_trans _ ((ship_right (mistOK_zero ha (by positivity : 0 < 2*z.size))
      (dist_comm _ _ |>.trans (core_width z hs.le)) A).trans (add_le_add dep le_rfl))
    rw [item_zero]
    apply le_of_eq
    congr 1
    funext d x j k
    rw [lightline_zero, lamp_eq _ _ hs B d.t, mul_comm]
  unfold net
  apply (add_le_add_left send _).trans
  rw [add_assoc, ← map_add]
  refine add_le_add le_rfl (Under.bill_le (Under.of_eventually (.of_forall fun d => ?_)))
  rw [reach_log] at hlow
  have h := normal_ge z hs.le d
  rw [Pi.add_apply, Pi.neg_apply, budget, Aero.Warm.shift_zero ha]
  unfold a span
  unfold span at h
  cash only [h,hlow]

end Held

section Ends

open Aero.Warm (Socket wraps)

def capData (u : α → β) (F : Ix → Socket β) (a s : ℝ) : BeamData α Cell Cell :=
  fun d x j k =>
    if k.val ≤ j.val then F d (u x) j.val k.val * Aero.Warm.glow (-s*a*j.val) else 0

def Wrapped (u : α → β) (F : Ix → Socket β) (a r : ℝ) (g : ℝ → ℝ) :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, wraps u a r g d.M d.t ε (F d)

def legBudget (a s r : ℝ) (g : ℝ → ℝ) (d : Ix) :=
  s * span a d.t + Aero.Warm.shift a g (s-r)

lemma cell_bound {d} (j : Cell d) : (j.val : ℝ) ≤ (d.M : ℝ)*d.t := by
  exact_mod_cast Nat.le_of_lt_succ j.isLt

variable [Finite α]

lemma socket_bound {u : α → β} {F : Ix → Socket β} {a s r x y : ℝ} {g : ℝ → ℝ}
    (hr : 0 < r) (hx : dist 0 x = r) (hy : dist y x = s-r) (hg : MistOK a g (s-r))
    (hf : Wrapped u F a r g) :
    beam (scene.core y) 0 (capData u F a s) ≤
      stamp (scene.core x) u + bill (legBudget a s r g) := by
  let A : BeamData α Cell Cell := fun d b j k =>
    if k.val ≤ j.val then F d (u b) j.val k.val *
      Aero.Warm.glow (-(r*a*((j.val : ℝ)-k.val)) - d.t*g (j.val / d.t))
    else 0
  have dep : beam (scene.core x) (scene.core x) A ≤ stamp (scene.core x) u := by
    apply depart A u x (fun _ _ _ e => by unfold A; rw [e])
    intro ε hε
    filter_upwards [hf hε] with d hd b j k
    unfold A
    split
    · rename_i h
      rw [spot_iff, norm_mul, Aero.Warm.norm_glow]
      apply (mul_le_mul_of_nonneg_right (hd b _ _ h (cell_bound j)) (Real.exp_pos _).le).trans
      rw [← Real.exp_add]
      exact le_of_eq (by congr 1; ring)
    · exact spot_zero ..
  have price : legBudget a s r g = budget a r 0 + budget a (s-r) g := by
    funext d
    rw [Pi.add_apply, legBudget, budget, budget, Aero.Warm.shift_zero hg.1]
    ring
  rw [price, map_add, ← add_assoc]
  apply le_trans _ (add_le_add (add_le_add dep le_rfl) le_rfl)
  apply le_trans _ (add_le_add (ship_right (mistOK_zero hg.1 hr) hx A) le_rfl)
  refine le_trans ?_ (ship_left hg hy _)
  rw [Scene.core_zero]
  apply le_of_eq
  congr 1
  funext d b j k
  unfold capData A
  split
  · rw [mul_left_comm _ (F d ..) (Aero.Warm.glow _), mul_left_comm _ (F d ..)]
    simp only [lightline, glow, Aero.Warm.glow, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    simp only [line, raw, Pi.zero_apply]
    cash only [show 0 < (d.t : ℝ) by positivity]
  · rw [mul_zero, mul_zero]

end Ends

open Aero.Warm (Socket Meld)

def centerData (C : Ix → Socket α) : BeamData α Cell Cell :=
  fun d x j k => C d x j.val k.val

def center (C : Ix → Socket α) : Ledger α :=
  kiosk 0 (fun d x (p : Cell d × Cell d) => C d x p.1.val p.2.val)

lemma meld_eq {u : α → β} {f : α → ℂ} {C : Ix → Socket α}
    {L : Ix → Socket β} {R : Ix → Socket α} {d : Ix}
    (h : Meld u f (C d) (L d) (R d)) (x : α) (b : Band) (s : ℝ) (j k : Cell d) :
    Aero.Warm.weightCell (f x) b s j.val k.val =
      ∑ p : Cell d, capData u L b.a s d x j p *
        ∑ q : Cell d, centerData C d x p q * capData id R b.b s d x k q := by
  have he := h.cell x b s (r := (d.M : ℝ)) (t := (d.t : ℝ))
  have hn : ⌊(d.M : ℝ) * d.t⌋₊ = (d.M : ℕ) * (d.t : ℕ) := by rw [← Nat.cast_mul, Nat.floor_natCast]
  unfold Aero.Warm.endcap Aero.Warm.Seat Aero.Segment at he
  rw [hn] at he
  exact he j k

section

variable [Finite α] {u : α → β}

def duo (u : α → β) (r e : ℝ) : Ledger α :=
  stamp (scene.core r) u + stamp (scene.core (-e)) id

def fare (b : Band) (s r e : ℝ) (g h : ℝ → ℝ) :=
  s * b.rate + (Aero.Warm.shift b.a g (s-r) + Aero.Warm.shift b.b h (s-e))

omit [Finite α] in
lemma fare_ok (z : Sensor K α) (hs : 0 ≤ z.size) (r e : ℝ) (g h : ℝ → ℝ) (d : Ix) :
    legBudget z.band.a z.size r g d + legBudget z.band.b z.size e h d - normalD z d
    ≤ fare z.band z.size r e g h := by
  have hn := normal_ge z hs d
  rw [fare, Aero.Warm.rate_eq, reach_log]
  unfold legBudget span
  unfold span at hn
  cash only [hn]

lemma item_factor (σ : Arch K) (b : Band) (z : α → 𝓞 K) (s : ℝ)
    {C : Ix → Socket α} {L : Ix → Socket β} {R : Ix → Socket α}
    (hm : ∀ᶠ d in tailF, Meld u (fun x => σ (z x)) (C d) (L d) (R d)) :
    item σ ⟨b,z,0,s⟩ 0 ≤ center C +
      (beam (scene.core s) 0 (capData u L b.a s) +
       beam (scene.core (-s)) 0 (capData id R b.b s)) := by
  rw [beam_swap _ _ (capData id R _ _), add_left_comm]
  rw [show center C = beam 0 0 (centerData C) from (beam_kiosk 0 (centerData C)).symm]
  apply le_trans _ (add_le_add le_rfl (fuse thin thin thin _ _ _ _ _))
  apply le_trans _ (fuse thin thin thin _ _ _ _ _)
  rw [item_zero]
  simp only [Sensor.plus, Sensor.minus, zero_add, zero_sub]
  exact (beam_congr (hm.mono fun _ hd x j k => meld_eq hd x b s j k)).le

lemma net_factor (σ : Arch K) (b : Band) (z : α → 𝓞 K)
    {C : Ix → Socket α} {L : Ix → Socket β} {R : Ix → Socket α}
    {g h : ℝ → ℝ} {r e : ℝ} (hr : 0 < r) (he : 0 < e)
    (hm : ∀ᶠ d in tailF, Meld u (fun x => σ (z x)) (C d) (L d) (R d))
    (hl : Wrapped u L b.a r g) (hk : Wrapped id R b.b e h)
    (hg : RankCircuits.Config.Gauge g) (hh : RankCircuits.Config.Gauge h) :
    ∀ᶠ s in atTop, net σ ⟨b,z,0,s⟩ 0 ≤ center C + duo u r e + coin (fare b s r e g h) := by
  filter_upwards [(tendsto_atTop_add_const_right _ (-r) tendsto_id).eventually
    (Aero.Warm.mist_eventually b.pos hg),
    (tendsto_atTop_add_const_right _ (-e) tendsto_id).eventually
      (Aero.Warm.mist_eventually b.pos' hh),
    eventually_ge_atTop r, eventually_ge_atTop e] with s hg' hh' sr se
  have f := socket_bound hr (show dist 0 r = r by simp [abs_of_pos hr])
    (show dist s r = s-r by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr sr)]) hg' hl
  have k := socket_bound he (show dist 0 (-e) = e by simp [abs_of_pos he])
    (show dist (-s) (-e) = s-e by rw [dist_neg_neg, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr se)]) hh' hk
  apply (add_le_add_left ((item_factor σ b z s hm).trans (add_le_add le_rfl (add_le_add f k))) _).trans
  rw [add_add_add_comm (stamp _ u), ← add_assoc (center C), add_assoc (center C + _),
    ← map_add, ← map_add]
  refine add_le_add le_rfl (Under.bill_le (Under.of_eventually (.of_forall fun d => ?_)))
  exact fare_ok ⟨b,z,0,s⟩ (hr.le.trans sr) _ _ _ _ _

end

section Plan

open Aero.Warm (wraps)
open RankCircuits.Config (Cert Gauge rangeLog)

variable {I : Type} [Fintype I]
  {u : α → β} {σ : Arch K} {b : I → Band} {z : I → α → 𝓞 K} {r e : ℝ}

structure Plan (α β I : Type) where
  C : I → Socket α
  L : I → Socket β
  R : I → Socket α

def Precise (c : Cert b z u σ r) (e : ℝ) (d : Ix) (p : Plan α β I) (ε : ℝ) : Prop :=
  (∀ i, Meld u (fun x => σ (z i x)) (p.C i) (p.L i) (p.R i)) ∧
  (∀ i, wraps u (b i).a r (c.g i) d.M d.t ε (p.L i)) ∧
  (∀ i, wraps id (b i).b e (c.h i) d.M d.t ε (p.R i)) ∧
  (∀ x (y : I → Cell d × Cell d),
    Spot d.t (∏ i, p.C i x (y i).1.val (y i).2.val) (c.theta + ε))

lemma plan_exists (c : Cert b z u σ r) (he : ∀ i, c.reach ≤ e * (b i).b) :
    ∃ p : Ix → Plan α β I, ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ d in tailF, Precise c e d (p d) ε := by
  let Good (d : Ix) p := ∀ ε, (d.M : ℝ)⁻¹ ≤ ε → Precise c e d p ε
  have hp : ∀ᶠ d in tailF, ∃ p, Good d p := by
    refine eventually_iff.mpr (.of_forall fun M => ?_)
    filter_upwards [tendsto_nat.eventually
      (c.factor M (M : ℝ)⁻¹ (by positivity) (by positivity))] with t ht
    obtain ⟨C,L,R,h,hC,hL,hR⟩ := ht
    refine ⟨⟨C,L,R⟩,fun ε hε => ⟨h, fun i x j k hk hj => ?_, fun i x j k hk hj => ?_,
      fun x y => spot_iff.mpr ?_⟩⟩
    · apply (hL i x j k hk hj).trans
      dsimp; gcongr
    · apply (hR i x j k hk hj).trans
      have : 0 ≤ (j : ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hk)
      dsimp; gcongr; exact he i
    · apply (hC x (fun i => (y i).1) (fun i => (y i).2)
        (fun i => cell_bound _) (fun i => cell_bound _)).trans
      dsimp; gcongr
  refine ⟨fun d => if h : ∃ p, Good d p then h.choose else ⟨0,0,0⟩, fun ε hε => ?_⟩
  filter_upwards [hp, tendsto_cutoff.inv_tendsto_atTop.eventually_le_const hε] with d hex hd
  rw [dite_eq_left hex]; exact hex.choose_spec _ hd

lemma thin_pi {X : Ix → Type} (hx : Thin X) : Thin (fun d => I → X d) := by
  simpa only [Thin, vol, Nat.card_fun, Real.log_pow, Nat.cast_pow, mul_div_assoc, mul_zero] using
    hx.under.const_mul (Nat.cast_nonneg (Nat.card I))

variable [Finite α]

lemma stamp_twice (f : α → β) (p : Site) : stamp p f + stamp p f = stamp p f :=
  stamp_absorb _ fun _ _ => id

lemma sum_duo (u : α → β) (r e : ℝ) :
    ∑ _ : I, duo u r e ≤ duo u r e := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact add_nonneg (stamp_nonneg ..) (stamp_nonneg ..)
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    apply (add_le_add le_rfl ih).trans
    unfold duo
    rw [add_add_add_comm, stamp_twice, stamp_twice]

lemma net_sum (hr : 0 < r) (he : 0 < e) (c : Cert b z u σ r)
    (hc : ∀ i, c.reach ≤ e * (b i).b) :
    ∀ᶠ s in atTop,
      ∑ i, net σ ⟨b i,z i,0,s⟩ 0 ≤ stamp 0 id + duo u r e +
        coin (c.theta + ∑ i, fare (b i) s r e (c.g i) (c.h i)) := by
  obtain ⟨p,hp⟩ := plan_exists c hc
  have hcen : ∑ i, center (fun d => (p d).C i) ≤ stamp 0 id + coin c.theta := by
    unfold center
    rw [kiosk_sum]
    exact kiosk_stamp _ _ _ (thin_pi (thin.prod thin)) (fun _ hε => (hp hε).mono fun d hd =>
      ⟨fun _ _ eq => by cases eq; rfl, hd.2.2.2⟩)
  have hi (i) := net_factor σ (b i) (z i) (C := fun d => (p d).C i)
    (L := fun d => (p d).L i) (R := fun d => (p d).R i) hr he
    ((hp one_pos).mono fun _ hd => hd.1 i)
    (fun _ h => (hp h).mono fun _ hd => hd.2.1 i)
    (fun _ h => (hp h).mono fun _ hd => hd.2.2.1 i)
    (c.gauge_g i) (c.gauge_h i)
  filter_upwards [eventually_all.mpr hi] with s hs
  apply (Finset.sum_le_sum fun i _ => hs i).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, map_add, map_sum, add_add_add_comm (stamp 0 _),
    ← add_assoc]
  exact add_le_add (add_le_add hcen (sum_duo ..)) le_rfl

lemma move_id {x y l : ℝ} (h : dist x y = l) :
    stamp (scene.core y) (@id α) ≤
      stamp (scene.core x) id + coin (l * Real.log (Nat.card α)) := by
  rw [← token_stamp, ← token_stamp, ← h,
    ← step_iff_rho.mp (Scene.Step.core x y)]
  exact kiosk_move ..

lemma ground (u : α → β) {s : ℝ} (hr : 0 < r) (he : 0 < e) (hs : e ≤ s) :
    stamp 0 (@id α) + stamp (scene.core (-s)) id + (stamp 0 id + duo u r e)
      + stamp (scene.core r) u ≤
    stamp 0 id + coin (s * Real.log (Nat.card α) + r * rangeLog u) := by
  have front := stamp_move (scene.core 0) (scene.core r) u
  rw [step_iff_rho.mp (Scene.Step.core 0 r), Scene.core_zero, dist_zero_left,
    Real.norm_of_nonneg hr.le] at front
  have first := move_id (α := α) (show dist 0 (-e) = e by simp [abs_of_pos he])
  rw [Scene.core_zero] at first
  have rear : stamp (scene.core (-s)) (@id α) + stamp (scene.core (-e)) id ≤
      stamp 0 id + coin (s * Real.log (Nat.card α)) := by
    have last := move_id (α := α) (show dist (-e) (-s) = s-e by
      rw [dist_neg_neg, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs)])
    apply (add_le_add last le_rfl).trans
    rw [add_right_comm, stamp_twice]
    apply (add_le_add first le_rfl).trans
    rw [add_assoc, ← map_add, ← add_mul, add_sub_cancel]
  unfold duo
  apply le_trans (show _ ≤ (stamp 0 id + stamp 0 id) +
    (stamp (scene.core (-s)) id + stamp (scene.core (-e)) id) +
    (stamp (scene.core r) u + stamp (scene.core r) u) from le_of_eq (by ac_rfl))
  rw [stamp_twice, stamp_twice]
  apply (add_le_add (add_le_add le_rfl rear) front).trans
  rw [← add_assoc (stamp _ _) (stamp _ _), stamp_twice, add_add_add_comm,
    stamp_absorb (f := id) (g := u) _ (fun _ _ h => congrArg u h), map_add]
  exact le_rfl

/-- Whole cluster in ledger. -/
public lemma net_cert (hr : 0 < r) (c : Cert b z u σ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop,
      stamp 0 id + stamp (scene.core (-s)) id + (∑ i, net σ ⟨b i,z i,0,s⟩ 0)
        + stamp (scene.core r) u ≤
      stamp 0 id + coin
        (s * (Real.log (Nat.card α) + ∑ i, (b i).rate) + r * rangeLog u + c.bound + ε) := by
  obtain ⟨x,hx⟩ := (Set.finite_range (fun i => c.reach / (b i).b)).bddAbove
  let e := max 1 x
  have he : 0 < e := one_pos.trans_le (le_max_left ..)
  have hc i : c.reach ≤ e * (b i).b :=
    (div_le_iff₀ (b i).pos').mp ((hx (Set.mem_range_self i)).trans (le_max_right ..))
  have ht : Tendsto (fun s => c.theta + ∑ i, (Aero.Warm.shift (b i).a (c.g i) (s-r) +
      Aero.Warm.shift (b i).b (c.h i) (s-e))) atTop (𝓝 c.bound) := by
    have h (y : ℝ) : Tendsto (fun s => s-y) atTop atTop :=
      tendsto_atTop_add_const_right _ (-y) tendsto_id
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ =>
      ((Aero.Warm.shift_limit (b i).pos (c.gauge_g i)).comp (h r)).add
      ((Aero.Warm.shift_limit (b i).pos' (c.gauge_h i)).comp (h e)))
  filter_upwards [net_sum hr he c hc, eventually_ge_atTop e,
    ht.eventually_le_const (lt_add_of_pos_right _ hε)] with s h hs ht'
  apply (add_le_add (add_le_add le_rfl h) le_rfl).trans
  rw [← add_assoc _ _ (coin _), add_right_comm _ (coin _)]
  apply (add_le_add (ground u hr he hs) le_rfl).trans
  rw [add_assoc, ← map_add]
  refine add_le_add le_rfl (coin_mono ?_)
  unfold fare
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  cash only [ht']

end Plan
end OAI.NumberTheory.BSD.C02.Mill.Sun.Echo
