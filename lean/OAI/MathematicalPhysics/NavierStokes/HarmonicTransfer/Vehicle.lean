module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Geo.Rack.Schedule

/-!
# The nominal maps on the torus

The branch-center sites, their holes and pulses. We build
`S`, `G` with controlled differential and prove the hole-opening estimate.
Finally we define tickets for realizing the steps at unit scale.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Geo

open Analysis.AsymptoticField Meridian Pricing Long Set
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

/-!
## Sites on the pillow torus and covariance

Label branch centers modulo the deck lattice. Formulas stated around chosen
representatives then apply around every lift.
-/

section

variable {i : Corner} {p : Plane}

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Site.expand {a}
    (h : Site i p) (ha : CatSize a) : Site i (expand a p) :=
  h.move (ha.hit h.center)

omit [Scale] in
lemma card_label : Fintype.card Corner = 4 := by simp [Corner]

/-- Lift transforming according to the specified cat power. -/
structure Cov (a : 𝓡) (f : Plane → Plane) : Prop where
  power : CatSize a
  odd (x : Plane) : f (-x) = -f x
  deck (x : Plane) {k} (hk : Deck k) : f (x + k) = f x + expand a k

lemma expand_mul (a b x) : expand (a * b) x = expand a (expand b x) := by
  apply uv_ext
  · simp [mul_assoc]
  · simp only [v_expand, mul_inv_rev]; ring

namespace Cov
variable {a b : 𝓡} {f g : Plane → Plane}

lemma center (h : Cov a f) (hp : Center p) : f p = expand a p := by
  have e := h.deck (-p) hp
  rw [show -p + (p + p) = p by abel, h.odd, map_add] at e
  apply smul_right_injective _ (two_ne_zero' 𝓡)
  simp only [two_smul]
  exact (eq_neg_add_iff_add_eq.mp e)

lemma site (h : Cov a f) (hp : Site i p) : Site i (f p) := by
  rw [h.center hp.center]
  exact hp.expand h.power

lemma comp (h : Cov a f) (k : Cov b g) : Cov (a * b) (fun x => f (g x)) where
  power := h.power.mul k.power
  odd x := by rw [k.odd, h.odd]
  deck x _ hd := by rw [k.deck x hd, h.deck _ (k.power.deck hd), expand_mul]

lemma left (h : Cov 1 f) (k : Cov b g) : Cov b (fun x => f (g x)) := by
  simpa using h.comp k

lemma right (h : Cov a f) (k : Cov 1 g) : Cov a (fun x => f (g x)) := by
  simpa using h.comp k

lemma inv (h : Cov a f) (hb : Function.Bijective f) : Cov a⁻¹ (undo f) := by
  have he x : f (undo f x) = x := Function.rightInverse_invFun hb.2 x
  refine ⟨h.power.inv, fun x => hb.1 ?_, fun x k hk => hb.1 ?_⟩
  · rw [he, h.odd, he]
  · rw [he, h.deck _ (h.power.inv.deck hk), he, ← expand_mul,
      mul_inv_cancel₀ h.power.pos.ne', expand_one]

lemma inv_one (h : Cov 1 f) (hb : Function.Bijective f) : Cov 1 (undo f) := by
  simpa using h.inv hb

lemma site_lift (h : Cov a f) (hp : Site i p) : ∃ q, Site i q ∧ f q = p := by
  refine ⟨_, hp.expand h.power.inv, ?_⟩
  rw [h.center (hp.expand h.power.inv).center, ← expand_mul, mul_inv_cancel₀ h.power.pos.ne',
    expand_one]

lemma recenter_odd (h : Cov a f) (hp : Center p) (x) :
    recenter f p (-x) = -recenter f p x := by
  rw [recenter, recenter, h.center hp, show p + -x = -(p + x) + (p + p) by abel,
    h.deck _ hp, h.odd, map_add]
  abel

lemma recenter_post (h : Cov a f) (hp : Site i p) :
    recenter f p = recenter f (post i) := by
  have e : p = post i + (p - post i) := by abel
  funext x
  rw [recenter, recenter, e, add_right_comm _ _ x, h.deck _ hp.deck, h.deck _ hp.deck,
    add_sub_add_right_eq_sub]

lemma sub_deck (h : Cov a f) {x y} (he : Deck (x - y)) : Deck (f x - f y) := by
  have e := h.deck y he
  rw [add_sub_cancel] at e
  rw [e, add_sub_cancel_left]
  exact h.power.deck he

lemma add_deck (h : Cov a f) {x y} (he : Deck (x + y)) : Deck (f x + f y) := by
  simpa [h.odd] using h.sub_deck (x := x) (y := -y) (by simpa)

end Cov

end

/-!
## Superposition at sites

We use the same sum over sites, in particular of periodized kernels,
for the pulses, for patching, and for smoothing the seat.
-/

section

/-- Outside given disks at all sites. -/
def Away (r : Corner → 𝓡) (x : Plane) := ∀ i p, Site i p → r i ≤ rad (x - p)

variable {r : Corner → 𝓡} {i : Corner} {x p : Plane}

lemma away_eventually (hx : ∀ i p, Site i p → r i < rad (x - p)) :
    ∀ᶠ y in 𝓝 x, Away r y := by
  apply Filter.eventually_all.mpr
  intro i
  have h : r i < gap i x := by simpa [gap] using hx i _ (off_deck i x)
  have ho : OpenRep {y | r i < gap i y} := (OpenRep.Ioi _).preimage (gap_ni i)
  filter_upwards [ho.isOpen.mem_nhds h] with y hy
  exact fun p hp => (show _ < _ from hy).le.trans (gap_le hp y)

lemma away_local (hr : ∀ i, r i ≤ 1 / 4) (hp : Site i p) (hx : rad (x - p) < 1 / 4) :
    Away r x ↔ r i ≤ rad (x - p) := by
  refine ⟨fun h => h i p hp, fun h j q hq => ?_⟩
  rcases lt_or_ge (rad (x - q)) (1 / 4) with hy | hy
  · obtain ⟨rfl, rfl⟩ := hp.unique_near hq hx hy
    exact h
  · exact (hr j).trans hy

variable {X : Type} [AddCommGroup X]

/-- Sum over sites. The inputs are typically lattice-periodic. -/
def pins (s : Finset Corner) (f : Corner → Plane → X) (x : Plane) :=
  ∑ i ∈ s, f i (x - post i)

variable {f : Corner → Plane → X} {s : Finset Corner}

lemma pins_deck (hf : ∀ i, LatticePeriodic (f i)) {k} (hk : Deck k) :
    pins s f (x + k) = pins s f x :=
  Finset.sum_congr rfl (fun i _ => by rw [add_sub_right_comm, hf i k hk])

lemma pins_neg (hf : ∀ i, LatticePeriodic (f i)) :
    pins s f (-x) = pins s (fun i y => f i (-y)) x :=
  Finset.sum_congr rfl (fun i _ => by
    rw [← hf i _ (post_center i)]
    congr 1; abel)

lemma pins_odd (hf : ∀ i, LatticePeriodic (f i)) (ho : ∀ i, Function.Odd (f i)) :
    pins s f (-x) = -pins s f x := by
  rw [pins_neg hf]
  simp only [ho _ _, pins, Finset.sum_neg_distrib]

lemma per_periodic {f : Plane → X} : LatticePeriodic (per f) :=
  fun _ hk x => per_deck _ x hk

/-- Kernels to be periodized, supported in specified small disks. -/
structure Buttons (r : Corner → 𝓡) (f : Corner → Plane → X) : Prop where
  small i : r i ≤ 1 / 4
  out i {x} (hx : r i ≤ rad x) : f i x = 0

lemma Buttons.short (h : Buttons r f) (i) : Short (f i) :=
  fun _ hx => h.out i ((h.small i).trans ((by norm_num : (1 : 𝓡) / 4 ≤ 4).trans hx.le))

lemma Buttons.miss (h : Buttons r f) (hx : ∀ p, Site i p → r i ≤ rad (x - p)) :
    per (f i) (x - post i) = 0 :=
  per_zero (fun _ hk => h.out i (by
    simpa [sub_add_eq_sub_sub] using hx _ ((post_site i).add hk.neg)))

lemma Buttons.zero (h : Buttons r f) (hx : Away r x) : pins s (fun i => per (f i)) x = 0 :=
  Finset.sum_eq_zero (fun i _ => h.miss (hx i))

lemma Buttons.near (h : Buttons r f) (hi : i ∈ s) (hp : Site i p) (hx : rad (x - p) < 1 / 4) :
    pins s (fun i => per (f i)) x = f i (x - p) := by
  rw [pins, Finset.sum_eq_single_of_mem i hi]
  · have half : (1 : 𝓡) / 4 ≤ 1 / 2 := by norm_num
    rw [← sub_add_sub_cancel x p, per_deck _ _ hp.deck]
    exact per_single (fun _ hy => h.out i ((h.small i).trans (half.trans hy.le)))
      (hx.trans_le half)
  · exact fun j _ hn => h.miss (fun q hq =>
      (h.small j).trans (le_of_not_gt fun hy => hn (hq.unique_near hp hy hx).1))

end

lemma program_pins {X : Type} {X₀ : ℕ → Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model X X₀] [ModelVectorSpace X X₀] {s : Set 𝓡}
    {l} {f : 𝓡 → Corner → Plane → X} (hf : ∀ i, Program s (fun t => f t i)) :
    Program s (fun t => pins l (f t)) :=
  RegularOn.sum (fun i _ =>
    (hf i).chain (g := fun _ x => x - post i) (RegularOn.id.snd.sub (.const _)))

/-!
## Size and clearance of holes
-/

namespace Rack
open Settings

/-- Vacancy scale. -/
def r : Corner → 𝓡
| none => outer
| some _ => inner

lemma radius : ∀ i, Radius (r i)
| none => outer_radius
| some _ => inner_radius

lemma r_pos (i) : 0 < r i := (radius i).pos

lemma r_price (i) : (tab 30)⁻¹ ≼ₐ r i := by cases i <;> rw [r] <;> scales []
lemma r_tiny (i) : r i ≺ₐ 1 := by cases i <;> rw [r] <;> scales []

/-- Outside the source bump disks. -/
def Far := Away (fun i => 2 * r i)

lemma two_small (i) : 2 * r i ≤ 1 / 4 := by
  linear_combination 2 * (radius i).small

lemma far {x i p} (hp : Site i p) (hx : rad x < 1 / 4)
    (hw : 2 * r i ≤ rad x) : Far (p + x) :=
  (away_local two_small hp (by simpa using hx)).mpr (by simpa)

variable [Settings]

/-- Hole radius. -/
def e : Corner → 𝓡 → 𝓡
| none, t => if t < 1 / 2 then (K ^ 12)⁻¹ else K ^ 4 * outer
| some _, _ => K ^ 4 * inner

/-- Clearance test with margin parameter b. -/
def Safe (t b : 𝓡) := Away (fun i => b * e i t)

lemma e_lower (i t) : K ^ 4 * r i ≤ e i t := by
  cases i with
  | none =>
    rw [e, r]; split
    · scales [K_finite, large]
    · exact le_rfl
  | some _ => exact le_rfl

lemma e_pos (i t) : 0 < e i t :=
  (mul_pos (pow_pos K_pos _) (r_pos i)).trans_le (e_lower i t)

lemma e_poly (i t) : 1 ≼ₚ e i t := by
  ctrop [e_lower i t, r_price i, large, r_pos i]

lemma e_small : ∀ i t, e i t ≤ 1 / 2 ^ 32
| none, t => by
    rw [e]; split
    · kst []
    · scales [K_finite]
| some _, _ => by rw [e]; scales [K_finite]

lemma e_tempo : ∀ i, Tempo nodes (e i)
| none => branch (.const _) (.const _)
| some _ => RegularOn.const _

variable {t b : 𝓡} {x : Plane}

lemma Safe.pclear (hx : Safe t b x) (hb : 1 / 8 ≤ b) : PClear x := by
  intro p hp
  obtain ⟨i, hi⟩ := center_site hp
  ctrop [hx i p hi, e_pos i t, e_poly i t, hb]

lemma Safe.weaken (hx : Safe t b x) {b'} (hb : b' ≤ b) : Safe t b' x :=
  fun i p hp => (mul_le_mul_of_nonneg_right hb (e_pos i t).le).trans (hx i p hp)

lemma Safe.far (hx : Safe t 1 x) : Far x := by
  intro i p hp
  exact le_trans (by kst [e_lower i t, r_pos i, e_pos i t]) (hx i p hp)

/-- Opening will clear even a vastly enlarged next hole. -/
lemma Leg.opens (h : Leg t) (i) :
    2 * (100 * e i (t - 1)) ≤ A t / K * r i := by
  have base : 2 * (100 * (K ^ 4 * r i)) ≤ A t / K * r i := by
    kst [h.A_lower, r_pos i, two100]
  cases i with
  | none =>
    rw [e]; split
    · next ht => rw [r]; kst [h.A_last ht, L_pos, two100]
    · exact base
  | some _ => exact base

end Rack

/-!
## Periodic vertical pulses at subsets of the sites
-/

namespace Rack
open Settings

def inners : Finset Corner := Finset.univ.erase none

/-- Vertical correction. -/
def pulse (s : Finset Corner) :=
  pins s (fun i => Kernel.H (r i))

/-- Sum of bumps on the chosen sites. -/
def charge (s : Finset Corner) :=
  pins s (fun i => Kernel.source (r i))

def total (s : Finset Corner) := ∑ i ∈ s, mass (r i)

omit [Scale] in
lemma card_inners : inners.card = 3 := by simp [inners]

lemma card_le (s : Finset Corner) : (s.card : 𝓡) ≤ 4 := by
  exact_mod_cast (s.card_le_univ.trans (le_of_eq card_label))

omit [Scale] in
lemma some_inners (i) : some i ∈ inners := by simp [inners]

lemma r_inner {i} (hi : i ∈ inners) : r i = inner := by
  cases i
  · simp [inners] at hi
  · rfl

lemma total_inner : total inners = 3 * mass inner := by
  rw [total, Finset.sum_congr rfl (g := fun _ => mass inner) (by intros; rw [r_inner ‹_›])]
  simp [card_inners]

lemma total_all : total Finset.univ = mass outer + 3 * mass inner := by
  rw [← total_inner]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ none)).symm

lemma pulse_regular (s) : Regular (pulse s) :=
  RegularOn.sum (fun i _ => (Kernel.reg (radius i)).after (by fun_prop))

lemma periodic (i) : LatticePeriodic (Kernel.H (r i)) :=
  fun _ hk x => Kernel.H_deck (radius i) x hk

lemma pulse_deck (s x) {k} (hk : Deck k) :
    pulse s (x + k) = pulse s x := pins_deck periodic hk

lemma pulse_odd (s x) :
    pulse s (-x) = -pulse s x :=
  pins_odd periodic (fun _ => Kernel.H_odd _)

lemma dirDerivWithin_pulse (s d x) :
    dirDerivWithin univ d (pulse s) x =
      ∑ i ∈ s, dirDerivWithin univ d (Kernel.H (r i)) (x - post i) := by
  refine (HasRegularDerivAlongAt.sum s (fun i => ?_)).eqn
  simpa only [sub_zero] using ((HasRegularDerivAlongAt.id (x := x) (v := d)).sub
    (.const (post i))).after
    _ (Kernel.reg (radius i)).atPoint

lemma dv_pulse (s x) :
    dv (pulse s) x = charge s x - total s := by
  rw [dv, dirDerivWithin_pulse, charge, pins, total, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => Kernel.dv_H (radius i) _)

lemma charge_nonneg (s x) : 0 ≤ charge s x :=
  Finset.sum_nonneg (fun i _ => (Kernel.source_range (radius i) _).1)

lemma charge_upper (s x) : charge s x ≤ 4 := by
  refine (Finset.sum_le_sum (fun i _ => (Kernel.source_range (radius i) _).2)).trans ?_
  simpa using card_le s

variable {x : Plane}

lemma buttons :
    Buttons (fun i => 2 * r i) (fun i x => Seed.eta (Kernel.zoom (r i) x)) :=
  ⟨two_small, fun i => Kernel.compressed_out (radius i)⟩

lemma charge_zero (s) (hx : Far x) : charge s x = 0 :=
  buttons.zero hx

lemma charge_local {s : Finset Corner} {i} (hi : i ∈ s) {p} (hp : Site i p)
    (hx : rad x < 1 / 4) :
    charge s (p + x) = Kernel.source (r i) x := by
  have he := buttons.near hi hp (x := p + x) (by simpa using hx)
  rw [add_sub_cancel_left] at he
  rw [Kernel.source_local (radius i) (hx.trans (by norm_num))]
  exact he

lemma charge_inner_local {i p} (hp : Site (some i) p)
    (hx : rad x < 1 / 4) :
    charge inners (p + x) = Kernel.source inner x :=
  charge_local (some_inners _) hp hx

variable [Settings]

lemma du_pulse (s x) :
    |du (pulse s) x| ≤ 4 * (K * L ^ 6) := by
  rw [du, dirDerivWithin_pulse]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun i _ => kernel.abs_du (radius i) _)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_le _) (mul_nonneg K_pos.le (pow_nonneg L_pos.le _))

lemma inner_pulse (x) :
    |pulse inners x| ≤ 3 * (K * inner) := by
  unfold pulse pins
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hi i (hi : i ∈ inners) : |Kernel.H (r i) (x - post i)| ≤ K * inner :=
    (kernel.abs (radius i) _).trans (by rw [r_inner hi])
  simpa [card_inners] using Finset.sum_le_sum hi

end Rack

/-!
## Node and step maps

We have two triangular maps, the node reparametrization S deforming the
pillow cover for placement, and the DA fold G at each step. Both are a cat
map plus a vertical pulse correction. Here we derive their Jacobians.
-/

namespace Rack
open Settings

def fieldMap (s : Finset Corner) (b m : 𝓡) (x : Plane) :=
  expand b x + (m * pulse s x) • ev

private lemma covField (s) {b} (hb : CatSize b) (m) :
    Cov b (fieldMap s b m) where
  power := hb
  odd x := by
    rw [fieldMap, fieldMap, pulse_odd, mul_neg, neg_smul, map_neg]; abel
  deck x _ hk := by
    rw [fieldMap, fieldMap, pulse_deck _ x hk, map_add]; abel

private lemma triField (s b m) : Tri b (fieldMap s b m) := by
  intro x; simp [fieldMap]

private lemma programField {s : Set 𝓡} (l b) {m} (hm : Tempo s m) :
    Program s (fun t => fieldMap l b (m t)) :=
  (RegularOn.id.snd.clm _).add
    ((hm.lift.mul ((pulse_regular l).after RegularOn.id.snd)).smul (.const _))

private lemma dField (s b m d x) :
    dirDerivWithin univ d (fun y => v (fieldMap s b m y)) x =
    b⁻¹ * v d + m * dirDerivWithin univ d (pulse s) x := by
  have hp := ((pulse_regular s).atPoint (x := x)).cdat d
  have hd := ((((HasRegularDerivAlongAt.id.clm (expand b)).add
    (((HasRegularDerivAlongAt.const m).mul hp).smul
    (.const ev))).clm v)).eqn
  unfold fieldMap
  rw [hd]
  simp

variable [Settings]

/-- Reparametrization to be used at a node. Pure vertical. -/
def S (t) := fieldMap inners 1 (alpha t / R t)

/-- Dynamics on the pillow. -/
def G (t) := fieldMap Finset.univ B (A t / lam (t - 1))

variable {t : 𝓡}

lemma S_tri (t) : Tri 1 (S t) := triField _ _ _
lemma G_tri (t) : Tri B (G t) := triField _ _ _

lemma S_cov (t) : Cov 1 (S t) := covField _ .one _
lemma G_cov (t) : Cov B (G t) := covField _ B_power _

lemma S_program : Program nodes S :=
  programField _ _ (alpha_tempo.div R_tempo (fun _ h => (Node.R_pos h).ne'))

lemma G_program : Program steps G :=
  programField _ _ (A_tempo.div (lam_tempo.comp prev_tempo leg_prev)
    (fun _ h => (Leg.prev h).lam_pos.ne'))

lemma Node.jacS (h : Node t) (x) :
    R t * jac (S t) x = lam t + alpha t * charge inners x := by
  rw [(S_tri t).jac_formula (S_program.regSlice h), dv, S, dField,
    ← dv, dv_pulse, total_inner, v_ev, lam]
  field_simp [h.R_pos.ne']; ring

lemma Leg.jacG (h : Leg t) (x) :
    lam (t - 1) * jac (G t) x = lam t + A t * B * charge Finset.univ x := by
  rw [(G_tri t).jac_formula (G_program.regSlice h), dv, G, dField,
    ← dv, dv_pulse, total_all, v_ev, lam_step t]
  field_simp [h.prev.lam_pos.ne', L_pos.ne']; ring

lemma duG (t) (x) :
    du (fun y => v (G t y)) x = (A t / lam (t - 1)) * du (pulse Finset.univ) x := by
  rw [du, G, dField, v_eu, mul_zero, zero_add, du]

lemma S_terminal (x) : S 0 x = x := by simp [S, fieldMap]

lemma Node.shift (h : Node t) (x) :
    rad (S t x - x) ≺ₐ outer := by
  rw [S, fieldMap, expand_one, add_sub_cancel_left, rad_smul, rad_ev, mul_one]
  scales [h.R_lower, h.alpha_size, inner_pulse x, K_finite]

end Rack

/-!
## Differential bounds on S and G
-/

namespace Rack
open Settings

variable [Settings]

variable {t : 𝓡}

lemma Node.jacS_lower (h : Node t) (x) : 1 / 2 ≤ jac (S t) x := by
  rw [← mul_le_mul_iff_right₀ h.R_pos, h.jacS]
  have hm := mul_nonneg h.alpha_nonneg (charge_nonneg inners x)
  linear_combination h.R_upper / 2 + h.lam_lower + hm

namespace Leg

lemma jacG_c (h : Leg t) (x) : c t ≤ jac (G t) x := by
  rw [c, div_le_iff₀ h.prev.lam_pos, mul_comm, h.jacG]
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos h.A_pos B_pos).le
    (charge_nonneg _ _))

lemma jacG_lower (h : Leg t) (x) : 1 / 2 ≤ jac (G t) x :=
  h.c_lower.trans (h.jacG_c x)

lemma jacG_sq (h : Leg t) (x) : jac (G t) x ^ 2 ≤ B ^ 3 := by
  scales [h.jacG x, h.prev.lam_lower, h.node.lam_pos, h.node.lam_upper, h.A_pos, h.A_upper, large,
    charge_nonneg Finset.univ x, charge_upper Finset.univ x]

lemma dv_eq (h : Leg t) (x) :
    dv (fun y => v (G t y)) x = jac (G t) x / B := by
  rw [(G_tri t).jac_formula (G_program.regSlice h),
    mul_div_cancel_left₀ _ B_pos.ne']

lemma dv_lower (h : Leg t) (x) : 1 / 2 / B ≤ dv (fun y => v (G t y)) x := by
  rw [h.dv_eq]
  exact div_le_div_of_nonneg_right (h.jacG_lower _) B_pos.le

lemma dv_upper (h : Leg t) (x) : dv (fun y => v (G t y)) x ≤ B / 2 := by
  rw [h.dv_eq]
  scales [h.jacG_sq x]

lemma skew (h : Leg t) (x) : |du (fun y => v (G t y)) x| ≤ B / 100 := by
  rw [duG]
  kst [du_pulse Finset.univ x, h.prev.lam_lower, h.A_upper, h.A_pos, L_pos, two4, two100]

lemma skew_G (h : Leg t) (x) : |v (fderiv 𝓡 (G t) x eu)| ≤ B / 100 := by
  rw [← dirDerivWithin_univ, ← dirDerivWithin_post_v (G_program.regSlice h)]
  exact h.skew x

lemma v_diff (h : Leg t) (x y) :
    ∃ a b : 𝓡, |a| ≤ B / 2 ∧ 1 / 2 / B ≤ b ∧ b ≤ B / 2 ∧
      v (G t x - G t y) = u (x - y) * a + v (x - y) * b := by
  have hr := (G_program.regSlice h).clm v
  obtain ⟨p, hp⟩ := mvt_u hr (v x) (u y) (u x)
  obtain ⟨q, hq⟩ := mvt_v hr (u y) (v y) (v x)
  have ha := (h.skew p).trans (div_le_div_of_nonneg_left B_pos.le zero_lt_two (by norm_num))
  refine ⟨_, _, ha, h.dv_lower q, h.dv_upper q, ?_⟩
  simpa [sub_add_sub_cancel] using congrArg₂ (· + ·) hp hq

lemma rad_lip (h : Leg t) (x y) :
    rad (G t x - G t y) ≤ 2 ^ 4 * B * rad (x - y) ∧
    rad (x - y) ≤ 2 ^ 4 * B * rad (G t x - G t y) := by
  have hu : u (G t x - G t y) = B * u (x - y) := by
    rw [map_sub, G_tri, G_tri, map_sub, mul_sub]
  obtain ⟨a, b, ha, hb, hb', hv⟩ := h.v_diff x y
  constructor <;> refine (rad_uv _).trans ?_
  · ctrop (mode := sharp) [L_one, ha, hb, hb', hu, hv, abs_u (x - y), abs_v (x - y),
      rad_nonneg (x - y)]
  · ctrop (mode := sharp) [L_one, ha, hb, hu, hv, abs_u (G t x - G t y), abs_v (G t x - G t y),
      rad_nonneg (G t x - G t y)]

lemma lip (h : Leg t) (x y) :
    cmag (G t x - G t y) ≤ B ^ 2 * cmag (x - y) := by
  ptrop [L_pos, L_big, (h.rad_lip x y).1]

lemma jacG_out (h : Leg t) {x} (hx : Safe t 1 x) : jac (G t) x = c t := by
  rw [c, eq_div_iff h.prev.lam_pos.ne', mul_comm, h.jacG, charge_zero _ hx.far, mul_zero,
    add_zero]

end Leg

lemma Node.jacS_out (h : Node t) {x} (hx : Safe t 1 x) :
    R t * jac (S t) x = lam t := by
  rw [h.jacS, charge_zero _ hx.far, mul_zero, add_zero]

end Rack

/-!
## The hole-opening estimate

Along a central vertical ray up to radius r, the Jacobian bonus gives a
large vertical gain. For any displacement of radius at least r in the
upper half-plane, compare with the vertical displacement r: the image
has at least the same gain as measured by width + signed height
(very strong horizontal expansion absorbs the cost of skew and of
less vertical input). This argument interpolates on segments to the fold
output; it will ensure a homotopy of annuli is kept off-center.
-/

namespace Rack
open Settings

variable [Settings]

namespace Leg

variable {t : 𝓡} {i : Corner} {p x : Plane}

lemma gain (h : Leg t) (hp : Site i p) (hu : u x = 0) (hx : rad x ≤ r i) :
    A t / K ≤ dv (fun y => v (G t y)) (p + x) := by
  rw [h.dv_eq, le_div_iff₀ B_pos]
  calc
    _ = A t * B * K⁻¹ := by ring
    _ ≤ A t * B * charge Finset.univ (p + x) := by
      rw [charge_local (Finset.mem_univ i) hp
        ((hx.trans_lt (radius i).small).trans (by norm_num))]
      exact mul_le_mul_of_nonneg_left (kernel.source_lower (radius i) hu hx)
        (mul_pos h.A_pos B_pos).le
    _ ≤ lam (t - 1) * jac (G t) (p + x) := by
      rw [h.jacG]
      exact le_add_of_nonneg_left h.node.lam_pos.le
    _ ≤ _ := mul_le_of_le_one_left (one_half_pos.le.trans (h.jacG_lower _)) h.prev.lam_upper

lemma ray (h : Leg t) (hp : Site i p) :
    A t / K * r i ≤ v (recenter (G t) p (r i • ev)) := by
  obtain ⟨z, hz, he⟩ := segment_mvt ((G_program.regSlice h).clm v) p (p + r i • ev)
  rw [add_sub_cancel_left, dirDerivWithin_univ,
    map_smul, ← dirDerivWithin_univ, ← dv, smul_eq_mul] at he
  rw [recenter, map_sub, he, mul_comm (A t / K)]
  apply mul_le_mul_of_nonneg_left _ (r_pos i).le
  apply h.gain hp (by simp)
  rw [rad_smul, rad_smul, rad_ev, abs_of_pos hz.1, abs_of_pos (r_pos i), mul_one]
  exact mul_le_of_le_one_left (r_pos i).le hz.2.le

/-- Width plus signed height. -/
def span (x : Plane) := |u x| + v x

omit [Settings] in
lemma rad_span (hx : 0 ≤ v x) : rad x ≤ span x := by
  simpa [span, abs_of_nonneg hx] using rad_uv x

omit [Settings] in
lemma segment_span {y : Plane} {b} (hb : 0 < b) (hy : u y = b * u x)
    {s z : 𝓡} (hs : 0 ≤ s) (hz : 0 ≤ z) :
    s * span x + z * span y ≤ 2 * rad (s • x + z • y) := by
  have h (w : Plane) : span w ≤ 2 * rad w := by
    rw [two_mul]
    exact add_le_add (abs_u w) ((le_abs_self _).trans (abs_v w))
  refine le_trans (le_of_eq ?_) (h _)
  simp only [span, map_add, map_smul, smul_eq_mul, hy]
  rw [← mul_assoc, ← add_mul, abs_mul (s + z * b), abs_of_nonneg (by positivity : 0 ≤ s + z * b),
    abs_mul, abs_of_pos hb]
  ring

lemma span_gain (h : Leg t) (hp : Site i p) (hx : r i ≤ span x) :
    A t / K * r i ≤ span (recenter (G t) p x) := by
  obtain ⟨a, b, ha, hb, hb', he⟩ := h.v_diff (p + x) (p + r i • ev)
  simp only [add_sub_add_left_eq_sub, map_sub, map_smul, u_ev, v_ev, smul_eq_mul, mul_zero,
    mul_one, sub_zero] at he
  have hg := h.ray hp
  rw [recenter, map_sub] at hg
  have b0 : 0 ≤ b := (div_nonneg one_half_pos.le B_pos.le).trans hb
  have h₁ := mul_le_mul_of_nonneg_right hx b0
  unfold span at h₁
  have h₂ : -(u x * a) ≤ |u x| * (B - b) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [le_sub_iff_add_le]
    linear_combination ha + hb'
  rw [span, (G_tri t).recenter, abs_mul, abs_of_pos B_pos, recenter, map_sub]
  linear_combination hg + h₁ + h₂ - he

lemma opening (h : Leg t) (hp : Site i p) (hx : r i ≤ rad x)
    {s z : 𝓡} (hs : 0 ≤ s) (hz : 0 ≤ z) :
    s * rad x + z * (A t / K * r i) ≤ 2 * rad (s • x + z • recenter (G t) p x) := by
  wlog hv : 0 ≤ v x
  · have := this (x := -x) h hp (by rwa [rad_neg]) hs hz (by simpa using (not_le.mp hv).le)
    rwa [(G_cov t).recenter_odd hp.center, smul_neg, smul_neg, ← neg_add, rad_neg, rad_neg] at this
  have gain := h.span_gain hp (hx.trans (rad_span hv))
  exact (add_le_add (mul_le_mul_of_nonneg_left (rad_span hv) hs)
    (mul_le_mul_of_nonneg_left gain hz)).trans
    (segment_span B_pos ((G_tri t).recenter ..) hs hz)

lemma safe_expanded (h : Leg t) (hx : Far x) : Safe (t - 1) 100 (G t x) := by
  intro i q hq
  obtain ⟨p, hp, rfl⟩ := (G_cov t).site_lift hq
  have hr := r_pos i
  have hy := h.opening hp ((le_mul_of_one_le_left hr.le one_le_two).trans (hx i p hp))
    (le_refl 0) zero_le_one
  rw [zero_mul, zero_add, one_mul, zero_smul, zero_add, one_smul, recenter, add_sub_cancel] at hy
  change 100 * e i (t - 1) ≤ rad (G t x - G t p)
  rw [← mul_le_mul_iff_right₀ (show (0 : 𝓡) < 2 from zero_lt_two)]
  exact (h.opens i).trans hy

lemma safe (h : Leg t) (hx : Safe t 1 x) : Safe (t - 1) 100 (G t x) :=
  h.safe_expanded hx.far

lemma homotopy (h : Leg t) (hp : Site i p)
    (hx' : 4 * r i ≤ rad x) {z : 𝓡} (hz : z ∈ Icc 0 1) :
    2 * r i ≤ rad ((1 - z) • x + z • recenter (G t) p x) := by
  have hr := r_pos i
  have hy : 4 * r i ≤ A t / K * r i := by kst [hr, two4, h.A_lower]
  have hx₁ : r i ≤ rad x := by linear_combination hx' + 3 * hr
  have hw := (add_le_add (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hz.2))
    (mul_le_mul_of_nonneg_left hy hz.1)).trans
    (h.opening hp hx₁ (sub_nonneg.mpr hz.2) hz.1)
  linear_combination hw / 2

end Leg

end Rack

/-!
## Pricing the vertical pulses and triangular folds

Uniform costs for the fees on S and G. The main jet calculation
is that after changing variables by the cat power, the kernel flux
is the difference of two evaluations of a fixed globally controlled
primitive. We don't need sharp exponents for higher derivatives.
-/

section

variable {x : Plane}

lemma stretch_toll {a b r A : 𝓡}
    (ha : a * r ≼ₐ A) (hb : b * r ≼ₐ A) :
    Toll r (stretch a b) x A := by
  have h : JetBill r (fun y => y - x) x r := (VJetOffset.id (Subset.refl _)).offset
  have h₁ : JetBill r (fun y => a * u (y - x)) x A :=
    ((VJet.const (by ptrop)).mul (Asymptotic.VJet.axisU h)).mono ha
  have h₂ : JetBill r (fun y => b * v (y - x)) x A :=
    ((VJet.const (by ptrop)).mul (Asymptotic.VJet.axisV h)).mono hb
  refine (Asymptotic.VJet.packPoint h₁ h₂).congr ?_
  filter_upwards with y
  exact uv_ext (by simp [mul_sub]) (by simp [mul_sub])

namespace Kernel

variable {a : 𝓡}

lemma flux_bill (ha : Radius a) (x) :
    JetBill (mass a) (flux a) x 1 := by
  have hs : mass a ≼ₐ 1 := by ctrop [ha.small_mass, ha.mass_pos]
  have hq : Toll (mass a) (squeeze a) x 1 := stretch_toll (by ctrop [hs]) (by ctrop)
  exact ((Seed.prim_jet _).comp hq.map).sub ((Seed.prim_jet x).mono_set (coin_le hs))

lemma H_bill (ha : Radius a) (x) :
    JetBill (mass a * width a) (H a) x 1 := by
  have hs : a ≼ₐ 1 := by ctrop [ha.pos, ha.small]
  have hg : Toll (mass a * width a) (expand (width a)⁻¹) x (mass a) :=
    stretch_toll (by ctrop) (by ctrop [hs, ha.narrow, ha.cat.pos])
  exact ((VJet.const (A := 1) (by ptrop [hs])).mul
    (((flux_short ha).per_bill (flux_bill ha) _).comp hg.map)).mono (by ctrop)

end Kernel

namespace Rack

open Settings

lemma pulse_bill (s x) :
    JetBill (tab 120)⁻¹ (pulse s) x 1 := by
  unfold pulse
  refine VJet.sum (fun i _ => (Kernel.H_bill (radius i) _).comp ?_)
  have hc : (tab 120)⁻¹ ≼ₐ mass (r i) * width (r i) := by
    rw [mass, width]
    scales [r_price i]
  exact ((VJetOffset.id (coin_le hc)).sub (.const _)).map

lemma field_toll (s) {b m}
    (hb : 1 ≼ₐ b) (hb' : b ≼ₐ tab 20) (hm : m ≼ₐ tab 20) (x) :
    Toll (tab 200)⁻¹ (fieldMap s b m) x 1 := by
  have hu : Toll (tab 200)⁻¹ (expand b) x 1 :=
    stretch_toll (by ctrop [hb']) (by ctrop [hb])
  refine hu.add ?_
  exact Asymptotic.VJetOffset.save (((VJet.const (A := tab 20) (by ptrop [hm])).mul
    (pulse_bill s x)).smul Asymptotic.VJet.evCoin).offset (by ctrop) (by ctrop)

variable [Settings] {t : 𝓡}

lemma G_paid : Paid (tab 200) steps G := by
  refine ⟨G_program, fun {t} (h : Leg t) x => ⟨by ctrop, ?_,
    one_half_pos.trans_le (h.jacG_lower x), by ctrop [h.jacG_lower x]⟩⟩
  exact field_toll _ (by scales []) (by scales [])
    (by scales [h.A_pos, h.A_upper, large, h.prev.lam_lower]) _

lemma S_paid : Paid (tab 200) nodes S := by
  refine ⟨S_program, fun {t} (h : Node t) x => ⟨by ctrop, ?_,
    one_half_pos.trans_le (h.jacS_lower x), by ctrop [h.jacS_lower x]⟩⟩
  exact field_toll _ (by ctrop) (by ctrop)
    (by scales [h.alpha_size, h.R_lower]) _

lemma Leg.inv_lip (h : Leg t) (x y) :
    cmag (undo (G t) x - undo (G t) y) ≤ B ^ 2 * cmag (x - y) := by
  have hl := (h.rad_lip (undo (G t) x) (undo (G t) y)).2
  rw [G_paid.apply_undo h, G_paid.apply_undo h] at hl
  ptrop [L_pos, L_big, hl]

end Rack

end

/-!
## The disk maps needed for the folding schedule

We need to physically realize each nominal step by an exact area-preserving
meridian map, with all costs polylogarithmic and an absolute exponent for
the Lipschitz bound. For the realization see Walk. We work at unit disk scale;
a later rescaling/change of placement will install the whole schedule in
the desired location.
-/

namespace Rack
open Settings

variable [Settings]

/-- Unscaled projection at a node; to be used where clear. -/
def ticket (t : 𝓡) (x : Plane) := csqrt (R t) • pillow.proj (S t x)

/-- One possible polylogarithmic cost exponent for realizing a disk step. -/
abbrev rideExponent : ℕ := 300000000

lemma Node.S_pclear {t} (h : Node t) {x} (hx : PClear x) : PClear (S t x) := by
  intro p hp
  have e : S t p = p := by rw [(S_cov t).center hp, expand_one]
  have hb := S_paid.inv.lip h (S t x) (S t p)
  rw [S_paid.undo_apply h, S_paid.undo_apply h, e] at hb
  ptrop [hb, hx p hp]

end Rack

end HarmonicTransfer.FoldingLayer.Geo

end

end OAI.MathematicalPhysics.NavierStokes
