module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play.Haze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-!
From signed profiles to a wave
==============================

* Launch power, with a smooth square root.
* Angle periodization rule for its two moments.
* Eulerian waves and the aperture.
* Conservation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Cal Polaris
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
variable [Zoom] {P : Pier} {r : Rates} {g : Layer} {V : Vega P} {t k h : ℝ}
local notation "τ" => (2 * K.pi)

/-!
Launch power from signed profiles around a positive base. The winding
windows isolate two shifted turns, with a smooth square partition
so the power has a smooth amplitude. We keep track even of the
price of a change in that amplitude.

* `Pair`: weighted zeroth and first input profiles.
* `Thrum`: width and price bounds on the pair.
* `energy`: signed launch power, linear in `Pair`.
* `Buoyant`: profile about a positive base.
* `note`: amplitude (`mon h` times its square is launch power).

Both `energy` and amplitude enjoy width and support bounds in launch
coordinates. See also the launch **moment** calculation, which explains
the choice of power.
-/

section Launch

abbrev Slot := K × K

abbrev Pair := Two.Weight × Two.Weight

/-- Regularity on launch coordinates or on angle-impact pairs. -/
structure Reg (t k : ℝ) (f : Two.Weight) : Prop extends Two.Regular t k f

namespace Reg

variable {f g : Two.Weight}

@[elab_without_expected_type]
lemma mono (hf : Reg t k f) {j} (e : j ≤ k) : Reg t j f :=
  ⟨{hf with price := fun x => (hf.price x).mono e}⟩

@[elab_without_expected_type]
lemma const {c : K} (hc : Price k c) : Reg t k (fun _ => c) :=
  ⟨⟨fun _ => .const _, .const _, fun _ => hc⟩⟩

lemma add (hf : Reg t k f) (hg : Reg t k g) : Reg t k (fun z => f z + g z) :=
  ⟨⟨fun x => (hf.hol x).add (hg.hol x), hf.lifts.add hg.lifts,
    fun x => (hf.price x).add (hg.price x)⟩⟩

lemma sub (hf : Reg t k f) (hg : Reg t k g) : Reg t k (fun z => f z - g z) :=
  ⟨⟨fun x => (hf.hol x).sub (hg.hol x), hf.lifts.sub hg.lifts,
    fun x => (hf.price x).sub (hg.price x)⟩⟩

lemma mul (hf : Reg t 0 f) (hg : Reg t k g) : Reg t k (fun z => f z * g z) :=
  ⟨⟨fun x => (hf.hol x).mul (hg.hol x), hf.lifts.mul hg.lifts,
    fun x => ((hf.price x).mul (hg.price x)).mono (zero_add _).ge⟩⟩

lemma sq (hf : Reg t 0 f) : Reg t 0 (fun z => (f z) ^ 2) := by
  simpa only [pow_two] using hf.mul hf

variable [ArcTheory]

lemma image (hf : Reg t 0 f) (x) : Set.MapsTo f (disc t x) (disc 0 (f x)) :=
  fun _ hy => ((hf.hol x).high_sub_disc (fun y _ => hf.price y) hy mem_disc_self hy).mono (by simp)

variable [ElemTheory]

lemma sin (hf : Reg t 0 f) : Reg t 0 (fun z => K.sin (f z)) :=
  ⟨⟨fun x => (hol_sin _).comp (hf.hol x) (hf.image x), hf.lifts.sin, fun _ => .sin _⟩⟩

lemma cos (hf : Reg t 0 f) : Reg t 0 (fun z => K.cos (f z)) :=
  ⟨⟨fun x => (hol_cos _).comp (hf.hol x) (hf.image x), hf.lifts.cos, fun _ => .cos _⟩⟩

lemma sqrt (hf : Reg t 0 f) (lo : ∀ z, Low 0 (f z)) : Reg t 0 (fun z => K.sqrt (f z)) :=
  ⟨⟨fun x => (hol_sqrt (lo x)).comp (hf.hol x) (hf.image x), hf.lifts.sqrt,
    fun x => (hf.price x).sqrt.mono (by simp)⟩⟩

end Reg

/-- Affine test, with bounded linear part. -/
structure Line (f : Slot → K) : Prop where
  hol {S} : Hol f S
  lifts : Lifts f
  maps {t : ℝ} (x) : Set.MapsTo f (disc t x) (disc t (f x))

namespace Line

variable {f g : Two.Weight}

lemma fst : Line Prod.fst := ⟨fun {_} => Hol.id.fst, LiftsOn.id.fst, fun _ _ h => (mem_disc.mp h).fst⟩

lemma snd : Line Prod.snd := ⟨fun {_} => Hol.id.snd, LiftsOn.id.snd, fun _ _ h => (mem_disc.mp h).snd⟩

lemma const (c) : Line (fun _ => c) := ⟨fun {_} => .const _, .const _, fun _ _ _ => mem_disc_self⟩

lemma add (F : Line f) (G : Line g) : Line (fun x => f x + g x) where
  hol {_} := F.hol.add G.hol
  lifts := F.lifts.add G.lifts
  maps x _ h := by
    rw [mem_disc, add_sub_add_comm]
    exact High.add (F.maps x h) (G.maps x h)

lemma sub (F : Line f) (G : Line g) : Line (fun x => f x - g x) where
  hol {_} := F.hol.sub G.hol
  lifts := F.lifts.sub G.lifts
  maps x _ h := by
    rw [mem_disc, sub_sub_sub_comm]
    exact High.sub (F.maps x h) (G.maps x h)

lemma scale (F : Line f) {c : K} (hc : Price 0 c) : Line (fun x => c * f x) where
  hol {_} := (Hol.const c).mul F.hol
  lifts := (LiftsOn.const c).mul F.lifts
  maps x _ h := by
    rw [mem_disc, ← mul_sub]
    exact (hc.mul_high (F.maps x h)).mono (zero_add _).ge

lemma ramp [ElemTheory] (F : Line f) (t0 : 0 ≤ t) : Reg t 0 (fun x => K.smoothTransition (f x)) :=
  ⟨⟨fun x => (hol_smoothTransition _).comp F.hol
    (fun _ hd => disc_anti t0 (F.maps x hd)),
    F.lifts.smoothTransition, fun _ => .smoothTransition _⟩⟩

end Line

lemma Reg.pre {u f g} (R : Reg t k u) (F : Line f) (G : Line g) :
    Reg t k (fun x => u (f x, g x)) :=
  ⟨⟨fun x => (R.hol (f x, g x)).comp (F.hol.pair G.hol)
    (fun _ hd => High.pair (F.maps x hd) (G.maps x hd)),
    (F.lifts.pair G.lifts).post R.lifts, fun _ => R.price _⟩⟩

/-! ## Masks and a square partition -/

def mask (a b u : K) :=
  K.smoothTransition ((b - a)⁻¹ * (b + u)) * K.smoothTransition ((b - a)⁻¹ * (b - u))

variable {a b u : K}

lemma Line.mask [ElemTheory] {f} (F : Line f) (t0 : 0 ≤ t) (e : Low 0 (b - a)) :
    Reg t 0 (fun x => Play.mask a b (f x)) := by
  have c : Price 0 (b - a)⁻¹ := by zprice [e]
  exact ((((const b).add F).scale c).ramp t0).mul ((((const b).sub F).scale c).ramp t0)

lemma mask_one (e : a < b) (hu : |u| ≤ a) : mask a b u = 1 := by
  unfold mask
  rw [K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le, mul_one]
  all_goals
    rw [le_inv_mul_iff₀ (sub_pos.mpr e)]
    linarith only [(abs_le.mp hu).1, (abs_le.mp hu).2]

lemma mask_zero (e : a < b) (hu : b ≤ |u|) : mask a b u = 0 := by
  have q := (inv_pos.mpr (sub_pos.mpr e)).le
  rcases le_abs.mp hu with l|r
  · exact mul_eq_zero_of_right _ (K.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos q (by linarith only [l])))
  · exact mul_eq_zero_of_left (K.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos q (by linarith only [r]))) _

lemma τ_pos : 0 < τ := mul_pos (by norm_num) K.pi_pos

lemma τ_cost : ExactPrice 0 τ := by zprice [ExactPrice.pi_const]

lemma τ_le : τ ≤ 8 := by
  have q : K.pi ≤ 4 := by simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
  linarith only [q]

def clip (u : K) := mask τ (2 * τ) u * u

lemma clip_eq (hu : |u| ≤ τ) : clip u = u := by
  rw [clip, mask_one (by linarith only [τ_pos]) hu, one_mul]

lemma clip_bound (u) : |clip u| ≤ 2 * τ := by
  rcases le_total (2 * τ) |u| with e|e
  · rw [clip, mask_zero (by linarith only [τ_pos]) e, zero_mul, abs_zero]
    linarith only [τ_pos]
  · rw [clip, abs_mul, mask, abs_of_nonneg (mul_nonneg (K.smoothTransition.nonneg _)
        (K.smoothTransition.nonneg _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (K.smoothTransition.nonneg _)
      (K.smoothTransition.le_one _)).trans (K.smoothTransition.le_one _))).trans e

lemma Line.clip [ElemTheory] {f} (F : Line f) (t0 : 0 ≤ t) :
    Reg t 0 (fun x => Play.clip (f x)) := by
  have m := F.mask t0 (a := τ) (b := 2 * τ) (by rw [two_mul, add_sub_cancel_right]; exact τ_cost.low)
  refine ⟨⟨fun x => (m.hol x).mul F.hol, m.lifts.mul F.lifts, fun x => ?_⟩⟩
  zprice +sign [clip_bound (f x), τ_cost]

def slide (u : K) := K.pi / 2 * K.smoothTransition (τ⁻¹ * u)

/-- One window for square partition under translations by `2π`. -/
def χ (u : K) := K.sin (slide (u + τ)) * K.cos (slide u)

lemma slide_zero (e : u ≤ 0) : slide u = 0 := by
  rw [slide, K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr τ_pos).le e), mul_zero]

lemma slide_high (e : τ ≤ u) : slide u = K.pi / 2 := by
  rw [slide, K.smoothTransition.one_of_one_le ((le_inv_mul_iff₀ τ_pos).mpr (by simpa)), mul_one]

lemma χ_zero (e : τ ≤ |u|) : χ u = 0 := by
  rcases le_abs.mp e with h|h
  · rw [χ, slide_high h, K.cos_pi_div_two, mul_zero]
  · rw [χ, slide_zero (by linarith only [h]), K.sin_zero, zero_mul]

lemma χ_pair (lo : 0 ≤ u) (hi : u ≤ τ) : χ (u - τ) ^ 2 + χ u ^ 2 = 1 := by
  rw [χ, χ, sub_add_cancel, slide_zero (sub_nonpos.mpr hi), slide_high (le_add_of_nonneg_left lo),
    K.cos_zero, K.sin_pi_div_two, mul_one, one_mul]
  exact K.sin_sq_add_cos_sq _

lemma Line.slide [ElemTheory] {f} (F : Line f) (t0 : 0 ≤ t) :
    Reg t 0 (fun x => Play.slide (f x)) :=
  (Reg.const (by zprice [ExactPrice.pi_const])).mul ((F.scale (by zprice [τ_cost])).ramp t0)

lemma Line.χ [ElemTheory] [ArcTheory] {f} (F : Line f) (t0 : 0 ≤ t) :
    Reg t 0 (fun x => Play.χ (f x)) :=
  ((F.add (.const τ)).slide t0).sin.mul (F.slide t0).cos

/-! ## Power and amplitude

At one impact we keep two windows about `±4 * τ`, in angle units.
At equal offsets `u` in these windows we are at identical angles
mod a period. `balance` divides the zeroth input `f` into two
so the first moment (in radius relative to the reference) comes to
`g`: indeed at uncut offsets,
```
  b_+(u) + b_-(u) = f(u)
  (u+4τ)b_+(u) + (u-4τ)b_-(u) = Q g(u)
```
-/

local notation "A" => (4 * τ)

def balance (V : Vega P) (p : Pair) (c : K) (z : Slot) : K :=
  (1 / 2) * ((1 - c⁻¹ * clip z.1) * p.1 z + (c⁻¹ * V.Q) * p.2 z)

def skirt (P : Pier) (i : K) := mask (0.29 * P.p) (0.31 * P.p) i

def slot (V : Vega P) (c : K) (z : Slot) : Slot := (V.turn z.1 - c, z.2)

def glint (V : Vega P) (p : Pair) (c : K) (z : Slot) : K :=
  χ (slot V c z).1 ^2 * balance V p c (slot V c z)

def energy (V : Vega P) (p : Pair) (z : Slot) : K :=
  (V.Q / 3 * skirt P z.2 ^2) * (glint V p A z + glint V p (-A) z)

def tone (V : Vega P) (h : ℝ) (p : Pair) (c : K) (z : Slot) : K :=
  χ (slot V c z).1 * K.sqrt ((mon h)⁻¹ * balance V p c (slot V c z))

def note (V : Vega P) (h : ℝ) (p : Pair) (z : Slot) : K :=
  (K.sqrt (V.Q / 3) * skirt P z.2) * (tone V h p A z + tone V h p (-A) z)

structure Profile (t k : ℝ) (u : Two.Weight) : Prop extends Reg t k u where
  periodic (x i) : u (x + τ, i) = u (x, i)

structure Thrum (t k : ℝ) (p : Pair) : Prop where
  fst : Profile t k p.1
  snd : Profile t k p.2

structure Buoyant (t h : ℝ) (p : Pair) : Prop extends Thrum t h p where
  fst_near (z) : High h (p.1 z - mon h)
  snd_near (z) : High h (p.2 z)

def opening (h : ℝ) : Pair := (fun _ => mon h, fun _ => 0)

variable {p p' : Pair}

lemma balance_sub (c z) :
    balance V p c z - balance V p' c z = balance V (p - p') c z := by
  simp only [balance, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  ring

lemma energy_sub (z) : energy V p z - energy V p' z = energy V (p - p') z := by
  simp only [energy, glint, ← balance_sub]; ring

lemma opening_good (t h) : Buoyant t h (opening h) where
  fst := ⟨.const (Price.mon _), fun _ _ => rfl⟩
  snd := ⟨.const .zero, fun _ _ => rfl⟩
  fst_near _ := by simp [opening]
  snd_near _ := .zero

lemma Profile.add {u v} (hu : Profile t h u) (hv : Profile t k v) (d : h ≤ k) :
    Profile t h (u + v) where
  toReg := hu.toReg.add (hv.toReg.mono d)
  periodic x i := by simp only [Pi.add_apply, hu.periodic, hv.periodic]

lemma Buoyant.update (hp : Buoyant t h p) (hd : Thrum t k p') (d : h < k) :
    Buoyant t h (p + p') where
  fst := hp.fst.add hd.fst d.le
  snd := hp.snd.add hd.snd d.le
  fst_near z := by
    simpa only [Prod.fst_add, Pi.add_apply, add_sub_right_comm] using
      (hp.fst_near z).add ((hd.fst.price z).high d)
  snd_near z := (hp.snd_near z).add ((hd.snd.price z).high d)

def Center (c : K) := c = A ∨ c = -A

variable {c : K}

lemma Center.abs_eq (hc : Center c) : |c| = A := by
  have e : 0 < A := mul_pos (by norm_num) τ_pos
  rcases hc with rfl|rfl
  · exact abs_of_pos e
  · rw [abs_neg, abs_of_pos e]

lemma Center.clip_low (hc : Center c) (u) : c⁻¹ * clip u ≤ 1 / 2 := by
  apply (le_abs_self _).trans
  rw [abs_mul, abs_inv, hc.abs_eq, inv_mul_le_iff₀ (mul_pos (by norm_num) τ_pos)]
  exact (clip_bound u).trans (by apply le_of_eq; ring)

lemma Center.inv (hc : Center c) : Price 0 c⁻¹ := by
  rcases hc with rfl|rfl <;> zprice [τ_cost]

namespace Sky

variable (H : Sky V r g)

include H

lemma skirt_one {i} (e : |i| ≤ 0.29 * P.p) : skirt P i = 1 :=
  mask_one (by linarith only [H.p_pos]) e

lemma skirt_zero {i} (e : 0.31 * P.p ≤ |i|) : skirt P i = 0 :=
  mask_zero (by linarith only [H.p_pos]) e

lemma window_zero (hc : Center c) {T} (e : 0.03 * P.ep ≤ |T - rp|) :
    χ (V.turn T - c) = 0 := by
  have big : 60 ≤ |V.turn T| := by
    rw [Vega.turn, abs_mul, abs_of_pos H.Q_pos]
    exact le_trans (by linarith only [H.sun.Q_min]) (mul_le_mul_of_nonneg_left e H.Q_pos.le)
  have q := abs_add_le (V.turn T - c) c
  rw [sub_add_cancel, hc.abs_eq] at q
  exact χ_zero (by linarith only [q, big, τ_le])

lemma energy_zero {z} (e : 0.03 * P.ep ≤ |z.1 - rp| ∨ 0.31 * P.p ≤ |z.2|) :
    energy V p z = 0 := by
  rcases e with e|e
  · simp [energy, glint, slot, H.window_zero (.inl rfl) e, H.window_zero (.inr rfl) e, -sub_neg_eq_add]
  · simp [energy, H.skirt_zero e]

lemma note_zero {z} (e : 0.03 * P.ep ≤ |z.1 - rp| ∨ 0.31 * P.p ≤ |z.2|) :
    note V h p z = 0 := by
  rcases e with e|e
  · simp [note, tone, slot, H.window_zero (.inl rfl) e, H.window_zero (.inr rfl) e, -sub_neg_eq_add]
  · simp [note, H.skirt_zero e]

lemma balance_low (hp : Buoyant t h p) (hc : Center c) (z) :
    1 / 8 ≤ (mon h)⁻¹ * balance V p c z := by
  let d := 1 - c⁻¹ * clip z.1
  have q : Price 0 d := by unfold d; zprice +sign [hc.inv, clip_bound z.1, τ_cost]
  have e : High 0 ((mon h)⁻¹ * balance V p c z - 1 / 2 * d) := by
    have eq : (mon h)⁻¹ * balance V p c z - 1 / 2 * d =
        (mon h)⁻¹ * (1 / 2 * (d * (p.1 z - mon h) + (c⁻¹ * V.Q) * p.2 z)) := by
      unfold d balance; field_simp [(mon_pos h).ne']; ring
    rw [eq]
    zprice [hp.fst_near z, hp.snd_near z, q, H.sun.Q_price, hc.inv]
  have dmin : 1 / 2 ≤ d := by unfold d; linarith only [hc.clip_low z.1]
  linarith only [dmin, (abs_lt.mp (tiny e (k := 1 / 8) (by zprice []) (by norm_num))).1]

lemma tone_square (hp : Buoyant t h p) (hc : Center c) (z) :
    mon h * tone V h p c z ^ 2 = glint V p c z := by
  rw [tone, glint, mul_pow, K.sq_sqrt (le_trans (by norm_num) (H.balance_low hp hc _)),
    mul_left_comm, mul_inv_cancel_left₀ (mon_pos h).ne']

/-- Disjoint windows give a square root. -/
lemma note_square (hp : Buoyant t h p) (z) :
    mon h * note V h p z ^2 = energy V p z := by
  have e : tone V h p A z = 0 ∨ tone V h p (-A) z = 0 := by
    rcases le_total (V.turn z.1) 0 with l|r
    · exact .inl (mul_eq_zero_of_left (χ_zero (le_abs.mpr (.inr
        (show τ ≤ -(V.turn z.1 - A) by linarith only [τ_pos, l])))) _)
    · exact .inr (mul_eq_zero_of_left (χ_zero (le_abs.mpr (.inl
        (show τ ≤ V.turn z.1 - -A by linarith only [τ_pos, r])))) _)
  rw [note, energy, mul_pow, mul_pow, K.sq_sqrt (div_nonneg H.Q_pos.le (by norm_num)),
    ← H.tone_square hp (.inl rfl), ← H.tone_square hp (.inr rfl)]
  rcases e with l|l <;> rw [l] <;> ring

lemma slot_line (c) : Line (fun z => (slot V c z).1) :=
  ((Line.fst.sub (.const rp)).scale H.sun.Q_price).sub (.const c)

variable [ElemTheory] (t0 : 0 ≤ t)

include t0

lemma skirt_reg : Reg t 0 (fun z => skirt P z.2) := by
  apply Line.mask .snd t0
  rw [← sub_mul]; norm_num
  zprice [H.p_exact]

lemma balance_reg (hp : Thrum t k p) (hc : Center c) : Reg t k (balance V p c) :=
  (Reg.const (by zprice [])).mul
    ((((Reg.const .one).sub ((Reg.const hc.inv).mul (Line.fst.clip t0))).mul hp.fst.toReg).add
      ((Reg.const (by zprice [hc.inv, H.sun.Q_price])).mul hp.snd.toReg))

variable [ArcTheory]

lemma energy_reg (hp : Thrum t k p) : Reg t k (energy V p) := by
  have d {c} (hc : Center c) : Reg t k (glint V p c) :=
    ((H.slot_line c).χ t0).sq.mul ((H.balance_reg t0 hp hc).pre (H.slot_line c) .snd)
  exact ((Reg.const (by zprice [H.sun.Q_price])).mul (H.skirt_reg t0).sq).mul
    ((d (.inl rfl)).add (d (.inr rfl)))

lemma tone_reg (hp : Buoyant t h p) (hc : Center c) : Reg t 0 (tone V h p c) := by
  have b := H.balance_reg t0 hp.toThrum hc
  have d : Reg t 0 (fun z => (mon h)⁻¹ * balance V p c z) :=
    ⟨⟨fun x => (Hol.const _).mul (b.hol x), (LiftsOn.const _).mul b.lifts,
      fun z => by zprice [b.price z]⟩⟩
  have a := d.sqrt (fun z => by zprice +sign [H.balance_low hp hc z])
  exact ((H.slot_line c).χ t0).mul (a.pre (H.slot_line c) .snd)

lemma note_reg (hp : Buoyant t h p) : Reg t 0 (note V h p) :=
  ((Reg.const (by zprice [H.sun.Q_price])).mul (H.skirt_reg t0)).mul
    ((H.tone_reg t0 hp (.inl rfl)).add (H.tone_reg t0 hp (.inr rfl)))

omit H [ElemTheory] t0 [ArcTheory] in
private lemma sqrt_change {x y : K} (hx : 1 / 8 ≤ x) (hy : 1 / 8 ≤ y) (d : Price k (x - y)) :
    Price k (K.sqrt x - K.sqrt y) := by
  have q : Low 0 (K.sqrt x + K.sqrt y) := by
    zprice +sign [hx, K.sqrt_nonneg x, K.sqrt_nonneg y]
  rw [← mul_div_cancel_right₀ (K.sqrt x - K.sqrt y) q.ne_zero, mul_comm, ← sq_sub_sq,
    K.sq_sqrt (le_trans (by norm_num) hx), K.sq_sqrt (le_trans (by norm_num) hy)]
  zprice [q, d]

lemma note_change (hp : Buoyant t h p) (hp' : Buoyant t h p') (hd : Thrum t k (p - p')) (z) :
    Price (k - h) (note V h p z - note V h p' z) := by
  have d {c} (hc : Center c) : Price (k - h) (tone V h p c z - tone V h p' c z) := by
    rw [tone, tone, ← mul_sub]
    refine ((((H.slot_line c).χ t0).price z).mul (sqrt_change (k := k - h)
      (H.balance_low hp hc _) (H.balance_low hp' hc _) ?_)).mono (zero_add _).ge
    rw [← mul_sub, balance_sub]
    zprice [(H.balance_reg t0 hd hc).price (slot V c z)]
  rw [note, note, ← mul_sub, add_sub_add_comm]
  refine (Price.mul (p := 0) ?_ ((d (.inl rfl)).add (d (.inr rfl)))).mono (zero_add _).ge
  zprice [H.sun.Q_price, (H.skirt_reg t0).price z]

end Sky

end Launch

/-!
Periodization of the two launch windows.

Tests of launch power through the winding pushforward have an
**exact** angle integral formula, with zeroth and first moment
inputs (`Sky.wind`). The tests can be arbitrary angle-dependent
matrices; we'll specialize to get the desired photon-cylinder
moment formula.
-/

section Periodization

local notation "A" => (4 * τ)

/-- Periodic integrands with representatives. -/
structure Loop {D R : Type} [Reps D R] (f : K → D) : Prop where
  lifts : Lifts f
  period (x) : f (x + τ) = f x

lemma Loop.offset {D R : Type} [Reps D R] {f : K → D} (l : Loop f)
    {c} (hc : Center c) (x) : f (x - c) = f x := by
  have e y : f (y + A) = f y := by
    rw [show y + A = y + τ + τ + τ + τ by ring, l.period, l.period, l.period, l.period]
  rcases hc with rfl|rfl
  · simpa using (e (x - A)).symm
  · rw [sub_neg_eq_add, e]

lemma bounds {a b x : K} (e : a ≤ b) (hx : x ∈ (boxZ a b).set) : a ≤ x ∧ x ≤ b := by
  rwa [boxZ_set_k, Set.uIcc_of_le e] at hx

section Integrals
variable {n : ℕ} {f : K → KMat n n}

lemma bare {a b : K} (e : a ≤ b) (hf : ∀ x, a ≤ x → x ≤ b → f x = 0) :
    integralZ (boxZ a b) f = 0 :=
  (integralZ_congr' (fun x hx => hf x (bounds e hx).1 (bounds e hx).2)).trans (integralZ_zero _)

variable [IntegrationTheory]

lemma join (hf : Lifts f) (a b c : K) :
    integralZ (boxZ a b) f + integralZ (boxZ b c) f = integralZ (boxZ a c) f :=
  boxZ_add_k (hf.mono (Set.subset_univ _))

lemma cut (hf : Lifts f) {a b c d : K} (lo : a ≤ c) (hi : d ≤ b)
    (e : ∀ x, a ≤ x → x ≤ c → f x = 0) (e' : ∀ x, d ≤ x → x ≤ b → f x = 0) :
    integralZ (boxZ a b) f = integralZ (boxZ c d) f := by
  rw [← join hf a c b, ← join hf c d b, bare lo e, bare hi e', zero_add, add_zero]

lemma slide_limits (hf : Lifts f) (a b c : K) :
    ∫ᶻ x in a..b, f (x + c) = integralZ (boxZ (a + c) (b + c)) f := by
  have h := boxZ_subst (a := a) (b := b) hf (LiftsOn.id.add (.const c)) (.const 1)
    (fun x _ => by simpa using (HasDifZ.id (x := x) (v := 1)).add (.const c))
  simpa only [one_smul] using h

/-- Angle translation of a loop, even by an unbounded angle. -/
lemma Loop.shift (l : Loop f) (t : K) :
    ∫ᶻ x in 0..τ, f (x + t) = integralZ (boxZ 0 τ) f := by
  rw [slide_limits l.lifts, zero_add, add_comm τ t]
  apply add_left_cancel (a := integralZ (boxZ 0 t) f)
  rw [join l.lifts, ← join l.lifts 0 τ (t + τ)]
  have e := slide_limits l.lifts 0 t τ
  simp only [zero_add, l.period] at e
  rw [← e, add_comm]

end Integrals

section
variable [ElemTheory] [ArcTheory] [IntegrationTheory]

omit [IntegrationTheory] in
lemma lift_χ : Lifts χ :=
  (LiftsOn.id.pair (.const (0 : K))).post (Line.fst.χ (le_refl 0)).lifts

lemma Loop.collapse {f : K → KMat 3 3} (l : Loop f) :
    ∫ᶻ x in -τ..τ, (χ x) ^ 2 • f x = integralZ (boxZ 0 τ) f := by
  have h : Lifts (fun x => (χ x) ^ 2 • f x) := (lift_χ.pow 2).smul l.lifts
  rw [← join h _ 0 _]
  have e := slide_limits h 0 τ (-τ)
  simp only [zero_sub, add_neg_cancel, ← sub_eq_add_neg] at e
  rw [← e, ← integralZ_add]
  apply integralZ_congr'
  intro x hx
  obtain ⟨lo, hi⟩ := bounds τ_pos.le hx
  have fx : f (x - τ) = f x := by simpa using (l.period (x - τ)).symm
  rw [fx, ← add_smul, χ_pair lo hi, one_smul]

end

def low (P : Pier) := rp - 0.12 * P.ep

def high (P : Pier) := rp + 0.12 * P.ep

namespace Sky

variable (H : Sky V r g)

include H

lemma through [IntegrationTheory] {c : K} (hc : Center c) {F : K → KMat 3 3}
    (lift : Lifts F) (off : ∀ x, τ ≤ |x| → F x = 0) :
    ∫ᶻ T in low P..high P, V.Q • F (V.turn T - c) = integralZ (boxZ (-τ) τ) F := by
  have lo : V.turn (low P) - c ≤ -τ := by
    have d := neg_le_abs c; rw [hc.abs_eq] at d
    unfold low Vega.turn; linarith only [d, H.sun.Q_min, τ_le]
  have hi : τ ≤ V.turn (high P) - c := by
    have d := le_abs_self c; rw [hc.abs_eq] at d
    unfold high Vega.turn; linarith only [d, H.sun.Q_min, τ_le]
  rw [← cut lift lo hi (fun x _ b => off x ((le_neg.mpr b).trans (neg_le_abs x)))
    (fun x b _ => off x (b.trans (le_abs_self _)))]
  refine boxZ_subst (g := fun T => V.turn T - c) (g' := fun _ => V.Q)
    lift (((LiftsOn.const _).mul (LiftsOn.id.sub (.const _))).sub (.const _)) (.const _) (fun T _ => ?_)
  simpa using! ((HasDifZ.const V.Q).mul ((HasDifZ.id (x := T) (v := 1)).sub (.const rp))).sub (.const c)

variable {p : Pair}

lemma balance_test {u : K} (hu : |u| ≤ τ) (i) (B C : KMat 3 3) :
    (balance V p A (u, i)) • (B + (V.Q⁻¹ * (u + A)) • C) +
    (balance V p (-A) (u, i)) • (B + (V.Q⁻¹ * (u + -A)) • C) =
    (p.1 (u, i)) • B + (p.2 (u, i)) • C := by
  have e : balance V p A (u, i) + balance V p (-A) (u, i) = p.1 (u, i) := by
    rw [balance, balance, inv_neg]; ring
  have d : balance V p A (u, i) * (V.Q⁻¹ * (u + A)) + balance V p (-A) (u, i) * (V.Q⁻¹ * (u + -A)) =
      p.2 (u, i) := by
    simp only [balance, clip_eq hu, inv_neg]
    field_simp [H.Q_pos.ne', K.pi_ne_zero]
    ring
  rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul, e, d]

/-- Launch integral rule, testing against any two angle-dependent
matrices. -/
lemma wind [ElemTheory] [ArcTheory] [IntegrationTheory]
    {i : K → K} {B C : K → KMat 3 3} (t0 : 0 ≤ t) (hp : Thrum t k p)
    (I : Loop i) (b : Loop B) (d : Loop C) (small : ∀ u, |i u| ≤ 0.29 * P.p) :
    ∫ᶻ T in low P..high P,
      (3 * energy V p (T, i (V.turn T))) • (B (V.turn T) + (T - rp) • C (V.turn T)) =
    ∫ᶻ u in 0..τ, p.1 (u, i u) • B u + p.2 (u, i u) • C u := by
  let F (c u) := χ u ^2 •
    (balance V p c (u, i u) • (B u + (V.Q⁻¹ * (u + c)) • C u))
  let Tst (T) := B (V.turn T) + (T - rp) • C (V.turn T)
  have lift := LiftsOn.id.pair I.lifts
  have throughF {c} (hc : Center c) :
      ∫ᶻ T in low P..high P, V.Q • F c (V.turn T - c) = integralZ (boxZ (-τ) τ) (F c) :=
    H.through hc ((lift_χ.pow 2).smul ((lift.post (H.balance_reg t0 hp hc).lifts).smul
      (b.lifts.add (((LiftsOn.const _).mul (LiftsOn.id.add (.const c))).smul d.lifts))))
      (fun u hu => by simp [F, χ_zero hu])
  have gl {c} (hc : Center c) (T) :
      F c (V.turn T - c) = glint V p c (T, i (V.turn T)) • Tst T := by
    have e : V.Q⁻¹ * V.turn T = T - rp := inv_mul_cancel_left₀ H.Q_pos.ne' _
    unfold F
    rw [I.offset hc, b.offset hc, d.offset hc, sub_add_cancel, e, smul_smul]; rfl
  trans integralZ (boxZ (-τ) τ) (F A) + integralZ (boxZ (-τ) τ) (F (-A))
  · rw [← throughF (.inl rfl), ← throughF (.inr rfl), ← integralZ_add]
    refine integralZ_congr' (fun T _ => ?_)
    rw [gl (.inl rfl), gl (.inr rfl), ← smul_add, ← add_smul, smul_smul]
    simp only [energy, H.skirt_one (small (V.turn T))]
    congr 1; ring
  have loop : Loop (fun u => p.1 (u, i u) • B u + p.2 (u, i u) • C u) :=
    ⟨((lift.post hp.fst.lifts).smul b.lifts).add ((lift.post hp.snd.lifts).smul d.lifts), fun x => by
      rw [I.period, b.period, d.period, hp.fst.periodic, hp.snd.periodic]⟩
  rw [← integralZ_add, ← loop.collapse]
  refine integralZ_congr' (fun u hu => ?_)
  have e := abs_le.mpr (bounds (by linarith only [τ_pos]) hu)
  unfold F; rw [← smul_add, H.balance_test e]

end Sky

end Periodization

/-!
Eulerian waves and load, with a transverse aperture.

* `sing`: amplitude program for `Vocal`.
* `load`: transported power (sign opposite to `heat`),
  even for arbitrary signed inputs.
* Support, regularity (including gluing across external cuts),
  price estimates, stationarity.

See also the ruling and conservation calculation.
-/

section Aperture

abbrev Score := Bool → Pair

def iris (P : Pier) (x : KV 4) : K :=
  K.smoothTransition (((0.659 * P.p) ^ 2 - (0.644 * P.p) ^ 2)⁻¹ * ((0.659 * P.p) ^ 2 - (u x) ^ 2))

def labels (V : Vega P) (b : Bool) (x : KV 4) : Slot :=
  (V.label b x 1, V.label b x 2)

open scoped Classical in
def sing (V : Vega P) (h : ℝ) (s : Score) : Voice := fun b x =>
  if x ∈ V.win b then iris P x * note V h (s b) (labels V b x) else 0

open scoped Classical in
def glow (V : Vega P) (s : Score) (b : Bool) (x : KV 4) : KMat 4 4 :=
  if x ∈ V.win b then
    ((iris P x) ^ 2 * energy V (s b) (labels V b x)) • V.ray b x
  else 0

def load (V : Vega P) (s : Score) : Layer := fun x => ∑ b, glow V s b x
variable {s s' : Score} {b : Bool} {x : KV 4}

lemma sing_win (hx : x ∈ V.win b) :
    sing V h s b x = iris P x * note V h (s b) (labels V b x) := ite_eq_left hx

lemma sing_off (hx : x ∉ V.win b) : sing V h s b x = 0 := ite_eq_right hx

lemma glow_win (hx : x ∈ V.win b) :
    glow V s b x = ((iris P x) ^ 2 * energy V (s b) (labels V b x)) • V.ray b x := ite_eq_left hx

lemma glow_off (hx : x ∉ V.win b) : glow V s b x = 0 := ite_eq_right hx

lemma load_sub (V : Vega P) (s s') : load V s - load V s' = load V (s - s') := by
  funext x
  rw [Pi.sub_apply, load, load, load, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases e : x ∈ V.win b
  · rw [glow_win e, glow_win e, glow_win e, ← sub_smul, ← mul_sub, energy_sub, Pi.sub_apply]
  · rw [glow_off e, glow_off e, glow_off e, sub_self]

lemma load_off (hx : ∀ b, x ∉ V.win b) : load V s x = 0 :=
  Finset.sum_eq_zero fun b _ => glow_off (hx b)

lemma iris_price (P : Pier) (x) : Price 0 (iris P x) := .smoothTransition _

lemma u_pos [AxK.Theory] (x) : 0 ≤ u x :=
  div_nonneg (AxK.cylrad_nonneg _) (AxK.srad_nonneg _)

/-- If nonzero only where `q ≤ a`, can restrict to `q < c`. -/
lemma gate {S : Set (KV 4)} {D R : Type} [Reps D R] [Zero D]
    {f : KV 4 → D} {q : KV 4 → K} (lift : LiftsOn q S)
    {a c : K} (e : a < c) (nz : ∀ x, f x ≠ 0 → q x ≤ a)
    (sub : LiftsOn f {x ∈ S | q x < c}) : LiftsOn f S := by
  refine LiftsOn.glue₂ (.lt lift (.const c)) (.lt (.const a) lift)
    (fun x _ => (lt_or_ge (q x) c).imp_right (fun h => e.trans_le h))
    sub ((LiftsOn.const 0).congr ?_)
  intro x hx
  exact (not_ne_iff.mp (fun h => (nz x h).not_gt hx.2)).symm

/-- Tighter support. -/
structure Active (V : Vega P) (b : Bool) (x : KV 4) : Prop where
  win : x ∈ V.win b
  radial : |P.R x - rp| ≤ 0.04 * P.ep
  angle : u x ≤ 0.659 * P.p
  edge : |V.label b x 2| ≤ 0.31 * P.p

lemma lift_u [AxK.Theory] {S} (nz : ∀ x ∈ S, AxK.srad x ≠ 0) : LiftsOn u S :=
  (AxK.model_cylrad.lifts.mono (Set.subset_univ _)).div
    (AxK.model_srad.lifts.mono (Set.subset_univ _)) nz

namespace Sky

variable (H : Sky V r g)

include H

lemma heat_eq (hp : ∀ b, Buoyant t h (s b)) :
    heat V h (sing V h s) = -load V s := by
  funext x
  rw [heat, neg_smul, Pi.neg_apply, load, Finset.smul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun b _ => ?_)
  by_cases e : x ∈ V.win b
  · rw [glow_win e, sing_win e, smul_smul, mul_pow, mul_left_comm, H.note_square (hp b)]
  · rw [glow_off e, sing_off e, zero_pow (by decide), zero_smul, smul_zero]

private lemma gap : 0 < (0.659 * P.p) ^ 2 - (0.644 * P.p) ^ 2 :=
  sub_pos.mpr (by have := H.p_pos; gcongr; norm_num)

lemma iris_zero (hx : 0.659 * P.p ≤ u x) : iris P x = 0 :=
  K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr H.gap).le
      (sub_nonpos.mpr (pow_le_pow_left₀ (mul_nonneg (by norm_num) H.p_pos.le) hx 2)))

lemma active (hw : x ∈ V.win b) (hi : iris P x ≠ 0)
    (hs : ¬ (0.03 * P.ep ≤ |(labels V b x).1 - rp| ∨ 0.31 * P.p ≤ |(labels V b x).2|)) :
    Active V b x := by
  push Not at hs
  refine ⟨hw, ?_, le_of_not_ge (mt H.iris_zero hi), hs.2.le⟩
  simpa only [labels, sub_add_sub_cancel] using
    (abs_add_le _ _).trans ((add_le_add (H.sun.near hw.1) hs.1.le).trans
      (show _ ≤ 0.04 * P.ep by apply le_of_eq; ring))

lemma active_sing (e : sing V h s b x ≠ 0) : Active V b x := by
  have w := not_not.mp (mt sing_off e)
  rw [sing_win w, mul_ne_zero_iff] at e
  exact H.active w e.1 (mt H.note_zero e.2)

lemma active_glow (e : glow V s b x ≠ 0) : Active V b x := by
  have w := not_not.mp (mt glow_off e)
  rw [glow_win w] at e
  refine H.active w (fun d => e ?_) (fun d => e ?_)
  · simp [d]
  · rw [H.energy_zero d, mul_zero, zero_smul]

lemma active_load (e : load V s x ≠ 0) : ∃ b, Active V b x := by
  by_contra! d
  exact e (Finset.sum_eq_zero fun b _ => not_ne_iff.mp (mt H.active_glow (d b)))

lemma strip_load (e : load V s x ≠ 0) : x ∈ strip P :=
  let ⟨_, a⟩ := H.active_load e
  ⟨a.radial.trans (by linarith only [H.ep_pos]), a.angle⟩

lemma lift_labels (b) : LiftsOn (labels V b) (V.win b) :=
  let l := H.sun.light b
  ((l.apply 1).pair (l.apply 2)).mono (fun _ hw => hw.1)

variable [AxK.Theory]

lemma iris_one (hx : u x ≤ 0.644 * P.p) : iris P x = 1 :=
  K.smoothTransition.one_of_one_le ((le_inv_mul_iff₀ H.gap).mpr (by
    rw [mul_one]; exact sub_le_sub le_rfl (pow_le_pow_left₀ (u_pos _) hx 2)))

lemma iris_full (hx : x ∈ band P) (safe : x ∉ tip P) : iris P x = 1 :=
  H.iris_one (le_of_not_ge fun d => safe ⟨hx, std_le d⟩)

lemma load_win (hx : x ∈ V.win b) : load V s x = glow V s b x :=
  Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun _ _ ne =>
    glow_off (fun w => ne (H.unique w.1 hx.1))

lemma load_isSymm (s x) : (load V s x).IsSymm := by
  by_cases e : load V s x = 0
  · rw [e]; rfl
  obtain ⟨b, a⟩ := H.active_load e
  rw [H.load_win a.win, glow_win a.win]
  simp only [Matrix.IsSymm, Vega.ray, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

lemma lift_iris (b) : LiftsOn (iris P) (V.win b) := by
  have l := lift_u (S := V.win b) (fun _ hw => (H.sr_exact hw.1.1).low.ne_zero)
  exact ((LiftsOn.const _).mul ((LiftsOn.const _).sub (l.pow 2))).smoothTransition

/-- External cuts at the edges of each window are immaterial:
both the amplitude and the wave load are supported well within.
Use a sequence of strict tests. -/
lemma cross_edge {D R : Type} [Reps D R] [Zero D]
    {f : KV 4 → D} (nz : ∀ x, f x ≠ 0 → Active V b x)
    (lift : LiftsOn f (V.win b)) : Lifts f := by
  have cap_ok : LiftsOn f (cap P b) := by
    apply gate ((H.sun.light b).apply 2).abs
      (c := 0.32 * P.p) (nz := fun x e => (nz x e).edge)
    · linarith only [H.p_pos]
    exact lift.mono (fun _ hx => ⟨hx.1, std_le hx.2.le⟩)
  have r : Lifts P.R :=
    ((AxK.model_srad.lifts).sub (.const 3)).div (.const _) (fun _ _ => H.s_pos.ne')
  have z : Lifts (fun x => isom b x 3) := by
    cases b
    · exact LiftsOn.id.apply 3
    · exact (LiftsOn.id.apply 3).neg
  refine gate (r.sub (.const rp)).abs
    (show 0.04 * P.ep < 0.18 * P.ep by linarith only [H.ep_pos]) (fun x e => (nz x e).radial) ?_
  refine gate (z.neg.mono (Set.subset_univ _)) (show (-2 : K) < 0 by norm_num)
    (fun x e => neg_le_neg (H.orient (nz x e).win.1)) ?_
  refine gate (AxK.model_srad.lifts.neg.mono (Set.subset_univ _)) (show -(5 / 2 : K) < 0 by norm_num)
    (fun x e => neg_le_neg (H.round (nz x e).win.1.1).1.le) ?_
  refine gate (lift_u (fun _ hx => (neg_neg_iff_pos.mp hx.2).ne'))
    (show 0.659 * P.p < 0.66 * P.p by linarith only [H.p_pos]) (fun x e => (nz x e).angle) ?_
  exact cap_ok.mono (fun _ hx =>
    ⟨⟨std_le hx.1.1.1.2.le, std_le hx.2.le⟩, (neg_neg_iff_pos.mp hx.1.1.2).le⟩)

section Time

omit H in
lemma shift_u (t x) : u (AxK.shiftT t x) = u x := by
  rw [u, AxK.cylrad_shiftT, AxK.srad_shiftT]; rfl

lemma stamp (d) (hx : x ∈ V.win b) :
    AxK.shiftT d x ∈ V.win b ∧ labels V b (AxK.shiftT d x) = labels V b x := by
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [Pier.R, AxK.srad_shiftT]
    exact hx.1.1.1
  · rw [shift_u]; exact hx.1.1.2
  · cases b <;> exact hx.1.2
  · rw [H.sun.shift hx.1]
    exact hx.2
  · rw [labels, H.sun.shift hx.1]
    rfl

lemma not_stamp (d) (hx : x ∉ V.win b) : AxK.shiftT d x ∉ V.win b := by
  intro e; apply hx
  simpa only [← AxK.shiftT_add, neg_add_cancel, AxK.shiftT_zero] using (H.stamp (-d) e).1

lemma sing_time : AxK.StationaryAt (sing V h s b) x := by
  intro d
  by_cases hw : x ∈ V.win b
  · rw [sing_win (H.stamp d hw).1, sing_win hw, (H.stamp d hw).2, iris, shift_u]
    rfl
  · rw [sing_off (H.not_stamp d hw), sing_off hw]

lemma load_time : AxK.StationaryAt (load V s) x := by
  intro d
  unfold load
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hw : x ∈ V.win b
  · rw [glow_win (H.stamp d hw).1, glow_win hw, (H.stamp d hw).2, H.sun.time hw d, iris, shift_u]
    rfl
  · rw [glow_off (H.not_stamp d hw), glow_off hw]

end Time

variable [ElemTheory] [ArcTheory]

lemma iris_wide (hx : x ∈ band P) : Hol (iris P) (P.box 0 x) := by
  let lo := (0.644 * P.p) ^ 2
  let hi := (0.659 * P.p) ^ 2
  have coeff : Price 0 (hi - lo)⁻¹ := by
    rw [show hi - lo = (0.659 ^ 2 - 0.644 ^ 2) * P.p ^ 2 by unfold hi lo; ring]
    norm_num
    zprice [H.p_exact]
  have sr := (AxK.hol_srad (H.sr_exact hx).low).mono
    (show P.box 0 x ⊆ _ from fun _ e => e.1)
  have num : Hol (fun y => (AxK.cylrad y) ^ 2) (P.box 0 x) := by
    simp only [AxK.cylrad_sq]
    exact ((Hol.id.apply 1).pow 2).add ((Hol.id.apply 2).pow 2)
  have sq : Hol (fun y => (u y) ^ 2) (P.box 0 x) := by
    simp only [u, div_pow]
    refine num.div (sr.pow 2) (p := 0) (fun y e => ?_)
    zprice [H.sr_exact (H.near_band hx e)]
  refine (hol_smoothTransition ((hi - lo)⁻¹ * (hi - (u x) ^ 2))).comp
    ((Hol.const (hi - lo)⁻¹).mul ((Hol.const hi).sub sq)) (fun y e => ?_)
  have ux : Price 0 (u x) := by unfold u; zprice [H.cyl_price hx, H.sr_exact hx]
  rw [mem_disc, ← mul_sub, sub_sub_sub_cancel_left, sq_sub_sq (u x)]
  change High 0 ((hi - lo)⁻¹ * _)
  zprice [ux, coeff, (H.u_high hx e.1).sub_symm]

lemma sing_lifts (t0 : 0 ≤ t) (hp : ∀ b, Buoyant t h (s b)) : Lifts (sing V h s b) :=
  H.cross_edge (fun _ => H.active_sing)
    (((H.lift_iris b).mul ((H.lift_labels b).post (H.note_reg t0 (hp b)).lifts)).congr
      (fun _ e => (sing_win e).symm))

lemma load_lifts (t0 : 0 ≤ t) (hp : ∀ b, Thrum t k (s b)) : Lifts (load V s) :=
  LiftsOn.sum fun b _ => H.cross_edge (fun _ => H.active_glow)
    (((((H.lift_iris b).pow 2).mul
      ((H.lift_labels b).post (H.energy_reg t0 (hp b)).lifts)).smul
      (H.sun.beam b)).congr (fun _ e => (glow_win e).symm))

omit [AxK.Theory] in
lemma sing_price (t0 : 0 ≤ t) (hp : ∀ b, Buoyant t h (s b)) : Price 0 (sing V h s) := by
  refine price_pi_iff.mpr fun b => price_pi_iff.mpr fun x => ?_
  by_cases hw : x ∈ V.win b
  · rw [sing_win hw]
    exact ((iris_price _ _).mul ((H.note_reg t0 (hp b)).price _)).mono (by simp)
  · rw [sing_off hw]; exact .zero

omit [AxK.Theory] in
lemma sing_change (t0 : 0 ≤ t) (hp : ∀ b, Buoyant t h (s b))
    (hp' : ∀ b, Buoyant t h (s' b)) (hd : ∀ b, Thrum t k (s b - s' b)) :
    Price (k - h) (sing V h s - sing V h s') := by
  refine price_pi_iff.mpr fun b => price_pi_iff.mpr fun x => ?_
  rw [Pi.sub_apply, Pi.sub_apply]
  by_cases hw : x ∈ V.win b
  · rw [sing_win hw, sing_win hw, ← mul_sub]
    exact ((iris_price _ _).mul (H.note_change t0 (hp b) (hp' b) (hd b) _)).mono (zero_add _).ge
  · rw [sing_off hw, sing_off hw]; exact Price.zero.sub .zero

omit [AxK.Theory] in
lemma load_price (t0 : 0 ≤ t) (hp : ∀ b, Thrum t k (s b)) : Price k (load V s) := by
  refine price_pi_iff.mpr fun x => Price.sum (fun b _ => ?_)
  by_cases hw : x ∈ V.win b
  · rw [glow_win hw]
    have i : Price 0 (iris P x ^2) := by zprice [iris_price P x]
    exact ((i.mul ((H.energy_reg t0 (hp b)).price _)).smul (H.sun.cost hw)).mono (by simp)
  · rw [glow_off hw]; exact .zero

omit [AxK.Theory] [ElemTheory] [ArcTheory] in
lemma t0 (ht : t = r.w ∨ t = P.T) : 0 ≤ t := H.w_pos.le.trans (H.widen ht).1

omit [AxK.Theory] [ElemTheory] [ArcTheory] in
lemma scope (ht : t = r.w ∨ t = P.T) (hx : x ∈ V.win b) {f} (hf : Reg t k f) :
    Hol (fun y => f (labels V b y)) (P.box t x) := by
  have l := (H.sun.wide hx.1).mono (box_mono (H.widen ht).1)
  refine (hf.hol (labels V b x)).comp (f := labels V b) ((l.apply 1).pair (l.apply 2)) (fun y e => ?_)
  have d := H.sun.stable ht hx.1 e
  exact High.pair (d.apply 1) (d.apply 2)

lemma sing_wide (ht : t = r.w ∨ t = P.T) (hp : ∀ b, Buoyant t h (s b)) :
    Hol (sing V h s b) (P.box t x) := by
  by_cases hx : x ∈ V.win b
  · have l := H.scope ht hx (H.note_reg (H.t0 ht) (hp b))
    have i := (H.iris_wide hx.1.1).mono (box_mono (H.t0 ht))
    exact (i.mul l).congr (fun _ e => (sing_win (H.near_win ht hx e)).symm)
  · exact (Hol.const 0).congr (fun _ e => (sing_off
      (fun w => hx (H.near_win ht w (box_symm e)))).symm)

lemma load_wide (ht : t = r.w ∨ t = P.T) (hp : ∀ b, Thrum t k (s b)) :
    Hol (load V s) (P.box t x) := by
  refine Hol.sum (fun b _ => ?_)
  by_cases hx : x ∈ V.win b
  · have l := H.scope ht hx (H.energy_reg (H.t0 ht) (hp b))
    have i := (H.iris_wide hx.1.1).mono (box_mono (H.t0 ht))
    exact (((i.pow 2).mul l).smul ((H.sun.arc hx).mono (box_mono (H.widen ht).1))).congr
      (fun _ e => (glow_win (H.near_win ht hx e)).symm)
  · exact (Hol.const 0).congr (fun _ e => (glow_off
      (fun w => hx (H.near_win ht w (box_symm e)))).symm)

end Sky

end Aperture

/-!
Conservation of transported load in the illuminated window,
and everywhere away from the edge (tip).
-/

section Conservation

variable {s s' : Score} {b : Bool} {x : KV 4}

open EE.Spot Filter

def code (P : Pier) (x : KV 4) : Slot := (P.s⁻¹ * x 1, x 2)

def last : KV 4 := Pi.single 3 1

def unit : KMat 4 4 := Matrix.vecMulVec last last

lemma constant_last {f : KV 4 → K} (P : Pier) (c : Slot → K)
    (e : ∀ᶠ y in hood x, f y = c (code P y)) :
    difZ f x last = 0 := by
  refine Eq.trans (difZ_congr_line ?_) (difZ_const (c (code P x)) x last)
  filter_upwards [(limZ_line x last).tendsto.eventually e] with t ht
  simpa [code, last, Pi.single_apply] using ht

lemma boxed_nice [AxK.Theory] {F : Layer} (h : Hol F (P.box t x)) : niceM F x :=
  let ⟨_, e⟩ := near_box P t x
  niceM_zoom.mpr ⟨_, h.mono e⟩

lemma col_last (F : KMat 4 4) : F.col 3 = F *ᵥ last := by
  simp [last, Matrix.mulVec_single]

lemma unit_zero {i j} (h : i ≠ 3 ∨ j ≠ 3) : unit i j = 0 := by
  rcases h with e | e <;> simp [unit, Matrix.vecMulVec, last, Pi.single_apply, e]

variable [Cal.ZoomTheory]

lemma current {F : Layer} (P : Pier) (c : Slot → K)
    (ruled : ∀ i, christ g x i 3 3 = 0)
    (e : ∀ᶠ y in hood x, F y = c (code P y) • unit) :
    divDen g F x = 0 := by
  have pat i j : ∀ᶠ y in hood x, F y i j = c (code P y) * unit i j :=
    e.mono fun _ h => by rw [h]; rfl
  funext i
  rw [divDen, EE.divDen, Pi.zero_apply]
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => ?_)
    (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_)).trans (add_zero _)
  · rw [dm, Matrix.of_apply, D_zoom]
    by_cases h : a = 3
    · subst a
      exact constant_last P (fun z => c z * unit 3 i) (pat 3 i)
    refine Eq.trans (difZ_congr ?_ _) (difZ_const 0 x _)
    exact (pat a i).mono fun _ d => d.trans (by rw [unit_zero (.inl h), mul_zero])
  · by_cases h : a ≠ 3 ∨ b ≠ 3
    · rw [hood_self (pat a b), unit_zero h, mul_zero, mul_zero]
    · push Not at h
      rw [h.1, h.2, ruled, zero_mul]

lemma orientation {d : KV 4 → K} (nd : nice d x) (nz : d x ≠ 0) :
    ∃ s : K, ∀ᶠ y in hood x, d y ≠ 0 ∧ d y = s * |d y| := by
  rcases lt_or_gt_of_ne nz with l|r
  · refine ⟨-1, (nd.neg.eventually_pos (neg_pos.mpr l)).mono ?_⟩
    intro y hy
    have n := neg_pos.mp hy
    exact ⟨n.ne, by rw [abs_of_neg n, neg_one_mul, neg_neg]⟩
  · exact ⟨1, (nd.eventually_pos r).mono fun y hy =>
      ⟨hy.ne', by rw [one_mul, abs_of_pos hy]⟩⟩

omit [Cal.ZoomTheory] in
lemma pull_square (F : KMat 4 4) (nz : F.det ≠ 0) (s c : K) (e : F.det = s * |F.det|) :
    F.det • (F⁻¹ * (c • |F.det|⁻¹ • Matrix.vecMulVec (F.col 3) (F.col 3)) * (F⁻¹)ᵀ)
    = (s * c) • unit := by
  have coeff : F.det * (c * |F.det|⁻¹) = s * c :=
    calc
      _ = (s * |F.det|) * (c * |F.det|⁻¹) := congrArg (· * _) e
      _ = _ := by field_simp [abs_ne_zero.mpr nz]
  rw [smul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, coeff, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose, col_last, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ nz.isUnit, Matrix.one_mulVec]; rfl

namespace Sky

variable [AxK.Theory] (H : Sky V r g)

include H

lemma seat_germ (w : x ∈ V.win b) (safe : x ∉ tip P) :
    ∀ᶠ a in hood (V.addr b x), V.pos b a ∈ V.win b ∧
      iris P (V.pos b a) = 1 ∧ V.addr b (V.pos b a) = a ∧
      labels V b (V.pos b a) = code P a := by
  have t := tendsto_hood (H.sun.chart w).nice
  rw [H.sun.forward w] at t
  have e : ∀ᶠ y in hood x, y ∈ P.box P.T x := near_box ..
  filter_upwards [t.eventually e, H.sun.back w] with a ha addr
  have win := H.safe.win w ha
  have ok := H.iris_full win.1.1 (fun tip => safe (H.safe.tip tip (box_symm ha)))
  have eq (y) : labels V b y = code P (V.addr b y) :=
    Prod.ext (inv_mul_cancel_left₀ H.s_pos.ne' _).symm rfl
  exact ⟨win, ok, addr, (eq _).trans (congrArg _ addr)⟩

lemma pale (w : x ∈ V.win b) (safe : x ∉ tip P) :
    difZ (sing V h s b ∘ V.pos b) (V.addr b x) last = 0 := by
  refine constant_last P (note V h (s b)) ?_
  filter_upwards [H.seat_germ w safe] with a ha
  rw [Function.comp_apply, sing_win ha.1, ha.2.1, ha.2.2.2, one_mul]

/-- In ray coordinates we have only the last-slot square; its
coefficient is constant on each ruling. -/
lemma pull_current (w : x ∈ V.win b) (safe : x ∉ tip P) :
    divDen (EE.Spot.pull (V.pos b) g) (pullDen (V.pos b) (load V s)) (V.addr b x) = 0 := by
  have j := H.sun.chart w
  obtain ⟨sign, e⟩ := orientation j.nice.jac.det j.det_ne
  refine current P (fun z => sign * energy V (s b) z) (H.sun.ruled w) ?_
  filter_upwards [e, H.seat_germ w safe] with a ori ha
  rw [pullDen, H.load_win ha.1, glow_win ha.1, ha.2.1, one_pow, one_mul,
    ha.2.2.2, Vega.ray, ha.2.2.1]
  exact pull_square _ ori.1 _ _ ori.2

variable [ElemTheory] [ArcTheory]

lemma conserve [EE.Theory] (ht : t = r.w ∨ t = P.T)
    (hp : ∀ b, Thrum t k (s b)) (safe : x ∉ tip P) : divDen g (load V s) x = 0 := by
  have n (y) : niceM (load V s) y := boxed_nice (H.load_wide ht hp)
  by_cases w : ∃ b, x ∈ V.win b
  · obtain ⟨b, w⟩ := w
    have e := (H.sun.chart w).divDen_push (H.cloud.metric _) (n _)
    rw [H.pull_current w safe, Matrix.mulVec_zero, H.sun.forward w] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (H.sun.chart w).det_ne
  · have l := divDen_linear g
    refine (l.congr (n _) ?_).trans (l.zero _)
    have e : ∀ᶠ y in hood x, y ∈ P.box P.T x := near_box ..
    exact e.mono fun y hy => load_off fun b v => w ⟨b, H.safe.win v (box_symm hy)⟩

lemma vocal (hp : ∀ b, Buoyant P.T h (s b)) : Vocal V h (sing V h s) where
  price := H.sing_price H.T_pos.le hp
  time _ _ := H.sing_time
  lifts _ := H.sing_lifts H.T_pos.le hp
  wide _ _ := H.sing_wide (.inr rfl) hp
  support e := (H.active_sing e).win
  pale := H.pale
  heats := by
    rw [H.heat_eq hp]
    exact (H.load_lifts H.T_pos.le (fun b => (hp b).toThrum)).neg

end Sky

end Conservation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play
