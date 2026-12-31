module
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFHarpStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The strip chart

We compute with the strip of ADS junction fields and the scalar
oscillator. We include an arc calculus tracking the anisotropic
widths of the operands.

Proof of `StripTheory` (belt strips of ADS jbelt and janchor).

* `Glide`: an arc moving in a disc. To test uniform analyticity
  properties (`Hol` on each disc) is to test on each glide.
  `Skim` parametrizes the variation relative to a size.
  `Thread` is a cost-zero coefficient that composes with these tests
  (e.g. the periodic oscillator data).
* `Chart`: algebra and regularity of the strip correspondence,
  taking actual Floquet fields to stripped fields. The coordinate
  choice normalizes both the oscillator center and width while not
  changing the affine circuit parameter. This makes products and
  moments convenient. `Chart.Box` gives conservative costs.
* `Chart.dif_dress`: change of variables formula for derivatives.
  `potential_identity` and `reduction` are the classical and quantum
  identities for the oscillator operator; even in a chamber not
  matching the pitch, all the terms fit into the rail potential and
  lower-order multiplier (besides principal radial and angular terms).
* End: integration of zero-profile-mode products (for the projected
  pairing) and widths after the special modulation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

noncomputable section
@[expose] public section
section
open scoped ZoomCalc.ZRead KArith

open ZoomCalc Set
open scoped ComplexConjugate

variable [Zoom]

/-! ## Width test on arcs -/

section Glide

variable {A : Type} [Arcs A] [Sub A] [Prices A]

/-- Test arc moving within one disc. -/
structure Glide (w : ℝ) (f : K → A) : Prop where
  arc : Arc f
  gap {t s : K} : t ∈ delta → s ∈ delta → High w (f t - f s)

/-- Test arc with width `w` relative to cost `c`. -/
structure Skim (w c : ℝ) (f : K → A) : Prop extends Glide (w - c) f where
  cost {t : K} : t ∈ delta → Price (-c) (f t)

variable {r s : ℝ} {γ : K → A}

theorem Glide.mono (h : Glide r γ) (e : s ≤ r) : Glide s γ :=
  ⟨h.arc, fun ht hu => (h.gap ht hu).mono e⟩

theorem Glide.moves (h : Glide r γ) : MapsTo γ delta (disc r (γ 0)) :=
  fun _ ht => h.gap ht zero_mem_delta

end Glide

section
variable {A : Type} [Arcs A] [AddCommGroup A] [Prices A] [PriceGroup A]
  {r s : ℝ} {γ : K → A} {x : A}

theorem Glide.of (h : Arc γ) (g : MapsTo γ delta (disc r x)) : Glide r γ :=
  ⟨h, fun ht hu => (mem_disc.mp (g ht)).sub_trans (mem_disc.mp (g hu)).sub_symm⟩

theorem glide_iff {B : Type} [Arcs B] {f : A → B} :
    (∀ x, Hol f (disc r x)) ↔
    ∀ ⦃γ : K → A⦄, Glide r γ → Arc (fun t => f (γ t)) :=
  ⟨fun h _ g => h _ g.arc g.moves, fun h _ _ a m => h (.of a m)⟩

theorem Glide.const (x : A) : Glide r (fun _ => x) :=
  .of (.const x) fun _ _ => mem_disc_self (x := x)

theorem Glide.capture {p} (h : Glide r γ) {t} (ht : t ∈ delta) (hp : Price p (γ t))
    (e : p ≤ r) {u} (hu : u ∈ delta) : Price p (γ u) := by
  rw [← sub_add_cancel (γ u) (γ t)]
  exact (((h.gap hu ht).mono e).price).add hp

theorem Skim.capture {w c} (h : Glide r γ) (e : w - c ≤ r) (hw : 0 ≤ w)
    {t} (ht : t ∈ delta) (hp : Price (-c) (γ t)) : Skim w c γ :=
  ⟨h.mono e, h.capture ht hp (by karith [hw, e])⟩

theorem Skim.const {w c} {a : A} (ha : Price (-c) a) : Skim w c (fun _ => a) :=
  ⟨.const _, fun _ => ha⟩

omit [PriceGroup A]
theorem Skim.weaken {w a b} (h : Skim w a γ) (e : a ≤ b) : Skim w b γ :=
  ⟨h.toGlide.mono (by karith [e]), fun ht => (h.cost ht).mono (neg_le_neg e)⟩

theorem Skim.send {w a} (h : Skim w a γ) (e : r ≤ w - a) : Glide r γ :=
  h.toGlide.mono e

end

theorem arc_if_live {A : Type} [Arcs A] [Zero A] {γ : K → A}
    (h : ∀ t ∈ delta, γ t ≠ 0 → Arc γ) : Arc γ := by
  by_cases l : ∃ t ∈ delta, γ t ≠ 0
  · obtain ⟨_, ht, e⟩ := l; exact h _ ht e
  push Not at l
  exact (Arc.const 0).congr fun t ht => (l t ht).symm

theorem Width2.glide_iff {w r : ℝ} {A : Type} [Arcs A] {g : K × K → A} :
    Width2 r w g ↔ ∀ ⦃x s : K → K⦄, Glide r x → Glide w s → Arc (fun t => g (x t, s t)) :=
  ⟨fun h x s hx hs => h (x 0, s 0) (hx.arc.pair hs.arc)
    fun _ ht => ⟨hx.moves ht, hs.moves ht⟩,
   fun h _ _ a m => h (.of a.fst fun _ ht => (m ht).1) (.of a.snd fun _ ht => (m ht).2)⟩

theorem Width2.arc {w r : ℝ} {A : Type} [Arcs A] {g : K × K → A}
    (h : Width2 r w g) {x s : K → K} (hx : Glide r x) (hs : Glide w s) :
    Arc (fun t => g (x t, s t)) :=
  glide_iff.mp h hx hs

theorem glide_four {w : ℝ} {X : K → K4} :
    Glide w X ↔ ∀ i, Glide w (fun t => X t i) :=
  ⟨fun h i => ⟨h.arc.apply i, fun ht hs => (h.gap ht hs).apply i⟩,
   fun h => ⟨arc_pi_iff.mpr fun i => (h i).arc,
      fun ht hs => high_pi_iff.mpr fun i => (h i).gap ht hs⟩⟩

section
variable {r w s a b : ℝ} {f g : K → K}

theorem Glide.neg (h : Glide r f) : Glide r (fun t => -f t) :=
  ⟨h.arc.neg, by intro t s ht hs; rw [neg_sub_neg]; exact h.gap hs ht⟩

theorem Glide.add (h : Glide r f) (k : Glide r g) : Glide r (fun t => f t + g t) := by
  refine ⟨h.arc.add k.arc, fun {t s} ht hs => ?_⟩
  rw [add_sub_add_comm]
  exact (h.gap ht hs).add (k.gap ht hs)

theorem Glide.sub (h : Glide r f) (k : Glide r g) : Glide r (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Glide.times (h : Glide r f) {x : K} (hx : Price a x) (e : s ≤ a + r) :
    Glide s (fun t => x * f t) := by
  refine ⟨(Arc.const _).mul h.arc, fun ht hs => ?_⟩
  rw [← mul_sub]
  exact (hx.mul_high (h.gap ht hs)).mono e

theorem Glide.phase [ElemTheory] (h : Glide 0 f) :
    Arc (fun t => KC.phase (f t)) :=
  h.arc.phase fun _ ht => (h.gap ht zero_mem_delta).price

theorem Skim.neg (h : Skim w a f) : Skim w a (fun t => -f t) :=
  ⟨h.toGlide.neg, fun ht => (h.cost ht).neg⟩

theorem Skim.add (h : Skim w a f) (k : Skim w a g) : Skim w a (fun t => f t + g t) :=
  ⟨h.toGlide.add k.toGlide, fun ht => (h.cost ht).add (k.cost ht)⟩

theorem Skim.sub (h : Skim w a f) (k : Skim w a g) : Skim w a (fun t => f t - g t) :=
  ⟨h.toGlide.sub k.toGlide, fun ht => (h.cost ht).sub (k.cost ht)⟩

theorem Skim.mul (h : Skim w a f) (k : Skim w b g) : Skim w (a + b) (fun t => f t * g t) := by
  refine ⟨⟨h.arc.mul k.arc, fun {t s} ht hs => ?_⟩, fun ht => ?_⟩
  · rw [show f t * g t - f s * g s = f t * (g t - g s) + (f t - f s) * g s by karith]
    exact (((h.cost ht).mul_high (k.gap ht hs)).mono (by karith)).add
      (((h.gap ht hs).mul_price (k.cost hs)).mono (by karith))
  · rw [neg_add]
    exact (h.cost ht).mul (k.cost ht)

theorem Skim.mul₀ (h : Skim w a f) (k : Skim w 0 g) : Skim w a (fun t => f t * g t) :=
  (h.mul k).weaken (by karith)

theorem Skim.pre (h : Skim w 0 f) (k : Skim w b g) : Skim w b (fun t => f t * g t) :=
  (h.mul k).weaken (by karith)

theorem Skim.sq (h : Skim w a f) : Skim w (a + a) (fun t => f t ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem Skim.half (h : Skim w a f) : Skim w a (fun t => f t / 2) := by
  simp only [div_eq_mul_inv]
  exact h.mul₀ (.const (by zprice []))

end

/-! ### The plane coefficients move uniformly -/

/-- Unitary-scale coefficient (bounded and nonexpanding). -/
structure Thread (w : ℝ) (f : K → K) : Prop where
  uniform : UniformZ w f
  price (x : K) : Price 0 (f x)
  dif (x : K) : Price 0 (difZ f x 1)

variable {w r : ℝ}

section
variable [ArcTheory]

theorem Glide.transport {γ f : K → K} {a} (h : Glide r γ)
    (hol : ∀ x, Hol f (disc w x)) (e : w ≤ r) (d : ∀ x, Price a (difZ f x 1)) :
    Glide (a + r) (fun t => f (γ t)) := by
  refine ⟨glide_iff.mp hol (h.mono e), fun {t s} ht hs => ?_⟩
  refine (hol (γ 0)).high_sub_of_difZ ?_
    ((h.mono e).moves ht) ((h.mono e).moves hs) (h.gap ht hs)
  intro x _ v hv
  rw [((hol x).at_disc mem_disc_self).difZ_eq_smul]
  exact (hv.smul (d x)).mono (by karith)

theorem Glide.transport₀ {γ f : K → K} (h : Glide r γ)
    (u : UniformZ w f) (e : w ≤ r) (d : ∀ x, Price 0 (difZ f x 1)) :
    Glide r (fun t => f (γ t)) :=
  (h.transport u.hol e d).mono (by karith)

theorem Thread.skim {f γ : K → K} (t : Thread w f) (h : Glide r γ) (e : w ≤ r) :
    Skim r 0 (fun x => f (γ x)) :=
  ⟨(h.transport₀ t.uniform e t.dif).mono (by karith), fun _ => (t.price _).mono (by karith)⟩

theorem uniform_derivative {A B R S : Type}
    [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]
    [TransferTheory] [FilterTheory] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [RepsCart A R] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [RepsCart B S] {f : A → B} (h : UniformZ w f) (v : A) :
    UniformZ w (fun x => difZ f x v) := by
  refine ⟨?_, fun x => (h.hol x).hol_difZ_const (.disc _ _) v⟩
  exact (h.lifts.difZ_local (fun x _ => ⟨subset_univ _, h.hol x⟩)).comp
    (f := fun x => (x, v)) (.pair .id (.const v)) (fun _ _ => ⟨trivial, trivial⟩)

theorem Thread.inv {f : K → K} (h : Thread w f) (e : ∀ x, ExactPrice 0 (f x)) :
    Thread w (fun t => (f t)⁻¹) := by
  refine ⟨⟨?_, fun x => (h.uniform.hol x).inv (fun t _ => e t)⟩,
    fun x => by zprice [e x], fun x => ?_⟩
  · zread [h.uniform.lifts]
    exact fun _ _ => (e _).ne_zero
  · rw [((h.uniform.hol x).at_disc mem_disc_self).difZ_inv (e x).ne_zero]
    zprice [h.dif x, e x]

end

variable {p : Plane}
section
variable [PlaneTheory]

omit [PlaneTheory] in
private theorem of_six {f : K → K} (u : UniformZ w f) (h : Plane.LimitedSix f) : Thread w f :=
  ⟨u, fun x => (h.value x).price, fun x => (h.dif x).price⟩

theorem thread_ρ (hp : p.Valid w) : Thread w p.ρ :=
  of_six hp.ρ_reg.uniform hp.bounds.ρ

theorem thread_ξ (hp : p.Valid w) : Thread w p.ξ :=
  of_six hp.ξ_reg.uniform hp.bounds.ξ

theorem thread_d (hp : p.Valid w) : Thread w p.d :=
  of_six hp.calculus.d.uniform hp.bounds.d

theorem thread_D (hp : p.Valid w) : Thread w p.D :=
  of_six hp.calculus.D_uniform hp.bounds.D

theorem thread_A (hp : p.Valid w) : Thread w p.A :=
  of_six hp.A_reg.uniform hp.bounds.A

theorem thread_f (hp : p.Valid w) : Thread w p.f :=
  of_six hp.calculus.f.uniform hp.bounds.f

theorem thread_E (hp : p.Valid w) : Thread w p.E :=
  of_six hp.calculus.E.uniform hp.bounds.E

theorem price_W' (hp : p.Valid w) (s) : Price 0 (difZ p.W s 1) := by
  rw [hp.calculus.W_dif]
  zprice [(hp.bounds.A_unit s).exactPrice, (thread_f hp).price s, (thread_ξ hp).price s]

theorem price_ψ' (hp : p.Valid w) (s) : Price 0 (difZ p.ψ s 1) := by
  rw [hp.calculus.ψ_dif]
  zprice [(hp.bounds.ρ_unit s).exactPrice]

variable [ArcTheory]

theorem Glide.W {s : K → K} (h : Glide r s) (hp : p.Valid w) (e : w ≤ r) :
    Glide r (fun t => p.W (s t)) :=
  h.transport₀ hp.calculus.W_uniform e (price_W' hp)

theorem thread_inv (hp : p.Valid w) : Thread w (fun s => (p.ρ s)⁻¹) :=
  (thread_ρ hp).inv fun s => (hp.bounds.ρ_unit s).exactPrice

variable [TransferTheory] [FilterTheory]

omit [PlaneTheory] in
private theorem of_dif_six {f : K → K} (u : UniformZ w f) (h : Plane.LimitedSix f) :
    Thread w (fun s => difZ f s 1) :=
  ⟨uniform_derivative u _, fun s => (h.dif s).price,
   fun s => by simpa only [iterZ_succ, iterZ_zero] using (h.iter 2 (by decide) s).price⟩

theorem thread_ρ' (hp : p.Valid w) : Thread w (fun s => difZ p.ρ s 1) :=
  of_dif_six hp.ρ_reg.uniform hp.bounds.ρ

theorem thread_ξ' (hp : p.Valid w) : Thread w (fun s => difZ p.ξ s 1) :=
  of_dif_six hp.ξ_reg.uniform hp.bounds.ξ

end

/-! ## Chart algebra

Unstripping: to reconstruct a profile at `X` one evaluates its strip
at the corresponding strip point and multiplies by a gauge phase.
-/

namespace Chart
open scoped TensorRing.Gen

variable {l : Label} {f : K4 → KC} {g : K × K → KC}

/-- Regular part of the gauge. -/
def kernel (p : Plane) (y z s : K) : K :=
  y * difZ p.ξ s 1 * (z - y * p.ξ s / 2) +
    difZ p.ρ s 1 * (p.ρ s)⁻¹ * (z - y * p.ξ s) ^ 2 / 2

def gauge (p : Plane) (l : Label) (y : K) (X : K4) : K :=
  l.b * X 0 + l.q * X 1 + (y ^ 2 * l.q / 2 - y * l.b) * p.W (X 3) + l.q * kernel p y (X 2) (X 3)

def pos (p : Plane) (y : K) (X : K4) : K × K := (p.xiCoord y X, X 3)

def dress (p : Plane) (l : Label) (y : K) (g : K × K → KC) (X : K4) : KC :=
  KC.phase (gauge p l y X) * g (pos p y X)

theorem station₀ (p : Plane) (y v) : p.station y v 0 = y * p.W v.2 := zero_add _

theorem station₁ (p : Plane) (y v) :
    p.station y v 1 = - (y * (difZ p.ξ v.2 1 * (p.ρ v.2 * v.1))) -
      y ^ 2 / 2 * (difZ p.ξ v.2 1 * p.ξ v.2 + p.W v.2) := by
  simp only [Plane.station, Plane.site, section4, Plane.getFour, add_zero, zero_sub]

theorem station₂ (p : Plane) (y v) :
    p.station y v 2 = p.ρ v.2 * v.1 + y * p.ξ v.2 := rfl

theorem station₃ (p : Plane) (y v) : p.station y v 3 = v.2 := rfl

theorem position (hp : p.Valid w) (y X) :
    X 2 = p.ρ (X 3) * p.xiCoord y X + y * p.ξ (X 3) := by
  unfold Plane.xiCoord
  rw [mul_div_cancel₀ _ (hp.ρ_pos _).ne', sub_add_cancel]

theorem pos_station (hp : p.Valid w) (y v) : pos p y (p.station y v) = v := by
  unfold pos Plane.xiCoord
  rw [station₂, station₃, add_sub_cancel_right, mul_div_cancel_left₀ _ (hp.ρ_pos _).ne']

theorem gauge_station (hp : p.Valid w) (l y v) :
    gauge p l y (p.station y v) = l.q * p.chirp v := by
  rw [gauge, station₀, station₁, station₂, station₃, kernel, Plane.chirp]
  tensor_ring [mul_inv_cancel₀ (hp.ρ_pos v.2).ne']

theorem strip_dress (hp : p.Valid w) (l y g) : p.strip l y (dress p l y g) = g := by
  funext v
  rw [Plane.strip, dress, gauge_station hp, pos_station hp,
    ← mul_assoc, ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul]

theorem dress_strip (hp : p.Valid w) (hf : Flo l f) (y) : dress p l y (p.strip l y f) = f := by
  funext X
  let v := pos p y X
  let Y := p.station y v
  have Y₂ : Y 2 = X 2 := (position hp y X).symm
  have e : Y + shift4 (X 0 - Y 0) (X 1 - Y 1) 0 = X := by
    apply funext; apply Plane.byFour <;>
      simp only [Pi.add_apply, shift4, Plane.getFour, add_sub_cancel, add_zero, mul_zero, Y₂]
    rfl
  have h := hf Y (X 0 - Y 0) (X 1 - Y 1) 0 IntK.zero
  rw [e] at h
  have a := gauge_station hp l y v
  change gauge p l y Y = _ at a
  rw [gauge, Y₂] at a
  change l.b * Y 0 + l.q * Y 1 + (y ^ 2 * l.q / 2 - y * l.b) * p.W (X 3) +
    l.q * kernel p y (X 2) (X 3) = _ at a
  rw [h, dress, Plane.strip, ← mul_assoc, ← KC.phase_add, ph, smul_eq_mul]
  congr 2
  unfold gauge
  change _ + -(l.q * p.chirp v) = _
  karith [a]

theorem transition (hp : p.Valid w) (hf : Flo l f) (y z v) :
    p.strip l z f v = KC.phase (p.slip l z (y - z) v) * p.strip l y f (p.nudge (y - z) v) := by
  have ex : pos p y (p.station z v) = p.nudge (y - z) v := by
    rw [pos, Plane.xiCoord, station₂, station₃, Plane.nudge, Plane.d]
    exact Prod.ext (by dsimp; tensor_ring [mul_inv_cancel₀ (hp.ρ_pos v.2).ne']) rfl
  nth_rw 1 [← dress_strip hp hf y]
  rw [Plane.strip, dress, ← mul_assoc, ← KC.phase_add, ex]
  suffices -(l.q * p.chirp v) + gauge p l y (p.station z v) = p.slip l z (y - z) v by rw [this]
  rw [← gauge_station hp l z]
  simp only [gauge, kernel, station₂, station₃, Plane.slip, Plane.D, Plane.d]
  tensor_ring [mul_inv_cancel₀ (hp.ρ_pos v.2).ne']

def Twists (m : K) (g : K × K → KC) : Prop :=
  ∀ x s k : K, IntK k →
    g (x, s + k * (2 * K.pi)) = KC.phase (k * (2 * K.pi) * m) * g (x, s)

theorem flo_dress [PlaneTheory] (hp : p.Valid w) (l y g) :
    Flo l (dress p l y g) ↔ Twists (p.retune y l).ell g := by
  have E X a b k (hi : IntK k) :
      dress p l y g (X + shift4 a b k) = ph l a b k • dress p l y g X ↔
      g ((pos p y X).1, (pos p y X).2 + k * (2 * K.pi)) =
        KC.phase (k * (2 * K.pi) * (p.retune y l).ell) * g (pos p y X) := by
    have C : (pos p y (X + shift4 a b k)) = ((pos p y X).1, (pos p y X).2 + k * (2 * K.pi)) := by
      simp only [pos, Plane.xiCoord, Pi.add_apply, shift4, Plane.getFour, add_zero]
      rw [mul_comm _ k, hp.ρ_reg.wraps _ _ hi, hp.ξ_reg.wraps _ _ hi]
    have G : l.b * a + l.q * b + 2 * K.pi * (l.ell * k) + gauge p l y X =
        gauge p l y (X + shift4 a b k) + k * (2 * K.pi) * (p.retune y l).ell := by
      simp only [gauge, kernel, Pi.add_apply, shift4, Plane.getFour, add_zero]
      rw [mul_comm (2 * K.pi) k, hp.calculus.W_quasi _ _ hi,
        hp.ξ_reg.wraps _ _ hi, hp.ξ_reg.dif_periodic _ _ hi,
        hp.ρ_reg.wraps _ _ hi, hp.ρ_reg.dif_periodic _ _ hi]
      change _ = _ + k * (2 * K.pi) * (l.ell + p.c * y * (2 * l.b - y * l.q))
      karith
    rw [dress, dress, C, ph, smul_eq_mul, ← mul_assoc (KC.phase _), ← KC.phase_add, G,
      KC.phase_add, mul_assoc (KC.phase _), mul_right_inj' (KC.phase_ne_zero _)]
  constructor
  · intro h x s k hi
    have t := (E _ _ _ _ hi).mp (h (p.station y (x, s)) 0 0 k hi)
    rwa [pos_station hp] at t
  · exact fun h X a b k hi => (E X a b k hi).mpr (h _ _ _ hi)

theorem price (hp : p.Valid w) (hf : Flo l f) (y a) :
    Price a f ↔ Price a (p.strip l y f) := by
  constructor
  · exact fun h => price_pi_iff.mpr fun v =>
      ((ExactPrice.phase _).price.mul (h.apply _)).mono (by karith)
  · intro h
    rw [← dress_strip hp hf y]
    exact price_pi_iff.mpr fun X =>
      ((ExactPrice.phase _).price.mul (h.apply _)).mono (by karith)

theorem live (p : Plane) (l y g X) :
    dress p l y g X ≠ 0 ↔ g (pos p y X) ≠ 0 := by
  simp [dress, KC.phase_ne_zero]

theorem detect (hp : p.Valid w) (hf : Flo l f) (y X) :
    f X ≠ 0 ↔ p.strip l y f (p.xiCoord y X, X 3) ≠ 0 := by
  nth_rw 1 [← dress_strip hp hf y]
  exact live ..

/-! ## Regularity

Both directions quantitatively, with generous costs. -/

structure Box (p : Plane) (w : ℝ) (l : Label) (y : K) (r : ℝ) : Prop where
  valid : p.Valid w
  geom : w ≤ r
  y_cost : Price (-r) y
  q_cost : Price (-r) l.q
  b_cost : Price (-(r + r)) l.b

private theorem box_exists (hp : p.Valid w) (l y) (a : ℝ) : ∃ r, a ≤ r ∧ Box p w l y r := by
  obtain ⟨c, hc⟩ := exists_price (y, l.q, l.b)
  let r := max a (max w (-c))
  have e : w ≤ r := le_max_of_le_right (le_max_left ..)
  have d : -c ≤ r := le_max_of_le_right (le_max_right ..)
  have h := hc.mono (show -r ≤ c by karith [d])
  exact ⟨r, le_max_left .., hp, e, h.fst, h.snd.fst,
    h.snd.snd.mono (by karith [hp.nonneg, e])⟩

def Spread (r : ℝ) (f : K4 → KC) : Prop := ∀ X, f X ≠ 0 → Price (-r) (X 2)

namespace Box

variable {y : K} (box : Box p w l y r)
include box

theorem nonneg : 0 ≤ r := box.valid.nonneg.trans box.geom

private theorem triple : w ≤ 3 * r := by karith [box.geom, box.nonneg]

variable [PlaneTheory]

theorem extent (X : K4) : Price (-r) (pos p y X).1 ↔ Price (-r) (X 2) := by
  change Price (-r) (p.xiCoord y X) ↔ _
  have A := (box.valid.bounds.ρ_unit (X 3)).exactPrice
  have B := (thread_ξ box.valid).price (X 3)
  constructor
  · intro h
    rw [position box.valid y X]
    zprice [A, h, box.y_cost, B]
  · intro h
    unfold Plane.xiCoord
    zprice [A, h, box.y_cost, B]

theorem span (hf : Spread r f) : SpanX r (p.strip l y f) := by
  intro v hv
  rw [← pos_station box.valid y v]
  exact (box.extent _).mpr (hf _ (right_ne_zero_of_mul hv))

theorem spread (hg : SpanX r g) : Spread r (dress p l y g) :=
  fun X h => (box.extent X).mp (hg _ ((live ..).mp h))

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem glide_pos_gauge {X : K → K4} (h : Glide (3 * r) X)
    {t} (ht : t ∈ delta) (bound : Price (-r) (X t 2)) :
    Glide r (fun u => (pos p y (X u)).1) ∧ Glide r (fun u => (pos p y (X u)).2) ∧
    Glide 0 (fun u => gauge p l y (X u)) := by
  have hr := box.nonneg
  have hp := box.valid
  have e := box.triple
  have v := glide_four.mp h
  have z := Skim.capture (w := 3 * r) (v 2) (by karith [hr]) (by karith [hr]) ht bound
  have s := v 3
  have ξ := (thread_ξ hp).skim s e
  have Y := Skim.const (w := 3 * r) box.y_cost
  have c := Y.mul₀ ξ
  have i := (thread_inv hp).skim s e
  unfold pos Plane.xiCoord
  simp only [div_eq_mul_inv]
  refine ⟨((z.sub c).mul₀ i).send (by karith [hr]), s.mono (by karith [hr]), ?_⟩
  have a := (Y.mul₀ ((thread_ξ' hp).skim s e)).mul (z.sub c.half)
  have b := (((thread_ρ' hp).skim s e).mul₀ i).pre (z.sub c).sq
  have k := a.add b.half
  have eW : Price (-(3 * r)) (y ^ 2 * l.q / 2 - y * l.b) := by zprice [box.y_cost, box.q_cost, box.b_cost]
  exact ((((v 0).times box.b_cost (by karith [hr])).add
    ((v 1).times box.q_cost (by karith [hr]))).add ((s.W hp e).times eW (by karith))).add
    (k.toGlide.times box.q_cost (by karith))

theorem glide_station_chirp {x s : K → K} (hx : Glide (3 * r) x) (hs : Glide (3 * r) s)
    {t} (ht : t ∈ delta) (bound : Price (-r) (x t)) :
    Glide r (fun u => p.station y (x u, s u)) ∧
    Glide 0 (fun u => l.q * p.chirp (x u, s u)) := by
  have hr := box.nonneg
  have hp := box.valid
  have e := box.triple
  have X := Skim.capture (w := 3 * r) hx (by karith [hr]) (by karith [hr]) ht bound
  have ξ := (thread_ξ hp).skim hs e
  have ξ' := (thread_ξ' hp).skim hs e
  have ρ := (thread_ρ hp).skim hs e
  have ρ' := (thread_ρ' hp).skim hs e
  have W := hs.W hp e
  have Y := Skim.const (w := 3 * r) box.y_cost
  have z := ρ.pre X
  refine ⟨glide_four.mpr ?_,
    ((ρ.mul₀ ρ').pre X.sq).half.toGlide.times box.q_cost (by karith)⟩
  apply Plane.byFour <;> simp only [station₀, station₁, station₂, station₃]
  · exact W.times box.y_cost (by karith [hr])
  · exact ((Y.mul (ξ'.pre z)).neg.send (by karith)).sub
      ((((ξ'.mul₀ ξ).send (r := 3 * r) (by karith)).add W).times (Y.sq.half.cost ht) (by karith))
  · exact (z.add (Y.mul₀ ξ)).send (by karith [hr])
  · exact hs.mono (by karith [hr])

end Box

section
variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem lifts_station (hp : p.Valid w) (y) : Lifts (p.station y) := by
  unfold Plane.station section4
  zread [(hp.geometry.site_uniform y).lifts, hp.ρ_reg.uniform.lifts]

theorem lifts_chirp (hp : p.Valid w) : Lifts p.chirp := by
  unfold Plane.chirp
  zread [(thread_ρ' hp).uniform.lifts, hp.ρ_reg.uniform.lifts]
  exact two_ne_zero

omit [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] in
theorem lifts_pos (hp : p.Valid w) (y) : Lifts (pos p y) := by
  unfold pos Plane.xiCoord
  zread [hp.ξ_reg.uniform.lifts, hp.ρ_reg.uniform.lifts]
  exact fun _ _ => (hp.ρ_pos _).ne'

theorem lifts_gauge (hp : p.Valid w) (l y) : Lifts (gauge p l y) := by
  unfold gauge kernel
  zread [hp.ξ_reg.uniform.lifts, (thread_ξ' hp).uniform.lifts, (thread_ρ' hp).uniform.lifts,
    (thread_inv hp).uniform.lifts, hp.calculus.W_uniform.lifts]
  all_goals exact two_ne_zero

variable [ElemTheory]

theorem Box.uniform_strip {y} (b : Box p w l y r) (h : UniformZ r f) (s : Spread r f) :
    UniformZ (3 * r) (p.strip l y f) := by
  refine ⟨?_, glide_iff.mpr ?_⟩
  · unfold Plane.strip
    zread [lifts_station b.valid y, lifts_chirp b.valid, h.lifts]
  intro γ hg
  refine arc_if_live (fun t ht hn => ?_)
  have bound := b.span s _ hn
  have ⟨a, c⟩ := b.glide_station_chirp (x := fun t => (γ t).1) (s := fun t => (γ t).2)
    ⟨hg.arc.fst, fun i j => (hg.gap i j).fst⟩ ⟨hg.arc.snd, fun i j => (hg.gap i j).snd⟩ ht bound
  exact c.neg.phase.mul (glide_iff.mp h.hol a)

theorem Box.uniform_dress {y} (b : Box p w l y r) (h : Lifts g) (s : SpanX r g)
    (width : Width2 r r g) :
    UniformZ (3 * r) (dress p l y g) := by
  refine ⟨?_, glide_iff.mpr ?_⟩
  · unfold dress
    zread [lifts_gauge b.valid l y, lifts_pos b.valid y, h]
  intro X hX
  refine arc_if_live (fun t ht hn => ?_)
  have ⟨a, c, d⟩ := b.glide_pos_gauge hX ht (b.spread s _ hn)
  exact d.phase.mul (width.arc a c)

theorem shape (hp : p.Valid w) (hf : Profile l f) (y) :
    StripShape (p.retune y l).ell (p.strip l y f) := by
  obtain ⟨u, h⟩ := hf.reg
  obtain ⟨a, s⟩ := hf.short
  obtain ⟨c, hc, b⟩ := box_exists hp l y (max (-a) u)
  obtain ⟨ha, hu⟩ := max_le_iff.mp hc
  have s' : Spread c f := fun X hn => (s X hn).mono (by karith [ha])
  have h' : UniformZ c f := ⟨h.lifts, fun X => (h.hol X).mono (disc_anti hu)⟩
  refine ⟨⟨_, b.uniform_strip h' s'⟩, ⟨_, b.span s'⟩, (flo_dress hp l y _).mp ?_⟩
  rw [dress_strip hp hf.flo]
  exact hf.flo

theorem profile (hp : p.Valid w) (l y) (hg : StripShape (p.retune y l).ell g) :
    Profile l (dress p l y g) := by
  obtain ⟨u, h⟩ := hg.reg
  obtain ⟨a, s⟩ := hg.extent
  obtain ⟨c, hc, b⟩ := box_exists hp l y (max a u)
  obtain ⟨ha, hu⟩ := max_le_iff.mp hc
  have s' : SpanX c g := fun v hn => (s v hn).mono (neg_le_neg ha)
  refine ⟨⟨_, b.uniform_dress h.lifts s' ?_⟩, ⟨_, b.spread s'⟩,
    (flo_dress hp l y _).mpr hg.twist⟩
  intro v
  rw [← disc_prod]
  exact (h.hol v).mono (disc_anti hu)

end

/-! ## Differentiating -/

section

variable {A : Type} [Add A] [SMul K A] {x v : A} {f : A → K} {a : K}

theorem give {b : K} (h : HasDifZ f x v a) (e : a = b) :
    HasDifZ f x v b := e ▸ h

theorem pre_mul (b : K) (h : HasDifZ f x v a) :
    HasDifZ (fun t => b * f t) x v (b * a) := by
  simpa only [zero_mul, zero_add] using (HasDifZ.const b).mul h

theorem half (h : HasDifZ f x v a) :
    HasDifZ (fun t => f t / 2) x v (a / 2) := by
  simpa only [div_eq_inv_mul] using pre_mul (2:K)⁻¹ h

theorem through [ArcTheory] {g : K → K} (u : UniformZ w g)
    (h : HasDifZ f x v a) :
    HasDifZ (fun t => g (f t)) x v (a * difZ g (f x) 1) := by
  have i := (u.hol (f x)).at_disc mem_disc_self
  simpa only [i.difZ_eq_smul a, smul_eq_mul] using h.comp i

end

private theorem component (X d : K4) (i) :
    HasDifZ (fun Y => Y i) X d (d i) :=
  (HasDifZ.id (x := X) (v := d)).apply i

section
variable [ArcTheory]

theorem dif_pos (hp : p.Valid w) (y : K) (X d : K4) :
    HasDifZ (pos p y) X d ((d 2 - d 3 * p.stir y (pos p y X)) / p.ρ (X 3), d 3) := by
  have s := component X d 3
  have z := (component X d 2).sub (pre_mul y (through hp.ξ_reg.uniform s))
  have e := (hp.ρ_pos (X 3)).ne'
  apply HasDifZ.pair _ s
  refine give (z.div (through hp.ρ_reg.uniform s) e) ?_
  simp only [pos, Plane.stir, Plane.xiCoord, div_eq_mul_inv, ← inv_pow]
  tensor_ring! [mul_inv_cancel₀ e]

variable [PlaneTheory] [TransferTheory] [FilterTheory]

private def wedge (p : Plane) (y : K) (v : K × K) : K :=
  let s := v.2
  let a := difZ (fun t => difZ p.ξ t 1) s 1
  let c := difZ (fun t => difZ p.ρ t 1) s 1
  let z := p.ρ s * v.1
  (2 * y * a * z + y ^ 2 * a * p.ξ s + c * v.1 * z - p.stir y v ^ 2) / 2

private theorem dif_kernel (hp : p.Valid w) (y : K) (X d : K4) :
    HasDifZ (fun Y => kernel p y (Y 2) (Y 3)) X d
      (p.stir y (pos p y X) * d 2 + wedge p y (pos p y X) * d 3) := by
  have z := component X d 2
  have s := component X d 3
  have e := (hp.ρ_pos (X 3)).ne'
  have ξ := pre_mul y (through hp.ξ_reg.uniform s)
  have L := (pre_mul y (through (thread_ξ' hp).uniform s)).mul (z.sub (half ξ))
  have R := (through (thread_ρ' hp).uniform s).mul ((through hp.ρ_reg.uniform s).inv e)
  refine give (L.add (half (R.mul ((z.sub ξ).pow 2)))) ?_
  simp only [wedge, Plane.stir, pos, Nat.cast_ofNat, Nat.reduceSub, div_eq_mul_inv, ← inv_pow]
  rw [position hp y X, add_sub_cancel_right]
  tensor_ring! [mul_inv_cancel₀ e]

def kick (p : Plane) (l : Label) (y : K) (d : K4) (v : K × K) : K :=
  l.b * d 0 + l.q * d 1 + l.q * p.stir y v * d 2 + p.speed l y v * d 3

theorem dif_gauge (hp : p.Valid w) (l : Label) (y : K) (X d : K4) :
    HasDifZ (gauge p l y) X d (kick p l y d (pos p y X)) := by
  have W := through hp.calculus.W_uniform (component X d 3)
  have L := (pre_mul l.b (component X d 0)).add (pre_mul l.q (component X d 1))
  refine give ((L.add (pre_mul (y ^ 2 * l.q / 2 - y * l.b) W)).add
    (pre_mul l.q (dif_kernel hp y X d))) ?_
  have S : ∀ v, p.speed l y v = (-y * l.b + l.q * y ^ 2 / 2) * difZ p.W v.2 1 + l.q * wedge p y v := by
    intro v
    simp only [Plane.speed, hp.calculus.W_dif, wedge,
      ← eq_sub_of_add_eq (hp.width v.2), ← eq_sub_of_add_eq (hp.center v.2)]
    karith
  rw [kick, S]
  change _ = _ + ((_ * difZ p.W (X 3) 1 + _) * d 3)
  karith

def act (p : Plane) (l : Label) (y : K) (d : K4) (g : K × K → KC) (v : K × K) : KC :=
  ((d 2 - d 3 * p.stir y v) / p.ρ v.2) • dX g v + d 3 • dS g v +
   kick p l y d v • (KC.I * g v)

omit [PlaneTheory] [TransferTheory] [FilterTheory] in
theorem split_dif {v} (h : HolAt g v) (a b) :
    difZ g v (a, b) = a • dX g v + b • dS g v := by
  rw [show (a, b) = a • ((1, 0) : K × K) + b • ((0, 1) : K × K) by ext <;> simp,
    h.difZ_dir_add, h.difZ_dir_smul, h.difZ_dir_smul]
  rfl

variable [ElemTheory]

theorem dif_dress (hp : p.Valid w) (l : Label) (y : K)
    (h : ∀ v, HolAt g v) (X d) :
    difZ (dress p l y g) X d = dress p l y (act p l y d g) X := by
  have a := (dif_pos hp y X d).comp (h _)
  have b := ((dif_gauge hp l y X d).phase.mul a).difZ
  rw [split_dif (h _)] at b
  refine b.trans ?_
  rw [dress, act, show (pos p y X).2 = X 3 from rfl]
  rw [KC.smul_def (kick ..)]
  karith

theorem D_dress (hp : p.Valid w) (l : Label) (y : K)
    (h : ∀ v, HolAt g v) (i) :
    Cal.D i (dress p l y g) = dress p l y (act p l y (Pi.single i 1) g) :=
  funext fun _ => (Cal.D_zoom ..).trans (dif_dress hp l y h _ _)

end

private def radial (p : Plane) (l : Label) (y : K) (g : K × K → KC) (v : K × K) : KC :=
  (p.ρ v.2)⁻¹ • dX g v + (l.q * p.stir y v) • (KC.I * g v)

private theorem components (p : Plane) (l : Label) (y : K) (g) (v) :
    act p l y (Pi.single 0 1) g v = l.b • (KC.I * g v) ∧
    act p l y (Pi.single 1 1) g v = l.q • (KC.I * g v) ∧
    act p l y (Pi.single 2 1) g v = radial p l y g v ∧
    act p l y (Pi.single 3 1) g v = dS g v -
      (p.stir y v / p.ρ v.2) • dX g v + p.speed l y v • (KC.I * g v) := by
  simp [act, kick, radial, neg_div, sub_eq_add_neg]
  exact add_comm _ _

section
variable [ArcTheory]

private theorem radial_hol (hp : p.Valid w) (l y) {v} (h : HolAt g v) :
    HolAt (radial p l y g) v := by
  have ρ := hp.ρ_reg.holAt v.2
  have s := (HolAt.id (x := v)).snd
  have stir : HolAt (p.stir y) v :=
    ((HolAt.const _).mul (((hp.ξ_reg.holAt _).holAt_difZ_const _).comp s)).add
      (((ρ.holAt_difZ_const _).comp s).mul HolAt.id.fst)
  exact (((ρ.inv (hp.ρ_pos _).ne').comp s).smul (h.holAt_difZ_const _)).add
    (((HolAt.const _).mul stir).smul ((HolAt.const _).mul h))

omit [ArcTheory] in
theorem frozen (v : K × K) (f : K → K) :
    HasDifZ (fun t : K × K => f t.2) v (1, 0) 0 := by
  refine (HasDifZ.const (x := v) (v := (1, 0)) (f v.2)).congr_line
    (Filter.Eventually.of_forall fun t => ?_)
  simp

private theorem d_radial (p : Plane) (l : Label) (y : K) {v} (h : HolAt g v) :
    dX (radial p l y g) v = (p.ρ v.2)⁻¹ • dX (dX g) v +
      ((l.q * difZ p.ρ v.2 1) • (KC.I * g v) + (l.q * p.stir y v) • (KC.I * dX g v)) := by
  have ds : HasDifZ (p.stir y) v (1, 0) (difZ p.ρ v.2 1) := by
    refine give ((frozen v (fun s => y * difZ p.ξ s 1)).add
      ((frozen v (fun s => difZ p.ρ s 1)).mul (HasDifZ.id (x := v) (v := (1, 0))).fst)) ?_
    simp
  have dx : HolAt (dX g) v := h.holAt_difZ_const _
  refine (((frozen v (fun s => (p.ρ s)⁻¹)).smul (dx.hasDifZ _)).add
    ((pre_mul l.q ds).smul ((HasDifZ.const KC.I).mul (h.hasDifZ _)))).difZ.trans ?_
  simp only [zero_mul, zero_smul, zero_add]
  rfl

end

private def potential (p : Plane) (l : Label) (z s : K) : K :=
  ((l.b - p.B s * z * l.q) / p.A s) ^ 2 - p.C s * z ^ 2 * l.q ^ 2

private theorem potential_identity (hp : p.Valid w) (l : Label) (y v) :
    p.ρ v.2 ^ 2 * (potential p l (p.station y v 2) v.2 +
      (l.q * p.stir y v) ^ 2 + 2 * l.q * p.speed l y v) =
      p.rail l.q (l.b - y * l.q) v := by
  simp only [Plane.speed, Plane.rail, potential, station₂, Plane.k, Plane.f, Plane.E,
    div_eq_mul_inv, ← inv_pow]
  tensor_ring! [mul_inv_cancel₀ (hp.ρ_pos v.2).ne']

/-- Oscillator expression given function, second normal derivative and
angular derivative values. -/
private def form (p : Plane) (l : Label) (z s σ : K) (v r a : KC) : KC :=
  (p.clockRate s)⁻¹ • ((potential p l z s - 2 * σ * l.q * p.B s / p.A s) • v - r -
    l.q • (KC.I * (2 * a + (difZ p.A s 1 / p.A s) • v)))

private theorem form_linear (p : Plane) (l : Label) (z s σ : K) (v r a c : KC) :
    c * form p l z s σ v r a = form p l z s σ (c * v) (c * r) (c * a) := by
  simp only [form, KC.smul_def]
  karith

private theorem reduction [ArcTheory] (hp : p.Valid w) (l : Label) (y σ)
    (v) (h : HolAt g v) :
    form p l (p.station y v 2) v.2 σ (g v) (radial p l y (radial p l y g) v)
        (act p l y (Pi.single 3 1) g v) =
    p.Φ • (-dX (dX g) v + p.rail l.q (l.b - y * l.q) v • g v -
      (2 * l.q * p.ρ v.2 ^ 2) • (KC.I * dS g v) +
      l.q • (p.railLower σ v.2 * g v)) := by
  rw [(components ..).2.2.2, radial, d_radial _ _ _ h, radial,
    ← potential_identity hp, Plane.railLower, form]
  simp only [Plane.clockRate, one_div, inv_inv, KC.smul_def]
  push_cast
  have ne : (↑(p.ρ v.2) : KC) ≠ 0 := by exact_mod_cast (hp.ρ_pos v.2).ne'
  tensor_ring! [KC.I_mul_I, mul_inv_cancel₀ ne]

private theorem strip_osc (p : Plane) (l : Label) (y σ v) :
    p.strip l y (p.osc l σ f) v =
    form p l (p.station y v 2) v.2 σ (p.strip l y f v)
      (p.strip l y (Cal.D 2 (Cal.D 2 f)) v) (p.strip l y (Cal.D 3 f) v) :=
  form_linear ..

section
variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]

theorem laws (hp : p.Valid w) (hf : Profile l f) (y) :
    StripLaws p l y f (p.strip l y f) := by
  let g := p.strip l y f
  have back : f = dress p l y g := (dress_strip hp hf.flo y).symm
  have s := shape hp hf y
  have h : ∀ v, HolAt g v := s.reg.holAt
  have D i : p.strip l y (Cal.D i f) = act p l y (Pi.single i 1) g := by
    rw [back, D_dress hp l y h, strip_dress hp]
  have rad (a) : act p l y (Pi.single 2 1) a = radial p l y a :=
    funext fun _ => (components ..).2.2.1
  have DD : p.strip l y (Cal.D 2 (Cal.D 2 f)) = radial p l y (radial p l y g) := by
    rw [back, D_dress hp l y h, rad, D_dress hp l y (fun v => radial_hol hp l y (h v)),
      rad, strip_dress hp]
  refine ⟨s, price hp hf.flo y, detect hp hf.flo y, ?_, transition hp hf.flo y,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro f' hf' e
    rw [← dress_strip hp hf'.flo y, e, dress_strip hp hf.flo]
  · intro v; rw [D]; exact (components ..).1
  · intro v; rw [D]; exact (components ..).2.1
  · intro v; rw [D, rad]; rfl
  · intro v; rw [D]; exact (components ..).2.2.2
  · intro σ v
    rw [strip_osc, D, DD]
    exact reduction hp l y σ v (h v)

end

/-! ## Zeroth moment -/

section
variable [IntegrationTheory]

theorem price_hull (a : ℝ) : ∃ s : Set K, CompactZ s ∧ ∀ x, Price a x → x ∈ s := by
  classical
  have h : BoundSupportZ (fun x : K => if Price a x then (1:ℕ) else 0) :=
    ⟨a, fun x hx => by simpa using hx⟩
  obtain ⟨s, hs, _, u⟩ := h.hasCompactSupport
  exact ⟨s, hs, fun x hx => u _ trivial (by simp [hx])⟩

theorem integrable_translate {f : K → KC} (h : IntegrableZ f volumeZ) (b : K) :
    IntegrableZ (fun x => f (x + b)) volumeZ := by
  obtain ⟨l, a, h⟩ := integrableZ_volumeZ.mp h
  obtain ⟨d, p⟩ := exists_price b
  refine integrableZ_volumeZ.mpr ⟨?_, min a d, fun x hx => ?_⟩
  · zread [l]
  · rw [← add_sub_cancel_right x b]
    exact ((h _ hx).mono (min_le_left ..)).sub (p.mono (min_le_right ..))

theorem volume_affine {f : K → KC} (h : IntegrableZ f volumeZ) {c : K} (hc : 0 < c) (b : K) :
    (∫ᶻ x, f x) = c • (∫ᶻ x, f (c * x + b)) := by
  rw [← volumeZ_translate b h]
  simpa [abs_of_pos hc, show Cart.Index K = Unit from rfl] using (volumeZ_scale (integrable_translate h b) hc.ne').symm

theorem moment (hp : p.Valid w) (hf : Profile 0 f) (y s) :
    (∫ᶻ x, f (section4 x s)) = p.ρ s • (∫ᶻ x, p.strip 0 y f (x, s)) := by
  have h : IntegrableZ (fun x => f (section4 x s)) volumeZ := by
    obtain ⟨a, b⟩ := hf.short
    refine integrableZ_volumeZ.mpr ⟨?_, a, fun _ hx => b _ hx⟩
    unfold section4
    zread [hf.reg.lifts]
  refine (volume_affine h (hp.ρ_pos s) (y * p.ξ s)).trans ?_
  have e (x) : f (section4 (p.ρ s * x + y * p.ξ s) s) = p.strip 0 y f (x, s) := by
    nth_rw 1 [← dress_strip hp hf.flo y]
    rw [dress, gauge, show (0 : Label).b = 0 from rfl, show (0 : Label).q = 0 from rfl]
    simp only [zero_mul, mul_zero, zero_div, sub_self, add_zero, KC.phase_zero, one_mul]
    have v := pos_station hp y (x, s)
    exact congrArg (p.strip 0 y f) v
  simp_rw [e]

theorem integrable_strip {m} (h : StripShape m g) (s : K) :
    IntegrableZ (fun x => g (x, s)) volumeZ := by
  obtain ⟨a, t⟩ := h.extent
  refine integrableZ_volumeZ.mpr ⟨?_, -a, fun _ hx => t _ hx⟩
  zread [h.reg.lifts]

theorem narrow [GenericAPI.FubiniTheory] [PlaneTheory] [ArcTheory] [ElemTheory]
    [TransferTheory] [FilterTheory] (hp : p.Valid w) (hf : Profile 0 f) (y : K)
    (width : ∀ x s, Hol (fun t => p.strip 0 y f (x, t)) (disc w s)) :
    UniformZ w (fun s => ∫ᶻ x, f (section4 x s)) := by
  constructor
  · obtain ⟨a, t⟩ := hf.short
    obtain ⟨b, hb, u⟩ := price_hull a
    refine LiftsOn.integralZ ?_
      ⟨b, hb, fun _ _ => trivial, fun s _ x _ hx => u x (t _ hx)⟩
    unfold Function.uncurry section4
    zread [hf.reg.lifts]
  · intro s
    simp_rw [moment hp hf y]
    exact (hp.ρ_reg.uniform.hol s).smul (hol_integralZ (fun x _ => width x s)
      (fun y' _ => integrable_strip (shape hp hf y) y'))

end

/-! ## Width applications -/

theorem retime [PlaneTheory] [ArcTheory] [ElemTheory] (hp : p.Valid w)
    (y : K) {a b : K} (ha : Price (-w) (a * y)) (hb : Price (-w) b) :
    Width2 0 w (fun v => KC.phase (a * p.station y v 0 + b * p.station y v 3)) := by
  simp only [station₀, station₃, ← mul_assoc]
  exact Width2.glide_iff.mpr fun _ _ _ h =>
    (((h.W hp le_rfl).times ha (by karith)).add (h.times hb (by karith))).phase

theorem glide_section {x s : K → K} (hx : Glide r x) (hs : Glide r s) :
    Glide r (fun t => section4 (x t) (s t)) :=
  glide_four.mpr (Plane.byFour (.const _) (.const _) hx hs)

theorem wide {R} (hf : Profile l f) (hf₁ : UniformZ (3 * r) f) (hs : Spread r f)
    (hr : 0 ≤ r) (e : 6 * r ≤ R) (hq : Price (-r) l.q) (lo : Low 0 l.q) :
    Wide R l f := by
  refine ⟨hf, fun X hx => ?_, fun x s γ a m => ?_⟩
  · zprice [hq, hs X hx, e, hr]
  · have gx : Glide (3 * r) (fun t => (γ t).1) := by
      refine Glide.of (x := x) a.fst fun t ht => ?_
      have h : High R (l.q * ((γ t).1 - x) ^ 2) := (m ht).1
      apply mem_disc.mpr
      zprice [e, lo, h]
    have gs : Glide R (fun t => (γ t).2) := .of a.snd fun _ ht => (m ht).2
    exact glide_iff.mp hf₁.hol (glide_section gx (gs.mono (by karith [e, hr])))

variable [Request] [Design] [Forecast]

omit [Zoom] in
theorem scale (t : Params) :
    0 < t.fy t.geom ∧ t.fy t.geom ≤ t.bandN ∧ t.bandN ≤ t.pitchR ∧
    6 * t.pitchR ≤ t.bandR := by
  eprice [t.weight_pos]

theorem audible_box {s : Stage} (hs : s.Valid)
    (hl : l = 0 ∨ s.Audible l) {y} (hy : Price (-s.pitchR) y) :
    Box s.toPlane (s.fy s.geom) l y s.pitchR := by
  obtain ⟨_, e, r, _⟩ := scale s.toParams
  rcases hl with rfl | h
  · exact ⟨hs.frame.plane, e.trans r, hy, .zero, .zero⟩
  have q := h.top.mono (neg_le_neg r)
  refine ⟨hs.frame.plane, e.trans r, hy, q, ?_⟩
  rw [neg_add]
  have u := h.pitch.mul q
  rwa [Label.pitch, div_mul_cancel₀ _ h.low.ne_zero] at u

theorem coarse [PlaneTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    {s : Stage} (hs : s.Valid)
    (hl : l = 0 ∨ s.Audible l) (hf : Profile l f)
    {y : K} (hy : Price (-s.pitchR) y)
    (span : SpanX s.pitchR (s.strip l y f))
    (width : Width2 s.pitchR s.pitchR (s.strip l y f)) :
    UniformZ (3 * s.pitchR) f ∧ (s.Audible l → Wide s.bandR l f) := by
  have b := audible_box hs hl hy
  have u := b.uniform_dress (shape b.valid hf y).reg.lifts span width
  have t := b.spread span
  rw [dress_strip b.valid hf.flo] at u t
  exact ⟨u, fun h => wide hf u t b.nonneg (scale _).2.2.2 b.q_cost h.low⟩

end Chart

omit [Zoom] in
theorem stripTheory [PlaneTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    [IntegrationTheory] [GenericTheory] : StripTheory where
  laws := fun hp _ _ hf => Chart.laws hp hf
  onto := fun hp l y _ hg => ⟨_, Chart.profile hp l y hg, Chart.strip_dress hp l y _⟩
  moment := fun hp _ hf => Chart.moment hp hf
  narrow := fun hp _ hf => Chart.narrow hp hf
  retime := Chart.retime
  coarse := fun hs _ hl _ hf => Chart.coarse hs hl hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.stripTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
