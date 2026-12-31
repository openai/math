module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Spot

/-!
# Moving-width estimates at a spot

Average-trap calculus, including simultaneous control of bandwidth,
sharp finite-order bounds, and input distances. Differences in widths
are treated by the fundamental theorem of calculus, keeping the sharp
bounds on *paths of differences*.

Key lemmas: `Gate.cross`, `Freeway`. We restrict the number of width
derivatives for convenience in having a single cost for rough boundaries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Pack
open scoped OClear ZoomCalc.KGrow

variable [Zoom] {X R : Type} {s : Spot X} {p q : ℝ} {A B M N P E : K}

structure Belt [Reps X R] (s : Spot X) (p : ℝ) (A : K) (a : X → K → K) : Prop
    extends Rich s A a where
  pos (x ψ) : 0 < a x ψ
  slow (ψ i) : Steady (2*p) (s.view a ψ i)

/-- Width compatibility for a pair: p source (second argument),
q destination. The variation condition on *both* widths uses p. -/
def Gate [Reps X R] (s : Spot X) (p q : ℝ) (E : K) (a b : X → K → K) : Prop :=
  ∃ A B, Belt s p A a ∧ Belt s p B b ∧
    (∀ x ψ φ, Price (p-q) (a x ψ / b x φ)) ∧
    0 ≤ q ∧ tix (max p q) ≲ₖ[s.b] E ∧
    (s.b ≠ thin → A ≲ₖ[s.b] 1 ∧ B ≐ₖ[s.b] 1)

-- Common calculus assumptions throughout.

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [KIPTheory] [SobTheory] [FogTrapTheory]
variable [QuadTheory] [ElemTheory]
set_option linter.unusedSectionVars false

/-! ## Convex interpolation of widths -/

def slide (a b r : K) : K := (1-r)*a + r*b

@[simp] theorem slide_zero (a b) : slide a b 0 = a := by simp [slide]
@[simp] theorem slide_one (a b) : slide a b 1 = b := by simp [slide]

theorem slide_mono {a b c d r : K} (ha : a ≤ c) (hb : b ≤ d) (hr : r ∈ Set.Icc 0 1) :
    slide a b r ≤ slide c d r :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left hb hr.1)

theorem min_slide (a b) {r : K} (hr : r ∈ Set.Icc 0 1) : min a b ≤ slide a b r := by
  simpa only [slide, ← add_mul, sub_add_cancel, one_mul] using
    slide_mono (min_le_left a b) (min_le_right a b) hr

theorem slide_pos {a b r : K} (ha : 0 < a) (hb : 0 < b) (hr : r ∈ Set.Icc 0 1) :
    0 < slide a b r := (lt_min ha hb).trans_le (min_slide a b hr)

theorem Steady.mix {a b : K → K} (ha : Steady p a) (hb : Steady p b)
    {r : K} (hr : r ∈ Set.Icc 0 1) :
    Steady p (fun t => slide (a t) (b t) r) := by
  let D := slide (a 0) (b 0) r
  have pos : 0 < D := slide_pos ha.start hb.start hr
  refine ⟨ha.nonneg,pos, fun t ht => ?_⟩
  have scale {x : K} (nn : 0 ≤ x) (le : x ≤ D) : Price 0 (x/D) :=
    Price.one.of_le (div_nonneg nn pos.le) ((div_le_one pos).mpr le)
  have l := mul_nonneg (sub_nonneg.mpr hr.2) ha.start.le
  have h := mul_nonneg hr.1 hb.start.le
  have e :
      slide (a t) (b t) r / D - 1 =
      ((1-r)*a 0 / D)*(a t / a 0 - 1) + (r*b 0/D)*(b t / b 0 - 1) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div (r * b 0), ← add_div]
    rw [div_sub_one pos.ne']
    rw [mul_assoc, mul_assoc r, mul_sub, mul_sub (b 0), mul_div_cancel₀ _ ha.start.ne',
      mul_div_cancel₀ _ hb.start.ne']
    unfold D slide
    ring
  rw [e]
  simpa only [zero_add] using
    ((scale l (le_add_of_nonneg_right h)).mul_high (ha.high t ht)).add
      ((scale h (le_add_of_nonneg_left l)).mul_high (hb.high t ht))

structure Strap (s : Spot X) (p : ℝ) (A : K) (a : K → K) : Prop where
  fog : Fog s.b s.n A a
  low : A ≲ₖ[s.b] a 0
  slow : Steady (2*p) a

theorem Belt.strap [Reps X R] {a} (h : Belt s p A a) (ψ i) :
    Strap s p A (s.view a ψ i) :=
  ⟨h.fog ψ i,h.low ψ i,h.slow ψ i⟩

namespace Strap
variable {a b : K → K}

theorem nonneg (h : Strap s p A a) : 0 ≤ p :=
  nonneg_of_mul_nonneg_right h.slow.nonneg (by norm_num)

theorem same (h : Strap s p A a) {t} (ht : t ∈ delta) : a t ≐ₖ[s.b] A :=
  h.fog.same h.low ht

theorem nz (h : Strap s p A a) {t} (ht : t ∈ delta) : a t ≠ 0 :=
  (h.slow.pos ht).ne'

theorem mix (h : Strap s p A a) (g : Strap s p A b) {r} (hr : r ∈ Set.Icc 0 1) :
    Strap s p A (fun t => slide (a t) (b t) r) where
  fog :=
    let w : r ≲ₖ[s.b] 1 := .of_le hr.1 hr.2
    ((Fog.constK (.sub .rfl w)).mul_left h.fog).add
      ((Fog.constK w).mul_left g.fog)
  low := by
    have pos := le_min h.slow.start.le g.slow.start.le
    refine KBound.trans ?_ (.of_le pos (min_slide _ _ hr))
    rcases min_choice (a 0) (b 0) with e|e
    · rw [e]; exact h.low
    · rw [e]; exact g.low
  slow := h.slow.mix g.slow hr

theorem price_iff (h : Strap s p A a) (g : Strap s p B b)
    {t} (ht : t ∈ delta) (r : ℝ) : Price r (a t/b t) ↔ Price r (A/B) := by
  have e : a t / b t ≐ₖ[thin] A/B := by
    simp only [div_eq_mul_inv]
    exact ((h.same ht).mul (g.same ht).inv).mono (wisp_le s.b)
  rw [price_iff_kbound,price_iff_kbound]
  exact ⟨e.2.trans,e.1.trans⟩

end Strap

structure Road (s : Spot X) (p q : ℝ) (E A B : K) : Prop where
  ratio : Price (p-q) (A/B)
  target : 0 ≤ q
  paid : tix (max p q) ≲ₖ[s.b] E
  fine : s.b ≠ thin → A ≲ₖ[s.b] 1 ∧ B ≐ₖ[s.b] 1

/-! ## Fee for rough widths -/

theorem charge {x y : K} (h : ∀ p, Price p y → Price p x) : x ≲ₖ[thin] y := by
  by_cases e : y = 0
  · subst y
    exact kbound_zero_iff.mpr (zero_of_price (fun p => h p .zero))
  obtain ⟨p,hp⟩ := exists_exact e
  exact (price_iff_kbound.mp (h p hp.price)).trans (exactPrice_iff_ksame.mp hp).2

theorem detach {x y : K} (h : Price p (x*y)) (l : Low q y) :
    Price (p-q) x := by
  simpa only [sub_eq_add_neg,mul_inv_cancel_right₀ l.ne_zero] using h.mul l.inv

theorem allocate {x y : K} (h : Price p (x*y)) :
    ∃ r s, p = r+s ∧ Price r x ∧ Price s y := by
  by_cases e : y = 0
  · subst y
    obtain ⟨r,l⟩ := exists_price x
    exact ⟨r,p-r, by ring, l,.zero⟩
  obtain ⟨r,l⟩ := exists_exact e
  exact ⟨p-r,r,by ring,detach h l.low,l.price⟩

theorem trap_fee {w v u : Orbital} (hw : Band p w) (hv : Band p v) (hu : Band q u)
    (hp : 0 ≤ p) (hq : 0 ≤ q) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (pr : Price (p-q) (a/b))
    (θ : K) {d : List TrapD} (hd : d.length ≤ 3) :
    sob 5 (logTrapβ d a b θ w v u)
      ≲ₖ[thin] knorm2 w * knorm2 v * knorm2 u * tix (max p q)^12 := by
  apply charge
  intro r h
  obtain ⟨s,t,e,h,h₃⟩ := allocate (detach h ((tix_price _).pow 12).low)
  obtain ⟨x,y,rfl,h₁,h₂⟩ := allocate h
  have B := band_logTrapβ hw hv hu hp hq ha hb pr d θ
  refine (price_sob B hq (price_knorm2_logTrapβ hw hv hu hp hq ha hb pr h₁ h₂ h₃ d θ) 5).mono ?_
  rw [← e]
  have L : 2*d.length * max p q ≤ 2*(3:ℝ)*max p q :=
    mul_le_mul_of_nonneg_right (by gcongr; exact_mod_cast hd)
      (hp.trans (le_max_left ..))
  push_cast
  linarith only [L, hq, le_max_right p q]

namespace Road
variable {a b : K → K} {w v u : K → Orbital}

theorem one (g : Road s p q E A B) : 1 ≲ₖ[s.b] E :=
  (tix_paid (g.target.trans (le_max_right ..))).trans g.paid

theorem rel (g : Road s p q E A B)
    (ha : Strap s p A a) (hb : Strap s p B b) {t} (ht : t ∈ delta) :
    Price (p-q) (a t/b t) :=
  (ha.price_iff hb ht _).mpr g.ratio

theorem track (g : Road s p q E A B)
    (ha : Strap s p A a) (hb : Strap s p B b)
    {i j k} (hw : Track s p i M w) (hv : Track s p j N v) (hu : Track s q k P u)
    {d : List TrapD} (hd : d.length ≤ 3) (d₀ : .angle ∉ d) (θ : K) :
    Track s q 5 (M*N*P*E^12) (fun t => logTrapβ d (a t) (b t) θ (w t) (v t) (u t)) := by
  have hp := ha.nonneg
  have hq := g.target
  by_cases e : s.b = thin
  · apply Track.of_thin e
    · exact fun t ht => band_logTrapβ (hw.band ht) (hv.band ht) (hu.band ht)
        hp hq (ha.nz ht) (hb.nz ht) (g.rel ha hb ht) d θ
    · exact arc_logTrapβ hw.arc hv.arc hu.arc ha.fog.arc hb.fog.arc (.const _)
        (fun _ => hw.band) (fun _ => hv.band) (fun _ => hu.band) hp hq
        (g.rel ha hb zero_mem_delta) ha.slow.high hb.slow.high
        (fun _ _ => by rw [sub_self]; exact .zero) d
    · intro t ht
      refine (trap_fee (hw.band ht) (hv.band ht) (hu.band ht)
        hp hq (ha.nz ht) (hb.nz ht) (g.rel ha hb ht) θ hd).trans ?_
      rw [← e]
      exact (((hw.norm ht).mul (hv.norm ht)).mul (hu.norm ht)).mul (g.paid.pow _)
  · have z := zero_mem_delta
    obtain ⟨r,h⟩ := g.fine e
    have qq := (hw.fine e).rawTrap (hv.fine e) (hu.fine e)
      (ha.fog.mono ha.low) (hb.fog.mono h.1) (ha.nz z) ((ha.same z).1.trans r)
      ((hb.same z).trans h) d₀ θ
    exact ((Track.of_fog qq).widen hq).mono (by kgrow [g.one])

end Road

/-! ## FTC for moving paths -/

theorem Track.unitMean {k : ℕ} {f : K → K → Orbital}
    (h : ∀ r ∈ Set.Icc 0 1, Track s q k M (fun t => f t r))
    (l : ∀ t ∈ delta, ClearOn q (f t) (Set.Icc 0 1)) :
    Track s q k M (fun t => oint (boxZ 0 1) (f t)) := by
  let c : K → K := fun x => max 0 (min 1 (x / (2*K.pi)))
  have pi := (mul_pos zero_lt_two K.pi_pos).ne'
  have lc : Lifts c := .max (.const _) (.min (.const _) (.div .id (.const _) (fun _ _ => pi)))
  have in_c x : c x ∈ Set.Icc 0 1 :=
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have clear t (ht : t ∈ delta) := (l t ht).comp lc (fun x _ => in_c x)
  refine (Track.avg (f := fun t x => f t (c x)) (fun x => h _ (in_c x)) clear).congr
    fun t ht => funext fun y => ?_
  change (∫ᶻ x, f t (c x) y ∂circleZ) = _
  rw [circleZ_eq_unitZ (((clear t ht).eval (.const y)).restrict _)]
  have e : (boxZ 0 1 : MeasureZ K) = unitZ := rfl
  rw [e]
  refine integralZ_congr fun x hx => ?_
  rw [unitZ_set_k] at hx
  simp only [c, mul_div_cancel_left₀ _ pi,min_eq_right hx.2,max_eq_right hx.1]

theorem Track.ftc {k : ℕ} {f g : K → K → Orbital}
    (h : ∀ r ∈ Set.Icc 0 1, Track s q k M (fun t => g t r))
    (step : ∀ t ∈ delta, ClearOn q (f t) (Set.Icc 0 1) ∧ ClearOn q (g t) (Set.Icc 0 1) ∧
      ∀ r ∈ Set.Icc 0 1, ∀ y, HasDifZ (fun z => f t z y) r 1 (g t r y)) :
    Track s q k M (fun t => f t 1 - f t 0) := by
  refine (Track.unitMean h (fun t ht => (step t ht).2.1)).congr fun t ht => funext fun y => ?_
  obtain ⟨a,b,c⟩ := step t ht
  rw [← Set.uIcc_of_le zero_le_one] at a b c
  exact integralZ_eq_sub (a.eval (.const y)) (b.eval (.const y))
    (fun r hr => c r (Set.uIoo_subset_uIcc_self hr) y)

theorem slide_line (a b r t : K) :
    slide a b (r+t) = slide a b r + t*(b-a) := by
  unfold slide
  ring

theorem trap_step {a A b B r : K} {w v u : Orbital}
    (ha : slide a A r ≠ 0) (hb : slide b B r ≠ 0)
    (hw : SoftZ w) (hv : SoftZ v) (hu : SoftZ u) (θ : K) (d : List TrapD) (y) :
    let s := slide a A
    let t := slide b B
    let F e x := logTrapβ e (s x) (t x) θ w v u
    HasDifZ (fun x => F d x y) r 1
      (((A-a)/s r) • F (.s::d) r y + ((B-b)/t r) • F (.t::d) r y) := by
  have l := (holAt_logTrapβ hw hv hu ha hb d θ).apply y
  have D i := (hasDifZ_logTrapβ hw hv hu ha hb d θ i).apply y
  have z := l.hasDifZ (A-a,B-b,0)
  let s := slide a A r
  let t := slide b B r
  have e : (A-a,B-b,0) =
      ((A-a)/s) • TrapD.s.field s t + ((B-b)/t) • TrapD.t.field s t := by
    ext <;> simp [TrapD.field,s,t,div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb]
  rw [e, l.difZ_dir_add,l.difZ_dir_smul,l.difZ_dir_smul,
    (D _).difZ, (D _).difZ, ← e] at z
  exact z.congr_line (Filter.Eventually.of_forall fun _ => by simp [slide_line])

theorem Track.smul {k} {u : K → Orbital} (h : Track s q k M u)
    {a : K → K} (l : Fog s.b s.n N a) :
    Track s q k (N*M) (fun t => a t • u t) :=
  (h.csmul l.ofK).congr fun _ _ => funext fun _ => (KC.smul_def ..).symm

structure StrapPair (s : Spot X) (p : ℝ) (A : K) (a : Bool → K → K) : Prop where
  strap (i) : Strap s p A (a i)
  diff : Fog s.b s.n (s.cost*A) (fun t => a true t - a false t)

theorem Belt.pair [Reps X R] {a} (h : Belt s p A a) (ψ) :
    StrapPair s p A (s.view a ψ) :=
  ⟨h.strap ψ,(h.streak ψ).diff⟩

def bend (a : Bool → K → K) (t r) := slide (a false t) (a true t) r
def leanBy (a : Bool → K → K) (t r) := (a true t - a false t)/bend a t r

namespace StrapPair
variable {a : Bool → K → K} (h : StrapPair s p A a) {r : K}

include h

theorem mix (hr : r ∈ Set.Icc 0 1) : Strap s p A (fun t => bend a t r) :=
  (h.strap false).mix (h.strap true) hr

theorem fog (hr : r ∈ Set.Icc 0 1) : Fog s.b s.n s.cost (leanBy a · r) := by
  have e := h.diff.div (h.mix hr).fog (h.mix hr).low
  by_cases n : A = 0
  · subst A
    exact ((h.mix hr).slow.start.ne' ((h.mix hr).fog.eq_zero zero_mem_delta)).elim
  rwa [mul_div_cancel_right₀ _ n] at e

theorem lift (t) : LiftsOn (bend a t) (Set.Icc 0 1) := by unfold bend slide; oclear

theorem ne {t} (ht : t ∈ delta) (r) (hr : r ∈ Set.Icc 0 1) : bend a t r ≠ 0 :=
  (h.mix hr).nz ht

theorem ll {t} (ht : t ∈ delta) : LiftsOn (leanBy a t) (Set.Icc 0 1) :=
  .div (.const _) (h.lift t) (h.ne ht)

end StrapPair

structure Short (d : List TrapD) : Prop where
  len : d.length ≤ 2
  width : .angle ∉ d

namespace Road
variable {a b : Bool → K → K} (g : Road s p q E A B)
  (ha : StrapPair s p A a) (hb : StrapPair s p B b)
  {d : List TrapD} (hd : Short d) (θ : K)
include g ha hb hd

theorem adjust {w v u : K → Orbital}
    (hw : Track s p 5 M w) (hv : Track s p 5 N v) (hu : Track s q 5 P u) :
    Track s q 5 (s.cost*(M*N*P*E^12)) (fun t =>
      logTrapβ d (a true t) (b true t) θ (w t) (v t) (u t) -
      logTrapβ d (a false t) (b false t) θ (w t) (v t) (u t)) := by
  let f e t r := logTrapβ e (bend a t r) (bend b t r) θ (w t) (v t) (u t)
  let df t r := leanBy a t r • f (.s::d) t r + leanBy b t r • f (.t::d) t r
  suffices Track s q 5 (s.cost*(M*N*P*E^12)) (fun t => f d t 1 - f d t 0) by
    simpa only [f,bend,slide_zero,slide_one]
  apply Track.ftc (g := df)
  · intro r hr
    have z (i : TrapD) (hi : TrapD.angle ≠ i) :=
      g.track (ha.mix hr) (hb.mix hr) hw hv hu (d := i::d)
        (Nat.succ_le_succ hd.len) (by simp [hi,hd.width]) θ
    exact ((z .s (by decide)).smul (ha.fog hr)).add
      ((z .t (by decide)).smul (hb.fog hr))
  · intro t ht
    have clear e : ClearOn q (f e t) (Set.Icc 0 1) :=
      clear_trap _ (ha.strap true).nonneg g.target
        (.const (hw.band ht)) (.const (hv.band ht)) (.const (hu.band ht))
        (ha.lift _) (hb.lift _) (.const _) (ha.ne ht) (hb.ne ht)
        (fun _ hr => g.rel (ha.mix hr) (hb.mix hr) ht)
    exact ⟨clear d, .add (.smul (ha.ll ht) (clear _)) (.smul (hb.ll ht) (clear _)),
      fun r hr => trap_step (ha.ne ht _ hr) (hb.ne ht _ hr)
        (hw.soft ht) (hv.soft ht) (hu.soft ht) θ d⟩

theorem curl {w v u : Bool → K → Orbital}
    (hw : Curl s p M w) (hv : Curl s p N v) (hu : Curl s q P u) :
    Curl s q (M*N*P*E^12)
      (fun i t => logTrapβ d (a i t) (b i t) θ (w i t) (v i t) (u i t)) := by
  have len := hd.len.trans (by decide : 2 ≤ 3)
  refine ⟨fun i => g.track (ha.strap i) (hb.strap i)
    (hw.tr i) (hv.tr i) (hu.tr i) len hd.width θ, ?_⟩
  have W := g.track (ha.strap true) (hb.strap true)
    hw.diff (hv.tr true) (hu.tr true) len hd.width θ
  have V := g.track (ha.strap true) (hb.strap true)
    (hw.tr false) hv.diff (hu.tr true) len hd.width θ
  have U := g.track (ha.strap true) (hb.strap true)
    (hw.tr false) (hv.tr false) hu.diff len hd.width θ
  have Z := g.adjust ha hb hd θ (hw.tr false) (hv.tr false) (hu.tr false)
  rw [mul_assoc s.cost,mul_assoc s.cost,mul_assoc s.cost] at W
  rw [mul_left_comm M, mul_assoc s.cost,mul_assoc s.cost] at V
  rw [mul_left_comm (M*N),mul_assoc s.cost] at U
  refine ((((W.add V).add U).add Z).lower (by decide)).congr fun t _ => ?_
  simp only [← logTrapβLinear_apply, map_sub, LinearMap.sub_apply, sub_add_sub_cancel]

end Road

/-! ## Sending the source to a receiver -/

def chip (d : List TrapD) (σ a : K) (b m : K → K)
    (w v : K → Orbital) (ψ : K) (u : Orbital) (t : K) : Orbital :=
  ((1-K.cos t)*m (ψ-t)) • logTrapβ d a (b (ψ-t)) (σ*t/2) (w (ψ-t)) (v (ψ-t)) u

def send (d : List TrapD) (σ a : K) (b m : K → K)
    (w v : K → Orbital) (ψ : K) (u : Orbital) : Orbital :=
  oint circleZ (chip d σ a b m w v ψ u)

/-- Scalar reading, taken against the test z. -/
def hear (d : List TrapD) (σ a : K) (b m : K → K)
    (w v : K → Orbital) (ψ : K) (u z : Orbital) : K :=
  (kip2 z (send d σ a b m w v ψ u)).re

variable [Reps X R]

theorem Belt.shift {a} (h : Belt s p A a) (t : K) :
    Belt s p A (fun x ψ => a x (ψ-t)) where
  toGem := h.toGem.shift t
  nz _ _ := h.nz _ _
  cover _ _ := h.cover ..
  pos _ _ := h.pos ..
  slow ψ i := by
    have e := h.slow (ψ-t) i
    unfold Spot.view at *
    simpa only [add_sub_right_comm]

variable {a b m : X → K → K} {w v u z : X → K → Orbital}
variable {D Z : K} {d : List TrapD}

namespace Gate
variable (g : Gate s p q E a b)
include g

theorem shift (t : K) : Gate s p q E a (fun x ψ => b x (ψ-t)) :=
  let ⟨_,_,ha,hb,r,h⟩ := g
  ⟨_,_,ha,hb.shift t,fun _ _ _ => r ..,h⟩

theorem point (hw : Orb s p M w) (hv : Orb s p N v) (hu : Orb s q P u)
    (hd : Short d) (θ : K) :
    Orb s q (M*N*P*E^12)
      (fun x ψ => logTrapβ d (a x ψ) (b x ψ) θ (w x ψ) (v x ψ) (u x ψ)) := by
  obtain ⟨A,B,h,k,r,hq,e,c⟩ := g
  have G : Road s p q E A B :=
    ⟨((h.strap 0 true).price_iff (k.strap 0 true) zero_mem_delta _).mp (r ..),hq,e,c⟩
  refine ⟨?_, clear_trap d (h.strap 0 true).nonneg hq hw.clear hv.clear hu.clear
    h.lifts k.lifts (.const _) (fun _ _ => h.nz _ _) (fun _ _ => k.nz _ _)
    (fun _ _ => r ..), fun ψ => G.curl (h.pair ψ) (k.pair ψ) hd θ
      (hw.curl ψ) (hv.curl ψ) (hu.curl ψ)⟩
  intro x ψ _ i
  simp only [h.per x ψ i,k.per x ψ i,hw.per x ψ i,hv.per x ψ i,hu.per x ψ i]

variable (hm : Gem s D m) (hw : Orb s p M w) (hv : Orb s p N v) (hu : Orb s q P u)
include hm hw hv hu

theorem clear (d) (σ) :
    Clear q (fun j : (X × K) × K =>
      chip d σ (a j.1.1 j.1.2) (b j.1.1) (m j.1.1)
        (w j.1.1) (v j.1.1) j.1.2 (u j.1.1 j.1.2) j.2) := by
  obtain ⟨_,_,h,k,r,hq,-⟩ := g
  unfold chip
  refine .smul (by oclear [hm.lifts]) (clear_trap d (h.strap 0 true).nonneg hq
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => h.nz _ _) (fun _ _ => k.nz _ _) (fun _ _ => r ..))
  all_goals oclear [hw.clear, hv.clear, hu.clear, h.lifts, k.lifts]
  exact two_ne_zero

theorem cross (hd : Short d) (σ) :
    Orb s q (D*(M*N*P*E^12)) (fun x ψ =>
      send d σ (a x ψ) (b x) (m x) (w x) (v x) ψ (u x ψ)) :=
  Orb.avg (fun t =>
    ((g.shift t).point (hw.shift t) (hv.shift t) hu hd _).smul
      ((Gem.constK (hit_bound t)).mulL (hm.shift t))) (g.clear hm hw hv hu d σ)

theorem chip_clear (d) (σ x ψ) :
    ClearOn q (chip d σ (a x ψ) (b x) (m x) (w x) (v x) ψ (u x ψ)) circleZ.set :=
  (g.clear hm hw hv hu d σ).comp (.pair (.const (x,ψ)) .id) (Set.mapsTo_univ ..)

theorem listen {r} (hz : Orb s r Z z) (hd : Short d) (σ) :
    Gem s (Z*(D*(M*N*P*E^12))) (fun x ψ =>
      hear d σ (a x ψ) (b x) (m x) (w x) (v x) ψ (u x ψ) (z x ψ)) :=
  (hz.ip (g.cross hm hw hv hu hd _)).re

end Gate

/-! ## Matrix elements and free exchange -/

variable {σ : K}

section

/-- Width match at a single destination. -/
structure Match (p q : ℝ) (a : K) (b : K → K) : Prop where
  hp : 0 ≤ p
  hq : 0 ≤ q
  target : a ≠ 0
  source (ψ) : b ψ ≠ 0
  width : Lifts b
  ratio (ψ) : Price (p-q) (a/b ψ)

theorem Gate.localMatch (g : Gate s p q E a b) (x ψ) :
    Match p q (a x ψ) (b x) :=
  let ⟨_,_,h,k,r,n,_⟩ := g
  ⟨(h.strap 0 true).nonneg,n,h.nz _ _,k.nz x,k.left x,r x ψ⟩

namespace Match

variable {a : K} {b m : K → K} {w v : K → Orbital} {u z : Orbital}
variable (h : Match p q a b) (lm : Lifts m) (hw : Clear p w) (hv : Clear p v) (hu : Band q u)
include h lm hw hv hu

theorem full (ψ) : Clear q (chip d σ a b m w v ψ u) := by
  unfold chip
  refine .smul (by oclear)
    (clear_trap d h.hp h.hq (by oclear) (by oclear) (.const hu) (.const a)
      (by oclear [h.width]) (by oclear; exact two_ne_zero)
      (fun _ _ => h.target) (fun _ _ => h.source _) (fun _ _ => h.ratio _))

theorem clear (ψ) : ClearOn q (chip d σ a b m w v ψ u) circleZ.set :=
  (h.full lm hw hv hu ψ).mono (Set.subset_univ _)

theorem band (ψ) : Band q (send d σ a b m w v ψ u) :=
  (h.clear lm hw hv hu ψ).band_oint

theorem hear_mean (hz : Lifts z) (ψ) :
    hear d σ a b m w v ψ u z =
      ∫ᶻ t, ((1-K.cos t)*m (ψ-t)) *
        (kip2 z (logTrapβ d a (b (ψ-t)) (σ*t/2) (w (ψ-t)) (v (ψ-t)) u)).re ∂circleZ := by
  rw [hear,send,(h.clear lm hw hv hu ψ).kip2_oint hz,re_integralZ]
  simp only [chip,kip2_real_right,KC.smul_re]

open scoped ComplexConjugate in
theorem adj (hz : Band q z) (ψ) :
    kip2 z (send d σ a b m w v ψ u) = kip2 (send d σ a b m v w ψ z) u := by
  rw [← kip2_conj_symm _ u,send,send,
    (h.clear lm hw hv hu ψ).kip2_oint hz.lifts,
    (h.clear lm hv hw hz ψ).kip2_oint hu.lifts,conj_integralZ]
  refine integralZ_congr fun t _ => ?_
  rw [kip2_conj_symm,chip,chip,kip2_real_left,kip2_real_right,
    kip2_logTrapβ_adj (hw.band _ trivial).softZ (hv.band _ trivial).softZ
      hu.softZ h.target (h.source _) hz.softZ]

theorem hear_adj (hz : Band q z) (ψ) :
    hear d σ a b m w v ψ u z = hear d σ a b m v w ψ z u := by
  rw [hear,hear,h.adj lm hw hv hu hz,← kip2_conj_symm _ u,KC.conj_re]

end Match
end

theorem Short.swap (hd : Short d) : Short (d.map TrapD.swap) where
  len := by rw [List.length_map]; exact hd.len
  width := by
    rintro h; obtain ⟨i,hi,e⟩ := List.mem_map.mp h
    cases i <;> first | cases e; exact hd.width hi | cases e

theorem Gate.shift_left (g : Gate s p q E a b) (t : K) :
    Gate s p q E (fun x ψ => a x (ψ-t)) b :=
  let ⟨_,_,ha,hb,r,h⟩ := g
  ⟨_,_,ha.shift t,hb,fun _ _ _ => r ..,h⟩

/-- Matched widths, free in both directions. -/
structure Freeway (s : Spot X) (a b : X → K → K) : Prop where
  forward : Gate s 0 0 1 a b
  back : Gate s 0 0 1 b a

namespace Freeway
variable (g : Freeway s a b) (hp : 0 ≤ p)
include g hp

theorem localMatch (x ψ) : Match p p (a x ψ) (b x) :=
  let h := g.forward.localMatch x ψ
  ⟨hp,hp,h.target,h.source,h.width,fun φ => by simpa using h.ratio φ⟩

/-- Mixed matrix element: rough bra. -/
theorem bra (hm : Gem s D m) (hw : Orb s 0 M w) (hv : Orb s p N v)
    (hu : Orb s 0 P u) (hz : Orb s 0 Z z) (hd : Short d) (σ) :
    Gem s (Z*(D*(M*N*P))) (fun x ψ =>
      hear d σ (a x ψ) (b x) (m x) (w x) (v x) ψ (u x ψ) (z x ψ)) := by
  let f x ψ t := (kip2 (z x ψ)
    (chip d σ (a x ψ) (b x) (m x) (w x) (v x) ψ (u x ψ) t)).re
  have step t : Gem s (Z*(D*(M*N*P))) (fun x ψ => f x ψ t) := by
    have l := (g.back.shift_left t).point hu hz (hw.shift t) hd.swap (σ*t/2)
    have j := ((Gem.constK (hit_bound t)).mulL (hm.shift t)).mul
      ((hv.shift t).ip l).re
    refine (j.mono (by kgrow [])).congr fun x ψ => ?_
    have h := g.forward.localMatch x ψ
    dsimp only [f]
    rw [chip,kip2_real_right,KC.smul_re,
      kip2_logTrapβ_swap (hw.band _ _).softZ (hv.band _ _).softZ (hu.band _ _).softZ
        h.target (h.source _) (hz.band _ _).softZ]
  have c : Clear p (fun j : (X × K) × K =>
      chip d σ (a j.1.1 j.1.2) (b j.1.1) (m j.1.1)
        (w j.1.1) (v j.1.1) j.1.2 (u j.1.1 j.1.2) j.2) := by
    obtain ⟨_,_,h,k,-⟩ := g.forward
    unfold chip
    refine .smul (by oclear [hm.lifts]) (clear_trap d hp hp
      ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => h.nz _ _) (fun _ _ => k.nz _ _)
      (fun _ _ => (g.localMatch hp _ _).ratio _))
    all_goals oclear [hw.clear, hv.clear, hu.clear, h.lifts,k.lifts] <;>
      first | exact hp | exact two_ne_zero
  refine (Gem.avg (f := f) step (by
    unfold f; oclear (width := p) [hz.clear])).congr fun x ψ => ?_
  have k : ClearOn p _ circleZ.set :=
    c.comp (.pair (.const (x,ψ)) .id) (Set.mapsTo_univ ..)
  dsimp only at k
  rw [hear,send,k.kip2_oint (hz.band _ _).lifts,re_integralZ]

theorem ket (hm : Gem s D m) (hw : Orb s p M w) (hv : Orb s 0 N v)
    (hu : Orb s 0 P u) (hz : Orb s 0 Z z) (hd : Short d) (σ) :
    Gem s (Z*(D*(M*N*P))) (fun x ψ =>
      hear d σ (a x ψ) (b x) (m x) (w x) (v x) ψ (u x ψ) (z x ψ)) :=
  ((g.bra hp hm hv hw hz hu hd σ).mono (by kgrow [])).congr fun x ψ =>
    (g.localMatch hp x ψ).hear_adj (hm.left x) ((hv.widen hp).left x)
      (hw.left x) ((hz.widen hp).band x ψ) ((hu.widen hp).band x ψ) ψ

end Freeway

/-! ## Algebra -/

section
omit [ArcTheory] [GenericTheory] [IntegrationTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory]

variable (d σ) (a : K) (b m m' : K → K)
  (w w' v v' : K → Orbital) (ψ : K) (u u' : Orbital)

theorem send_madd :
    send d σ a b (m + m') w v ψ u =
      send d σ a b m w v ψ u + send d σ a b m' w v ψ u := by
  unfold send chip
  simp only [Pi.add_apply,mul_add,add_smul,
    oint_add]

theorem send_wadd :
    send d σ a b m (w + w') v ψ u =
      send d σ a b m w v ψ u + send d σ a b m w' v ψ u := by
  unfold send chip
  simp only [← logTrapβLinear_apply, Pi.add_apply,map_add,LinearMap.add_apply,smul_add,
    oint_add]

theorem send_vadd :
    send d σ a b m w (v + v') ψ u =
      send d σ a b m w v ψ u + send d σ a b m w v' ψ u := by
  unfold send chip
  simp only [← logTrapβLinear_apply, Pi.add_apply,map_add,LinearMap.add_apply,smul_add,
    oint_add]

theorem send_uadd :
    send d σ a b m w v ψ (u + u') =
      send d σ a b m w v ψ u + send d σ a b m w v ψ u' := by
  unfold send chip
  simp only [← logTrapβLinear_apply, map_add,smul_add,
    oint_add]

theorem send_mscale (c : K) :
    send d σ a b (c • m) w v ψ u = c • send d σ a b m w v ψ u := by
  unfold send chip
  rw [← oint_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, mul_smul]

theorem send_uscale (c : K) :
    send d σ a b m w v ψ (c • u) = c • send d σ a b m w v ψ u := by
  unfold send chip
  simp only [← logTrapβLinear_apply,map_smul,smul_comm _ c,oint_smul]

theorem send_wmul (r : K → K) :
    send d σ a b m (fun φ => r φ • w φ) v ψ u =
      send d σ a b (fun φ => m φ * r φ) w v ψ u := by
  unfold send chip
  simp only [← logTrapβLinear_apply,map_smul,LinearMap.smul_apply,
    ← mul_smul,mul_assoc]

theorem send_wscale (c : K) :
    send d σ a b m (c • w) v ψ u =
      c • send d σ a b m w v ψ u := by
  rw [← send_mscale]
  simp only [show c • m = fun φ => m φ * c from funext fun _ => mul_comm ..]
  exact send_wmul d σ a b m w v ψ u (fun _ => c)

theorem send_vmul (r : K → K) :
    send d σ a b m w (fun φ => r φ • v φ) ψ u =
      send d σ a b (fun φ => m φ * r φ) w v ψ u := by
  unfold send chip
  simp only [← logTrapβLinear_apply,map_smul,LinearMap.smul_apply,
    ← mul_smul,mul_assoc]

theorem send_vscale (c : K) :
    send d σ a b m w (c • v) ψ u =
      c • send d σ a b m w v ψ u := by
  rw [← send_mscale]
  simp only [show c • m = fun φ => m φ * c from funext fun _ => mul_comm ..]
  exact send_vmul d σ a b m w v ψ u (fun _ => c)

theorem send_shift (c : K) :
    send d σ a (fun φ => b (φ+c)) (fun φ => m (φ+c))
      (fun φ => w (φ+c)) (fun φ => v (φ+c)) ψ u = send d σ a b m w v (ψ+c) u := by
  unfold send chip
  simp only [add_sub_right_comm]

theorem one_send (a b : Bowl) :
    send d a.sign (a.width ψ) b.width (fun _ => 1) w v ψ u =
      bowlTrap d a b w v ψ u := by
  unfold send chip
  simp only [mul_one]
  rfl

theorem sqrt_send (a b : Bowl) (h : ∀ φ, 0 ≤ m φ) :
    bowlTrap d a b (fun φ => (m φ).sqrt • w φ) (fun φ => (m φ).sqrt • v φ) ψ u =
      send d a.sign (a.width ψ) b.width m w v ψ u := by
  rw [← one_send,send_wmul,send_vmul]
  simp only [one_mul, ← sq,K.sq_sqrt (h _)]

end

/-! ## Differential -/

theorem motion_send [FourierTheory] {c : K}
    {a : K → K} {b m : K → K → K}
    {w v : K → K → Orbital} {u : K → Orbital}
    {a₀ da : K} {b₀ db m₀ dm : K → K}
    {w₀ v₀ dw dv : K → Orbital} {u₀ du : Orbital}
    (h : ∀ t ∈ delta, Match p q (a t) (b t))
    (lm : ∀ t ∈ delta, Lifts (m t))
    (cw : ∀ t ∈ delta, Clear p (w t))
    (cv : ∀ t ∈ delta, Clear p (v t))
    (cu : ∀ t ∈ delta, Band q (u t))
    (sa : Steady (2*p) a) (sb : ∀ x, Steady (2*p) (b · x))
    (ha : Flux c a a₀ (da*a₀))
    (hb : ∀ x, Flux c (b · x) (b₀ x) (db x*b₀ x))
    (hm : ∀ x, Flux c (m · x) (m₀ x) (dm x))
    (hw : ∀ x, Motion c (w · x) (w₀ x) (dw x))
    (hv : ∀ x, Motion c (v · x) (v₀ x) (dv x))
    (hu : Motion c u u₀ du)
    (d σ ψ) :
    Motion c (fun t => send d σ (a t) (b t) (m t) (w t) (v t) ψ (u t))
      (send d σ a₀ b₀ m₀ w₀ v₀ ψ u₀)
      (send d σ a₀ b₀ dm w₀ v₀ ψ u₀ +
        (send d σ a₀ b₀ m₀ dw v₀ ψ u₀ +
         send d σ a₀ b₀ m₀ w₀ dv ψ u₀ +
         send d σ a₀ b₀ m₀ w₀ v₀ ψ du +
         da • send (.s::d) σ a₀ b₀ m₀ w₀ v₀ ψ u₀ +
         send (.t::d) σ a₀ b₀ (m₀*db) w₀ v₀ ψ u₀)) := by
  unfold send
  simp only [← oint_smul, ← oint_add]
  refine Motion.mean (fun t => ?_) (fun x hx =>
    ⟨q, (h x hx).full (lm x hx) (cw x hx) (cv x hx) (cu x hx) ψ⟩)
  have D := motion_trap (h 0 zero_mem_delta).hp sa (sb (ψ-t)) ha (hb _)
    (hw (ψ-t)) (hv (ψ-t)) hu
    (fun x hx => (cw x hx).band _ trivial) (fun x hx => (cv x hx).band _ trivial)
    d (σ*t/2)
  have e := D.smul ((Flux.const (1-K.cos t)).mul (hm (ψ-t)))
  simpa only [chip,zero_mul,zero_add,smul_add,smul_comm _ da,Pi.mul_apply,mul_smul] using e

/-! ## Further width calculus -/

namespace Steady
variable {f g : K → K}

theorem of_fog {b : Budget} [Wispy b] {n} (h : Fog b n M f)
    (pos : 0 < f 0) (e : M ≲ₖ[b] f 0) : Steady 0 f := by
  obtain ⟨r,l⟩ := exists_exact pos.ne'
  have a := h.mono e
  refine ⟨le_rfl,pos, fun t ht => ?_⟩
  have d := (h.arc.high_sub (fun _ => a.price l.price) ht zero_mem_delta).div l.low
  rwa [sub_self,sub_div,div_self pos.ne'] at d

theorem mul (h : Steady p f) (k : Steady p g) :
    Steady p (fun t => f t * g t) := by
  refine ⟨h.nonneg,mul_pos h.start k.start, fun t ht => ?_⟩
  have l : Price 0 (g t/g 0) := by
    simpa only [sub_add_cancel] using (k.close ht).price.add Price.one
  have e := (h.high t ht).mul_price l
  rw [add_zero,sub_mul,one_mul,div_mul_div_comm] at e
  simpa only [sub_add_sub_cancel] using e.add (k.high t ht)

theorem inv (h : Steady p f) : Steady p (fun t => (f t)⁻¹) := by
  simpa only [one_div] using h.ratio zero_lt_one

theorem relax (h : Steady p f) (nonneg : 0 ≤ q) (le : q ≤ p) : Steady q f :=
  ⟨nonneg,h.start,fun t ht => (h.high t ht).mono le⟩

end Steady

theorem Rich.belt (h : Rich s A a) (pos : ∀ x ψ, 0 < a x ψ) : Belt s 0 A a :=
  ⟨h,pos,fun ψ i => by
    rw [mul_zero]
    exact .of_fog (h.fog ψ i) (pos ..) (h.low ..)⟩

namespace Belt

theorem const (hp : 0 ≤ p) (ha : 0 < A) : Belt s p A (fun _ _ => A) :=
  ⟨.const ha.ne', fun _ _ => ha,
    fun _ _ => .const (by positivity) ha⟩

theorem mono (h : Belt s p A a) (e : A ≐ₖ[s.b] B) : Belt s p B a :=
  ⟨h.toRich.mono e,h.pos,h.slow⟩

theorem relax (h : Belt s p A a) (nonneg : 0 ≤ q) (le : q ≤ p) : Belt s q A a :=
  ⟨h.toRich,h.pos,fun ψ i => (h.slow ψ i).relax (by positivity) (by gcongr)⟩

theorem mul (h : Belt s p A a) (k : Belt s p B b) :
    Belt s p (A*B) (fun x ψ => a x ψ * b x ψ) :=
  ⟨h.toRich.mul k.toRich, fun _ _ => mul_pos (h.pos ..) (k.pos ..),
    fun ψ i => (h.slow ψ i).mul (k.slow ψ i)⟩

theorem root (h : Belt s p (A^2) a) : Belt s p A (fun x ψ => (a x ψ).sqrt) :=
  ⟨h.toRich.root h.pos,fun _ _ => K.sqrt_pos.mpr (h.pos ..),fun ψ i => (h.slow ψ i).root⟩

theorem inv (h : Belt s p A a) : Belt s p A⁻¹ (fun x ψ => (a x ψ)⁻¹) :=
  ⟨h.toRich.inv,fun _ _ => inv_pos.mpr (h.pos ..),fun ψ i => (h.slow ψ i).inv⟩

theorem div (h : Belt s p A a) (k : Belt s p B b) :
    Belt s p (A/B) (fun x ψ => a x ψ / b x ψ) := by
  simp only [div_eq_mul_inv]
  exact h.mul k.inv

end Belt

theorem Rich.gate (h : Rich s A a) (k : Rich s B b)
    (pos : ∀ x ψ, 0 < a x ψ) (src : ∀ x ψ, 0 < b x ψ)
    (r : ∀ x ψ φ, Price 0 (a x ψ / b x φ))
    (wa : A ≲ₖ[s.b] 1) (wb : B ≐ₖ[s.b] 1) :
    Gate s 0 0 1 a b :=
  ⟨_,_,h.belt pos,k.belt src,by simpa using r,le_rfl,
    by rw [max_self,tix_zero],fun _ => ⟨wa,wb⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
