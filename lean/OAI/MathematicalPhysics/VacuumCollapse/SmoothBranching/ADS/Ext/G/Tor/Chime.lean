module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Sound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The mixed projection on a control box

We can prescribe a value on the trapped foot through a short
equatorial interval if it has a suitable *extension* (Chime) to
a strip. In mixed coordinates, hold position fixed and vary the
latitudinal momentum. Trapped arguments are then found in pairs,
given by a fold. We interpolate the extension by two controls
there. The extension must have an improved width in the momentum
variable; the other variables need not.

This file reduces the moment problem to producing such an extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

/-!
# Inverting a fold

A one-dimensional family. Construct a Morse coordinate on the
whole interval and invert on a prescribed range. All with parameters
and quantitative variation (`Star`), preserving the valuation widths.

Our convention is a minimum, so we apply this to negative reach.
-/

section
namespace Morse

def Q : Set K := {q | Fog |q| 17}
def interval : Set K := Icc (-17) 17
abbrev lane (r : ℝ) := (Mesh.disc r Q).pad

variable {r : ℝ} {p q y : K}

theorem iQ : interval ⊆ Q := fun _ h => Fog.of_le (abs_le.mpr h)
theorem zeroQ : 0 ∈ Q := Fog.of_le (by rw [abs_zero]; karith)
theorem absQ (h : q ∈ Q) : |q| ≤ 17.0001 := by karith [Fog.rough h]
theorem priceQ (h : q ∈ Q) : Price 0 q :=
  (Price.ofNat 18).of_abs_le (le_trans (absQ h) (le_trans (by change (17.0001:K) ≤ 18; karith) (le_abs_self _)))

theorem ordQ : Q.OrdConnected :=
  ⟨fun _ a _ b y hy => by
    rcases le_total 0 y with h|h
    · exact (Fog.of_le ((abs_of_nonneg h).le.trans (hy.2.trans (le_abs_self _)))).trans b
    · exact (Fog.of_le ((abs_of_nonpos h).le.trans ((neg_le_neg hy.1).trans (neg_le_abs _)))).trans a⟩

theorem cozyQ (hr : 0 ≤ r) : (Mesh.disc r Q).Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => (Fog.near_abs ((mem_disc.mp hy).mono hr)).trans hx

theorem starQ : Star (lane r) r (fun x => x) := Light.id.star fun _ => priceQ

variable {A A₀ : Type} [Reps A A₀] {P : Pad A}

/-! ## Implicit function -/

structure Root (f : K → K) (p : K) : Prop where
  in_range : p ∈ interval
  split {q : K} : q ∈ Q → ∃ k : K, Low 0 k ∧ f q = (q-p)*k

namespace Root
variable {f : K → K}

theorem mem (h : Root f p) : p ∈ Q := iQ h.in_range

theorem zero (h : Root f p) : f p = 0 :=
  let ⟨_,_,e⟩ := h.split h.mem
  e.trans (by rw [sub_self,zero_mul])

theorem eq (h : Root f p) (hq : q ∈ Q) (e : f q = 0) : p = q :=
  let ⟨_,l,g⟩ := h.split hq
  (sub_eq_zero.mp ((mul_eq_zero.mp (g.symm.trans e)).resolve_right l.ne_zero)).symm

end Root

private theorem root_lift {f : A × K → K} {t : A → K} {S}
    (l : LiftsOn f (S ×ˢ Q)) (h : ∀ x ∈ S, Root (fun q => f (x,q)) (t x)) :
    LiftsOn t S := by
  have g : DetectOn ((S ×ˢ univ : Set (A × K)) ×ˢ interval) (fun x => f (x.1.1,x.2) ≠ 0) :=
    .neK (l.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hx => ⟨hx.1.1,iQ hx.2⟩)) (.const 0)
  have close {x} (hx : x ∈ S) (m : K → Prop) :
      (∀ q ∈ interval, f (x,q) ≠ 0 ∨ m q) ↔ m (t x) :=
    ⟨fun j => (j _ (h x hx).in_range).resolve_left (not_not.mpr (h x hx).zero),
      fun j _ hq => or_iff_not_imp_left.mpr fun e => (h x hx).eq (iQ hq) (not_not.mp e) ▸ j⟩
  exact liftsOn_iff_graph.mpr
    ⟨((g.or (.lt LiftsOn.id.fst.snd LiftsOn.id.snd)).forall_Icc.congr
      fun _ h => close h.1 (fun q => _ < q)),
     ((g.or (.lt LiftsOn.id.snd LiftsOn.id.fst.snd)).forall_Icc.congr
      fun _ h => close h.1 (fun q => q < _))⟩

theorem root_map [ArcTheory] {f : A × K → K} {t : A → K} (hr : 0 ≤ r)
    (g : Light (P.prod (lane r)) r f)
    (h : ∀ x ∈ P.s, Root (fun q => f (x,q)) (t x)) :
    P.Map (lane r) t := by
  refine ⟨root_lift g.lift h, fun {x} hx => ?_⟩
  have c := cozyQ hr
  have a := h _ hx.zero
  have anchor {s} (hs : s ∈ delta) : High r (f (x s,t (x 0))) := by
    have e := g.change (hx.pair (.const a.mem)) hs
    simpa only [a.zero,sub_zero] using e
  refine ⟨⟨arc_implicit r r (fun s q => f (x s,q)) (.const (t (x 0))) mem_disc_self
    (fun _ hs => (h _ (hx.maps hs)).zero) ?_ ?_ ?_,?_⟩,fun _ hs => (h _ (hx.maps hs)).mem⟩
  · exact fun y arc m => g.arc (hx.pair ⟨⟨arc,fun _ hs => (disc_eq (m _ zero_mem_delta)).symm.subset (m _ hs)⟩,
      fun _ hs => c.sub a.mem (m _ hs)⟩)
  · intro s hs z hz
    have e := (g.comp (.pair (.const (hx.maps hs)) .id)).high c a.mem hz
    simpa only [sub_add_cancel] using (e.add (anchor hs)).price
  · intro s hs z hz q _ p
    obtain ⟨k,l,e⟩ := (h _ (hx.maps hs)).split (c.sub a.mem hz)
    simpa only [e,mul_div_cancel_right₀ _ l.ne_zero,sub_zero,neg_sub] using (p.div l).neg
  · intro s hs
    obtain ⟨k,l,e⟩ := (h _ (hx.maps hs)).split a.mem
    apply mem_disc.mpr
    simpa only [e,mul_div_cancel_right₀ _ l.ne_zero,sub_zero,neg_sub] using ((anchor hs).div l).neg

/-! ## Divided differences -/

def chord (p q t : K) := p+(q-p)*t
def across (g : K → K) (p q : K) := ∫ᶻ t, g (chord p q t) ∂unitZ

theorem across_self (g : K → K) (p) : across g p p = g p := by
  simp only [across,chord,sub_self,zero_mul,add_zero,integralZ_const,unitZ_mass,one_smul]

structure Step (f g : K → K) : Prop where
  left : LiftsOn f Q
  right : LiftsOn g Q
  diff {x} : x ∈ Q → HasDifZ f x 1 (g x)

namespace Step
variable [IntegrationTheory] {f g : K → K} (h : Step f g)
include h

theorem sub (hp : p ∈ Q) (hq : q ∈ Q) :
    f q - f p = (q-p)*across g p q := by
  have m := ordQ.uIcc_subset hp hq
  rw [← integralZ_eq_sub (h.left.mono m) (h.right.mono m)
    (fun _ hx => h.diff (m (uIoo_subset_uIcc_self hx)))]
  rw [boxZ_eq_unitZ,Cart.content_k]
  · rfl
  rw [boxZ_set_k]; exact h.right.mono m

theorem flip (hp : p ∈ Q) (hq : q ∈ Q) : across g p q = across g q p := by
  rcases eq_or_ne q p with e|e
  · rw [e]
  exact mul_left_cancel₀ (sub_ne_zero.mpr e) (by karith [h.sub hp hq,h.sub hq hp])

private theorem rise (hp : p ∈ Q) (hq : q ∈ Q) (lt : p < q) :
    ∃ x ∈ uIcc p q, across g p q = g x := by
  have m := ordQ.uIcc_subset hp hq
  rw [uIcc_of_le lt.le] at *
  obtain ⟨x,hx,e⟩ := mean_valueZ lt (h.left.mono m)
    (fun _ hx => h.diff (m (Ioo_subset_Icc_self hx)))
  exact ⟨x,Ioo_subset_Icc_self hx,mul_left_cancel₀ (sub_pos.mpr lt).ne'
    (by rw [← h.sub hp hq,e,mul_comm])⟩

theorem sample (hp : p ∈ Q) (hq : q ∈ Q) :
    ∃ x ∈ uIcc p q, across g p q = g x := by
  rcases lt_trichotomy p q with e|e|e
  · exact h.rise hp hq e
  · rw [e]
    exact ⟨_,left_mem_uIcc,across_self ..⟩
  rw [uIcc_comm,h.flip hp hq]
  exact h.rise hq hp e

end Step

private abbrev wheel : Pad K := Pad.loose unitZ.set

private theorem unit {t : K} (h : t ∈ unitZ.set) : t ∈ Icc 0 1 := unitZ_set_k ▸ h

private theorem chordQ (hp : p ∈ Q) (hq : q ∈ Q) {t : K} (h : t ∈ unitZ.set) :
    chord p q t ∈ Q := by
  apply ordQ.uIcc_subset hp hq
  unfold chord
  rcases le_total p q with e|e
  · rw [uIcc_of_le e]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr e) (unit h).1),
      by karith [mul_le_mul_of_nonneg_left (unit h).2 (sub_nonneg.mpr e)]⟩
  rw [uIcc_of_ge e]
  exact ⟨by karith [mul_le_mul_of_nonneg_left (unit h).2 (sub_nonneg.mpr e)],
    add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (unit h).1)⟩

private theorem star_unit : Star wheel r (fun x => x) where
  lift := .id
  arc {g} h := (Arc.const (g 0)).congr fun _ ht => (h.plot _ ht).symm
  change h _ ht := by rw [h.plot _ ht,sub_self]; exact .zero
  price h := Price.one.of_abs_le (by rw [abs_one,abs_of_nonneg (unit h).1]; exact (unit h).2)

variable {e d : A → K}

private theorem chord_map (h : P.Map (lane r) d) (k : P.Map (lane r) e) :
    (P.prod wheel).Map (lane r) (fun z => chord (d z.1) (e z.1) z.2) :=
  let a := starQ.comp h
  ((a.comp .left).add ((((starQ.comp k).sub a).comp .left).mul (star_unit.comp .right))).map
    fun _ hx => chordQ (h.maps hx.1) (k.maps hx.1) hx.2

private theorem mass : Price 0 (unitZ : MeasureZ K).mass := by rw [unitZ_mass]; exact Price.one

section
variable [IntegrationTheory] [GenericTheory]

private theorem star_avg {f : A × K → K} (h : Star (P.prod wheel) r f) :
    Star P r (fun x => ∫ᶻ t, f (x,t) ∂unitZ) := by
  have lift {x} (hx : x ∈ P.s) : LiftsOn (fun t => f (x,t)) unitZ.set :=
    h.lift.comp (.pair (.const x) .id) fun _ ht => ⟨hx,ht⟩
  have g := (h.fringe.integral mass).mono (zero_add _).ge
  refine ⟨⟨g.lift,g.arc,fun k _ ht => ?_⟩,g.price⟩
  rw [← integralZ_sub]
  exact (high_integralZ_finite mass ((lift (k.maps ht)).sub (lift k.zero))
    (fun _ hs => h.change (k.pair (.const hs)) ht)).mono (zero_add _).ge

theorem fringe_across {s : ℝ} {g : A → K → K}
    (w : Fringe (P.prod (lane r)) s (Function.uncurry g))
    (h : P.Map (lane r) d) (k : P.Map (lane r) e) :
    Fringe P s (fun x => across (g x) (d x) (e x)) :=
  ((w.comp (.pair .left (chord_map h k))).integral mass).mono (zero_add _).ge

end

/-! ## Geometry -/

structure Key where
  D : K → K
  S : K → K
  L : K → K

namespace Key
variable (k : Key)

def peak := Classical.epsilon (fun p => p ∈ interval ∧ k.S p = 0)
def roll (q : K) := across k.L k.peak q
def heft (q : K) (t : K) := t*k.roll (chord k.peak q t)
def coeff (q : K) := integralZ unitZ (k.heft q)
def factor (q : K) := K.sqrt (k.coeff q)
def height (q : K) := (q-k.peak)*k.factor q
def finger (u : K) := Classical.epsilon (fun q => q ∈ interval ∧ k.height q = u)

end Key

/-- Core width `w`; secants of slope from its root bounded below by `b`. -/
structure Tuned (b w : K) (k : Key) : Prop where
  pos : 0 < w
  small : w ≤ 1
  base : 0 < b
  low : Low 0 b
  rise : Step k.D k.S
  next : Step k.S k.L
  core (q : K) : |q| ≤ w → b ≤ k.L q
  away (q : K) : q ∈ Q → w ≤ |q| → 2*b*q^2 ≤ k.S q*q
  depth (q : K) : |q| = 17 → 0.941 ≤ k.D q - k.D 0

variable {k : Key} {w b : K}

theorem low_above (h : Low 0 b) (p : 0 ≤ b) (l : b ≤ q) : Low 0 q :=
  h.of_abs_le ((abs_of_nonneg p).le.trans (l.trans (le_abs_self _)))

private theorem away_secant {d : K} (h : |p| < |q|) (b0 : 0 < b)
    (e : 2*b*q^2 ≤ (q-p)*d*q) : b ≤ d := by
  have a : |p*q| < q^2 := by
    rw [abs_mul, ← sq_abs q,sq]
    exact mul_lt_mul_of_pos_right h ((abs_nonneg p).trans_lt h)
  obtain ⟨l,u⟩ := abs_lt.mp a
  exact le_of_mul_le_mul_left (by karith [e,mul_lt_mul_of_pos_left l b0])
    (show 0 < (q-p)*q by karith [u])

namespace Tuned
variable (h : Tuned b w k)
include h

private theorem ends (hq : q ∈ Q) (a : w ≤ |q|) : 0 < k.S q*q :=
  (mul_pos (mul_pos (by karith) h.base) (sq_pos_of_ne_zero
    (abs_pos.mp (h.pos.trans_le a)))).trans_le (h.away q hq a)

variable [IntegrationTheory]

private theorem peak_spec :
    k.peak ∈ interval ∧ k.S k.peak = 0 := by
  have m : uIcc (-w) w ⊆ interval := by
    rw [uIcc_of_le (by karith [h.pos])]
    exact Icc_subset_Icc (by karith [h.small]) (by karith [h.small])
  refine Classical.epsilon_spec (p:=fun p => p ∈ interval ∧ k.S p = 0) ?_
  have a := h.ends (iQ (m left_mem_uIcc)) (by rw [abs_neg]; exact le_abs_self _)
  have b := h.ends (iQ (m right_mem_uIcc)) (le_abs_self _)
  obtain ⟨p,hp,e⟩ := intermediate_valueZ (h.rise.right.mono (m.trans iQ))
    (Icc_subset_uIcc (show 0 ∈ Icc _ _ from
      ⟨by by_contra! g; karith [a,mul_pos g h.pos],(pos_of_mul_pos_left b h.pos.le).le⟩))
  exact ⟨_,m hp,e⟩

theorem peak : k.peak ∈ Q := iQ h.peak_spec.1

theorem slope (hq : q ∈ Q) : k.S q = (q-k.peak)*k.roll q := by
  simpa only [h.peak_spec.2,sub_zero,Key.roll] using h.next.sub h.peak hq

theorem roll (hq : q ∈ Q) : b ≤ k.roll q := by
  have p : |k.peak| ≤ w := by
    by_contra! e
    have g := h.ends h.peak e.le
    rw [h.peak_spec.2,zero_mul] at g
    exact lt_irrefl _ g
  rcases le_or_gt |q| w with m|m
  · obtain ⟨x,hx,e⟩ := h.next.sample h.peak hq
    have a : x ∈ Icc (-w) w :=
      ordConnected_Icc.uIcc_subset (abs_le.mp p) (abs_le.mp m) hx
    exact (h.core x (abs_le.mpr a)).trans e.ge
  exact away_secant (p.trans_lt m) h.base ((h.slope hq) ▸ h.away q hq m.le)

theorem low_roll (hq : q ∈ Q) : Low 0 (k.roll q) :=
  low_above h.low h.base.le (h.roll hq)

theorem root : Root k.S k.peak :=
  ⟨h.peak_spec.1,fun hq => ⟨_,h.low_roll hq,h.slope hq⟩⟩

omit h in
private theorem avg : (∫ᶻ t : K, t ∂unitZ) = 1/2 := by
  have g := integralZ_eq_sub (a:=0) (b:=1) (LiftsOn.id.mul LiftsOn.id)
    ((LiftsOn.const 2).mul LiftsOn.id) (fun x _ => by
      rw [two_mul]
      simpa using (HasDifZ.id (x:=(x:K)) (v:=1)).mul .id)
  rw [integralZ_const_mul] at g
  change (∫ᶻ t : K, t ∂boxZ 0 1) = _
  karith [g]

variable [GenericTheory]

private theorem coeff (hq : q ∈ Q) : b/2 ≤ k.coeff q := by
  have r : LiftsOn k.roll Q :=
    .integralZ_finite (h.next.right.comp ((LiftsOn.const _).add
      ((LiftsOn.id.fst.sub (.const _)).mul LiftsOn.id.snd))
      (fun _ hx => chordQ h.peak hx.1 hx.2))
  have g : LiftsOn (k.heft q) unitZ.set :=
    LiftsOn.id.mul (r.comp ((LiftsOn.const _).add ((LiftsOn.const _).mul .id))
      (fun _ hx => chordQ h.peak hq hx))
  rw [show b/2 = (1/2)*b by karith, ← avg,← integralZ_mul_const]
  exact integralZ_mono_finite (by rw [unitZ_mass]; exact zero_le_one)
    (LiftsOn.id.mul (.const _)) g fun _ ht =>
      mul_le_mul_of_nonneg_left (h.roll (chordQ h.peak hq ht)) (unit ht).1

private theorem positive (hq : q ∈ Q) : 0 < k.coeff q :=
  (half_pos h.base).trans_le (h.coeff hq)

private theorem low_coeff (hq : q ∈ Q) : Low 0 (k.coeff q) :=
  low_above (by simpa using h.low.div (Price.ofNat 2) (by norm_num)) (half_pos h.base).le (h.coeff hq)

theorem square (hq : q ∈ Q) : k.D q - k.D k.peak = (k.height q)^2 := by
  have e : across k.S k.peak q = (q-k.peak)*k.coeff q := by
    rw [Key.coeff,← integralZ_const_mul]
    refine integralZ_congr' fun t ht => ?_
    rw [h.slope (chordQ h.peak hq ht)]
    unfold Key.heft chord
    ring
  rw [h.rise.sub h.peak hq,e,Key.height,mul_pow,Key.factor,K.sq_sqrt (h.positive hq).le]
  ring

private theorem finger_spec (l : LiftsOn k.height Q) (hy : y^2 ≤ 0.941) :
    k.finger y ∈ interval ∧ k.height (k.finger y) = y := by
  refine Classical.epsilon_spec (p:=fun q => q ∈ interval ∧ k.height q = y) ?_
  have far {q : K} (e : |q| = 17) : |y| ≤ |k.height q| := by
    rw [← sq_le_sq,← h.square (Fog.of_le e.le)]
    karith [hy,h.depth q e,h.square zeroQ,sq_nonneg (k.height 0)]
  have m := h.peak_spec.1
  have a : k.height (-17) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr m.1) (K.sqrt_nonneg _)
  have b : 0 ≤ k.height 17 :=
    mul_nonneg (sub_nonneg.mpr m.2) (K.sqrt_nonneg _)
  have hy' : y ∈ Icc (k.height (-17)) (k.height 17) :=
    ⟨neg_le_neg_iff.mp ((neg_le_abs _).trans ((far (by norm_num)).trans (abs_of_nonpos a).le)),
      (le_abs_self _).trans ((far (by norm_num)).trans (abs_of_nonneg b).le)⟩
  have e : uIcc (-17) 17 = interval := uIcc_of_le (by karith)
  rw [← e]
  exact intermediate_valueZ (l.mono (e.subset.trans iQ)) (Icc_subset_uIcc hy')

variable [ArcTheory] (hr : 0 ≤ r) (fac : Star (lane r) r k.factor)
include hr fac

private theorem low_dh (hq : q ∈ Q) : Low 0 (difZ k.height q 1) := by
  set d := difZ k.height q 1
  have g : HasDifZ k.height q 1 _ :=
    (HasDifZ.id.sub (.const k.peak)).mul ((fac.fringe.holAt (cozyQ hr) hq).hasDifZ _)
  have e := g.difZ
  rcases eq_or_ne q k.peak with j|j
  · subst q
    rw [show d = k.factor k.peak by simpa using e]
    exact ((h.low_coeff hq).sqrt (h.positive hq).le).mono (by norm_num)
  have r₁ : HasDifZ (fun q => k.height q*k.height q) q 1 (k.S q - 0) := by
    refine ((h.rise.diff hq).sub (.const (k.D k.peak))).congr ?_
    filter_upwards [disc_mem_nhdsZ r] with y hy
    exact (h.square ((cozyQ hr).sub hq hy)).trans (sq _)
  rw [← e] at g
  have f := r₁.difZ.symm.trans (g.mul g).difZ
  rw [sub_zero,h.slope hq,Key.height] at f
  have l : k.roll q = (2*k.factor q)*d :=
    mul_left_cancel₀ (sub_ne_zero.mpr j) (f.trans (by dsimp [d]; ring))
  exact fun v => h.low_roll hq (l.symm ▸ (((Price.ofNat 2).mul (fac.price hq)).mul_high v).mono
    (by norm_num))

private theorem finger_root (hy : y^2 ≤ 0.941) :
    Root (fun q => k.height q - y) (k.finger y) := by
  have j : Fringe (lane r) 0 k.height :=
    ((starQ.sub (.const (priceQ h.peak))).mul fac).fringe
  have s : Step k.height (fun q => difZ k.height q 1) :=
    ⟨j.lift,(j.diff (cozyQ hr) .one).lift,fun hx => (j.holAt (cozyQ hr) hx).hasDifZ _⟩
  obtain ⟨v,e⟩ := h.finger_spec j.lift hy
  refine ⟨v,fun hq => ?_⟩
  obtain ⟨x,hx,g⟩ := s.sample (iQ v) hq
  refine ⟨_,h.low_dh hr fac (ordQ.uIcc_subset (iQ v) hq hx),?_⟩
  have m := s.sub (iQ v) hq
  rwa [e,g] at m

end Tuned

/-! ## Regularity -/

structure Octave (P : Pad A) (r : ℝ) (b w : K) (f : A → Key) : Prop where
  nn : 0 ≤ r
  tune {x} : x ∈ P.s → Tuned b w (f x)
  d : Star (P.prod (lane r)) r (fun z => (f z.1).D z.2)
  s : Star (P.prod (lane r)) r (fun z => (f z.1).S z.2)
  l : Star (P.prod (lane r)) r (fun z => (f z.1).L z.2)

namespace Octave

variable {f : A → Key} (a : Octave P r b w f)
include a

variable [IntegrationTheory] [ArcTheory]

theorem peak : P.Map (lane r) (fun x => (f x).peak) :=
  root_map a.nn a.s.toLight fun _ hx => (a.tune hx).root

variable [GenericTheory]

private theorem roll : Star (P.prod (lane r)) r (fun z => (f z.1).roll z.2) :=
  star_avg (a.l.comp (.pair (Pad.Map.left.comp .left) (chord_map (a.peak.comp .left) .right)))

private theorem heft : Star ((P.prod (lane r)).prod wheel) r (fun z => (f z.1.1).heft z.1.2 z.2) :=
  (star_unit.comp .right).mul (a.roll.comp (.pair (Pad.Map.left.comp .left)
    (chord_map (a.peak.comp .left) .right)))

private theorem coeff : Star (P.prod (lane r)) r (fun z => (f z.1).coeff z.2) :=
  star_avg a.heft

private theorem factor [ElemTheory] : Star (P.prod (lane r)) r (fun z => (f z.1).factor z.2) :=
  a.coeff.sqrt a.nn (fun _ hx => (a.tune hx.1).low_coeff hx.2)

variable [ElemTheory]

theorem height : Star (P.prod (lane r)) r (fun z => (f z.1).height z.2) :=
  ((starQ.comp .right).sub (starQ.comp (a.peak.comp .left))).mul a.factor

omit a [ElemTheory] [GenericTheory] [ArcTheory] [IntegrationTheory] in
private theorem slice {x} (hx : x ∈ P.s) (f : A → K → K)
    (g : Star (P.prod (lane r)) r (fun z => f z.1 z.2)) : Star (lane r) r (f x) :=
  g.comp (.pair (.const hx) .id)

theorem root {x} (hx : x ∈ P.s) (hy : y^2 ≤ 0.941) :
    Root (fun q => (f x).height q - y) ((f x).finger y) :=
  (a.tune hx).finger_root a.nn (slice hx (fun x => (f x).factor) a.factor) hy

theorem finger {B B₀ : Type} [Reps B B₀] {R : Pad B} {g : B → A} {u : B → K}
    (m : R.Map P g) (h : Light R r u) (k : ∀ x ∈ R.s, u x^2 ≤ 0.941) :
    R.Map (lane r) (fun x => (f (g x)).finger (u x)) :=
  root_map a.nn ((a.height.toLight.comp (.pair (m.comp .left) .right)).sub (h.comp .left))
    fun x hx => a.root (m.maps hx) (k x hx)

end Octave

/-!
## Interpolation

Suppose two fields `U`, `V` span first jets and separate pairs,
quantitatively, because they are close to (-1,q). Interpolate
an arbitrary regular `F` by a combination of them at the
two points of each fiber. Cramer's rule after taking divided
differences shows the coefficients regular in signed height;
they are even and thus descend through squaring by the Seeley
construction.
-/

def reed (x : K) := fold x * K.smoothTransition (1882 - 2000*fold x^2)

private theorem reed_size (x : K) : reed x ^ 2 ≤ 0.941 := by
  unfold reed
  rcases le_total (fold x^2) 0.941 with h|h
  · refine le_trans ?_ h
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _))
  rw [K.smoothTransition.zero_of_nonpos (by karith [h]),mul_zero]
  karith

private theorem reed_eq (h : y^2 ≤ 0.9405) : reed y = y := by
  have a : |y| ≤ 10000 :=
    (sq_le_sq₀ (abs_nonneg _) (by karith)).mp (by rw [sq_abs]; karith [h])
  rw [reed,fold_small a,K.smoothTransition.one_of_one_le (by karith [h]),mul_one]

private theorem light_reed [ArcTheory] [ElemTheory] (h : Light P r d) (l : 0 ≤ r) :
    Light P r (fun x => reed (d x)) :=
  let g := h.fold l
  let a := Light.sub (.const 1882) ((g.pow 2).toLight.const_mul (Price.ofNat 2000))
  (g.mul (a.smoothTransition l)).toLight

def rate (f : K → K) (p : K) := difZ f p 1
def dd (f : K → K) := across (rate f)

def det (f g : K → K) (p q : K) := f p * dd g p q - g p * dd f p q

structure Trio where
  resonator : Key
  U : K → K
  V : K → K
  F : K → K
  /-- Desired level. -/
  level : K

namespace Trio
variable (t : Trio)

def cramer (p q : K) :=
  (det t.F t.V p q / det t.U t.V p q, det t.U t.F p q / det t.U t.V p q)

def side (y : K) := t.resonator.finger (reed y)

def music (y : K) := t.cramer (t.side y) (t.side (-y))

def receiver := t.level - t.resonator.D t.resonator.peak

def sound := glide t.music t.receiver

end Trio

structure Blend (t : Trio) (q : K) : Prop where
  one : t.U q ≤ -0.9
  two : |t.V q| ≤ 18
  first : |rate t.U q| ≤ 0.001
  second : |rate t.V q - 1| ≤ 0.001

abbrev thread (g : A → K → K) (z : A × K) := g z.1 z.2

structure Song (P : Pad A) (ρ p : ℝ) (b w : K) (f : A → Trio) : Prop where
  fine : Octave P (ρ/2) b w (fun x => (f x).resonator)
  coarse : Octave P ρ b w (fun x => (f x).resonator)
  light : Light P ρ (fun x => (f x).level)
  first : Fringe (P.prod (lane (ρ/2))) 0 (thread (fun x => (f x).U))
  second : Fringe (P.prod (lane (ρ/2))) 0 (thread (fun x => (f x).V))
  third : Fringe (P.prod (lane (ρ/2))) p (thread (fun x => (f x).F))
  blend {x q} : x ∈ P.s → q ∈ Q → Blend (f x) q

private theorem det_flip [IntegrationTheory] {f g : K → K}
    (u : Step f (rate f)) (v : Step g (rate g)) (hp : p ∈ Q) (hq : q ∈ Q) :
    det f g p q = det f g q p := by
  unfold det dd
  rw [← u.flip hp hq,← v.flip hp hq,sub_eq_iff_eq_add.mp (u.sub hp hq),
    sub_eq_iff_eq_add.mp (v.sub hp hq)]
  ring

private theorem exact_play (t : Trio) (ne : det t.U t.V p q ≠ 0) :
    (t.cramer p q).1*t.U p + (t.cramer p q).2*t.V p = t.F p := by
  change _ / _ * _ + _ / _ * _ = _
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff ne]
  unfold det
  ring

private theorem det_bound {x y a c : K} (px : Price 0 x) (py : Price 0 y)
    (h : x ≤ -0.9) (k : |y| ≤ 18) (ha : |a| ≤ 0.001) (hc : |c-1| ≤ 0.001) :
    ExactPrice 0 (x*c-y*a) := by
  obtain ⟨l,u⟩ := abs_le.mp hc
  have pa := Price.one.of_abs_le (ha.trans (by rw [abs_one]; karith))
  have pc := (Price.one.of_abs_le (hc.trans (by rw [abs_one]; karith))).add (Price.one)
  rw [sub_add_cancel] at pc
  refine ⟨((px.mul pc).sub (py.mul pa)).mono (zero_add _).ge,?_⟩
  have z := mul_le_mul k ha (abs_nonneg a) (by karith)
  rw [← abs_mul] at z
  rw [← neg_neg (x*c-y*a)]
  exact (low_coin (by karith [mul_le_mul_of_nonneg_right h (show 0 ≤ c by karith [l]),
    (abs_le.mp z).1,l])).neg

variable {ρ s : ℝ} {x : A}

private theorem step_rate [ArcTheory] (hr : 0 ≤ r) {g : A → K → K}
    (u : Fringe (P.prod (lane r)) s (thread g)) (hx : x ∈ P.s) :
    Step (g x) (rate (g x)) :=
  let c := cozyQ hr
  let h : Fringe (lane r) s (g x) := u.comp (.pair (.const hx) .id)
  ⟨h.lift,(h.diff c .one).lift,fun hy => (h.holAt c hy).hasDifZ _⟩

private theorem fringe_det [ArcTheory] [IntegrationTheory] [GenericTheory]
    {B B₀ : Type} [Reps B B₀] {R : Pad B} {g : B → A} {d e : B → K}
    (m : R.Map P g) (h : R.Map (lane r) d) (k : R.Map (lane r) e)
    (hr : 0 ≤ r) {t z : ℝ} {f₁ f₂ : A → K → K}
    (a : Fringe (P.prod (lane r)) s (thread f₁))
    (b : Fringe (P.prod (lane r)) t (thread f₂)) (l : z ≤ s+t-r) :
    Fringe R z (fun x => det (f₁ (g x)) (f₂ (g x)) (d x) (e x)) := by
  have sec {f : A → K → K} {v} (hf : Fringe (P.prod (lane r)) v (thread f)) :
      Fringe R (v-r) (fun x => dd (f (g x)) (d x) (e x)) :=
    fringe_across (g:=fun x => rate (f (g x)))
      ((hf.diff_right (cozyQ hr) .one).comp (.pair (m.comp .left) .right)) h k
  exact (((a.comp (m.pair h)).mul (sec b)).mono (by linarith)).sub
    (((b.comp (m.pair h)).mul (sec a)).mono (by linarith))

namespace Song
variable {f : A → Trio} (a : Song P ρ s b w f)
variable [ArcTheory] [IntegrationTheory]
include a

private theorem flip (hx : x ∈ P.s) (hp : p ∈ Q) (hq : q ∈ Q) :
    (f x).cramer p q = (f x).cramer q p := by
  have u := step_rate a.fine.nn a.first hx
  have v := step_rate a.fine.nn a.second hx
  have z := step_rate a.fine.nn a.third hx
  rw [Trio.cramer,det_flip z v hp hq,det_flip u v hp hq,det_flip u z hp hq]
  rfl

private theorem denom (hx : x ∈ P.s) (hp : p ∈ Q) (hq : q ∈ Q) :
    ExactPrice 0 (det (f x).U (f x).V p q) := by
  obtain ⟨_,i,j⟩ := (step_rate a.fine.nn a.first hx).sample hp hq
  obtain ⟨_,k,l⟩ := (step_rate a.fine.nn a.second hx).sample hp hq
  unfold det dd
  rw [j,l]
  have g := a.blend hx hp
  have m : (x,p) ∈ (P.prod (lane (ρ/2))).s := ⟨hx,hp⟩
  exact det_bound (a.first.price m) (a.second.price m) g.one g.two
    (a.blend hx (ordQ.uIcc_subset hp hq i)).first (a.blend hx (ordQ.uIcc_subset hp hq k)).second

variable [GenericTheory]

private theorem cramer {B B₀ : Type} [Reps B B₀] {R : Pad B} {g : B → A} {d e : B → K}
    (m : R.Map P g) (h : R.Map (lane (ρ/2)) d) (k : R.Map (lane (ρ/2)) e) :
    Fringe R (s-ρ/2) (fun x => (f (g x)).cramer (d x) (e x)) := by
  have z := fringe_det m h k a.fine.nn a.first a.second le_rfl
  have i := fringe_det m h k a.fine.nn a.third a.second (z:=s-ρ/2) (by linarith)
  have j := fringe_det m h k a.fine.nn a.first a.third (z:=s-ρ/2) (by linarith)
  have v := fun x (hx : x ∈ R.s) => a.denom (m.maps hx) (h.maps hx) (k.maps hx)
  have l : Fringe R 0 _ := ⟨z.lift,fun hx => (v _ hx).price,z.arc⟩
  exact ((i.div l (fun x hx => (v x hx).low)).pair
    (j.div l (fun x hx => (v x hx).low))).mono (by linarith)

variable [ElemTheory]

private theorem music :
    Fringe (P.prod (Mesh.disc (ρ/2) univ).pad) (s-ρ/2) (fun z => (f z.1).music z.2) :=
  a.cramer .left
    (a.fine.finger .left (light_reed (Light.id.comp .right) a.fine.nn) (fun _ _ => reed_size _))
    (a.fine.finger .left (light_reed (Light.id.comp .right).neg a.fine.nn) (fun _ _ => reed_size _))

private theorem side (hx : x ∈ P.s) (y) : (f x).side y ∈ Q :=
  (a.fine.root hx (reed_size y)).mem

private theorem even (hx : x ∈ P.s) (y) : (f x).music (-y) = (f x).music y := by
  rw [Trio.music,neg_neg]
  exact a.flip hx (a.side hx _) (a.side hx _)

theorem play (hx : x ∈ P.s) (hp : p ∈ Q) (l : (f x).level = (f x).resonator.D p)
    (g : (f x).receiver ≤ 0.9405) :
    (f x).sound.1*(f x).U p + (f x).sound.2*(f x).V p = (f x).F p := by
  let y := (f x).resonator.height p
  have z : (f x).receiver = y^2 := by
    rw [Trio.receiver,l]
    exact (a.fine.tune hx).square hp
  have v : (f x).side y = p :=
    (a.fine.root hx (reed_size y)).eq hp (sub_eq_zero.mpr (reed_eq (z ▸ g)).symm)
  have e : (f x).sound = (f x).music y := by
    rw [Trio.sound,z,glide_eq _ (sq_nonneg y),K.sqrt_sq_eq_abs]
    rcases abs_choice y with h|h
    · rw [h]
    · rw [h,a.even hx]
  rw [e,Trio.music,v]
  exact exact_play _ (a.denom hx hp (a.side hx _)).ne_zero

theorem sound [KSee] [KSeeGeometry] :
    Fringe P (s-ρ/2) (fun x => (f x).sound) :=
  let z : Light P ρ (fun x => (f x).receiver) :=
    a.light.sub (a.coarse.d.toLight.comp (.pair .id a.coarse.peak))
  let m : P.Map (stern (ρ/2)).pad (fun x => (f x).receiver) :=
    ⟨z.lift,fun h => ⟨⟨z.arc h,fun _ ht => cozy_stern.disc (mem_univ _)
      (mem_disc.mpr ((z.change h ht).mono (by change 2*(ρ/2) ≤ ρ; linarith)))⟩,
      fun _ _ => mem_univ _⟩⟩
  (fringe_glide (f:=fun x => (f x).music) a.music (fun _ => a.even)).comp (.pair .id m)

end Song
end Morse
end

/-! # Mixed strip -/

namespace Harps
open scoped RealArith

open TS

variable (a : Harps)

def elapsed (z : TS K) := z.1 - a.t₀

structure Tide (z : TS K) : Prop where
  deep : a.Deep z
  foot : z.foot = z
  p : z.2.2 0 = -1

abbrev halfRate := a.ρ/2

theorem half_base : σG/1000 ≤ a.halfRate := by unfold halfRate; rarith [a.rate.1]
theorem half_pos : 0 < a.halfRate := by unfold halfRate; rarith [a.live]

/-! ## The mixed strip -/

def perch : Set Place :=
  {x | Price 0 (x.1-a.t₀) ∧ |x.2 1-3| ≤ 1.9*a.s ∧ |x.2 2| ≤ a.w^2}

abbrev loft : Pad Place := (Mesh.disc a.ρ a.perch).pad

abbrev loftLine (r : ℝ) := a.loft.prod (Morse.lane r)

def probe (x : Place) (q : K) : TS K := (x.1,x.2,vec3 (-1) 0 q)

structure Chime (p : ℝ) (f : TS K → K) : Prop where
  ok : Fringe (a.loftLine a.halfRate) p (fun z => f (probe z.1 z.2))
  lon {x q φ} : x ∈ a.perch → q ∈ Morse.Q → Slides (2*K.pi) φ →
    f (probe x q + slide 0 φ) = f (probe x q)
  small {z} : a.Tide z → 0.060 ≤ z.c → a.elapsed z ∈ a.span → f (a.back z) ≠ 0 →
    |a.elapsed z| ≤ 150 ∧ |(a.back z).2.1 2| ≤ a.w^2/2

variable {x : Place} {q : K} {r : ℝ}

theorem probe_curve (x q) :
    probe x q = curve x.1 (x.2 0) (x.2 1) (x.2 2) q :=
  Prod.ext rfl (Prod.ext (funext (three rfl rfl rfl)) rfl)

theorem probe_slope (x q) : HasDifZ (probe x) q 1 (ep 2) := by
  refine (.pair (.const _) (.pair (.const _) (hasDifZ_pi_iff.mpr ?_)))
  intro i
  fin_cases i <;> rw [Pi.single_apply] <;> split
  · contradiction
  · exact .const (-1)
  · contradiction
  · exact .const 0
  · exact .id
  · contradiction

theorem light_probe (hr : r ≤ a.ρ) :
    Light (a.loftLine r) r (fun z => probe z.1 z.2) :=
  let m := (Light.id.mono hr).comp (Pad.Map.left (P:=a.loft) (Q:=Morse.lane r))
  m.fst.pair (m.snd.pair (.vector (.const _) (.const _) (Light.id.comp .right)))

theorem probe_strip (hx : x ∈ a.perch) (hq : q ∈ Morse.Q) :
    Vitric.strip true a.s (x.2 1) (x.2 2) q :=
  ⟨hx.2.1.trans_lt (by karith [a.sp]),
    hx.2.2.trans_lt (show a.w^2 < 2*a.w^2 by karith [pow_pos a.wp 2]),
    (Morse.absQ hq).trans_lt (by karith)⟩

theorem probe_flat (hx : x ∈ a.perch) (hq : q ∈ Morse.Q) :
    a.Flat (probe x q) := by
  have g := a.probe_strip hx hq
  rw [probe_curve]
  exact a.curve_flat _ _ ⟨le_of_lt g.1,le_of_lt g.2.1,le_of_lt g.2.2⟩

theorem cos_perch (hx : x ∈ a.perch) : 0.999999 ≤ K.cos (x.2 2) := by
  have k := K.abs_cos_sub_cos_le (x.2 2) 0
  rw [K.cos_zero,sub_zero] at k
  karith [(abs_le.mp (k.trans hx.2.2)).1,pow_le_pow_left₀ a.wp.le (a.ws.trans a.small) 2]

theorem probe_I (hx : x ∈ a.perch) (q : K) :
    (probe x q).I^2 ≤ 1.00001^2 + q^2 := by
  rw [I_sq]
  refine add_le_add (sq_le_sq.mpr ?_) le_rfl
  have h := a.cos_perch hx
  have p : 0 < K.cos (x.2 2) := by karith [h]
  change |-1 / K.cos (x.2 2)| ≤ _
  rw [abs_div,abs_neg,abs_one,abs_of_pos p]
  exact le_trans ((div_le_iff₀ p).mpr (by karith [h])) (le_abs_self _)

theorem probe_c (hx : x ∈ a.perch) (hq : q ∈ Morse.Q) :
    0.0586 ≤ (probe x q).c := by
  have g := (a.probe_flat hx hq).crown
  have i := a.probe_I hx q
  have b := sq_le_sq.mpr ((Morse.absQ hq).trans (le_abs_self _))
  rw [← mul_le_mul_iff_left₀ g.I_pos,g.c_mul]
  change _ ≤ -(-1)
  exact (sq_le_sq₀ (mul_nonneg (by karith) g.I_pos.le) (by karith)).mp (by karith [i,b])

private theorem c_zero (hx : x ∈ a.perch) : 0.9999 ≤ (probe x 0).c := by
  have g := (a.probe_flat hx Morse.zeroQ).crown
  rw [← mul_le_mul_iff_left₀ g.I_pos,g.c_mul]
  change _ ≤ -(-1)
  exact (sq_le_sq₀ (mul_nonneg (by karith) g.I_pos.le) (by karith)).mp
    (by karith [a.probe_I hx 0])

private theorem c_end (hx : x ∈ a.perch) (k : |q| = 17) :
    (probe x q).c ≤ 0.05883 := by
  have g := (a.probe_flat hx (Fog.of_le k.le)).crown
  rw [← mul_le_mul_iff_left₀ g.I_pos,g.c_mul]
  change -(-1) ≤ _
  karith [(k.ge.trans (probe x q).py_le)]

/-! ## The instrument -/

abbrev reach := reachFrom a.b.A
abbrev gain := -a.s⁻¹
abbrev floorSlope := a.s/2

def string (x : Place) : Morse.Key :=
  ⟨fun q => a.gain*a.reach (probe x q),
    fun q => a.gain*dpy a.reach (probe x q),
    fun q => a.gain*dpy (dpy a.reach) (probe x q)⟩

open Classical in
def trio (f : TS K → K) (x : Place) : Morse.Trio where
  resonator := a.string x
  U q := -1 + (gradTS a.b.A (probe x q)).2.1 0
  V q := q + (gradTS a.b.A (probe x q)).2.1 2
  F q := if q ∈ Morse.Q then f (probe x q) else 0
  level := a.gain*x.2 1

variable {f : TS K → K} {p : ℝ}

private theorem fee : Price 0 a.gain := by
  simpa only [gain,neg_zero] using a.life.low.inv.neg

private theorem scale_gain (v : K) : a.s*(a.gain*v) = -v := by
  rw [gain,← mul_assoc,mul_neg,mul_inv_cancel₀ a.sp.ne',neg_mul,one_mul]

section
variable [ArcTheory]

private theorem depth (hx : x ∈ a.perch) {y} (hq : q ∈ Morse.Q) (hy : y ∈ Morse.Q) :
    (a.string x).D q - (a.string x).D y ≤ (probe x y).c - (probe x q).c + 2e-8 := by
  change a.gain*_ - a.gain*_ ≤ _
  rw [← mul_le_mul_iff_right₀ a.sp,mul_sub,a.scale_gain,a.scale_gain]
  have k := (abs_le.mp (a.roll (a.probe_flat hx hq))).2
  have l := (abs_le.mp (a.roll (a.probe_flat hx hy))).1
  simp only [Booth.offset,probe] at k l
  unfold reach reachFrom probe
  karith [k,l]

private theorem test (hx : x ∈ a.perch) (hq : q ∈ Morse.Q) :
    (|q| ≤ a.w → a.floorSlope ≤ (a.string x).L q) ∧
    (a.w ≤ |q| → 2*a.floorSlope*q^2 ≤ (a.string x).S q*q) := by
  have k := a.fair x.1 (x.2 0) (a.probe_strip hx hq)
  simp only [Vitric.scan,← probe_curve] at k
  constructor
  · intro e
    have b : dpy (dpy a.reach) (probe x q) ≤ -0.25*a.s :=
      k.2.1 (show |q| < 3*a.w by karith [e,a.wp])
    change a.s/2 ≤ a.gain*_
    rw [← mul_le_mul_iff_right₀ a.sp,a.scale_gain]
    karith [b,a.sp,a.small*a.sp]
  · intro e
    have b : q*dpy a.reach (probe x q) ≤ -(a.s^2)*q^2 :=
      k.1 (.inl (show 0.5*a.w < |q| by karith [e,a.wp]))
    change 2*(a.s/2)*_ ≤ (a.gain*_)*_
    rw [← mul_le_mul_iff_right₀ a.sp,mul_assoc a.gain,a.scale_gain]
    karith [b]

theorem probe_water (hr : r ≤ a.ρ) :
    (a.loftLine r).Map (Mesh.disc r water).pad (fun z => probe z.1 z.2) :=
  (a.light_probe hr).map fun _ hx => a.well (a.probe_flat hx.1 hx.2)

variable (hr : σG/1000 ≤ r)
include hr

theorem rich : Melody water r 998 a.reach :=
  (Melody.const (Price.ofNat 3)).sub ((a.grad hr).snd.snd.apply 1)

theorem reach_slope : Melody water r 997 (dpy a.reach) :=
  (a.rich hr).diff (cozy_water (by rarith [hr])) (price_ep 2)

theorem reach_second : Melody water r 996 (dpy (dpy a.reach)) :=
  (a.reach_slope hr).diff (cozy_water (by rarith [hr])) (price_ep 2)

omit hr in
private theorem step {u : TS K → K} {n}
    (h : Melody water a.ρ (n+1) u) (hx : x ∈ a.perch) :
    Morse.Step (fun q => a.gain*u (probe x q)) (fun q => a.gain*dpy u (probe x q)) :=
  let g : Melody water a.ρ n (dpy u) := h.diff (cozy_water a.live.le) (price_ep 2)
  let m := (a.probe_water le_rfl).comp (.pair (.const hx) .id)
  ⟨.mul (.const _) (h.star.comp m).lift,.mul (.const _) (g.star.comp m).lift,fun hq => by
    have e := (HasDifZ.const a.gain).mul
      ((h.quiet (m.maps hq)).hol.hasDifZ_comp (probe_slope x _))
    rw [zero_mul,zero_add] at e
    exact e⟩

omit hr in
theorem tuned (hx : x ∈ a.perch) : Morse.Tuned a.floorSlope a.w (a.string x) where
  pos := a.wp
  small := by karith [a.ws,a.small]
  base := by unfold floorSlope; karith [a.sp]
  low := (a.life.low.div (Price.ofNat 2) (by norm_num)).mono (by norm_num)
  rise := a.step (a.rich a.base) hx
  next := a.step (a.reach_slope a.base) hx
  core _ h := (a.test hx (Fog.of_le (by karith [h,a.ws,a.small]))).1 h
  away _ hq := (a.test hx hq).2
  depth _ e := by
    karith [a.depth hx Morse.zeroQ (Fog.of_le e.le),a.c_zero hx,a.c_end hx e]

theorem octave (k : r ≤ a.ρ) :
    Morse.Octave a.loft r a.floorSlope a.w a.string :=
  let m := a.probe_water k
  ⟨by rarith [hr],fun hx => a.tuned hx,
    .mul (.const a.fee) ((a.rich hr).star.comp m),
    .mul (.const a.fee) ((a.reach_slope hr).star.comp m),
    .mul (.const a.fee) ((a.reach_second hr).star.comp m)⟩

end

theorem bound_ep : Vitric.bounds true 4 (ep 2) := by
  have n : |(0:K)| < 4 := by rw [abs_zero]; karith
  refine ⟨n,fun _ => n,fun _ => ?_⟩
  simp only [ep,Pi.single_apply,Vitric.under,Bool.cond_true]
  split
  · rw [abs_one]; karith
  · exact n

section
variable [ArcTheory]

private theorem blend (hx : x ∈ a.perch) (hq : q ∈ Morse.Q) :
    Morse.Blend (a.trio f x) q := by
  have k := a.probe_flat hx hq
  have g := (((a.grad a.base).quiet (a.well k)).hol.hasDifZ_comp (probe_slope x q)).snd.fst
  have v (i) := abs_le.mp ((a.gradient k).2.1 i)
  have j := (a.hessian k bound_ep).2.1
  constructor
  · change -1 + _ ≤ _
    karith [(v 0).2,a.small]
  · change |q + _| ≤ _
    exact (abs_add_le ..).trans (by karith [Morse.absQ hq,
      show |(gradTS a.b.A (probe x q)).2.1 2| ≤ 1.51*a.s from (a.gradient k).2.1 2,a.small])
  · rw [show Morse.rate (a.trio f x).U q = _ from ((HasDifZ.const (-1)).add (g.apply 0)).difZ,zero_add]
    exact le_trans (j 0) (by karith)
  · rw [show Morse.rate (a.trio f x).V q = _ from (HasDifZ.id.add (g.apply 2)).difZ,
      add_sub_cancel_left]
    exact le_trans (j 2) (by karith)

theorem chime_song (h : a.Chime p f) :
    Morse.Song a.loft a.ρ p a.floorSlope a.w (a.trio f) :=
  let l : a.halfRate ≤ a.ρ := by unfold halfRate; rarith [a.live]
  let g := ((a.grad a.half_base).snd.fst.star.comp (a.probe_water l)).fringe
  ⟨a.octave a.half_base l,a.octave a.base le_rfl,(Light.id.snd.apply 1).const_mul a.fee,
    .add (.const Price.one.neg) (g.apply 0),
    (Morse.starQ.fringe.comp .right).add (g.apply 2),
    h.ok.congr (fun _ hz => (ite_eq_left hz.2).symm),fun hx hq => a.blend hx hq⟩

end

/-! ## Longitude tiles -/

def wheel (x : Place) (φ : K) : Place := (x.1,x.2 + vec3 φ 0 0)

theorem wheel_r (x φ) : (wheel x φ).2 1 = x.2 1 := add_zero _
theorem wheel_y (x φ) : (wheel x φ).2 2 = x.2 2 := add_zero _

theorem probe_wheel (x φ q) : probe (wheel x φ) q = probe x q + slide 0 φ :=
  Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)

theorem derivative_shift {B : Type} [AddCommGroup B] [SMul K B] [Prices B] [PriceGroup B]
    {g : TS K → B} {c} (h : ∀ z, g (z+c) = g z) (z v) :
    difZ g (z+c) v = difZ g z v :=
  difZ_congr_line (.of_forall fun _ => by rw [add_right_comm,h])

section

variable {φ : K} (hφ : Slides (2*K.pi) φ)
include hφ

theorem grad_lon (z) : gradTS a.b.A (z+slide 0 φ) = gradTS a.b.A z := by
  have g (z) : a.b.A (z+slide 0 φ) = a.b.A z := by
    rw [← Motion.act_shift,a.guard.act_a (.shift ⟨.zero,hφ⟩)]
    exact one_mul _
  simp only [gradTS,derivative_shift g]

theorem reach_lon (z) : a.reach (z+slide 0 φ) = a.reach z := by
  simp only [reach,reachFrom,a.grad_lon hφ]

theorem slope_lon (z) : dpy a.reach (z+slide 0 φ) = dpy a.reach z :=
  derivative_shift (a.reach_lon hφ) _ _

theorem trio_lon (h : a.Chime p f) (hx : x ∈ a.perch) :
    a.trio f (wheel x φ) = a.trio f x := by
  have g (z) : dpy (dpy a.reach) (z+slide 0 φ) = dpy (dpy a.reach) z :=
    derivative_shift (a.slope_lon hφ) _ _
  simp only [trio,string,probe_wheel,wheel_r,g,a.slope_lon hφ,a.grad_lon hφ,a.reach_lon hφ]
  congr 1
  funext q
  split
  · exact h.lon hx ‹_› hφ
  · rfl

end

/-! ## Globalization -/

abbrev gap := a.w^2/8

def mask (x : Place) :=
  guardBox 1 (-200) 200 (x.1-a.t₀) *
  (guardBox a.gap (-(1.9*a.s-a.gap)) (1.9*a.s-a.gap) (x.2 1-3) *
    guardBox a.gap (-(a.w^2-a.gap)) (a.w^2-a.gap) (x.2 2))

def flute (f : TS K → K) (x : Place) :=
  vec3 (a.trio f x).sound.1 0 (a.trio f x).sound.2

def fluting (f : TS K → K) (x : Place) := a.mask x • a.flute f x

def voices (f : TS K → K) (x : Place) := a.fluting f (a.t₀+a.mark x.1,x.2)

private def safeBox : Set Place := {x | disc a.ρ x ⊆ a.perch}

private theorem gap_pos : 0 < a.gap := div_pos (pow_pos a.wp _) (by karith)

private theorem low_gap : Low 0 a.gap :=
  ((a.longevity.pow 2).low.div (Price.ofNat 8) (by norm_num)).mono (by norm_num)

theorem mask_time (e : a.mask x ≠ 0) : |x.1-a.t₀| ≤ 200 :=
  box_abs one_pos (left_ne_zero_of_mul e)

private theorem mask_support (e : a.mask x ≠ 0) : x ∈ a.safeBox := by
  have g := right_ne_zero_of_mul e
  have m := box_abs a.gap_pos (left_ne_zero_of_mul g)
  have n := box_abs a.gap_pos (right_ne_zero_of_mul g)
  intro y hy
  have w := (mem_disc.mp hy).mono a.live.le
  have p : Price 0 (x.1-a.t₀) :=
    (Price.ofNat 200).of_abs_le ((a.mask_time e).trans (le_abs_self _))
  have small (i) : |y.2 i - x.2 i| < a.gap :=
    ((w.snd.apply i).abs_lt a.low_gap).trans_le (abs_of_pos a.gap_pos).le
  refine ⟨by rw [← sub_add_sub_cancel y.1 x.1]; exact w.fst.price.add p,
    by karith [abs_sub_le (y.2 1) (x.2 1) 3,m,small 1],?_⟩
  karith [abs_sub_abs_le_abs_sub (y.2 2) (x.2 2),n,small 2]

theorem mask_perch (e : a.mask x ≠ 0) : x ∈ a.perch :=
  a.mask_support e mem_disc_self

theorem mask_one (m : |x.1-a.t₀| ≤ 150) (n : |x.2 1-3| ≤ 1.51*a.s)
    (k : |x.2 2| ≤ a.w^2/2) : a.mask x = 1 := by
  rw [mask,box_abs_one one_pos (by karith [m]),box_abs_one a.gap_pos,
    box_abs_one a.gap_pos,one_mul,one_mul]
  · dsimp [gap]; karith [k,sq_nonneg a.w]
  · have e : a.w ≤ 1 := by karith [a.ws,a.small]
    dsimp [gap]; karith [n,e*a.wp,a.ws,a.sp]

theorem fluting_lon (h : a.Chime p f) {φ} (k : Slides (2*K.pi) φ) (x) :
    a.fluting f (wheel x φ) = a.fluting f x := by
  have e : a.mask (wheel x φ) = a.mask x := by
    rw [mask,wheel_y,wheel_r]; rfl
  rw [fluting,e,fluting]
  by_cases z : a.mask x = 0
  · rw [z,zero_smul,zero_smul]
  rw [flute,a.trio_lon k h (a.mask_perch z)]
  rfl

theorem fluting_time {t : K} {y : KV 3} (h : a.fluting f (a.t₀+t,y) ≠ 0) :
    |t| ≤ 200 := by
  have k : a.mask (a.t₀+t,y) ≠ 0 :=
    fun z => h (by rw [fluting,z,zero_smul])
  simpa only [add_sub_cancel_left] using a.mask_time k

private theorem seam {t u v} (h : a.Flag t u) (k : a.Flag t v) (l : u < v) (y : KV 3) :
    a.fluting f (a.t₀+u,y) = a.fluting f (a.t₀+v,y) := by
  have e := h.next k l
  refine Eq.trans (b:=0) (Classical.byContradiction fun w => ?_) (Eq.symm (Classical.byContradiction fun w => ?_))
  · karith [(abs_le.mp (a.fluting_time w)).1,(abs_le.mp k.safe).2,e,a.large]
  · karith [(abs_le.mp (a.fluting_time w)).2,(abs_le.mp h.safe).1,e,a.large]

theorem voices_eq {t} (h : a.Flag x.1 t) :
    a.voices f x = a.fluting f (a.t₀+t,x.2) := by
  rcases lt_trichotomy (a.mark x.1) t with l|l|l
  · exact a.seam (a.flag _) h l _
  · rw [voices,l]
  · exact (a.seam h (a.flag _) l _).symm

section
variable [ArcTheory] [ElemTheory]

private theorem mask_ok : Hem a.hall a.safeBox 0 a.mask :=
  let m : Light a.hall 0 (fun x : Place => x) := Light.id.mono a.live.le
  ⟨(((m.fst.sub (.const _)).guard (low_coin (x:=1) (by karith)) _ _).mul
    ((((m.snd.apply 1).sub (.const _)).guard a.low_gap _ _).mul
      ((m.snd.apply 2).guard a.low_gap _ _))).fringe,
    fun _ k => Classical.byContradiction fun z => k (a.mask_support z)⟩

variable [IntegrationTheory] [GenericTheory] [KSee] [KSeeGeometry]

theorem fluting_ok (h : a.Chime p f) :
    Fringe a.hall (p-a.halfRate) (a.fluting f) :=
  let l : (a.hall.cut a.safeBox).Map a.loft (fun x => x) :=
    ⟨.id,fun g => ⟨g.plot,fun _ ht => (g.maps ht).2 mem_disc_self⟩⟩
  let z := (a.chime_song h).sound
  let g : Fringe a.loft (p-a.halfRate) (a.flute f) :=
    Fringe.pi (three z.fst .zero z.snd)
  ((a.mask_ok.smul_cut (g.comp l) (Mesh.Sat.still fun _ _ _ hy => by
    unfold safeBox
    simp only [mem_ofPred,disc_eq hy])).toFringe).mono (zero_add _).ge

theorem solo (h : a.Chime p f) {s} (l : s ≤ p-a.halfRate) : a.Solo s (a.voices f) where
  ok :=
    let k : Light a.hall a.ρ (fun x : Place => x) := .id
    a.ensign k.fst (((a.fluting_ok h).mono l).comp
      ((((Light.const a.t₀).add (Light.id.comp .right)).pair
        (k.snd.comp .left)).map (mapsTo_univ ..)))
      (fun _ _ _ g => (a.voices_eq g).symm)
  shift m x := by
    rw [a.voices_eq (show a.Flag _ _ from (a.flag _).shift m.1)]
    exact a.fluting_lon h m.2 (a.t₀+_,x.2)
  short {x} g := ⟨_,(a.flag x.1).slide,by rw [sub_sub_cancel]; exact a.fluting_time g⟩

end

/-! ## Through the moving foot -/

variable {z : TS K}

def place (z : TS K) : Place := (z.1,z.2.1)
def py (z : TS K) : K := z.2.2 2

theorem py_bound (hz : a.Tide z) {c u : K} (l : 0 < c)
    (hc : c ≤ z.c) (g : 1 ≤ c*u) : |py z| ≤ u := by
  have k := mul_le_mul_of_nonneg_right hc z.I_nonneg
  rw [hz.deep.crown.c_mul,hz.p,neg_neg] at k
  exact z.py_le.trans (le_of_mul_le_mul_left (k.trans g) l)

theorem py_mem (hz : a.Tide z) (hc : 0.060 ≤ z.c) : py z ∈ Morse.Q :=
  Fog.of_le (a.py_bound hz (by karith) hc (by karith))

theorem probe_back (hz : a.Tide z) : probe (place (a.back z)) (py z) = a.back z :=
  Prod.ext rfl (Prod.ext rfl (funext (three hz.p.symm
    (congrArg (fun z => z.2.2 1) hz.foot) rfl)))

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory]

theorem reach_back (hz : a.Tide z) : (a.back z).2.1 1 = a.reach (a.back z) := by
  apply eq_sub_of_add_eq
  change (a.ξ (a.back z)).2.1 1 = 3
  rw [a.right hz.deep]
  exact (congrArg (fun z => z.2.1 1) hz.foot).symm

theorem back_r (hz : a.Tide z) : |(a.back z).2.1 1 - 3| ≤ 1.51*a.s := by
  rw [a.reach_back hz,reach,reachFrom,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact (a.gradient (a.back_flat hz.deep)).2.2 1

theorem c_back (hz : a.Tide z) : |z.c - (a.back z).c| ≤ 1e-10 := by
  have g := (a.deflect (a.back_flat hz.deep)).c
  rwa [a.right hz.deep] at g

omit [GenericTheory] in
private theorem receiver (hx : x ∈ a.perch) (hq : q ∈ Morse.Q) (hc : 0.0599 ≤ (probe x q).c)
    (h : (a.trio f x).level = (a.string x).D q) :
    (a.trio f x).receiver ≤ 0.9405 := by
  rw [Morse.Trio.receiver,h]
  change (a.string x).D q - (a.string x).D (a.string x).peak ≤ _
  have k := (a.tuned hx).peak
  karith [a.depth hx hq k,hc,(a.probe_flat hx k).crown.c_le]

open scoped Matrix

variable [ElemTheory]

private theorem interp (h : a.Chime p f) (hx : x ∈ a.perch) (hq : q ∈ Morse.Q)
    (hc : 0.0599 ≤ (probe x q).c) (l : x.2 1 = a.reach (probe x q)) :
    a.note (a.flute f) (probe x q) = f (probe x q) := by
  have e : (a.trio f x).level = (a.string x).D q := congrArg (a.gain*·) l
  have m := (a.chime_song h).play hx hq e (a.receiver hx hq hc e)
  rw [note,dotProduct,Fin.sum_univ_three]
  change _ + 0 * _ + _ = _
  rw [zero_mul,add_zero]
  exact m.trans (ite_eq_left hq)

theorem play (h : a.Chime p f) (hz : a.Tide z) (hc : 0.060 ≤ z.c)
    (t : a.elapsed z ∈ a.span) :
    a.played (a.voices f) z = f (a.back z) := by
  let x := place (a.back z)
  have e : a.t₀+a.elapsed z = x.1 := add_sub_cancel _ _
  have g : a.voices f x = a.fluting f x := by
    rw [a.voices_eq (e ▸ a.flag_span t),e]
  change a.voices f x ⬝ᵥ _ = _
  rw [g,fluting,smul_dotProduct,smul_eq_mul]
  change a.mask x * a.note (a.flute f) (a.back z) = _
  trans a.mask x * f (a.back z)
  · by_cases k : a.mask x = 0
    · rw [k,zero_mul,zero_mul]
    have m := a.interp h (a.mask_perch k) (a.py_mem hz hc)
    rw [show probe x (py z) = _ from a.probe_back hz] at m
    rw [m (by karith [hc,(abs_le.mp (a.c_back hz)).2]) (a.reach_back hz)]
  by_cases n : f (a.back z) = 0
  · rw [n,mul_zero]
  have b := h.small hz hc t n
  rw [show a.mask x = 1 from a.mask_one b.1 (a.back_r hz) b.2,one_mul]

end

variable {a}

theorem Cue.tide (h : a.Cue z) : a.Tide z := ⟨h.deep,h.foot,h.p⟩

theorem Tide.flow (h : a.Tide z) (t) : a.Tide (a.flow t z) :=
  ⟨a.stay h.deep t,by rw [flow_foot,h.foot],h.p⟩

theorem Cue.elapsed (h : a.Cue z) (t) : a.elapsed (a.flow t z) = t := by
  rw [Harps.elapsed,flow_add_time,h.time,add_sub_cancel_left]

variable (a)

abbrev watch := boxZ (-a.half) a.half

theorem watch_set : a.watch.set = a.span :=
  (boxZ_set_k ..).trans (uIcc_of_le (by dsimp [half]; karith [a.large]))

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem play_moment (h : a.Chime p f) (hz : a.Cue z) (hc : 0.060 ≤ z.c) :
    a.moment (a.played (a.voices f)) z = ∫ᶻ t, f (a.back (a.flow t z)) ∂a.watch :=
  integralZ_congr' fun t ht => a.play h (hz.tide.flow t)
    ((a.flow_c hz.deep.crown t).symm ▸ hc) ((hz.elapsed t).symm ▸ a.watch_set.subset ht)

theorem symphony_of [KSee] [KSeeGeometry] (g : ∀ {p R}, a.Silk p R →
    ∃ f, a.Chime (p-50*a.ρ) f ∧ ∀ z, a.Cue z → 0.060 ≤ z.c →
      ∫ᶻ t, f (a.back (a.flow t z)) ∂a.watch = a.moment R z) :
    a.Symphony :=
  fun h =>
    let ⟨_,k,l⟩ := g h
    ⟨_,a.solo k (by unfold halfRate; rarith [a.live]),
      fun z hz hc => (a.play_moment k hz hc).trans (l z hz hc)⟩

end Harps

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor
