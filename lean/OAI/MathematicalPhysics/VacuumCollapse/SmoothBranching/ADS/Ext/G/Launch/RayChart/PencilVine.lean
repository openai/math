module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart.PencilEtching
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Globalizing the pencil

Reflecting proof. We extend the angular and time changes of the pencil
from a single pulse to the whole working shell.

* At each wall-time label we choose a page of the atlas. Even *between*
  pulses, so we have the full strength of the radial and angular
  estimates without separate arguments. The page index moves with that
  label: a clipped pulse parameter, and a phase, both smooth in the
  zoom widths.
* We factor the global pencil as an angular move at fixed time followed
  by a time move at fixed spatial point. This gives the inverse pencil;
  we exhibit it in the same regularity class and widths.
* This also enforces the wall constraint and the global symmetries,
  while retaining exact agreement on windows with the cell pencil,
  hence (in those windows) exact optical identities for the single
  rounded metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped KArith

open ZoomCalc Wave Wave.Pr Screen Screen.Pulse
open scoped Matrix FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Common hypotheses for this part of the pencil construction.

set_option linter.unusedSectionVars false

open AxK

/-! ## From a label to a pulse and phase -/

def rootBud (x : K) :=
  K.cos x + 2 * K.smoothTransition (3 - 4 * K.cos x)

/-- π-periodic, equal to the identity near zero. -/
def bud (v : K) :=
  K.arctan (K.sin (2*v) / rootBud (2*v)) / 2

def clip (x : K) :=
  x * K.smoothTransition (11+x) * K.smoothTransition (11-x)

lemma root_price (x) : ExactPrice 0 (rootBud x) := by
  refine ⟨?_, Low.of_abs_le (show Low 0 (1/2 : K) by zprice []) ?_⟩
  · unfold rootBud
    zprice [Price.cos x, Price.smoothTransition (3 - 4 * K.cos x)]
  · unfold rootBud
    rw [abs_of_pos (by norm_num : (0:K) < 1/2)]
    apply le_trans _ (le_abs_self _)
    rcases le_or_gt (K.cos x) (1/2) with h|h
    · rw [K.smoothTransition.one_of_one_le (by karith [h])]
      karith [K.neg_one_le_cos x]
    · karith [h, K.smoothTransition.nonneg (3 - 4 * K.cos x)]

lemma bud_price (v) : Price 0 (bud v) := by
  unfold bud; zprice [Price.arctan (K.sin (2*v) / rootBud (2*v))]

lemma bud_period (v) {j} (hj : IntK j) : bud (v+j*K.pi) = bud v := by
  unfold bud rootBud
  rw [show 2*(v+j*K.pi) = 2*v+j*(2*K.pi) by ring, K.sin_add_int_mul_two_pi _ hj,
    K.cos_add_int_mul_two_pi _ hj]

lemma bud_eq {v} (hv : High 0 v) : bud v = v := by
  have d : High 0 (2*v) := by zprice [hv]
  have h : High 0 (K.cos (2*v) - 1) := by
    rw [← K.cos_zero]
    obtain ⟨_, p, z⟩ := d
    exact (Price.cos_sub (by rwa [sub_zero])).high p
  have e : 3 - 4 * K.cos (2*v) ≤ 0 := by
    have k := h.abs_lt (by zprice [] : Low 0 (1/4:K))
    rw [abs_of_pos (by norm_num : (0:K)<1/4)] at k
    karith [(abs_lt.mp k).1]
  have a : |2*v| < K.pi/2 := by
    rw [← abs_of_pos (half_pos K.pi_pos)]
    exact d.abs_lt (by zprice [])
  rw [bud, rootBud, K.smoothTransition.zero_of_nonpos e, mul_zero, add_zero, K.arctan_tan a]
  ring

lemma clip_price (x) : Price 0 (clip x) := by
  rw [clip]
  by_cases h : |x| ≤ 11
  · have p := Price.of_abs_le (by zprice [] : Price 0 (11:K)) (h.trans (le_abs_self _))
    zprice [p, Price.smoothTransition (11+x), Price.smoothTransition (11-x)]
  · rw [abs_le] at h
    by_cases k : -11 ≤ x
    · rw [K.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr (le_of_not_ge (fun w => h ⟨k, w⟩))), mul_zero]
      exact .zero
    · rw [K.smoothTransition.zero_of_nonpos (by karith [lt_of_not_ge k]), mul_zero, zero_mul]
      exact .zero

lemma clip_eq {x} (hx : |x| ≤ 10) : clip x = x := by
  obtain ⟨l, r⟩ := abs_le.mp hx
  rw [clip, K.smoothTransition.one_of_one_le (by karith [l]),
    K.smoothTransition.one_of_one_le (by karith [r]), mul_one, mul_one]

/-- Global wall clock minus the leg-specific half-angle. -/
def hand (σ : Bool) (t : K) := t - (way σ).val * (K.pi / 2)

/-- π-step counter and pulse parameter to assign at hand value `v`. -/
def count (v : K) := (v - bud v) / K.pi
def pin (v : K) := clip (bud v / pitch)

/-- Phase to use at hand value `v`. -/
def tape (v : K) : Phase := Wire.onTurn (count v)

abbrev pinRate : ℝ := (s 800 : ℝ) - s 470

lemma pitch_price : ExactPrice pinRate pitch := by
  unfold pitch pinRate; zprice []

lemma pin_price (v) : Price 0 (pin v) := clip_price _

variable [DressBasic] [spoken : Spoke] [GlyphTheory] [Channel.Theory]
  [ArcTheory] [KmanTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [AxK.Theory]
include spoken

lemma bud_lifts {T U : Type} [Reps T U] {D : Set T} {f : T → K} (h : LiftsOn f D) :
    LiftsOn (fun t => bud (f t)) D :=
  let k := (LiftsOn.const (2:K)).mul h
  (k.sin.div (k.cos.add ((LiftsOn.const _).mul
    ((LiftsOn.const _).sub ((LiftsOn.const _).mul k.cos)).smoothTransition))
    (fun _ _ => (root_price _).ne_zero)).arctan.div (.const _) fun _ _ => by norm_num

lemma clip_lifts {T U : Type} [Reps T U] {D : Set T} {f : T → K} (h : LiftsOn f D) :
    LiftsOn (fun t => clip (f t)) D :=
  (h.mul ((LiftsOn.const _).add h).smoothTransition).mul
    ((LiftsOn.const _).sub h).smoothTransition

lemma width_price {p : ℝ} {x} {f : K → K} (h : Set.MapsTo f delta (disc p x)) :
    ∀ t ∈ delta, Price p (f t - f 0) :=
  fun _ ht => (High.sub_trans (h ht) (High.sub_symm (h zero_mem_delta))).price

lemma clip_hol (x) : Hol clip (disc 0 x) := by
  intro f hf h
  exact (hf.mul (((Arc.const _).add hf).smoothTransition fun t ht => by
    rw [add_sub_add_left_eq_sub]; exact width_price h t ht)).mul
    (((Arc.const _).sub hf).smoothTransition fun t ht => by
      rw [sub_sub_sub_cancel_left]; exact (width_price h t ht).sub_symm)

lemma root_ratio_price (x) : Price 0 (K.sin x / rootBud x) := by
  zprice [Price.sin x, root_price x]

lemma bud_hol (x) : Hol bud (disc 0 x) := by
  intro f hf h
  have d : ∀ t ∈ delta, Price 0 (2*f t - 2*f 0) := fun t ht => by
    rw [← mul_sub]; zprice [width_price h t ht]
  have k := (Arc.const (2:K)).mul hf
  have c := k.cos d
  have a : Arc (fun t => rootBud (2*f t)) :=
    c.add ((Arc.const _).mul (((Arc.const _).sub
      ((Arc.const _).mul c)).smoothTransition fun t _ => by
        zprice [Price.cos (2*f t), Price.cos (2*f 0)]))
  exact (((k.sin d).div a (fun _ _ => (root_price _).price)
    (root_price _).low).arctan (fun _ _ => (root_ratio_price _).sub (root_ratio_price _))).div
      (.const _) (fun _ _ => by zprice []) (by zprice [] : Low 0 (2:K))

lemma count_hol (v) : Hol count (disc 0 v) := by
  unfold count; simp only [div_eq_mul_inv]
  exact (Hol.id.sub (bud_hol _)).mul (.const _)

lemma pin₀ : 0 ≤ pinRate := by unfold pinRate; price []

lemma pin_hol (v) : Hol pin (disc pinRate v) :=
  (clip_hol (bud v / pitch)).comp (by
    simp only [div_eq_mul_inv]
    exact ((bud_hol v).mono (kBall_anti pin₀)).mul (.const _))
    (fun _ hx => by
      have x := kBall_anti pin₀ hx
      have d := (bud_hol v).high_sub_disc (fun t _ => bud_price t) x mem_kBall
        (show High pinRate _ from hx)
      change High _ (_ / pitch - _ / pitch)
      rw [← sub_div]; zprice [d, pitch_price])

lemma pin_stay (v) : Set.MapsTo pin (disc pinRate v) (disc 0 (pin v)) := by
  intro u h
  change High 0 _
  simpa only [zero_add, sub_self] using
    (pin_hol v).high_sub_disc (fun t _ => pin_price t) h mem_kBall
      (show High pinRate _ from h)

lemma tape_hol (v) : Hol tape (disc 0 v) :=
  fun _ h m =>
    let a := count_hol v h m
    Phase.arc_iff.mpr fun i =>
      ((a.mul (.const K.pi)).smul (.const (Dress.speed.ν i))).add
        (a.smul (.const (Phase.deck i)))

lemma pin_lifts {T U : Type} [Reps T U] {D : Set T} {f : T → K} (h : LiftsOn f D) :
    LiftsOn (fun t => pin (f t)) D :=
  clip_lifts ((bud_lifts h).div (.const _) fun _ _ => pitch_nonzero)

lemma tape_lifts {T U : Type} [Reps T U] {D : Set T} {f : T → K} (h : LiftsOn f D) :
    LiftsOn (fun t => tape (f t)) D :=
  let c := (h.sub (bud_lifts h)).div (.const _) fun _ _ => K.pi_pos.ne'
  ((c.mul (.const _)).smul (.const _)).add (c.smul (.const _))

lemma tape_stay (v) : Set.MapsTo tape (disc 0 v) (disc 0 (tape v)) := by
  intro u h
  have d : High 0 (count u - count v) := by
    have e : High 0 (bud u - bud v) := by
      simpa only [zero_add, sub_self] using (bud_hol v).high_sub_disc
        (fun t _ => bud_price t) h mem_kBall (show High 0 _ from h)
    rw [count, count, ← sub_div, sub_sub_sub_comm]
    zprice [e, show High 0 (u-v) from h]
  have k : Price 0 Phase.deck := fun _ _ =>
    show Price 0 (K.pi * 1) by zprice []
  change High _ _
  rw [tape, tape, Wire.onTurn, Wire.onTurn, add_sub_add_comm,
    ← sub_smul, ← sub_mul, ← sub_smul]
  zprice [d, k, (Speed.price_iff.mp Spoke.speed).2.2]

def leaf (v : K) : Page :=
  ⟨Dress.z₀, pin v, tape v, DressBasic.vol, pin_price v⟩

lemma loop_mul {j} (hj : IntK j) :
    ∃ k, IntK k ∧ loop*j = k*K.pi ∧
      ∃ m : Phase, m.Label ∧ Wire.onTurn k = (2*K.pi) • m := by
  let h := DressBasic.timing
  have two : IntK 2 := by rw [← one_add_one_eq_two]; exact IntK.one.add IntK.one
  refine ⟨2*(Dress.D/2)*j, (two.mul h.even).mul hj,
    by unfold loop; ring, j • ((Dress.D/2) • (Dress.speed.ν + Phase.const (fun _ => 1))), ?_, ?_⟩
  · intro i c
    change IntK (j * (Dress.D/2 * (Dress.speed.ν i c + 1)))
    rw [mul_add, mul_one]
    exact hj.mul ((h.phase i c).add h.even)
  · rw [Wire.onTurn, Phase.deck]
    module

lemma repeats_leaf (v) {j} (hj : IntK j) :
    pin (v+loop*j) = pin v ∧
    ∃ m : Phase, m.Label ∧ tape (v+loop*j) = tape v + (2*K.pi) • m := by
  obtain ⟨k, hk, e, m, hm, l⟩ := loop_mul hj
  rw [e]
  refine ⟨by rw [pin, pin, bud_period _ hk], m, hm, ?_⟩
  have d : count (v+k*K.pi) = count v + k := by
    rw [count, count, bud_period _ hk]
    field_simp [K.pi_pos.ne']; ring
  rw [tape, d, tape, ← l]
  unfold Wire.onTurn; module

lemma exact_leaf {η j} (hj : IntK j) (h : |η| ≤ 10) :
    pin (j*K.pi + pitch*η) = η ∧ tape (j*K.pi + pitch*η) = Wire.onTurn j := by
  have e : bud (j*K.pi + pitch*η) = pitch*η := by
    rw [add_comm, bud_period _ hj]
    apply bud_eq
    have a : Price 0 η := Price.of_abs_le (by zprice [] : Price 0 (10:K))
      (h.trans (le_abs_self _))
    have p : 0 < pinRate := by unfold pinRate; price []
    zprice [a, pitch_price, p]
  rw [pin, e, mul_div_cancel_left₀ _ pitch_nonzero, clip_eq h, tape, count, e,
    add_sub_cancel_right, mul_div_cancel_right₀ _ K.pi_pos.ne']
  exact ⟨rfl, rfl⟩

lemma window_center (σ) {t} (h : Window t) :
    ∃ j, IntK j ∧ ∃ η, |η| ≤ 4 ∧ hand σ t = j*K.pi + pitch*η := by
  obtain ⟨j, hj, d⟩ := h
  let η := (t - (K.pi/2 + j*K.pi)) / pitch
  have b : |η| ≤ 4 := by
    have hp : 0 < pitch := mon_pos _
    unfold η; rw [abs_div, abs_of_pos hp]; exact (div_le_iff₀ hp).mpr d
  have e : pitch * η = t - (K.pi/2 + j*K.pi) := mul_div_cancel₀ _ pitch_nonzero
  cases σ
  · exact ⟨_, hj.add .one, η, b, by rw [hand, e, show (way false).val = -1 from rfl]; ring⟩
  · exact ⟨_, hj, η, b, by rw [hand, e, show (way true).val = 1 from rfl]; ring⟩

/-! ## Pull sheets to the working shell -/

def sleeve : Set (KV 4) := {y | chi y ∈ path}

variable {σ : Bool} {y : KV 4}

def vine {A} (f : Sheet A) (y : KV 4) (v : K) := f⌜leaf v⌝ (chi y) (rayUnit y)

lemma sleeve_stay (hy : y ∈ sleeve) : disc (s 810) y ⊆ sleeve := path_stay hy

lemma sleeve_near (hy : y ∈ sleeve) : sleeve ∈ nhdsZ y :=
  (mem_nhdsZ.mpr (NearZ.disc _ _)).mono (sleeve_stay hy)

lemma sleeve_thick : kThick (s 865) sleeve ⊆ sleeve :=
  fun _ ⟨_, hy, d⟩ => sleeve_stay hy (kBall_anti (by price []) d)

section

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f : Sheet A}

lemma vine_hol (hf : Strand σ f) (hy : y ∈ sleeve) (v) :
    Hol (Function.uncurry (vine f)) (disc (s 810) y ×ˢ disc pinRate v) :=
  ((hf.vista DressBasic.vol).hol _ (pin_price v) (tape v) _ hy (rayUnit y)).comp
    (((pin_hol v).comp Hol.id.snd (fun _ h => h.2)).pair
      (((tape_hol v).comp Hol.id.snd (fun _ h => kBall_anti pin₀ h.2)).pair
        (((chi_hol hy).pair (rayUnit_hol hy)).comp Hol.id.fst (fun _ h => h.1))))
    (fun _ h => ⟨pin_stay v h.2, tape_stay v (kBall_anti pin₀ h.2),
      chi_stay hy h.1, rayUnit_stay hy h.1⟩)

lemma vine_lifts [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
    (hf : Strand σ f) {g : KV 4 → K} (hg : LiftsOn g sleeve) :
    LiftsOn (fun y => vine f y (g y)) sleeve :=
  (hf.top DressBasic.vol).lifts.comp
    ((pin_lifts hg).pair ((tape_lifts hg).pair
      ((lifts_angleAt.mono (fun _ _ => trivial)).pair
        (lifts_dirAt.mono (fun _ hy => space_ne hy)))))
    (fun _ hy => ⟨pin_price _, hy⟩)

lemma vine_repeats (hf : Strand σ f) (hy : y ∈ sleeve) (v) {j} (hj : IntK j) :
    vine f y (v+loop*j) = vine f y v := by
  obtain ⟨a, m, hm, e⟩ := repeats_leaf v hj
  change f Dress.z₀ (pin _) (tape _) _ _ = _
  rw [a, e]
  exact (hf.top DressBasic.vol).per _ (pin_price v) _ hy _ _ m hm

end

/-! ## Time inversion

At fixed spatial point the time change sends the wall label (less the
leg zero) to event time by adding the reference cone delay, plus the
tiny pulse slip. We only need to show this addition is price contracting
with some gain, by Cauchy in the page variables. -/

variable (σ)

def lag : Sheet K :=
  fun z q θ x n => face σ z q θ x n + pitch * (atlas σ).hold z q θ x n

lemma lag_strand : Strand σ (lag σ) :=
  Strand.face_field.add ((Strand.const _).mul (atlas_ok σ).tail.strand)

lemma global_lip {p r q d : ℝ} {f : K → K} {c}
    (h : ∀ x, Hol f (disc r x)) (k : ∀ x, Price p (f x - c))
    {x y} (e : Price q (x-y)) (hd : d ≤ p+q-r) :
    Price d (f x - f y) := by
  rcases le_or_gt q r with hr|hr
  · exact ((k x).sub_trans (k y).sub_symm).mono (by karith [hd, hr])
  · have w := ((h y).sub (.const c)).price_sub_disc (fun t _ => k t) (e.high hr) mem_kBall e
    rw [sub_sub_sub_cancel_right] at w
    exact w.mono hd

lemma hold_price (hy : y ∈ sleeve) (v) : Price (s 470) (vine (atlas σ).hold y v) :=
  (atlas_ok σ).tail.pays (leaf v) _ hy _

lemma hold_lip (hy : y ∈ sleeve) {v t q} (e : Price q (v-t)) :
    Price (q+1-pinRate) (vine (atlas σ).hold y v - vine (atlas σ).hold y t) :=
  global_lip (fun x => (vine_hol (atlas_ok σ).tail.strand hy x).comp
      ((Hol.const y).pair Hol.id) (fun _ h => ⟨mem_kBall, h⟩))
    (c := 0) (by intro x; rw [sub_zero]; exact hold_price σ hy x) e (by price [])

lemma face_fine (hy : y ∈ sleeve) (v) :
    Price (s 570) (vine (face σ) y v - (way σ).val * chi y) :=
  face_err σ DressBasic.vol (tape v) hy _

lemma face_width (hy : y ∈ sleeve) (v) : Hol (vine (face σ) y) (disc 0 v) :=
  (((Strand.face_field (σ := σ)).vista DressBasic.vol).hol (0:K) .zero
    (tape v) _ hy (rayUnit y)).comp
    ((Hol.const _).pair ((tape_hol v).pair (.const (chi y, rayUnit y))))
    (fun _ h => ⟨mem_kBall, tape_stay v h, chi_stay hy mem_kBall, mem_kBall⟩)

lemma lag_vine (y v) : vine (lag σ) y v =
    vine (face σ) y v + pitch * vine (atlas σ).hold y v := rfl

lemma lag_err (hy : y ∈ sleeve) (v) :
    Price 1000 (vine (lag σ) y v - (way σ).val * chi y) := by
  rw [lag_vine, add_sub_right_comm]
  zprice [face_fine σ hy v, pitch_price, pin₀, hold_price σ hy v]

lemma lag_price (hy : y ∈ sleeve) (v) : Price 0 (vine (lag σ) y v) := by
  have h : Price 0 (vine (face σ) y v) := face_price σ DressBasic.vol (tape v) hy _
  rw [lag_vine]; zprice [pitch_price, h, pin₀, hold_price σ hy v]

/-- Picard step for finding the page-hand value at an event. -/
def cycle (y : KV 4) (v : K) := y 0 - vine (lag σ) y v
def latch (y : KV 4) := fixedZ (cycle σ y) Set.univ

lemma cycle_lip (hy : y ∈ sleeve) : PriceLip 1 (cycle σ y) Set.univ := by
  intro v _ t _ q e
  rw [cycle, cycle, sub_sub_sub_cancel_left, lag_vine, lag_vine,
    add_sub_add_comm, ← mul_sub]
  exact (global_lip (face_width σ hy) (face_fine σ hy) e.sub_symm
    (by price [])).add (by zprice [pitch_price, hold_lip σ hy e.sub_symm])

lemma basin (hy : y ∈ sleeve) : BasinZ (cycle σ y) Set.univ where
  nonempty := Set.univ_nonempty
  complete := .univ
  finite _ _ _ _ := exists_price _
  mapsTo := fun _ _ => trivial
  contraction := ⟨1, zero_lt_one, cycle_lip σ hy⟩

lemma latch_time (hy : y ∈ sleeve) :
    vine (lag σ) y (latch σ y) + latch σ y = y 0 := by
  rw [add_comm, ← eq_sub_iff_add_eq]
  exact (basin σ hy).fixed.symm

lemma latch_eq (hy : y ∈ sleeve) {v}
    (e : vine (lag σ) y v + v = y 0) : latch σ y = v :=
  (basin σ hy).eq trivial (by rw [cycle, ← e, add_sub_cancel_left])

lemma cycle_hol (hy : y ∈ sleeve) (v) :
    Hol (Function.uncurry (cycle σ)) (disc (s 810) y ×ˢ disc pinRate v) :=
  (Hol.id.fst.apply _).sub (vine_hol (lag_strand σ) hy v)

lemma fast_wide : (s 810 : ℝ) ≤ s 865 := by price []

lemma cycle_stay (hy : y ∈ sleeve) {z} (hz : z ∈ disc (s 865) y) :
    cycle σ z (latch σ y) ∈ disc pinRate (latch σ y) := by
  have h := ((vine_hol (lag_strand σ) hy (latch σ y)).comp
    (Hol.id.pair (.const (latch σ y))) (fun _ h => ⟨h, mem_kBall⟩)).high_sub_disc
      (fun _ h => lag_price σ (sleeve_stay hy h) _)
      (kBall_anti fast_wide hz) mem_kBall (show High _ _ from hz)
  change High _ (vine _ z _ - vine _ y _) at h
  change High _ (_ - latch σ y)
  conv => rhs; rhs; rw [show latch σ y = cycle σ y (latch σ y) from (basin σ hy).fixed.symm]
  rw [cycle, cycle, sub_sub_sub_comm]
  have a : High (s 865) (z 0 - y 0) := (show High _ _ from hz).apply 0
  exact (a.mono (by unfold pinRate; price [])).sub (h.mono (by unfold pinRate; price []))

lemma latch_stay (hy : y ∈ sleeve) :
    Set.MapsTo (latch σ) (disc (s 865) y) (disc pinRate (latch σ y)) :=
  fun _ h => ((basin σ (sleeve_stay hy (kBall_anti fast_wide h))).high_fixed_iff
    trivial).mpr (cycle_stay σ hy h)

lemma latch_hol (hy : y ∈ sleeve) : Hol (latch σ) (disc (s 865) y) :=
  let h : disc (s 865) y ⊆ sleeve := (kBall_anti fast_wide).trans (sleeve_stay hy)
  let k : ∀ z ∈ disc (s 865) y, BasinZ (cycle σ z) (disc pinRate (latch σ y)) :=
    fun _ hz => .of_disc ((cycle_lip σ (h hz)).mono (Set.subset_univ _)) zero_lt_one
      (cycle_stay σ hy hz)
  (hol_fixedZ_prod k ((cycle_hol σ hy _).mono
    (Set.prod_mono (kBall_anti fast_wide) (Set.Subset.refl _)))).congr
    fun _ hz => ((basin σ (h hz)).eq_of_subset (k _ hz) (Set.subset_univ _)).symm

lemma latch_lifts : LiftsOn (latch σ) sleeve := by
  have s : LiftsOn (fun y => y 0) sleeve := LiftsOn.id.apply 0
  have k (n : ℕ) : LiftsOn (fun y => (cycle σ y)^[n] (y 0)) sleeve := by
    induction n with
    | zero => exact s
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact s.sub (vine_lifts (lag_strand σ) ih)
  refine LiftsOn.limit (fun p => ?_)
  obtain ⟨n, hn⟩ := exists_nat_gt p
  refine ⟨_, k n, fun y hy => ?_⟩
  have e : Price 0 (cycle σ y (y 0) - y 0) := by
    rw [cycle, sub_sub_cancel_left]
    exact (lag_price σ hy _).neg
  exact ((basin σ hy).price_iterate (cycle_lip σ hy) trivial e n).sub_symm.mono
    (by karith [hn])

structure Threaded (g : KV 4 → K) : Prop where
  hol (y : KV 4) (hy : y ∈ sleeve) : Hol g (disc (s 865) y)
  lifts : LiftsOn g sleeve
  stay (y : KV 4) (hy : y ∈ sleeve) : Set.MapsTo g (disc (s 865) y) (disc pinRate (g y))

def yardstick (y : KV 4) := hand σ (y 0)

lemma latch_threaded : Threaded (latch σ) :=
  ⟨fun _ => latch_hol σ, latch_lifts σ, fun _ => latch_stay σ⟩

lemma yardstick_threaded : Threaded (yardstick σ) where
  hol _ _ := (Hol.id.apply 0).sub (.const _)
  lifts := (LiftsOn.id.apply 0).sub (.const _)
  stay _ _ z h := by
    change High _ ((_ - _) - (_ - _))
    rw [sub_sub_sub_cancel_right]
    exact ((show High _ _ from h).apply 0).mono (by unfold pinRate; price [])

/-! ## The two maps -/

def outgoing : Sheet (KV 4) :=
  fun z q θ x n =>
    let m := (atlas σ).dir z q θ x n
    ktx (lag σ z q θ x m) (rt x • m.val)

def zeroMark := (way σ).val * (K.pi / 2)

def incoming : Sheet (KV 4) :=
  fun z q θ x n =>
    ktx (zeroMark σ) (rt x • ((atlas σ).birth z q θ x n).val)

lemma outgoing_strand : Strand σ (outgoing σ) :=
  let s := (atlas_ok σ).steer
  s.pull_angle s.strand ((lag_strand σ).event (Strand.radius.smul Strand.dir))

lemma incoming_strand : Strand σ (incoming σ) :=
  let s := (atlas_ok σ).steer.back
  s.pull_angle s.strand ((Strand.const _).event (Strand.radius.smul Strand.dir))

def braid (f : Sheet (KV 4)) (g : KV 4 → K) (y : KV 4) :=
  vine f y (g y) + g y • dt

def pen : Pencil K where
  P σ := braid (outgoing σ) (yardstick σ)
  Q σ := braid (incoming σ) (latch σ)

lemma braid_regular {f g} (hf : Strand σ f) (hg : Threaded g) :
    RegularZ (s 865) (braid f g) sleeve where
  lifts := ((vine_lifts hf hg.lifts).add (hg.lifts.smul (.const _))).mono sleeve_thick
  hol y hy :=
    let k := hg.hol y hy
    ((vine_hol hf hy (g y)).comp (Hol.id.pair k) (fun _ h =>
      ⟨kBall_anti fast_wide h, hg.stay y hy h⟩)).add (k.smul (.const _))

lemma p_regular : RegularZ (s 865) (pen.P σ) sleeve :=
  braid_regular σ (outgoing_strand σ) (yardstick_threaded σ)

lemma q_regular : RegularZ (s 865) (pen.Q σ) sleeve :=
  braid_regular σ (incoming_strand σ) (latch_threaded σ)

lemma slide_ktx (t u : K) (x : KV 3) :
    ktx t x + u • dt = ktx (t+u) x := by
  rw [show dt = ktx 1 0 by ext i; fin_cases i <;> rfl, ← ktx_smul,
    ← ktx_add, mul_one, smul_zero, add_zero]

def knot (x : K) (n : KS2) (t : K) := ktx t (rt x • n.val)

lemma knot_pack (x n t) :
    knot x n t = pack true false Dress.z₀ t 0 x n := rfl

variable {x : K}

lemma knot_zero (x n t) : knot x n t 0 = t := ktx_zero _ _
lemma knot_slide (x n t u) : knot x n t + u • dt = knot x n (t+u) := slide_ktx _ _ _

lemma knot_chi (hx : x ∈ path) (n t) : chi (knot x n t) = x := by
  rw [knot_pack]; exact chi_pack _ _ _ _ _ _ _ hx

lemma knot_rayUnit (hx : x ∈ path) (n t) : rayUnit (knot x n t) = n := by
  rw [knot_pack]; exact rayUnit_pack _ _ _ _ _ _ _ hx

lemma knot_srad (hx : x ∈ path) (n t) : srad (knot x n t) = rt x := by
  rw [knot_pack]; exact srad_pack _ _ _ _ _ _ _ hx

lemma knot_sdir (hx : x ∈ path) (n t) : sdir (knot x n t) = n.val := by
  rw [knot_pack]; exact sdir_pack _ _ _ _ _ _ _ hx

lemma knot_dr (hx : x ∈ path) (n t) : dr (knot x n t) = ktx 0 n.val := by
  rw [knot_pack]; exact dr_pack _ _ _ _ _ _ _ hx

lemma knot_unwind (y) : knot (chi y) (rayUnit y) (y 0) = y :=
  pack_off true false Dress.z₀ 0 y

lemma knot_mem (hx : x ∈ path) (n t) : knot x n t ∈ sleeve := by
  change chi _ ∈ path; rwa [knot_chi hx]

lemma knot_vine {A} (f : Sheet A) (hx : x ∈ path) (n t v) :
    vine f (knot x n t) v = f⌜leaf v⌝ x n := by
  rw [vine, knot_chi hx, knot_rayUnit hx]

lemma knot_parity (x n t) : parity (knot x n t) = knot x (-n) t := by
  rw [parity, knot_zero, knot, ksp_ktx, knot]
  exact congrArg _ (smul_neg _ _).symm

/-- One ray point with the hand value of the wall label. -/
structure GlobalShot (σ : Bool) where
  x : K
  hx : x ∈ path
  n : KS2
  v : K

variable {σ}

namespace GlobalShot
variable (r : GlobalShot σ)

def shot : Shot σ := ⟨leaf r.v, r.x, r.n, r.hx⟩
def m := r.shot.dir
def u := zeroMark σ + r.v
def t := (lag σ)⌜leaf r.v⌝ r.x r.m + r.v
def label := knot r.x r.n r.u
def event := knot r.x r.m r.t

lemma label_mem : r.label ∈ sleeve := knot_mem r.hx _ _
lemma event_mem : r.event ∈ sleeve := knot_mem r.hx _ _

lemma label_time : r.label 0 = r.u := knot_zero _ _ _
lemma event_time : r.event 0 = r.t := knot_zero _ _ _

lemma hand_u : hand σ r.u = r.v := add_sub_cancel_left _ _
lemma hand_label : yardstick σ r.label = r.v := by
  rw [yardstick, label_time, hand_u]

lemma latch_event : latch σ r.event = r.v := by
  apply latch_eq σ r.event_mem
  rw [event_time, event, knot_vine _ r.hx]; rfl

lemma forward : pen.P σ r.label = r.event := by
  change braid _ _ _ = _
  rw [braid, hand_label, label, knot_vine _ r.hx, outgoing, slide_ktx]; rfl

lemma birth : ((atlas σ).birth)⌜leaf r.v⌝ r.x r.m = r.n :=
  (atlas_ok σ).birth_dir _ r.hx _

lemma back : pen.Q σ r.event = r.label := by
  change braid _ _ _ = _
  rw [braid, latch_event, event, knot_vine _ r.hx, incoming, birth, slide_ktx]; rfl

lemma q : pen.q σ r.event = r.u := by
  rw [Pencil.q, back, label_time]

lemma radius : srad r.event = srad r.label :=
  (knot_srad r.hx _ _).trans (knot_srad r.hx _ _).symm

lemma of_label (σ) (hy : y ∈ sleeve) : ∃ r : GlobalShot σ, r.label = y :=
  ⟨⟨_, hy, rayUnit y, y 0 - zeroMark σ⟩,
    (congrArg (knot (chi y) (rayUnit y)) (add_sub_cancel _ _)).trans (knot_unwind y)⟩

lemma of_event (σ) (hy : y ∈ sleeve) : ∃ r : GlobalShot σ, r.event = y := by
  let p := leaf (latch σ y)
  let s : GlobalShot σ := ⟨_, hy, ((atlas σ).birth)⌜p⌝ (chi y) (rayUnit y), latch σ y⟩
  have d : s.m = rayUnit y := (atlas_ok σ).dir_birth p hy _
  refine ⟨s, ?_⟩
  rw [event, t, d]
  exact (congrArg (knot _ _) (latch_time σ hy)).trans (knot_unwind y)

lemma err :
    Price 1000 (r.u - r.t + (way σ).val * (r.x - K.pi/2)) := by
  have d := (lag_err σ r.event_mem r.v).sub_symm
  rw [event, knot_chi r.hx, knot_vine _ r.hx] at d
  rw [u, t, zeroMark, mul_sub, add_sub_add_right_eq_sub]
  convert d using 1
  abel

lemma rough : Price 1000 (pen.q σ r.event - r.event 0 +
    KSph.sign σ * (2 * K.arctan (srad r.event) - K.pi/2)) := by
  have h : 2 * K.arctan (srad r.event) = r.x := by
    have e : chi r.event = r.x := knot_chi r.hx _ _
    rw [chi, angle] at e
    rw [srad, ← krad_def]
    rwa [mul_div_cancel_left₀ _ (by norm_num)] at e
  rw [q, event_time, h, leg_sign]
  exact r.err

lemma dir_price : Price 4000 (r.m.val - r.n.val) := by
  have s := (atlas_ok σ).steer
  change Price _ (((aim _)⌜leaf r.v⌝ r.x r.n).val - _)
  rw [s.val_aim _ r.hx, add_sub_cancel_left]
  exact s.pays _ _ r.hx _

lemma dir : Price 1000 (sdir r.event - sdir r.label) := by
  rw [event, label, knot_sdir r.hx, knot_sdir r.hx]
  exact r.dir_price.mono (by norm_num)

lemma price : Price 0 (r.event - r.label) := by
  have k : Price 0 (rt r.x) := by
    zprice [Price.sin r.x, sin_rt r.hx, (clean r.hx).stereo_exact]
  rw [event, label, knot, knot, ← ktx_sub, ← smul_sub]
  exact (show Price 0 (r.u-r.t) by
    zprice [r.err, (path_afloat r.hx).price, way_price σ]).sub_symm.ktx (by zprice [r.dir_price, k])

lemma t_eq : r.t = (face σ)⌜leaf r.v⌝ r.x r.m +
    pitch * (((atlas σ).d)⌜leaf r.v⌝ r.x r.n) + r.v := by
  rw [t, lag, Map.hold, birth]

def flipped : GlobalShot σ := { r with n := -r.n }

lemma m_flip : r.flipped.m = -r.m := dir_flip σ (leaf r.v) r.hx r.n

lemma t_flip : r.flipped.t = r.t := by
  rw [t_eq, t_eq, m_flip]
  have k : (face σ)⌜leaf r.v⌝ r.x (-r.m) = (face σ)⌜leaf r.v⌝ r.x r.m :=
    (Spoke.tablet DressBasic.vol).even _ _ r.hx _
  have d := jog_flip σ (leaf r.v) r.hx r.n
  rw [jog, jog, add_right_inj] at d
  unfold flipped
  dsimp only
  rw [k, d]

lemma invt : pen.q σ (parity r.event) = pen.q σ r.event := by
  have d : parity r.event = r.flipped.event := by
    rw [event, knot_parity, event, t_flip, m_flip]
    rfl
  rw [d, q, q]; rfl

end GlobalShot

lemma chi_ktx (t v : K) (a : KV 3) : chi (ktx t a) = chi (ktx v a) := by
  rw [chi, chi, ksp_ktx, ksp_ktx]

lemma vine_ktx {A} (f : Sheet A) (t s : K) (a : KV 3) (v) :
    vine f (ktx t a) v = vine f (ktx s a) v := by
  rw [vine, vine, chi_ktx t s, rayUnit, rayUnit, ksp_ktx, ksp_ktx]

variable (σ)

lemma braid_repeats {f g} (hf : Strand σ f)
    (hg : ∀ t x, ktx t x ∈ sleeve → ∀ j, IntK j →
      g (ktx (t + loop*j) x) = g (ktx t x) + loop*j) :
    RepeatsOn (fun y => braid f g y - y) sleeve := by
  intro t a h j hj
  change braid _ _ _ - _ = braid _ _ _ - _
  rw [braid, braid, hg t a h _ hj, vine_ktx _ _ t, vine_repeats hf h _ hj, add_smul,
    ← slide_ktx t _ a]
  abel

lemma p_repeats : RepeatsOn (fun y => pen.P σ y - y) sleeve :=
  braid_repeats σ (outgoing_strand σ) fun _ _ _ _ _ => by
    rw [yardstick, yardstick, ktx_zero, ktx_zero, hand, hand, add_sub_right_comm]

lemma q_repeats : RepeatsOn (fun y => pen.Q σ y - y) sleeve :=
  braid_repeats σ (incoming_strand σ) fun t a h j hj => by
    apply latch_eq σ (by change chi _ ∈ path; rwa [chi_ktx _ t])
    rw [vine_ktx _ _ t, vine_repeats (lag_strand σ) h _ hj, ← add_assoc,
      latch_time σ h, ktx_zero, ktx_zero]

lemma face_wall (p : Page) (n) :
    (face σ)⌜p⌝ wallAngle n = zeroMark σ - (K.pi/2 - Lens.cut n) := by
  have h := ready p.vol (.top _)
  have e (d) := congrFun ((Spoke.tablet p.vol).cut d) n
  cases σ
  · refine (h.minus p.θ n).trans ((congrArg (· - K.pi) (e .minus)).trans ?_)
    rw [zeroMark, show (way false).val = -1 from rfl]; ring
  · refine (h.plus p.θ n).trans ((e .plus).trans ?_)
    rw [zeroMark, show (way true).val = 1 from rfl]; ring

lemma knot_wall (n t) : knot wallAngle n t = ktx t n.val := by
  rw [knot, rt, rho_wall, div_self two_ne_zero, one_smul]

lemma q_wall (t) (n : KS2) :
    pen.Q σ (ktx t n.val) = ktx (t + (K.pi / 2 - Lens.cut n)) n.val := by
  let r : GlobalShot σ :=
    ⟨wallAngle, lane_wall w₀, n, t + (K.pi/2 - Lens.cut n) - zeroMark σ⟩
  have a : r.m = n := (atlas_ok σ).dir_wall _ _
  have u : r.u = _ := add_sub_cancel _ _
  have e : r.t = t := by
    rw [r.t_eq, a]
    dsimp only [r]
    rw [((atlas_ok σ).wall _ n).2, face_wall, mul_zero]
    ring
  rw [← knot_wall n t, show knot wallAngle n t = r.event by rw [GlobalShot.event, a, e],
    r.back, GlobalShot.label, u]
  exact knot_wall n _

lemma passage_sleeve : Passage.shell ⊆ sleeve := by
  intro y h
  let k := krad (ksp y)
  have lo : mon (s 800)*(3+6*mon w)/2 ≤ k := h.1
  have hi : k ≤ 1 + mon (s 865) := h.2
  change angle (2*k) ∈ path
  refine ⟨.inl (angle_strictMono.monotone ?_), ?_⟩
  · change mon (s 800)*(3+5*mon w) ≤ _
    karith [lo, mul_pos (mon_pos (s 800)) (mon_pos w)]
  · rw [← angle_two]
    rcases le_or_gt k 1 with h|h
    · exact .inl (angle_strictMono.monotone (by karith [h]))
    right
    have d : Price (s 865) (k-1) :=
      (show Price (s 865) (mon (s 865)) by zprice []).of_le
        (sub_nonneg.mpr h.le) (by karith [hi])
    change High _ (angle _ - angle _)
    rw [angle, angle, mul_div_cancel_left₀ _ two_ne_zero, div_self two_ne_zero, ← mul_sub]
    zprice [d.arctan_sub]

lemma inverse_p (hy : y ∈ sleeve) : pen.Q σ (pen.P σ y) = y := by
  obtain ⟨r, rfl⟩ := GlobalShot.of_label σ hy
  rw [r.forward, r.back]

/-! ## Comparing the cell pencil -/

def cell (θ : Phase) := (atlas σ).change false Dress.z₀ θ

/-- Time-axis shift for extending from a leaf to its place in the clock. -/
def advance (v) := v - pitch * pin v

namespace GlobalShot

variable {σ} (r : GlobalShot σ)

lemma shot_label : r.shot.label = knot r.x r.n (pin r.v) := rfl

lemma shot_event :
    r.shot.event + advance r.v • dt = r.event := by
  change knot r.x r.m ((face σ)⌜leaf r.v⌝ r.x r.m +
    pitch * (pin r.v + ((atlas σ).d)⌜leaf r.v⌝ r.x r.n)) + _ = _
  rw [knot_slide, event, t_eq, advance]
  congr 1; ring

lemma label_hol : HolAt (pen.P σ) r.label := ⟨_, (p_regular σ).hol _ r.label_mem⟩
lemma event_hol : HolAt (pen.Q σ) r.event := ⟨_, (q_regular σ).hol _ r.event_mem⟩

lemma pull_push (w) : difZ (pen.Q σ) r.event (difZ (pen.P σ) r.label w) = w := by
  have h : HolAt (pen.Q σ) (pen.P σ r.label) := r.forward.symm ▸ r.event_hol
  rw [← r.forward, ← h.difZ_comp r.label_hol]
  exact (HasDifZ.id.congr ((sleeve_near r.label_mem).mono
    (fun _ hy => (inverse_p σ hy).symm))).difZ

end GlobalShot

lemma cell_reposition (v) (a : KV 3) {t} (h : ktx t a ∈ sleeve) :
    pen.P σ (ktx (zeroMark σ + v) a) =
      cell σ (tape v) (ktx (pin v) a) + advance v • dt := by
  obtain ⟨r, hr⟩ := GlobalShot.of_label σ h
  have e := congrArg ksp hr
  rw [GlobalShot.label, knot, ksp_ktx, ksp_ktx] at e
  let s : GlobalShot σ := { r with v := v }
  rw [← e]
  change pen.P σ s.label = s.shot.forward s.shot.label + advance s.v • dt
  rw [s.forward, s.shot.forward_eq, s.shot_event]

lemma agrees (j) (hj : IntK j) (η) (a : KV 3) (hη : |η| ≤ 10)
    (h : ktx η a ∈ sleeve) :
    pen.P σ (ktx (zeroMark σ + j*K.pi + pitch*η) a) =
      cell σ (Wire.onTurn j) (ktx η a) + (j*K.pi) • dt := by
  obtain ⟨e, k⟩ := exact_leaf hj hη
  rw [add_assoc, cell_reposition σ _ a h, k, advance, e, add_sub_cancel_right]

lemma q_cell (j) (hj : IntK j) (hy : y ∈ sleeve) (h : |y 0| ≤ 10) :
    pen.q σ (cell σ (Wire.onTurn j) y + (j*K.pi) • dt) =
      zeroMark σ + j*K.pi + pitch*(y 0) := by
  let a := ksp y
  have e : ktx (y 0) a = y := ktx_ksp y
  have d := agrees σ j hj _ a h (by rwa [e])
  rw [e] at d
  rw [← d, Pencil.q, inverse_p σ _, ktx_zero]
  change chi _ ∈ path; rwa [chi_ktx _ (y 0), e]

namespace GlobalShot

variable {σ} (r : GlobalShot σ)

/-- Purely spatial derivatives, even outside windows. -/
lemma push_space (w : KV 3) :
    difZ (pen.P σ) r.label (ktx 0 w) = r.shot.push (ktx 0 w) := by
  let a := rt r.x • r.n.val
  have d (t : K) : HasDifZ (ktx t) a w (ktx 0 w) := ktx_has (.const t) .id
  have e := (d r.u).comp r.label_hol
  have g := ((d (pin r.v)).comp r.shot.forward_hol).add (.const (advance r.v • dt))
  rw [add_zero] at g
  refine e.uniq (g.congr ?_)
  refine (mem_nhdsZ.mpr (NearZ.disc (s 810) a)).mono (fun b hb =>
    (cell_reposition σ r.v b (t := r.u) (sleeve_stay r.label_mem ?_)).symm)
  change High _ (_ - ktx r.u a)
  rw [← ktx_sub, sub_self]
  exact High.ktx .zero hb

lemma transverse (w) (hw : Price 0 w) (h : sdir r.label ⬝ᵥ w = 0) :
    Price 1000 (difZ (pen.P σ) r.label (ktx 0 w) - ktx 0 w) := by
  rw [label, knot_sdir r.hx, dotProduct_comm] at h
  have e : tangent r.shot.n.val w = w := by
    change _ - (w ⬝ᵥ r.n.val) • _ = _
    rw [h, zero_smul, sub_zero]
  have d := (r.shot.aim_pair hw).diff
  rw [Shot.aimVec, e] at d
  rw [push_space]; exact d.mono (by norm_num)

lemma label_dr : dr r.label = ktx 0 r.n.val := knot_dr r.hx _ _
lemma shot_dr : dr r.shot.label = dr r.label := r.shot.label_dr.trans r.label_dr.symm

lemma radial : Price 0 (difZ (pen.P σ) r.label (dr r.label)) := by
  have h := r.shot.push_dr_price
  rw [r.shot_dr, r.label_dr] at h
  rw [r.label_dr, r.push_space]; exact h

lemma push_ray : difZ (pen.P σ) r.label (r.shot.speed • dr r.label) = r.shot.ray := by
  rw [← r.shot.push_radial, r.shot_dr, r.label_dr, ← ktx_smul, mul_zero, r.push_space]

structure Flash : Prop where
  int : IntK (advance r.v / K.pi)
  phase : tape r.v = Wire.onTurn (advance r.v / K.pi)
  small : |pin r.v| ≤ 4

lemma flash (h : Window (pen.q σ r.event)) : r.Flash := by
  rw [r.q] at h
  obtain ⟨j, hj, η, d, e⟩ := window_center σ h
  rw [hand_u] at e
  obtain ⟨k, m⟩ := exact_leaf hj (le_trans d (by norm_num))
  have a : advance r.v / K.pi = j := by
    rw [advance, e, k, add_sub_cancel_right, mul_div_cancel_right₀ _ K.pi_pos.ne']
  exact ⟨by rwa [a], by rw [a, e, m], by rwa [e, k]⟩

lemma q_hol : HolAt (pen.q σ) r.event := r.event_hol.apply 0

variable {r}

lemma Flash.dif (h : r.Flash) (w) :
    difZ (pen.q σ) r.event (r.shot.push w) = pitch * (w 0) := by
  let b := advance r.v
  let q := pen.q σ
  have d := (r.shot.forward_hol.hasDifZ w).add (.const (b • dt))
  rw [add_zero] at d
  have e : r.shot.forward r.shot.label + b • dt = r.event := by
    rw [r.shot.forward_eq, r.shot_event]
  have g := d.comp (show HolAt q _ by rw [e]; exact r.q_hol)
  rw [e] at g
  have d₂ : HasDifZ (fun y : KV 4 => zeroMark σ + b + pitch * (y 0)) r.shot.label w (pitch * (w 0)) := by
    simpa only [zero_add, zero_mul] using (HasDifZ.const (zeroMark σ + b)).add
      ((HasDifZ.const pitch).mul ((HasDifZ.id (x := r.shot.label) (v := w)).apply 0))
  refine g.uniq (d₂.congr ((mem_nhdsZ.mpr (NearZ.disc (s 810) r.shot.label)).mono
    (fun y hy => ?_)))
  have yf : y ∈ sleeve := sleeve_stay (knot_mem r.hx r.n (pin r.v)) hy
  have hi : High 0 (y 0 - pin r.v) := by
    have k : High _ _ := hy
    have x : High _ (y 0 - r.shot.label 0) := k.apply 0
    rw [r.shot_label, knot_zero] at x
    exact x.mono (by price [])
  have u : |y 0| ≤ 10 := by
    have k := hi.abs_lt (by zprice [] : Low 0 (1:K))
    rw [abs_one] at k
    karith [k, h.small, abs_sub_abs_le_abs_sub (y 0) (pin r.v)]
  have k := q_cell σ _ h.int yf u
  rw [← h.phase, div_mul_cancel₀ _ K.pi_pos.ne'] at k
  exact k.symm

lemma Flash.gradient (h : r.Flash) : pen.dq σ r.event = r.shot.gradient := by
  ext i
  have d := h.dif (difZ r.shot.back r.shot.event (Pi.single i 1))
  rw [r.shot.push_back] at d
  rw [Pencil.dq, d, Shot.gradient]
  have e := (HasDifZ.const pitch).mul
    ((r.shot.back_hol.hasDifZ (Pi.single i 1)).apply 0)
  rw [e.difZ, zero_mul, zero_add]

end GlobalShot

lemma even_odd {j} (h : IntK j) : ∃ k, IntK k ∧ (j = 2*k ∨ j = 2*k+1) := by
  obtain ⟨k, hk, l, u⟩ := IntK.exists_floor (j/2)
  have z : IntK (2*k) := by rw [two_mul]; exact hk.add hk
  refine ⟨k, hk, ?_⟩
  rcases le_or_gt j (2*k) with a|a
  · exact Or.inl (by karith [l, a])
  rcases le_or_gt j (2*k+1) with b|b
  · exact Or.inr (le_antisymm b (z.add_one_le h a))
  · exfalso; karith [u, (z.add .one).add_one_le h b]

lemma phase_twice (θ) (hy : y ∈ sleeve) {k} (h : IntK k) :
    Dress.g Dress.z₀ (θ + (2*k) • Phase.deck) y = Dress.g Dress.z₀ θ y := by
  have e : (2*k) • Phase.deck = (2*K.pi) • (k • Phase.const (fun _ => 1)) := by
    unfold Phase.deck; module
  rw [e]
  exact (Spoke.tablet DressBasic.vol).per.phase y (.inl hy) θ _
    (fun _ _ => show IntK (k*1) from h.mul .one)

lemma deck_time (θ) (t) (a) (ht : ktx t a ∈ sleeve) {j} (h : IntK j) :
    Dress.g Dress.z₀ θ (ktx (t + j*K.pi) a) =
      Dress.g Dress.z₀ (θ+j • Phase.deck) (ktx t a) := by
  have f := Spoke.tablet DressBasic.vol
  obtain ⟨k, hk, rfl|rfl⟩ := even_odd h
  · rw [phase_twice _ ht hk, mul_right_comm]
    exact f.per.time θ t a (.inl ht) k hk
  · have m : ktx (t+K.pi) a ∈ sleeve := by change chi _ ∈ path; rwa [chi_ktx _ t]
    rw [show t + (2*k+1)*K.pi = t+K.pi + 2*K.pi*k by ring,
      f.per.time _ _ _ (.inl m) _ hk,
      ← f.deck _ _ _ (.inl ht), add_assoc,
      show (2*k+1) • Phase.deck + Phase.deck = (2*(k+1)) • Phase.deck by module,
      phase_twice _ m (hk.add .one)]

lemma central_slide (hy : y ∈ sleeve) {j} (h : IntK j) :
    central Dress.z₀ (y + (j*K.pi) • dt) =
      stone Dress.z₀ (Wire.onTurn j) y := by
  obtain ⟨t, a, rfl⟩ : ∃ t a, y = ktx t a := ⟨_, _, (ktx_ksp y).symm⟩
  rw [central, stone, slide_ktx, Lab.stamp_apply, Lab.stamp_apply,
    ktx_zero, ktx_zero, zero_add, deck_time _ _ _ hy h, Wire.onTurn, add_smul]
  congr 1; abel

namespace GlobalShot

variable {σ} (r : GlobalShot σ)

lemma cell_mem : r.shot.event ∈ sleeve := r.shot.event_mem.1

variable {r}

lemma Flash.metric (h : r.Flash) :
    central Dress.z₀ r.event = stone Dress.z₀ (tape r.v) r.shot.event := by
  rw [h.phase, ← central_slide r.cell_mem h.int, div_mul_cancel₀ _ K.pi_pos.ne', r.shot_event]

lemma Flash.ray (h : r.Flash) :
    pen.ray (central Dress.z₀) σ r.event = r.shot.ray := by
  rw [Pencil.ray, h.metric, h.gradient]
  rfl

lemma event_dr (z : GlobalShot σ) : dr z.event = dr z.shot.event :=
  (knot_dr z.hx z.m z.t).trans z.shot.event_dr.symm

lemma Flash.speed (h : r.Flash) :
    pen.speed (central Dress.z₀) σ r.event = r.shot.speed := by
  rw [Pencil.speed, h.ray, r.event_dr]; rfl

lemma Flash.null (h : r.Flash) :
    pen.defect (central Dress.z₀) σ r.event = 0 := by
  rw [Pencil.defect, h.ray, h.speed, ← r.push_ray, r.pull_push, r.back, sub_self]

lemma space (z : GlobalShot σ) : ksp z.event = ksp z.shot.event := by
  obtain ⟨t, a, e⟩ : ∃ t a, z.shot.event = ktx t a := ⟨_, _, (ktx_ksp _).symm⟩
  rw [← z.shot_event, e, slide_ktx, ksp_ktx, ksp_ktx]

lemma Flash.approx (h : r.Flash) :
    Price 1000 (pen.dq σ r.event - Passage.approx σ r.event) := by
  have e : Passage.approx σ r.event = Passage.approx σ r.shot.event := by
    unfold Passage.approx srad
    rw [r.space, r.event_dr]
  rw [e, r.shot.approx, h.gradient]
  exact r.shot.gradient_pair.diff.mono (by norm_num)

end GlobalShot

theorem passage : Passage pen where
  p_regular σ := (p_regular σ).mono passage_sleeve
  q_regular σ := (q_regular σ).mono passage_sleeve
  p_repeats σ t x h := p_repeats σ t x (passage_sleeve h)
  q_repeats σ t x h := q_repeats σ t x (passage_sleeve h)
  p_size σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_label σ (passage_sleeve h)
    rw [r.forward]; exact r.price
  q_size σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_event σ (passage_sleeve h)
    rw [r.back]; exact r.price.sub_symm
  p_rad σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_label σ (passage_sleeve h)
    rw [r.forward, r.radius]
  q_rad σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_event σ (passage_sleeve h)
    rw [r.back, r.radius]
  qp σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_label σ (passage_sleeve h)
    rw [r.forward, r.back]
  pq σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_event σ (passage_sleeve h)
    rw [r.back, r.forward]
  invt σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_event σ (passage_sleeve h)
    exact r.invt
  rough σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_event σ (passage_sleeve h)
    exact r.rough
  null σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_event σ (passage_sleeve h)
    exact fun hw => (r.flash hw).null
  gradient σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_event σ (passage_sleeve h)
    exact fun hw => (r.flash hw).approx
  dir σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_label σ (passage_sleeve h)
    rw [r.forward]; exact fun _ => r.dir
  transverse σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_label σ (passage_sleeve h)
    exact fun _ => r.transverse
  radial σ y h := by
    obtain ⟨r, rfl⟩ := GlobalShot.of_label σ (passage_sleeve h)
    exact r.radial
  wall := q_wall

/-! ## Provider -/

@[instance_reducible]
def makeWire : Wire := wound pen

theorem makeWireCore : letI := makeWire; WireCore :=
  letI := makeWire
  ⟨passage⟩

theorem makeWireOK : letI := makeWire; WireOK := by
  let := makeWire
  exact
    { leg := aperture pen
      pull := fun σ space _ => (atlas_ok σ).pull_cell space
      agrees := fun σ j hj η v h hv => by
        rw [leg_sign σ]
        exact agrees σ j hj η v (h.trans (by norm_num)) (passage_sleeve hv) }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.G.Launch.RayChart.makeWire
  SmoothBranching.ADS.Ext.G.Launch.RayChart.makeWireCore
  SmoothBranching.ADS.Ext.G.Launch.RayChart.makeWireOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart
