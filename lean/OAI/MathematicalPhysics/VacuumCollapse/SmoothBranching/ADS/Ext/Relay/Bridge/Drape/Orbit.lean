module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.DrapeVeil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Street
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Shape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KLinear

/-!
# From orbits to dress

First, orbit of a bridge ruling.

Production of the orbital rules of `Veil`. Also includes helpers for changing wrap
and reading latitude at encounters.

* `Voyage`: geometric conditions for a wing. The Cartesian heading
  can be computed along the unwrapped run, up to the boundary of the
  slab (a little one-sided derivative argument). Match two such runs
  locally through their `Guide`s; track the longitude.
* `Tour`: two wings. Work out meetings and their headings exactly,
  using the disjoint latitude signs away from the equatorial plate.
* `Fleet`: all spectator values. Use `Chimes` to get the matching
  conditions through symmetries or repeats.
* Get the fleets by choosing a common toll and firing the lamps
  in `Lantern.Tests`.

Second, some tools for dressing in `Play` and the paint construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KLinear KArith TrigBox

section
open Ultra ZoomCalc DSL Silo Stave Stage
open scoped Matrix

section
variable [Zoom]

/-! ## Wrapping -/
section
open AxK
variable {s : K} {x y q : Q K}

open scoped ZoomCalc.Ferry in
lemma circle : 3 ≤ (K.pi : K) := by
  unfold K.pi
  ferry []
  trigbox []

lemma turn_ne : (2 * K.pi : K) ≠ 0 := ne_of_gt (by karith [circle])

lemma shift_zero (q : Q K) : shift 0 0 q = q := by
  ext i; fin_cases i <;> simp [shift]

lemma little {k : K} (hk : IntK k) (b : |k * (2 * K.pi)| ≤ 5) : k = 0 := by
  rw [abs_mul] at b
  by_contra h
  have a : 1 ≤ |k| := by
    rcases lt_or_gt_of_ne h with hn | hp
    · klinear [hk.add_one_le IntK.zero hn]
    · klinear [IntK.zero.add_one_le hk hp]
  have p : 6 ≤ |(2 * K.pi : K)| := by klinear [circle]
  karith [mul_le_mul a p (by norm_num) (abs_nonneg _), b]

lemma physical_inj (hs : s ≠ 0) : Function.Injective (physical s) := by
  intro x y h
  ext i; fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact mul_left_cancel₀ hs (add_left_cancel (show 3 + _ = 3 + _ from congrFun h 2))
  · exact congrFun h 3

lemma physical_shift (s t z : K) (x : Q K) :
    physical s (shift t z x) = shiftT t (shiftZ z (physical s x)) := by
  ext i; fin_cases i <;> rfl

variable [AxK.Theory]

lemma wrap (hs : s ≠ 0) (hx : physical s x ∈ polarDom) (hy : physical s y ∈ polarDom)
    (h : cart s x = cart s y) : ∃ k, IntK k ∧ y = shift 0 (k * (2 * K.pi)) x := by
  obtain ⟨k, hk, e⟩ := (polar_eq_polar_iff hx hy).mp h
  exact ⟨k, hk, physical_inj hs (by rw [physical_shift, shiftT_zero, e])⟩

lemma unwrap (hs : s ≠ 0) (hx : physical s x ∈ polarDom) (hy : physical s y ∈ polarDom)
    (h : cart s x = cart s y) (b : |y 1 - x 1| ≤ 5) : y = x := by
  obtain ⟨k, hk, rfl⟩ := wrap hs hx hy h
  change |x 1 + _ - x 1| ≤ 5 at b
  rw [add_sub_cancel_left] at b
  rw [little hk b, zero_mul, shift_zero]

lemma cart_period {k : K} (hk : IntK k) (s : K) (x : Q K) :
    cart s (shift 0 (k * (2 * K.pi)) x) = cart s x := by
  rw [cart, physical_shift, shiftT_zero, polar_shiftZ_period _ hk]
  rfl

lemma cart_shift (s t z : K) (x : Q K) :
    cart s (shift t z x) = shiftT t (rot z (cart s x)) := by
  rw [cart, physical_shift, polar_shiftT, polar_shiftZ]
  rfl

lemma cart_flip (s : K) (x : Q K) : cart s (flipX x) = rev (cart s x) :=
  polar_polarRev (physical s x)

end

/-! ## Paths -/
section
variable {q : Q K}

def path (q : Q K) (t : K) := along q (q 3 + t)

lemma path_zero (q : Q K) : path q 0 = q := by
  ext i; fin_cases i <;> simp [path, along]

lemma path_shift (q : Q K) (t z v : K) :
    path (shift t z q) v = shift t z (path q v) := rfl

lemma path_back (q : Q K) (t : K) : path (back q) (-t) = back (path q t) := by
  ext i; fin_cases i <;> simp [path, along, back, add_comm]

lemma path_dif (q : Q K) : HasDifZ (path q) 0 1 (vec4 0 0 0 1) := by
  apply hasDifZ_pi_iff.mpr; intro i; fin_cases i
  · exact .const _
  · exact .const _
  · exact .const _
  exact ((HasDifZ.const _).add .id).congr_value (zero_add _)

/-- Reading a derivative from values along the ruling, even when available
only on the slab side. -/
lemma path_uniq {p : Plate} (hq : q ∈ p.slab 0) {f g : K → Q K} {v w : Q K}
    (hf : HasDifZ f 0 1 v) (hg : HasDifZ g 0 1 w)
    (e : ∀ t, path q t ∈ p.slab 0 → f t = g t) : v = w := by
  refine eq_of_price fun r => ?_
  obtain ⟨a, ha⟩ := hf r
  obtain ⟨b, hb⟩ := hg r
  let r' := max (max a b) 1
  have step : ∃ t, Price r' t ∧ t ≠ 0 ∧ path q t ∈ p.slab 0 := by
    have tp := mon_pos r'
    have tc := Price.mon r'
    have ts := (tc.high (zero_lt_one.trans_le (le_max_right _ _))).abs_lt_mon
    rw [mon_zero, abs_of_pos tp] at ts
    rcases le_total (K.real p.start + q 3) 0 with n | n
    · refine ⟨_, tc, tp.ne', hq.1, ?_⟩
      change |K.real p.start + (q 3 + mon r')| ≤ _
      klinear [n, ts, tp, hq.2]
    · refine ⟨_, tc.neg, neg_ne_zero.mpr tp.ne', hq.1, ?_⟩
      change |K.real p.start + (q 3 + -mon r')| ≤ _
      klinear [n, ts, tp, hq.2]
  obtain ⟨t, ht, nt, st⟩ := step
  specialize ha t (ht.mono (le_max_of_le_left (le_max_left _ _))) nt
  specialize hb t (ht.mono (le_max_of_le_left (le_max_right _ _))) nt
  rw [zero_add, smul_eq_mul, mul_one] at ha hb
  rw [e _ st, e 0 (by rwa [path_zero])] at ha
  exact ha.sub_symm.sub_trans hb

end

section
open Geod
variable [ShootAPI] {h : ℝ} {w : Scale} {d : Guide K} {a : Coord K}

lemma ride_hol (r : d.Ready h w a) : HolAt d.ride a := by
  have j := r.ride_fair.holAt.fst
  change HolAt (fun b => d.ride b - (d.Z a, 0)) a at j
  simpa only [sub_add_cancel] using j.add (HolAt.const (d.Z a, 0))

lemma ride_null [ArcTheory] (r : d.Ready h w a) :
    Geod.bil (d.g (d.Z a)) (d.heading a) (d.heading a) = 0 := by
  have v := ((ride_hol r).hasDifZ (0, 1)).fst.difZ
  rw [r.ride_time] at v
  change d.heading a = -((d.g (d.Z a))⁻¹ *ᵥ (d.ride a).2) at v
  by_cases u : IsUnit (d.g (d.Z a)).det
  · have e : d.g (d.Z a) *ᵥ d.heading a = -(d.ride a).2 := by
      rw [v, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ u, Matrix.one_mulVec]
    rw [Geod.bil, e, dotProduct_neg, dotProduct_comm, Guide.heading, r.ride_pull]
    exact neg_eq_zero.mpr (dotProduct_zero _)
  · rw [Geod.bil, v, Matrix.nonsing_inv_apply_not_isUnit _ u, Matrix.zero_mulVec, neg_zero, zero_dotProduct]

end

/-! ## A shot on a slab -/

open Geod

/-- A lamp laid into Cartesian coordinates. We can change frames for
it by matching the data of its Guide. Here we use a common fee h when
comparing lamps; actual toll may vary. -/
structure Voyage (p : Plate) (h : ℝ) (s : K) (e : Bool) (f : Bulb K) : Prop where
  nonneg : 0 ≤ h
  ready : p.Ready
  spin : s ≠ 0
  token {q} : q ∈ p.slab 0 → Token h f.half.shot f.half.guide f.half.fringe (enc s e q)
  pos {q} : q ∈ p.slab 0 → f.half.guide.Z (enc s e q) = cart s (f.run q)
  dom {q} : q ∈ p.slab 0 → physical s (f.run q) ∈ AxK.polarDom
  angle {q} : q ∈ p.slab 0 → |f.run q 1 - q 1| ≤ 2
  hol {q} : q ∈ p.slab 0 → HolAt f.run q
  inj : Set.InjOn f.run (p.slab 0)

namespace Voyage
variable {p : Plate} {h : ℝ} {s : K} {e : Bool} {f : Bulb K}
  (hV : Voyage p h s e f) {q : Q K}

include hV

section
variable [ShootAPI] [ArcTheory]

/-- Readings by the shot (heading, Jacobian matrix; and null tangent). -/
lemma len [LensTheory] (hq : q ∈ p.slab 0) :
    let a := enc s e q
    f.half.shot.head 0 a = f.half.guide.heading a ∧ f.half.shot.core a = f.half.guide.jac a ∧
    Geod.bil (f.half.guide.g (f.half.guide.Z a)) (f.half.guide.heading a) (f.half.guide.heading a) = 0 :=
  have t := hV.token hq
  ⟨t.facts.head, t.facts.core, ride_null t.guide.choose_spec⟩

lemma flight (hq : q ∈ p.slab 0) :
    HasDifZ (fun t => f.half.guide.Z (enc s e (path q t))) 0 1
      (f.half.guide.heading (enc s e q)) := by
  have z : HolAt f.half.guide.Z (enc s e q) :=
    (ride_hol (hV.token hq).guide.choose_spec).fst
  refine (z.hasDifZ (0, 1)).congr_line (Filter.Eventually.of_forall fun t => ?_)
  simp only [zero_add, smul_eq_mul, mul_one]
  congr 1
  change (_, _) + _ = (_, _)
  simp [path, along]

lemma backward (hq : q ∈ p.slab 0) :
    HasDifZ (fun t => f.half.guide.Z (enc s e (path q (-t)))) 0 1
      (-f.half.guide.heading (enc s e q)) := by
  rw [← neg_one_smul K]
  refine ((hV.flight hq).dir_smul (-1)).congr_line (Filter.Eventually.of_forall fun t => ?_)
  simp

lemma speed [AxK.Theory] (hq : q ∈ p.slab 0) :
    f.half.guide.heading (enc s e q) = tangent s (f.run q) (difZ f.run q (vec4 0 0 0 1)) := by
  have hr : HolAt f.run (path q 0) := by rw [path_zero]; exact hV.hol hq
  have d := cart_speed ((path_dif q).comp hr) s
  rw [path_zero] at d
  exact path_uniq hq (hV.flight hq) d (fun _ h => hV.pos h)

end

end Voyage

lemma part (x : K) {t : K} (ht : t ∈ Set.Icc (0 : K) 1) : x * t ∈ Set.uIcc 0 x := by
  rcases le_total 0 x with hx | hx
  · exact Set.mem_uIcc_of_le (mul_nonneg hx ht.1) (mul_le_of_le_one_right hx ht.2)
  · exact Set.mem_uIcc_of_ge (by simpa using mul_le_mul_of_nonpos_left ht.2 hx)
      (mul_nonpos_of_nonpos_of_nonneg hx ht.1)

lemma slab_along {p : Plate} (r : p.Ready) {q : Q K} (hq : q ∈ p.slab 0) {t : K}
    (ht : t ∈ Set.uIcc 0 (q 3)) : along q t ∈ p.slab 0 := by
  refine ⟨hq.1, show |K.real p.start + t| ≤ _ from ?_⟩
  klinear [r.startK, hq.2, Set.mem_uIcc.mp ht]

open Lantern

namespace Voyage
variable {p : Plate} {h : ℝ} {s : K} {e e' : Bool} {f f' : Bulb K}
  (hV : Voyage p h s e f) (hV' : Voyage p h s e' f') {q q' : Q K}

include hV hV'
variable [MatchAPI]

/-- Through match given a launch match and a local metric match.
`Chime` carries much more than needed for this position comparison. -/
lemma matches_cart (hq : q ∈ p.slab 0) (hq' : q' ∈ p.slab 0)
    (i : Rotate.Iso) (price : Price 0 i.m) (d : Launch K)
    (eq : enc s e' q' = enc s e q + (d, 0)) {tile base : K}
    (chime : ∀ᶠ l in nhdsZ (enc s e q).1, Chime f.half f'.half l (l + d) i.pos i.m tile base)
    (match_g : ∀ u ∈ Set.uIcc 0 (q 3), ∀ᶠ x in nhdsZ (cart s (f.run (along q u))),
      f'.half.guide.g (i.pos x) = i.m * f.half.guide.g x * i.mᵀ) :
    cart s (f'.run q') = i.pos (cart s (f.run q)) := by
  let m : Motion := ⟨i.m, i.a⟩
  let a := enc s e q
  let D := f.half.guide
  let D' := f'.half.guide
  have hm : m.Match h D D' a d := by
    refine ⟨?_, price.mono (neg_nonpos.mpr hV.nonneg), ?_, ?_⟩
    · intro bad
      have z := congrArg Matrix.det i.orth
      change i.m.det = 0 at bad
      rw [Matrix.det_mul, bad, mul_zero, Matrix.det_one] at z
      exact zero_ne_one z
    · obtain ⟨p, hp⟩ := chime
      exact ⟨p, fun l hl => ⟨(hp hl).point, (hp hl).lead, (hp hl).j⟩⟩
    intro t ht
    have tu := part (q 3) ht
    have em := match_g _ tu
    rw [← hV.pos (slab_along hV.ready hq tu)] at em
    obtain ⟨p, hp⟩ := em
    refine ⟨p, fun x hx => ?_⟩
    have t' : D'.g (m.pos x) = i.m * D.g x * i.mᵀ := hp hx
    rw [t']
    change _ = i.mᵀ * _ * i.m
    rw [← mul_assoc _ _ i.mᵀ, ← mul_assoc _ _ (D.g x), mul_assoc _ _ i.m, i.orth,
      one_mul, mul_one]
  obtain ⟨w, r⟩ := (hV.token hq).guide
  obtain ⟨w', r'⟩ := (hV'.token hq').guide
  rw [eq] at r'
  rw [← hV'.pos hq', eq, ← hV.pos hq]
  exact congrArg Prod.fst (hm.ride r r' a (by simp))

end Voyage

section

lemma enc_shift (s : K) (e : Bool) (t z : K) (q : Q K) :
    enc s e (shift t z q) = enc s e q + (jump e t z, 0) := by
  refine Prod.ext ?_ (add_zero _).symm
  ext j; fin_cases j
  · exact (congrArg (· / _) (mul_add ..)).trans (add_div ..)
  · exact mul_add ..
  · exact (add_zero _).symm

lemma sign_flip (e : Bool) : (Wing.sign (!e) : K) = -Wing.sign e := by
  cases e <;> simp [Wing.sign]

lemma enc_flip (s : K) (e : Bool) (q : Q K) : enc s (!e) (flipQ q) = enc s e q := by
  simp [enc, flipQ, sign_flip]

lemma jump_zero (e : Bool) : jump e 0 0 = 0 := by
  ext j; fin_cases j <;> simp [jump]

lemma dec_shift (s : K) (e : Bool) (t z : K) (a : Coord K) :
    dec s e (a + (jump e t z, 0)) = shift t z (dec s e a) := by
  rw [dec_add]
  have id (x : K) : Wing.sign e * (Wing.sign e * x) = x := by cases e <;> simp [Wing.sign]
  ext j; fin_cases j
  · change ?x + Wing.sign e * Hall.Scalar.sqrt 27 * (Wing.sign e * t / Hall.Scalar.sqrt 27) = ?x + t
    rw [mul_assoc, mul_div_cancel₀ _ sqrt27_ne, id]
  · exact congrArg (_ + ·) (id z)
  · change ?x + ((_ * 0) / s) = ?x
    rw [mul_zero, zero_div, add_zero]
  · exact add_zero _

lemma dec_flip (s : K) (e : Bool) (a : Coord K) : dec s (!e) a = flipQ (dec s e a) := by
  simp [dec, flipQ, sign_flip]

end

namespace Voyage

open Rotate

variable [MatchAPI] [AxK.Theory]
  {p : Plate} {h : ℝ} {s : K} {e : Bool} {f f' : Bulb K}
  (hV : Voyage p h s e f) {q : Q K} {tile base : K}

include hV

lemma matches_az (hV' : Voyage p h s e f') (hq : q ∈ p.slab 0) (t z : K)
    (chime : ∀ᶠ l in nhdsZ (enc s e q).1,
      Chime f.half f'.half l (l + jump e t z)
        (Iso.az t z).pos (Iso.az t z).m tile base)
    (match_g : ∀ u ∈ Set.uIcc 0 (q 3), ∀ᶠ x in nhdsZ (cart s (f.run (along q u))),
      f'.half.guide.g ((Iso.az t z).pos x) = (Iso.az t z).m * f.half.guide.g x * (Iso.az t z).mᵀ) :
    f'.run (shift t z q) = shift t z (f.run q) := by
  have hq' : shift t z q ∈ p.slab 0 := hq
  refine unwrap hV.spin ?_ (hV'.dom hq') ?_ ?_
  · rw [physical_shift, AxK.polarDom_shiftT, AxK.polarDom_shiftZ]
    exact hV.dom hq
  · rw [cart_shift, ← Iso.pos_az_eq]
    refine (hV.matches_cart hV' hq hq' _ ?_ _ (enc_shift ..) chime match_g).symm
    rw [Iso.m_az, Iso.azMat_eq_rotM]
    exact AxK.price_rotM z
  · change |_ - (f.run q 1 + z)| ≤ 5
    have h : |f'.run (shift t z q) 1 - (q 1 + z)| ≤ 2 := hV'.angle hq'
    klinear [hV.angle hq, h]

lemma matches_rev (hV' : Voyage p h s (!e) f') (hq : q ∈ p.slab 0)
    (chime : ∀ᶠ l in nhdsZ (enc s e q).1,
      Chime f.half f'.half l l Iso.rev.pos Iso.rev.m tile base)
    (match_g : NomMatch .rev Set.univ f.half.guide.g f'.half.guide.g) :
    f'.run (flipQ q) = flipX (f.run q) := by
  have hq' : flipQ q ∈ p.slab 0 := hq
  refine unwrap hV.spin ?_ (hV'.dom hq') ?_ ?_
  · exact AxK.polarDom_polarRev.mpr (hV.dom hq)
  · rw [cart_flip, ← Iso.pos_rev]
    refine (hV.matches_cart (tile := tile) (base := base) hV' hq hq' _
      AxK.price_revM 0 ?_ ?_ ?_).symm
    · rw [enc_flip]
      exact (add_zero _).symm
    · simpa only [add_zero] using chime
    · exact fun _ _ => Filter.Eventually.of_forall fun _ => match_g trivial
  · change |_ - -f.run q 1| ≤ 5
    have h : |f'.run (flipQ q) 1 - -q 1| ≤ 2 := hV'.angle hq'
    klinear [hV.angle hq, h]

end Voyage

/-! ## Meetings -/
section

lemma slab_back {p : Plate} (hp : p = .eq) {q : Q K} {d : K}
    (hq : q ∈ p.slab d) : back q ∈ p.slab d := by
  subst p
  refine ⟨hq.1, ?_⟩
  simpa [back, Plate.eq_start] using hq.2

lemma meet_eq [AxK.Theory] {s : K} {x y : Q K} {e : Bool} {p : Plate}
    (hx : physical s x ∈ AxK.polarDom) (hy : physical s y ∈ AxK.polarDom)
    (eq : cart s x = cart s y)
    (wing : p ≠ .eq → 0 < Wing.sign e * x 3 ∧ 0 < Wing.sign (!e) * y 3) : p = .eq := by
  by_contra n
  have lat := congrArg AxK.latitude eq
  rw [cart, cart, AxK.latitude_polar hx, AxK.latitude_polar hy] at lat
  change x 3 = y 3 at lat
  obtain ⟨a, b⟩ := wing n
  rw [lat] at a
  rw [sign_flip, neg_mul] at b
  exact (neg_neg_of_pos a).not_ge b.le

/-- Both wings as voyages; periodicity and behavior on the common equatorial plate. -/
structure Tour (p : Plate) (h : ℝ) (s : K) (f : Bool → Bulb K) : Prop where
  sails (e) : Voyage p h s e (f e)
  period {q k} : q ∈ p.slab 0 → IntK k → ∀ e,
    (f e).run (shift 0 (k * (2 * K.pi)) q) = shift 0 (k * (2 * K.pi)) ((f e).run q)
  both : p = .eq → TwoWay s f

namespace Tour

variable [AxK.Theory] {p : Plate} {h : ℝ} {s : K} {f : Bool → Bulb K}
  (t : Tour p h s f) {e e' : Bool} {q q' : Q K}

include t

lemma same (hq : q ∈ p.slab 0) (hq' : q' ∈ p.slab 0) :
    cart s ((f e).run q) = cart s ((f e).run q') ↔
      ∃ k, IntK k ∧ q' = shift 0 (k * (2 * K.pi)) q := by
  constructor
  · intro eq
    have v := t.sails e
    obtain ⟨k, hk, a⟩ := wrap v.spin (v.dom hq) (v.dom hq') eq
    rw [← t.period hq hk] at a
    exact ⟨k, hk, v.inj hq' hq a⟩
  rintro ⟨k, hk, rfl⟩
  rw [t.period hq hk, cart_period hk]

variable [ShootAPI] [ArcTheory]

lemma own (hq : q ∈ p.slab 0) (hq' : q' ∈ p.slab 0)
    (eq : cart s ((f e).run q) = cart s ((f e).run q')) :
    (f e).half.guide.heading (enc s e q) = (f e).half.guide.heading (enc s e q') := by
  obtain ⟨k, hk, rfl⟩ := (t.same hq hq').mp eq
  have v := t.sails e
  refine path_uniq hq (v.flight hq) (v.flight hq') ?_
  intro u hu
  rw [path_shift, v.pos hu, v.pos (q := shift _ _ (path q u)) hu, t.period hu hk, cart_period hk]

lemma meet (hq : q ∈ p.slab 0) (hq' : q' ∈ p.slab 0)
    (wing : p ≠ .eq → 0 < Wing.sign e * (f e).run q 3 ∧ 0 < Wing.sign e' * (f e').run q' 3)
    (eq : cart s ((f e).run q) = cart s ((f e').run q')) :
    (Wing.sign e : K) • (f e).half.guide.heading (enc s e q) =
      (Wing.sign e' : K) • (f e').half.guide.heading (enc s e' q') := by
  rcases show e' = e ∨ e' = (!e) by cases e <;> cases e' <;> simp with he | he <;> subst e'
  · rw [t.own hq hq' eq]
  have v := t.sails e
  have w := t.sails (!e)
  obtain rfl := meet_eq (v.dom hq) (w.dom hq') eq wing
  have b := t.both rfl
  have hb := slab_back rfl hq
  rw [← t.own hb hq' (e := !e) (by rw [b.run hq]; exact eq)]
  rw [sign_flip, neg_smul, ← smul_neg]
  congr 1
  refine path_uniq hq (v.flight hq) (w.backward hb) ?_
  intro u hu
  rw [path_back, v.pos hu, w.pos (slab_back rfl hu), b.run hu]

end Tour

end

open Rotate in
lemma iso_deck {k : K} (hk : IntK k) : Iso.az 0 (k * (2 * K.pi)) = .ident := by
  rw [mul_comm k, ← Iso.az_zero]
  have c : K.cos (2 * K.pi * k) = 1 := by simpa [KC.wave] using congrArg KC.re hk.wave_eq_one
  have s : K.sin (2 * K.pi * k) = 0 := by simpa [KC.wave] using congrArg KC.im hk.wave_eq_one
  apply Iso.ext
  · rw [Iso.m_az, Iso.m_az, Iso.azMat, Iso.azMat, c, s, K.cos_zero, K.sin_zero]
  rfl

variable [Request] [Design] [Forecast] [Tube]

/-! ## Moving between brochures -/
open Rotate

section
variable {g : Stick} {b b' : Brochure} {v w t z : K}

lemma chime_az (c : Chimes g b b) (h : Sym.Az b v w t z) (e : Bool) :
    ∃ n : Net, n.Fits g b ∧ ∀ l, Chime (bulb g b e v).half (bulb g b e w).half l (l + jump e t z)
      (Iso.az t z).pos (Iso.az t z).m
      (Wing.sign e * (bulb g b e v).gain * refrain g t z) (n.shift * jump e t z 1) := by
  obtain ⟨n, a, _, m⟩ := c
  refine ⟨n, a, fun l => ?_⟩
  rw [Iso.m_az, Iso.azMat_eq_rotM,
    show (Iso.az t z).pos = AxK.shiftT t ∘ AxK.rot z from funext (fun _ => Iso.pos_az_eq ..)]
  apply (m e v w).1
  unfold yaw
  split
  · rw [show (l + _, (0 : K)) = (l, 0) + (jump e t z, 0) from Prod.ext rfl (add_zero _).symm,
        dec_shift]
    simp only [shift]
    exact congrArg _ (h.ζ ..).symm
  rfl

lemma chime_rev (c : Chimes g b b) (h : Sym.Rev b v w) (e : Bool) :
    ∃ n : Net, n.Fits g b ∧ ∀ l, Chime (bulb g b e v).half (bulb g b (!e) w).half l l
      Iso.rev.pos Iso.rev.m 0 0 := by
  obtain ⟨n, a, _, m⟩ := c
  refine ⟨n, a, fun l => ?_⟩
  rw [show Iso.rev.pos = AxK.rev from funext (fun _ => Iso.pos_rev _)]
  apply (m e v w).2
  simp [yaw, h.left, h.right, Grazing.blank]

lemma chime_repeat (c : Chimes g b b') {e l}
    (h : yaw g b e v l = yaw g b' e w l) :
    ∃ n : Net, n.Fits g b ∧ n.Fits g b' ∧
      Chime (bulb g b e v).half (bulb g b' e w).half l l Iso.ident.pos Iso.ident.m 0 0 := by
  obtain ⟨n, a, a', m⟩ := c
  refine ⟨n, a, a', ?_⟩
  rw [← Iso.az_zero, Iso.m_az, Iso.azMat_eq_rotM,
    show (Iso.az 0 0).pos = AxK.shiftT 0 ∘ AxK.rot 0 from funext (fun _ => Iso.pos_az_eq ..)]
  simpa [jump_zero, refrain] using (m e v w).1 0 0 l (by rwa [jump_zero, add_zero])

end

structure Fleet (g : Stick) (b : Brochure) (h : ℝ) : Prop where
  sails (e v) : Voyage g.plate h b.hall.s e (bulb g b e v)
  metric (e v) : (bulb g b e v).half.guide.g = b.nom v
  opposite : g.plate = .eq → ∀ v, TwoWay b.hall.s (fun e => bulb g b e v)

namespace Fleet
variable [AxK.Theory] [MatchAPI] {g : Stick} {b b' : Brochure} {h : ℝ}
  (f : Fleet g b h) (c : Chimes g b b)

include f c

lemma az {v w t z} (a : Sym.Az b v w t z) (e) {q} (hq : q ∈ g.plate.slab 0) :
    (bulb g b e w).run (shift t z q) = shift t z ((bulb g b e v).run q) := by
  obtain ⟨n, _, ch⟩ := chime_az c a e
  refine (f.sails e v).matches_az (f.sails e w) hq t z (Filter.Eventually.of_forall ch) ?_
  rw [f.metric, f.metric]
  exact fun _ _ => Filter.Eventually.of_forall fun _ => a.nom trivial

lemma rev {v w} (a : Sym.Rev b v w) (e) {q} (hq : q ∈ g.plate.slab 0) :
    (bulb g b (!e) w).run (flipQ q) = flipX ((bulb g b e v).run q) := by
  obtain ⟨n, _, ch⟩ := chime_rev c a e
  refine (f.sails e v).matches_rev (f.sails _ w) hq (Filter.Eventually.of_forall ch) ?_
  rw [f.metric, f.metric]
  exact a.nom

lemma follows [LensTheory] [ShootAPI] [ArcTheory]
    (d : ∀ v, ∀ {k}, IntK k → Sym.Az b v v 0 (k * (2 * K.pi))) : Follows g b := by
  have t (v) : Tour g.plate h b.hall.s (fun e => bulb g b e v) :=
    ⟨fun e => f.sails e v, fun hq hk e => f.az c (d v hk) e hq, fun eq => f.opposite eq v⟩
  exact
    { speed := fun hq e v => (f.sails e v).speed hq
      position := fun hq e v => (f.sails e v).pos hq
      az := f.az c
      rev := f.rev c
      deck := d
      same := fun _ v => (t v).same
      facts := fun hq e v => (f.sails e v).len hq
      meet := fun {v} => (t v).meet }

omit c

lemma repeats (f' : Fleet g b' h) (c : Chimes g b b') (s_eq : b.hall.s = b'.hall.s) :
    Repeats g b b' := by
  constructor
  · intro e v w l hl
    obtain ⟨_, n, n', d⟩ := chime_repeat c hl
    have pt := d.point
    have lt := d.lead
    rw [Iso.pos_ident] at pt
    rw [Iso.m_ident, Matrix.one_mulVec] at lt
    exact ⟨pt.symm, lt.symm, d.j.symm, (sub_eq_zero.mp d.tile).symm, (sub_eq_zero.mp d.base).symm,
      d.tilt.symm, d.focus.symm, d.bias.symm, d.q.symm, d.p.symm,
      congrFun ((n.knit e v).trans (n'.knit e w).symm) l,
      congrFun ((n.fine e v).trans (n'.fine e w).symm) l⟩
  intro e v w q hq yy mm
  have t' := f'.sails e w
  rw [← s_eq] at t'
  have t := (f.sails e v).matches_az (tile := 0) (base := 0) t' hq 0 0
  simp only [jump_zero, add_zero, Iso.az_zero, shift_zero, f.metric, f'.metric] at t
  refine (t (yy.mono ?_) ?_).symm
  · intro l hl
    obtain ⟨_, _, _, d⟩ := chime_repeat c hl
    exact d
  · intro u hu
    simpa using! (mm u hu).symm

end Fleet

/-! ## Price scales -/

variable [Block] [Aperture] [Vista]

omit [Tube] [Zoom] in
private lemma arena_spin (l : Lane) (w : UIdx) (a : T.Glide.Ann ℝ) :
    (arena l w a).s ^ 2 ≤ (arena l w a).d := by
  let : UIdx := w
  change photonWidth ^ 2 ≤ d
  calc
    _ ≤ ridgeRatio ^ 2 := pow_le_pow_left₀ photonWidth_pos.le photonWidth_lt_ridgeRatio.le _
    _ = d ^ (S 300 : ℝ) := ridgeRatio_sq
    _ ≤ d ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
        (by exact_mod_cast (S_pos (q := 300) (by decide)))
    _ = d := Real.rpow_one _

variable [Bell] [AlmanacTables] [Desk] [Calendar]
  {p : Province} {a a' : Stagebill}

omit [Tube] in
lemma spin [Rider] (hp : p.OK) (ha : a.OK p) :
    a.b.hall.s ∈ Set.Ioc 0 0.01 := by
  have r : a.b.hall.s ^ 2 ≤ a.b.hall.d := by
    refine (ha.edition.link.s.pow 2).le ha.edition.link.d ?_
    exact ha.edition.arena.mono fun e => by
      rw [e]
      exact arena_spin Calendar.lane Calendar.world a.b.print.hall.ann
  rw [ha.hall] at r ⊢
  have m := hp.conditions.margin Calendar.today
  refine ⟨m.s_pos, ?_⟩
  exact le_of_sq_le_sq (r.trans (hp.conditions.d_le_eta.trans (m.eta_tiny.trans (by karith))))
    (by karith)

omit [Tube] in
lemma sym_deck (ha : a.OK p) (v) {k : K} (hk : IntK k) :
    Sym.Az a.b v v 0 (k * (2 * K.pi)) := by
  let z := k * (2 * K.pi)
  let g := (a.b.ledger v).graze
  have aux (u r φ) : g.x u r (φ + z) = g.x u r φ ∧
      g.ζ u r (φ + z) = g.ζ u r φ ∧ g.a u (φ + z) = g.a u φ := by
    have e := ha.fair.turns (vec4 v (u * Calendar.slow) φ r) k hk
    simpa [Grazing.edits, Grazing.gap, Grazing.yaw, Grazing.bias, Calendar.tag_slow.ne_zero] using e
  constructor
  · rw [iso_deck hk]
    exact .refl _ _
  · intro u r φ; rw [add_zero]; exact (aux u r φ).1
  · intro u r φ; rw [add_zero]; exact (aux u r φ).2.1
  · intro u φ; rw [add_zero]; exact (aux u 0 φ).2.2

/-! ## Orbits -/

variable [Rider] [Grain] {g : Stick}

omit [Grain] in
lemma dome (hp : p.OK) (ha : a.OK p)
    {q : Q K} (hq : q ∈ g.plate.slab 0) (e : Bool) (v : K) {w}
    (gl : Glows g a.b w) :
    physical a.b.hall.s ((bulb g a.b e v).run q) ∈ AxK.polarDom := by
  have sh := gl.shape e v
  let x := (bulb g a.b e v).run q
  have r : |x 2| ≤ 8 := sh.ready.radiusBox (sh.view hq).lat (sh.view hq).label
  have s := spin hp ha
  show 0 < 3 + a.b.hall.s * x 2 ∧ |x 3| < K.pi / 2
  exact ⟨by karith [mul_le_mul_of_nonneg_left (abs_le.mp r).1 s.1.le, s.2],
    (sh.pos hq).latitude.trans_lt (by karith [circle])⟩

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

lemma fleet (hp : p.OK) (tests : Tests p g) (ha : a.OK p)
    {t : Toll} (b : Budget a t) (n : 0 ≤ t.charge) :
    Fleet g a.b (t.charge / 10 ^ 75) := by
  have gl := tests.glows ha
  refine ⟨?_, gl.metric, gl.opposite⟩
  intro e v
  have sh := gl.shape e v
  have lamp := tests.lit ha t b e
  obtain ⟨_, _, bright⟩ := lamp.bright
  refine ⟨by positivity, sh.ready, (spin hp ha).1.ne', ?_, ?_,
    (fun hq => dome hp ha hq e v gl),
    (fun hq => (sh.pos hq).longitude), sh.hol, sh.inj⟩
  · intro q hq
    have k := (bright hq v).seat
    exact ⟨⟨rfl, rfl, rfl, (lamp.fit v).hit⟩, k.pos, k.guide, k.fringe⟩
  · intro q hq
    obtain ⟨_, h⟩ := (bright hq v).seat.pos
    rw [← gl.pos hq]
    exact (h (by simp)).symm

lemma fleet_pair (hp : p.OK) (tests : Tests p g) (ha : a.OK p) (ha' : a'.OK p) :
    ∃ h, Fleet g a.b h ∧ Fleet g a'.b h := by
  let t : Toll := ⟨max (max (10 ^ 99 * cost a) (10 ^ 99 * cost a')) 0, 0, 0, 0⟩
  have tn : 0 ≤ t.charge := le_max_right _ _
  exact ⟨_, fleet hp tests ha ⟨le_max_of_le_left (le_max_left _ _), le_rfl, le_rfl⟩ tn,
    fleet hp tests ha' ⟨le_max_of_le_left (le_max_right _ _), le_rfl, le_rfl⟩ tn⟩

theorem orbital [LensTheory] [ShootAPI] [AxK.Theory] [MatchAPI]
    (hp : p.OK) (t : Tests p g) : Orbital p g := by
  constructor
  · intro a ha
    obtain ⟨_, f, _⟩ := fleet_pair hp t ha ha
    exact f.follows (t.chimes ha ha rfl) (sym_deck ha)
  · intro a a' ha ha' eq
    obtain ⟨_, f, f'⟩ := fleet_pair hp t ha ha'
    exact f.repeats f' (t.chimes ha ha' eq) (by rw [ha.hall, ha'.hall])

end

/-! ## Assembly of orbital rules -/

theorem provide [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [Grain] [Tube]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [Geod.Theory] [Geod.LensTheory] [AxK.Theory] :
    OrbitalTheory where
  orbital hp t := Drape.orbital hp t

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Bridge.Drape.provide

/-!
# Dressing tools

Here a few general tools, including width and rendering.
-/

open Ultra ZoomCalc DSL Silo Stave Stage
open scoped Matrix

open Lantern Veil Lens

variable [Zoom]

/-! ## Fading -/

abbrev fades := Set.Icc (0 : K) 1

lemma fades_zero : (0 : K) ∈ fades := ⟨le_rfl, zero_le_one⟩

lemma fades_one : (1 : K) ∈ fades := ⟨zero_le_one, le_rfl⟩

lemma fades_mul {x y : K} (hx : x ∈ fades) (hy : y ∈ fades) : x * y ∈ fades :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

lemma fades_inv {x : K} (hx : x ∈ fades) : 1 - x ∈ fades :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

lemma parts {x y : K} (hx : x ∈ fades) (h : 0 < x * y) : 0 < x ∧ 0 < y :=
  (mul_pos_iff.mp h).resolve_right fun p => p.1.not_ge hx.1

lemma fades_price {x : K} (hx : x ∈ fades) : Price 0 x := Price.one.of_le hx.1 hx.2

open ZoomCalc.K.smoothTransition

lemma sig_fade (x : K) : x.smoothTransition ∈ fades := ⟨nonneg x, le_one x⟩

lemma sig_pos {x : K} (h : 0 < x.smoothTransition) : 0 < x :=
  lt_of_not_ge fun e => h.ne' (zero_of_nonpos e)

lemma positive {x : K} (h : Bright x) : 0 < x :=
  let ⟨_, p, l⟩ := h
  lt_of_lt_of_le (by simpa only [map_zero] using (K.real_strictMono p)) l

lemma both_masks {M N : ℝ → Q K → K} (hm : Mask M) (hn : Mask N) : Mask fun r q => M r q * N r q where
  bound h q := fades_mul (hm.bound h q) (hn.bound h q)
  nested h h' b p := by
    obtain ⟨m, n⟩ := parts (hm.bound h' _) p
    rw [hm.nested h h' b m, hn.nested h h' b n, mul_one]

lemma mask_P {v : Veil K} {e f p} (good : Good p e f v) : Mask v.P :=
  both_masks good.L good.G

section
omit [Zoom]

lemma ash : (41 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

lemma tagged : (41.5 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

lemma flag : (42 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

lemma mark : (42.2 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

lemma light : (42.4 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

lemma canvas : (42.6 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

lemma shine : (43 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

end

/-! ## The two longitude windows -/

def midpoint (j : Branch) : K := if j = 0 then -(8 / 5) else (8 / 5)

lemma panel_fade (j : Branch) (z : K) : panel j z ∈ fades :=
  fades_mul (sig_fade _) (sig_fade _)

lemma panel_pos {j} {z : K} (h : 0 < panel j z) : |z - midpoint j| ≤ 2.5 := by
  change 0 < K.smoothTransition (5 - 2 * (z - midpoint j)) *
    K.smoothTransition (5 + 2 * (z - midpoint j)) at h
  obtain ⟨a, b⟩ := parts (sig_fade _) h
  klinear [sig_pos a, sig_pos b]

lemma panel_one {j} {z : K} (h : |z - midpoint j| ≤ 2) : panel j z = 1 := by
  change K.smoothTransition (5 - 2 * (z - midpoint j)) * K.smoothTransition (5 + 2 * (z - midpoint j)) = 1
  rw [one_of_one_le, one_of_one_le, mul_one] <;> klinear [h]

open scoped ZoomCalc.Ferry in
lemma exists_panel (z : K) : ∃ k j, IntK k ∧ panel j (z + k * (2 * K.pi)) = 1 := by
  obtain ⟨k, h, b⟩ := IntK.exists_nearest (z / (2 * K.pi))
  have slim : K.pi ≤ (3.2 : K) := by
    unfold K.pi
    ferry []
    trigbox []
  have e := mul_le_mul_of_nonneg_right b (abs_nonneg (2 * K.pi : K))
  rw [← abs_mul, abs_of_pos (by karith [K.pi_pos] : (0 : K) < 2 * K.pi), sub_mul, div_mul_cancel₀ _ turn_ne,
    sub_eq_add_neg, ← neg_mul] at e
  rcases le_total (z + -k * (2 * K.pi)) 0 with n | n
  · refine ⟨-k, 0, h.neg, panel_one ?_⟩
    change |_ - -(8 / 5)| ≤ 2
    klinear [e, n, slim]
  refine ⟨-k, 1, h.neg, panel_one ?_⟩
  change |_ - (8 / 5)| ≤ 2
  klinear [e, n, slim]

/-! ## Aperture checks -/

lemma shutter_zero : shutter (0 : K) = 0 := zero_of_nonpos (by norm_num)

lemma shutter_one : shutter (1 : K) = 1 := one_of_one_le (by norm_num)

lemma forward_one {x : K} (h : shutter x ≠ 1) : forward x = 1 := by
  have b : 5 * x - 2 < 1 := lt_of_not_ge (fun a => h (one_of_one_le a))
  exact sub_eq_self.mpr (zero_of_nonpos (by karith [b]))

lemma backward_one {x : K} (h : shutter x ≠ 0) : backward x = 1 := by
  have b : 0 < 5 * x - 2 := lt_of_not_ge (fun a => h (zero_of_nonpos a))
  exact one_of_one_le (by karith [b])

lemma slab_width {p : Plate} {q : Q K} (r : p.Ready) (s : q ∈ p.slab 0) : |q 3| ≤ 3 := by
  klinear [s.2, r.startK]

lemma inset {p : Plate} {q : Q K} (s : q ∈ p.slab 0.001) : q ∈ p.slab 0 :=
  ⟨⟨le_trans (by norm_num) s.1.1, s.1.2.trans (by norm_num)⟩, s.2.trans (by norm_num)⟩

section
variable (s : K) {e : Bool} {v : Veil K} {f : Bulb K} {p : Plate} (good : Good p e f v)

include good

lemma through {r} (mr : r ∈ levels) (l : Launch K) {x t y : K}
    (a : x ≤ t) (b : t ≤ y) :
    min (v.P r (dec s e (l, x))) (v.P r (dec s e (l, y))) ≤ v.P r (dec s e (l, t)) := by
  rcases le_total t 0 with h | h
  · exact min_le_of_left_le (good.stretch mr (dec s e (l, x)) t (Set.mem_uIcc.mpr (.inr ⟨a, h⟩)))
  exact min_le_of_right_le (good.stretch mr (dec s e (l, y)) t (Set.mem_uIcc.mpr (.inl ⟨h, b⟩)))

lemma apertures {h : ℝ} (nh : 0 ≤ h) (r : p.Ready) : (dress s e v f).shot.Aperture h := by
  have m := mask_P good
  have d (l : Launch K) : Monotone (fun t => v.dial (dec s e (l, t))) :=
    good.mono (dec s e (l, 0))
  refine {
    ink := fun a => m.bound ash (dec s e a)
    stretch := fun a _ => good.stretch ash (dec s e a) _
    extend := m.nested ash light (by norm_num)
    extent := ?_
    shine := fun _ => good.L.bound shine _
    canvas := fun _ => m.bound canvas _
    hinge := fun _ => sig_fade _
    light := m.nested light canvas (by norm_num)
    between := through s good canvas
    switch := ?_
    mono := ?_
    plus := fun _ => fades_inv (sig_fade _)
    minus := fun _ => sig_fade _
    antitone := ?_
    monotone := ?_
    guard_plus := fun _ _ => forward_one
    guard_minus := fun _ _ => backward_one
  }
  · intro a ha
    have bd : |a.2| ≤ 3 :=
      slab_width (q := dec s e a) r (inset (good.slab ash (positive ha)))
    exact ((Price.ofNat 3).of_abs_le (bd.trans (le_abs_self _))).mono (neg_nonpos.mpr nh)
  · intro l hl
    obtain ⟨x, y, c, c', a, b⟩ := good.switch (q := dec s e (l, 0)) hl
    exact ⟨x, y, c, c', (congrArg shutter a).trans shutter_zero, (congrArg shutter b).trans shutter_one⟩
  · exact fun {l} _ _ _ h => monotone (sub_le_sub_right (mul_le_mul_of_nonneg_left (d l h) (by norm_num)) _)
  · exact fun l _ _ h => sub_le_sub_left
      (monotone (sub_le_sub_right (mul_le_mul_of_nonneg_left (d l h) (by norm_num)) _)) _
  · exact fun l _ _ h => monotone (sub_le_sub_right (mul_le_mul_of_nonneg_left (d l h) (by norm_num)) _)

end

/-! ## Widths -/

section
variable {A R : Type} [Sub A] [Prices A] [Arcs A] [Reps A R]
  {h : ℝ} {f g : A → K}

lemma wide_mul (hf : UniformZ h f) (hg : UniformZ h g) :
    UniformZ h (fun a => f a * g a) :=
  ⟨hf.lifts.mul hg.lifts, fun x => (hf.hol x).mul (hg.hol x)⟩

lemma wide_sub_const (hf : UniformZ h f) (k : K) :
    UniformZ h (fun a => k - f a) :=
  ⟨(LiftsOn.const _).sub hf.lifts, fun x => (Hol.const _).sub (hf.hol x)⟩

end

variable {w h : ℝ}

lemma wide_P {m : K → Veil K} (hm : Wide h m) {r} (hr : r ∈ levels) :
    UniformZ h (fun z : K × Q K => (m z.1).P r z.2) :=
  wide_mul (hm.L hr) (hm.G hr)

lemma sign_price (e) : Price 0 (Wing.sign e : K) := by
  cases e
  · exact Price.one
  · exact Price.one.neg

lemma dec_high {s : K} (hs : Low (w - h) s) (l : h ≤ w) (e : Bool)
    {a : Coord K} (ha : High w a) : High h (dec s e a) := by
  apply high_pi_iff.mpr
  intro i; fin_cases i
  · exact (((sign_price e).mul (Price.ofNat 27).sqrt).mul_high (ha.fst.apply 0)).mono (by linarith)
  · exact ((sign_price e).mul_high (ha.fst.apply 1)).mono (by linarith)
  · exact (((Price.ofNat 3).sqrt.mul_high (ha.fst.apply 2)).div hs).mono (by linarith)
  · exact ha.snd.mono l

/-- Width fee for masks etc. when decoding: cover the cost of
inverting the scaling. -/
lemma cut_in {s : K} (hs : Low (w - h) s) (l : h ≤ w) (e)
    {f : K × Q K → K} (hf : UniformZ h f) :
    UniformZ w (fun z : K × Coord K => f (z.1, dec s e z.2)) := by
  refine ⟨hf.lifts.comp ?_ (fun _ _ => trivial), fun z => (hf.hol (z.1, dec s e z.2)).comp ?_ ?_⟩
  · obtain ⟨t, hr⟩ := exists_reads s
    exact ⟨fun z => (z.1, dec t e z.2), fun _ _ _ hx => hx.fst.pair (dec_reads e hr hs.ne_zero hx.snd)⟩
  · exact fun _ hx _ => hx.fst.pair (dec_arc _ _ hx.snd)
  · intro y (hy : High w (y - z))
    refine high_prod_iff.mpr ⟨hy.fst.mono l, ?_⟩
    change High h (dec _ _ y.2 - dec _ _ z.2)
    rw [show y.2 = (y - z).2 + z.2 from (sub_add_cancel ..).symm, dec_add, add_sub_cancel_right]
    exact dec_high hs l e hy.snd

lemma launch {f : K × Coord K → K} (hf : UniformZ w f) :
    UniformZ w (fun z : K × Launch K => f (z.1, z.2, 0)) := by
  refine ⟨hf.lifts.comp (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd (.const _))) (fun _ _ => trivial),
    fun z => (hf.hol (z.1, z.2, 0)).comp (.pair Hol.id.fst (.pair Hol.id.snd (.const _))) ?_⟩
  intro y (hy : High w (y - z))
  refine high_prod_iff.mpr ⟨hy.fst, high_prod_iff.mpr ⟨hy.snd, ?_⟩⟩
  simp

lemma dial_cut [ElemTheory] [ArcTheory] {f : K × Q K → K} (hf : UniformZ w f)
    (h : ∀ x, f x ∈ fades) {k : K} (hk : Price 0 k) (c : K) :
    UniformZ w (fun x => K.smoothTransition (k * f x - c)) := by
  refine ⟨(((LiftsOn.const k).mul hf.lifts).sub (.const _)).smoothTransition, fun x =>
    (hol_smoothTransition (k * f x - c)).comp (((Hol.const k).mul (hf.hol x)).sub (.const _)) ?_⟩
  intro y hy
  have d := (hf.hol x).mapsTo_disc (fun z _ => fades_price (h z)) hy
  change High 0 (_ - _)
  rw [sub_sub_sub_cancel_right, ← mul_sub]
  simpa using hk.mul_high d

lemma panel_wide [ElemTheory] (hw : 0 ≤ w) (j : Branch) :
    UniformZ w (fun z : K × Q K => panel j (z.2 1)) := by
  let f := fun z : K × Q K => 2 * (z.2 1 - midpoint j)
  have hf : Lifts f :=
    (LiftsOn.const _).mul ((LiftsOn.id.snd.apply 1).sub (.const _))
  refine ⟨(((LiftsOn.const 5).sub hf).smoothTransition).mul
    (((LiftsOn.const 5).add hf).smoothTransition), fun x => ?_⟩
  have h : Hol f (disc w x) :=
    (Hol.const _).mul ((Hol.id.snd.apply 1).sub (.const _))
  have d {y} (hy : y ∈ disc w x) : High 0 (f y - f x) := by
    dsimp [f]
    rw [← mul_sub, sub_sub_sub_cancel_right]
    simpa using (Price.ofNat 2).mul_high (((show High w (y - x) from hy).snd.apply 1).mono hw)
  refine ((hol_smoothTransition (5 - f x)).comp ((Hol.const _).sub h) ?_).mul
    ((hol_smoothTransition (5 + f x)).comp ((Hol.const _).add h) ?_)
  · intro y hy
    change High 0 (_ - _)
    rw [sub_sub_sub_cancel_left, ← neg_sub]
    exact (d hy).neg
  · intro y hy
    change High 0 (_ - _)
    rw [add_sub_add_left_eq_sub]
    exact d hy

/-! ## Rendering -/

lemma panel_reads {x : K} {y : Hy ℝ} (h : Reads x y) (j : Branch) :
    Reads (panel j x) (panel j y) := by
  have c : Reads (midpoint j) (if j = 0 then -(8 / 5) else 8 / 5) := by
    have a : Reads (8 / 5 : K) (8 / 5) := (Reads.ofNat 8).div (.ofNat _) (by norm_num)
    by_cases hj : j = 0
    · simpa [midpoint, hj] using a.neg
    simpa [midpoint, hj] using a
  have d := (Reads.ofNat 2).mul (h.sub c)
  exact ((Reads.ofNat 5).sub d).smoothTransition.mul (((Reads.ofNat 5).add d).smoothTransition)

lemma dress_render {s : K} (e) {v : Veil K} {f : Bulb K} {t : Hy ℝ}
    {u : Hy (Veil ℝ)} {g : Hy (Bulb ℝ)}
    (hs : Reads s t) (ns : s ≠ 0) (hv : v.Render u) (hf : Lantern.Render f g) :
    (dress s e v f).Render (dress t e u g) := by
  have p {r} (hr : r ∈ levels) {a : Coord K} {b : Hy (Coord ℝ)} (h : Reads a b) :
      Reads (v.P r (dec s e a)) (u.P r (dec t e b)) :=
    let x := dec_reads e hs ns h
    (hv.L hr (Set.mem_univ _) x).mul (hv.G hr (Set.mem_univ _) x)
  have d {a : Coord K} {b : Hy (Coord ℝ)} (h : Reads a b) :
      Reads (v.dial (dec s e a)) (u.dial (dec t e b)) :=
    hv.dial (Set.mem_univ _) (dec_reads e hs ns h)
  exact {
    bare := hf.bare
    tag := fun j _ _ _ ha =>
      (p tagged ha).mul (panel_reads ((dec_reads e hs ns ha).apply 1) j)
    ink := fun _ _ _ ha => p ash ha
    light := fun _ _ _ ha => p light ha
    flag := fun _ _ _ ha => p flag ha
    canvas := fun _ _ _ ha => p canvas ha
    hinge := fun _ _ _ ha => (((Reads.ofNat 5).mul (d ha)).sub (.ofNat 2)).smoothTransition
    plus := fun _ _ _ ha => Reads.one.sub
      ((((Reads.ofNat 10).mul (d ha)).sub ((Reads.ofNat 13).div (.ofNat 2) (by norm_num))).smoothTransition)
    minus := fun _ _ _ ha =>
      (((Reads.ofNat 10).mul (d ha)).sub ((Reads.ofNat 5).div (.ofNat 2) (by norm_num))).smoothTransition
    shine := fun _ _ _ ha => hv.L shine (Set.mem_univ _) (dec_reads e hs ns (ha.pair .zero))
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape
