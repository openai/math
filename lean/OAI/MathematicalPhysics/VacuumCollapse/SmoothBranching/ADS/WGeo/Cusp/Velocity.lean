module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Fold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Light

/-! # Optical readings on radial probes II: velocity

ADS hgeo. Velocity for a single narrow beacon. Shift a radial needle,
then differentiate. In particular:

* `Run.rate`: velocity along the ray, to first order.
* `Run.tilt`: vertical velocity on the sphere (inside the crease),
  resolved in terms of the smoothed sign.
* `Run.exterior_tilt`: exterior estimate holding even after dividing
  by distance in height from the pole.

Also study the function spaces this calculation leads us to. A `Ridge`
is a profile on the sphere shaped like a wedge in height up to first
order error and holomorphic at the same scale. This implies global
gradient bounds.

A `Film` has more: exactly affine off the crease and modeled (to second
order) near the crease by some convex smoothing of the wedge (with a
minus sign). We extend beyond the height interval, deduce conormal
properties, and calculate the variation of the slope. The convexity
tells us a sign for the leading-order bend; this avoids estimating
how quickly the tails decay for the variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Pack Wave.Mem ZoomCalc

open Light Dial

variable [Zoom] {r m : ℝ} {ℓ : K} {p : Beacon} {U V : Screen}

/-! ## First-order estimates -/

theorem Run.Exchange.motion [ArcTheory] [IntegrationTheory] [ElemTheory] [KIPTheory]
    [ShutterTheory] {h : Run r 0 ℓ p U V} {t u t' u' : Toss} {x y : KC}
    (a : h.Exchange t u x) (b : h.Exchange t' u' y)
    (ht : Price r (t'-t)) (hu : Price r (u'-u)) :
    Price r (y-x) := by
  refine b.leading₀.sub_trans (Price.sub_trans ?_ a.leading₀.sub_symm)
  simp only [Beacon.flat, ← sub_smul]
  rw [sub_sub_sub_comm]
  exact psr ((a.first.safe.lip h.pitch.r_pos (Beacon.base_sub ht)).sub
    (a.second.safe.lip h.pitch.r_pos (Beacon.base_sub hu))) (h.bra.kip h.ket)

theorem needle_step (n : KS2) {y z : Sky} (hy : Price r (y-z)) :
    Price r (needle n y - needle n z) := by
  rw [needle_eq, needle_eq, quill, quill, Prod.mk_sub_mk, sub_self, ← free_spBoost.sub_left]
  exact .pair .zero (by simpa only [add_zero] using free_spBoost.price hy (Light.point n).exact.price)

theorem waver_needle (n : KS2) {y : K → Sky} (hy : Drift r y) :
    Waver r (fun t => needle n (y t)) where
  arc := by
    simp only [needle_eq]
    exact .pair (.const _) (free_spBoost.arc hy.arc (.const _))
  high t ht :=
    let ⟨s,hs,h⟩ := hy.high ht
    ⟨s,hs,needle_step n h⟩

abbrev Beacon.day (p : Beacon) := p.land 0

theorem af_one (p : Beacon) (ℓ : K) (U V : Screen) (L : K) (Z : Zond) :
    p.af ℓ U V L 1 Z = afOpt L (p.wave ℓ U) (p.wave ℓ V) Z := by
  rw [Beacon.af, probe, inv_one, one_smul]

def speed (x : Rad) (n : KS2) (y : Sky) :=
  -difZ (ray x n) 0 y

namespace Run

theorem day (h : Run r m ℓ p U V) : Show r m ℓ p.day U V := h.land .zero

variable [ArcTheory] (h : Run r 0 ℓ p U U)
include h

omit [ArcTheory] in
theorem free₀ (n : KS2) : p.Free 1 (needle n 0) := by
  rw [needle_zero, ← Beacon.land_send p 0]
  exact h.day.free₀ (arrow_ray n)

theorem free (n : KS2) {y : Sky} (hy : Price r y) : p.Free 1 (needle n y) := by
  exact (h.free₀ n).move h.valid ((needle_step n (by rwa [sub_zero])).high h.pitch.r_pos)

variable [ShutterTheory]

theorem hol (n : KS2) : Hol (ray (p.wave ℓ U) n) (disc r 0) := by
  intro y ay my
  have hi (t : K) (ht : t ∈ delta) : High r (y t) := by
    simpa only [mem_disc, sub_zero] using my ht
  have g : Drift r y := ⟨ay, fun ht => (hi _ ht).sub (hi _ zero_mem_delta)⟩
  have a := (h.arc_af .zero zero_lt_one (waver_needle n g) (h.free n (hi _ zero_mem_delta).price)).re
  simp only [af_one] at a
  exact a

theorem here (n : KS2) : HolAt (ray (p.wave ℓ U) n) 0 := ⟨r,h.hol n⟩

theorem speed_d (n : KS2) (y : Sky) :
    HasDifZ (ray (p.wave ℓ U) n) 0 y (-speed (p.wave ℓ U) n y) := by
  rw [speed, neg_neg]; exact (h.here n).hasDifZ y

variable [IntegrationTheory] [GenericTheory] [Jensen] [ElemTheory] [KIPTheory]

theorem ray_motion (n : KS2) {y : Sky} (hy : Price r y) :
    Price r (ray (p.wave ℓ U) n y - ray (p.wave ℓ U) n 0) := by
  have i := h.free₀ n
  have a := h.exchange_af .zero zero_lt_one i
  have b := h.exchange_af .zero zero_lt_one (h.free n hy)
  rw [af_one] at a b
  have d : Price r (needle n y - needle n 0) := needle_step n (by rwa [sub_zero])
  have j := Roll.id i.price
  rw [ray, ray, ← KC.sub_re]
  exact (a.motion b
    (((Roll.const ((Price.zero.add (.log _)).sub .one)).flash j).lip h.pitch.r_pos d)
    ((Roll.echo h.valid (.const .one) j).lip h.pitch.r_pos d)).re

theorem price_speed (n : KS2) {y : Sky} (hy : Price 0 y) :
    Price 0 (speed (p.wave ℓ U) n y) := by
  have g := ((h.hol n).sub (.const (ray (p.wave ℓ U) n 0))).price_difZ_disc
    (fun _ hz => h.ray_motion n (by rw [mem_disc, sub_zero] at hz; exact hz.price)) mem_disc_self hy
  rw [((h.speed_d n y).sub (.const _)).difZ, sub_zero] at g
  exact (via g.neg (neg_neg _).symm).mono (by ring_nf; exact le_rfl)

end Run

/-! ## Two scalar shifts -/

def shift (n : KS2) (d : K × K) : Sky := d.1 • n.1 + d.2 • up

theorem shift_zero (n : KS2) : shift n 0 = 0 := by
  simp only [shift, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero]

theorem shift_eq (p : Beacon) (n : KS2) (d : K × K) :
    needle n (shift n d) = p.day.send (arrow n) d := by
  rw [needle_eq]
  change quill (arrow n) _ = (_, (1/2:K) • ((0+_) • arrow n + _))
  have i := spSigma_dir (arrow n)
  rw [arrow_dir] at i
  rw [quill, spBoost, shift, add_spSigma, smul_spSigma, smul_spSigma, i, zero_add]
  rfl

theorem ball_price {s : K} (h : |s| ≤ 1) : Price 0 s :=
  Price.one.of_abs_le (by rwa [abs_one])

theorem sphere_price {m : ℕ} (n : KSph m) : Price 0 n.1 :=
  fun i => ball_price (n.abs_le_one i)

theorem up_price : Price 0 up := by
  intro i; fin_cases i
  · exact .zero
  · exact .zero
  · exact .one

theorem shift_price (n : KS2) {d : K × K} (hd : Price r d) :
    Price r (shift n d) :=
  (psr hd.fst (sphere_price n)).add (psr hd.snd up_price)

theorem shift_d (n : KS2) (d : K × K) :
    HasDifZ (shift n) 0 d (shift n d) :=
  ((HasDifZ.id.fst.smul (.const _)).add (HasDifZ.id.snd.smul (.const _))).congr_value
    (by rw [smul_zero, add_zero, smul_zero, add_zero]; rfl)

/-! ### Real readings -/
namespace Dial.Show

def Image {p : Dial} (h : Show r m ℓ p U U) (s : K) (d : K × K) (x : K) : Prop :=
  ∃ y, h.Reply s d y ∧ y.re = x

variable {p : Dial} {s x : K} {d : K × K}

theorem Reply.image {h : Show r m ℓ p U U} {x : KC} (i : h.Reply s d x) : h.Image s d x.re :=
  ⟨_,i,rfl⟩

namespace Image

theorem range {h : Show r m ℓ p U U} (i : h.Image s d x) : |s| ≤ 1 :=
  let ⟨_,i,_⟩ := i; i.range

variable [ShutterTheory]

theorem uniq {h : Show r m ℓ p U U} (i : h.Image s d x) {y : K} (j : h.Image s d y) : x = y := by
  obtain ⟨_,i,rfl⟩ := i
  obtain ⟨_,j,rfl⟩ := j
  rw [i.uniq j]

variable [ArcTheory]

theorem affine {h : Show r 0 ℓ p U U} (i : h.Image s d x) (o : Outer r s)
    {a b : K} (j : h.Image 1 d a) (k : h.Image (1/2) d b) :
    x = chord s a b := by
  obtain ⟨_,i,rfl⟩ := i
  obtain ⟨_,j,rfl⟩ := j
  obtain ⟨_,k,rfl⟩ := k
  rw [i.affine o j k, chord, KC.add_re, KC.smul_re, KC.sub_re]
  rfl

variable [ElemTheory] [IntegrationTheory]

theorem leading {h : Show r m ℓ p U U} (i : h.Image s 0 x) (hs : 0 ≤ s) :
    Price (r - 10*(10^50*m))
      (x - p.plain s 0 * (flux (p.wave ℓ U) (p.wave ℓ U)).re) := by
  obtain ⟨_,i,rfl⟩ := i
  simpa only [KC.sub_re, KC.smul_re] using (i.leading hs).re

end Image
end Dial.Show

def Beacon.load (p : Beacon) (U : Screen) := p.f * (kip2 U U).re

namespace Run

theorem load [IntegrationTheory] [KIPTheory] (h : Run r 0 ℓ p U U) :
    Price 0 (p.load U) :=
  pml h.valid.freq.price (h.ket.kip h.bra).re

theorem load_err [ArcTheory] [IntegrationTheory] [ShutterTheory] (h : Run r 0 ℓ p U U) :
    Price r ((flux (p.wave ℓ U) (p.wave ℓ U)).re - p.load U) := by
  simpa only [KC.sub_re, KC.smul_re, Beacon.load, mul_zero, sub_zero] using h.energy.re

end Run

namespace Dial

variable {p : Dial} {s x y : K} {d : K × K}

/-- Inner wave term as a function of shifts. -/
def chirp (p : Dial) (ℓ : K) (U : Screen) (s : K) (d : K × K) :=
  let A := s / ℓ
  let B := 2*p.pole/ℓ
  (ℓ*p.cusp) * (p.sway U (A + B*d.2) - p.sway U 0)

namespace Show

variable (h : Show r 0 ℓ p U U)
include h

theorem chirp_eq [QuadTheory] :
    p.chirp ℓ U s d =
      (p.bend ℓ U U (s+2*p.pole*d.2)).re - (p.bend ℓ U U 0).re := by
  simp only [chirp, h.sway_eq, bend, KC.smul_re]
  rw [zero_div, add_div, div_mul_eq_mul_div]
  karith

variable [IntegrationTheory] [PhaseTheory] [QuadTheory]

theorem chirp_hol (s : K) : Hol (p.chirp ℓ U s) (disc r 0) := by
  refine .mul (.const _) (.sub ((h.sway_hol (s / ℓ)).comp
    (.add (.const _) (.mul (.const _) Hol.id.snd)) ?_) (.const _))
  intro d hd
  rw [mem_disc, sub_zero] at hd
  rw [mem_disc, add_sub_cancel_left, div_mul_eq_mul_div]
  simpa only [zero_add, sub_self] using
    ((pml (.ofNat _) h.pole).mul_high hd.snd).div h.pitch.price.low

theorem chirp_d [GenericTheory] [ArcTheory] (s : K) (d : K × K) :
    HasDifZ (p.chirp ℓ U s) 0 d (p.wind 0 * p.hum U (s/ℓ) * d.2) := by
  have a := (HasDifZ.const (s/ℓ)).add
    ((HasDifZ.const (2*p.pole/ℓ)).mul (HasDifZ.id (x:=0) (v:=d)).snd)
  have b := a.comp (g:=p.sway U) ⟨_,h.sway_hol _⟩
  have c := (HasDifZ.const (ℓ*p.cusp)).mul (b.sub (.const (p.sway U 0)))
  have e := (h.sway_d (s/ℓ)).dir_smul (2*p.pole/ℓ*d.2)
  rw [smul_eq_mul, mul_one, smul_eq_mul] at e
  refine c.congr_value ?_
  simp only [Prod.snd_zero, mul_zero, zero_mul, zero_add, add_zero, sub_zero, e.difZ, h.wind_zero]
  have hn := h.pitch.pos.ne'
  field_simp

end Show

namespace Show.Image

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [ShutterTheory] [KIPTheory]
    {h : Show r 0 ℓ p U U}

theorem exterior (o : Outer r s) (i : h.Image s 0 y) (j : h.Image s d x) :
    Price (2*r) (x-y + p.load U * (p.rate s * d.1 + p.wind s * d.2)) := by
  obtain ⟨_,i,rfl⟩ := i
  obtain ⟨_,j,rfl⟩ := j
  simpa only [KC.add_re, KC.sub_re, KC.smul_re, Beacon.load, mul_right_comm p.f _ (kip2 U U).re]
    using (Reply.exterior o i j).re

variable [QuadTheory] [PhaseTheory]

theorem interior (hs : Price r s) (i : h.Image 0 0 y) (j : h.Image s d x) :
    Price (2*r) (x-y + p.load U * (p.equator * d.1) + p.chirp ℓ U s d) := by
  obtain ⟨_,i,rfl⟩ := i
  obtain ⟨_,j,rfl⟩ := j
  rw [h.chirp_eq]
  simpa only [KC.add_re, KC.sub_re, KC.smul_re, Beacon.load, mul_right_comm p.f _ (kip2 U U).re]
    using (Reply.interior hs i j).re

theorem scaled (i : h.Image 0 0 y) {t : K} (ht : Price 0 t) (j : h.Image (ℓ*t) 0 x) :
    Price r ((x-y)/ℓ + p.cusp*(p.sway U t - p.sway U 0)) := by
  obtain ⟨_,i,rfl⟩ := i
  obtain ⟨_,j,rfl⟩ := j
  rw [div_eq_inv_mul, h.sway_eq, ← mul_sub, ← mul_assoc]
  simpa only [KC.add_re, KC.sub_re, KC.smul_re] using (i.scaled ht j).re

end Show.Image
end Dial

omit [Zoom] in
theorem disc_price {A : Type} [AddCommGroup A] [Prices A] {x : A} (hx : x ∈ disc r 0) :
    Price r x := by
  rw [mem_disc, sub_zero] at hx; exact hx.price

theorem dif_pay [ArcTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {f : A → K} {a : A} {v : K}
    (hf : Hol f (disc r 0)) (dv : HasDifZ f 0 a v)
    (ha : Price 0 a) (hp : ∀ x ∈ disc r 0, Price (2*r) (f x)) :
    Price r v := by
  have g := hf.price_difZ_disc hp mem_disc_self ha
  rwa [dv.difZ, add_zero, two_mul, add_sub_cancel_right] at g

namespace Run

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Jensen]

theorem film (h : Run r m ℓ p U U) (n : KS2) {d : K × K} (hd : Price r d) :
    h.day.Image (n.1 2) d (ray (p.wave ℓ U) n (shift n d)) := by
  rw [ray, shift_eq p]
  exact (h.land_reply .zero n hd).image

theorem still (h : Run r m ℓ p U U) (n : KS2) :
    h.day.Image (n.1 2) 0 (ray (p.wave ℓ U) n 0) := by
  rw [← shift_zero n]
  exact h.film n .zero

end Run

abbrev mer := KS2.longitude 0

theorem mer_z {s : K} (hs : |s| ≤ 1) : (mer s).1 2 = s := KS2.longitude_z _ hs

theorem mer_up : (mer 1).1 = up := by
  rw [mer, KS2.longitude_val _ _ (by rw [abs_one]), one_pow, sub_self, K.sqrt_zero,
    zero_mul, zero_mul, up]

theorem has_chord {A : Type} [Add A] [SMul K A] {x v : A} {f g : A → K} {a b : K}
    (df : HasDifZ f x v a) (dg : HasDifZ g x v b) (s : K) :
    HasDifZ (fun x => chord s (f x) (g x)) x v (chord s a b) :=
  (df.add ((HasDifZ.const (2*(1-s))).mul (dg.sub df))).congr_value
    (by rw [zero_mul, zero_add]; rfl)

namespace Run

variable [ArcTheory] [ShutterTheory] (h : Run r 0 ℓ p U U)
include h

theorem shift_hol (n : KS2) : Hol (fun d => ray (p.wave ℓ U) n (shift n d)) (disc r 0) :=
  (h.hol n).comp
    (.add (.smul Hol.id.fst (.const _)) (.smul Hol.id.snd (.const _))) (by
      intro d hd
      rw [mem_disc, sub_zero] at *
      obtain ⟨s,hs,g⟩ := hd
      exact ⟨s,hs,shift_price n g⟩)

theorem shift_speed (n : KS2) (d : K × K) :
    HasDifZ (fun d => ray (p.wave ℓ U) n (shift n d)) 0 d
      (-speed (p.wave ℓ U) n (shift n d)) := by
  have a := (shift_d n d).comp (g:=ray (p.wave ℓ U) n) (by rw [shift_zero]; exact h.here n)
  rw [speed, neg_neg]; rwa [shift_zero] at a

variable [IntegrationTheory] [GenericTheory] [Jensen] {n : KS2} {d : K × K}

omit [ShutterTheory] in
theorem mer_image {s : K} (hs : |s| ≤ 1) (hd : Price r d) :
    h.day.Image s d (ray (p.wave ℓ U) (mer s) (shift (mer s) d)) := by
  simpa only [mer_z hs] using h.film (mer s) hd

theorem affine (o : Outer r (n.1 2)) (d : K × K) :
    speed (p.wave ℓ U) n (shift n d) =
      chord (n.1 2) (speed (p.wave ℓ U) (mer 1) (shift (mer 1) d))
        (speed (p.wave ℓ U) (mer (1/2)) (shift (mer (1/2)) d)) := by
  have f := h.shift_speed n d
  have g := has_chord (h.shift_speed (mer 1) d) (h.shift_speed (mer (1/2)) d) (n.1 2)
  replace g := g.congr (Filter.eventually_of_mem (disc_mem_nhdsZ r)
    (fun _ hd => ((h.film n (disc_price hd)).affine o
      (h.mer_image (by rw [abs_one]) (disc_price hd))
      (h.mer_image (by norm_num) (disc_price hd))).symm))
  have e := f.difZ.symm.trans g.difZ
  simp only [chord, smul_eq_mul] at e ⊢
  karith [e]

variable [ElemTheory] [KIPTheory]

theorem exterior (o : Outer r (n.1 2)) (hd : Price 0 d) :
    Price r (speed (p.wave ℓ U) n (shift n d) -
      p.load U * (p.day.rate (n.1 2)*d.1 + p.day.wind (n.1 2)*d.2)) := by
  apply Price.sub_symm
  apply dif_pay _ _ hd (fun _ hx => Show.Image.exterior o (h.still n) (h.film n (disc_price hx)))
  · exact ((h.shift_hol n).sub (.const _)).add (.mul (.const _)
      (.add (.mul (.const _) Hol.id.fst) (.mul (.const _) Hol.id.snd)))
  · refine (((h.shift_speed n d).sub (.const _)).add (.mul (.const _)
      (.add (.mul (.const _) HasDifZ.id.fst) (.mul (.const _) HasDifZ.id.snd)))).congr_value ?_
    simp only [neg_zero, zero_mul, zero_add, sub_eq_neg_add]
    rfl

omit [IntegrationTheory] [GenericTheory] [Jensen] [ElemTheory] [KIPTheory] in
/-- Pole error tilted by `s`. -/
theorem exterior_pole (s : K) :
    speed (p.wave ℓ U) (mer 1) (shift (mer 1) (-s,1)) =
      (1-s) * speed (p.wave ℓ U) (mer 1) (shift (mer 1) (1,0)) := by
  rw [shift, mer_up, ← add_smul, add_comm (-s), ← sub_eq_add_neg,
    speed, (h.here _).difZ_dir_smul, shift, mer_up, one_smul, zero_smul, add_zero, speed,
    smul_eq_mul, mul_neg]

theorem exterior_tilt (o : Outer r (n.1 2)) (hlt : n.1 2 < 1) :
    Price r (speed (p.wave ℓ U) n (shift n (-n.1 2,1)) / (1 - n.1 2)
      - p.load U * (p.day.pole + p.day.rate (n.1 2))) := by
  have e := mer_z (s:=1) (by rw [abs_one])
  have f := mer_z (s:=1/2) (by norm_num)
  have hs := sphere_price n 2
  have a := h.exterior (n:=mer 1) (by rw [e]; exact .one h.pitch.r_pos) (Price.one.pair .zero)
  have b := h.exterior (n:=mer (1/2)) (by rw [f]; exact .half h.pitch.r_pos) (hs.neg.pair .one)
  rw [e] at a
  rw [f] at b
  rw [h.affine o, chord, h.exterior_pole, smul_eq_mul, mul_right_comm (2:K),
    add_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hlt.ne'),
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr hlt.ne')]
  apply via (a.add (pml (show Price 0 (2:K) from .ofNat _) (b.sub (pml (Price.one.sub hs) a))))
  simp only [rate, wind]
  karith

variable [PhaseTheory] [QuadTheory]

theorem interior (hs : Price r (n.1 2)) (hd : Price 0 d) :
    Price r (speed (p.wave ℓ U) n (shift n d) -
      (p.load U * (p.day.equator*d.1) + p.day.wind 0 * p.day.hum U (n.1 2 / ℓ)*d.2)) := by
  have i := h.mer_image (s:=0) (by norm_num) Price.zero
  apply Price.sub_symm
  apply dif_pay _ _ hd (fun _ hx => Show.Image.interior hs i (h.film n (disc_price hx)))
  · exact (((h.shift_hol n).sub (.const _)).add (.mul (.const _)
      (.mul (.const _) Hol.id.fst))).add (h.day.chirp_hol _)
  · refine ((((h.shift_speed n d).sub (.const _)).add (.mul (.const _)
      (.mul (.const _) HasDifZ.id.fst))).add (h.day.chirp_d _ _)).congr_value ?_
    simp only [neg_zero, zero_mul, zero_add, sub_eq_neg_add, add_assoc]
    rfl

theorem rate (hs : 0 ≤ n.1 2) :
    Price r (speed (p.wave ℓ U) n n.1 - p.load U * p.day.rate (n.1 2)) := by
  have e : shift n (1,0) = n.1 := by rw [shift, one_smul, zero_smul, add_zero]
  by_cases hc : Price r (n.1 2)
  · have g := h.interior hc (Price.one.pair .zero)
    simp only [e, mul_one, mul_zero, add_zero] at g
    rw [Dial.rate, mul_add, ← sub_sub]
    exact g.sub (pml h.load (pml (h.day.pole.sub h.day.equator) hc))
  · simpa only [e, mul_one, mul_zero, add_zero] using h.exterior ⟨hs,hc⟩ (Price.one.pair .zero)

theorem tilt (hs : Price r (n.1 2)) :
    Price r (speed (p.wave ℓ U) n (shift n (-n.1 2,1)) -
      p.day.wind 0 * p.day.hum U (n.1 2 / ℓ)) := by
  have g := h.interior hs ((sphere_price n 2).neg.pair .one)
  simp only [mul_one] at g
  exact g.sub_trans (by rw [add_sub_cancel_right]; exact pml h.load (pml h.day.equator hs.neg))

end Run

/-! ## Profiles with angular width

On the sphere we will encounter ridges with holomorphic crease resolution.
Record consequences of coarse shape together with angular width, notably
global gradient prices. Also record a class of more resolved profiles
(with explicit crease model).
-/

abbrev Profile := KS2 → K

structure Ridge (r : ℝ) (f : Profile) (A B : K) : Prop where
  scale : 0 < r
  reg : RegularZ r f Set.univ
  even (n) : f (-n) = f n
  a : Price 0 A
  b : Price 0 B
  top (n : KS2) : 0 ≤ n.1 2 → Price r (f n - (A - B * n.1 2))

variable {f : Profile} {A B : K}

namespace Ridge

theorem lead (h : Ridge r f A B) (n : KS2) :
    Price r (f n - (A - B * |n.1 2|)) := by
  rcases le_total 0 (n.1 2) with u|u
  · rw [abs_of_nonneg u]; exact h.top n u
  rw [← h.even n, abs_of_nonpos u]; exact h.top (-n) (neg_nonneg.mpr u)

theorem price (h : Ridge r f A B) : Price 0 f :=
  fun n => via (((h.lead n).mono h.scale.le).add (h.a.sub (pml h.b (sphere_price n 2).abs)))
    (sub_add_cancel ..).symm

theorem move (h : Ridge r f A B) {m n : KS2} (g : Price r (n.1 2 - m.1 2)) :
    Price r (f n - f m) :=
  (h.lead n).sub_trans ((via (pml h.b (pabs g).sub_symm)
    (by rw [sub_sub_sub_cancel_left, mul_sub])).sub_trans (h.lead m).sub_symm)

theorem sub {g : Profile} {A' B' : K}
    (h : Ridge r f A B) (k : Ridge r g A' B') : Ridge r (f-g) (A-A') (B-B') :=
  ⟨h.scale, h.reg.sub k.reg, fun n => congrArg₂ (· - ·) (h.even n) (k.even n),
   h.a.sub k.a, h.b.sub k.b, fun n hn => via ((h.top _ hn).sub (k.top _ hn)) (by
    rw [Pi.sub_apply]; karith)⟩

theorem mer_center (h : Ridge r f A B) : Price r (f (mer 0) - A) := by
  simpa only [mer_z (s:=0) (by norm_num), abs_zero, mul_zero, sub_zero] using h.lead (mer 0)

theorem grad [ArcTheory] [KGeom] (h : Ridge r f A B) : Price 0 (KS2.grad f) := by
  intro n
  have hf := h.reg.hol n (Set.mem_univ _)
  have m := (tightZ_toSph 2).mapsTo h.scale.le _ (exactPrice_ksph_val n)
  rw [KSph.toSph_val_self] at m
  have p (i : Fin 3) : Price 0 (kRderiv i f n) := by
    have k := ((hf.pull_ksph h.scale.le).sub (.const (f n))).price_difZ_disc
      (fun _ hx => h.move (High.price (m hx) 2))
      mem_disc_self (price_kRframe i n)
    rwa [((hf.has_kRderiv i).sub (.const _)).difZ, sub_zero, add_zero, sub_self] at k
  have q (i j : Fin 3) := (pml (p i) (sphere_price n j)).sub (pml (p j) (sphere_price n i))
  intro i; fin_cases i
  · exact q 1 2
  · exact q 2 0
  · exact q 0 1

end Ridge

/-! ## Meridian near the crease -/

theorem lifts_mer : Lifts mer :=
  ⟨S2.longitude 0, fun _ _ _ hx => Reads.longitude .zero hx⟩

theorem arc_mer [ElemTheory] {x : K → K} (ax : Arc x) (hx : ∀ t ∈ delta, High 0 (x t)) :
    Arc (fun t => mer (x t)) := by
  have p t ht := KS2.exact_round_inner (hx t ht)
  have a := ((Arc.const 1).sub (ax.pow 2)).sqrt (p 0 zero_mem_delta).low
    (fun t ht => (p t ht).price.sub (p 0 zero_mem_delta).price)
  have b : Arc (fun t => arr3 (K.sqrt (1-x t^2) * K.cos 0)
      (K.sqrt (1-x t^2) * K.sin 0) (x t)) := by
    intro i; fin_cases i
    · exact a.mul (.const _)
    · exact a.mul (.const _)
    · exact ax
  exact b.congr fun _ ht => (KS2.longitude_val _ _ (KS2.equator_abs_lt_one (hx _ ht)).le).symm

theorem mer_hol [ElemTheory] (hr : 0 ≤ r) {z : K} (hz : High 0 z)
    (hf : RegularZ r f Set.univ) :
    Hol (fun x => f (mer x)) (disc r z) := by
  have tiny {x} (hx : x ∈ disc r z) : High 0 x := by
    simpa only [sub_add_cancel] using ((mem_disc.mp hx).mono hr).add hz
  intro x ax mx
  exact hf.hol (mer z) (Set.mem_univ _) (arc_mer ax (fun _ ht => tiny (mx ht)))
    (fun _ ht => KS2.high_longitude_sub (tiny (mx ht)) hz
      (by rw [sub_self]; exact .zero) (mx ht))

theorem localize {t : K} (ht : Price 0 t) {x : K} (hx : x ∈ disc 0 t) : Price 0 x := by
  simpa only [sub_add_cancel] using (mem_disc.mp hx).price.add ht

theorem hol_zoom {g : K → K} (hl : Price r ℓ) {t : K} (h : Hol g (disc r (ℓ*t))) :
    Hol (fun x => g (ℓ*x)) (disc 0 t) := by
  refine h.comp (.mul (.const ℓ) .id) (fun x hx => ?_)
  rw [mem_disc, ← mul_sub]
  simpa only [add_zero] using hl.mul_high (mem_disc.mp hx)

theorem mer_zoom [ElemTheory] (hr : 0 < r) (hl : Price r ℓ) (hf : RegularZ r f Set.univ)
    {t : K} (ht : Price 0 t) :
    Hol (fun x => f (mer (ℓ*x))) (disc 0 t) :=
  hol_zoom hl (mer_hol hr.le ((pmr hl ht).high hr) hf)

theorem zoom_iter [ArcTheory] {g : K → K} {t : K} (h : HolAt g (ℓ*t)) (n : ℕ) :
    iterZ n (fun x => g (ℓ*x)) t 1 = ℓ^n * iterZ n g (ℓ*t) 1 := by
  rw [iterZ_change (P:=fun x => ℓ*x) (w:=fun _ => ℓ • (1 : K)) (by
    intro _ _ _; rw [Pi.one_apply]; simp only [smul_eq_mul]; karith)]
  exact h.iterZ_dir_const_smul ℓ 1

theorem propagate [ArcTheory] {f g : K → K} {t : K} (ht : Price 0 t)
    (hf : Hol f (disc 0 t)) (hg : Hol g (disc 0 t)) (e : ∀ x, Price 0 x → Price r (f x - g x))
    (n : ℕ) :
    Price r (iterZ n f t 1 - iterZ n g t 1) := by
  have k := (hf.sub hg).price_iterZ_disc' (fun x hx => e _ (localize ht hx)) mem_disc_self n
    (show Price 0 1 from fun _ => Price.one)
  have a : HolAt f t := ⟨_,hf⟩
  rwa [sub_self, mul_zero, add_zero, a.iterZ_sub ⟨_,hg⟩] at k

/-! ## Film -/

structure Film (r : ℝ) (ℓ : K) (f : Profile) (A B : K) (H J : K → K) : Prop
    extends Ridge r f A B where
  pos : 0 < ℓ
  size : ExactPrice r ℓ
  axial {m n : KS2} : m.1 2 = n.1 2 → f m = f n
  chord (n : KS2) : Outer r (n.1 2) →
    f n = chord (n.1 2) (f (mer 1)) (f (mer (1/2)))
  smooth (x) : Hol H (disc 0 x)
  hum (x) : HasDifZ H x 1 (J x)
  positive (x) : 0 ≤ difZ J x 1
  inner {x} : Price 0 x →
    Price r ((f (mer (ℓ*x)) - f (mer 0))/ℓ + (H x - H 0))

def angle (f : Profile) := 2 * (f (mer (1/2)) - f (mer 1))

/-- Exterior extrapolation past the poles. -/
def plate (f : Profile) (z : K) :=
  f (mer |z|) - angle f * max (|z|-1) 0

theorem plate_even (f : Profile) (z : K) : plate f (-z) = plate f z := by
  simp only [plate, abs_neg]

theorem Ridge.angle (h : Ridge r f A B) : Price r (angle f - B) := by
  have hi := h.lead (mer 1)
  have lo := h.lead (mer (1/2))
  rw [mer_z (by rw [abs_one]), abs_one] at hi
  rw [mer_z (by norm_num), abs_of_pos (by norm_num)] at lo
  exact via (pml (show Price 0 (2 : K) from .ofNat _) (lo.sub hi)) (by rw [Cusp.angle]; karith)

variable {H J : K → K} {z : K}

namespace Film

variable (h : Film r ℓ f A B H J)
include h

theorem lifts : Lifts (plate f) :=
  (h.reg.liftsOn.comp (lifts_mer.comp LiftsOn.id.abs (fun _ _ => Set.mem_univ _))
    (fun _ _ => Set.mem_univ _)).sub
    (.mul (.const _) ((LiftsOn.id.abs.sub (.const _)).max (.const _)))

theorem polar (n : KS2) : plate f (n.1 2) = f n := by
  have b := KSph.abs_le_one n 2
  rw [plate, max_eq_right (sub_nonpos.mpr b), mul_zero, sub_zero]
  have e := mer_z (s:= |n.1 2|) (by rwa [abs_abs])
  rcases abs_choice (n.1 2) with g|g
  · exact h.axial (e.trans g)
  · exact (h.axial (n := -n) (e.trans g)).trans (h.even n)

theorem mer_eq (hz : |z| ≤ 1) : plate f z = f (mer z) := by
  simpa only [mer_z hz] using h.polar (mer z)

theorem mer_tiny (hz : Price r z) : plate f z = f (mer z) :=
  h.mer_eq (KS2.equator_abs_lt_one (hz.high h.scale)).le

theorem inner_hol [ElemTheory] (hz : Price r z) :
    Hol (plate f) (disc r z) :=
  (mer_hol h.scale.le (hz.high h.scale) h.reg).congr fun _ hx => (h.mer_tiny (by
    simpa only [sub_add_cancel] using (mem_disc.mp hx).price.add hz)).symm

theorem outside (hz : ¬ Price r z) :
    plate f z = f (mer 1) + angle f * (1 - |z|) := by
  rcases le_total |z| 1 with lt|gt
  · have e := mer_z (s:= |z|) (by rwa [abs_abs])
    have g : Outer r |z| := ⟨abs_nonneg _, by zprice [hz]⟩
    rw [plate, max_eq_right (sub_nonpos.mpr lt), mul_zero, sub_zero,
      h.chord _ (by rwa [e]), e, Cusp.chord, smul_eq_mul, angle]
    karith
  · have e : f (mer |z|) = f (mer 1) := h.axial (by
      rw [mer_z (s:=1) (by rw [abs_one]), mer, KS2.longitude_val', arr3_2,
        min_eq_left (gt.trans (le_max_right ..))])
    rw [plate, e, max_eq_left (sub_nonneg.mpr gt)]
    karith

def orient (z : K) : K := if 0 ≤ z then 1 else -1

theorem wing (hz : ¬ Price r z) :
    ∃ s, s < r ∧ ExactPrice s z ∧ ∀ x ∈ disc s z,
      plate f x = f (mer 1) + angle f * (1 - orient z * x) := by
  obtain ⟨s,hs⟩ := exists_exact (show z ≠ 0 from fun e => hz (e ▸ Price.zero))
  have g := lt_of_not_ge (fun b => hz (hs.price.mono b))
  refine ⟨s,g,hs,fun x hx => ?_⟩
  rw [mem_disc] at hx
  have ex := hs.add hx
  rw [add_sub_cancel] at ex
  rw [h.outside (fun e => g.not_ge (e.le ex.low))]
  rw [orient]
  have a := hx.abs_lt hs.low
  split
  · rename_i hz
    rw [abs_of_nonneg hz] at a
    rw [one_mul, abs_of_nonneg (by karith [(abs_lt.mp a).1])]
  · rename_i hz
    rw [abs_of_neg (not_le.mp hz)] at a
    rw [neg_one_mul, abs_of_neg (by karith [(abs_lt.mp a).2])]

omit h in
private theorem wing_diff (a b c x : K) :
    HasDifZ (fun y => a + b * (1 - c * y)) x 1 (-(c*b)) :=
  (HasDifZ.add (.const a) (.mul (.const b) (.sub (.const 1) (.mul (.const c) .id)))).congr_value (by karith)

theorem wing_d (hz : ¬ Price r z) :
    HasDifZ (plate f) z 1 (-(orient z * angle f)) := by
  obtain ⟨s,_,_,e⟩ := h.wing hz
  refine HasDifZ.congr ?_ (Filter.eventually_of_mem (disc_mem_nhdsZ s) (fun x hx => (e x hx).symm))
  exact wing_diff _ _ _ _

theorem wing_iter [ArcTheory] (hz : ¬ Price r z) (n : ℕ) : iterZ (n+2) (plate f) z 1 = 0 := by
  obtain ⟨s,_,_,e⟩ := h.wing hz
  rw [iterZ_congr (Filter.eventually_of_mem (disc_mem_nhdsZ s) e), iterZ_succ']
  have a (x : K) : HasDifZ (fun y => f (mer 1) + angle f * (1 - orient z * y))
      x 1 (-(orient z * angle f)) :=
    wing_diff _ _ _ _
  simp only [Pi.one_apply, (a _).difZ, iterZ_const_succ]

variable [ElemTheory]

theorem adaptive (z : K) :
    ∃ s ≤ r, Price s z ∧ Hol (plate f) (disc s z) := by
  by_cases hz : Price r z
  · exact ⟨r,le_rfl,hz,h.inner_hol hz⟩
  obtain ⟨s,b,p,e⟩ := h.wing hz
  exact ⟨s,b.le,p.price,
    (Hol.add (.const _) (.mul (.const _) (.sub (.const _) (.mul (.const _) .id)))).congr
      (fun x hx => (e x hx).symm)⟩

theorem regular : RegularZ r (plate f) Set.univ :=
  ⟨h.lifts.restrict _, fun x _ =>
    let ⟨_,b,_,g⟩ := h.adaptive x
    g.mono (disc_anti b)⟩

theorem here (z : K) : HolAt (plate f) z := ⟨r,h.regular.hol _ (Set.mem_univ _)⟩

theorem arc (z : K) : Arc (fun t => plate f (z + (|z| + ℓ)*t)) := by
  obtain ⟨s,b,p,g⟩ := h.adaptive z
  apply g (.add (.const _) (.mul (.const _) .id))
  intro t ht
  rw [mem_disc, add_sub_cancel_left]
  simpa only [add_zero] using (p.abs.add (h.size.price.mono b)).mul_high (show High 0 t from ht)

variable [ArcTheory]

theorem inside (hz : Price r z) (n : ℕ) :
    Price r (ℓ^n * iterZ (n+1) (plate f) z 1 + iterZ n J (z / ℓ) 1) := by
  have ht : Price 0 (z/ℓ) := by simpa only [sub_self] using hz.div h.size.low
  have a := hol_zoom h.size.price
    (h.inner_hol (pmr h.size.price ht))
  have g := propagate ht ((Hol.const ℓ⁻¹).smul (a.sub (.const (f (mer 0)))))
    ((Hol.const (H 0)).sub (h.smooth _)) (r:=r) (fun x hx => by
      rw [h.mer_tiny (pmr h.size.price hx), smul_eq_mul, ← div_eq_inv_mul, ← neg_sub _ (H 0), sub_neg_eq_add]
      exact h.inner hx) (n+1)
  have b : HolAt (fun x => plate f (ℓ*x)) (z/ℓ) := ⟨_,a⟩
  have c : HolAt H (z/ℓ) := ⟨_,h.smooth _⟩
  have e : iterZ (n+1) H (z/ℓ) 1 = iterZ n J (z/ℓ) 1 := by
    rw [iterZ_succ']
    simp only [Pi.one_apply, (h.hum _).difZ]; rfl
  rwa [(b.sub (.const _)).iterZ_const_smul, b.iterZ_sub (.const _),
    (HolAt.const _).iterZ_sub c, iterZ_const_succ, iterZ_const_succ, sub_zero, zero_sub,
    sub_neg_eq_add, e, smul_eq_mul, zoom_iter (h.here _), mul_div_cancel₀ _ h.pos.ne',
    pow_succ', mul_assoc, inv_mul_cancel_left₀ h.pos.ne'] at g

theorem slope_in (hz : Price r z) :
    Price r (difZ (plate f) z 1 + J (z/ℓ)) := by
  have k := h.inside hz 0
  rwa [pow_zero, one_mul, iterZ_one, iterZ_zero] at k

theorem second_in (hz : Price r z) :
    Price 0 (|iterZ 2 (plate f) z 1| + iterZ 2 (plate f) z 1) := by
  have g := (h.inside hz 1).div h.size.low
  rw [sub_self, pow_one, add_div, mul_div_cancel_left₀ _ h.pos.ne',
    iterZ_one, Pi.one_apply] at g
  rcases le_total (iterZ 2 (plate f) z 1) 0 with a|a
  · rw [abs_of_nonpos a, neg_add_cancel]; exact .zero
  · have p := g.of_abs_le (by
      rw [abs_of_nonneg a]
      exact le_trans (le_add_of_nonneg_right (div_nonneg (h.positive _) h.pos.le)) (le_abs_self _))
    exact p.abs.add p

end Film

def variation (g : K → K) := ∫ᶻ z in (-1)..1, |iterZ 2 g z 1|

namespace Variation

variable {g k : K → K}

private theorem twice (g : K → K) (x : K) :
    iterZ 2 g x 1 = difZ (fun t => difZ g t 1) x 1 := by
  rw [iterZ_succ 1]; simp only [iterZ_one, Pi.one_apply]

theorem atZ (h : RegularZ r g Set.univ) (z : K) : HolAt g z :=
  ⟨r, h.hol z (Set.mem_univ _)⟩

private theorem order : Cart.LE (-1 : K) 1 :=
  fun _ => (show (-1 : K) ≤ 1 by norm_num)

variable [KCartDiff]

theorem lifts (h : RegularZ r g Set.univ) : Lifts (fun z => iterZ 2 g z 1) := by
  simp only [twice]
  exact ((h.difZ_self (.const 1)).difZ_self (.const 1)).liftsOn

variable [ArcTheory] [IntegrationTheory]

theorem integral (h : RegularZ r g Set.univ) :
    ∫ᶻ z in (-1)..1, iterZ 2 g z 1 = difZ g 1 1 - difZ g (-1) 1 := by
  have d := h.difZ_self (.const 1)
  refine integralZ_eq_sub (d.liftsOn.restrict _) ((lifts h).restrict _) (fun z _ => ?_)
  rw [twice]; exact (atZ d z).hasDifZ 1

theorem sub_const [GenericTheory]
    (hg : RegularZ r g Set.univ) (hk : RegularZ r k Set.univ) (c : K) :
    variation (fun z => g z - k z + c) ≤ variation g + variation k := by
  have := boxZ_pos_of_le order
  rw [variation, variation, variation, ← integralZ_add]
  apply integralZ_mono
  · exact ((lifts ((hg.sub hk).add (.const c))).abs.restrict _).integrableZ
  · exact (((lifts hg).abs.add (lifts hk).abs).restrict _).integrableZ
  · intro z _
    rw [((atZ hg z).sub (atZ hk z)).iterZ_add (.const c), (atZ hg z).iterZ_sub (atZ hk z),
      iterZ_const_succ 1, add_zero]
    exact abs_sub _ _

end Variation

theorem Film.bend_cost [ElemTheory] [ArcTheory] [IntegrationTheory] [KCartDiff]
    (h : Film r ℓ f A B H J) :
    Price r (variation (plate f) - 2 * B) := by
  let D x := iterZ 2 (plate f) x 1
  let k x := |D x| + D x
  have out {x} (hx : ¬ Price r x) : k x = 0 := by
    unfold k D; rw [h.wing_iter hx 0, abs_zero, add_zero]
  have price (x : K) : Price 0 (k x) := by
    by_cases hx : Price r x
    · exact h.second_in hx
    rw [out hx]; exact .zero
  have lifts : Lifts k :=
    (Variation.lifts h.regular).abs.add (Variation.lifts h.regular)
  have supp (x : K) (hx : k x ≠ 0) : Price r x :=
    of_not_not (fun c => hx (out c))
  have p : Price r (integralZ (boxZ (-1) 1) k) := by
    rw [← volumeZ_eq_boxZ lifts Variation.order]
    · have d : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
      simpa only [d, Nat.cast_one, one_mul, zero_add] using price_volumeZ lifts price supp
    · intro x hx
      rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)]
      exact abs_le.mp (KS2.equator_abs_lt_one ((supp _ hx).high h.scale)).le
  unfold k D at p
  rw [integralZ_add, Variation.integral h.regular, (h.wing_d (Outer.one h.scale).outside).difZ,
    (h.wing_d (by zprice [h.scale])).difZ, Film.orient, ite_eq_left zero_le_one,
    Film.orient, ite_eq_right (by norm_num)] at p
  exact via (p.add (pml (show Price 0 (2:K) from .ofNat _) h.toRidge.angle))
    (by rw [variation]; karith)

open Ultra

theorem high_bound {b : Budget} {x : K} (hx : High 0 x) : x ≲ₖ[b] 1 :=
  KBound.of_abs_le (hx.abs_lt ExactPrice.one.low).le

theorem Film.conormal [ElemTheory] [ArcTheory] (h : Film r ℓ f A B H J)
    {b : Budget} (hb : B ≲ₖ[b] 1) (n : ℕ)
    (con : ∀ t, (1+|t|)^n * iterZ n J t 1 ≲ₖ[b] 1) (z : K) :
    (|z| + ℓ)^n * iterZ (n+1) (plate f) z 1 ≲ₖ[b] 1 := by
  by_cases hz : Price r z
  · have ht : Price 0 (z/ℓ) := by simpa only [sub_self] using hz.div h.size.low
    have he : (1+|z/ℓ|)*ℓ = |z|+ℓ := by
      rw [add_mul, abs_div, abs_of_pos h.pos, div_mul_cancel₀ _ h.pos.ne', one_mul, add_comm]
    have p := (Price.one.add ht.abs).pow n
    have g := pml (show Price 0 ((1+|z/ℓ|)^n) by simpa using p) (h.inside hz n)
    have a := (high_bound (g.high h.scale)).sub (con (z/ℓ))
    rwa [mul_add, add_sub_cancel_right, ← mul_assoc, ← mul_pow, he] at a
  obtain _|n := n
  · rw [pow_zero, one_mul, iterZ_one, Pi.one_apply, (h.wing_d hz).difZ]
    have k : angle f ≲ₖ[b] 1 := by
      simpa only [sub_add_cancel] using (high_bound (h.toRidge.angle.high h.scale)).add hb
    apply KBound.neg
    rw [Film.orient]
    split
    · rwa [one_mul]
    · rw [neg_one_mul]; exact k.neg
  · rw [h.wing_iter hz n, mul_zero]
    exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
