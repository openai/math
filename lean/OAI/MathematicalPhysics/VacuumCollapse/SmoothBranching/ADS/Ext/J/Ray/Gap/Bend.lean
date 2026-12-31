module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour.Range
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI

/-!
# Resonance separation and markers

Parts:

* Bend: Resonance ticket and bending
* Marks: Label marking (both junctions and emissions)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gap

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Toll

/-!
## Bend: Resonance ticket and bending

A near-zero frequency derivative of a normal-form pilot is phrased without
angles by using differentiated action-space Hamiltonians. We isolate the
arithmetic separation conditions needed to make liftable markers on spatial
action ratios. This file also treats the calculus common to the junction
and emission cases: gradient and curvature of the pilot and estimates in
terms of the quadratic expansion. Finally we establish the geometric
consequences of separation used in building markers.

* `Ticket`: spectral and size bounds on a label `l` at the action `a` and
  smallness of `D`, the frequency pairing. Separation means (among
  other things) that all hard labels with tickets at the same action
  are essentially aligned, and that `D` is transverse to zero when
  moving in direction `l` (bending).
* `bend_of_quadratic`, `bend_of_fast`: ways of deducing bending using
  the leading quadratic on `u`, the numerator of the change of the
  pair of scaled actions in direction `l`.
* `Tag`: a hard ticket near the shell, with a much better near-resonance.
  Under separation we show:
  * The label at such a tag is essentially aligned with the label at
    any tag with sufficiently close spatial actions (`Tag.center`).
  * The displaced spatial actions after a tiny step along that label (and
    normalization) can no longer be close to any tag's (`Tag.finish`).
    Indeed, another tag there would still force essential alignment,
    briefly extending near-resonance for the label, in contradiction
    with bending. We use that near the shell the spatial actions control
    proximity of the time action as well (`rigidity`).
-/

section
open scoped Toll.Pay ZoomCalc.ZMove

open ZoomCalc

open Tour Rotor T.Glide

variable [Zoom] [Request] [Design] [Forecast]

variable {s : Tour} {p : s.Pilot}

/-- Action frequency pairing: derivative of the pilot along the label. -/
def D (p : s.Pilot) (i : s.index) (l a : Actions) : K :=
  difZ (p.ham i) a l

structure Ticket (p : s.Pilot) (g : s.Gate) (i : s.index) (a l : Actions) : Prop where
  zone : s.Zone i 5 a
  axial : IntK (l 1)
  angle : IntK (l 2)
  rot : IntK (l 3)
  spin : Price (-s.spinCost) (l 3)
  gate : g i s.cap (s.lab i a).pitch (l 0, l 1)
  small : Price (s.gy 10) (D p i l a)

structure Separated (p : s.Pilot) (g : s.Gate) : Prop where
  price {i a l} : Ticket p g i a l → Price (s.gy (-2)) l
  soft {i a l} : Ticket p g i a l → l 1 = 0 → l 2 = 0 ∧ l 3 = 0
  bend {i a l} : Ticket p g i a l → l 1 ≠ 0 →
    Low (s.gy 2) (difZ (D p i l) a l)
  pair {i a l l'} : Ticket p g i a l → l 1 ≠ 0 → Ticket p g i a l' → l' 1 ≠ 0 →
    Price (s.gy 80) ((l 1) • l' - (l' 1) • l)

/-! ## Differentiating -/

def z₁ (p : s.Pilot) (i : s.index) (x : K × K) : K := difZ (p.W i) x (1,0)
def z₂ (p : s.Pilot) (i : s.index) (x : K × K) : K := difZ (p.W i) x (0,1)
def w₀ (p : s.Pilot) (i : s.index) (x : K × K) : K :=
  p.W i x - z₁ p i x * x.1 - z₂ p i x * x.2

def u (s : Tour) (i : s.index) (a l : Actions) : K × K :=
  let x := s.pair i a
  ((s.lab i l).b - (s.lab i l).q * x.1, s.scale * l 3 - (s.lab i l).q * x.2)

def hess (p : s.Pilot) (i : s.index) (x v : K × K) : K :=
  v.1 * difZ (z₁ p i) x v + v.2 * difZ (z₂ p i) x v

variable {i : s.index} {a l : Actions}

section
omit [Request] [Design] [Forecast]

private theorem dProj (j : Fin 4) : HasDifZ (fun a => a j) a l (l j) :=
  (HasDifZ.id (x := a)).apply j

variable {x v : K × K}

private theorem dFst : HasDifZ Prod.fst x v v.1 :=
  (HasDifZ.id (x := x)).fst

private theorem dSnd : HasDifZ Prod.snd x v v.2 :=
  (HasDifZ.id (x := x)).snd

end

theorem dEll : HasDifZ (fun a => (s.lab i a).ell) a l (s.lab i l).ell :=
  ((dProj 0).const_smul _).add ((dProj 1).const_smul _)

theorem dQ : HasDifZ (fun a => (s.lab i a).q) a l (s.lab i l).q :=
  (dProj 1).const_smul _

theorem dB : HasDifZ (fun a => (s.lab i a).b) a l (s.lab i l).b :=
  (((dProj 0).const_smul _).add ((dProj 1).const_smul _)).const_smul _

theorem dPair (n : (s.lab i a).q ≠ 0) :
    HasDifZ (s.pair i) a l ((s.lab i a).q⁻¹ • u s i a l) := by
  refine ((dB.div dQ n).pair (((dProj 3).div dQ n).const_smul _)).congr_value ?_
  ext <;> simp only [u, Tour.pair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · rw [show (s.lab i a).pitch = (s.lab i a).b / (s.lab i a).q by rfl]
    field_simp
  · field_simp

variable {x v : K × K} [ArcTheory] (hp : p.Valid) (h : s.Ready)
include hp

theorem hol₁ : Hol (z₁ p i) s.square :=
  (hp.hol i).hol_difZ_const (.disc ..) _

theorem hol₂ : Hol (z₂ p i) s.square :=
  (hp.hol i).hol_difZ_const (.disc ..) _

theorem dW (hx : x ∈ s.square) (v) :
    difZ (p.W i) x v = v.1 * z₁ p i x + v.2 * z₂ p i x := by
  have H := (hp.hol i).at_disc hx
  conv => lhs; rw [show v = v.1 • ((1,0) : K × K) + v.2 • ((0,1) : K × K) by ext <;> simp]
  rw [ArcTheory.difZ_dir_add H, H.difZ_dir_smul, H.difZ_dir_smul]
  rfl

theorem dw (hx : x ∈ s.square) (v) :
    HasDifZ (w₀ p i) x v
      (-x.1 * difZ (z₁ p i) x v - x.2 * difZ (z₂ p i) x v) := by
  refine (((ArcTheory.hasDifZ ((hp.hol i).at_disc hx) _).sub
    ((ArcTheory.hasDifZ ((hol₁ hp).at_disc hx) _).mul dFst)).sub
    ((ArcTheory.hasDifZ ((hol₂ hp).at_disc hx) _).mul dSnd)).congr_value ?_
  rw [dW hp hx]; ring

theorem hol₀ : Hol (w₀ p i) s.square :=
  ((hp.hol i).sub ((hol₁ hp).mul Hol.id.fst)).sub ((hol₂ hp).mul Hol.id.snd)

section
include h

theorem D_eq (z : s.Zone i 5 a) (l) :
    D p i l a = l 2 + (s.lab i l).ell + (s.frame i).Φ * l 3 +
      (s.lab i l).q * w₀ p i (s.pair i a) +
      (s.lab i l).b * z₁ p i (s.pair i a) +
      s.scale * l 3 * z₂ p i (s.pair i a) := by
  have hx := z.square s.fit5
  have H := (hp.hol i).at_disc hx
  have n := (z.q_pos h).ne'
  refine HasDifZ.difZ (((((dProj 2).add dEll).add
    ((dProj 3).const_smul _)).add (dQ.mul ((dPair n).comp H))).congr_value ?_)
  rw [H.difZ_dir_smul, dW hp hx]
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ n, u, w₀]
  ring

theorem dD (z : s.Zone i 5 a) (l) :
    difZ (D p i l) a l = (s.lab i a).q⁻¹ * hess p i (s.pair i a) (u s i a l) := by
  have hx := z.square s.fit5
  have H₀ := (hol₀ hp (i := i)).at_disc hx
  have H₁ := (hol₁ hp (i := i)).at_disc hx
  have H₂ := (hol₂ hp (i := i)).at_disc hx
  have f := dPair (l := l) (z.q_pos h).ne'
  let c := l 2 + (s.lab i l).ell + (s.frame i).Φ * l 3
  refine HasDifZ.difZ (HasDifZ.congr (HasDifZ.congr_value
    ((((HasDifZ.const c).add ((f.comp H₀).const_smul (s.lab i l).q)).add
      ((f.comp H₁).const_smul (s.lab i l).b)).add
      ((f.comp H₂).const_smul (s.scale * l 3))) ?_) ?_)
  · rw [H₀.difZ_dir_smul, H₁.difZ_dir_smul, H₂.difZ_dir_smul, (dw hp hx _).difZ]
    simp only [smul_eq_mul, hess]
    generalize difZ (z₁ p i) _ _ = d₁, difZ (z₂ p i) _ _ = d₂
    simp only [u]
    ring
  · apply Filter.eventuallyEq_of_mem (NearZ.disc s.g a)
    intro b hb
    exact (D_eq hp h (z.disc h s.fit5 hb) _).symm

theorem D_smul (z : s.Zone i 5 a) {c : K} (hc : 0 < c) (ce : ExactPrice 0 c) (l) :
    D p i l (c • a) = D p i l a := by
  rw [D_eq hp h (z.smul hc ce), D_eq hp h z, pair_smul hc.ne']

end

/-! ## Error through second derivatives -/

omit hp

def lin (p : s.Pilot) (i : s.index) (x : K × K) : K × K :=
  (2 * (s.frame i).c * x.1 + 2 * (p.A i).1 * x.2,
   2 * (p.A i).1 * x.1 + 2 * (p.A i).2 * x.2)

def rem (p : s.Pilot) (i : s.index) (x : K × K) : K × K :=
  (z₁ p i x, z₂ p i x) - lin p i x

omit [ArcTheory] in
theorem dQuad : HasDifZ (p.quadratic i) x v
    (v.1 * (lin p i x).1 + v.2 * (lin p i x).2) := by
  refine ((((dFst.pow 2).const_smul _).add
    ((dFst.const_smul _).mul dSnd)).add
    ((dSnd.pow 2).const_smul _)).congr_value ?_
  norm_num [lin, smul_eq_mul]; ring

omit [ArcTheory] in
theorem dLin : HasDifZ (lin p i) x v (lin p i v) :=
  ((dFst.const_smul _).add (dSnd.const_smul _)).pair
    ((dFst.const_smul _).add (dSnd.const_smul _))

include hp
theorem hol_rem : Hol (rem p i) s.square :=
  ((hol₁ hp).pair (hol₂ hp)).sub (by unfold lin; zmove)

section
variable {r : ℝ} (hr : s.gy (-0.12) < r) (hx : Price r x)
include hr hx

omit hp hr [ArcTheory] [Request] [Design] [Forecast] in
private theorem shift {y} (hy : y ∈ disc r x) : Price r y := by
  simpa using (mem_disc.mp hy).price.add hx

omit hp [ArcTheory] in
theorem square : x ∈ s.square := by
  apply mem_disc.mpr
  simpa using hx.high hr

theorem rem_price : Price (s.gy 0.48 + 2*r) (rem p i x) := by
  have hq : Hol (p.quadratic i) s.square := by unfold Pilot.quadratic; zmove
  have hh := ((hp.hol i).sub hq).mono (fun _ hy => square hr (shift hx hy))
  have hW := (hp.hol i).at_disc (square hr hx)
  have step {v} (hv : Price 0 v) :
      Price (s.gy 0.48 + 2*r)
        (difZ (p.W i) x v - (v.1 * (lin p i x).1 + v.2 * (lin p i x).2)) := by
    rw [← ((ArcTheory.hasDifZ hW v).sub dQuad).difZ]
    exact (hh.price_difZ_disc (fun _ hy => hp.cubic (square hr (shift hx hy))
      (shift hx hy)) mem_disc_self hv).mono (by rtoll s)
  exact Price.pair (by simpa using! step (Price.one.pair .zero))
    (by simpa using! step (Price.zero.pair .one))

theorem grad₁ : Price (s.gy 0.48 + 2*r)
    (z₁ p i x - (2 * (s.frame i).c * x.1 + 2 * (p.A i).1 * x.2)) :=
  (rem_price hp hr hx).fst

theorem grad₂ : Price (s.gy 0.48 + 2*r)
    (z₂ p i x - (2 * (p.A i).1 * x.1 + 2 * (p.A i).2 * x.2)) :=
  (rem_price hp hr hx).snd

theorem intercept : Price (s.gy 0.48 + 3*r) (w₀ p i x + p.quadratic i x) := by
  payby (rtoll s)
    hp.cubic (i := i) (square hr hx) hx -
    grad₁ hp (i := i) hr hx * hx.fst -
    grad₂ hp (i := i) hr hx * hx.snd
  unfold Pilot.quadratic w₀
  ring

theorem hess_price {t} (hv : Price t v) :
    Price (s.gy 0.48 + r + 2*t) (hess p i x v - 2 * p.quadratic i v) := by
  have hSq := square hr hx
  have hh := (hol_rem hp (i := i)).mono (fun _ hy => square hr (shift hx hy))
  have d : HasDifZ (rem p i) x v
      ((difZ (z₁ p i) x v, difZ (z₂ p i) x v) - lin p i v) :=
    ((ArcTheory.hasDifZ ((hol₁ hp).at_disc hSq) v).pair
      (ArcTheory.hasDifZ ((hol₂ hp).at_disc hSq) v)).sub dLin
  have est := hh.price_difZ_disc (fun _ hy => rem_price hp hr (shift hx hy)) mem_disc_self hv
  rw [d.difZ] at est
  payby (rtoll s) hv.fst * est.fst + hv.snd * est.snd
  simp only [lin, Prod.fst_sub, Prod.snd_sub, hess, Pilot.quadratic]
  ring

end

/-! ## Two criteria for bending -/

include h

/-- Curvature lower bound from a quadratic test. -/
theorem bend_of_quadratic (z : s.Zone i 5 a) {r t k}
    (hr : s.gy (-0.12) < r) (hx : Price r (s.pair i a))
    (ht : Price t (u s i a l)) (hk : k < s.gy 0.48 + r + 2*t) (hk' : k ≤ s.gy 2)
    (quad : Low k (p.quadratic i (u s i a l))) :
    Low (s.gy 2) (difZ (D p i l) a l) := by
  have H : Low k (hess p i (s.pair i a) (u s i a l)) := by
    payby (rtoll s [hk]) 2 * quad + hess_price hp (i := i) hr hx ht
    abel
  rw [dD hp h z]
  payas (rtoll s [hk']) (z.q_price h).inv (z.q_pos h).ne' * H

variable [PlaneTheory]

omit hp [ArcTheory] in
theorem c_exact (i) : ExactPrice 0 (s.frame i).c :=
  (h.frame_valid i).plane.bounds.c.exactPrice

/-- Curvature lower bound by transverse size alone. -/
theorem bend_of_fast (z : s.Zone i 5 a)
    (H : Low (s.gy 0.21) (u s i a l).1) (p₂ : Price (s.gy 0.29) (u s i a l).2) :
    Low (s.gy 2) (difZ (D p i l) a l) := by
  obtain ⟨t, ht⟩ := exists_exact H.ne_zero
  have ht' := ht.price.le H
  refine bend_of_quadratic hp h z (by rtoll s) (z.pair_price s.fit5)
    (ht.price.pair (p₂.mono (by rtoll s [ht']))) (k := 2*t)
    (by rtoll s) (by rtoll s [ht']) ?_
  payas (rtoll s [ht'])
    (c_exact h i).low * ht.low ^ 2 +
    2 * hp.cross i * ht.price * p₂ + hp.last i * p₂ ^ 2

/-! ## First-order bounds -/

structure Estimates (p : s.Pilot) (i : s.index) (x : K × K) : Prop where
  pitch : Price (-s.radius 5) x.1
  action : Price (s.unit - 2*s.radius 5) x.2
  first_err : Price (s.gy 0.48 - 2*s.radius 5) (z₁ p i x - 2*(s.frame i).c*x.1)
  base_err : Price (s.gy 0.48 - 3*s.radius 5) (w₀ p i x + (s.frame i).c*x.1^2)
  first : Price (-s.radius 5) (z₁ p i x)
  second : Price (s.gy (-0.0013) - s.radius 5) (z₂ p i x)
  base : Price (-2*s.radius 5) (w₀ p i x)

theorem estimates (z : s.Zone i 5 a) : Estimates p i (s.pair i a) := by
  let x := s.pair i a
  have hx : Price (-s.radius 5) x := z.pair_price s.fit5
  have y := hx.fst
  have j : Price (s.unit - 2*s.radius 5) x.2 := z.pair_two.mono (by rtoll s)
  have hr : s.gy (-0.12) < -s.radius 5 := by rtoll s
  have c := (c_exact h i).price
  have d := hp.cross i
  have e := hp.last i
  have e₁ : Price (s.gy 0.48 - 2*s.radius 5) (z₁ p i x - 2*(s.frame i).c*x.1) := by
    payby (rtoll s) grad₁ hp (i := i) hr hx + 2*d*j
    abel
  have e₀ : Price (s.gy 0.48 - 3*s.radius 5) (w₀ p i x + (s.frame i).c*x.1^2) := by
    payby (rtoll s) intercept hp (i := i) hr hx - 2*d*y*j - e*j^2
    unfold Pilot.quadratic
    abel
  change Estimates p i x
  refine ⟨y, j, e₁, e₀, ?_, ?_, ?_⟩
  · payby (rtoll s) e₁ + 2*c*y
    abel
  · payby (rtoll s) grad₂ hp (i := i) hr hx + 2*d*y + 2*e*j
    abel
  · payby (rtoll s) e₀ - c*y^2
    abel

omit hp [ArcTheory] [PlaneTheory] in
theorem freq_price {f : Freq}
    (b : Price (s.gy (-0.001)) ((s.frame i).lab f).b)
    (q : Price (s.gy (-0.001)) ((s.frame i).lab f).q) :
    Price (s.gy (-1.2)) f := by
  change Price _ (s.scale^2 * (s.frame i).cu * f.2) at q
  change Price _ (s.scale * ((s.frame i).ct * f.1 + (s.frame i).cz * f.2)) at b
  have d := (h.frame_valid i).drift
  have n := s.scale_pos.ne'
  have p₂ : Price (s.gy (-1.1)) f.2 := by
    payby (rtoll s) q / s.exact_scale.low^2 * d.cu_inv_price
    field_simp [n,d.cu_ne]
  refine Price.pair ?_ (p₂.mono (by rtoll s))
  payby (rtoll s) b / s.exact_scale.low * d.ct_inv_price - d.cz_price*p₂*d.ct_inv_price
  rw [mul_div_cancel_left₀ _ n, add_mul, add_sub_cancel_right, mul_comm _ f.1,
    mul_assoc, mul_inv_cancel₀ d.ct_ne, mul_one]

theorem Ticket.price {g} (t : Ticket p g i a l)
    (b : Price (s.gy (-0.001)) (s.lab i l).b)
    (q : Price (s.gy (-0.001)) (s.lab i l).q) :
    Price (s.gy (-2)) l := by
  have f := freq_price h (f := (l 0, l 1)) b q
  have d := (h.frame_valid i).drift
  have ell : Price (s.gy (-1.3)) (s.lab i l).ell := by
    payas (rtoll s) d.τ_price * f.fst + d.dz_price * f.snd
  apply Plane.byFour
  · exact f.fst.mono (by rtoll s)
  · exact f.snd.mono (by rtoll s)
  · have E := estimates hp h t.zone
    payby (rtoll s) t.small - ell - (h.frame_valid i).plane.bounds.Φ.price * t.spin -
      q*E.base - b*E.first - s.exact_scale.price*t.spin*E.second
    rw [D_eq hp h t.zone]
    abel
  · exact t.spin.mono (by rtoll s)

omit [PlaneTheory] [ArcTheory] hp h in
theorem Ticket.u₂ {g} (t : Ticket p g i a l)
    (q : Price (s.gy (-0.001)) (s.lab i l).q) :
    Price (s.gy 0.29) (u s i a l).2 := by
  payas (rtoll s) s.exact_scale.price * t.spin - q * t.zone.pair_two

/-! ## Rigidity on a shell -/

omit [ArcTheory] in
private theorem W_square (i) : ∀ y ∈ s.square, Price (s.gy (-0.25)) (p.W i y) := by
  intro y hy
  have hy' := (mem_disc.mp hy).price
  rw [sub_zero] at hy'
  rw [← sub_add_cancel (p.W i y) (p.quadratic i y)]
  payas (rtoll s)
    hp.cubic hy hy' +
      ((c_exact h i).price * hy'.fst^2 + 2 * hp.cross i * hy'.fst * hy'.snd +
        hp.last i * hy'.snd^2)

variable {b l' : Actions}

/-- At fixed axial momentum, control of the spatial address and energy
controls the time momentum as well. -/
theorem rigidity {k} (hk : s.Fits k) (za : s.Zone i k a) (zb : s.Zone i k b)
    (e : a 1 = b 1) {r}
    (sp : Price r (address a - address b))
    (en : Price r (p.ham i a - p.ham i b)) :
    Price (r - s.g) (a - b) := by
  have n := zb.axial.ne_zero
  have p₂ : Price r (a 2 - b 2) := by
    payby (rtoll s) sp.fst * zb.axial.price
    simp [address, e, ← sub_div, div_mul_cancel₀ _ n]
  have p₃ : Price r (a 3 - b 3) := by
    payby (rtoll s) sp.snd * zb.axial.price
    simp [address, e, ← sub_div, div_mul_cancel₀ _ n]
  refine Plane.byFour ?_ (by simp [e, Price.zero]) (p₂.mono (by rtoll s)) (p₃.mono (by rtoll s))
  change Price _ (a 0 - b 0)
  by_contra small
  obtain ⟨t, ht⟩ := exists_exact (Low.of_not small).ne_zero
  have lt := ht.price.le (Low.of_not small)
  have q : (s.lab i a).q = (s.lab i b).q := by rw [lab_q, lab_q, e]
  have d := (h.frame_valid i).drift
  have diff : Price (t - s.gy 0.6) (s.pair i a - s.pair i b) := by
    apply Price.pair
    · payby (rtoll s) s.exact_scale.price * d.ct_price * ht.price / zb.q_low h
      simp only [Tour.pair, Label.pitch, lab_b, e, q]; ring
    · payby (rtoll s [lt]) s.exact_scale.price * p₃ / zb.q_low h
      simp only [Tour.pair, q]; ring
  have dg := ArcTheory.price_sub_disc (hp.hol i) (W_square hp h i)
    (za.square hk) (zb.square hk) diff
  have charge : Price (t + s.gy 0.1) ((s.frame i).τ * (a 0 - b 0)) := by
    payby (rtoll s [lt])
      en - p₂ - (h.frame_valid i).plane.bounds.Φ.price * p₃ - zb.q_price h * dg
    rw [Pilot.ham, Pilot.ham, q, lab_ell, lab_ell, e]
    ring
  have v := d.τ_inv_price.mul charge
  rw [inv_mul_cancel_left₀ d.τ_pos.ne'] at v
  exact (v.le ht.low).not_gt (by rtoll s)

/-! ## Why a bright marker can be switched off a little way along the line -/

omit hp h

structure Tag (p : s.Pilot) (g : s.Gate) (i : s.index) (a l : Actions) : Prop
    extends Ticket p g i a l where
  shell : Price (s.gy 300) (p.ham i a)
  hard : l 1 ≠ 0
  tiny : Price (s.gy 80) (D p i l a)

omit [Request] [Design] [Forecast] [PlaneTheory] [ArcTheory] in
theorem address_smul {c : K} (hc : c ≠ 0) :
    address (c • a) = address a := by
  simp [address, smul_eq_mul, mul_div_mul_left _ _ hc]

section
omit [Request] [Design] [Forecast] [PlaneTheory] [ArcTheory]

theorem low_int {x : K} (hx : IntK x) (hn : x ≠ 0) : Low 0 x := by
  apply ExactPrice.one.low.of_abs_le
  rcases hn.lt_or_gt with h|h
  · simpa [abs_of_neg h] using IntK.zero.add_one_le hx.neg (neg_pos.mpr h)
  · simpa [abs_of_pos h] using IntK.zero.add_one_le hx h

theorem zero_int {x : K} (hx : IntK x) (h : High 0 x) : x = 0 :=
  by_contradiction fun hn => lt_irrefl _ (h.lt (low_int hx hn))

end

namespace Tag

variable {g : s.Gate} (hg : s.Closed g) (sep : Separated p g)

omit [PlaneTheory] [ArcTheory] in
theorem bowl (ta : Tag p g i a l) : p.Bowl i 5 a :=
  Pilot.bowl_iff.mpr ⟨ta.zone, ta.shell⟩

include hp h

omit [PlaneTheory] in
theorem smul (ta : Tag p g i a l) {c : K} (hc : 0 < c) (ce : ExactPrice 0 c) :
    Tag p g i (c • a) l where
  __ := ta
  zone := ta.zone.smul hc ce
  gate := (pitch_smul hc.ne').symm ▸ ta.gate
  small := by rw [D_smul hp h ta.zone hc ce]; exact ta.small
  shell := (ta.bowl.smul hc ce).shell
  tiny := by rw [D_smul hp h ta.zone hc ce]; exact ta.tiny

theorem fair (ta : Tag p g i a l) : FairZ s.g a (p.ham i) where
  nonneg := by rtoll s
  hol := (hp.hol_ham h s.fit5).mono (ta.zone.disc h s.fit5)
  bound b hb := by
    payby (rtoll s)
      hp.minus_price h s.fit5 (ta.zone.disc h s.fit5 hb) +
      (mem_disc.mp hb).price.apply 2 + (ta.bowl.price hp h s.fit5).apply 2
    rw [Pi.sub_apply]
    abel

theorem fair_D (ta : Tag p g i a l) {v} (hv : Price (s.gy (-2)) v) :
    FairZ (s.gy 4) a (D p i v) :=
  ((ta.fair hp h).dif_fair (FairZ.const (p := s.gy 2) (by rtoll s)
    (hv.mono (by rtoll s)))).mono (by rtoll s)

include hg sep

theorem close (ta : Tag p g i a l) (tb : Tag p g i b l')
    (d : Price (s.gy 30) (b-a)) :
    Price (s.gy 80) (l 1 • l' - l' 1 • l) := by
  have t : Ticket p g i b l := {
    ta with
    zone := tb.zone
    gate := hg.recenter ta.gate ((ta.zone.pitch_lip h s.fit5
      (by rtoll s) d).sub_symm.mono (by rtoll s))
    small := by
      have p := (ta.fair_D hp h (sep.price ta.toTicket)).price_sub
        (d.high (by rtoll s)) d
      payby (rtoll s) p + ta.tiny
      abel }
  exact sep.pair t ta.hard tb.toTicket tb.hard

theorem center (ta : Tag p g i a l) (tb : Tag p g i b l') (e : a 1 = b 1)
    (d : Price (s.gy 200) (address a - address b)) :
    Price (s.gy 80) (l 1 • l' - l' 1 • l) := by
  apply ta.close hp h hg sep tb
  exact (rigidity hp h s.fit5 ta.zone tb.zone e d
    ((ta.shell.sub tb.shell).mono (by rtoll s))).sub_symm.mono (by rtoll s)

theorem close_tiny (ta : Tag p g i a l) (tb : Tag p g i b l')
    (d : Price (s.gy 30) (b-a)) : Price (s.gy 70) (D p i l b) := by
  have f := tb.fair hp h
  have v := f.price_difZ (ta.close hp h hg sep tb d)
  rw [f.holAt.difZ_dir_sub, f.holAt.difZ_dir_smul, f.holAt.difZ_dir_smul] at v
  have p : Price (s.gy 70) (l' 1 * D p i l b) := by
    payby (rtoll s) (sep.price ta.toTicket).apply 1 * tb.tiny - v
    simp [D, smul_eq_mul]
  rw [← mul_div_cancel_left₀ (D _ _ _ _) tb.hard]
  payas (rtoll s) p / low_int tb.axial tb.hard

omit hg in
/-- A tiny step along the label roughly maintains the shell condition,
but destroys the near-resonance. -/
theorem step (ta : Tag p g i a l) {t : K}
    (pt : Price (s.gy 40) t) (lt : Low (s.gy 42) t) :
    let y := a + t • l
    Price (s.gy 38) (y-a) ∧ Price (s.gy 70) (p.ham i y) ∧
      Low (s.gy 45) (D p i l y) := by
  have pl := sep.price ta.toTicket
  have d : Price (s.gy 38) (t • l) := by payas (rtoll s) pt • pl
  dsimp
  refine ⟨by simpa, ?_, ?_⟩
  · have f := ta.fair hp h
    payby (rtoll s) f.taylor (d.high (by rtoll s)) d + ta.shell + pt * ta.tiny
    rw [f.holAt.difZ_dir_smul, smul_eq_mul]
    unfold D; abel
  · have f := ta.fair_D hp h pl
    payby (rtoll s)
      lt * sep.bend ta.toTicket ta.hard + ta.tiny + f.taylor (d.high (by rtoll s)) d
    rw [f.holAt.difZ_dir_smul, smul_eq_mul]
    abel

theorem finish (ta : Tag p g i a l) (tb : Tag p g i b l') (ea : a 1 = 1) (eb : b 1 = 1) :
    ¬ Price (s.gy 200) (s.finish (address a) (Tour.line l) - address b) := by
  intro d
  have pl := sep.price ta.toTicket
  have ep : ExactPrice (s.gy 40) s.η := .mon _
  let t := s.η / l 1
  have pt : Price (s.gy 40) t := by payas (rtoll s) ep.price / low_int ta.axial ta.hard
  have lt : Low (s.gy 42) t := (ep.low.div (pl.apply 1) ta.hard).mono (by rtoll s)
  let y := a + t • l
  obtain ⟨dy, shell, low⟩ := ta.step hp h sep pt lt
  have zy : s.Zone i 5 y := ta.zone.stable h s.fit5 (dy.mono (by rtoll s))
  let c := 1 + s.η
  have cp : 0 < c := add_pos zero_lt_one (mon_pos _)
  have ce : ExactPrice 0 c := .add .one (ep.price.high (by rtoll s))
  have y₁ : y 1 = c := by
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ea, t, div_mul_cancel₀ _ ta.hard]
    rfl
  have adr : s.finish (address a) (Tour.line l) = address y := by
    rw [Tour.finish, address, address, ea, y₁]
    simp [Tour.line, c, y, t, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
  let b' := c • b
  have tb' := tb.smul hp h cp ce
  have d' : Price (s.gy 200) (address y - address b') := by
    rw [← adr, address_smul cp.ne']
    exact d
  have near : Price (s.gy 69) (y - b') :=
    (rigidity hp h s.fit5 zy tb'.zone (by simp [y₁, eb, smul_eq_mul])
      (d'.mono (by rtoll s)) (shell.sub (tb'.shell.mono (by rtoll s)))).mono (by rtoll s)
  have tiny := ta.close_tiny hp h hg sep tb'
    ((near.sub_symm.mono (by rtoll s)).sub_trans (dy.mono (by rtoll s)))
  have high : High (s.gy 45) (D p i l y) := by
    payby (rtoll s) (tb'.fair_D hp h pl).price_sub (near.high (by rtoll s)) near + tiny
    rw [sub_add_cancel]
  exact lt_irrefl _ (high.lt low)

end Tag

end

/-!
## Marks: Label marking (both junctions and emissions)

At the heart is a soft interpolation step. We need a smooth (over K,
locally Hol) field, giving integer direction codes at some pretty wild
places: positive marks at labels with nonzero reading in a supplied sensor,
and blanks after moving a bit along the indicated line. Since we also want
liftability, arbitrary prescription per valuation-disc won't do.

Here is our solution. We use separation and bending to get mutual consistency
(even a definite quantitative gap), then diagonalization against the *sensor
itself* to give a real-world problem with the same quantitative gaps, then
smooth out by convolution at a safe scale. We stay off problematic closures
of nonvanishing sets throughout. We don't have to find any smooth way of
normalizing integer directions; that's done once for all addresses at a given
real scale, before convolution.
-/

open ZoomCalc

open Tour Rotor

namespace Inkpot

/-! ### A general direction-interpolation lemma

`Aligned` will play the role of "these directions give the same
color" (zero axial coordinate reserved for blank paint). We assume
same color at nearby addresses, among a σ-compact family of demands.
A response implements consistent painting by bounded integer codes,
recording the direction at every demand. -/

open Ultra Set
open scoped ZoomCalc.Tablet

abbrev Line (A : Type) := Fin 3 → A
abbrev Grid (A : Type) := Fin 2 → A

def Aligned {A : Type} [CommRing A] (w w' : Line A) : Prop :=
  (w 0 = 0 ↔ w' 0 = 0) ∧ ∀ i, w 0 * w' i = w' 0 * w i

def Response {A : Type} [CommRing A] [LT A] (w z : Line A) : Prop :=
  Aligned w z ∧ ((z 0 = 0 ∧ z = 0) ∨ 0 < z 0)

section
variable {A : Type} [CommRing A] {w w' w'' : Line A}

@[refl] theorem Aligned.refl (w : Line A) : Aligned w w := ⟨.rfl, fun _ => rfl⟩

theorem Aligned.symm (h : Aligned w w') : Aligned w' w := ⟨h.1.symm, fun i => (h.2 i).symm⟩

theorem Aligned.trans [IsDomain A] (h : Aligned w w') (g : Aligned w' w'') :
    Aligned w w'' := by
  refine ⟨h.1.trans g.1, fun i => ?_⟩
  by_cases e : w' 0 = 0
  · rw [h.1.mpr e, g.1.mp e, zero_mul, zero_mul]
  apply mul_left_cancel₀ e
  rw [mul_left_comm, g.2, mul_left_comm, h.2, mul_left_comm]

end

section Raw

abbrev cast (w : Line ℤ) : Line ℝ := fun i => w i

def pool (M : ℝ) (w : Line ℤ) : Set (Line ℤ) :=
  {z | ‖cast z‖ ≤ M ∧ Response w z}

def pick (M : ℝ) (w : Line ℤ) : Line ℤ := Classical.epsilon (pool M w)

variable {M : ℝ} {w w' : Line ℤ}

theorem pick_mem (hw : ‖cast w‖ ≤ M) : pick M w ∈ pool M w := by
  apply Classical.epsilon_spec
  rcases lt_trichotomy (w 0) 0 with h|h|h
  · refine ⟨-w, ?_, ⟨by simp, fun i => by simp⟩, .inr (neg_pos.mpr h)⟩
    rwa [show cast (-w) = -cast w from funext (by simp [cast]), norm_neg]
  · have e : cast 0 = 0 := funext (by simp [cast])
    exact ⟨0, by simpa [e] using le_trans (norm_nonneg _) hw, by simp [Response, Aligned, h]⟩
  · exact ⟨w, hw, .refl _, .inr h⟩

theorem pick_eq (M : ℝ) (h : Aligned w w') : pick M w = pick M w' := by
  have he : pool M w = pool M w' := Set.ext fun _ =>
    ⟨fun ⟨wx, wy, wz⟩ => ⟨wx, h.symm.trans wy, wz⟩, fun ⟨wx, wy, wz⟩ => ⟨wx, h.trans wy, wz⟩⟩
  unfold pick; rw [he]

private theorem extend {X : Type} [PseudoMetricSpace X] {r : ℝ} (hr : 0 < r) (hm : 0 ≤ M)
    {D : X → Line ℝ → Prop}
    (small : ∀ {x y}, D x y → ‖y‖ ≤ M)
    (same : ∀ {x y u v}, D x y → D u v → dist x u ≤ r → y = v) :
    ∃ f : X → Line ℝ, Continuous f ∧ (∀ x, ‖f x‖ ≤ M) ∧ (∀ x y, D x y → f x = y) := by
  let f (x : X) := Classical.epsilon (D x)
  have lip : LipschitzOnWith ⟨(M+M)/r, by positivity⟩ f {x | D x (f x)} := by
    refine .of_dist_le_mul fun x hx y hy => ?_
    change _ ≤ (M+M)/r * _
    rcases le_total (dist x y) r with h|h
    · rw [same hx hy h, dist_self]; positivity
    · calc
        _ ≤ M+M := (dist_le_norm_add_norm ..).trans (add_le_add (small hx) (small hy))
        _ = (M+M)/r * r := (div_mul_cancel₀ _ hr.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  obtain ⟨g, hg, h⟩ := lip.extend_pi
  refine ⟨fun x i => max (-M) (min (g x i) M), continuous_pi fun i =>
    continuous_const.max (((continuous_apply i).comp hg.continuous).min continuous_const),
    fun x => (pi_norm_le_iff_of_nonneg hm).mpr fun i =>
      abs_le.mpr ⟨le_max_left .., max_le (neg_le_self hm) (min_le_right ..)⟩,
    fun x y dy => funext fun i => ?_⟩
  have fx : D x (f x) := Classical.epsilon_spec ⟨_, dy⟩
  obtain ⟨a, b⟩ := abs_le.mp ((norm_le_pi_norm y i).trans (small dy))
  beta_reduce
  rw [← h (x := x) fx, same fx dy (by simpa using hr.le), min_eq_left b, max_eq_right a]

abbrev blur (r : ℝ) (f : Grid ℝ → Line ℝ) := filterRaw 0 (fun _ => r) f

theorem paint [FilterTheory] {T : Type} {D : Set (T × Grid ℝ × Line ℤ)}
    {r : ℝ} (hr : 0 < r) (hm : 0 ≤ M)
    (small : ∀ i x w, (i,x,w) ∈ D → ‖cast w‖ ≤ M)
    (same : ∀ i x w x' w', (i,x,w) ∈ D → (i,x',w') ∈ D →
      dist x x' ≤ r+r+r → Aligned w w') (i) :
    ∃ f : Grid ℝ → Line ℝ, Continuous f ∧ (∀ x, ‖f x‖ ≤ M) ∧
      ∀ x w, (i,x,w) ∈ D → ∃ z, Response w z ∧ blur r f x = cast z := by
  let d (x : Grid ℝ) (y : Line ℝ) :=
    ∃ u w, (i,u,w) ∈ D ∧ dist u x ≤ r ∧ y = cast (pick M w)
  have ds : ∀ {x y}, d x y → ‖y‖ ≤ M := by
    rintro _ _ ⟨_,_,hw,_,rfl⟩
    exact (pick_mem (small _ _ _ hw)).1
  obtain ⟨f, cf, bf, hf⟩ := extend (D := d) hr hm ds (by
    rintro x _ y _ ⟨u,w,a,b,rfl⟩ ⟨v,z,c,e,rfl⟩ xy
    rw [pick_eq M (same _ _ _ _ _ a c ((dist_triangle4 u x y v).trans
      (add_le_add (add_le_add b xy) (by rwa [dist_comm]))))])
  refine ⟨f, cf, bf, fun x w hw => ⟨pick M w, (pick_mem (small _ _ _ hw)).2, ?_⟩⟩
  apply (filterRaw_local 0 (h := fun _ => cast (pick M w)) _).trans
  · rw [filterRaw_const]
  intro u hu
  apply hf
  refine ⟨x,w,hw,?_,rfl⟩
  change dist x (x + r • u) ≤ r
  rw [dist_comm, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hu

end Raw

variable [Zoom]

abbrev val (w : Line Zed) : Line K := fun i => (w i).val

omit [Zoom] in
private theorem evFin {A : Type} [Finite A] {p : Hy (A → Prop)} :
    Ev (∀ i, p i) ↔ ∀ i, Ev (p i) :=
  Filter.eventually_all (p := fun i x => @p x i)

theorem cast_reads {w : Line Zed} {w' : Hy (Line ℤ)} (hw : Reads w w') :
    Reads (val w) (cast w') := fun i => hw i

private theorem zero_iff {x : K} {y : Hy ℤ} (h : Reads x (↑y)) :
    x = 0 ↔ Ev (y = 0) :=
  h.eq_int_iff (by simp only [Int.cast_zero]; exact .zero)

private theorem aligned_reads {w z : Line K} {w' z' : Hy (Line ℤ)}
    (hw : Reads w (cast w')) (hz : Reads z (cast z')) :
    Aligned w z ↔ Ev (Aligned w' z') := by
  unfold Aligned
  rw [ev_and, ev_iff, evFin, zero_iff (hw 0), zero_iff (hz 0)]
  refine and_congr_right' (forall_congr' fun i => Reads.eq_int_iff ?_ ?_)
  · simp only [Int.cast_mul]; exact (hw 0).mul (hz i)
  · simp only [Int.cast_mul]; exact (hz 0).mul (hw i)

private theorem responds {w z : Line K} {w' : Hy (Line ℤ)} {y : Hy (Line ℝ)}
    (hw : Reads w (cast w')) (hy : Reads z y)
    (h : Ev (∃ z', Response w' z' ∧ y = cast z')) :
    Response w z ∧ ∀ i, IntK (z i) := by
  obtain ⟨z',hz⟩ := ev_exists.mp h
  have rz : Reads z (cast z') := hy.congr hz.right
  refine ⟨⟨(aligned_reads hw rz).mpr hz.left.left, ?_⟩, fun i => ⟨z' i, rz i⟩⟩
  rcases ev_or.mp hz.left.right with e|e
  · have : z = 0 := funext fun i => (zero_iff (rz i)).mpr
      (e.right.mono fun hx => congrFun hx i)
    left; rw [this]; exact ⟨rfl,rfl⟩
  · exact .inr ((Reads.lt_int_iff (by simp only [Int.cast_zero]; exact .zero) (rz 0)).mpr e)

def Exhaust {A R : Type} [Reps A R] (s : Set A) : Prop :=
  ∃ d : ℕ → Set A, (∀ n, CompactZ (d n)) ∧ s = ⋃ n, d n

def Sound {A R : Type} [Reps A R] (s : Set A) (u : Hy (Set R)) : Prop :=
  ∀ x : Hy R, Ev (x ∈ u) → ∃ a ∈ s, Reads a x

def Full {A R : Type} [Reps A R] (s : Set A) (u : Hy (Set R)) : Prop :=
  ∀ a ∈ s, ∃ x : Hy R, Ev (x ∈ u) ∧ Reads a x

omit [Zoom] in
theorem inflate {A R : Type} [Reps A R] {s : Set A} (hs : Exhaust s)
    (p : Hy (Set R → Prop)) (hp : ∀ u : Hy (Set R), Sound s u → Ev (p u)) :
    ∃ u : Hy (Set R), Full s u ∧ Ev (p u) := by
  obtain ⟨d,hd,rfl⟩ := hs
  choose t ht using hd
  obtain ⟨u, hu⟩ := sat (fun k u => p u ∧ t k ⊆ u) (by
    intro n
    let v : Hy (Set R) := ⋃ k : Fin (n+1), t k.val
    have h : Sound (⋃ k, d k) v := by
      intro x hx
      obtain ⟨m, hm⟩ := ev_exists.mp (hx.mono fun a => mem_iUnion.mp a)
      obtain ⟨k,ek⟩ := ev_const_of_finite m
      have h' : Ev (x ∈ t k.val) := (hm.and ek).mono fun ⟨a,b⟩ => b ▸ a
      obtain ⟨a,ha,ra⟩ := (ht k).sound h'
      exact ⟨a, mem_iUnion.mpr ⟨_,ha⟩, ra⟩
    exact (hp v h).mono fun h0 => ⟨v, fun k hk => ⟨h0, fun _ hx =>
      mem_iUnion.mpr ⟨⟨k,by omega⟩,hx⟩⟩⟩)
  refine ⟨u, fun a ha => ?_, (hu 0).left⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp ha
  obtain ⟨x,hx,rx⟩ := (ht k).complete hk
  exact ⟨x,(hx.and (hu k).right).mono (fun ⟨a,b⟩ => b a),rx⟩

variable {T : Tablet} {p r : ℝ}

structure Palette (D : Set (T × Grid K × Line Zed)) (p r : ℝ) : Prop where
  exhaust : Exhaust D
  small : ∀ i x w, (i,x,w) ∈ D → High p (val w)
  same : ∀ i x w x' w', (i,x,w) ∈ D → (i,x',w') ∈ D →
    Price r (x-x') → Aligned (val w) (val w')

variable {D : Set (T × Grid K × Line Zed)}

def Raw {A : Type} (D : Set (A × Grid ℝ × Line ℤ)) (M r : ℝ) : Prop :=
  (∀ i x w, (i,x,w) ∈ D → ‖cast w‖ ≤ M) ∧
  ∀ i x w x' w', (i,x,w) ∈ D → (i,x',w') ∈ D →
    dist x x' ≤ r+r+r → Aligned w w'

theorem Palette.realize (h : Palette D p r) :
    ∃ u : Hy (Set (T.R × Grid ℝ × Line ℤ)), Full D u ∧ Ev (Raw u (stepR p) (stepR r)) := by
  refine inflate h.exhaust (fun u => Raw u (stepR p) (stepR r)) (fun u hu => ?_)
  unfold Raw
  simp only [ev_and, ev_forall, ev_imp]
  constructor
  · intro i x w hx
    obtain ⟨⟨j,y,z⟩, hy, rr⟩ := hu _ hx
    apply (((cast_reads rr.snd.snd).high_norm_iff).mp (h.small _ _ _ hy)).strict.lt.mono
    intro _ hl
    simpa only [abs_norm, abs_of_pos (stepR_pos p)] using hl.le
  intro i x w x' w' hx hx' d
  obtain ⟨⟨j,y,z⟩, hy, rr⟩ := hu _ hx
  obtain ⟨⟨j',y',z'⟩, hy', rr'⟩ := hu _ hx'
  have : j = j' := rr.fst.uniq rr'.fst
  subst j'
  apply (aligned_reads (cast_reads rr.snd.snd) (cast_reads rr'.snd.snd)).mp
  apply h.same _ _ _ _ _ hy hy'
  apply (rr.snd.fst.sub rr'.snd.fst).price_norm_iff.mpr
  simp only [dist_eq_norm] at d
  exact (Ultra.Budget.Bound.of_le (.of_forall (norm_nonneg _)) d).trans
    (.add (.add .rfl .rfl) .rfl)

structure Painting (D : Set (T × Grid K × Line Zed)) (p r : ℝ)
    (c : T → Grid K → Line K) : Prop where
  lifts : Lifts (Function.uncurry c)
  hol (i x) : Hol (c i) (disc r x)
  price (i x) : Price p (c i x)
  responds {i x w} : (i,x,w) ∈ D → Response (val w) (c i x) ∧ ∀ j, IntK (c i x j)

theorem Palette.interpolate [FilterTheory] [TransferTheory] (h : Palette D p r) :
    ∃ c, Painting D p r c := by
  obtain ⟨u, full, hu⟩ := h.realize
  let Good [UIdx] (f : T.R → Grid ℝ → Line ℝ) := ∀ i, Continuous (f i) ∧
    (∀ x, ‖f i x‖ ≤ stepR p) ∧ ∀ x w, (i,x,w) ∈ u →
      ∃ z, Response w z ∧ blur (stepR r) (f i) x = cast z
  have : Ev (∃ f, Good f) := hu.mono fun hh =>
    Classical.axiomOfChoice (paint (stepR_pos _) (stepR_pos _).le hh.1 hh.2)
  obtain ⟨f, hf⟩ := ev_exists.mp this
  let g [UIdx] (i) := blur (stepR r) (f i)
  have rate (i : T) : BoxRateZ (g (rep i)) univ p (fun _ => r) :=
    filterRaw_boxRate (.const 0) (.of_forall fun _ => stepR_pos r)
      (hf.mono fun hv => (hv _).1) (fun _ => .rfl) fun _ _ _ _ _ _ =>
      .of_le (.of_forall (norm_nonneg _)) (hf.mono fun hv => (hv _).2.1 _)
  let c (i : T) := shadowZ (Grid K) (Line K) (g (rep i))
  have m : ModelsOn (Function.uncurry c) (Function.uncurry g) univ := by
    rintro ⟨i,x⟩ _ y hy
    exact ((rate i).tame.models_shadowZ (mem_univ x) hy.snd).congr
      (((Reads.rep i).ev_eq hy.fst).mono fun e => congrArg (fun j => g j y.2) e)
  refine ⟨c, ⟨_, m⟩, fun i x => ?_, fun i x => (rate i).price_shadowZ (mem_univ x),
    fun {i x w} hx => ?_⟩
  · rw [← box_const]
    exact ((rate i).mono (subset_univ _)).hol_shadowZ
  obtain ⟨y,hy,ry⟩ := full _ hx
  exact responds (cast_reads ry.snd.snd) (m (mem_univ (i,x)) (ry.fst.pair ry.snd.fst))
    ((hf.and hy).mono fun ⟨hv, hy'⟩ => (hv _).2.2 _ _ hy')

namespace Exhaust

section

variable {A R B S : Type} [Reps A R] [Reps B S] {a : Set A} {b : Set B}

omit [Zoom] in
theorem compact (ha : CompactZ a) : Exhaust a := ⟨fun _ => a, fun _ => ha, by rw [iUnion_const]⟩

variable [GenericTheory]

theorem ofMeasure (μ : MeasureZ A) [hμ : μ.Exhaust] : Exhaust μ.set := by
  obtain ⟨d,h,h'⟩ := hμ.witness
  refine ⟨d, fun i => (h i).1, subset_antisymm (fun x hx => ?_) (iUnion_subset fun i => (h i).2)⟩
  obtain ⟨i,hi⟩ := h' {x} (.singleton _) (singleton_subset_iff.mpr hx)
  exact mem_iUnion.mpr ⟨i,hi rfl⟩

section
omit [Zoom]

theorem union (ha : Exhaust a) {c} (hc : Exhaust (A := A) c) : Exhaust (a ∪ c) := by
  obtain ⟨d,h,rfl⟩ := ha
  obtain ⟨e,k,rfl⟩ := hc
  rw [← iUnion_union_distrib]
  exact ⟨_, fun i => (h i).union (k i), rfl⟩

theorem image (ha : Exhaust a) {f : A → B} (hf : LiftsOn f a) : Exhaust (f '' a) := by
  obtain ⟨d,h,rfl⟩ := ha
  rw [image_iUnion]
  exact ⟨_, fun i => (h i).image (hf.mono (subset_iUnion _ i)), rfl⟩

omit [GenericTheory] in
private theorem two {d : ℕ → ℕ → Set A} (h : ∀ i j, CompactZ (d i j)) :
    Exhaust (⋃ i, ⋃ j, d i j) := by
  refine ⟨fun n => d (Nat.unpair n).1 (Nat.unpair n).2, fun _ => h _ _, ?_⟩
  apply subset_antisymm
  · refine iUnion_subset fun i => iUnion_subset fun j x hx =>
      mem_iUnion.mpr ⟨Nat.pair i j, by simpa using hx⟩
  · exact iUnion_subset fun _ x hx => mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_,hx⟩⟩

theorem prod (ha : Exhaust a) (hb : Exhaust b) : Exhaust (a ×ˢ b) := by
  obtain ⟨d,h,rfl⟩ := ha
  obtain ⟨e,k,rfl⟩ := hb
  simp only [iUnion_prod_const, prod_iUnion]
  exact two fun j i => (h i).prod (k j)

end

theorem cut (ha : Exhaust a) {f : A → K} (hf : LiftsOn f a) (c : K) :
    Exhaust {x ∈ a | f x < c} := by
  obtain ⟨d,h,rfl⟩ := ha
  choose t ht h₁ h₂ using fun i (n : ℕ) =>
    (h i).sandwich (hf.mono (subset_iUnion d i)) (c - mon n)
  have e : {x ∈ ⋃ i, d i | f x < c} = ⋃ i, ⋃ n, t i n := by
    apply subset_antisymm
    · rintro x ⟨hx,l⟩
      obtain ⟨i,xi⟩ := mem_iUnion.mp hx
      obtain ⟨p,hp⟩ := exists_mon_lt (sub_pos.mpr l)
      obtain ⟨n,hn⟩ := exists_nat_gt p
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨n,h₁ i n
        ⟨xi, lt_sub_comm.mp ((mon_strictAnti hn).trans hp)⟩⟩⟩
    · refine iUnion_subset fun i => iUnion_subset fun n x hx => ?_
      obtain ⟨xi,l⟩ := h₂ i n hx
      exact ⟨mem_iUnion.mpr ⟨_,xi⟩, l.trans_lt (sub_lt_self _ (mon_pos _))⟩
  rw [e]; exact two ht

end

end Exhaust

end Inkpot

variable [Zoom] [Request] [Design] [Forecast]

namespace Dyes

open Inkpot Set

variable {s : Tour} {p : s.Pilot} {i : s.index} {a : Actions}

def fog (s : Tour) (i : s.index) (k : ℝ) (a : Actions) :=
  max (|(s.lab i a).pitch| - mon (-s.radius k))
    (|a 3 / (s.lab i a).q| - mon (-2 * s.radius k))

theorem zone (e : a 1 = 1) {k} (d : fog s i k a ≤ 0) : s.Zone i k a := by
  simp only [fog, max_le_iff, sub_nonpos] at d
  exact ⟨by rw [e]; exact zero_lt_one, by rw [e]; exact .one,
    .of_mon d.1, .of_mon d.2⟩

theorem foggy {k j} (z : s.Zone i k a) (r : s.radius k < s.radius j) : fog s i j a < 0 := by
  simp only [fog, max_lt_iff, sub_neg]
  exact ⟨(z.pitch.high (neg_lt_neg r)).abs_lt_mon,
    (z.osc.high (mul_lt_mul_of_neg_left r (by norm_num))).abs_lt_mon⟩

section

variable {X R : Type} [Reps X R] {d : Set X}
variable {j : X → s.index} {b : X → Actions}
variable (hj : LiftsOn j d) (hb : LiftsOn b d) (unit : ∀ x, b x 1 = 1)

include hj hb unit

theorem lifts_fog (h : s.Ready) (k) :
    LiftsOn (fun x => fog s (j x) k (b x)) d := by
  have l := h.lifts_lab.comp (hj.pair hb) (fun _ _ => trivial)
  have nz (x) := (h.q_low (i := j x) (a := b x) (by rw [unit]; exact ExactPrice.one.low)).ne_zero
  exact (((l.fst.fst.div l.fst.snd (fun x _ => nz x)).abs.sub (.const _))).max
    (((hb.apply 3).div l.fst.snd (fun x _ => nz x)).abs.sub (.const _))

theorem window [GenericTheory] [IntegrationTheory] (h : s.Ready) (hp : p.Valid)
    (hd : Exhaust d) {k} (hk : s.Fits k) (m) :
    Exhaust {x | (x ∈ d ∧ fog s (j x) k (b x) < 0) ∧ |p.ham (j x) (b x)| < m} :=
  (hd.cut (lifts_fog hj hb unit h k) _).cut
    ((hp.lifts_ham h hk).comp ((hj.pair hb).mono (fun _ hx => hx.1))
      (fun x hx => zone (unit x) hx.2.le)).abs _

end

section
omit [Request] [Design] [Forecast]
variable {X R : Type} [Reps X R] {d : Set X} {a : Actions}

def pin (a : Actions) : Actions := ![a 0, 1, a 2, a 3]

def mount (z : Orbit) : Orbit := (z.1, pin z.2)

theorem pin_eq (ha : a 1 = 1) : pin a = a := by
  funext j; fin_cases j <;> first | rfl | exact ha.symm

theorem mount_eq {z} (hz : ax z = 1) : mount z = z := Prod.ext rfl (pin_eq hz)

theorem lifts_pin {b : X → Actions} (h : LiftsOn b d) : LiftsOn (fun x => pin (b x)) d :=
  .pi (by
    intro j
    fin_cases j
    · exact h.apply 0
    · exact .const 1
    · exact h.apply 2
    · exact h.apply 3)

theorem lifts_mount {z : X → Orbit} (h : LiftsOn z d) : LiftsOn (fun x => mount (z x)) d :=
  h.fst.pair (lifts_pin h.snd)

def grid (x : K × K) : Grid K := ![x.1,x.2]

theorem lifts_grid {b : X → K × K} (h : LiftsOn b d) : LiftsOn (fun x => grid (b x)) d :=
  .pi (by intro j; fin_cases j; exact h.fst; exact h.snd)

theorem lifts_address {b : X → Actions} (h : LiftsOn b d) (e : ∀ x, b x 1 = 1) :
    LiftsOn (fun x => address (b x)) d := by
  simp only [address,e,div_one]
  exact (h.apply 2).pair (h.apply 3)

theorem line_succ (k : Actions) (j) : Tour.line k j = k j.succ := by fin_cases j <;> rfl

theorem line_label (t : Tempo) (k) : Tour.line (label t k) = Tour.line k := rfl

open Classical in
def stripe (k : Actions) : Line Zed :=
  if h : CartInt k then fun i => ⟨k i.succ, h ⟨i.succ,()⟩⟩ else 0

theorem stripe_eq {k} (h : CartInt k) : val (stripe k) = Tour.line k := by
  unfold stripe; rw [dite_eq_left h]
  exact funext fun i => (line_succ k i).symm

theorem lifts_stripe {k : X → Actions} (h : LiftsOn k d) (e : ∀ x ∈ d, CartInt (k x)) :
    LiftsOn (fun x => stripe (k x)) d :=
  .pi fun i => Zed.lifts_val_iff.mp ((h.apply i.succ).congr fun x hx =>
    ((congrFun (stripe_eq (e x hx)) i).trans (line_succ _ i)).symm)

theorem near_grid {x y} {r} (h : Price r (grid x - grid y)) : Price r (x-y) :=
  .pair (h.apply 0) (h.apply 1)

end

abbrev Source (s : Tour) := (s.index × Orbit) × Actions

abbrev mounted (x : Source s) : Source s := ((x.1.1,mount x.1.2),x.2)
abbrev track (x : Source s) := action (mounted x).1.2

def hatch (p : s.Pilot) : Set (Source s) :=
  {x | (CartInt x.2 ∧ fog s x.1.1 3 (track x) < 0) ∧
    |p.ham x.1.1 (track x)| < mon (s.gy 350)}

def spark (p : s.Pilot) (sig : s.Signal) : Set (Source s) :=
  {x ∈ hatch p | x.2 1 ≠ 0 ∧ sig (mounted x) ≠ 0}

def mist (p : s.Pilot) : Set (s.index × Actions) :=
  {x | (fog s x.1 6 (pin x.2) < 0 ∧ |p.ham x.1 (pin x.2)| < mon (s.gy 250)) ∧
    0 < fog s x.1 2 (pin x.2)}

abbrev Demand (s : Tour) := s.index × Grid K × Line Zed

def center (x : Source s) : Demand s :=
  (x.1.1, grid (address (track x)), stripe x.2)

def endpt (x : Source s) : Demand s :=
  (x.1.1, grid (s.finish (address (track x)) (Tour.line x.2)),0)

def blank (x : s.index × Actions) : Demand s :=
  (x.1,grid (address (pin x.2)),0)

def plan (p : s.Pilot) (sig : s.Signal) : Set (Demand s) :=
  center '' spark p sig ∪ (endpt '' spark p sig ∪ blank '' mist p)

theorem hatch_bowl {x} (hx : x ∈ hatch p) : p.Bowl x.1.1 5 (track x) :=
  Pilot.bowl_iff.mpr ⟨(zone (a := track x) rfl hx.1.2.le).mono (by norm_num),
    (Price.of_mon hx.2.le).mono (by rtoll s)⟩

theorem track_lifts {d} : LiftsOn (track (s := s)) d :=
  liftsOn_action (lifts_mount (.snd (.fst .id))) fun _ _ => one_ne_zero

section
variable (h : s.Ready) (hp : p.Valid) [IntegrationTheory] [GenericTheory]
include h hp

theorem hatch_exhaust : Exhaust (hatch p) := by
  refine window (j := fun x => x.1.1) (d := {x : Source s | CartInt x.2})
    (.fst (.fst .id)) track_lifts (fun _ => rfl) h hp ?_ s.fit3 _
  rw [show {x : Source s | CartInt x.2} =
    (univ ×ˢ univ) ×ˢ {x | CartInt x} by ext; simp]
  exact ((Exhaust.compact compactZ_tabular).prod (.ofMeasure volumeZ)).prod
    (.ofMeasure gridZ)

theorem mist_exhaust : Exhaust (mist p) := by
  have hb (d) : LiftsOn (fun x : s.index × Actions => pin x.2) d := lifts_pin (.snd .id)
  have hd := window (.fst .id) (hb (univ ×ˢ univ)) (fun _ => rfl) h hp
    ((Exhaust.compact compactZ_tabular).prod (.ofMeasure volumeZ))
    s.fit6 (mon (s.gy 250))
  simp only [mem_prod, mem_univ, true_and] at hd
  have hcut := hd.cut (lifts_fog (.fst .id) (hb _) (fun _ => rfl) h 2).neg 0
  simpa only [mist, mem_ofPred, neg_neg_iff_pos] using hcut

variable {sig : s.Signal} {t : Tempo} {g : s.Gate} (hs : s.Sensor p g t sig)
include hs

theorem spark_exhaust : Exhaust (spark p sig) := by
  have m : LiftsOn mounted (hatch p) :=
    .pair (.pair (.fst (.fst .id)) (lifts_mount (.snd (.fst .id)))) (.snd .id)
  have ls := hs.lifts.comp m fun x hx => ⟨(hatch_bowl hx).mono (by norm_num), trivial⟩
  have l := Cart.lifts_size.comp ls fun _ _ => trivial
  have lk : LiftsOn (fun x => |x.2 1|) (hatch p) := ((LiftsOn.id.snd).apply 1).abs
  have hcut := (hatch_exhaust h hp).cut (lk.min l).neg 0
  have size_pos (z : KC) : 0 < Cart.size z ↔ z ≠ 0 :=
    (Cart.size_nonneg z).lt_iff_ne'.trans (not_congr Cart.size_eq_zero)
  simpa only [spark, neg_neg_iff_pos, lt_min_iff, abs_pos, size_pos] using hcut

theorem plan_exhaust : Exhaust (plan p sig) := by
  have sd := spark_exhaust h hp hs
  have al : LiftsOn (fun x => address (track x)) (spark p sig) :=
    lifts_address track_lifts fun _ => rfl
  have eta : 1 + s.η ≠ 0 := (add_pos zero_lt_one (mon_pos _)).ne'
  refine (sd.image (f := center) ?_).union
    ((sd.image (f := endpt) ?_).union ((mist_exhaust h hp).image (f := blank) ?_))
  · exact .pair (.fst (.fst .id)) (.pair (lifts_grid al)
      (lifts_stripe (.snd .id) (fun _ hx => hx.1.1.1)))
  · have k (j) : LiftsOn (fun x => x.2 j) (spark p sig) := LiftsOn.id.snd.apply j
    have z : ∀ x ∈ spark p sig, x.2 1 ≠ 0 := fun _ hx => hx.2.1
    have lf : LiftsOn (fun x => s.finish (address (track x)) (Tour.line x.2)) (spark p sig) :=
      .pair (.div (.add al.fst (.mul (.const _) ((k 2).div (k 1) z))) (.const _) (fun _ _ => eta))
        (.div (.add al.snd (.mul (.const _) ((k 3).div (k 1) z))) (.const _) (fun _ _ => eta))
    exact .pair (.fst (.fst .id)) (.pair (lifts_grid lf) (.const _))
  · have pinA : LiftsOn (fun x => pin x.2) (mist p) := lifts_pin (.snd .id)
    exact .pair (.fst .id) (.pair (lifts_grid (lifts_address pinA (fun _ => rfl))) (.const _))

end

variable {sig : s.Signal} {t : Tempo} {g : s.Gate} (hs : s.Sensor p g t sig)

theorem ticket {z k} (b : p.New i 5 z) (hk : CartInt k)
    (pr : s.Probe p g i (action z) (label t k)) :
    Ticket p g i (action z) (label t k) :=
  ⟨b.zone, hk ⟨1,()⟩, hk ⟨2,()⟩, hk ⟨3,()⟩, pr.spin, pr.gate, pr.small.mono (by rtoll s)⟩

include hs
theorem glow {x} (hx : x ∈ spark p sig) :
    Tag p g x.1.1 (track x) (label t x.2) ∧ p.Bowl x.1.1 1 (track x) := by
  have b := hatch_bowl hx.1
  have pr := hs.probe b hx.1.1.1 hx.2.2
  exact ⟨⟨ticket b hx.1.1.1 pr, b.shell, hx.2.1, pr.small⟩, pr.hard hx.2.1⟩

variable (sep : Separated p g)
include sep

theorem small {j x w} (h : (j,x,w) ∈ plan p sig) :
    High (s.gy (-3)) (val w) := by
  rcases h with ⟨y,hy,e⟩|⟨y,hy,e⟩|⟨y,hy,e⟩ <;> cases e
  · rw [stripe_eq hy.1.1.1, ← line_label t y.2]
    have d := sep.price (glow hs hy).1.toTicket
    refine Price.high (p := s.gy (-2)) ?_ (by rtoll s)
    intro i
    rw [line_succ]
    exact d.apply i.succ
  · exact High.zero
  · exact High.zero

omit hs sep in
private theorem aligned {a l b l' : Actions}
    (ta : Tag p g i a l) (tb : Tag p g i b l')
    (d : Price (s.gy 80) (l 1 • l' - l' 1 • l)) :
    Aligned (Tour.line l) (Tour.line l') := by
  have int {a l} (t : Tag p g i a l) (j : Fin 3) : IntK (l j.succ) := by
    fin_cases j
    · exact t.axial
    · exact t.angle
    · exact t.rot
  refine ⟨iff_of_false ta.hard tb.hard, fun j => ?_⟩
  simp only [line_succ]
  exact sub_eq_zero.mp (zero_int ((ta.axial.mul (int tb j)).sub (tb.axial.mul (int ta j)))
    ((d.apply j.succ).high (by rtoll s)))

section

variable (hp : p.Valid) (h : s.Ready) (hg : s.Closed g) [PlaneTheory] [ArcTheory]
include hp h hg

omit hs sep hp h hg [PlaneTheory] [ArcTheory] in
private theorem track_ax (x : Source s) : track x 1 = 1 := rfl

theorem match_glow {x} (hx : x ∈ spark p sig) {y w}
    (hy : (x.1.1,y,w) ∈ plan p sig)
    (d : Price (s.gy 200) (y - grid (address (track x)))) :
    Aligned (val w) (val (stripe x.2)) := by
  rw [stripe_eq hx.1.1.1, ← line_label t]
  obtain ⟨tx,b⟩ := glow hs hx
  rcases hy with ⟨⟨⟨j,z⟩,k⟩,hu,e⟩|⟨⟨⟨j,z⟩,k⟩,hu,e⟩|⟨⟨j,c⟩,hu,e⟩ <;> cases e
  · rw [stripe_eq hu.1.1.1, ← line_label t]
    have tu := (glow hs hu).1
    exact aligned tu tx (tu.center hp h hg sep tx ((track_ax _).trans (track_ax _).symm) (near_grid d))
  · exact ((glow hs hu).1.finish hp h hg sep tx (track_ax _) (track_ax _) (near_grid d)).elim
  · have zu : s.Zone x.1.1 6 (pin c) := zone rfl hu.1.1.le
    have ds := rigidity hp h s.fit6 zu (b.zone.mono (by norm_num))
      ((show pin c 1 = 1 from rfl).trans (track_ax _).symm) (near_grid d)
      (((Price.of_mon hu.1.2.le).mono (by rtoll s)).sub (b.shell.mono (by rtoll s)))
    have inside := b.zone.stable h s.fit1 (ds.mono (by rtoll s))
    exact ((foggy inside (j := 2) (by rtoll s)).asymm hu.2).elim

omit hp h hg hs sep [PlaneTheory] [ArcTheory] in
private theorem split {j x w} (hx : (j,x,w) ∈ plan p sig) :
    (j,x,w) ∈ center '' spark p sig ∨ w = 0 := by
  rcases hx with hx|⟨_,_,e⟩|⟨_,_,e⟩
  · exact .inl hx
  · cases e; exact .inr rfl
  · cases e; exact .inr rfl

theorem palette [IntegrationTheory] [GenericTheory] :
    Palette (plan p sig) (s.gy (-3)) (s.gy 200) := by
  refine ⟨plan_exhaust h hp hs, fun _ _ _ => small hs sep,
    fun i x w y v hx hy d => ?_⟩
  rcases split hy with ⟨u,hu,e⟩|rfl
  · cases e
    exact match_glow hs sep hp h hg hu hx d
  rcases split hx with ⟨u,hu,e⟩|rfl
  · cases e
    exact (match_glow hs sep hp h hg hu hy (by rw [← neg_sub]; exact d.neg)).symm
  · exact .refl _

end

variable {c : s.index → Grid K → Line K}
  (hc : Painting (plan p sig) (s.gy (-3)) (s.gy 200) c)

theorem sparks {z k} (b : p.New i 5 z) (sh : Price (s.gy 400) (p.R i z))
    (ax1 : ax z = 1) (hk : CartInt k) (ne : Tour.line k ≠ 0) (sigk : sig ((i,z),k) ≠ 0) :
    ((i,z),k) ∈ spark p sig := by
  have pr := hs.probe b hk sigk
  have h1 : k 1 ≠ 0 := by
    intro e
    obtain ⟨u,v⟩ := sep.soft (ticket b hk pr) e
    apply ne
    funext j; fin_cases j
    · exact e
    · exact u
    · exact v
  simp only [spark, hatch, mem_ofPred, track, mounted, mount_eq ax1]
  exact ⟨⟨⟨hk, foggy (pr.hard h1).zone (by rtoll s)⟩,
    (sh.high (by rtoll s)).abs_lt_mon⟩, h1, sigk⟩

omit hs sep
include hc

theorem bleached {x} (hx : (i,x,0) ∈ plan p sig) : c i x = 0 := by
  have r := (hc.responds hx).1
  exact (r.2.resolve_right (not_lt.mpr (r.1.1.mp rfl).le)).2

theorem colored {x} (hx : x ∈ spark p sig) :
    s.Marked (fun y => c x.1.1 (grid y)) (address (track x)) (Tour.line x.2) := by
  have pos : center x ∈ plan p sig := .inl ⟨_,hx,rfl⟩
  have neg : endpt x ∈ plan p sig := .inr (.inl ⟨_,hx,rfl⟩)
  let w := c x.1.1 (grid (address (track x)))
  obtain ⟨resp,hint⟩ := hc.responds pos
  rw [stripe_eq hx.1.1.1] at resp
  have n : Tour.line x.2 0 ≠ 0 := hx.2.1
  have m : w 0 ≠ 0 := mt resp.1.1.mpr n
  have eq (j) : w j / w 0 = Tour.line x.2 j / Tour.line x.2 0 := by
    rw [div_eq_div_iff m n, mul_comm, resp.1.2, mul_comm]
  refine ⟨fun j => hint j.fst, resp.2.resolve_left (fun h => m h.1), ?_, ?_⟩
  · funext j
    change Tour.line x.2 j = _ / w 0 * w j
    rw [div_mul_eq_mul_div, resp.1.2, mul_div_cancel_left₀ _ m]
  · change c x.1.1 (grid (s.finish _ w)) = 0
    rw [Tour.finish, eq, eq]
    exact bleached hc neg

theorem support_at_one (b : p.Bowl i 5 a) (e : a 1 = 1)
    (n : c i (grid (address a)) ≠ 0) : p.Bowl i 2 a := by
  rcases le_or_gt (fog s i 2 a) 0 with h|h
  · exact Pilot.bowl_iff.mpr ⟨zone e h, b.shell⟩
  have hm : (i,a) ∈ mist p := by
    simp only [mist, mem_ofPred, pin_eq e]
    exact ⟨⟨foggy b.zone (by rtoll s), (b.shell.high (by rtoll s)).abs_lt_mon⟩, h⟩
  have he := bleached hc (show blank (i,a) ∈ plan p sig from .inr (.inr ⟨_,hm,rfl⟩))
  rw [pin_eq e] at he
  exact (n he).elim

theorem support (b : p.Bowl i 5 a) (n : c i (grid (address a)) ≠ 0) : p.Bowl i 2 a := by
  have m : ExactPrice 0 (a 1)⁻¹ := by simpa using b.axial.inv
  have r := support_at_one hc (b.smul (inv_pos.mpr b.pos) m) (inv_mul_cancel₀ b.pos.ne')
    (by rwa [address_smul (inv_ne_zero b.pos.ne')])
  simpa only [smul_inv_smul₀ b.pos.ne'] using r.smul b.pos b.axial

include hs sep

theorem marker : s.Marker p sig (fun i y => c i (grid y)) := by
  refine ⟨hc.lifts.comp (.pair (.fst .id) (lifts_grid (.snd .id))) (fun _ _ => trivial),
    fun i y => (hc.price i (grid y)).mono (by rtoll s), fun i y => ?_,
    fun {i z k} b sh ax1 hk ne sigk => ?_, fun b => support hc b⟩
  · refine (hc.hol i (grid y)).comp (f := grid) ?_ (fun x hx => ?_)
    · intro γ harc _ j; fin_cases j
      · exact harc.fst
      · exact harc.snd
    · have h : High (s.gy 200) (x-y) := High.mono hx (by rtoll s)
      apply high_pi_iff.mpr
      intro j; fin_cases j
      · exact h.fst
      · exact h.snd
  · have col := colored hc (sparks hs sep b sh ax1 hk ne sigk)
    simpa only [track, mounted, mount_eq ax1] using col

end Dyes

theorem Separated.marks {s : Tour} {p : s.Pilot} {g : s.Gate} (sep : Separated p g)
    (h : s.Ready) (hp : p.Valid) (hg : s.Closed g)
    [PlaneTheory] [ArcTheory] [GenericTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
    (t : Tempo) : s.Marks p g t := by
  intro sig hs
  obtain ⟨c, hc⟩ := (Dyes.palette hs sep hp h hg).interpolate
  exact ⟨_, Dyes.marker hs sep hc⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gap
