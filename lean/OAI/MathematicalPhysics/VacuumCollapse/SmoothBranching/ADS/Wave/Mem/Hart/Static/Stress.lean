module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.Drums

/-!
# Stress calculation and conclusion of Static

Reflecting proof (ADS hmem). Parts:
- Cdf: Columns of individual carriers
- Weight: Primitive of the unperturbed column
- Parts: Integration by parts for the stress
- Test: Weak limit through the transition zone
- Load: Traction per species
- Balance: Tuning law
- Finish: Conclusion
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped OTame OClear ZoomCalc.KGrow
open ZoomCalc Pack
open scoped ComplexConjugate

/-!
## Cdf — Columns of individual carriers

Here we estimate the primitives of line densities. Their changes are
bounded using polarization; for symmetric density we estimate their
difference from a step by a second moment.
-/

section Cdf

open scoped Backing
variable [Zoom] {w z : Orbital}

def strip (w : Orbital) (t : K) : K :=
  ∫ᶻ x, (w (arr2 x t)).abs ^ 2

def cdf (w : Orbital) (t : K) : K := ∫ᶻ x in 0..t, strip w x

theorem square_complex (z : KC) : z.abs ^ 2 = (conj z * z).re := by
  rw [KC.sq_abs, KC.normSq_apply]
  simp; ring

def swapLine : K × K →ₗ[K] Y where
  toFun x := arr2 x.2 x.1
  map_add' x y := funext fun j => by fin_cases j <;> rfl
  map_smul' _ _ := funext fun j => by fin_cases j <;> rfl

theorem swap_inj : Function.Injective swapLine := fun _ _ e =>
  Prod.ext (congrFun e 1) (congrFun e 0)

theorem swap_reindex : Cart.Reindex swapLine := by
  let σ : ((_ : Fin 2) × Unit) ≃ Unit ⊕ Unit :=
    { toFun := fun x => if x.1 = 0 then .inr () else .inl ()
      invFun := Sum.elim (fun _ => ⟨1, ()⟩) (fun _ => ⟨0, ()⟩)
      left_inv := by decide
      right_inv := by decide }
  exact ⟨σ, fun _ ⟨j, _⟩ => by fin_cases j <;> rfl⟩

theorem soft_sq (hw : SoftZ w) : SoftZ (fun y => (w y).abs ^ 2) := by
  simp_rw [square_complex]
  exact (hw.conj.mul hw).re

variable [Backing] {i : Species}

theorem strip_soft (hw : SoftZ w) : SoftZ (strip w) :=
  ((soft_sq hw).precomp swapLine swap_inj).integralZ_right

theorem strip_nn (hw : SoftZ w) (t) : 0 ≤ strip w t :=
  integralZ_nonneg (((soft_sq hw).precomp swapLine swap_inj).fix_fst t).integrableZ
    (fun _ _ => sq_nonneg _)

theorem sq_norm (hw : SoftZ w) : (∫ᶻ y, (w y).abs ^ 2) = knorm2 w ^ 2 := by
  simp_rw [square_complex]
  rw [← re_integralZ, ← kip2_kc, hw.integrableZ.kip2_self]
  simp [sq]

theorem strip_total (hw : SoftZ w) : integralZ volumeZ (strip w) = knorm2 w ^ 2 := by
  rw [← sq_norm hw, ← volumeZ_reindex swap_reindex (soft_sq hw).integrableZ]
  exact (volumeZ_prod ((soft_sq hw).precomp swapLine swap_inj).integrableZ).symm

omit [Backing] in
theorem strip_mirror (cw : Centered i w) (t) : strip w (-t) = strip w t := by
  refine integralZ_congr fun x _ => ?_
  have v : w (arr2 x (-t)) = i.parity • w (arr2 x t) := (cw (arr2 x t)).2
  rw [v]
  unfold Species.parity
  split <;> simp

omit [Backing] in
theorem strip_moment (w : Orbital) (t) : strip (yOp 1 w) t = t^2 * strip w t := by
  rw [strip, strip, ← integralZ_const_mul]
  refine integralZ_congr fun x _ => ?_
  simp [yOp, KC.smul_def, mul_pow]

theorem box_scale {f : K → K} (l : Lifts f) (c a) :
    c * (∫ᶻ t in 0..a, f (c*t)) = integralZ (boxZ 0 (c*a)) f := by
  have d : Nat.card (Cart.Index K) = 1 := show Nat.card Unit = _ from Nat.card_unique
  simpa [d] using boxZ_scale (a := (0:K)) (b := a) (c := c) (l.mono (Set.subset_univ _))

theorem strip_box (hw : SoftZ w) (x y : K) :
    ∃ d, -d ≤ x ∧ y ≤ d ∧
      integralZ (boxZ (-d) d) (strip w) = knorm2 w ^ 2 := by
  have s := strip_soft hw
  obtain ⟨p, hp⟩ := s.integrableZ.boundSupport
  let d := max (mon (p-1)) (max (-x) y)
  have h := le_max_left (mon (p-1)) (max (-x) y)
  have nn : -d ≤ d := neg_le_self ((mon_pos _).le.trans h)
  refine ⟨d, by simpa [d] using neg_le.mp ((le_max_left (-x) y).trans (le_max_right (mon (p-1)) _)),
    (le_max_right _ _).trans (le_max_right ..), ?_⟩
  rw [← strip_total hw, volumeZ_eq_boxZ (a := -d) (b := d) s.lifts (fun _ => nn)]
  rw [boxZ_set_k, Set.uIcc_of_le nn]
  exact fun t ht => abs_le.mp (((hp t ht).high (by linarith : p-1 < p)).abs_lt_mon.le.trans h)

theorem strip_box_nn (hw : SoftZ w) {x y : K} (h : x ≤ y) :
    0 ≤ integralZ (boxZ x y) (strip w) :=
  haveI : (boxZ x y).Pos := boxZ_pos_of_le fun _ => h
  integralZ_nonneg ((strip_soft hw).lifts.integrableZ _) (fun t _ => strip_nn hw t)

theorem strip_add (hw : SoftZ w) (x y z) :
    integralZ (boxZ x y) (strip w) + integralZ (boxZ y z) (strip w) =
    integralZ (boxZ x z) (strip w) :=
  boxZ_add_k ((strip_soft hw).lifts.mono (Set.subset_univ _))

theorem strip_box_le (hw : SoftZ w) (x y) :
    integralZ (boxZ x y) (strip w) ≤ knorm2 w ^ 2 := by
  obtain ⟨d, a, b, e⟩ := strip_box hw x y
  linarith [strip_add hw (-d) x y, strip_add hw (-d) y d, strip_box_nn hw a, strip_box_nn hw b]

theorem cdf_size (hw : SoftZ w) (x) : cdf w x ≲ₖ knorm2 w ^ 2 := by
  apply KBound.of_abs_le
  rw [abs_of_nonneg (sq_nonneg (knorm2 w))]; refine abs_le.mpr ⟨?_, strip_box_le hw 0 x⟩
  have b := strip_box_le hw x 0
  rw [boxZ_symm_k ((strip_soft hw).lifts.mono (Set.subset_univ _))] at b
  exact neg_le.mp b

theorem cdf_odd (hw : SoftZ w) (cw : Centered i w) (x) : cdf w (-x) = -cdf w x := by
  simpa [cdf, strip_mirror cw] using (box_scale (strip_soft hw).lifts (-1) x).symm

theorem cdf_tail (hw : SoftZ w) (cw : Centered i w) {x} (h : 0 ≤ x) :
    x^2 * (knorm2 w ^ 2 / 2 - cdf w x) ≲ₖ knorm2 (yOp 1 w) ^ 2 := by
  obtain ⟨d, -, b, e⟩ := strip_box hw x x
  have eq : knorm2 w ^ 2 / 2 - cdf w x = integralZ (boxZ x d) (strip w) := by
    have a := cdf_odd hw cw d
    unfold cdf at *
    linarith [strip_add hw 0 (-d) d, strip_add hw 0 x d]
  rw [eq]
  refine KBound.of_le (mul_nonneg (sq_nonneg _) (strip_box_nn hw b)) ?_
  have : (boxZ x d).Pos := boxZ_pos_of_le fun _ => b
  rw [← integralZ_const_mul]
  have s := soft_yOp 1 hw
  refine le_trans (integralZ_mono (((LiftsOn.const (x^2)).mul (strip_soft hw).lifts).mono
    (Set.subset_univ _)).integrableZ ((strip_soft s).lifts.integrableZ _) ?_) (strip_box_le s x d)
  rw [boxZ_set_k, Set.uIcc_of_le b]
  intro t ht
  rw [strip_moment]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h ht.1 _) (strip_nn hw _)

omit [Backing] in
theorem cdf_poly (z u : Orbital) (d x : K) :
    cdf (z + d • u) x - cdf z x =
      d * (cdf (z+u) x - cdf z x + (d-1)*cdf u x) := by
  simp only [cdf, strip]
  rw [← integralZ_sub, ← integralZ_sub, ← integralZ_const_mul _ (d-1), ← integralZ_add,
    ← integralZ_const_mul]
  refine integralZ_congr fun _ _ => ?_
  rw [← integralZ_sub, ← integralZ_sub, ← integralZ_const_mul _ (d-1), ← integralZ_add,
    ← integralZ_const_mul]
  refine integralZ_congr fun _ _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, KC.sq_abs, KC.normSq_apply, KC.add_re, KC.add_im,
    KC.smul_re, KC.smul_im]
  ring

theorem cdf_diff (hw : SoftZ w) (hz : SoftZ z)
    (nw : knorm2 w = 1) (nz : knorm2 z = 1) (x) :
    cdf w x - cdf z x ≲ₖ knorm2 (w-z) := by
  have s := soft_sub hw hz
  let d := knorm2 (w-z)
  by_cases h : d = 0
  · rw [sub_eq_zero.mp (s.integrableZ.knorm2_eq_zero.mp h), sub_self]
    otame []
  have e : z + d • d⁻¹ • (w-z) = w := by rw [smul_inv_smul₀ h]; abel
  nth_rw 1 [← e]
  rw [cdf_poly]
  have a := soft_real s d⁻¹
  unfold d at *
  otame [nw, nz, cdf_size a x, cdf_size hz x, cdf_size (soft_add hz a) x]

end Cdf

/-!
## Weight — Primitive of the unperturbed column

Uniformly bounded at every width, and on outer carriers close
to twice the smoothed half-sign away from the narrow transition zone.
We only use this for stress (after integration by parts).
-/

section Weight

open scoped Backing
variable [Zoom] {p q : Pairing} {u u' : States} {i k : Species}

/-- Weight in the stress after IBP. -/
def shadeWeight (p : Pairing) (u : States) (i : Species) (x : K) : K :=
  integralZ (boxZ 0 (rad p i * x)) (p.column u)

def see (p : Pairing) (u : States) (i k : Species) (x : K) :=
  cdf (u k 0) (rad p i * x / rad p k)

def spike (x : K) : K := mu^2 / K.sqrt (x^2 + mu^2)^3

theorem column_formula (p : Pairing) (u : States) (x) :
    p.column u x =
      ∑ k ∈ active false, mass p k / rad p k * strip (u k 0) (x / rad p k) := by
  simp_rw [strip, square_complex]
  rfl

variable [Backing]

omit [Backing] in
theorem spike_nn (x) : 0 ≤ spike x :=
  div_nonneg (sq_nonneg _) (pow_nonneg (K.sqrt_nonneg _) _)

omit [Backing] in
theorem step_limited (x) : Point.step x ≲ₖ 1 := by
  unfold Point.step
  kgrow [mu_pos]

omit [Backing] in
theorem step_right {x} (xp : 0 ≤ x) (big : mu ≺ₖ x) :
    Point.step x - 1/2 ≺ₖ 1 := by
  let r := K.sqrt (x^2 + mu^2)
  have sq := K.sq_sqrt (show 0 ≤ x^2 + mu^2 by positivity)
  have rp : 0 < r := K.sqrt_pos.mpr (by have := mu_pos; positivity)
  have e : (Point.step x - 1/2) * (2*r) * (x+r) = -mu^2 := by
    change (x / (2*r) - _) * _ * _ = _
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    linear_combination -sq
  change r^2 = _ at sq
  kgrow [e, sq, xp, big, rp]

namespace Full
variable (h : Full false p u)
include h

omit [Backing] in
theorem total_mass : ∑ k ∈ active false, mass p k = 2 := by
  rw [show active false = opp false false ∪ opp false true by decide,
    Finset.sum_union (by decide), h.total, h.total]
  norm_num

theorem column_lifts : Lifts (p.column u) := by
  simp_rw [show p.column u = _ from funext (column_formula p u)]
  have l k (hk : k ∈ active false) := (strip_soft (h.soft hk 0)).lifts
  have ne k (hk : k ∈ active false) := (h.rad_pos hk).ne'
  oclear

theorem shade_lifts (i) : Lifts (shadeWeight p u i) :=
  liftsOn_boxZ (.const _) ((LiftsOn.const _).mul .id)
    (h.column_lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..))

theorem shade_eq (i x) :
    shadeWeight p u i x = ∑ k ∈ active false, mass p k * see p u i k x := by
  unfold shadeWeight
  rw [show p.column u = _ from funext (column_formula p u), integralZ_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integralZ_const_mul, div_eq_mul_inv, mul_assoc, see, cdf, div_eq_inv_mul,
    ← box_scale (strip_soft (h.soft hk 0)).lifts]
  simp only [div_eq_inv_mul]

theorem see_size (hk : k ∈ active false) (i x) : see p u i k x ≲ₖ 1 := by
  refine (cdf_size (h.soft hk 0) _).trans ?_
  otame [h.norm hk 0]

theorem shade_size (i x) : shadeWeight p u i x ≲ₖ 1 := by
  rw [h.shade_eq]
  exact KBound.sum fun _ hk => by otame [h.see_size hk i x, h.mass_bound hk]

theorem see_right (o b) {x} (xp : 0 ≤ x) (big : mu ≺ₖ x) :
    see p u (.outer o) (.main b) x - Point.step x ≺ₖ 1 := by
  rw [← sub_sub_sub_cancel_right _ _ (1/2)]
  refine KStrict.sub ?_ (step_right xp big)
  have k := main_active false b
  have s := h.soft k 0
  have tail := cdf_tail s (h.center k 0)
    (div_nonneg (mul_nonneg (h.rad_pos (outer_active o)).le xp) (h.rad_pos k).le)
  rw [h.norm k 0, one_pow, ← neg_sub] at tail
  unfold see
  otame [tail, soft_yOp 1 s, sob_yOp 1 s 0, h.sob_bound k (0+1),
    big, mu_sq, halo_mist, h.rad_main b, h.rad_outer rfl o]

theorem see_close (o b) {x} (big : mu ≺ₖ x) :
    see p u (.outer o) (.main b) x - Point.step x ≺ₖ 1 := by
  rcases le_total 0 x with a|a
  · exact h.see_right o b a big
  have d := h.see_right o b (neg_nonneg.mpr a) (by otame [big])
  have k := main_active false b
  unfold see Point.step at *
  rw [mul_neg, neg_div, cdf_odd (h.soft k 0) (h.center k 0), neg_sq, neg_div, neg_sub_neg, ← neg_sub] at d
  otame [d]

theorem shade_close (o x) :
    shadeWeight p u (.outer o) x - 2 * Point.step x ≺ₖ₀ 1 + spike x := by
  have nn := spike_nn x
  by_cases big : mu ≺ₖ x
  · rw [h.shade_eq, ← h.total_mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine KLittle.sum fun k hk => ?_
    rw [← mul_sub]
    rcases split_active hk with ⟨b, rfl⟩ | ⟨o', rfl⟩
    · otame [h.see_close o b big, nn, h.mass_bound hk]
    · otame [nn, h.mass_outer rfl o', mu_tiny, h.see_size hk (.outer o) x, step_limited x]
  · have : 1 ≺ₖ spike x := by
      unfold spike
      otame [not_kstrict.mp big, mu_pos, mu_tiny]
    otame [this, nn, h.shade_size (.outer o) x, step_limited x]

end Full

theorem Change.shade_diff {δ} (t : Change false p q u u' δ) (hi : i ∈ active false) (x) :
    shadeWeight p u i x - shadeWeight q u' i x ≲ₖ[mist] δ := by
  rw [t.h.shade_eq, t.g.shade_eq, ← Finset.sum_sub_distrib]
  refine KBound.sum fun k hk => ?_
  have d : see p u i k x - see q u' i k x ≲ₖ[mist] δ := by
    rw [see, see, t.move.rad hi, t.move.rad hk]
    refine (cdf_diff (t.h.soft hk 0) (t.g.soft hk 0) (t.h.norm hk 0) (t.g.norm hk 0) _).up.trans ?_
    rw [← sob_zero (soft_sub (t.h.soft hk 0) (t.g.soft hk 0))]
    exact t.state hk _
  rw [← sub_add_sub_cancel _ (mass p k * see q u' i k x), ← mul_sub, ← sub_mul]
  otame [d, t.h.mass_bound hk, t.move.mass hk, t.g.see_size hk i x]

end Weight

/-!
## Parts — Integration by parts for the stress

Here is the commutator calculation replacing the possibly concentrated
column density by its primitive.
-/

section Parts

open scoped Backing
variable [Zoom] {v w : Orbital}

def bracket (f : K → K) (v w : Orbital) : KC :=
  ∫ᶻ y, f (y 1) • (conj (v y) * w y)

def D (j : Fin 2) (w : Orbital) : Orbital := fun y => difZ w y (Pi.single j 1)

structure Primitive (f g : K → K) : Prop where
  lift : Lifts f
  slope : Lifts g
  dif (x) : HasDifZ f x 1 (g x)

theorem bracket_zero (v w) : bracket (fun _ => 0) v w = 0 := by simp [bracket]

variable [Backing] {f g : K → K}

theorem bracket_int (hv : SoftZ v) (hw : SoftZ w) (l : Lifts f) :
    IntegrableZ (fun y => f (y 1) • (conj (v y) * w y)) volumeZ :=
  (hv.conj.mul hw).integrableZ.smul_left
    (l.comp (LiftsOn.id.apply _) (Set.mapsTo_univ ..))

theorem softD (hw : SoftZ w) (j) : SoftZ (D j w) := hw.difZ _

namespace Primitive

theorem parts (hv : SoftZ v) (hw : SoftZ w)
    (l : Lifts f) (m : Lifts g) (j : Fin 2)
    (dif : ∀ (y : Y), HasDifZ (fun z : Y => f (z 1)) y (Pi.single j 1) (g (y 1))) :
    bracket g v w + (bracket f (D j v) w + bracket f v (D j w)) = 0 := by
  unfold bracket
  rw [← integralZ_add, ← integralZ_add]
  refine volumeZ_dif (v := Pi.single j 1) (bracket_int hv hw l)
    ((bracket_int hv hw m).add ((bracket_int (softD hv _) hw l).add
      (bracket_int hv (softD hw _) l))) ?_
  intro y
  rw [← smul_add]
  exact (dif y).smul (((hv.hasDifZ y _).linear (starLinearEquiv K (A := KC)).toLinearMap).mul
    (hw.hasDifZ _ _))

theorem vertical (p : Primitive f g) (hv : SoftZ v) (hw : SoftZ w) :
    bracket g v w + (bracket f (D 1 v) w + bracket f v (D 1 w)) = 0 :=
  parts hv hw p.lift p.slope 1 fun y => (p.dif (y 1)).congr_line
    (Filter.Eventually.of_forall fun t => by simp)

theorem horizontal (hv : SoftZ v) (hw : SoftZ w) (l : Lifts f) :
    bracket f (D 0 v) w + bracket f v (D 0 w) = 0 := by
  simpa only [bracket_zero, zero_add] using parts hv hw l (.const 0) 0 (fun y =>
    (HasDifZ.dir_zero f (y 1)).congr_line (Filter.Eventually.of_forall fun t => by simp))

omit [Backing] in
theorem number (v w : Orbital) (f : K → K) :
    (2:K) • (bracket f v (kNumber w) - bracket f (kNumber v) w) =
      bracket f (D 0 (D 0 v)) w + bracket f (D 1 (D 1 v)) w -
        (bracket f v (D 0 (D 0 w)) + bracket f v (D 1 (D 1 w))) := by
  unfold bracket
  rw [← integralZ_sub, ← integralZ_smul, ← integralZ_add, ← integralZ_add,
    ← integralZ_sub]
  refine integralZ_congr fun y _ => ?_
  simp only [kNumber_pi, Fin.sum_univ_two, KC.smul_def, map_mul, map_sub, map_add,
    KC.conj_ofK, D]
  unfold D
  push_cast
  ring

theorem comm (p : Primitive f g) (hv : SoftZ v) (hw : SoftZ w) :
    bracket g v (D 1 w) - bracket g (D 1 v) w =
      (2:K) • (bracket f v (kNumber w) - bracket f (kNumber v) w) := by
  rw [number]
  linear_combination p.vertical hv (softD hw 1) - p.vertical (softD hv 1) hw +
    horizontal hv (softD hw 0) p.lift - horizontal (softD hv 0) hw p.lift

theorem current (p : Primitive f g) (hv : SoftZ v) (hw : SoftZ w) :
    (∫ᶻ y, g (y 1) * (conj (v y) * pOp 1 w y + conj (w y) * pOp 1 v y).re) =
      2 * (bracket f v (kNumber w) - bracket f (kNumber v) w).im := by
  rw [← KC.smul_im, ← p.comm hv hw, bracket, bracket, ← integralZ_sub, im_integralZ]
  refine integralZ_congr fun _ _ => ?_
  simp [pOp, D]
  ring

end Primitive

/-- The derivative weight paired with the column primitive at receiver width. -/
def height (p : Pairing) (u : States) (i : Species) (x : K) :=
  rad p i * p.column u (rad p i * x)

theorem Full.primitive {p u} (h : Full false p u) (i) :
    Primitive (shadeWeight p u i) (height p u i) where
  lift := h.shade_lifts i
  slope := (LiftsOn.const _).mul (h.column_lifts.comp ((LiftsOn.const _).mul .id)
    (Set.mapsTo_univ ..))
  dif x := by
    let s := rad p i
    have a := hasDifZ_primitive (a := 0) (b := s*x) h.column_lifts (Set.subset_univ _) .univ
    unfold height shadeWeight
    refine (a.dir_smul s).congr_line (Filter.Eventually.of_forall fun t => ?_)
    rw [show s*x + t • s • (1:K) = s * (x + t • (1:K)) by simp; ring]

def jump (x : K) := x / K.sqrt (x^2 + mu^2)

omit [Backing] in
theorem jump_step (x) : jump x = 2 * Point.step x := by
  unfold jump Point.step
  rw [mul_comm 2 (K.sqrt _), ← div_div, mul_comm 2]
  exact (div_mul_cancel₀ _ two_ne_zero).symm

variable [ElemTheory]

omit [Backing] in
theorem layer : Primitive jump spike := by
  have pos x : 0 < x^2 + mu^2 := by have := mu_pos; positivity
  have ne x := (K.sqrt_pos.mpr (pos x)).ne'
  have l : Lifts (fun x => K.sqrt (x^2 + mu^2)) := by oclear
  refine ⟨LiftsOn.id.div l (fun x _ => ne x),
    (LiftsOn.const _).div (l.pow _) (fun x _ => pow_ne_zero _ (ne x)), fun x => ?_⟩
  have a : HasDifZ (fun x : K => x) x 1 1 := .id
  convert! a.div (((a.pow 2).add (.const (mu^2))).sqrt (pos x)) (ne x) using 1
  unfold spike
  norm_num
  field_simp [ne]
  linear_combination -(K.sq_sqrt (pos x).le)

end Parts

/-!
## Test — Weak limit through the transition zone

Error in replacing the weight for outer species by twice the half-sign
is tested against fixed-scale smooth data. For control through the
narrow transition we compare to a spike, whose area estimate in this
setting follows again from integration by parts.
-/

section Test

open scoped Backing
variable [Zoom] {v w : Orbital} {f : K → K}

theorem bracket_sub_f (f g : K → K) (v w) :
    bracket (f-g) v w = bracket f v w - bracket g v w := by
  simp only [bracket, Pi.sub_apply, sub_smul, integralZ_sub]

theorem bracket_sub_left (f v v' w) :
    bracket f (v-v') w = bracket f v w - bracket f v' w := by
  simp only [bracket, Pi.sub_apply, map_sub, sub_mul, smul_sub, integralZ_sub]

theorem bracket_sub_right (f v w w') :
    bracket f v (w-w') = bracket f v w - bracket f v w' := by
  simp only [bracket, Pi.sub_apply, mul_sub, smul_sub, integralZ_sub]

theorem bracket_add_right (f v w w') :
    bracket f v (w+w') = bracket f v w + bracket f v w' := by
  simp only [bracket, Pi.add_apply, mul_add, smul_add, integralZ_add]

theorem bracket_real (f v w) (c : K) :
    bracket f v (c • w) = c • bracket f v w := by
  rw [bracket, bracket, ← integralZ_smul]
  refine integralZ_congr fun _ _ => ?_
  rw [Pi.smul_apply, mul_smul_comm, smul_comm]

variable [Backing]

theorem bracket_est {b : Ultra.Budget} (tiny : mu ≺ₖ[b] 1)
    (hv : SoftZ v) (hw : SoftZ w) (l : Lifts f) {m : K}
    (h : ∀ x, f x ≲ₖ[b] m) :
    (bracket f v w).abs ≲ₖ[b] m * sob 2 v * sob 2 w := by
  let z := (bracket f v w).abs
  let d := m * sob 2 v * sob 2 w
  have imp (r : K) (s : r ≺ₖ[b] 1) : r * z ≺ₖ₀[b] d := by
    have a := integrate_littleC ((bracket_int hv hw l).const_smul r)
      ((integ_abs hw.integrableZ).const_smul |m * sob 2 v|) (fun _ =>
        mul_nonneg (abs_nonneg _) (KC.abs_nonneg _)) (b := b) (by
          intro y
          rw [smul_eq_mul]
          otame [abs_sob hv y, s, h (y 1)])
    rw [integralZ_smul, integralZ_smul, smul_eq_mul] at a
    change (r • bracket f v w).abs ≺ₖ₀[b] _ at a
    unfold d z
    otame [a, l1_sob hw]
  change z ≲ₖ[b] d
  by_contra e
  otame [imp (d/z) (by otame [e]), imp mu tiny, mu_pos, e]

variable [ElemTheory]

theorem jump_bound (hv : SoftZ v) (hw : SoftZ w) :
    (bracket jump v w).abs ≲ₖ 1 * sob 2 v * sob 2 w :=
  bracket_est mu_tiny hv hw layer.lift fun x => by rw [jump_step]; otame [step_limited x]

def pad (v : Orbital) (y : Y) := (1+spike (y 1)) * (v y).abs ^ 2

theorem pad_int (hv : SoftZ v) : IntegrableZ (pad v) volumeZ :=
  (soft_sq hv).integrableZ.mul_left ((LiftsOn.const _).add
    (layer.slope.comp (LiftsOn.id.apply _) (Set.mapsTo_univ ..)))

theorem pad_mass (hv : SoftZ v) (size : sob 3 v ≲ₖ 1) :
    integralZ volumeZ (pad v) ≲ₖ 1 := by
  have e : integralZ volumeZ (pad v) = knorm2 v ^ 2 + (bracket spike v v).re := by
    rw [← sq_norm hv, bracket, re_integralZ, ← integralZ_add]
    refine integralZ_congr fun _ _ => ?_
    rw [pad, square_complex, add_mul, one_mul, KC.smul_re]
  have s : sob 2 (D 1 v) ≲ₖ 1 := by
    have n : knorm (Pi.single 1 1 : Y) = 1 := by
      simp [knorm, pairZ_pi, pairZ_k, Pi.single_apply]
    refine (sob_dif hv 2 _).trans ?_
    rw [n, one_mul]; exact size
  rw [e, eq_neg_of_add_eq_zero_left (layer.vertical hv hv)]
  otame [size, norm_weaker hv 3, jump_bound (softD hv 1) hv,
    jump_bound hv (softD hv 1), s, sob_mono hv (by decide : 2 ≤ 3)]

theorem bracket_tiny (hv : SoftZ v) (hw : SoftZ w) (l : Lifts f)
    (h : ∀ x, f x ≺ₖ₀ 1 + spike x)
    (bv : sob 3 v ≲ₖ 1) (bw : sob 3 w ≲ₖ 1) :
    (bracket f v w).abs ≺ₖ 1 := by
  have a := integrate_littleC (bracket_int hv hw l) ((pad_int hv).add (pad_int hw))
    (fun y => by have := spike_nn (y 1); unfold pad; positivity)
    (b := Ultra.Budget.base) (by
      intro y
      unfold pad
      otame [h (y 1), spike_nn (y 1)])
  rw [integralZ_add] at a
  unfold bracket
  otame [a, pad_mass hv bv, pad_mass hw bw]

end Test

/-!
## Load — Traction per species

Compute stress by the two phase amplitudes and control its change.
-/

section Load

open Point hiding step
open scoped Backing

variable [Zoom]

def work (f : K → K) (U V : Orbital) : K :=
  (bracket f U (kNumber V) - bracket f (kNumber U) V).im

def traction (f : K → K) (i : Species) (U A B : Orbital) : K :=
  i.σ * (bracket f U A).re + work f U B

def pull (p : Pairing) (u v : States) (i : Species) :=
  traction (shadeWeight p u i) i (u i 0) (unitBeat p v i 0) (unitBeat p v i (K.pi/2))

variable [Backing] {f f' : K → K} {i : Species} {U U' A A' B B' : Orbital} {δ : K}

theorem tr_price (s : SoftZ U) (a : SoftZ A) (b : SoftZ B)
    (l : Lifts f) (h : ∀ x, f x ≲ₖ[mist] δ) (i) :
    traction f i U A B ≲ₖ[mist] δ * sob 4 U * (sob 4 A + sob 4 B) := by
  unfold traction work
  have sm := sob_number s 2
  have bm := sob_number b 2
  norm_num only [Nat.reduceAdd] at sm bm
  have n : 2 ≤ 4 := by decide
  otame [bracket_est mu_mist s a l h, bracket_est mu_mist s b.kNumber l h,
    bracket_est mu_mist s.kNumber b l h, sm, bm, sigma_sq i,
    sob_mono s n, sob_mono a n, sob_mono b n]

structure Mild (U : Orbital) : Prop where
  soft : SoftZ U
  bound : sob 4 U ≲ₖ[mist] 1

omit [Backing] in
theorem tr_weight (f f' i U A B) :
    traction f i U A B - traction f' i U A B = traction (f-f') i U A B := by
  simp only [traction, work, bracket_sub_f, KC.sub_im, KC.sub_re]
  ring

theorem tr_data (s : Mild U) (t : Mild U') (a : Mild A) (b : Mild B) (a' : Mild A') (b' : Mild B')
    (l : Lifts f) (h : ∀ x, f x ≲ₖ[mist] 1) (i) :
    traction f i U A B - traction f i U' A' B' ≲ₖ[mist]
      sob 4 (U-U') + sob 4 (A-A') + sob 4 (B-B') := by
  have e : traction f i U A B - traction f i U' A' B' =
      traction f i (U-U') A B + traction f i U' (A-A') (B-B') := by
    simp only [traction, work, packetOp_kNumber.map_sub s.soft t.soft,
      packetOp_kNumber.map_sub b.soft b'.soft, bracket_sub_left, bracket_sub_right,
      KC.sub_re, KC.sub_im]
    ring
  rw [e]
  have r := tr_price (soft_sub s.soft t.soft) a.soft b.soft l h i
  have r' := tr_price t.soft (soft_sub a.soft a'.soft) (soft_sub b.soft b'.soft) l h i
  otame [r, r', t.bound, a.bound, b.bound]

theorem stress_angles (a b c d : K) :
    (∫ᶻ x, 2 * K.cos x * (K.cos x * a + K.sin x * b) +
      2 * K.sin x * (K.cos x * c + K.sin x * d) ∂circleZ) = a + d := by
  have m := circleZ_neg (PeriodicAngle.sin.mul PeriodicAngle.cos) (by oclear)
  simp only [K.sin_neg, K.cos_neg, neg_mul, integralZ_neg] at m
  calc
    _ = (∫ᶻ x, 2*a + 2*(d-a) * K.sin x ^ 2 + 2*(b+c) * (K.sin x * K.cos x) ∂circleZ) :=
      integralZ_congr fun x _ => by linear_combination 2*a*K.sin_sq_add_cos_sq x
    _ = _ := by
      rw [integralZ_add, integralZ_add, integralZ_const_mul _ (2*(d-a)),
        integralZ_const_mul _ (2*(b+c)), circleZ_const, sin_square, neg_eq_self.mp m]
      ring

variable {p q : Pairing} {u u' v v' : States} {g g' : Pin}

namespace Beat
variable (h : Beat p u v g)
include h

theorem mild (hi : i ∈ active false) : Mild (u i 0) :=
  ⟨h.soft hi 0, (h.sob_bound hi 4).up⟩

theorem mild_v (hi : i ∈ active false) (ψ) : Mild (unitBeat p v i ψ) :=
  ⟨(h.unit_ceil hi ψ).soft, h.unit_size hi ψ⟩

theorem pull_size (hi : i ∈ active false) : pull p u v i ≲ₖ[mist] 1 := by
  refine (tr_price (h.soft hi 0) (h.mild_v hi _).soft (h.mild_v hi _).soft (h.shade_lifts i)
    (fun x => (h.shade_size i x).up) i).trans ?_
  otame [h.unit_size hi 0, h.unit_size hi (K.pi/2), h.sob_bound hi 4]

theorem stress_eq :
    p.stress u v = ∑ i ∈ active false, mass p i * (rad p i * pull p u v i) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  let U := u i 0
  let f := shadeWeight p u i
  let A := unitBeat p v i 0
  let B := unitBeat p v i (K.pi/2)
  have a : SoftZ A := (h.mild_v hi _).soft
  have b : SoftZ B := (h.mild_v hi _).soft
  rw [pull, traction, ← stress_angles _ (i.σ * (bracket f U B).re) (work f U A),
    ← integralZ_const_mul, ← integralZ_const_mul]
  refine integralZ_congr fun ψ _ => ?_
  rw [h.mass_eq hi, h.width_eq hi, h.const hi]
  congr 1
  calc
    _ = 2 * i.σ * K.cos ψ * (bracket f U (v i ψ)).re +
        K.sin ψ * (2 * work f U (v i ψ)) := by
      have e := (h.primitive i).current (h.soft hi 0) ((h.lines hi).gal ψ).soft
      change _ = 2 * work f U (v i ψ) at e
      rw [← e, bracket, re_integralZ, ← integralZ_const_mul, ← integralZ_const_mul, ← integralZ_add]
      refine integralZ_congr fun _ _ => ?_
      rw [KC.smul_re]
      simp only [U, f, height, shadeWeight]
      ring
    _ = _ := by
      have t : v i ψ = rad p i • (K.cos ψ • A + K.sin ψ • B) := by
        unfold A B unitBeat
        rw [smul_add, smul_comm (rad p i), smul_inv_smul₀ (h.rad_pos hi).ne',
          smul_comm (rad p i), smul_inv_smul₀ (h.rad_pos hi).ne']
        exact (h.lines hi).trig ψ
      have sa := soft_real a (K.cos ψ)
      have sb := soft_real b (K.sin ψ)
      unfold work
      rw [t, packetOp_kNumber.map_real (soft_add sa sb), packetOp_kNumber.map_add sa sb,
        packetOp_kNumber.map_real a, packetOp_kNumber.map_real b]
      simp only [bracket_real, bracket_add_right, KC.add_re, KC.add_im, KC.sub_im, KC.smul_re,
        KC.smul_im, U, f, A, B]
      ring

end Beat

theorem Turn.pull_diff (t : Turn p q u u' v v' g g' δ) (hi : i ∈ active false) :
    pull p u v i - pull q u' v' i ≲ₖ[mist] δ := by
  have a := tr_data (t.left.mild hi) (t.right.mild hi) (t.left.mild_v hi 0)
    (t.left.mild_v hi (K.pi/2)) (t.right.mild_v hi 0) (t.right.mild_v hi (K.pi/2))
    (t.left.shade_lifts i) (fun x => (t.left.shade_size i x).up) i
  have b := tr_price (t.right.soft hi 0) (t.right.mild_v hi 0).soft
    (t.right.mild_v hi (K.pi/2)).soft
    (show Lifts (shadeWeight p u i - shadeWeight q u' i) from
      (t.left.shade_lifts i).sub (t.right.shade_lifts i))
    (t.change_data.shade_diff hi) i
  rw [← tr_weight] at b
  unfold pull
  rw [← sub_add_sub_cancel _ (traction (shadeWeight p u i) i (u' i 0)
    (unitBeat q v' i 0) (unitBeat q v' i (K.pi/2)))]
  otame [a, b, t.right.unit_size hi 0, t.right.unit_size hi (K.pi/2), t.right.sob_bound hi 4,
    t.change_data.state hi 4, t.secant hi 0, t.secant hi (K.pi/2)]

theorem lead_cost (o) :
    traction jump (.outer o) (seed o.2) (lead o 0) (lead o (K.pi/2)) =
      2 * chi o.2 := by
  have l : lead o 0 = (Species.outer o).σ • W o.2 := by simp [lead]
  have r : lead o (K.pi/2) = -KC.I • T o.2 := by simp [lead]
  rw [l, r, traction, bracket_real, KC.smul_re, ← mul_assoc, ← pow_two, sigma_sq, one_mul,
    work, packetOp_kNumber.map_smul (T_ceil _).soft]
  unfold bracket chi
  rw [re_integralZ, ← integralZ_sub, im_integralZ, ← integralZ_add, ← integralZ_const_mul]
  refine integralZ_congr fun _ _ => ?_
  simp [jump_step]
  ring

variable [ElemTheory]

theorem tr_step {o} (h : Full false p u) (s : SoftZ U) (a : SoftZ A) (b : SoftZ B)
    (su : sob 5 U ≲ₖ 1) (sa : sob 5 A ≲ₖ 1) (sb : sob 5 B ≲ₖ 1) :
    traction (shadeWeight p u (.outer o)) i U A B - traction jump i U A B ≺ₖ 1 := by
  let f := shadeWeight p u (.outer o) - jump
  have l : Lifts f := (h.shade_lifts _).sub layer.lift
  have small x : f x ≺ₖ₀ 1 + spike x := by
    rw [show f x = _ from Pi.sub_apply _ _ _, jump_step]
    exact h.shade_close o x
  have u3 := (sob_weaker s (show 3 ≤ 5 by decide)).trans su
  have d := bracket_tiny s a l small u3 ((sob_weaker a (by decide)).trans sa)
  have n := sob_number s 3
  have m := sob_number b 3
  norm_num only [Nat.reduceAdd] at n m
  have e := bracket_tiny s b.kNumber l small u3 (by otame [m, sb])
  have g := bracket_tiny s.kNumber b l small (by otame [n, su])
    ((sob_weaker b (by decide)).trans sb)
  rw [tr_weight, traction, work]
  otame [d, e, g, sigma_sq i]

theorem Beat.pull_outer (h : Beat p u v g) (o) :
    pull p u v (.outer o) - 2 * chi o.2 ≺ₖ 1 := by
  let i := Species.outer o
  have hi : i ∈ active false := outer_active _
  have s : Mild i.template := ⟨i.template_soft, (i.template_sob _).up⟩
  have t ψ : Mild (lead o ψ) := ⟨(lead_ceil ..).soft, (lead_bound ..).up⟩
  rw [← lead_cost, ← sub_add_sub_cancel _ (traction (shadeWeight p u i) i i.template
    (lead o 0) (lead o (K.pi/2)))]
  refine KStrict.add ?_ (tr_step (o := o) h.toFull s.soft (t _).soft (t _).soft
    (i.template_sob _) (lead_bound ..) (lead_bound ..))
  refine KStrict.down ((tr_data (h.mild hi) s (h.mild_v hi 0)
    (h.mild_v hi _) (t _) (t _) (h.shade_lifts i) (fun x => (h.shade_size i x).up)
    i).trans_strict ?_)
  have d : sob 4 (u i 0 - i.template) ≲ₖ mu := (h.up 4).outer rfl o (enough 4)
  otame [d, mu_mist, h.outer_limit o 0, h.outer_limit o (K.pi/2)]

end Load

/-!
## Balance — Tuning law

Putting together the orientations and masses.
-/

section Balance

open Point hiding step
open scoped Backing
variable [Zoom] {k : Kit} {f : Species → K} {z z' : K}
  {u u' v v' : States} {g g' : Pin}

local notation "p" => k.uniform f z
local notation "q" => k.uniform f z'

theorem change_weight (k : Kit) (z z' o) :
    k.weight z o - k.weight z' o = if o = tunedOuter then z-z' else 0 := by
  rw [Kit.weight, Kit.weight, add_sub_add_left_eq_sub]
  split <;> simp

theorem kit_move : Move false p q (mu * (z-z')) where
  rad _ := rfl
  mass {i} hi := by
    rcases split_active hi with ⟨b, rfl⟩ | ⟨o, rfl⟩
    · change k.frac z _ - k.frac z' _ ≲ₖ[mist] _
      rw [Kit.frac_main, Kit.frac_main, Kit.mainFrac, Kit.mainFrac, sub_sub_sub_cancel_left,
        ← mul_sub, add_sub_add_comm, change_weight, change_weight, ← neg_sub z z']
      split_ifs <;> kgrow []
    · rw [kit_outer_mass, kit_outer_mass, ← mul_sub, change_weight]
      split <;> kgrow []

theorem split_sum (F : Species → K) :
    ∑ i ∈ active false, F i = (∑ b, F (.main b)) + ∑ o, F (.outer o) := by
  rw [show active false =
    Finset.univ.image Species.main ∪ Finset.univ.image Species.outer by decide,
    Finset.sum_union (by decide), Finset.sum_image, Finset.sum_image]
  · exact fun _ _ _ _ e => by cases e; rfl
  · intro a _ b _
    cases a <;> cases b <;> simp [Species.main]

def loadMain (data : Pairing) (u v : States) (b : Bool) :=
  mu * (mass data (.main b) * (rad data (.main b) * pull data u v (.main b)))

def rate (data : Pairing) (u v : States) (o : Outer) :=
  mu^2 * rad data (.outer o) * pull data u v (.outer o)

variable [Backing]

namespace Beat
variable (h : Beat (k.uniform f z) u v g)
include h

theorem scaled :
    mu * (p).stress u v =
      (∑ b, loadMain p u v b) + ∑ o, k.weight z o * rate p u v o := by
  rw [h.stress_eq, Finset.mul_sum, split_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => by rw [kit_outer_mass, rate]; ring)

theorem load_small (b) : loadMain p u v b ≺ₖ₀ 1 := by
  unfold loadMain
  otame [mu_mist, h.mass_main b, h.rad_main b, h.pull_size (main_active _ b)]

theorem rate_limit [ElemTheory] (hk : k.Plain) (hf : k.Tuned f) (hz : z ≺ₖ 1) (o) :
    rate p u v o - k.α o * (2 * chi o.2) ≺ₖ 1 := by
  have e : mu^2 * rad p (.outer o) - k.α o ≺ₖ 1 := by
    rw [mu_sq, ← inv_mul_cancel_left₀ halo_pos.ne' (k.α o), ← mul_sub]
    otame [kit_outer_rad hk hf hz o, halo_pos]
  rw [rate, ← sub_add_sub_cancel _ (mu^2 * rad p (.outer o) * (2 * chi o.2)), ← mul_sub,
    ← sub_mul]
  otame [e, h.pull_outer o, Apex.peak.chi_bound o.2, h.rad_outer rfl o, mu_sq]

end Beat

namespace Turn
variable (t : Turn (k.uniform f z) (k.uniform f z') u u' v v' g g' (mu * (z-z')))
include t

theorem load_diff (b) : loadMain p u v b - loadMain q u' v' b ≺ₖ₀ z - z' := by
  have i := main_active false b
  rw [loadMain, loadMain, ← t.move.rad i, ← mul_sub,
    ← sub_add_sub_cancel _ (mass p (.main b) * (rad p (.main b) * pull q u' v' (.main b))),
    ← mul_sub, ← mul_sub, ← sub_mul]
  otame [mu_mist, t.move.mass i, t.left.mass_main b, t.left.rad_main b,
    t.pull_diff i, t.right.pull_size i]

theorem rate_diff (o) : rate p u v o - rate q u' v' o ≺ₖ₀ z - z' := by
  have i := outer_active o
  rw [rate, rate, ← t.move.rad i, ← mul_sub]
  otame [t.pull_diff i, t.left.rad_outer rfl o, mu_sq, mu_mist]

end Turn

variable [ElemTheory]

theorem stress (hk : k.Plain) (hf : k.Tuned f) (hz : z ≺ₖ 1)
    (hu : Unmod false p u) (r : Response p u v) :
    mu * (p).stress u v - pressure k ≺ₖ 1 := by
  obtain ⟨g, h⟩ := response_beat (full hu) r
  rw [h.scaled, pressure, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  have a := KLittle.sum (s := Finset.univ) (fun b _ => h.load_small b)
  suffices (∑ o, (k.weight z o * rate p u v o - 2 * (k.α o * k.b o * chi o.2))) ≺ₖ₀ 1 by
    otame [a, this]
  refine KLittle.sum fun o _ => ?_
  rw [show 2 * (k.α o * k.b o * chi o.2) = k.b o * (k.α o * (2 * chi o.2)) by ring,
    ← sub_add_sub_cancel _ (k.weight z o * (k.α o * (2 * chi o.2))), ← mul_sub, ← sub_mul]
  otame [h.rate_limit hk hf hz o, Kit.Plain.weight_tiny (k := k) hz o,
    Apex.peak.chi_bound o.2, hk.scale o, hk.weight_z hz o]

theorem secant (hk : k.Plain) (hf : k.Tuned f) (hz : z ≺ₖ 1) (hz' : z' ≺ₖ 1) (ne : z ≠ z')
    (hu : Unmod false p u) (hu' : Unmod false q u')
    (r : Response p u v) (r' : Response q u' v') :
    mu * ((p).stress u v - (q).stress u' v') - pressureSlope k * (z-z') ≺ₖ z - z' := by
  obtain ⟨g, h⟩ := response_beat (full hu) r
  obtain ⟨g', h'⟩ := response_beat (full hu') r'
  have t : Turn p q u u' v v' g g' (mu * (z-z')) :=
    ⟨h, h', kit_move, fun _ _ => rfl⟩
  have a := KLittle.sum (s := Finset.univ) (fun b _ => t.load_diff b)
  rw [Finset.sum_sub_distrib] at a
  have b : (∑ o,
      (k.weight z o * rate p u v o - k.weight z' o * rate q u' v' o -
        if o = tunedOuter then pressureSlope k * (z-z') else 0)) ≺ₖ₀ z-z' := by
    refine KLittle.sum fun o _ => ?_
    rw [← sub_add_sub_cancel (_*_) (k.weight z' o * rate p u v o),
      ← mul_sub, ← sub_mul, change_weight, add_sub_right_comm]
    refine KLittle.add ?_ (by otame [t.rate_diff o, hk.weight_z hz' o])
    split
    next e =>
      subst o
      rw [show pressureSlope k = k.α tunedOuter * (2 * chi tunedOuter.2) by
        unfold pressureSlope tunedOuter; dsimp; ring,
        mul_comm _ (z-z'), ← mul_sub]
      otame [h.rate_limit hk hf hz tunedOuter]
    next => otame []
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)] at b
  rw [mul_sub, h.scaled, h'.scaled, add_sub_add_comm, add_sub_assoc]
  otame [a, b, sub_ne_zero.mpr ne]

end Balance

/-!
## Finish — Conclusion

This supplies all of `Static.API`.
-/

section Finish

theorem api [Backing] [ElemTheory] : API where
  mesh := mesh
  satellite := satellite
  build := Construction.builder
  doublet h := (full h).doublet ((full h).radial false) ((full h).radial true)
  broad h := (full h).cap (broad_active _)
  gap := gap_exists
  elevated := elevated
  exclude h _ _ _ _ eigen := (full h).exclude eigen
  anis_bound := anis_bound
  stress := stress
  secant := secant

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Static.api

end Finish

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static
