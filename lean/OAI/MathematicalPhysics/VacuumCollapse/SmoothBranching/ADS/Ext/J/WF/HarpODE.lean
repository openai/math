module
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HardTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Radial Hermite asymptotics

Proof of `HermiteTheory`.

* Interior: exact WKB via convergent transport iteration. The two
  conjugate solutions are built with a coupled condition for the
  initial slope. Their coefficients in front of the oscillations are
  slow on the local energy-gap scale, not the faster wave scale.
  The leading term has even the center sign and Wallis normalization.
* Forbidden: exact vanishing by the ODE barrier.
* Turn: no phase extraction; full wave slow enough by ODE.

Heat-kernel-free accompaniment to ADS jbelt and janchor. See also F.

Also provides scalar equation tools:

* `hol_of_ode`: local regularity upgrade by Volterra iteration.
* `forbidden`: the forbidden-region exponential bound (exact zero).
* `Center`: exact amplitude and sign at zero using ladder relations.
* `Radial.solution` and `Beam.Transport.wave_eq`: reconstruct the Hermite
  function on the allowed interval, given a solution of the exact transport
  equation with the center condition. Proof by monotonicity of energy.
* `Volterra`: iteration for regular families, used to sum the WKB series.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

noncomputable section
@[expose] public section
section
open scoped KArith

open ZoomCalc Set
open scoped ComplexConjugate

variable [Zoom]

section

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [IntegrationTheory]

variable {p : ℝ} {a x : K} {f : K → B}

omit [IntegrationTheory] in
theorem dist_uIcc {z : K} (hz : z ∈ uIcc a x) : |z - a| ≤ |x - a| := by
  rcases mem_uIcc.mp hz with ⟨h, h'⟩|⟨h, h'⟩
  · rwa [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (h.trans h')),
      sub_le_sub_iff_right]
  · rwa [abs_of_nonpos (sub_nonpos.mpr h'), abs_of_nonpos (sub_nonpos.mpr (h.trans h')),
      neg_le_neg_iff, sub_le_sub_iff_right]

omit [IntegrationTheory] in
theorem segment_disc (hx : x ∈ disc p a) : uIcc a x ⊆ disc p a :=
  fun _ hz => (mem_disc.mp hx).of_abs_le (dist_uIcc hz)

private theorem intLift (hl : LiftsOn f (disc p a)) :
    LiftsOn (fun z => integralZ (boxZ a z) f) (disc p a) := by
  apply liftsOn_boxZ (.const _) .id
  refine hl.comp (.snd .id) ?_
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  exact segment_disc hx (by simpa only [boxZ_set_k] using hz)

theorem hol_primitive (hl : LiftsOn f (disc p a)) (hh : Hol f (disc p a)) :
    Hol (fun z => integralZ (boxZ a z) f) (disc p a) := by
  intro γ hγ hr
  have seg (t) (ht : t ∈ delta) : (boxZ a (γ t)).set ⊆ disc p a := by
    rw [boxZ_set_k]
    exact segment_disc (hr ht)
  apply arc_boxZ (.const _) hγ (fun t ht => hl.mono (seg t ht))
  intro x hx
  apply hh.arc _ (fun t ht => seg t ht (Cart.mapsTo_boxMap _ _ hx))
  have eqb (z) : Cart.boxMap a z x = a + (z - a) * x := Cart.coord_boxMap a z x ()
  simp only [eqb]
  exact (Arc.const a).add ((hγ.sub (.const _)).mul (.const _))

/-- Transfer regularity to a differentiated function's primitive. -/
theorem hol_of_deriv {y : K → B} (ly : LiftsOn y (disc p a)) (lf : LiftsOn f (disc p a))
    (d : ∀ x ∈ disc p a, HasDifZ y x 1 (f x)) (h : Hol f (disc p a)) :
    Hol y (disc p a) := by
  apply ((hol_primitive lf h).add (Hol.const (y a))).congr
  intro x hx
  beta_reduce
  rw [integralZ_eq_sub (ly.mono (segment_disc hx)) (lf.mono (segment_disc hx))
    (fun _ hz => d _ (segment_disc hx (uIoo_subset_uIcc_self hz))), sub_add_cancel]

variable [GenericTheory]

theorem price_prim {r : ℝ} {s : Set K} (hl : LiftsOn f s) (sub : uIcc a x ⊆ s)
    (hx : Price r (x - a)) (h : ∀ z ∈ uIcc a x, Price p (f z)) :
    Price (r+p) (integralZ (boxZ a x) f) :=
  price_integralZ_finite (by rwa [boxZ_mass_k]) (by rw [boxZ_set_k]; exact hl.mono sub)
    (by rwa [boxZ_set_k])

omit [IntegrationTheory] [GenericTheory] in
theorem uIcc_segment {z : K} (hz : z ∈ uIcc a x) : uIcc a z ⊆ uIcc a x :=
  uIcc_subset_uIcc left_mem_uIcc hz

/-- Local Volterra line operator. -/
private def start (y : K → B) (a : K) (f : K → B) : K → B :=
  fun t => integralZ (boxZ a t) f + y a

private theorem start_price {q r : ℝ} {g y : K → B} (hx : x ∈ disc p a)
    (cost : Price r (x-a)) (lf : LiftsOn f (disc p a)) (ly : LiftsOn y (disc p a))
    (lg : LiftsOn g (disc p a)) (d : ∀ z ∈ disc p a, HasDifZ y z 1 (g z))
    (h : ∀ z ∈ uIcc a x, Price q (f z - g z)) :
    ∀ z ∈ uIcc a x, Price (r + q) (start y a f z - y z) := by
  intro z hz
  have s := (uIcc_segment hz).trans (segment_disc hx)
  have k := price_prim (lf.sub lg) s (cost.of_abs_le (dist_uIcc hz)) (fun _ hy => h _ (uIcc_segment hz hy))
  rw [integralZ_sub, integralZ_eq_sub (ly.mono s) (lg.mono s)
    (fun _ hy => d _ (s (uIoo_subset_uIcc_self hy)))] at k
  simpa only [start, sub_sub_eq_add_sub] using k

/-- The local frequency scale of a solution is controlled by that of the
forcing and by the square-root size (and regularity) of the potential. -/
theorem hol_of_ode [ArcTheory] {y v : K → B} {V : K → K}
    (ly : LiftsOn y (disc p a)) (lv : LiftsOn v (disc p a))
    (d : ∀ z ∈ disc p a, HasDifZ y z 1 (v z))
    (ode : ∀ z ∈ disc p a, HasDifZ v z 1 (V z • y z + f z))
    (lV : LiftsOn V (disc p a)) (hV : Hol V (disc p a))
    (lf : LiftsOn f (disc p a)) (hf : Hol f (disc p a))
    (size : ∀ z ∈ disc p a, Price (-2*p) (V z)) : Hol y (disc p a) := by
  let op (u : K → B) (z) := V z • u z + f z
  let seq : ℕ → K → B := Nat.rec (fun _ => 0) fun _ u => start y a (start v a (op u))
  have lifts {u} (l : LiftsOn u (disc p a)) : LiftsOn (op u) (disc p a) := (lV.smul l).add lf
  have sec {u} (l : LiftsOn u (disc p a)) : LiftsOn (start v a (op u)) (disc p a) :=
    (intLift (lifts l)).add (.const _)
  have ls n : LiftsOn (seq n) (disc p a) := by
    induction n with
    | zero => exact .const _
    | succ n ih => exact (intLift (sec ih)).add (.const _)
  have hs n : Hol (seq n) (disc p a) := by
    induction n with
    | zero => exact .const _
    | succ n ih =>
      apply Hol.add _ (.const _)
      exact hol_primitive (sec (ls n))
        ((hol_primitive (lifts (ls n)) ((hV.smul ih).add hf)).add (.const _))
  suffices cv : ∀ x ∈ disc p a, Convs (seq · x) (y x) by
    intro γ hg rg
    exact arc_of_convs (fun n => (hs n).arc hg rg) (fun _ h => cv _ (rg h))
  intro x hx
  obtain ⟨r, hr, cost⟩ := mem_disc.mp hx
  have compact : CompactZ (uIcc a x) := boxZ_set_k a x ▸ MeasureZ.compact_set (boxZ a x)
  obtain ⟨b, hb⟩ := compact.exists_price_image (ly.mono (segment_disc hx))

  have bd n : ∀ z ∈ uIcc a x, Price (b + (n:ℕ)*(2*(r-p))) (seq n z - y z) := by
    induction n with
    | zero =>
      intro z hz
      change Price _ (0 - y z)
      simpa only [zero_sub, Nat.cast_zero, zero_mul, add_zero] using (hb z hz).neg
    | succ n ih =>
      rw [Nat.cast_succ, show b + ((n : ℝ)+1)*_ =
        r + (r + (-2*p + (b + n*(2*(r-p))))) from by karith]
      apply start_price hx cost (sec (ls n)) ly lv d
      apply start_price hx cost (lifts (ls n)) lv (lifts ly) ode
      intro z hz
      simp only [op, add_sub_add_right_eq_sub, ← smul_sub]
      exact (size _ (segment_disc hx hz)).smul (ih z hz)
  intro p'
  have hp := sub_pos.mpr hr
  filter_upwards [Filter.eventually_ge_atTop ⌈(p'-b)/(2*(r-p))⌉₊] with n hn
  exact (bd n x right_mem_uIcc).mono (sub_le_iff_le_add'.mp <|
    (div_le_iff₀ (by positivity : 0 < 2*(r-p))).mp (Nat.ceil_le.mp hn))

end

section Forbidden

/-- Monotonicity via K mean value theorem. -/
theorem end_mono [IntegrationTheory] {f g : K → K} {a b : K} (h : a < b)
    (l : LiftsOn f (Icc a b)) (d : ∀ x ∈ Icc a b, HasDifZ f x 1 (g x))
    (nn : ∀ x ∈ Icc a b, 0 ≤ g x) : f a ≤ f b := by
  obtain ⟨x, hx, e⟩ := mean_valueZ h l (fun x hx => d x (Ioo_subset_Icc_self hx))
  apply sub_nonneg.mp
  rw [e]
  exact mul_nonneg (nn x (Ioo_subset_Icc_self hx)) (sub_nonneg.mpr h.le)

theorem dark {z : K} (hz : 0 ≤ z) (big : ¬ Price 0 z) : K.exp (-z) = 0 := by
  have ok := ExpOK.of_nonpos (neg_nonpos.mpr hz)
  by_contra h
  have := (K.exp_pos_iff ok).mp ((K.exp_nonneg ok).lt_of_ne (Ne.symm h))
  rw [neg_neg, expOK_iff] at this
  obtain ⟨p, hp⟩ := this
  exact big ((Price.log _).of_le hz hp)

variable [IntegrationTheory] [ElemTheory]

/-- In the middle of a sufficiently long forbidden interval, a
homogeneous solution vanishes. We use a flux monotone in each direction. -/
theorem forbidden {y v V : K → K} {a h c : K} (len : 0 < h) (pos : 0 < c)
    (big : ¬ Price 0 (c*h))
    (ly : LiftsOn y (Icc (a-h) (a+h))) (lv : LiftsOn v (Icc (a-h) (a+h)))
    (d : ∀ x ∈ Icc (a-h) (a+h), HasDifZ y x 1 (v x))
    (ode : ∀ x ∈ Icc (a-h) (a+h), HasDifZ v x 1 (V x * y x))
    (barrier : ∀ x ∈ Icc (a-h) (a+h), c^2 ≤ V x) :
    y a = 0 := by
  let flux b x := K.exp (-(b*(x-a))) * y x * (v x + b/2*y x)
  have mono (b l r : K) (lt : l < r) (bb : b^2 = c^2) (sub : Icc l r ⊆ Icc (a-h) (a+h))
      (nn : ∀ x ∈ Icc l r, 0 ≤ b*(x-a)) : flux b l ≤ flux b r := by
    have ok x hx := ExpOK.of_nonpos (neg_nonpos.mpr (nn x hx))
    apply end_mono (g := fun x => K.exp (-(b*(x-a))) * (v x ^ 2 + (V x - b^2/2)*y x^2)) lt
    · exact (((LiftsOn.neg (.mul (.const b) (.sub .id (.const a)))).exp ok).mul (ly.mono sub)).mul
        ((lv.mono sub).add ((LiftsOn.const _).mul (ly.mono sub)))
    · intro x hx
      have dey := d x (sub hx)
      have de := (HasDifZ.neg (.mul (.const b) (HasDifZ.id.sub (.const a)))
        (v := 1)).exp (ok x hx)
      exact ((de.mul dey).mul ((ode x (sub hx)).add ((HasDifZ.const (b/2)).mul dey))).congr_value
        (by karith)
    · intro x hx
      have cp : b^2/2 ≤ V x := (by rw [bb]; exact half_le_self (sq_nonneg c) :
        b^2/2 ≤ c^2).trans (barrier x (sub hx))
      have vv := sub_nonneg.mpr cp
      exact mul_nonneg (K.exp_nonneg (ok x hx)) (by positivity)
  have left := sub_lt_self a len
  have right := lt_add_of_pos_right a len
  have e := dark (mul_nonneg pos.le len.le) big
  have r := mono c _ _ right rfl (Icc_subset_Icc left.le le_rfl)
    (fun _ hx => mul_nonneg pos.le (sub_nonneg.mpr hx.1))
  have l := mono (-c) _ _ left (neg_sq _) (Icc_subset_Icc le_rfl right.le)
    (fun _ hx => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr pos.le) (sub_nonpos.mpr hx.2))
  simp only [flux, sub_self, mul_zero, neg_zero, K.exp_zero, one_mul, add_sub_cancel_left,
    sub_sub_cancel_left, neg_mul_neg, e, zero_mul] at r l
  by_contra hy
  karith [r, l, mul_pos pos (sq_pos_of_ne_zero hy)]

end Forbidden

namespace Center

/-! ## Exact Cauchy data at the center

We record both sign and size from the ladder relations, including
for nonstandard levels. Use consecutive even indices and a Wallis
sandwich. Monotonicity steps globalize by grid telescoping.
-/

open Hermite

variable {k h : K}

def value (k : K) := K.cos (K.pi*k) * H (2*k) 0

private theorem two : IntK 2 := one_add_one_eq_two (R := K) ▸ IntK.one.add .one

private theorem mono [IntegrationTheory] [GenericTheory] (ik : IntK k) (hk : 0 ≤ k)
    (f : K → K) (l : LiftsOn f {x | IntK x})
    (s : ∀ j, IntK j → 0 ≤ j → f j ≤ f (j+1)) :
    f 0 ≤ f k := by
  apply sub_nonneg.mp
  rw [← gridBoxZ_telescope .zero ik hk (l.mono (fun _ h => (mem_gridBoxZ_set_k.mp h).1))]
  rw [integralZ_sub, sub_nonneg]
  refine integralZ_mono_finite (gridBoxZ_mass_nonneg ..)
    (l.mono (fun _ h => (mem_gridBoxZ_set_k.mp h).1))
    (l.comp (.add .id (.const _)) (fun _ h => (mem_gridBoxZ_set_k.mp h).1.add .one)) ?_
  intro x hx
  obtain ⟨ix, lo, -⟩ := mem_gridBoxZ_set_k.mp hx
  exact s _ ix lo

variable [ModeTheory]

private theorem lift_value : LiftsOn value {k | IntK k} :=
  ((LiftsOn.mul (.const K.pi) .id).cos).mul (ModeTheory.hermite.lifts.comp
    (.pair (.mul (.const 2) .id) (.const 0)) (fun _ ik => two.mul ik))

private theorem step (ik : IntK k) (hk : 0 ≤ k) :
    ∃ r : K, 0 ≤ r ∧ r ≤ 1 ∧ (2*k+2)*r^2 = 2*k+1 ∧ value (k+1) = r*value k := by
  have ia := (two.mul ik).add .one
  let a := K.sqrt (2*(2*k+1))
  let b := K.sqrt (2*((2*k+1)+1))
  have pa : 0 < a := K.sqrt_pos.mpr (by positivity)
  have pb : 0 < b := K.sqrt_pos.mpr (by positivity)
  refine ⟨a/b, (div_pos pa pb).le, (div_le_one pb).mpr ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ pb.le
    rw [K.sq_sqrt (by positivity), K.sq_sqrt (by positivity)]
    karith
  · rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero _ pb.ne')]
    unfold a b
    rw [K.sq_sqrt (by positivity), K.sq_sqrt (by positivity)]
    karith
  · have u := ModeTheory.hermite.up ia (by positivity) 0
    have d := ModeTheory.hermite.down ia (by positivity) 0
    rw [zero_mul, zero_sub] at u
    rw [zero_mul, zero_add, add_sub_cancel_right] at d
    rw [d] at u
    rw [value, value, mul_add K.pi, mul_one, K.cos_add, K.cos_pi, K.sin_pi,
      show 2*(k+1) = 2*k+1+1 by karith, div_mul_eq_mul_div, eq_div_iff pb.ne']
    change -(a * _) = b * _ at u
    karith [u * K.cos (K.pi*k)]

section

variable [IntegrationTheory] [GenericTheory]

private theorem nonneg (ik : IntK k) (hk : 0 ≤ k) : 0 ≤ value k := by
  suffices value 0 - |value 0| ≤ value k - |value k| by
    have z : 0 < value 0 := by simpa [value] using ModeTheory.hermite.zero_pos
    rw [abs_of_pos z, sub_self, sub_nonneg] at this
    exact (abs_nonneg _).trans this
  refine mono ik hk (fun j => value j - |value j|) (lift_value.sub lift_value.abs) ?_
  intro j ij hj
  obtain ⟨r, p, b, -, e⟩ := step ij hj
  rw [e, abs_mul, abs_of_nonneg p, ← mul_sub]
  exact (one_mul _).symm.trans_le (mul_le_mul_of_nonpos_right b (sub_nonpos.mpr (le_abs_self _)))

private theorem lower (ik : IntK k) (hk : 0 ≤ k) :
    H 0 0 ^ 4 ≤ (4*k+1)*value k ^ 4 := by
  have m := mono ik hk (fun j => (4*j+1)*value j ^ 4)
    ((LiftsOn.add (.mul (.const _) .id) (.const _)).mul (lift_value.pow _))
  simp only [mul_zero, zero_add, one_mul, show value 0 = H 0 0 by simp [value]] at m
  apply m
  intro j ij hj
  obtain ⟨r, -, -, sq, e⟩ := step ij hj
  rw [e, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*j+2)^2)
  rw [mul_assoc (4*(j+1)+1), show r^4 * (2*j+2)^2 = ((2*j+2)*r^2)^2 by karith, sq]
  karith

private theorem upper (ik : IntK k) (hk : 0 ≤ k) :
    (2*k+1)*value k ^ 4 ≤ H 0 0 ^ 4 := by
  have m := mono ik hk (fun j => -((2*j+1)*value j ^ 4))
    (((LiftsOn.add (.mul (.const _) .id) (.const _)).mul (lift_value.pow _)).neg)
  simp only [neg_le_neg_iff, mul_zero, zero_add, one_mul, show value 0 = H 0 0 by simp [value]] at m
  apply m
  intro j ij hj
  obtain ⟨r, -, -, sq, e⟩ := step ij hj
  rw [e, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*j+2)^2)
  rw [mul_assoc (2*(j+1)+1), show r^4 * (2*j+2)^2 = ((2*j+2)*r^2)^2 by karith, sq]
  karith [hj]

private theorem pos (ik : IntK k) (hk : 0 ≤ k) : 0 < value k := by
  refine (nonneg ik hk).lt_of_ne ?_
  intro e
  have lo := (pow_pos ModeTheory.hermite.zero_pos _).trans_le (lower ik hk)
  simp [← e] at lo

end

/-! Identification of both components of the Cauchy data. -/

section
omit [ModeTheory]

theorem parity (i : IntK h) (p : 0 ≤ h) : ∃ k : K, IntK k ∧ 0 ≤ k ∧ (h = 2*k ∨ h = 2*k+1) := by
  obtain ⟨k, ik, le, lt⟩ := IntK.exists_floor (h/2)
  refine ⟨k, ik, not_lt.mp (fun g => ?_), ?_⟩
  · karith [ik.add_one_le .zero g, p, lt]
  · rcases (show 2*k ≤ h by karith [le]).eq_or_lt with e|e
    · exact .inl e.symm
    · rcases ((two.mul ik).add_one_le i e).eq_or_lt with e|e
      · exact .inr e.symm
      · exfalso; karith [((two.mul ik).add .one).add_one_le i e, lt]

private theorem trig2 (ik : IntK k) : K.cos (K.pi * (2*k)) = 1 := by
  have := congrArg KC.re ik.wave_eq_one
  simpa [KC.wave, show 2*K.pi*k = K.pi*(2*k) by karith] using this

private theorem trig (ik : IntK k) : K.sin (K.pi*k) = 0 ∧ K.cos (K.pi*k)^2 = 1 := by
  have c := trig2 ik
  rw [show K.pi*(2*k) = K.pi*k+K.pi*k by karith, K.cos_add] at c
  have s := K.sin_sq_add_cos_sq (K.pi*k)
  constructor
  · exact sq_eq_zero_iff.mp (by karith [c, s])
  · karith [c, s]

end

private theorem odd_zero (ik : IntK k) (hk : 0 ≤ k) : H (2*k+1) 0 = 0 := by
  have := ModeTheory.hermite.reflection ((two.mul ik).add .one) (by positivity) 0
  rw [neg_zero, mul_add, mul_one, K.cos_add, K.cos_pi, K.sin_pi, trig2 ik] at this
  karith [this]

def scale (h : K) := K.sqrt (K.sqrt (2*h+1))

def C (h : K) := K.cos (K.pi*h/2)

def S (h : K) := K.sin (K.pi*h/2)

/-- Center normalization, twice the single-sheet principal coefficient. -/
def radius (h : K) :=
  scale h * H h 0 * C h +
  difZ (H h) 0 1 / scale h * S h

omit [ModeTheory] in
theorem scale_pos (p : 0 ≤ h) : 0 < scale h := K.sqrt_pos.mpr (K.sqrt_pos.mpr (by positivity))

omit [ModeTheory] in
theorem scale_four (p : 0 ≤ h) : scale h ^ 4 = 2*h+1 := by
  unfold scale
  rw [show 4=2*2 by rfl, pow_mul, K.sq_sqrt (K.sqrt_nonneg _), K.sq_sqrt (by positivity)]

theorem lift_radius : LiftsOn radius {h | IntK h ∧ 0 ≤ h} := by
  have u := ModeTheory.hermite.lifts
  let d := {h | IntK h ∧ 0 ≤ h}
  have ph : LiftsOn (fun h => K.pi*h/2) d :=
    LiftsOn.div (.mul (.const _) .id) (.const _) (fun _ _ => by norm_num)
  have root : LiftsOn scale d :=
    (.sqrt (.sqrt (.add (.mul (.const _) .id) (.const _))))
  have deriv : LiftsOn (fun h => difZ (H h) 0 1) d := by
    apply ((LiftsOn.sqrt (.mul (.const 2) .id)).mul
      (u.comp (.pair (.sub .id (.const 1)) (.const 0)) (fun _ a => a.1.sub .one))).congr
    intro h m
    simpa using (ModeTheory.hermite.down m.1 m.2 0).symm
  exact ((root.mul (u.comp (.pair .id (.const 0)) (fun _ a => a.1))).mul ph.cos).add
    ((deriv.div root (fun _ m => (scale_pos m.2).ne')).mul ph.sin)

structure Laws (h : K) : Prop where
  position : scale h * H h 0 = radius h * C h
  slope : difZ (H h) 0 1 / scale h = radius h * S h
  positive : 0 < radius h
  unit : ExactPrice 0 (radius h)

variable [IntegrationTheory] [GenericTheory]

private theorem wallis (ik : IntK k) (hk : 0 ≤ k) (s : K) (p : 0 < s)
    (l : 4*k+1 ≤ s^4) (r : s^4 ≤ 2*(2*k+1)) : ExactPrice 0 (s * value k) := by
  have v := pos ik hk
  have z := ModeTheory.hermite.zero_pos
  have u := ModeTheory.hermite.zero_unit
  constructor
  · apply (u.price.add u.price).of_le (by positivity)
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
    karith [upper ik hk, pow_pos z 4]
  · apply u.low.of_abs_le
    rw [abs_of_pos z, abs_of_pos (mul_pos p v)]
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [mul_pow]
    exact (lower ik hk).trans (mul_le_mul_of_nonneg_right l (by positivity))

private theorem even (ik : IntK k) (hk : 0 ≤ k) : Laws (2*k) := by
  obtain ⟨sin, cos⟩ := trig ik
  have p : 0 ≤ 2*k := by positivity
  have c : C (2*k) = K.cos (K.pi*k) := by unfold C; congr 1; karith
  have s : S (2*k) = 0 := by unfold S; rwa [show K.pi*(2*k)/2 = K.pi*k by karith]
  have d := ModeTheory.hermite.up (two.mul ik) p 0
  rw [odd_zero ik hk, mul_zero, zero_mul, zero_sub, neg_eq_zero] at d
  have e : radius (2*k) = scale (2*k)*value k := by
    rw [radius, s, c, value]; karith
  constructor
  · rw [e, c, value]
    karith [cos * (scale (2*k)*H (2*k) 0)]
  · rw [d, s, mul_zero, zero_div]
  · rw [e]
    exact mul_pos (scale_pos p) (pos ik hk)
  · rw [e]
    apply wallis ik hk _ (scale_pos p)
    all_goals rw [scale_four p]; karith

private theorem odd (ik : IntK k) (hk : 0 ≤ k) : Laws (2*k+1) := by
  obtain ⟨sin, cos⟩ := trig ik
  have p : 0 ≤ 2*k+1 := by positivity
  have shift : K.pi*(2*k+1)/2 = K.pi*k+K.pi/2 := by karith
  have c : C (2*k+1) = 0 := by simp [C, shift, K.cos_add, sin]
  have s : S (2*k+1) = K.cos (K.pi*k) := by simp [S, shift, K.sin_add]
  let a := K.sqrt (2*(2*k+1)) / scale (2*k+1)
  have ap : 0 < a := div_pos (K.sqrt_pos.mpr (by positivity)) (scale_pos p)
  have d := ModeTheory.hermite.down ((two.mul ik).add .one) p 0
  rw [zero_mul, zero_add, add_sub_cancel_right] at d
  have e : radius (2*k+1) = a*value k := by
    rw [radius, d, c, s, value]
    unfold a; karith
  constructor
  · rw [odd_zero ik hk, c, mul_zero, mul_zero]
  · rw [radius, c, mul_zero, zero_add, s, mul_assoc, ← sq, cos, mul_one]
  · rw [e]
    exact mul_pos ap (pos ik hk)
  · have aa : a^4 = (2*(2*k+1))^2 / (2*(2*k+1)+1) := by
      rw [div_pow, scale_four p, show 4 = 2*2 by rfl, pow_mul, K.sq_sqrt (by positivity)]
    rw [e]
    apply wallis ik hk _ ap
    · rw [aa, le_div_iff₀ (by positivity)]
      karith
    · rw [aa, div_le_iff₀ (by positivity)]
      karith [hk]

theorem laws (i : IntK h) (p : 0 ≤ h) : Laws h := by
  obtain ⟨k, ik, hk, rfl|rfl⟩ := parity i p
  · exact even ik hk
  · exact odd ik hk

end Center

/-- A liftable solution of a scalar Schrödinger equation. -/
structure Solution (V : K → K) (s : Set K) (y v : K → K) : Prop where
  lift : LiftsOn y s
  lift' : LiftsOn v s
  d : ∀ x ∈ s, HasDifZ y x 1 (v x)
  ode : ∀ x ∈ s, HasDifZ v x 1 (V x * y x)

namespace Solution

variable {V y v Y w : K → K} {s : Set K}

theorem mono (h : Solution V s y v) {s'} (sub : s' ⊆ s) : Solution V s' y v :=
  ⟨h.lift.mono sub, h.lift'.mono sub, fun x hx => h.d x (sub hx), fun x hx => h.ode x (sub hx)⟩

theorem sub (h : Solution V s y v) (g : Solution V s Y w) : Solution V s (y-Y) (v-w) :=
  ⟨h.lift.sub g.lift, h.lift'.sub g.lift', fun x hx => (h.d x hx).sub (g.d x hx),
   fun x hx => ((h.ode x hx).sub (g.ode x hx)).congr_value (mul_sub ..).symm⟩

/-- Zero initial data in a region where the potential is negative and
nondecreasing along the ray. -/
theorem zero [IntegrationTheory] (h : Solution V s y v)
    (a : y 0 = 0) (b : v 0 = 0) (l : LiftsOn V s) {W : K → K}
    {x : K} (seg : uIcc 0 x ⊆ s) (neg : V x < 0)
    (d : ∀ z ∈ s, HasDifZ V z 1 (W z))
    (nonneg : ∀ z ∈ uIcc 0 x, 0 ≤ W z * x) : y x = 0 := by
  let f z := v z ^ 2 - V z * y z ^ 2
  let g z := -(W z * y z ^ 2)
  have lf : LiftsOn f s := (h.lift'.pow _).sub (l.mul (h.lift.pow _))
  have df z hz : HasDifZ f z 1 (g z) :=
    (((h.ode z hz).pow 2).sub ((d z hz).mul ((h.d z hz).pow 2))).congr_value
      (by unfold g; norm_num; karith)
  obtain ⟨z, hz, e⟩ : ∃ z ∈ uIcc 0 x, f x - f 0 = g z * x := by
    rcases lt_trichotomy 0 x with lt|rfl|gt
    · rw [uIcc_of_le lt.le] at *
      obtain ⟨z, hz, e⟩ := mean_valueZ lt (lf.mono seg) (fun z hz => df z (seg (Ioo_subset_Icc_self hz)))
      exact ⟨z, Ioo_subset_Icc_self hz, by simpa only [sub_zero] using e⟩
    · exact ⟨0, left_mem_uIcc, by rw [sub_self, mul_zero]⟩
    · rw [uIcc_of_ge gt.le] at *
      obtain ⟨z, hz, e⟩ := mean_valueZ gt (lf.mono seg) (fun z hz => df z (seg (Ioo_subset_Icc_self hz)))
      rw [zero_sub, mul_neg, ← neg_inj, neg_neg, neg_sub] at e
      exact ⟨z, Ioo_subset_Icc_self hz, e⟩
  have m : g z * x ≤ 0 := by
    rw [neg_mul, neg_nonpos, mul_right_comm]
    exact mul_nonneg (nonneg z hz) (sq_nonneg _)
  rw [← e, sub_nonpos, show f 0 = 0 by simp [f, a, b]] at m
  by_contra n
  exact (sub_nonpos.mp m).not_gt ((mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero n)).trans_le
    (sq_nonneg _))

end Solution

namespace Radial

open Hermite

def slope (q h x : K) := (K.sqrt |q|).sqrt * K.sqrt |q| * difZ (H h) (K.sqrt |q| * x) 1

def pot (q h x : K) := q^2*x^2 - |q| *(2*h+1)

variable {q h : K}

theorem pot_energy (qp : 0 < q) (h x : K) :
    pot q h x = -q^2*energy q h x := by
  rw [pot, abs_of_pos qp, energy]
  field_simp
  karith

theorem lift_scaled [ModeTheory] (i : IntK h) :
    Lifts (scaled q h) :=
  (LiftsOn.const _).mul (ModeTheory.hermite.lifts.comp (.pair (.const h)
    (.mul (.const _) .id)) (fun _ _ => i))

theorem lift_slope [ModeTheory] (i : IntK h) (p : 0 ≤ h) : Lifts (slope q h) := by
  let x (t : K) := K.sqrt |q| * t
  have l : Lifts x := LiftsOn.mul (.const _) .id
  have u j (ij : IntK j) : Lifts (fun t => H j (x t)) :=
    ModeTheory.hermite.lifts.comp (.pair (.const j) l) (fun _ _ => ij)
  refine LiftsOn.mul (.const _) (((LiftsOn.mul (.const (K.sqrt (2*h))) (u _ (i.sub .one))).sub
    (l.mul (u h i))).congr ?_)
  intro t _
  exact (sub_eq_iff_eq_add'.mpr (ModeTheory.hermite.down i p (x t)).symm)

variable [ModeTheory] [ArcTheory]

theorem solution (q : K) (i : IntK h) (p : 0 ≤ h) :
    Solution (pot q h) univ (scaled q h) (slope q h) := by
  obtain ⟨b, hb⟩ := exists_price h
  have u := ModeTheory.hermite.regular i p (le_max_left 0 (-b))
    (hb.mono (neg_le.mp (le_max_right ..)))
  have r x : HolAt (H h) x := ⟨_, u.hol x⟩
  let s := K.sqrt |q|
  have d (f : K → K) (x c : K) (hf : HolAt f (s*x)) :
      HasDifZ (fun t => c * f (s*t)) x 1 (c*s*difZ f (s*x) 1) := by
    refine ((HasDifZ.const c).mul (((HasDifZ.const s).mul .id).comp hf)).congr_value ?_
    rw [hf.difZ_eq_smul, smul_eq_mul, zero_mul, zero_add, mul_one]
    karith
  refine ⟨lift_scaled i, lift_slope i p, fun _ _ => d _ _ _ (r _), fun x _ => ?_⟩
  refine (d _ x (s.sqrt*s) ((r _).holAt_difZ_const 1)).congr_value ?_
  have qs : s^2 = |q| := K.sq_sqrt (abs_nonneg _)
  rw [ModeTheory.hermite.eigen i p, pot, ← sq_abs q, ← qs, scaled]
  karith

end Radial

namespace Beam

/-! ## Exact wave construction -/

open Radial

/-- Fourth root of energy. -/
def r (q h x : K) := (energy q h x).sqrt.sqrt

/-- Complex initial coefficient. -/
def c (h : K) : KC :=
  (Center.radius h/2) • KC.phase (-(K.pi * h/2))

/-- Momentum. -/
def k (q h x : K) := q * r q h x ^ 2

/-- Scalar wave reconstructed from an amplitude. -/
def wave (q h : K) (A : K → KC) (x : K) :=
  2 * (A x * KC.phase (action q h x)).re

def dWave (q h : K) (A v : K → KC) (x : K) :=
  2 * ((v x + k q h x • (KC.I*A x)) * KC.phase (action q h x)).re

variable {q h x : K}

theorem r_sq : r q h x ^ 2 = (energy q h x).sqrt := K.sq_sqrt (K.sqrt_nonneg _)

theorem r_pos (p : 0 < energy q h x) : 0 < r q h x :=
  K.sqrt_pos.mpr (K.sqrt_pos.mpr p)

theorem k_sq (qp : 0 < q) (p : 0 < energy q h x) : -(k q h x ^ 2) = pot q h x := by
  rw [pot_energy qp, k, r_sq, mul_pow, K.sq_sqrt p.le, neg_mul]

theorem lift_energy : Lifts (energy q h) := LiftsOn.sub (.const _) (.pow .id 2)

theorem lift_r : Lifts (r q h) := lift_energy.sqrt.sqrt

theorem lift_k : Lifts (k q h) := LiftsOn.mul (.const _) (lift_r.pow 2)

theorem action_eq (q h : K) :
    action q h = fun z => integralZ (boxZ 0 z) (k q h) := by
  unfold action k
  simp only [r_sq]

theorem lift_action [IntegrationTheory] : Lifts (action q h) := by
  rw [action_eq]
  exact liftsOn_boxZ (.const _) .id (lift_k.comp (.snd .id) (mapsTo_univ _ _))

theorem d_action [IntegrationTheory] : HasDifZ (action q h) x 1 (k q h x) := by
  rw [action_eq]
  exact hasDifZ_primitive lift_k (subset_univ _) (.univ ..)

theorem action_zero [IntegrationTheory] : action q h 0 = 0 := by
  have l : Lifts (k q h) := lift_k
  have := boxZ_add_k (a := 0) (b := 0) (c := 0) (l.mono (subset_univ _))
  rw [action_eq]
  exact add_eq_left.mp this

private theorem dre {f : K → KC} {u : KC} (d : HasDifZ f x 1 u) :
    HasDifZ (fun z => 2 * (f z).re) x 1 (2*u.re) := by
  exact HasDifZ.linear d ((2:K) • KC.reₗ)

private theorem d_k [ElemTheory] (p : 0 < energy q h x) :
    ∃ d, HasDifZ (r q h) x 1 d ∧ HasDifZ (k q h) x 1 (q*(2*r q h x*d)) := by
  have de := (HasDifZ.const ((2*h+1)/q)).sub ((HasDifZ.id (x := x) (v := 1)).pow 2)
  have dr := (de.sqrt p).sqrt (K.sqrt_pos.mpr p)
  refine ⟨_, dr, ?_⟩
  simpa using! (HasDifZ.const q).mul (dr.pow 2)

/-- Data of a solution of the exact transport equation, including the
initial condition coupling the two sheets. -/
structure Transport (q h : K) (s : Set K) (A v w : K → KC) : Prop where
  lifts : LiftsOn A s
  lifts' : LiftsOn v s
  d : ∀ x ∈ s, HasDifZ A x 1 (v x)
  d' : ∀ x ∈ s, HasDifZ v x 1 (w x)
  transport : ∀ x ∈ s, HasDifZ (fun z => r q h z • A z) x 1
    ((2*q)⁻¹ • (KC.I * ((r q h x)⁻¹ • w x)))
  init : r q h 0 • A 0 = c h + (q⁻¹ * (r q h 0)⁻¹ * (v 0).re) • KC.I

variable {s : Set K} {A v w : K → KC}

private theorem cancel {q r t : K} (qp : q ≠ 0) (rp : r ≠ 0) {A v w : KC}
    (tr : t • A + r • v = (2*q)⁻¹ • (KC.I * (r⁻¹ • w))) :
    w + (2*q*r) • (KC.I * (t • A + r • v)) = 0 := by
  rw [tr, mul_smul_comm, ← mul_assoc, ← sq, KC.I_sq, neg_one_mul, smul_neg, smul_neg,
    ← mul_smul, ← mul_smul]
  rw [show 2*q*r*(2*q)⁻¹*r⁻¹ = 1 by field_simp, one_smul, add_neg_cancel]

theorem Transport.solution [ElemTheory] [IntegrationTheory]
    (tr : Transport q h s A v w) (qp : 0 < q) (good : ∀ z ∈ s, 0 < energy q h z) :
    Solution (pot q h) s (wave q h A) (dWave q h A v) := by
  have l : LiftsOn (fun x => KC.phase (action q h x)) s :=
    (lift_action.mono (subset_univ _)).phase
  constructor
  · exact (LiftsOn.const _).mul (tr.lifts.mul l).re
  · exact (LiftsOn.const _).mul ((tr.lifts'.add
      ((lift_k.mono (subset_univ _)).smul ((LiftsOn.const _).mul tr.lifts))).mul l).re
  · intro x hx
    apply dre
    refine ((tr.d x hx).mul d_action.phase).congr_value ?_
    rw [KC.smul_def]
    karith
  intro x hx
  unfold wave
  rw [mul_left_comm, ← KC.smul_re]
  apply dre
  obtain ⟨t, dr, dk⟩ := d_k (good _ hx)
  refine (((tr.d' x hx).add (dk.smul ((HasDifZ.const _).mul (tr.d x hx)))).mul
    d_action.phase).congr_value ?_
  have e := (dr.smul (tr.d x hx)).uniq (tr.transport x hx)
  have m := cancel qp.ne' (r_pos (good _ hx)).ne' e
  rw [← k_sq qp (good _ hx), zero_mul, zero_add]
  simp only [k, KC.smul_def] at m ⊢
  push_cast at m ⊢
  karith [m * KC.phase (action q h x),
    KC.I_sq * (((q : KC)*(r q h x : KC)^2)^2 * A x * KC.phase (action q h x))]

open Center

theorem zero_pos (qp : 0 < q) (hp : 0 ≤ h) : 0 < energy q h 0 := by
  rw [energy, zero_pow (by decide), sub_zero]
  positivity

theorem scale_eq (qp : 0 < q) (h : K) :
    scale h = q.sqrt.sqrt * r q h 0 := by
  rw [scale, r, ← K.sqrt_mul (K.sqrt_nonneg _), ← K.sqrt_mul qp.le, energy,
    zero_pow (by decide), sub_zero, mul_div_cancel₀ _ qp.ne']

variable [IntegrationTheory]

open Hermite

theorem Transport.wave_zero (tr : Transport q h s A v w)
    (qp : 0 < q) (hp : 0 ≤ h) (laws : Center.Laws h) :
    wave q h A 0 = scaled q h 0 := by
  rw [wave, action_zero, KC.phase_zero, mul_one, scaled, mul_zero, abs_of_pos qp]
  apply mul_left_cancel₀ (r_pos (zero_pos qp hp)).ne'
  have m := congrArg KC.re tr.init
  rw [KC.smul_re, KC.add_re, KC.smul_re, KC.I_re, mul_zero, add_zero, c, KC.smul_re,
    KC.phase_re, K.cos_neg] at m
  rw [mul_left_comm, m, mul_comm (r _ _ _), mul_right_comm, ← scale_eq qp, laws.position, C]
  karith

theorem Transport.slope_zero (tr : Transport q h s A v w)
    (qp : 0 < q) (hp : 0 ≤ h) (laws : Center.Laws h) :
    dWave q h A v 0 = slope q h 0 := by
  rw [dWave, action_zero, KC.phase_zero, mul_one, KC.add_re, KC.smul_re, KC.mul_re, KC.I_re, KC.I_im,
    zero_mul, zero_sub, one_mul, mul_neg, ← sub_eq_add_neg, Radial.slope, mul_zero, abs_of_pos qp]
  have m := congrArg KC.im tr.init
  rw [KC.smul_im, KC.add_im, KC.smul_im, KC.I_im, mul_one, c, KC.smul_im,
    KC.phase_im, K.sin_neg] at m
  have rp := r_pos (zero_pos qp hp)
  rw [k, sq, ← mul_assoc q, mul_assoc (q*_), m, mul_add, ← mul_assoc (q*_) (q⁻¹*_),
    show q * r q h 0 * (q⁻¹ * (r q h 0)⁻¹) = 1 by field_simp, one_mul, sub_add_eq_sub_sub_swap, sub_self, zero_sub]

  have d := (div_eq_iff (scale_pos hp).ne').mp laws.slope
  have eq : q * r q h 0 = q.sqrt.sqrt * q.sqrt * scale h := by
    rw [scale_eq qp, ← mul_assoc, mul_right_comm q.sqrt.sqrt, ← sq, K.sq_sqrt (K.sqrt_nonneg _),
      ← sq, K.sq_sqrt qp.le]
  rw [eq, d, Center.S]
  karith

theorem Transport.wave_eq [ModeTheory] [ArcTheory] [GenericTheory] [ElemTheory]
    (tr : Transport q h s A v w) (qp : 0 < q) (i : IntK h) (hp : 0 ≤ h)
    (good : ∀ z ∈ s, 0 < energy q h z) (seg : uIcc 0 x ⊆ s) :
    scaled q h x = wave q h A x := by
  have laws := Center.laws i hp
  apply sub_eq_zero.mp
  apply (((Radial.solution q i hp).mono (subset_univ s)).sub (tr.solution qp good)).zero
    _ _ _ (W := fun z => q^2*(2*z)) seg
  · rw [pot_energy qp]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (good x (seg right_mem_uIcc))
  · intro z _
    have d := (HasDifZ.id (x := z) (v := 1)).pow 2
    refine (((HasDifZ.const (q^2)).mul d).sub (.const _)).congr_value ?_
    simp
  · intro z hz
    rw [mul_assoc, mul_assoc]
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    rcases mem_uIcc.mp hz with ⟨a, b⟩|⟨a, b⟩
    · exact mul_nonneg a (a.trans b)
    · exact mul_nonneg_of_nonpos_of_nonpos b (a.trans b)
  · exact sub_eq_zero.mpr (tr.wave_zero qp hp laws).symm
  · exact sub_eq_zero.mpr (tr.slope_zero qp hp laws).symm
  · exact (LiftsOn.mul (.const _) (.pow .id 2)).sub (.const _)

end Beam

namespace Volterra

/-! ## Regular families for a transport iteration -/

abbrev T := K × K
abbrev F := T → K → KC

structure Zone where
  s : T → Set K
  width : ℝ
  seg {t x} : x ∈ s t → uIcc 0 x ⊆ s t
  ball {t x} : x ∈ s t → disc width x ⊆ s t
  cost {t x} : x ∈ s t → Price 0 x

variable {s : Zone} {p q : ℝ} {f g : F} {t : T}

structure Good {A B : Type} [Reps A B] [Arcs A] (s : Zone) (f : T → K → A) : Prop where
  lift : LiftsOn (fun v : T × K => f v.1 v.2) {v | v.2 ∈ s.s v.1}
  hol {t x} : x ∈ s.s t → Hol (f t) (disc s.width x)

structure Close (s : Zone) (p : ℝ) (f g : F) : Prop where
  l : Good s f
  r : Good s g
  price {t x} : x ∈ s.s t → Price p (f t x - g t x)

theorem Good.zero : Good s (0 : F) := ⟨.const _, fun _ => .const _⟩

theorem Good.own (h : Good s f) (t) : LiftsOn (f t) (s.s t) :=
  h.lift.comp (.pair (.const t) .id) (fun _ hx => hx)

theorem Close.mono (h : Close s p f g) (le : q ≤ p) : Close s q f g :=
  ⟨h.l, h.r, fun hx => (h.price hx).mono le⟩

theorem Good.close (h : Good s f) : Close s p f f :=
  ⟨h, h, fun _ => by rw [sub_self]; exact .zero⟩

theorem Good.add (h : Good s f) (k : Good s g) : Good s (fun t x => f t x + g t x) :=
  ⟨h.lift.add k.lift, fun hx => (h.hol hx).add (k.hol hx)⟩

theorem Close.add {a b : F} (h : Close s p f g) (k : Close s p a b) :
    Close s p (fun t x => f t x + a t x) (fun t x => g t x + b t x) := by
  refine ⟨h.l.add k.l, h.r.add k.r, ?_⟩
  intro t x hx
  rw [add_sub_add_comm]
  exact (h.price hx).add (k.price hx)

structure Multiplier (s : Zone) (p : ℝ) (a : T → K → K) : Prop extends Good s a where
  price {t x} : x ∈ s.s t → Price p (a t x)

theorem Good.smul {a : T → K → K} (ha : Good s a) (h : Good s f) :
    Good s (fun t x => a t x • f t x) :=
  ⟨ha.lift.smul h.lift, fun hx => (ha.hol hx).smul (h.hol hx)⟩

theorem Close.smul {a : T → K → K} (ha : Multiplier s q a) (h : Close s p f g) :
    Close s (q+p) (fun t x => a t x • f t x) (fun t x => a t x • g t x) := by
  refine ⟨ha.toGood.smul h.l, ha.toGood.smul h.r, ?_⟩
  intro t x hx
  rw [← smul_sub]
  exact (ha.price hx).smul (h.price hx)

theorem Good.rot (h : Good s f) : Good s (fun t x => KC.I * f t x) :=
  ⟨(LiftsOn.const _).mul h.lift, fun hx => (Hol.const _).mul (h.hol hx)⟩

theorem Close.rot (h : Close s p f g) :
    Close s p (fun t x => KC.I * f t x) (fun t x => KC.I * g t x) := by
  refine ⟨h.l.rot, h.r.rot, ?_⟩
  intro t x hx
  rw [← mul_sub]
  simpa using Price.I.mul (h.price hx)

def anchor (f : F) : F := fun t _ => (f t 0).re • KC.I

theorem Zone.zero {x} (hx : x ∈ s.s t) : 0 ∈ s.s t := s.seg hx left_mem_uIcc

theorem Good.anchor (h : Good s f) : Good s (anchor f) :=
  ⟨(h.lift.comp (.pair (.fst .id) (.const 0)) (fun _ hx => s.zero hx)).re.smul (.const _),
    fun _ => .const _⟩

theorem Close.anchor (h : Close s p f g) : Close s p (anchor f) (anchor g) := by
  refine ⟨h.l.anchor, h.r.anchor, ?_⟩
  intro t x hx
  rw [Volterra.anchor, Volterra.anchor, ← sub_smul, ← KC.sub_re]
  simpa using (h.price (s.zero hx)).re.smul Price.I

def D (f : F) : F := fun t x => difZ (f t) x 1

section

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Good.D (h : Good s f) : Good s (D f) := by
  refine ⟨?_, fun hx => (h.hol hx).hol_difZ_const (.disc ..) _⟩
  refine LiftsOn.difZ_family (r := s.width) (f := fun z : T × K => f z.1)
    (a := Prod.snd) (v := fun _ => 1) ?_ (fun _ hx => h.hol hx)
    (.snd .id) (.const 1)
  exact h.lift.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ a => s.ball a.1 a.2)

theorem Close.D (h : Close s p f g) : Close s (p-s.width) (D f) (D g) := by
  refine ⟨h.l.D, h.r.D, ?_⟩
  intro t x hx
  have l : HolAt (f t) x := ⟨_, h.l.hol hx⟩
  have r : HolAt (g t) x := ⟨_, h.r.hol hx⟩
  rw [Volterra.D, Volterra.D, ← l.difZ_sub r]
  simpa using ((h.l.hol hx).sub (h.r.hol hx)).price_difZ_disc
    (fun _ hy => h.price (s.ball hx hy)) (mem_disc_self ..) Price.one

end

def primitive (f : F) : F := fun t x => integralZ (boxZ 0 x) (f t)

section

variable [IntegrationTheory]

theorem Good.d_primitive (h : Good s f) {x} (hx : x ∈ s.s t) :
    HasDifZ (primitive f t) x 1 (f t x) :=
  hasDifZ_primitive (h.own t) (s.seg hx) ((NearZ.disc ..).mono (s.ball hx))

theorem Good.primitive (h : Good s f) : Good s (primitive f) := by
  have lift : LiftsOn (fun v : T × K => Volterra.primitive f v.1 v.2) {v | v.2 ∈ s.s v.1} := by
    apply liftsOn_boxZ (.const _) (.snd .id)
    refine h.lift.comp (.pair (.fst (.fst .id)) (.snd .id)) ?_
    rintro _ ⟨a, b⟩
    rw [boxZ_set_k] at b
    exact s.seg a b
  constructor
  · exact lift
  · intro t x hx
    exact hol_of_deriv (lift.comp (f := fun z => (t, z)) (.pair (.const t) .id) (fun _ hy => s.ball hx hy))
      ((h.own t).mono (s.ball hx)) (fun _ hy => h.d_primitive (s.ball hx hy)) (h.hol hx)

theorem Close.primitive [GenericTheory] (h : Close s p f g) :
    Close s p (primitive f) (primitive g) := by
  refine ⟨h.l.primitive, h.r.primitive, ?_⟩
  intro t x hx
  have c : Price 0 (x - 0) := (sub_zero x).symm ▸ s.cost hx
  have m := price_prim ((h.l.own t).sub (h.r.own t)) (s.seg hx) c
    (fun _ hy => h.price (s.seg hx hy))
  rw [integralZ_sub, zero_add] at m
  exact m

end

/-- Iteration with pointwise limit choice. Both independent of zone or
estimates. -/
def iterate (op : F → F) : ℕ → F
  | 0 => 0
  | n+1 => op (iterate op n)

def settle (op : F → F) : F :=
  fun t x => Classical.epsilon fun a => Convs (fun n => iterate op n t x) a

theorem fixed [ArcTheory] {op : F → F} {d : ℝ} (gain : 0 < d)
    (init : Close s p (op 0) 0)
    (step : ∀ {p f g}, Close s p f g → Close s (p+d) (op f) (op g)) :
    Close s p (settle op) 0 ∧
    Close s (p+d) (settle op) (op 0) ∧
    (∀ t, EqOn (settle op t) (op (settle op) t) (s.s t)) := by
  have k (n : ℕ) : Close s (p+n*d) (iterate op (n+1)) (iterate op n) := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, add_zero]; exact init
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step ih
  have c {t x} (hx : x ∈ s.s t) (n m : ℕ) (hm : n ≤ m) :
      Price (p+n*d) (iterate op m t x - iterate op n t x) := by
    induction m, hm using Nat.le_induction with
    | base => rw [sub_self]; exact .zero
    | succ m le ih =>
      refine (((k m).price hx).mono ?_).sub_trans ih
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) gain.le)
  have big a : ∃ n : ℕ, a ≤ p+n*d := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((a-p)/d)
    exact ⟨n, sub_le_iff_le_add'.mp ((div_le_iff₀ gain).mp hn.le)⟩
  have cv {t x} (hx : x ∈ s.s t) : Convs (fun n => iterate op n t x) (settle op t x) := by
    apply Classical.epsilon_spec
    apply PriceCauchy.complete
    intro a
    obtain ⟨n, hn⟩ := big a
    exact ⟨n, fun _ i _ j => ((c hx _ _ i).sub_trans (c hx _ _ j).sub_symm).mono hn⟩
  have b {t x} (hx : x ∈ s.s t) (n : ℕ) : Price (p+n*d) (settle op t x - iterate op n t x) :=
    (cv hx).sub_price ((Filter.eventually_ge_atTop n).mono (fun _ ge => c hx _ _ ge))
  have good : Good s (settle op) := by
    constructor
    · apply LiftsOn.limit
      intro a
      obtain ⟨n, hn⟩ := big a
      exact ⟨_, (k n).r.lift, fun _ hx => (b hx n).sub_symm.mono hn⟩
    · intro t x hx γ hγ sub
      exact arc_of_convs (fun n => ((k n).r.hol hx).arc hγ sub) (fun _ h => cv (s.ball hx (sub h)))
  have close (n : ℕ) : Close s (p+n*d) (settle op) (iterate op n) :=
    ⟨good, (k n).r, fun hx => b hx n⟩
  refine ⟨by simpa [iterate] using close 0, by simpa [iterate] using close 1, ?_⟩
  intro t x hx
  apply eq_of_price
  intro a
  obtain ⟨n, hn⟩ := big a
  have j := b hx (n+1)
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] at j
  exact (j.sub_trans ((step (close n)).price hx).sub_symm).mono (hn.trans (le_add_of_nonneg_right gain.le))

end Volterra

/-! ## Assembling the radial formula -/

namespace Radial

variable {N b : ℝ} {q h x : K}

theorem Large.levels (a : Large N q h) : ExactPrice (-N) (2*h+1) := by
  zprice [a.large, a.level]

theorem Large.top (a : Large N q h) : ExactPrice 0 ((2*h+1)/q) := by
  zprice [a.levels, a.charge]

theorem Large.zero (a : Large N q h) (p : 0 ≤ b) : Interior b q h 0 := by
  refine ⟨Beam.zero_pos a.charge_pos a.level_pos.le, ?_⟩
  rw [energy, zero_pow (by decide), sub_zero]
  zprice [a.top, p]

theorem Large.position (a : Large N q h) (hx : 0 < energy q h x) : Price 0 x := by
  have := a.top.price.of_le (sq_nonneg x) (sub_pos.mp hx).le
  zprice [this]

theorem energy_cost (a : Large N q h) (hx : Price 0 x) : Price 0 (energy q h x) :=
  a.top.price.sub (by simpa using hx.pow 2)

theorem Interior.seg (hx : Interior b q h x) {z} (hz : z ∈ uIcc 0 x) :
    Interior b q h z := by
  have le : energy q h x ≤ energy q h z :=
    sub_le_sub_left (sq_le_sq.mpr (by simpa using dist_uIcc hz)) _
  exact ⟨hx.1.trans_le le, hx.2.of_abs_le ((abs_of_pos hx.1).trans_le (le.trans (le_abs_self _)))⟩

theorem energy_disc (p : 0 ≤ b) (hx : Price 0 x) :
    MapsTo (energy q h) (disc b x) (disc b (energy q h x)) := by
  intro y hy
  have m : energy q h y - energy q h x = -(y-x)*(y+x) := by unfold energy; karith
  rw [mem_disc, m]
  zprice [hx, hy, p]

theorem Interior.ball (hx : Interior b q h x) (a : Large N q h) (p : 0 ≤ b)
    {y} (hy : y ∈ disc b x) : Interior b q h y := by
  have d := mem_disc.mp (energy_disc (q := q) (h := h) p (a.position hx.1) hy)
  have e := d.abs_lt hx.2
  rw [abs_of_pos hx.1] at e
  exact ⟨by karith [(abs_lt.mp e).1], by zprice [d, hx.2]⟩

theorem hol_energy : Hol (energy q h) (disc b x) :=
  (Hol.const _).sub (Hol.id.pow 2)

theorem Interior.inv_cost (hx : Interior b q h x) :
    Price (-b/4) (Beam.r q h x)⁻¹ :=
  (((hx.2.sqrt hx.1.le).sqrt (K.sqrt_nonneg _)).inv).mono (by karith)

theorem Interior.sqrt_hol [ElemTheory] (hx : Interior b q h x)
    (a : Large N q h) (p : 0 ≤ b) :
    Hol (fun z => (energy q h z).sqrt) (disc b x) :=
  (hol_sqrt hx.2).comp hol_energy (energy_disc p (a.position hx.1))

theorem Interior.inv_hol [ElemTheory] [ArcTheory] (hx : Interior b q h x)
    (a : Large N q h) (p : 0 ≤ b) :
    Hol (fun z => (Beam.r q h z)⁻¹) (disc b x) := by
  obtain ⟨d, u⟩ := exists_exact hx.1.ne'
  have val z (hz : z ∈ disc b x) : ExactPrice (d/2) (energy q h z).sqrt := by
    apply ExactPrice.sqrt _ (hx.ball a p hz).1.le
    have m := energy_disc (q := q) (h := h) p (a.position hx.1) hz
    simpa using u.add ((mem_disc.mp m).mono (u.low_iff.mp hx.2))
  have sq := hx.sqrt_hol a p
  have hol := (hol_sqrt (val _ (mem_disc_self ..)).low).comp sq
    (sq.mapsTo_disc (fun z hz => (val z hz).price))
  exact hol.inv (fun z hz => (val z hz).sqrt (K.sqrt_nonneg _))

open Hermite

theorem Large.short [ModeTheory] (a : Large N q h) (ne : scaled q h x ≠ 0) :
    Price 0 x := by
  have m := ModeTheory.hermite.short a.int a.level_pos.le a.large.le a.level.price
    (right_ne_zero_of_mul ne)
  rw [abs_of_pos a.charge_pos] at m
  zprice [m, a.charge.sqrt a.charge_pos.le]

/-! ### Range parameters -/

structure Range (N b : ℝ) : Prop where
  large : 0 < N
  lo : 0 ≤ b
  hi : b ≤ N/100

private theorem barrier (a : Large N q h) (r : Range N b) (sx : Price 0 x)
    (neg : energy q h x < 0) (low : Low b (energy q h x))
    (z) (hz : z ∈ Icc (x-mon (N/4)) (x+mon (N/4))) :
    mon (-(N/2)) ^ 2 ≤ pot q h z := by
  have b4 : b < N/4 := by karith [r.large, r.hi]
  have near : z ∈ disc b x := by
    refine ⟨_, b4, (Price.mon _).of_abs_le ?_⟩
    rw [abs_of_pos (mon_pos _)]
    exact abs_le.mpr ⟨by karith [hz.1], by karith [hz.2]⟩
  have d := mem_disc.mp (energy_disc (q := q) (h := h) r.lo sx near)
  have e := d.abs_lt low
  rw [abs_of_neg neg] at e
  have nz : energy q h z < 0 := by karith [(abs_lt.mp e).2]
  have pos : 0 < pot q h z := by
    rw [pot_energy a.charge_pos]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos a.charge_pos 2)) nz
  have m : Low b (energy q h z) := by zprice [low, d]
  have l : Low (-2*N+b) (pot q h z) := by
    rw [pot_energy a.charge_pos]
    zprice [a.charge, m]
  have t : High (-2*N+b) (mon (-(N/2)) ^ 2) := by zprice [b4, r.large]
  exact ((le_abs_self _).trans (t.abs_lt l).le).trans_eq (abs_of_pos pos)

theorem Large.forbidden [ModeTheory] [ElemTheory] [IntegrationTheory] [ArcTheory]
    (a : Large N q h) (r : Range N b) (neg : energy q h x < 0)
    (low : Low b (energy q h x)) : scaled q h x = 0 := by
  by_contra ne
  have sol := (solution q a.int a.level_pos.le).mono
    (subset_univ (Icc (x-mon (N/4)) (x+mon (N/4))))
  exact ne (WF.forbidden (mon_pos _) (mon_pos _) (by zprice [r.large]) sol.lift sol.lift'
    sol.d sol.ode (barrier a r (a.short ne) neg low))

theorem Large.turn [ModeTheory] [IntegrationTheory] [ArcTheory] [GenericTheory]
    (a : Large N q h) (r : Range N b)
    (gap : Price b (energy q h x)) : Hol (scaled q h) (disc (N-b/2) x) := by
  have sol := (solution q a.int a.level_pos.le).mono (subset_univ (disc (N-b/2) x))
  refine hol_of_ode (V := pot q h) sol.lift sol.lift' sol.d
    (fun z hz => (sol.ode z hz).congr_value (show _ = pot q h z * scaled q h z + 0 from
      (add_zero _).symm)) ((LiftsOn.mul (.const _) (.pow .id _)).sub (.const _))
    ((Hol.mul (.const _) (.pow .id _)).sub (.const _)) (.const 0) (.const 0) ?_
  intro z hz
  have sx : Price 0 x := by
    unfold energy at gap
    zprice [r.lo, gap, a.top]
  have d := mem_disc.mp (energy_disc (q := q) (h := h) r.lo sx
    (disc_anti (by karith [r.large, r.hi]) hz))
  have m : Price b (energy q h z) := by zprice [gap, d]
  rw [pot_energy a.charge_pos]
  zprice [m, a.charge]

end Radial

namespace WKB

open Radial Beam Volterra

variable {N b : ℝ} {t : T}

def zone (p : Range N b) : Zone where
  s u := {z | Large N u.1 u.2 ∧ Interior b u.1 u.2 z}
  width := b
  seg := fun h _ hz => ⟨h.1, h.2.seg hz⟩
  ball := fun h _ hz => ⟨h.1, h.2.ball h.1 p.lo hz⟩
  cost := fun h => h.1.position h.2.1

def root (t : T) (x : K) := (r t.1 t.2 x)⁻¹

def core (f : F) : F :=
  primitive (fun t x => root t x • D (D f) t x)

def seed (f : F) : F :=
  anchor (fun t x => root t x • D f t x)

/-- Correction (integration of the transport equation and compensating
the change in Cauchy data at zero). -/
def update (f : F) : F :=
  fun t x => t.1⁻¹ • seed f t x + (2*t.1)⁻¹ • (KC.I * core f t x)

def op (f : F) : F :=
  fun t x => root t x • (Beam.c t.2 + update f t x)

def amp := settle op

theorem D_zero : D 0 = 0 := by
  funext t x
  exact (HasDifZ.const (0:KC)).difZ

theorem op_zero (t : T) (x) : op 0 t x = root t x • Beam.c t.2 := by
  simp [op, update, seed, core, anchor, primitive, D_zero]

theorem root_mult [ArcTheory] [ElemTheory] (p : Range N b) :
    Multiplier (zone p) (-b/4) root := by
  refine ⟨⟨?_, fun h => h.2.inv_hol h.1 p.lo⟩, fun h => h.2.inv_cost⟩
  exact LiftsOn.inv (.sqrt (.sqrt (.sub
      (.div (.add (.mul (.const _) (.snd (.fst .id))) (.const _)) (.fst (.fst .id))
        (fun _ h => h.1.charge.ne_zero)) (.pow (.snd .id) _))))
    (fun _ h => (r_pos h.2.1).ne')

theorem inv_mult (p : Range N b) :
    Multiplier (zone p) N (fun t _ => t.1⁻¹) :=
  ⟨⟨.inv (.fst (.fst .id)) (fun _ h => h.1.charge.ne_zero), fun _ => .const _⟩,
    fun h => by simpa using h.1.charge.inv.price⟩

theorem half_mult (p : Range N b) :
    Multiplier (zone p) N (fun t _ => (2*t.1)⁻¹) :=
  ⟨⟨.inv (.mul (.const _) (.fst (.fst .id)))
      (fun _ h => mul_ne_zero (by norm_num) h.1.charge.ne_zero), fun _ => .const _⟩,
    fun h => by zprice [h.1.charge]⟩

theorem c_good [ModeTheory] (p : Range N b) :
    Good (zone p) (fun t _ => Beam.c t.2) :=
  ⟨((Center.lift_radius.comp (.snd (.fst .id)) (fun _ h => ⟨h.1.int, h.1.level_pos.le⟩)).div
      (.const _) (fun _ _ => by norm_num)).smul
    (((LiftsOn.mul (.const _) (.snd (.fst .id))).div (.const _) (fun _ _ => by norm_num)).neg.phase),
    fun _ => .const _⟩

variable [ModeTheory] [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]

theorem init (p : Range N b) : Close (zone p) (-b/4) (op 0) 0 := by
  rw [show op 0 = _ from funext (fun t => funext (op_zero t))]
  have m := root_mult p
  refine ⟨m.toGood.smul (c_good p), .zero, ?_⟩
  intro t x h
  have u := (Center.laws h.1.int h.1.level_pos.le).unit
  have pc : Price 0 (Beam.c t.2) := by unfold Beam.c; zprice [u]
  simpa using (m.price h).smul pc

variable [TransferTheory] [FilterTheory]

theorem step (p : Range N b) {f g : F} {a : ℝ} (h : Close (zone p) a f g) :
    Close (zone p) (a+(N-2*b-b/2)) (op f) (op g) := by
  have m := root_mult p
  have u : Close (zone p) (N-b/4+a-2*b) (update f) (update g) :=
    (((h.D.smul m).anchor.smul (inv_mult p)).mono
        (by change _ ≤ N+(-b/4+(a-b)); karith [p.lo])).add
      (((h.D.D.smul m).primitive.rot.smul (half_mult p)).mono
        (by change _ ≤ N+(-b/4+(a-b-b)); karith))
  exact (((c_good p).close.add u).smul m).mono (by karith)

theorem estimates (p : Range N b) :
    Close (zone p) (-b/4) amp 0 ∧
    Close (zone p) (N-4*b) amp (op 0) ∧
    (∀ t, EqOn (amp t) (op amp t) ((zone p).s t)) := by
  obtain ⟨base, err, eq⟩ := fixed (by karith [p.large, p.hi]) (init p) (step p)
  exact ⟨base, err.mono (by karith [p.lo]), eq⟩

theorem transport (p : Range N b) (a : Large N t.1 t.2) :
    Transport t.1 t.2 ((zone p).s t) (amp t) (D amp t) (D (D amp) t) := by
  obtain ⟨bnd, -, fp⟩ := estimates p
  have h := bnd.l
  have m := (root_mult p).toGood.smul h.D.D
  have zero : (0 : K) ∈ (zone p).s t := ⟨a, a.zero p.lo⟩
  have e x (hx : x ∈ (zone p).s t) :
      r t.1 t.2 x • amp t x = Beam.c t.2 + update amp t x := by
    rw [fp t hx, op, root, smul_inv_smul₀ (r_pos hx.2.1).ne']
  refine ⟨h.own t, h.D.own t,
    fun x hx => HolAt.hasDifZ ⟨_, h.hol hx⟩ _,
    fun x hx => HolAt.hasDifZ ⟨_, h.D.hol hx⟩ _, ?_, ?_⟩
  · intro x hx
    have d := ((HasDifZ.const KC.I).mul (m.d_primitive hx)).const_smul (2*t.1)⁻¹
    have d' := (HasDifZ.const (Beam.c t.2)).add ((HasDifZ.const (t.1⁻¹ • seed amp t 0)).add d)
    rw [zero_mul, zero_add, zero_add, zero_add] at d'
    apply d'.congr
    filter_upwards [disc_mem_nhdsZ (zone p).width] with y hy
    exact (e _ ((zone p).ball hx hy)).symm
  · have bz := (zone p).seg zero
    have c0 : core amp t 0 = 0 :=
      add_eq_left.mp (boxZ_add_k ((m.own t).mono (union_subset bz bz)))
    rw [e 0 zero, update, c0, mul_zero, smul_zero, add_zero, seed, anchor, KC.smul_re,
      ← mul_smul, ← mul_assoc]
    rfl

def factor (h : K) := Center.radius h / 2

theorem laws (p : Range N b) :
    Laws (fun q h => amp (q, h)) factor N b := by
  obtain ⟨bnd, err, -⟩ := estimates p
  refine ⟨?_, bnd.l.lift.comp (f := fun (v : K × K × K) => ((v.1, v.2.1), v.2.2))
    (.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id)))
    (fun _ h => h), (Center.lift_radius.mono
      (fun _ h => ⟨h.2.1, h.1.le⟩)).div (.const _) (fun _ _ => by norm_num)⟩
  intro q h a
  let t := (q, h)
  have i {x} (hx : Interior b q h x) : x ∈ (zone p).s t := ⟨a, hx⟩
  have m := Center.laws a.int a.level_pos.le
  refine ⟨div_pos m.positive (by norm_num), by unfold factor; zprice [m.unit], ?_,
    fun hx => bnd.l.hol (i hx), ?_, ?_, fun hx => a.turn p hx, fun hx hy => a.forbidden p hx hy⟩
  · intro x hx
    exact (transport p (t := t) a).wave_eq a.charge_pos a.int a.level_pos.le
      (fun _ h => h.2.1) ((zone p).seg (i hx))
  · intro x hx
    simpa using bnd.price (i hx)
  · intro x hx
    have e := err.price (i hx)
    rw [op_zero, root, Beam.c, ← mul_smul, mul_comm (r ..)⁻¹, ← div_eq_mul_inv] at e
    exact e

end WKB

end

open ZoomCalc

theorem mkHermiteTheory [ModeTheory] [IntegrationTheory] [GenericTheory]
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] :
    HermiteTheory := by
  constructor
  intro z
  have all :
      ∃ p : (K → K → K → KC) × (K → K),
        ∀ N b : ℝ, 0 < N → 0 ≤ b → b ≤ N / 100 → Radial.Laws p.1 p.2 N b :=
    ⟨(fun q h => WKB.amp (q, h), WKB.factor), fun _ _ a b c => WKB.laws ⟨a, b, c⟩⟩
  exact Classical.epsilon_spec all

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.mkHermiteTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
