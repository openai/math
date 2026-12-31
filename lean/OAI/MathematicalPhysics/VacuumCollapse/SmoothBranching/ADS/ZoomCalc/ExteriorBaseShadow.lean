module

public import Mathlib.Topology.Instances.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Shadows

In high-frequency calculations we typically use the *price* residue
(every element of positive price becomes zero). But sometimes, notably
for estimates from nonvanishing on compact sets, it is convenient to
take ordinary standard parts.

`Shadows a r`: every representative has limit `r`. By compatibility
of the readings it suffices to have convergence for one representative.
`Limited a` is existence of such `r`, or equivalently (in `K`) a
standard bound.

This file gives arithmetic and order rules. No topology on `K` is needed
for shadows. This is important since the order-topology formulation of
some of the limit calculations would not give the *uniformity* wanted
in applications; e.g. we would not pass to shadows in an integral using
just continuity over `K`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Filter
open scoped Topology ComplexConjugate

section General

variable {A B R S : Type} [Reps A R] [TopologicalSpace R]
  [Reps B S] [TopologicalSpace S]

/-- Ordinary standard part. -/
def Shadows (a : A) (r : R) : Prop := ∀ ⦃x : Hy R⦄, Reads a x → Tendsto @x uf (𝓝 r)

/-- Has ordinary standard part. E.g., on `K`, equivalent to boundedness. -/
def Limited (a : A) : Prop := ∃ r, Shadows a r

/-- Compatibility of representatives in taking shadows. -/
class ShadowReps (A R : Type) [Reps A R] [TopologicalSpace R] : Prop where
  of_tendsto {a : A} {r : R} {x : Hy R} : Reads a x → Tendsto @x uf (𝓝 r) → Shadows a r

variable {a b : A} {r s : R} {x : Hy R}

namespace Shadows

theorem limited (h : Shadows a r) : Limited a := ⟨_, h⟩

theorem tendsto (h : Shadows a r) (hx : Reads a x) : Tendsto @x uf (𝓝 r) := h hx

theorem rep_tendsto (h : Shadows a r) : Near (𝓝 r) (rep a) := h (.rep _)

theorem uniq [T2Space R] (h : Shadows a r) (g : Shadows a s) : r = s :=
  tendsto_nhds_unique (h (.rep _)) (g (.rep _))

theorem ne [T2Space R] (h : Shadows a r) (g : Shadows b s) (hne : r ≠ s) : a ≠ b := by
  rintro rfl; exact hne (h.uniq g)

end Shadows

variable [ShadowReps A R]

theorem Reads.shadows (hx : Reads a x) (h : Tendsto @x uf (𝓝 r)) : Shadows a r :=
  ShadowReps.of_tendsto hx h

theorem Reads.shadows_iff (hx : Reads a x) : Shadows a r ↔ Tendsto @x uf (𝓝 r) :=
  ⟨fun h => h hx, hx.shadows⟩

theorem Reads.shadow_const (hx : Reads a (fun [UIdx] => r)) : Shadows a r :=
  hx.shadows tendsto_const_nhds

theorem Reads.exists_shadow_mem (hx : Reads a x) {U : Set R} (hU : IsCompact U)
    (h : Ev (x ∈ U)) : ∃ r ∈ U, Shadows a r := by
  obtain ⟨r, hr, g⟩ := hU.ultrafilter_le_nhds (ultra.map @x) (le_principal_iff.mpr h)
  exact ⟨r, hr, hx.shadows g⟩

namespace Shadows

section
variable [AddCommGroup A] [AddCommGroup R] [RepsGroup A R]

theorem zero : Shadows (0 : A) 0 := Reads.zero.shadow_const

theorem ne_zero [T2Space R] (h : Shadows a r) (hr : r ≠ 0) : a ≠ 0 := h.ne zero hr

variable [IsTopologicalAddGroup R]

theorem add (h : Shadows a r) (g : Shadows b s) : Shadows (a+b) (r+s) :=
  ((Reads.rep a).add (.rep b)).shadows ((h (.rep _)).add (g (.rep _)))

theorem neg (h : Shadows a r) : Shadows (-a) (-r) :=
  (Reads.rep a).neg.shadows (h (.rep _)).neg

theorem sub (h : Shadows a r) (g : Shadows b s) : Shadows (a-b) (r-s) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add g.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → A} {g : ι → R}
    (h : ∀ i ∈ s, Shadows (f i) (g i)) : Shadows (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (A:=A))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

theorem one [One A] [One R] [RepsOne A R] : Shadows (1 : A) 1 := Reads.one.shadow_const

theorem mul [Mul A] [Mul R] [RepsMul A R] [ContinuousMul R]
    (h : Shadows a r) (g : Shadows b s) : Shadows (a*b) (r*s) :=
  ((Reads.rep a).mul (.rep b)).shadows ((h (.rep _)).mul (g (.rep _)))

theorem smul [SMul B A] [SMul S R] [RepsSMul B S A R] [ContinuousSMul S R]
    {b : B} {s : S} (h : Shadows b s) (g : Shadows a r) : Shadows (b • a) (s • r) :=
  ((Reads.rep b).smul (.rep a)).shadows ((h (.rep _)).smul (g (.rep _)))

theorem pow [Monoid A] [Monoid R] [RepsOne A R] [RepsMul A R] [ContinuousMul R]
    (h : Shadows a r) (n : ℕ) : Shadows (a^n) (r^n) :=
  ((Reads.rep a).pow n).shadows ((h (.rep _)).pow n)

section
variable [Ring A] [Ring R] [RepsGroup A R] [RepsOne A R]

theorem natCast (n : ℕ) : Shadows (n:A) (n:R) := (Reads.natCast n).shadow_const

theorem ofNat (n : ℕ) [n.AtLeastTwo] : Shadows (ofNat(n):A) ofNat(n) := natCast n

theorem intCast (n : ℤ) : Shadows (n:A) (n:R) := (Reads.intCast n).shadow_const

end

variable [Field A] [Field R] [RepsGroup A R] [RepsInv A R]
  [T2Space R] [ContinuousInv₀ R]

theorem inv (h : Shadows a r) (hr : r ≠ 0) : Shadows a⁻¹ r⁻¹ :=
  ((Reads.rep a).inv (h.ne_zero hr)).shadows ((h (.rep _)).inv₀ hr)

theorem div [RepsMul A R] [ContinuousMul R] (h : Shadows a r) (g : Shadows b s) (hs : s ≠ 0) :
    Shadows (a/b) (r/s) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (g.inv hs)

end Shadows

namespace Limited

section
variable [AddCommGroup A] [AddCommGroup R] [RepsGroup A R]

theorem zero : Limited (0:A) := Shadows.zero.limited

variable [IsTopologicalAddGroup R]

theorem add : Limited a → Limited b → Limited (a+b)
  | ⟨_, h⟩, ⟨_, g⟩ => (h.add g).limited

theorem neg : Limited a → Limited (-a)
  | ⟨_, h⟩ => h.neg.limited

theorem sub (h : Limited a) (g : Limited b) : Limited (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

end

theorem one [One A] [One R] [RepsOne A R] : Limited (1:A) := Shadows.one.limited

theorem mul [Mul A] [Mul R] [RepsMul A R] [ContinuousMul R] :
    Limited a → Limited b → Limited (a*b)
  | ⟨_, h⟩, ⟨_, g⟩ => (h.mul g).limited

theorem smul [SMul B A] [SMul S R] [RepsSMul B S A R] [ContinuousSMul S R] {b : B} :
    Limited b → Limited a → Limited (b • a)
  | ⟨_, h⟩, ⟨_, g⟩ => (h.smul g).limited

theorem pow [Monoid A] [Monoid R] [RepsOne A R] [RepsMul A R] [ContinuousMul R] :
    Limited a → ∀ n : ℕ, Limited (a^n)
  | ⟨_, h⟩, n => (h.pow n).limited

end Limited

end General

section Price

/-- Link with prices: the limited subring has nonnegative price;
the positive-price ideal has shadow zero. -/
class ShadowPrice (A R : Type) [Reps A R] [TopologicalSpace R] [Zero R] [Prices A] : Prop where
  price {a : A} {r : R} : Shadows a r → Price 0 a
  of_high {a : A} : High 0 a → Shadows a 0

variable {A R : Type} [Reps A R] [TopologicalSpace R] [Zero R] [Prices A] [ShadowPrice A R]
  {a : A} {r : R}

theorem Shadows.price (h : Shadows a r) : Price 0 a := ShadowPrice.price h

theorem Limited.price (h : Limited a) : Price 0 a :=
  let ⟨_, g⟩ := h
  g.price

theorem High.shadows (h : High 0 a) : Shadows a 0 := ShadowPrice.of_high h

theorem Shadows.low [T2Space R] (h : Shadows a r) (hr : r ≠ 0) : Low 0 a :=
  fun ha => hr (h.uniq ha.shadows)

theorem Shadows.exactPrice [T2Space R] (h : Shadows a r) (hr : r ≠ 0) : ExactPrice 0 a :=
  ⟨h.price, h.low hr⟩

end Price

/-! ## Real -/

section Real
variable [Zoom] {a b : K} {r s : ℝ} {x : Hy ℝ}

private theorem tendsto_iff (hx : Reads a x) : Tendsto @x uf (𝓝 r) ↔
    (∀ t : ℝ, t < r → K.real t < a) ∧ (∀ t : ℝ, r < t → a < K.real t) := by
  rw [tendsto_order]
  constructor
  · rintro ⟨lo, hi⟩
    constructor
    · intro t ht
      obtain ⟨u, htu, hur⟩ := exists_between ht
      exact (K.real_strictMono htu).trans_le
        ((Reads.real u).le hx ((lo u hur).mono fun _ => le_of_lt))
    · intro t ht
      obtain ⟨u, hru, hut⟩ := exists_between ht
      exact (hx.le (.real u) ((hi u hru).mono fun _ => le_of_lt)).trans_lt
        (K.real_strictMono hut)
  · rintro ⟨lo, hi⟩
    exact ⟨fun t ht => (Reads.real t).ev_lt hx (lo t ht),
      fun t ht => hx.ev_lt (.real t) (hi t ht)⟩

instance : ShadowReps K ℝ where
  of_tendsto hx h _ hy := (tendsto_iff hy).mpr ((tendsto_iff hx).mp h)

theorem shadows_order : Shadows a r ↔
    (∀ t : ℝ, t < r → K.real t < a) ∧ (∀ t : ℝ, r < t → a < K.real t) :=
  (Reads.rep a).shadows_iff.trans (tendsto_iff (.rep a))

namespace Shadows

theorem real (r : ℝ) : Shadows (K.real r) r := (Reads.real r).shadow_const

theorem pi_const : Shadows K.pi Real.pi := Reads.pi_const.shadow_const

theorem lt (h : Shadows a r) (g : Shadows b s) (hrs : r < s) : a < b :=
  let ⟨t, ht, ht'⟩ := exists_between hrs
  ((shadows_order.mp h).2 t ht).trans ((shadows_order.mp g).1 t ht')

theorem le (h : Shadows a r) (g : Shadows b s) (hab : a ≤ b) : r ≤ s :=
  le_of_not_gt fun hsr => hab.not_gt (g.lt h hsr)

theorem pos (h : Shadows a r) (hr : 0 < r) : 0 < a := zero.lt h hr

theorem nonneg (h : Shadows a r) (ha : 0 ≤ a) : 0 ≤ r := zero.le h ha

theorem lt_zero (h : Shadows a r) (hr : r < 0) : a < 0 := h.lt zero hr

theorem abs (h : Shadows a r) : Shadows |a| |r| :=
  (Reads.rep a).abs.shadows (h (.rep _)).abs

theorem max (h : Shadows a r) (g : Shadows b s) : Shadows (max a b) (max r s) :=
  ((Reads.rep a).max (.rep b)).shadows ((h (.rep _)).max (g (.rep _)))

theorem min (h : Shadows a r) (g : Shadows b s) : Shadows (min a b) (min r s) :=
  ((Reads.rep a).min (.rep b)).shadows ((h (.rep _)).min (g (.rep _)))

theorem squeeze {c : K} (h : Shadows a r) (g : Shadows b r) (ha : a ≤ c) (hb : c ≤ b) :
    Shadows c r :=
  shadows_order.mpr ⟨fun t ht => ((shadows_order.mp h).1 t ht).trans_le ha,
    fun t ht => hb.trans_lt ((shadows_order.mp g).2 t ht)⟩

theorem of_abs_le (h : Shadows b 0) (hab : |a| ≤ b) : Shadows a 0 := by
  have h' := h.neg
  rw [neg_zero] at h'
  exact h'.squeeze h (abs_le.mp hab).1 (abs_le.mp hab).2

end Shadows

theorem shadows_zero_iff : Shadows a 0 ↔ ∀ ε : ℝ, 0 < ε → |a| < K.real ε := by
  refine ⟨fun h ε hε => h.abs.lt (.real ε) (by rwa [abs_zero]), fun h => shadows_order.mpr ⟨?_, ?_⟩⟩
  · intro t ht
    have h' := (abs_lt.mp (h (-t) (neg_pos.mpr ht))).1
    rwa [map_neg, neg_neg] at h'
  · exact fun t ht => (abs_lt.mp (h t ht)).2

theorem shadows_iff : Shadows a r ↔ ∀ ε : ℝ, 0 < ε → |a - K.real r| < K.real ε := by
  rw [← shadows_zero_iff]
  have hr := Shadows.real r
  constructor
  · intro h; simpa only [sub_self] using h.sub hr
  · intro h; simpa only [sub_add_cancel, zero_add] using h.add hr

namespace Limited

theorem bound (ha : Limited a) : ∃ s : ℝ, |a| < K.real s :=
  let ⟨r, h⟩ := ha
  ⟨|r| + 1, h.abs.lt (.real _) (lt_add_one _)⟩

theorem nat_bound (ha : Limited a) : ∃ n : ℕ, |a| < n :=
  let ⟨r, h⟩ := ha
  let ⟨n, hn⟩ := exists_nat_gt |r|
  ⟨n, h.abs.lt (.natCast n) hn⟩

theorem of_bound (h : |a| ≤ K.real r) : Limited a := by
  obtain ⟨x, hx⟩ := exists_reads a
  have h' := h.trans_lt (K.real_strictMono (lt_add_one r))
  have g : Ev (x ∈ Set.Icc (-(r + 1)) (r + 1)) :=
    (hx.abs.ev_lt (.real _) h').mono fun e => abs_le.mp e.le
  obtain ⟨_, _, hb⟩ := hx.exists_shadow_mem isCompact_Icc g
  exact hb.limited

theorem of_abs_le (h : Limited b) (hab : |a| ≤ |b|) : Limited a :=
  let ⟨_, hs⟩ := h.bound
  of_bound (hab.trans hs.le)

theorem of_le (h : Limited b) (ha : 0 ≤ a) (hab : a ≤ b) : Limited a :=
  h.of_abs_le ((abs_of_nonneg ha).trans_le (hab.trans (le_abs_self _)))

theorem abs (h : Limited a) : Limited |a| :=
  let ⟨_, g⟩ := h
  g.abs.limited

theorem squeeze {c : K} (h : Limited a) (g : Limited b) (ha : a ≤ c) (hb : c ≤ b) : Limited c := by
  have hc := (g.sub h).of_le (sub_nonneg.mpr ha) (sub_le_sub hb le_rfl)
  simpa only [sub_add_cancel] using hc.add h

theorem real (r : ℝ) : Limited (K.real r) := (Shadows.real r).limited

theorem expOK (h : Limited a) : ExpOK a :=
  let ⟨_, hb⟩ := h.bound
  (ExpOK.real _).of_le (abs_le.mp hb.le).2

end Limited

instance : ShadowPrice K ℝ where
  price h :=
    let ⟨_, hb⟩ := h.limited.bound
    (Price.real _).of_abs_le (hb.le.trans (le_abs_self _))
  of_high h := shadows_zero_iff.mpr fun ε hε =>
    (h.abs_lt (ExactPrice.real hε.ne').low).trans_eq (abs_of_pos ((Shadows.real ε).pos hε))

namespace Shadows

theorem sqrt (h : Shadows a r) : Shadows a.sqrt (Real.sqrt r) :=
  (Reads.rep a).sqrt.shadows (h (.rep _)).sqrt

theorem sin (h : Shadows a r) : Shadows a.sin (Real.sin r) :=
  (Reads.rep a).sin.shadows ((Real.continuous_sin.tendsto r).comp (h (.rep _)))

theorem cos (h : Shadows a r) : Shadows a.cos (Real.cos r) :=
  (Reads.rep a).cos.shadows ((Real.continuous_cos.tendsto r).comp (h (.rep _)))

theorem exp (h : Shadows a r) : Shadows a.exp (Real.exp r) :=
  ((Reads.rep a).exp h.limited.expOK).shadows (h (.rep _)).rexp

theorem log (h : Shadows a r) (hr : r ≠ 0) : Shadows a.log (Real.log r) :=
  ((Reads.rep a).log (h.ne_zero hr)).shadows ((h (.rep _)).log hr)

end Shadows

theorem Shadows.eq_intCast (h : Shadows a r) (ha : IntK a) : a = ⌊r⌋ := by
  have g : Shadows (⌊r⌋ : K) (⌊r⌋ : ℝ) := .intCast _
  apply le_antisymm
  · refine le_of_not_gt fun e => ?_
    exact (Int.lt_floor_add_one r).not_ge
      ((g.add .one).le h ((IntK.intCast _).add_one_le ha e))
  · refine le_of_not_gt fun e => ?_
    exact (lt_add_one r).not_ge
      (((h.add .one).le g (ha.add_one_le (.intCast _) e)).trans (Int.floor_le _))

theorem Limited.exists_int (h : Limited a) (ha : IntK a) : ∃ n : ℤ, a = n :=
  let ⟨_, g⟩ := h
  ⟨_, g.eq_intCast ha⟩

end Real

/-! ## Complex -/

section Complex
variable [Zoom] {z : KC} {c : ℂ} {a b : K} {r s : ℝ} {u : Hy ℂ}

private theorem complex_iff (h : Reads z u) :
    Tendsto @u uf (𝓝 c) ↔ Shadows z.re c.re ∧ Shadows z.im c.im := by
  rw [h.re.shadows_iff, h.im.shadows_iff]
  constructor
  · exact fun g => ⟨(Complex.continuous_re.tendsto c).comp g, (Complex.continuous_im.tendsto c).comp g⟩
  · rintro ⟨gr, gi⟩
    simpa only [Complex.re_add_im] using
      gr.ofReal.add (gi.ofReal.mul (tendsto_const_nhds (x := Complex.I)))

instance : ShadowReps KC ℂ where
  of_tendsto hx h _ hy := (complex_iff hy).mpr ((complex_iff hx).mp h)

theorem shadows_complex_iff : Shadows z c ↔ Shadows z.re c.re ∧ Shadows z.im c.im :=
  (Reads.rep z).shadows_iff.trans (complex_iff (.rep z))

namespace Shadows

theorem re (h : Shadows z c) : Shadows z.re c.re := (shadows_complex_iff.mp h).1

theorem im (h : Shadows z c) : Shadows z.im c.im := (shadows_complex_iff.mp h).2

theorem mk (h : Shadows a r) (g : Shadows b s) : Shadows (KC.mk a b) (Complex.mk r s) := by
  rw [shadows_complex_iff, KC.mk_re, KC.mk_im]
  exact ⟨h, g⟩

theorem ofK (h : Shadows a r) : Shadows (KC.ofK a) (Complex.ofReal r) := by
  rw [shadows_complex_iff, KC.ofK_re, KC.ofK_im]
  exact ⟨h, zero⟩

theorem complex (c : ℂ) : Shadows (KC.complex c) c := (Reads.complex c).shadow_const

theorem I : Shadows KC.I Complex.I := Reads.I.shadow_const

theorem «conj» (h : Shadows z c) : Shadows (conj z) (conj c) :=
  (Reads.rep z).conj.shadows ((Complex.continuous_conj.tendsto c).comp (h (.rep _)))

theorem norm (h : Shadows z c) : Shadows z.abs ‖c‖ :=
  (Reads.rep z).norm.shadows (h (.rep _)).norm

theorem cexp (h : Shadows z c) : Shadows z.exp (Complex.exp c) :=
  ((Reads.rep z).cexp h.re.limited.expOK).shadows (h (.rep _)).cexp

theorem phase (h : Shadows a r) : Shadows (KC.phase a) (Complex.exp (r * Complex.I)) :=
  (Reads.rep a).phase.shadows ((h (.rep _)).ofReal.mul tendsto_const_nhds).cexp

end Shadows

theorem limited_complex_iff : Limited z ↔ Limited z.re ∧ Limited z.im := by
  constructor
  · rintro ⟨_, h⟩; exact ⟨h.re.limited, h.im.limited⟩
  · rintro ⟨⟨r, h⟩, ⟨s, g⟩⟩
    exact ⟨⟨r, s⟩, shadows_complex_iff.mpr ⟨h, g⟩⟩

instance : ShadowPrice KC ℂ where
  price h := ⟨h.re.price, h.im.price⟩
  of_high := by
    rintro _ ⟨_, hq, hr, hi⟩
    exact shadows_complex_iff.mpr ⟨(hr.high hq).shadows, (hi.high hq).shadows⟩

theorem limited_norm_iff : Limited z.abs ↔ Limited z := by
  constructor
  · exact fun h => limited_complex_iff.mpr
      ⟨h.of_abs_le (z.abs_re_le_abs.trans (le_abs_self _)),
       h.of_abs_le (z.abs_im_le_abs.trans (le_abs_self _))⟩
  · rintro ⟨_, h⟩; exact h.norm.limited

theorem shadows_norm_zero_iff : Shadows z.abs 0 ↔ Shadows z 0 := by
  constructor
  · exact fun h => shadows_complex_iff.mpr
      ⟨h.of_abs_le z.abs_re_le_abs, h.of_abs_le z.abs_im_le_abs⟩
  · intro h
    simpa only [norm_zero] using h.norm

theorem shadows_norm_iff : Shadows z c ↔ Shadows (z - KC.complex c).abs 0 := by
  rw [shadows_norm_zero_iff]
  have hc := Shadows.complex c
  constructor
  · intro h; simpa only [sub_self] using h.sub hc
  · intro h; simpa only [sub_add_cancel, zero_add] using h.add hc

end Complex

/-! ## Products and matrices -/

section Prod
variable {A R B S : Type} [Reps A R] [TopologicalSpace R]
  [Reps B S] [TopologicalSpace S]
  {p : A × B} {q : R × S} {a : A} {b : B} {r : R} {s : S}

theorem Shadows.pair (h : Shadows a r) (g : Shadows b s) : Shadows (a,b) (r,s) :=
  fun _ hx => (h hx.fst).prodMk_nhds (g hx.snd)

variable [ShadowReps A R] [ShadowReps B S]

private theorem prod_of_tendsto {x : Hy (R × S)} (hx : Reads p x) (h : Tendsto @x uf (𝓝 q)) :
    Shadows p.1 q.1 ∧ Shadows p.2 q.2 :=
  ⟨hx.fst.shadows ((continuous_fst.tendsto q).comp h),
   hx.snd.shadows ((continuous_snd.tendsto q).comp h)⟩

instance : ShadowReps (A × B) (R × S) where
  of_tendsto hx h :=
    let ⟨h, g⟩ := prod_of_tendsto hx h
    h.pair g

theorem shadows_prod_iff : Shadows p q ↔ Shadows p.1 q.1 ∧ Shadows p.2 q.2 :=
  ⟨fun h => prod_of_tendsto (.rep p) (h (.rep p)), fun ⟨h, g⟩ => h.pair g⟩

theorem Shadows.fst (h : Shadows p q) : Shadows p.1 q.1 := (shadows_prod_iff.mp h).1
theorem Shadows.snd (h : Shadows p q) : Shadows p.2 q.2 := (shadows_prod_iff.mp h).2

theorem limited_prod_iff : Limited p ↔ Limited p.1 ∧ Limited p.2 :=
  ⟨fun ⟨_, h⟩ => ⟨h.fst.limited, h.snd.limited⟩,
    fun ⟨⟨_, h⟩, ⟨_, g⟩⟩ => (h.pair g).limited⟩

instance [Zero R] [Prices A] [ShadowPrice A R] [Zero S] [Prices B] [ShadowPrice B S] :
    ShadowPrice (A × B) (R × S) where
  price h := ⟨h.fst.price, h.snd.price⟩
  of_high := by
    rintro _ ⟨_, hq, h, g⟩
    exact (h.high hq).shadows.pair (g.high hq).shadows

end Prod

section Pi
variable {ι : Type} {A R : ι → Type} [∀ i, Reps (A i) (R i)] [∀ i, TopologicalSpace (R i)]
  {a : ∀ i, A i} {r : ∀ i, R i}

theorem Shadows.pi (h : ∀ i, Shadows (a i) (r i)) : Shadows a r :=
  fun _ hx => tendsto_pi_nhds.mpr (fun i => h i (hx.apply i))

variable [∀ i, ShadowReps (A i) (R i)]

instance : ShadowReps (∀ i, A i) (∀ i, R i) where
  of_tendsto hx h := .pi fun i => (hx.apply i).shadows (tendsto_pi_nhds.mp h i)

theorem Shadows.apply (h : Shadows a r) (i : ι) : Shadows (a i) (r i) :=
  ((Reads.rep a).apply i).shadows (tendsto_pi_nhds.mp (h (.rep a)) i)

theorem shadows_pi_iff : Shadows a r ↔ ∀ i, Shadows (a i) (r i) :=
  ⟨Shadows.apply, Shadows.pi⟩

theorem limited_pi_iff : Limited a ↔ ∀ i, Limited (a i) := by
  constructor
  · rintro ⟨_, h⟩ i
    exact (h.apply i).limited
  · intro g
    choose s h using g
    exact (Shadows.pi h).limited

instance [∀ i, Zero (R i)] [∀ i, Prices (A i)] [∀ i, ShadowPrice (A i) (R i)] :
    ShadowPrice (∀ i, A i) (∀ i, R i) where
  price h i := (h.apply i).price
  of_high := by
    rintro _ ⟨_, hq, h⟩
    exact .pi fun i => ((h i).high hq).shadows

end Pi

section Matrix
variable {m n A R : Type} [Reps A R] [TopologicalSpace R]
  [ShadowReps A R] {a : Matrix m n A} {r : Matrix m n R}

instance : ShadowReps (Matrix m n A) (Matrix m n R) :=
  inferInstanceAs (ShadowReps (m → n → A) (m → n → R))

theorem shadows_matrix_iff : Shadows a r ↔ ∀ i j, Shadows (a i j) (r i j) := by
  change Shadows (fun i j => a i j) (fun i j => r i j) ↔ _
  simp only [shadows_pi_iff]

theorem Shadows.entry (h : Shadows a r) (i : m) (j : n) : Shadows (a i j) (r i j) :=
  shadows_matrix_iff.mp h i j

theorem limited_matrix_iff : Limited a ↔ ∀ i j, Limited (a i j) := by
  change Limited (fun i j => a i j) ↔ _
  simp only [limited_pi_iff]

instance [Zero R] [Prices A] [ShadowPrice A R] : ShadowPrice (Matrix m n A) (Matrix m n R) :=
  inferInstanceAs (ShadowPrice (m → n → A) (m → n → R))

end Matrix

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
