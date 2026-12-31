module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Passing thin slabs in a perturbed hyperbolic system

Pointwise derivative bounds suffice: mean values or invariant-region
arguments, using tiny monotone primitives to pay for defects, first from
radial speed itself, second (if necessary) from transverse speed.

For the radial speed bound, large speed would enter an invariant region,
in one of two time directions. Force definite progress in the radial
coordinate, contradicting the band condition. To set up the invariant
region correct both saddle coordinates by this tiny primitive.

The final assertion in `Saddle.capture` is designed to separate all
dynamical reasoning from local algebra on phase space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Moon

set_option autoImplicit false

@[expose] public section
noncomputable section
open Ultra.Extensions
open scoped RealArith
open Ultra Filter Set Topology

/-! ## Order estimates

`Tiny` and `Limited` mean tending to zero and bounded (i.e. convergent
along the fixed ultrafilter). `Strong`: bounded below by a positive real.
`Firm`: has strictly positive limit.
-/

def Strong (x : Hy ℝ) := ∃ δ : ℝ, 0 < δ ∧ Ev (δ ≤ x)

abbrev Tiny {E : Type*} [TopologicalSpace E] [Zero E] (x : Hy E) := Near (𝓝 0) x

def Limited (x : Hy ℝ) := ∃ a : ℝ, Near (𝓝 a) x

structure Firm (x : Hy ℝ) : Prop where
  limited : Limited x
  high : Strong x

variable {x y : Hy ℝ} {a : ℝ}

lemma Strong.mono (hx : Strong x) (h : Ev (x ≤ y)) : Strong y := by
  obtain ⟨δ, hδ, hx⟩ := hx
  exact ⟨δ, hδ, (hx.and h).mono fun h => h.1.trans h.2⟩

lemma Strong.congr (hx : Strong x) (h : Ev (x = y)) : Strong y :=
  hx.mono (h.mono fun h => h.le)

lemma Strong.const (ha : 0 < a) : Strong a := ⟨_, ha, .of_forall le_rfl⟩

lemma Strong.pos (hx : Strong x) : Ev (0 < x) := by
  obtain ⟨_, hd, h⟩ := hx
  exact h.mono fun h => hd.trans_le h

lemma Strong.mul (hx : Strong x) (hy : Strong y) : Strong (x * y) := by
  obtain ⟨u, hu, hx⟩ := hx
  obtain ⟨v, hv, hy⟩ := hy
  refine ⟨_, mul_pos hu hv, ?_⟩
  filter_upwards [hx, hy] with i hx hy
  exact mul_le_mul hx hy hv.le (hu.le.trans hx)

lemma Strong.addTiny (hx : Strong x) (hy : Tiny y) : Strong (x+y) := by
  obtain ⟨δ, hδ, hx⟩ := hx
  refine ⟨δ/2, half_pos hδ, ?_⟩
  filter_upwards [hx, hy.ev (lt_mem_nhds (neg_lt_zero.mpr (half_pos hδ)))] with i hx hy
  rarith [hx, hy]

lemma Strong.notTiny (hx : Strong x) : ¬Tiny x := by
  rintro h
  obtain ⟨δ,hδ,hx⟩ := hx
  exact hδ.not_ge ((Near.const _).le h hx)

lemma signedStrong (hx : ¬Tiny x) : ∃ d : ℝ, |d| = 1 ∧ Strong (d*x) := by
  obtain ⟨δ,h⟩ := not_forall.mp (Metric.tendsto_nhds.not.mp hx)
  obtain ⟨hδ,h⟩ := Classical.not_imp.mp h
  have hh : Ev (δ ≤ x ∨ δ ≤ -x) := by
    filter_upwards [ev_not.mpr (show ¬Ev (dist x 0 < δ) from h)] with i hn
    rw [Real.dist_eq, sub_zero, not_lt] at hn
    exact le_max_iff.mp hn
  rcases ev_or.mp hh with h|h
  · exact ⟨1, abs_one, δ, hδ, h.mono fun h => by beta_reduce; rwa [one_mul]⟩
  · exact ⟨-1, by rw [abs_neg, abs_one], δ, hδ, h.mono fun h => by beta_reduce; rwa [neg_one_mul]⟩

lemma Limited.mul (hx : Limited x) (hy : Limited y) : Limited (x*y) :=
  hx.elim fun _ h => hy.elim fun _ k => ⟨_, h.mul k⟩

lemma Limited.congr (hx : Limited x) (he : Ev (x = y)) : Limited y :=
  hx.elim fun _ h => ⟨_, h.congr he⟩

lemma Limited.mulTiny (hx : Limited x) (hy : Tiny y) : Tiny (x*y) := by
  obtain ⟨_,h⟩ := hx
  have t := h.mul hy
  rwa [mul_zero] at t

lemma Limited.add (hx : Limited x) (hy : Limited y) : Limited (x+y) :=
  hx.elim fun _ h => hy.elim fun _ k => ⟨_, h.add k⟩

lemma Limited.const (a : ℝ) : Limited a := ⟨_, .const _⟩

lemma Strong.limitedInv (hx : Strong x) : Limited x⁻¹ := by
  obtain ⟨δ,hδ,hx⟩ := hx
  apply exists_near_of_norm_le (C := δ⁻¹)
  filter_upwards [hx] with i hx
  rw [Real.norm_of_nonneg (inv_pos.mpr (hδ.trans_le hx)).le]
  exact one_div_le_one_div_of_le hδ hx |> (by simpa only [one_div] using ·)

lemma Firm.of (hx : Near (𝓝 a) x) (ha : 0 < a) : Firm x :=
  ⟨⟨a,hx⟩, a/2, half_pos ha, (hx.ev (lt_mem_nhds (half_lt_self ha))).mono fun h => h.le⟩

lemma Firm.inv (hx : Firm x) : Firm x⁻¹ := by
  obtain ⟨a,h⟩ := hx.limited
  obtain ⟨_,hδ,hx⟩ := hx.high
  have ha := hδ.trans_le ((Near.const _).le h hx)
  exact Firm.of (h.inv ha.ne') (inv_pos.mpr ha)

lemma Tiny.plus {E : Type*} [NormedAddCommGroup E] {x y : Hy E}
    (hx : Tiny x) (hy : Tiny y) : Tiny (x+y) := by
  have h := hx.add hy
  rwa [zero_add] at h

lemma Tiny.minus {E : Type*} [NormedAddCommGroup E] {x y : Hy E}
    (hx : Tiny x) (hy : Tiny y) : Tiny (x-y) := by
  have h := hx.sub hy
  rwa [sub_self] at h

lemma Tiny.mulLimited (hx : Tiny x) (hy : Limited y) : Tiny (x*y) :=
  (hy.mulTiny hx).congr (.of_forall (mul_comm ..))

lemma Tiny.limited (hx : Tiny x) : Limited x := ⟨_, hx⟩

/-! ## Scalar calculus -/

abbrev Inside (t b : Hy ℝ) := Ev (t ∈ Icc 0 b)
abbrev Curve := Hy (ℝ → ℝ)
abbrev Der (t : Hy ℝ) (f g : Curve) := Ev (HasDerivAt f (g t) t)

lemma Tiny.smaller (hx : Tiny x) (h : Inside y x) : Tiny y :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx.tendsto h.left h.right

variable {f g u v : Curve} {b : Hy ℝ}

lemma ratio (hb : Ev (0 ≤ b))
    (hf : ∀ t : Hy ℝ, Inside t b → Der t f g)
    (hu : ∀ t : Hy ℝ, Inside t b → Der t u v) :
    ∃ t : Hy ℝ, Inside t b ∧ Ev ((u b-u 0)*g t = (f b-f 0)*v t) := by
  have pf : Ev (∀ t ∈ Icc 0 b, HasDerivAt f (g t) t) :=
    ev_forall.mpr fun t => ev_imp.mpr (hf t)
  have pu : Ev (∀ t ∈ Icc 0 b, HasDerivAt u (v t) t) :=
    ev_forall.mpr fun t => ev_imp.mpr (hu t)
  simp only [Inside, ← ev_and]
  suffices p : Ev (∃ t ∈ Icc 0 b, (u b-u 0)*g t = (f b-f 0)*v t) from ev_exists.mp p
  filter_upwards [hb, pf, pu] with i h hf hu
  rcases h.eq_or_lt with hh|hh
  · rw [← hh]
    exact ⟨0, ⟨le_rfl,le_rfl⟩, by rarith⟩
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f g hh
    (fun x h => (hf x h).continuousAt.continuousWithinAt)
    (fun x h => hf x (Ioo_subset_Icc_self h)) u v
    (fun x h => (hu x h).continuousAt.continuousWithinAt)
    (fun x h => hu x (Ioo_subset_Icc_self h))
  exact ⟨t, Ioo_subset_Icc_self ht, he⟩

lemma mvt (hb : Ev (0 ≤ b)) (hf : ∀ t : Hy ℝ, Inside t b → Der t f g) :
    ∃ t : Hy ℝ, Inside t b ∧ Ev (b*g t = f b-f 0) := by
  obtain ⟨t,h,e⟩ := ratio (u := id) (v := fun _ => 1) hb hf
    (fun _ _ => .of_forall (hasDerivAt_id _))
  exact ⟨t,h,e.mono fun i => by simpa only [id_eq, sub_zero, mul_one] using i⟩

lemma mvt_tiny (hb : Ev (0 ≤ b)) (tb : Tiny b)
    (hf : ∀ t : Hy ℝ, Inside t b → Der t f g)
    (hg : ∀ t : Hy ℝ, Inside t b → Limited (g t)) : Tiny (f b-f 0) := by
  obtain ⟨t,h,e⟩ := mvt hb hf
  exact (tb.mulLimited (hg t h)).congr e

/-- If a curve stays infinitesimal on a macroscopic time interval, then
its derivative cannot be firmly positive on *all* infinitesimal times.
-/
lemma launch
    (hf : ∀ t : Hy ℝ, Inside t 1 → Der t f g)
    (hsmall : ∀ t : Hy ℝ, Inside t 1 → Tiny (f t))
    (hg : ∀ t : Hy ℝ, Inside t 1 → Tiny t → Strong (g t)) : False := by
  have hh : ∀ b : Hy ℝ, Tiny b → Ev (b ≤ 1 ∧ ∀ t ∈ Icc 0 b, b ≤ g t) := by
    intro b hb
    have h := (hb.ev (gt_mem_nhds zero_lt_one)).mono fun h => h.le
    refine h.and (ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_)
    have hi : Inside t 1 :=
      (ht.and h).mono fun h => ⟨h.1.1,h.1.2.trans h.2⟩
    obtain ⟨δ,hδ,hg⟩ := hg t hi (hb.smaller ht)
    exact (hg.and (hb.ev (gt_mem_nhds hδ))).mono fun h => h.2.le.trans h.1
  obtain ⟨s,hs,e⟩ := exists_set_of_near
    (fun b => b ≤ 1 ∧ ∀ t ∈ Icc 0 b, b ≤ g t) hh
  obtain ⟨b,hb,hbs⟩ := (show ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b ∧ b ∈ s from
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)).exists
  have p := e.mono fun h => h b hbs
  have hi (t : Hy ℝ) (ht : Inside t b) : Inside t 1 :=
    (ht.and p.left).mono fun h => ⟨h.1.1,h.1.2.trans h.2⟩
  obtain ⟨t,ht,eq⟩ := mvt (b := b) (.of_forall hb.le) (fun t h => hf t (hi t h))
  have st := Strong.mul (.const hb)
    (show Strong (g t) from ⟨_, hb, (ht.and p.right).mono fun h => h.2 _ h.1⟩)
  exact (st.congr eq).notTiny
    ((hsmall b (hi _ (.of_forall ⟨hb.le,le_rfl⟩))).minus
     (hsmall 0 (.of_forall ⟨le_rfl,zero_le_one⟩)))

lemma bootstrap {δ b : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Icc 0 b))
    (p : ∀ t ∈ Icc 0 b, (∀ s ∈ Icc 0 t, |f s-f 0| ≤ δ) → |f t-f 0| < δ) :
    |f b-f 0| ≤ δ := by
  let g s := |f s-f 0|
  have hg : ContinuousOn g (Icc 0 b) := (hf.sub continuousOn_const).abs
  have g0 : g 0 < δ := by simpa [g]
  by_contra! endpt
  obtain ⟨t,ht⟩ := intermediate_value_Icc hb hg (show δ ∈ _ from ⟨g0.le, endpt.le⟩)
  have K := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := δ))) inter_subset_left
  obtain ⟨r, ⟨hr, he⟩, hmin⟩ := K.exists_isLeast ⟨t, ht.1, ht.2⟩
  change g r = δ at he
  refine he.not_lt (p r hr (fun s hs => ?_))
  by_contra! high
  have sub : Icc 0 s ⊆ Icc 0 b :=
    Icc_subset_Icc_right (hs.2.trans hr.2)
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hs.1 (hg.mono sub)
    (show δ ∈ _ from ⟨g0.le,high.le⟩)
  have e : s = r := hs.2.antisymm ((hmin (show u ∈ _ from ⟨sub hu,hu'⟩)).trans hu.2)
  exact high.ne' (e.symm ▸ he)

def wedge (η x y : ℝ) := 0 ≤ x ∧ η ≤ y ∧ 2*η ≤ x+y

def inward (η x y x' y' : ℝ) :=
  0 < x' ∧ (η = y → 0 < y') ∧ (2*η = x+y → 0 < x'+y')

lemma edge {η x d : ℝ} {f : ℝ → ℝ} (h : HasDerivAt f d x)
    (hx : η ≤ f x) (hp : η = f x → 0 < d) :
    ∀ᶠ t in 𝓝[>] x, η ≤ f t := by
  rcases hx.eq_or_lt with he|he
  · have t := h.tendsto_slope.mono_left (nhdsWithin_mono x (show Ioi x ⊆ {x}ᶜ from
      fun _ hb => (show x < _ from hb).ne'))
    filter_upwards [t.eventually (lt_mem_nhds (hp he)), self_mem_nhdsWithin] with y hy yx
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr yx), zero_mul] at hy
    exact hx.trans (sub_pos.mp hy).le
  · filter_upwards [h.continuousAt.continuousWithinAt.eventually (lt_mem_nhds he)] using
      fun _ h => h.le

lemma trap {η b : ℝ} {x y x' y' : ℝ → ℝ}
    (start : wedge η (x 0) (y 0))
    (hd : ∀ t ∈ Icc 0 b, HasDerivAt x (x' t) t ∧ HasDerivAt y (y' t) t ∧
      (wedge η (x t) (y t) → inward η (x t) (y t) (x' t) (y' t))) :
    ∀ t ∈ Icc 0 b, wedge η (x t) (y t) := by
  let C := {p : ℝ × ℝ | wedge η p.1 p.2}
  have hc : IsClosed C :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
       (isClosed_le continuous_const (continuous_fst.add continuous_snd)))
  have ct : ContinuousOn (fun t => (x t,y t)) (Icc 0 b) :=
    fun t h => ((hd t h).1.continuousAt.prodMk
      (hd t h).2.1.continuousAt).continuousWithinAt
  have cl := ct.preimage_isClosed_of_isClosed isClosed_Icc hc
  rw [inter_comm] at cl
  intro s hs
  refine cl.Icc_subset_of_forall_mem_nhdsWithin start ?_ hs
  rintro t ⟨hw,ht⟩
  obtain ⟨a,d,e⟩ := hd t ⟨ht.1,ht.2.le⟩
  exact (edge a hw.1 (fun _ => (e hw).1)).and
    ((edge d hw.2.1 (e hw).2.1).and (edge (a.add d) hw.2.2 (e hw).2.2))

/-! ## Absorbing the derivative defect -/

/-- `i`: local error weight (one or larger). `c` a correction derivative.
Then `Pay` lets us maintain (strict) derivative inequalities despite
errors small only relative to `i`. -/
structure Pay (i c : Hy ℝ) : Prop where
  big : Strong i
  nn : Ev (0 ≤ c)
  rate : Strong ((1+c)/i)

lemma pay_of {i c : Hy ℝ} (hi : Strong i) (hn : Ev (0 ≤ c))
    (h : ¬ Ev (i = 1) → Strong (c/i)) : Pay i c := by
  refine ⟨hi,hn,?_⟩
  by_cases e : Ev (i = 1)
  · refine ⟨_, zero_lt_one, ?_⟩
    filter_upwards [e,hn] with a e hn
    rw [e, div_one]
    exact le_add_of_nonneg_right hn
  · exact (h e).mono (hi.pos.mono fun h => by
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h.le)

lemma Pay.win {i c r x : Hy ℝ} (p : Pay i c)
    (hx : Strong x) (hr : Tiny ((r-x)/i)) : Strong (r+c) := by
  obtain ⟨δ,hδ,hx⟩ := hx
  have h : Strong ((x+c)/i) := by
    refine ((Strong.const (lt_min hδ zero_lt_one)).mul p.rate).mono ?_
    filter_upwards [p.big.pos, p.nn, hx] with a hp hn hx
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    rarith [min_le_left δ 1, min_le_right δ 1 * hn, hx]
  refine ((h.addTiny hr).mul p.big).congr ?_
  filter_upwards [p.big.pos] with a hi
  rw [← add_div, div_mul_cancel₀ _ hi.ne']
  rarith

lemma mvt_pay {I p c : Curve} (hb : Ev (0 ≤ b)) (tb : Tiny b)
    (hx : Tiny (p b - p 0))
    (hp : ∀ t : Hy ℝ, Inside t b → Der t p c ∧ Pay (I t) (c t))
    (hf : ∀ t : Hy ℝ, Inside t b → Der t f g)
    (hg : ∀ t : Hy ℝ, Inside t b → Limited (g t/I t)) :
    Tiny (f b-f 0) := by
  obtain ⟨t,h,e⟩ := ratio (u := fun t => t+p t) (v := fun t => 1+c t) hb hf
    (fun t h => (hp t h).1.mono fun d => (hasDerivAt_id' _).add d)
  have a := (hp t h).2
  refine (((tb.plus hx).mulLimited (hg t h)).mulLimited a.rate.limitedInv).congr ?_
  filter_upwards [a.rate.pos,e] with j hr e
  rw [mul_inv_eq_iff_eq_mul₀ hr.ne', ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  rarith [e]

/-- Tiny corrector whose derivative takes care of large defects, when
there is radial (or vertical) speed of definite sign. -/
structure Note (t i speed : Hy ℝ) (q : Curve) : Prop where
  diff : Der t q (deriv q)
  small : Tiny (q t)
  rate (d : ℝ) : Strong (d*speed) → Pay i (d*deriv q t)

set_option genSizeOf false
set_option genInjectivity false

structure Run where
  /-- Time horizon, in either direction beyond `[-1,1]`. -/
  T : Hy ℝ
  z : Curve
  u : Curve
  v : Curve
  height : Curve
  vert : Curve
  cost : Curve
  radial : Curve
  vertical : Curve

abbrev Run.dz (s : Run) : Curve := deriv s.z
abbrev Run.du (s : Run) : Curve := deriv s.u
abbrev Run.dv (s : Run) : Curve := deriv s.v
abbrev Run.dh (s : Run) : Curve := deriv s.height
abbrev Run.dp (s : Run) : Curve := deriv s.vert

/-- At each instant. Follow `(z,u,v)`: scaled radial displacement,
displacement from the expected ring (based on inclination), radial
speed. `cost`: local price of errors. If this is not 1, both radial
displacement and height are localized. -/
structure Step (s : Run) (t : Hy ℝ) : Prop where
  dz : Der t s.z s.dz
  du : Der t s.u s.du
  dv : Der t s.v s.dv
  dh : Der t s.height s.dh
  dp : Der t s.vert s.dp
  band : Tiny (s.z t / s.T)
  cost : Strong (s.cost t)
  z : ∃ k : Hy ℝ, Firm k ∧ Tiny (s.dz t - k * s.v t)
  u : ∃ k : Hy ℝ, Firm k ∧ Tiny ((s.du t - k * s.v t) / s.cost t)
  v : Limited (s.v t) → ∃ k : Hy ℝ, Firm k ∧ Tiny ((s.dv t - k * s.u t) / s.cost t)
  near : (¬ Ev (s.cost t = 1)) → Tiny (s.z t - 0.005) ∧ Tiny (s.height t)
  dh_bounded : Limited (s.dh t)
  dp_bounded : Limited (s.dp t / s.cost t)
  h : Tiny (s.v t) → ∃ k : Hy ℝ, Firm k ∧ Tiny (s.dh t - k * s.vert t)
  radial : Note t (s.cost t) (s.dz t) s.radial
  vertical : Note t (s.cost t) (s.dh t) s.vertical

structure Saddle (s : Run) : Prop where
  time : Ev (0 < s.T)
  step (t : Hy ℝ) : Ev (|t| ≤ 1 + s.T) → Step s t

/-! ## Excluding radial speed via invariant wedges -/

lemma push_speed {k v r : Hy ℝ} {d : ℝ} (hk : Firm k) (hv : Strong (d*v))
    (he : Tiny (r-k*v)) : Strong (d*r) :=
  ((hk.high.mul hv).addTiny ((Limited.const d).mulTiny he)).congr
    (.of_forall (by intro; rarith))

variable {s : Run} {t : Hy ℝ}

lemma Step.speed (h : Step s t) {d : ℝ} (hv : Strong (d*s.v t)) : Strong (d*s.dz t) := by
  obtain ⟨_,hk,he⟩ := h.z
  exact push_speed hk hv he

lemma perturb {r k x q i : Hy ℝ} (d : ℝ)
    (hr : Tiny ((r-k*x)/i)) (hk : Firm k) (hi : Strong i) (hq : Tiny q) :
    Tiny ((d*r - k*(d*x+q))/i) :=
  (((Limited.const d).mulTiny hr).minus
    ((hk.limited.mul hi.limitedInv).mulTiny hq)).congr
      (.of_forall (by intro; rarith))

lemma wedge_speed {d e η : ℝ} {q : Hy ℝ} (he : 0 < η) (hq : Tiny q)
    (hw : Ev (wedge η (d*x+q) (e*y+q))) : Strong (e*y) := by
  have h : Strong (e*y+q) := ⟨_, he, hw.mono fun h => h.2.1⟩
  exact (h.addTiny ((Limited.const (-1)).mulTiny hq)).congr
    (.of_forall (by intro; rarith))

lemma wedge_limited {d η : ℝ} {y q : Hy ℝ} (hd : |d| = 1) (hq : Tiny q)
    (hw : Ev (η ≤ d*y+q ∧ d*y+q ≤ 2*η)) : Limited y := by
  have h : Limited (d*y+q) := by
    obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_near
      (show Ev (d*y+q ∈ Icc η (2*η)) from hw)
    exact ⟨a,ha⟩
  have sq : d^2 = 1 := by rw [← sq_abs,hd,one_pow]
  exact ((Limited.const d).mul (h.add ((Limited.const (-1)).mul hq.limited))).congr
    (.of_forall (by intro; rarith [sq * y]))

/-- At positive oriented speed we can pay via `radial` and keep its
correction `q` infinitesimal. On the diagonal face the main `du`
contribution is already strong; on the horizontal face the main `dv`
contribution is strong. -/
lemma Step.inward (h : Step s t) {d e η : ℝ} {q : Hy ℝ}
    (hη : 0 < η) (he : |e| = 1) (hq : Tiny q)
    (hw : Ev (wedge η (d*s.u t+q) (e*s.v t+q))) :
    Ev (inward η (d*s.u t+q) (e*s.v t+q)
      (e*s.du t + e*deriv s.radial t) (d*s.dv t + e*deriv s.radial t)) := by
  have p := h.radial.rate e (h.speed (wedge_speed hη hq hw))
  obtain ⟨a,ha,hu⟩ := h.u
  have ea := perturb e hu ha h.cost hq
  have A := ha.high.mul (show Strong (e*s.v t+q) from
    ⟨_, hη, hw.mono fun h => h.2.1⟩)
  refine (p.win A ea).pos.and (Ev.and (ev_imp.mpr fun eq => ?_) (ev_imp.mpr fun eq => ?_))
  · have hv : Limited (s.v t) := by
      apply wedge_limited (η := η) he hq
      filter_upwards [eq] with i eq
      exact ⟨eq.le, by rarith [eq,hη]⟩
    obtain ⟨_,hb,hv⟩ := h.v hv
    refine (p.win (hb.high.mul ⟨_,hη,?_⟩) (perturb d hv hb h.cost hq)).pos
    filter_upwards [eq,hw] with i eq hw
    rarith [eq,hw.2.2]
  · have hv : Limited (s.v t) := by
      apply wedge_limited (η := η) he hq
      filter_upwards [eq,hw] with i eq hw
      exact ⟨hw.2.1, by rarith [eq,hw.1]⟩
    obtain ⟨b,hb,hv⟩ := h.v hv
    have B : Strong (a*(e*s.v t+q) + b*(d*s.u t+q)) :=
      A.mono ((hw.and hb.high.pos).mono fun h =>
        le_add_of_nonneg_right (mul_nonneg h.2.le h.1.1))
    have r := p.win (r := e*s.du t+d*s.dv t) B
      ((ea.plus (perturb d hv hb h.cost hq)).congr (.of_forall (by intro; rarith)))
    filter_upwards [r.pos,p.nn] with i hr hn
    rarith [hr, hn]

lemma trap_hy {η : ℝ} {x y x' y' : Curve}
    (start : Ev (wedge η (x 0) (y 0)))
    (dx : ∀ t : Hy ℝ, Inside t b → Der t x x')
    (dy : ∀ t : Hy ℝ, Inside t b → Der t y y')
    (p : ∀ t : Hy ℝ, Inside t b → Ev (wedge η (x t) (y t)) →
      Ev (inward η (x t) (y t) (x' t) (y' t))) (t : Hy ℝ) (ht : Inside t b) :
    Ev (wedge η (x t) (y t)) := by
  have h : Ev (∀ t ∈ Icc 0 b, HasDerivAt x (x' t) t ∧ HasDerivAt y (y' t) t ∧
      (wedge η (x t) (y t) → inward η (x t) (y t) (x' t) (y' t))) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      (dx t ht).and ((dy t ht).and (ev_imp.mpr (p t ht)))
  filter_upwards [start,h,ht] with i s h ht using trap s h _ ht

lemma Der.shift {t₀ : Hy ℝ} {a b c : ℝ}
    (h : Der (t₀+a*t) f g) (he : b*a = c) :
    Der t (fun t => b*f (t₀+a*t)) (fun t => c * g (t₀+a*t)) := by
  filter_upwards [h] with i d
  have e := d.comp t ((hasDerivAt_id' t).const_mul a |>.const_add t₀)
  rw [mul_one, mul_comm _ a] at e
  rw [← he, mul_assoc]
  exact e.const_mul b

lemma Der.plus {t : Hy ℝ} (hx : Der t f g) (hy : Der t u v) :
    Der t (fun t => f t+u t) (fun t => g t+v t) :=
  (hx.and hy).mono fun h => h.1.add h.2

lemma exists_way (x : Hy ℝ) : ∃ d : ℝ, |d| = 1 ∧ Ev (0 ≤ d*x) := by
  rcases ev_or.mp (show Ev (0 ≤ x ∨ x ≤ 0) from .of_forall (le_total ..)) with h|h
  · exact ⟨1, abs_one, h.mono fun h => mul_nonneg zero_le_one h⟩
  · exact ⟨-1, by rw [abs_neg,abs_one],
      h.mono fun h => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr zero_le_one) h⟩

namespace Saddle

variable (h : Saddle s)
include h

/-- Radial speed stays infinitesimal on unit time intervals. Otherwise
run with `e` the sign of speed and `d` that of adjusted displacement.
Look in time direction `d*e`. The pair `(d*u,e*v)`, after adding
the radial primitive correction to both components, stays in the wedge.
This gives a radial displacement inconsistent with the bounded band. -/
lemma slow (t₀ : Hy ℝ) (ht₀ : Inside t₀ 1) : Tiny (s.v t₀) := by
  by_contra hfast
  obtain ⟨e,he,δ,hδ,hfast⟩ := signedStrong hfast
  obtain ⟨d,hd,hsgn⟩ := exists_way (s.u t₀)
  let a := d*e
  have ha : |a| = 1 := by rw [abs_mul,hd,he,one_mul]
  have da : d*a = e := by dsimp only [a]; rw [← mul_assoc, ← sq, ← sq_abs d, hd, one_pow, one_mul]
  have ea : e*a = d := by
    dsimp only [a]
    rw [mul_comm d, ← mul_assoc, ← sq, ← sq_abs e, he, one_pow, one_mul]
  let r : Curve := fun t => t₀+a*t
  have hg (t : Hy ℝ) (ht : Inside t s.T) : Step s (r t) := by
    apply h.step
    filter_upwards [ht₀,ht] with i h₁ h₂
    exact (abs_add_le ..).trans (by
      rw [abs_mul, ha, one_mul, abs_of_nonneg h₁.1, abs_of_nonneg h₂.1]
      exact add_le_add h₁.2 h₂.2)
  let q : Curve := fun t => d*s.radial (r t) - d*s.radial (r 0)
  have dq (t : Hy ℝ) (ht : Inside t s.T) :
      Der t q (fun t => e*deriv s.radial (r t)) :=
    ((hg t ht).radial.diff.shift da).mono fun h => h.sub_const _
  have h0 := hg 0 (h.time.mono fun h => ⟨le_rfl,h.le⟩)
  have tq (t : Hy ℝ) (ht : Inside t s.T) : Tiny (q t) :=
    ((Limited.const d).mulTiny (hg t ht).radial.small).minus
      ((Limited.const d).mulTiny h0.radial.small)
  obtain ⟨t,ht,eq⟩ := mvt (h.time.mono fun h => h.le) (fun t ht => (hg t ht).dz.shift da)
  have hw : Ev (wedge (δ/2) (d*s.u (r t)+q t) (e*s.v (r t)+q t)) := by
    refine trap_hy (η := δ/2) ?_
      (fun t ht => ((hg t ht).du.shift da).plus (dq t ht))
      (fun t ht => ((hg t ht).dv.shift ea).plus (dq t ht))
      (fun t ht => (hg t ht).inward (half_pos hδ) he (tq t ht)) t ht
    filter_upwards [hsgn,hfast] with i hd he
    simp only [q, sub_self, add_zero, mul_zero]
    exact ⟨hd,(half_lt_self hδ).le.trans he,by rarith [hd,he]⟩
  have speed := (hg t ht).speed (wedge_speed (half_pos hδ) (tq t ht) hw)
  refine speed.notTiny (((Limited.const d).mulTiny
    ((hg _ (h.time.mono fun h => ⟨h.le,le_rfl⟩)).band.minus h0.band)).congr ?_)
  filter_upwards [h.time,eq] with i hp eq
  dsimp only [r]
  rw [← sub_div, ← mul_div_assoc, div_eq_iff hp.ne']
  rarith [eq]

end Saddle

/-! ## Radial localization after recovering low speed -/

lemma Inside.trans {a b c : Hy ℝ} (h : Inside a b) (k : Inside b c) : Inside a c :=
  (h.and k).mono fun h => ⟨h.1.1,h.1.2.trans h.2.2⟩

lemma start : Inside 0 1 := .of_forall ⟨le_rfl,zero_le_one⟩

lemma Der.scale (h : Der t f g) (d : ℝ) :
    Der t (fun t => d*f t) (fun t => d*g t) :=
  h.mono fun h => h.const_mul d

namespace Saddle

variable (h : Saddle s)
include h

lemma core (ht : Inside t 1) : Step s t := by
  apply h.step
  filter_upwards [ht,h.time] with i ht hp
  rw [abs_of_nonneg ht.1]
  rarith [ht.2,hp]

lemma dz (ht : Inside t 1) : Tiny (s.dz t) := by
  obtain ⟨_,k,e⟩ := (h.core ht).z
  exact (e.plus (k.limited.mulTiny (h.slow t ht))).congr (.of_forall (sub_add_cancel ..))

lemma expensive (ht : Inside t 1) (tt : Tiny t) (hn : ¬ Ev (s.cost t = 1)) :
    Tiny (s.z 0-0.005) ∧ Tiny (s.height 0) := by
  have n := (h.core ht).near hn
  have a := mvt_tiny ht.left tt (fun _ k => (h.core (k.trans ht)).dz)
    (fun _ k => (h.dz (k.trans ht)).limited)
  have b := mvt_tiny ht.left tt (fun _ k => (h.core (k.trans ht)).dh)
    (fun _ k => (h.core (k.trans ht)).dh_bounded)
  exact ⟨(n.1.minus a).congr (.of_forall (by intro; rarith)),
    (n.2.minus b).congr (.of_forall (sub_sub_cancel ..))⟩

lemma helper
    (hn : ¬ (Tiny (s.z 0-0.005) ∧ Tiny (s.height 0) ∧ Tiny (s.vert 0))) :
    ∃ d δ : ℝ, 0 < δ ∧ ∀ t : Hy ℝ, Inside t 1 → Tiny t →
      Ev (|s.vert t-s.vert 0| ≤ δ) → Pay (s.cost t) (d*deriv s.vertical t) := by
  by_cases close : Tiny (s.z 0-0.005) ∧ Tiny (s.height 0)
  · obtain ⟨d,hd,δ,hδ,hg⟩ :=
      signedStrong (show ¬Tiny (s.vert 0) from fun e => hn ⟨close.1,close.2,e⟩)
    refine ⟨d,δ/2, half_pos hδ, fun t ht _ he => ?_⟩
    obtain ⟨_,k,e⟩ := (h.core ht).h (h.slow t ht)
    refine (h.core ht).vertical.rate d (push_speed k ⟨_,half_pos hδ,?_⟩ e)
    filter_upwards [hg,he] with i hg he
    have b : |d*(s.vert t-s.vert 0)| ≤ δ/2 := by rwa [abs_mul,hd,one_mul]
    rarith [hg, (abs_le.mp b).1]
  · refine ⟨0,1,zero_lt_one, fun t ht tt _ =>
      pay_of (h.core ht).cost (.of_forall (by intro; rarith))
        (fun hx => (close (h.expensive ht tt hx)).elim)⟩

lemma collect
    (hn : ¬ (Tiny (s.z 0-0.005) ∧ Tiny (s.height 0) ∧ Tiny (s.vert 0))) :
    ∃ d : ℝ, ∀ t : Hy ℝ, Inside t 1 → Tiny t → Pay (s.cost t) (d*deriv s.vertical t) := by
  obtain ⟨d,δ,hδ,p⟩ := h.helper hn
  refine ⟨d,fun t ht tt => p t ht tt ?_⟩
  have up : Ev (∀ b ∈ Icc 0 t, (∀ r ∈ Icc 0 b, |s.vert r - s.vert 0| ≤ δ) →
      |s.vert b - s.vert 0| < δ) := by
    refine ev_forall.mpr fun b => ev_imp.mpr fun hb => ev_imp.mpr fun hi => ?_
    have hb' := Inside.trans hb ht
    have tb := tt.smaller hb
    have e : Tiny (s.vert b - s.vert 0) :=
      mvt_pay (I := s.cost) (p := fun t => d*s.vertical t)
        (c := fun t => d*deriv s.vertical t) hb.left tb
        (((Limited.const d).mulTiny (h.core hb').vertical.small).minus
          ((Limited.const d).mulTiny (h.core start).vertical.small))
        (fun r hr => ⟨(h.core (hr.trans hb')).vertical.diff.scale d,
          p r (hr.trans hb') (tb.smaller hr) ((hi.and hr).mono fun z => z.1 _ z.2)⟩)
        (fun _ hr => (h.core (hr.trans hb')).dp)
        (fun _ hr => (h.core (hr.trans hb')).dp_bounded)
    exact e.norm.ev (gt_mem_nhds (by rwa [norm_zero]))
  have ct : Ev (∀ r ∈ Icc 0 t, ContinuousAt s.vert r) :=
    ev_forall.mpr fun r => ev_imp.mpr fun hr =>
      (h.core (Inside.trans hr ht)).dp.mono fun h => h.continuousAt
  filter_upwards [up,ct,ht] with i up ct ht
  exact bootstrap hδ ht.1 (fun r hr => (ct r hr).continuousWithinAt) up

lemma du (ht : Inside t 1) : Limited (s.du t / s.cost t) := by
  obtain ⟨_,k,e⟩ := (h.core ht).u
  exact (e.limited.add ((k.limited.mul (h.slow t ht).limited).mul
    (h.core ht).cost.limitedInv)).congr (.of_forall (by intro; rarith))

theorem capture :
    Tiny (s.v 0) ∧
    (Tiny (s.u 0) ∨ (Tiny (s.z 0-0.005) ∧ Tiny (s.height 0) ∧ Tiny (s.vert 0))) := by
  refine ⟨h.slow 0 start, ?_⟩
  by_contra hn
  obtain ⟨a,_,ha⟩ := signedStrong (not_or.mp hn).1
  obtain ⟨d,p⟩ := h.collect (not_or.mp hn).2
  have q (t : Hy ℝ) (ht : Inside t 1) :=
    (Limited.const d).mulTiny (h.core ht).vertical.small
  refine launch (fun t ht =>
    ((h.core ht).dv.scale a).plus ((h.core ht).vertical.diff.scale d))
    (fun t ht => ((Limited.const a).mulTiny (h.slow t ht)).plus (q t ht)) ?_
  intro t ht tt
  have e : Tiny (s.u t-s.u 0) :=
    mvt_pay (I := s.cost) (p := fun t => d*s.vertical t)
      (c := fun t => d*deriv s.vertical t) ht.left tt ((q t ht).minus (q 0 start))
      (fun r hr => ⟨(h.core (hr.trans ht)).vertical.diff.scale d,
        p r (hr.trans ht) (tt.smaller hr)⟩)
      (fun _ hr => (h.core (hr.trans ht)).du)
      (fun _ hr => h.du (hr.trans ht))
  have hu : Strong (a*s.u t) :=
    (ha.addTiny ((Limited.const a).mulTiny e)).congr (.of_forall (by intro; rarith))
  obtain ⟨_,k,hv⟩ := (h.core ht).v (h.slow t ht).limited
  exact (p t ht tt).win (k.high.mul hu)
    (((Limited.const a).mulTiny hv).congr (.of_forall (by intro; rarith)))

end Saddle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Moon
