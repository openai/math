module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Rephase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseCompactness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Rephasing to follow moving marks

See qpackwall. All modulo-π gaps of a grid change by very small
relative amounts along an arc. We can find a rephasing arc following
them all, by a flat interpolation between consecutive marks. The
spacing needn't be regular; we use a lower bound well above the width
cap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Bracket

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Set

section
variable [Zoom]

/-! ## Coordinates cut at a mark -/

variable {x y z : K}

/-- Same modulo π. -/
def Rel (x y : K) := K.sin (x-y) = 0

lemma Rel.sin (h : Rel x y) : |K.sin x| = |K.sin y| := by
  simpa only [add_sub_cancel] using K.abs_sin_add_of_zero h y

lemma Rel.symm (h : Rel x y) : Rel y x := by
  rw [Rel, ← neg_sub x, K.sin_neg, h, neg_zero]

lemma Rel.add {z w} (h : Rel x y) (k : Rel z w) : Rel (x+z) (y+w) := by
  rw [Rel, add_sub_add_comm, K.sin_add, h, k, zero_mul, mul_zero, add_zero]

lemma Rel.trans (h : Rel x y) (k : Rel y z) : Rel x z := by
  rw [Rel, ← sub_add_sub_cancel x y z, K.sin_add, h, k, zero_mul, mul_zero, add_zero]

lemma Rel.refl (x) : Rel x x := by rw [Rel, sub_self, K.sin_zero]

lemma Rel.unique (h : Rel x y) (hx : x ∈ Ioo 0 K.pi) (hy : y ∈ Icc 0 K.pi) :
    x = y := by
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hy
  rcases lt_trichotomy x y with hl|he|hl
  · exact ((K.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (by linarith)).ne' h.symm).elim
  · exact he
  · exact ((K.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (by linarith)).ne' h).elim

lemma exists_cut (x : K) : ∃ y ∈ Icc 0 K.pi, Rel x y := by
  obtain ⟨n, hn, h⟩ := K.exists_reduce_pi (x-K.pi/2)
  obtain ⟨a, b⟩ := abs_le.mp h
  exact ⟨x - n*K.pi, ⟨by linarith, by linarith⟩, by rw [Rel, sub_sub_cancel, K.sin_int_mul_pi hn]⟩

/-- Distance to a left mark, applied to position minus mark. -/
def cut (x : K) := (exists_cut x).choose

lemma rel_cut (x) : Rel x (cut x) := (exists_cut x).choose_spec.2

lemma cut_mem (hx : K.sin x ≠ 0) : cut x ∈ Ioo 0 K.pi := by
  have h : cut x ∈ Icc 0 K.pi := (exists_cut x).choose_spec.1
  have e : K.sin (cut x) ≠ 0 := fun he =>
    hx (abs_eq_zero.mp (by rw [(rel_cut x).sin, he, abs_zero]))
  exact ⟨h.1.lt_of_ne' (fun he => e (by rw [he, K.sin_zero])),
    h.2.lt_of_ne (fun he => e (by rw [he, K.sin_pi]))⟩

lemma lifts_cut : LiftsOn cut {x | K.sin x ≠ 0} :=
  LiftsOn.of_compact_closed (P := fun p => Rel p.1 p.2) (KModel.compactZ_Icc 0 K.pi)
    (.neK (LiftsOn.id.fst.sub LiftsOn.id.snd).sin (.const 0))
    (fun _ _ => exists_cut _)
    (LiftsOn.id.snd.congr fun _ hp =>
      (((rel_cut _).symm.trans hp.2).unique (cut_mem hp.1.1) hp.1.2).symm)

lemma Rel.price {p} (h : Rel x y) (hy : Price p (K.sin y)) : Price p (K.sin x) :=
  hy.of_abs_le h.sin.le

lemma near_cut {p} (h : Price p (K.sin x)) :
    Price p (cut x) ∨ Price p (K.pi - cut x) := by
  obtain ⟨hx, hx'⟩ : cut x ∈ Icc 0 K.pi := (exists_cut x).choose_spec.1
  have hp := (rel_cut x).symm.price h
  rcases le_total (cut x) (K.pi/2) with hl|hl
  · left; exact hp.of_sin (by rwa [abs_of_nonneg hx])
  · right; exact Price.of_sin (abs_le.mpr ⟨by linarith [K.pi_pos], by linarith⟩)
      (by rw [K.sin_pi_sub]; exact hp)

lemma lt_far {p} (h : Price p x) (hn : ¬ Price p y) : |x| < |y| :=
  lt_of_not_ge fun hl => hn (h.of_abs_le hl)

lemma cut_move {d p} (hn : ¬ Price p (K.sin x)) (hd : Price p d)
    (hr : Rel y (x+d)) : cut y = cut x + d := by
  obtain ⟨hx, hx'⟩ : cut x ∈ Icc 0 K.pi := (exists_cut x).choose_spec.1
  have ha : |d| < |cut x| :=
    lt_far hd (fun h => hn ((rel_cut x).price h.sin_of))
  have hb : |d| < |K.pi - cut x| :=
    lt_far hd (fun h => hn ((rel_cut x).price (by rw [← K.sin_pi_sub]; exact h.sin_of)))
  rw [abs_of_nonneg hx, abs_lt] at ha
  rw [abs_of_nonneg (sub_nonneg.mpr hx'), abs_lt] at hb
  have h := hr.trans ((rel_cut x).add (Rel.refl d))
  exact ((h.symm.trans (rel_cut y)).unique ⟨by linarith, by linarith⟩
    (exists_cut y).choose_spec.1).symm

/-! ## Flat transition -/

lemma transition_sub [ArcTheory] [ElemTheory] {p} (h : Price p (x-y)) :
    Price p (x.smoothTransition - y.smoothTransition) := by
  rcases le_or_gt p 0 with hp|hp
  · exact ((Price.smoothTransition _).sub (Price.smoothTransition _)).mono hp
  have hv : Price 0 (mon (-p) • (x-y)) := ((Price.mon _).smul h).mono (by rw [neg_add_cancel])
  exact ((hol_smoothTransition y).price_sub_scaled (fun _ _ => .smoothTransition _)
    (h.high hp) mem_kBall (fun _ ht => mapsTo_line_disc y hv ht)).mono (zero_add p).symm.le

lemma high_ratio {p} (h : Price p x) (hn : ¬ Price p y) : High 0 (x/y) :=
  let ⟨_, hq, hb⟩ := not_price_iff.mp hn
  (h.div hb).high (sub_pos.mpr hq)

end

/-! ## Bracketing -/

lemma argmin [Zoom] [GenericAPI.CompactTheory] {A R : Type} [Reps A R] [Nonempty R]
    {U : Set K} {S : Set A} (f : K → A → K)
    (hf : LiftsOn (Function.uncurry f) (U ×ˢ S)) (hi : ∀ x ∈ U, InjOn (f x) S)
    (hc : CompactZ S) (hs : S.Nonempty) :
    ∃ F, LiftsOn F U ∧ MapsTo F U S ∧ ∀ x ∈ U, ∀ i ∈ S, f x (F x) ≤ f x i := by
  have : Nonempty A := ⟨hs.choose⟩
  have h (x) (hx : x ∈ U) := hc.exists_isMinOn (f := f x) hs
    (hf.comp ((LiftsOn.const x).pair .id) fun _ hy => ⟨hx, hy⟩)
  choose! F hF hmin using h
  refine ⟨F, ?_, fun x hx => hF _ hx, fun x hx i hi => hmin _ hx hi⟩
  have hm : LiftsOn (fun x => f x (F x)) U := by
    refine hf.minOn hc fun x hx => ⟨⟨_, hF _ hx, rfl⟩, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact hmin _ hx hi
  exact LiftsOn.of_compact_closed hc (P := fun p => f p.1 p.2 = f p.1 (F p.1))
    (.neK hf (hm.comp LiftsOn.id.fst fun _ hp => hp.1))
    (fun x hx => ⟨_, hF x hx, rfl⟩)
    (LiftsOn.id.snd.congr fun _ hp => hi _ hp.1.1 hp.1.2 (hF _ hp.1.1) hp.2)

/-- A π-circle displacement of given price. -/
def Near [Zoom] (p : ℝ) (x y : K) := Price p (K.sin (x-y))

section
variable [Zoom] {p : ℝ} {x y z : K}

lemma Near.symm (h : Near p x y) : Near p y x := by
  rw [Near, ← neg_sub x, K.sin_neg]
  exact Price.neg h

lemma Near.trans (h : Near p x y) (k : Near p y z) : Near p x z := by
  rw [Near, ← sub_add_sub_cancel x y z, K.sin_add]
  exact ((Price.mul h (Price.cos _)).mono (add_zero p).symm.le).add
    (((Price.cos _).mul k).mono (zero_add p).symm.le)

lemma Rel.near (h : Rel x y) : Near p x y := by rw [Near, h]; exact .zero

lemma low_inv {x : K} (h : x ≠ 0) (hx : Price (-p) x⁻¹) : Low p x := by
  simpa only [neg_neg, inv_inv] using hx.inv (inv_ne_zero h)

lemma pmul (hx : Price 0 x) (hy : Price p y) : Price p (x*y) :=
  (hx.mul hy).mono (zero_add p).symm.le

end

variable [Request] [Design] [Block] [Loom] {k : ℝ}
local notation "d" => (3 * Jj)

omit [Loom] [Block] in
lemma Jpos : 0 < Jj := by unfold Jj; exact_mod_cast c_pos (q := 80) (by decide)

def active (g : Grid) := {i | g.u i ≠ 0}

lemma separate {g : Grid} (hg : g.Reg k) {i j} (hi : i ∈ active g) (hj : j ∈ active g)
    (hn : Near d (g.q i) (g.q j)) : i = j := by
  by_contra h
  obtain ⟨ha, hb⟩ := hg.apart hi hj h
  have := Price.le hn (low_inv ha (by rwa [← neg_mul]))
  linarith [Jpos]

lemma floor_active {g : Grid} (hg : g.Reg k) {i} (hi : i ∈ active g) :
    mon (k+1) < g.u i := by
  rw [← abs_of_nonneg (hg.nonneg i)]
  exact (low_inv hi (hg.lower i)).mon_lt_abs (lt_add_one k)

lemma compact [GenericAPI.CompactTheory] {g : Grid} (hg : g.Reg k) : CompactZ (active g) := by
  obtain ⟨s, hs, h₁, h₂⟩ := Site.compact.sandwich hg.lifts_u.neg (-mon (k+1))
  convert hs using 1
  exact Subset.antisymm (fun _ hi => h₁ ⟨mem_univ _, neg_lt_neg (floor_active hg hi)⟩)
    fun _ hi => ((mon_pos _).trans_le (neg_le_neg_iff.mp (h₂ hi).2)).ne'

def away (g : Grid) := {x | ∀ i ∈ active g, K.sin (x - g.q i) ≠ 0}

structure Frame (g : K → Grid) (k : ℝ) where
  regAll : ∀ t ∈ delta, (g t).Reg k
  arc : Grid.GapArc g
  hc : CompactZ (active (g 0))
  L : K → Site
  R : K → Site
  liftsL : LiftsOn L (away (g 0))
  liftsR : LiftsOn R (away (g 0))
  mL : MapsTo L (away (g 0)) (active (g 0))
  mR : MapsTo R (away (g 0)) (active (g 0))
  min {x} : x ∈ away (g 0) → ∀ i ∈ active (g 0), cut (x-(g 0).q (L x)) ≤ cut (x-(g 0).q i)
  max {x} : x ∈ away (g 0) → ∀ i ∈ active (g 0), cut (x-(g 0).q i) ≤ cut (x-(g 0).q (R x))

namespace Frame

variable {g : K → Grid} {p : ℝ} {x y t : K} {i : Site}
local notation "C" => Grid.q (g 0)
local notation "S" => active (g 0)
local notation "U" => away (g 0)

lemma inj (h : (g 0).Reg k) (x : K) : InjOn (fun i => cut (x - C i)) S := by
  intro i hi j hj he
  have a := rel_cut (x - C i)
  change cut (x - C i) = _ at he
  rw [he] at a
  have b := ((rel_cut _).trans a.symm).near (p := d)
  rw [Near, sub_sub_sub_cancel_left] at b
  exact separate h hi hj b

lemma make [GenericAPI.CompactTheory] (h : ∀ t ∈ delta, (g t).Reg k)
    (ha : Grid.GapArc g) (hne : (S).Nonempty) : Nonempty (Frame g k) := by
  have h₀ := h _ zero_mem_delta
  have hc := compact h₀
  have hl : LiftsOn (fun p => cut (p.1 - C p.2)) (U ×ˢ S) :=
    lifts_cut.comp (LiftsOn.id.fst.sub (LiftsOn.id.snd.post h₀.lifts_q))
      fun _ hp => hp.1 _ hp.2
  obtain ⟨L, lL, mL, hL⟩ := argmin (fun x i => cut (x - C i)) hl (fun _ _ => inj h₀ _) hc hne
  obtain ⟨R, lR, mR, hR⟩ := argmin (fun x i => -cut (x - C i)) hl.neg
    (fun _ _ _ hi _ hj he => inj h₀ _ hi hj (neg_injective he)) hc hne
  exact ⟨⟨h, ha, hc, L, R, lL, lR, mL, mR, hL _, fun hx i hi => neg_le_neg_iff.mp (hR _ hx i hi)⟩⟩

variable (F : Frame g k)

include F in
lemma reg : (g 0).Reg k := F.regAll _ zero_mem_delta

def a (x) := cut (x - C (F.L x))
def b (x) := K.pi - cut (x - C (F.R x))
def len (x) := F.a x + F.b x
def w (x) := K.smoothTransition (F.a x / F.len x)

lemma apos (hx : x ∈ U) : 0 < F.a x := (cut_mem (hx _ (F.mL hx))).1
lemma bpos (hx : x ∈ U) : 0 < F.b x := sub_pos.mpr (cut_mem (hx _ (F.mR hx))).2
lemma lpos (hx : x ∈ U) : 0 < F.len x := add_pos (F.apos hx) (F.bpos hx)

lemma ww (x) : Price 0 (F.w x) := .smoothTransition _

lemma a_near (h : Price p (F.a x)) : Near p x (C (F.L x)) :=
  (rel_cut _).price h.sin_of

lemma b_near (h : Price p (F.b x)) : Near p x (C (F.R x)) :=
  (rel_cut _).price (by rw [← K.sin_pi_sub]; exact h.sin_of)

lemma len_near (hx : x ∈ U) (h : Price p (F.len x)) :
    Near p x (C (F.L x)) ∧ Near p x (C (F.R x)) :=
  ⟨F.a_near (h.of_le (F.apos hx).le (le_add_of_nonneg_right (F.bpos hx).le)),
   F.b_near (h.of_le (F.bpos hx).le (le_add_of_nonneg_left (F.apos hx).le))⟩

/-! ## Interpolating velocity -/

local notation "v" => fun t i => (Grid.q (g t) i - C i)

include F in
lemma velocity_gap {j} (ht : t ∈ delta) (hi : i ∈ S) (hj : j ∈ S)
    (hn : Near p (C i) (C j)) : Price (p+20) (v t i - v t j) := by
  by_cases he : i = j
  · rw [he, sub_self]; exact .zero
  have h := Price.mul hn (F.arc.rel_q ht hi hj)
  rw [mul_div_cancel₀ _ (F.reg.apart hi hj he).1, sub_sub_sub_comm] at h
  exact h

lemma coincident (hx : x ∉ U) : ∃ i ∈ S, Rel x (C i) := by
  simpa only [away, mem_ofPred_eq, not_forall, not_not, Ne, exists_prop, Rel] using hx

open Classical in
def V (t x) :=
  if hx : x ∈ U then
    v t (F.L x) + F.w x * (v t (F.R x) - v t (F.L x))
  else v t (coincident hx).choose

lemma formula (hx : x ∈ U) : F.V t x =
    v t (F.L x) + F.w x * (v t (F.R x) - v t (F.L x)) :=
  dite_eq_left hx

lemma repr_near (hi : i ∈ S) (hn : Near p x (C i)) :
    ∃ l ∈ S, ∃ r ∈ S, Near p x (C l) ∧ Near p x (C r) ∧
      F.V t x = v t l + F.w x * (v t r - v t l) := by
  by_cases hx : x ∈ U
  · rw [F.formula hx]
    by_cases h : Price p (F.len x)
    · obtain ⟨ha, hb⟩ := F.len_near hx h
      exact ⟨_, F.mL hx, _, F.mR hx, ha, hb, rfl⟩
    rcases near_cut hn with hl|hr
    · have ha : Price p (F.a x) := hl.of_le (F.apos hx).le (F.min hx i hi)
      have hw : F.w x = 0 := K.smoothTransition.zero_of_small (high_ratio ha h)
      exact ⟨_, F.mL hx, _, F.mL hx, F.a_near ha, F.a_near ha, by rw [hw, zero_mul, zero_mul]⟩
    · have hb : Price p (F.b x) :=
        hr.of_le (F.bpos hx).le (sub_le_sub_left (F.max hx i hi) _)
      have hw : F.w x = 1 := K.smoothTransition.one_of_small (by
        rw [one_sub_div (F.lpos hx).ne', len, add_sub_cancel_left]
        exact high_ratio hb h)
      refine ⟨_, F.mR hx, _, F.mR hx, F.b_near hb, F.b_near hb, ?_⟩
      rw [hw, one_mul, one_mul, add_sub_cancel, add_sub_cancel]
  · obtain ⟨hi', hz⟩ := (coincident hx).choose_spec
    exact ⟨_, hi', _, hi', hz.near, hz.near, by rw [V, dite_eq_right hx, sub_self, mul_zero, add_zero]⟩

lemma exact_near (hi : i ∈ S) (hn : Near d x (C i)) : F.V t x = v t i := by
  obtain ⟨l, hl, r, hr, nl, nr, e⟩ := F.repr_near (t := t) hi hn
  rw [e, separate F.reg hl hi (nl.symm.trans hn), separate F.reg hr hi (nr.symm.trans hn),
    sub_self, mul_zero, add_zero]

lemma price_near (ht : t ∈ delta) (hi : i ∈ S) (hn : Near p x (C i)) :
    Price (p+20) (F.V t x - v t i) := by
  obtain ⟨l, hl, r, hr, nl, nr, e⟩ := F.repr_near (t := t) hi hn
  rw [e, add_sub_right_comm]
  exact (F.velocity_gap ht hl hi (nl.symm.trans hn)).add
    (pmul (F.ww x) (F.velocity_gap ht hr hl (nr.symm.trans nl)))

lemma cheap (ht : t ∈ delta) (x) : Price 0 (F.V t x) := by
  have h (i) : Price 0 (v t i) :=
    ((F.regAll t ht).q_price.apply i).sub (F.reg.q_price.apply i)
  unfold V
  split
  · exact (h _).add (pmul (F.ww x) ((h _).sub (h _)))
  · exact h _

lemma init (x) : F.V 0 x = 0 := by
  unfold V; split
  · simp only [sub_self, mul_zero, add_zero]
  · exact sub_self _

lemma arcV (x) : Arc (fun t => F.V t x) := by
  have h (i) : Arc (fun t => v t i) :=
    ((Grid.arc_iff.mp F.arc.arc).1.apply i).sub (.const _)
  by_cases hx : x ∈ U
  · simp only [F.formula hx]
    exact (h _).add ((Arc.const _).mul ((h _).sub (h _)))
  · simp only [V, dite_eq_right hx]
    exact h _

/-! ## Between marks -/

omit [Loom] in
lemma offset (hn : Near p y x) : ∃ z, Price p z ∧ Rel y (x + z) := by
  obtain ⟨n, hn', hr⟩ := K.exists_reduce_pi (y-x)
  have e : Rel (y-x) (y-x - n*K.pi) := by rw [Rel, sub_sub_cancel, K.sin_int_mul_pi hn']
  refine ⟨_, (e.symm.price hn).of_sin hr, ?_⟩
  simpa only [add_sub_cancel] using (Rel.refl x).add e

lemma away_far (hn : ¬ ∃ i ∈ S, Near p x (C i)) : x ∈ U :=
  fun _ hi h => hn ⟨_, hi, Rel.near h⟩

lemma move (hn : ¬ ∃ i ∈ S, Near p x (C i)) {z} (hz : Price p z) (e : Rel y (x+z)) :
    F.V t y = v t (F.L x) + K.smoothTransition ((F.a x + z) / F.len x) *
      (v t (F.R x) - v t (F.L x)) := by
  have hx := away_far hn
  have hyx : Near p y x :=
    e.near.trans (by rw [Near, add_sub_cancel_left]; exact hz.sin_of)
  have hy : y ∈ U := away_far (p := p) fun ⟨_, hi, hi'⟩ => hn ⟨_, hi, hyx.symm.trans hi'⟩
  have cm (i) (hi : i ∈ S) : cut (y - C i) = cut (x - C i) + z :=
    cut_move (fun h => hn ⟨_, hi, h⟩) hz (by
      rw [Rel, sub_add_eq_add_sub, sub_sub_sub_cancel_right]
      exact e)
  have el : F.L y = F.L x := by
    apply inj F.reg y (F.mL hy) (F.mL hx)
    refine le_antisymm (F.min hy _ (F.mL hx)) ?_
    beta_reduce
    rw [cm _ (F.mL hx), cm _ (F.mL hy)]
    gcongr
    exact F.min hx _ (F.mL hy)
  have er : F.R y = F.R x := by
    apply inj F.reg y (F.mR hy) (F.mR hx)
    refine le_antisymm ?_ (F.max hy _ (F.mR hx))
    beta_reduce
    rw [cm _ (F.mR hx), cm _ (F.mR hy)]
    gcongr
    exact F.max hx _ (F.mR hy)
  have ea : F.a y = F.a x + z := by rw [a, el, cm _ (F.mL hx)]; rfl
  have eb : F.b y = F.b x - z := by rw [b, er, cm _ (F.mR hx), ← sub_sub]; rfl
  have ec : F.len y = F.len x := by rw [len, ea, eb, len]; ring
  rw [F.formula hy, w, el, er, ec, ea]

lemma lip [ArcTheory] [ElemTheory] (ht : t ∈ delta) (hn : Near p y x) :
    Price (p+20) (F.V t y - F.V t x) := by
  by_cases h : ∃ i ∈ S, Near p x (C i)
  · obtain ⟨_, hi, h⟩ := h
    exact (F.price_near ht hi (hn.trans h)).sub_trans (F.price_near ht hi h).sub_symm
  obtain ⟨z, hz, e⟩ := offset hn
  have hx := away_far h
  rw [F.move h hz e, F.formula hx, w, add_sub_add_left_eq_sub, ← sub_mul]
  obtain ⟨q, hq⟩ := exists_exact (F.lpos hx).ne'
  obtain ⟨nl, nr⟩ := F.len_near hx hq.price
  have hv := F.velocity_gap ht (F.mR hx) (F.mL hx) (nr.symm.trans nl)
  rw [show p + 20 = (p-q)+(q+20) by ring]
  refine Price.mul (transition_sub ?_) hv
  rw [← sub_div, add_sub_cancel_left]
  exact hz.div hq.low

lemma capV [ElemTheory] (x t) : Arc (fun z => F.V t (x + cap * z)) := by
  have hp {z} (hz : z ∈ delta) : Price d (cap * z) :=
    (Rephase.cap_ex.price.mul (High.price hz)).mono (add_zero _).symm.le
  by_cases h : ∃ i ∈ S, Near d x (C i)
  · obtain ⟨_, hi, h⟩ := h
    refine (Arc.const _).congr fun z hz => (F.exact_near hi (Near.trans ?_ h)).symm
    rw [Near, add_sub_cancel_left]
    exact (hp hz).sin_of
  have hx := away_far h
  have hn : ¬ Price d (F.len x) :=
    fun hl => h ⟨_, F.mL hx, (F.len_near hx hl).1⟩
  have ha : Arc (fun z => K.smoothTransition ((F.a x + cap * z) / F.len x)) := by
    apply hol_smoothTransition (F.a x / F.len x)
    · simp only [div_eq_mul_inv]
      exact ((Arc.const _).add ((Arc.const _).mul Arc.id)).mul (.const _)
    · intro z hz
      change High 0 ((_ + _) / _ - _ / _)
      rw [← sub_div, add_sub_cancel_left]
      exact high_ratio (hp hz) hn
  exact ((Arc.const _).add (ha.mul (.const _))).congr fun z hz =>
    (F.move h (hp hz) (.refl _)).symm

/-! ## Lifting -/

lemma liftsV (ht : t ∈ delta) : Lifts (F.V t) := by
  have lv : Lifts (v t) := (F.regAll t ht).lifts_q.sub F.reg.lifts_q
  have ls (s : Set (K × Site)) : LiftsOn (fun p => K.sin (p.1 - C p.2)) s :=
    (LiftsOn.id.fst.sub (LiftsOn.id.snd.post F.reg.lifts_q)).sin
  have da : DetectOn univ (fun x => x ∈ U) :=
    (DetectOn.neK (ls _) (.const 0)).forall_compactZ F.hc
  refine LiftsOn.glue₂ da
    ((DetectOn.lt (ls _).abs (.const cap)).exists_compactZ F.hc) ?_ ?_ ?_
  · intro x _
    by_cases hx : x ∈ U
    · exact Or.inl hx
    obtain ⟨_, hi, h⟩ := coincident hx
    exact Or.inr ⟨_, hi, by rw [h, abs_zero]; exact mon_pos _⟩
  · refine LiftsOn.mono (show LiftsOn (F.V t) U from ?_) fun _ h => h.2
    have la : LiftsOn F.a U :=
      lifts_cut.comp (LiftsOn.id.sub (F.liftsL.post F.reg.lifts_q)) fun _ h => h _ (F.mL h)
    have lb : LiftsOn F.b U :=
      (LiftsOn.const _).sub (lifts_cut.comp (LiftsOn.id.sub (F.liftsR.post F.reg.lifts_q))
        fun _ h => h _ (F.mR h))
    have lw : LiftsOn F.w U :=
      (la.div (la.add lb) (fun _ h => (F.lpos h).ne')).smoothTransition
    exact ((F.liftsL.post lv).add (lw.mul ((F.liftsR.post lv).sub (F.liftsL.post lv)))).congr
      fun _ hx => (F.formula hx).symm
  · refine LiftsOn.of_compact_closed F.hc
      (P := fun p => |K.sin (p.1 - C p.2)| ≤ cap)
      ((DetectOn.lt (.const cap) (ls _).abs).congr fun _ _ => not_le.symm) ?_ ?_
    · rintro x ⟨-, i, hi, h⟩; exact ⟨i, hi, h.le⟩
    · exact (LiftsOn.id.snd.post lv).congr fun _ h =>
        (F.exact_near h.1.2 (Price.of_mon h.2)).symm

lemma follow [ElemTheory] [ArcTheory] : Follow g (fun t x => x + F.V t x) where
  step := {
    arc := fun x => (Arc.const _).add (F.arcV x)
    init := funext fun x => by rw [F.init, add_zero]; rfl
    ok := fun ht => {
      lifts := LiftsOn.id.add (F.liftsV ht)
      arc := fun x => ((Arc.const _).add ((Arc.const _).mul Arc.id)).add (F.capV x _)
      loose := fun x => by rw [add_sub_cancel_left]; exact F.cheap ht x
      close := fun _ _ => Rephase.close_of fun hn => by
        rw [add_sub_add_comm, add_sub_cancel_left]
        exact F.lip ht hn
    }
  }
  shift _ hi _ h := by
    rw [F.exact_near hi]
    exact (pmul (Price.ofNat 4) Rephase.cap_ex.price).of_abs_le (h.trans (le_abs_self _))

end Frame

theorem existence [ElemTheory] [ArcTheory] [GenericAPI.CompactTheory]
    {g : K → Grid} (h : ∀ t ∈ delta, (g t).Reg k) (ha : Grid.GapArc g) :
    ∃ f, Follow g f := by
  by_cases hn : (active (g 0)).Nonempty
  · obtain ⟨F⟩ := Frame.make h ha hn
    exact ⟨_, F.follow⟩
  · exact ⟨_, .identity, fun _ hi => (hn ⟨_, hi⟩).elim⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Bracket
