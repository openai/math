module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.CatalystTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tint

/-!
# The triadic interaction: order in the dilation variable

For a goal of ADS §gfast, we exploit analytic continuation in
a dilation variable a and allow poles in this variable. We'll use it
throughout on the *actual samples*: e.g., the statement of a PDE will
always be needed only there.

* `Order S P m f`: a sampled family with order ≥ m.
* `Shows S P m f g` tracks also the leading coefficient g.
* Leading coefficient extraction on samples.

The meaning of the order condition: after removing a^m, the sampled
family has an analytic extension across zero. Regularity is joint in
the remaining variables (`Pad`). We needn't track price here: we
extract coefficients *exactly*. It's convenient to use a rescaled
extension variable t ∈ delta; see `dilate`.

API notes:
* Use curried sampled fields `K → X → Y`, where X is usually `KV 4`.
  The sample index j ranges in `S.set`, the space point x in `P.s`.
  The functions' values outside are irrelevant.
* With `Shows`, identify leading coefficients using `Shows.eq_of`,
  `Shows.vanish`, etc., or extract pointwise using `peek`.
* With `Order`, recover `Shows` with the canonical coefficient (`Order.shows`)
  or just open the existential. Forget to pointwise order via
  `Order.point`. Upgrade pointwise order to full order: `Order.of_point`
  (assuming a starting full order, possibly low).
* Arithmetic APIs closely parallel `Fringe`, plus `const` (no price
  hypothesis), `fixed` (dilation-independent), `scale` (multiply
  by a monomial), `move` (compose with a dilation-dependent plot),
  `lower` (at any strictly lower order, shows 0). Differentiation:
  `diff`, `diff_var` (variable direction), right versions, all on cozy
  meshes.

This file also includes:
* Sections on taking limits, spatial differentiation and pasting.
* A few non-asymptotic `Fringe` bounds for complexified variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FastAdd
section
namespace Cubic.Laurent

open ZoomCalc

variable [Zoom]

/-! ## Dilation samples -/

structure Samples where
  c : Catalyst K
  good : c.Good 1
  sharp : ∃ s, c.Sharp s

/-- Scale the analytic variable to get a. -/
def dilate (t : K) := t * mon (3/10)

/-- Analytic parameter domain. -/
abbrev disk := Pad.whole delta

theorem dilate_zero : dilate 0 = 0 := zero_mul _

theorem high_dilate {t : K} (ht : t ∈ delta) : High (3/10) (dilate t) := by
  simpa only [dilate, zero_add] using (mem_delta.mp ht).mul_price (Price.mon (3/10))

theorem fringe_dilate : Fringe disk (3/10) dilate where
  lift := .mul .id (.const _)
  price ht := (high_dilate ht).price
  arc h := Arc.mul h.plot (.const _)

namespace Samples

variable (S : Samples)

abbrev set := S.c.dilations.set

def a (j : K) := S.c.factor j * mon (1/2)
def t (j : K) := S.c.factor j * mon (1/5)

theorem dilate_t (j : K) : dilate (S.t j) = S.a j := by
  unfold dilate t a
  rw [mul_assoc, ← mon_add, show (1:ℝ)/5 + 3/10 = 1/2 by norm_num]

variable {S} {j : K}

theorem factor_price (hj : j ∈ S.set) : ExactPrice 0 (S.c.factor j) := by
  obtain ⟨h₁,h₂⟩ := S.good.factor_mem j hj
  exact ⟨(Price.ofNat 2).of_le (zero_le_one.trans h₁) h₂,
    ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact h₁.trans (le_abs_self _))⟩

variable (S)

theorem a_price (hj : j ∈ S.set) : ExactPrice (1/2) (S.a j) := by
  simpa only [a, zero_add] using (factor_price hj).mul (.mon (1/2))

theorem ne (hj : j ∈ S.set) : S.a j ≠ 0 := (S.a_price hj).ne_zero

theorem mem (hj : j ∈ S.set) : S.t j ∈ delta :=
  mem_delta.mpr (((factor_price hj).mul (.mon (1/5))).price.high (by norm_num))

theorem t_lift : LiftsOn S.t S.set := S.good.factor_lifts.mul (.const _)
theorem a_lift : LiftsOn S.a S.set := S.good.factor_lifts.mul (.const _)

theorem zpow_lift (m : ℤ) : LiftsOn (fun j => S.a j ^ m) S.set := by
  cases m with
  | ofNat n => simpa using S.a_lift.pow n
  | negSucc n => simpa only [zpow_negSucc] using (S.a_lift.pow (n+1)).inv fun _ hj => pow_ne_zero _ (S.ne hj)

theorem zpow_price (hj : j ∈ S.set) (m : ℤ) : ExactPrice (m * (1/2)) (S.a j ^ m) := by
  cases m with
  | ofNat n => simpa using (S.a_price hj).pow n
  | negSucc n =>
    rw [zpow_negSucc, Int.cast_negSucc, neg_mul]
    simpa only [Nat.cast_add, Nat.cast_one] using ((S.a_price hj).pow (n+1)).inv

theorem extracts [Catalyst.Theory] : S.c.Extracts :=
  let ⟨_,h⟩ := S.sharp
  Catalyst.Theory.extract S.good h

end Samples

/-! ## Sampled order -/

variable {X X₀ Y Y₀ A A₀ B B₀ : Type}
variable [Reps X X₀] [Reps Y Y₀] [Reps A A₀] [Reps B B₀]
variable [Prices A] [Arcs A] [Prices B] [Arcs B]

section
variable [SMul K A]

/-- An analytic extension of a sampled family, after dividing by a monomial. -/
structure Extends (S : Samples) (P : Pad X) (m : ℤ) (f : K → X → A)
    (p : ℝ) (F : K → X → A) : Prop where
  fringe : Fringe (disk.prod P) p (Function.uncurry F)
  sample {j} : j ∈ S.set → ∀ {x}, x ∈ P.s → f j x = S.a j ^ m • F (S.t j) x

/-- Order at least m with leading coefficient g. -/
def Shows (S : Samples) (P : Pad X) (m : ℤ) (f : K → X → A) (g : X → A) : Prop :=
  ∃ p F, Extends S P m f p F ∧ Set.EqOn g (F 0) P.s

/-- Order at least m (the family extends analytically after dividing by a^m). -/
def Order (S : Samples) (P : Pad X) (m : ℤ) (f : K → X → A) : Prop :=
  ∃ g, Shows S P m f g

/-- Common leading coefficient. -/
def Same {ι : Type*} (S : Samples) (P : Pad X) (m : ℤ) (f : ι → K → X → A) : Prop :=
  ∃ g, ∀ i, Shows S P m (f i) g
end

variable {S : Samples} {P P' : Pad X} {Q : Pad Y}
variable {m n : ℤ} {p q : ℝ}
variable {f f' F : K → X → A} {g g' : X → A}

section
variable [SMul K A]

theorem Shows.order (h : Shows S P m f g) : Order S P m f := ⟨_, h⟩

theorem Extends.shows (h : Extends S P m f p F) : Shows S P m f (F 0) :=
  ⟨_,_, h, fun _ _ => rfl⟩

theorem Extends.order (h : Extends S P m f p F) : Order S P m f := h.shows.order

theorem Order.extend (h : Order S P m f) : ∃ p F, Extends S P m f p F :=
  let ⟨_,_,_,k,_⟩ := h
  ⟨_,_,k⟩

theorem Extends.fix (h : Extends S P m f p F) {t} (ht : t ∈ delta) : Fringe P p (F t) :=
  h.fringe.fixLeft ht

theorem Extends.arc (h : Extends S P m f p F) {x} (hx : x ∈ P.s) :
    Arc (fun t => F t x) :=
  (h.fringe.fixRight hx).arc (g := id) ⟨Arc.id, fun _ => id⟩

theorem Shows.fringe (h : Shows S P m f g) : ∃ p, Fringe P p g :=
  let ⟨_,_,u,v⟩ := h
  ⟨_,(u.fix zero_mem_delta).congr v.symm⟩

theorem Shows.congr (h : Shows S P m f g)
    (e : ∀ j ∈ S.set, ∀ x ∈ P.s, f j x = f' j x)
    (d : ∀ x ∈ P.s, g x = g' x) :
    Shows S P m f' g' :=
  let ⟨_,_,u,v⟩ := h
  ⟨_,_,⟨u.fringe, fun hj _ hx => (e _ hj _ hx).symm.trans (u.sample hj hx)⟩,
    fun _ hx => (d _ hx).symm.trans (v hx)⟩

theorem Shows.congr_left (h : Shows S P m f g)
    (e : ∀ j ∈ S.set, ∀ x ∈ P.s, f j x = f' j x) :
    Shows S P m f' g :=
  h.congr e (fun _ _ => rfl)

theorem Shows.congr_right (h : Shows S P m f g)
    (e : ∀ x ∈ P.s, g x = g' x) : Shows S P m f g' :=
  h.congr (fun _ _ _ _ => rfl) e

theorem Order.congr (h : Order S P m f)
    (e : ∀ j ∈ S.set, ∀ x ∈ P.s, f j x = f' j x) :
    Order S P m f' :=
  let ⟨_,u⟩ := h
  (u.congr_left e).order

theorem Extends.move (h : Extends S P m f p F) {k}
    (e : (disk.prod Q).Map P k) :
    Extends S Q m (fun j y => f j (k (S.t j, y))) p (fun t y => F t (k (t, y))) where
  fringe := h.fringe.comp (.pair .left e)
  sample hj _ hy := h.sample hj (e.maps ⟨S.mem hj, hy⟩)

theorem Shows.move (h : Shows S P m f g) {k} (e : (disk.prod Q).Map P k) :
    Shows S Q m (fun j y => f j (k (S.t j, y))) (fun y => g (k (0,y))) :=
  let ⟨_,_,u,v⟩ := h
  ⟨_,_,u.move e, fun _ hy => v (e.maps ⟨zero_mem_delta, hy⟩)⟩

theorem Order.move (h : Order S P m f) {k} (e : (disk.prod Q).Map P k) :
    Order S Q m (fun j y => f j (k (S.t j, y))) :=
  let ⟨_,u⟩ := h
  (u.move e).order

theorem Shows.comp (h : Shows S P m f g) {k} (e : Q.Map P k) :
    Shows S Q m (fun j y => f j (k y)) (fun y => g (k y)) :=
  h.move (e.comp .right)

theorem Order.comp (h : Order S P m f) {k} (e : Q.Map P k) :
    Order S Q m (fun j y => f j (k y)) :=
  h.move (e.comp .right)

theorem Shows.restrict (h : Shows S P m f g) (e : P' ≤ P) :
    Shows S P' m f g :=
  h.comp (.of_le e)

theorem Order.restrict (h : Order S P m f) (e : P' ≤ P) :
    Order S P' m f :=
  h.comp (.of_le e)

end

/-! ## Exact interpolation -/

section
variable [AddCommGroup A] [Module K A] [Cart A]

/-- Extract coefficient m. Here we use this operator mostly for leading
coefficients. For m = -2 the integrand simplifies. -/
def peek (S : Samples) (m : ℤ) (v : K → A) : A :=
  mon 1 • ∫ᶻ j, S.c.weight j • S.a j ^ (-2-m) • v j ∂S.c.dilations

omit [Reps A A₀] in
theorem peek_neg_two (S : Samples) (v : K → A) :
    peek S (-2) v = mon 1 • ∫ᶻ j, S.c.weight j • v j ∂S.c.dilations := by
  simp only [peek, sub_self, zpow_zero, one_smul]

omit [Reps A A₀] in
theorem peek_congr {v w : K → A} (e : Set.EqOn v w S.set) :
    peek S m v = peek S m w := by
  unfold peek
  refine congrArg (mon 1 • ·) (integralZ_congr fun j hj => ?_)
  rw [e hj]

variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable [ArcTheory] [Catalyst.Theory]

include A₀
theorem peek_eq {v F : K → A} (h : Arc F)
    (e : ∀ j ∈ S.set, v j = S.a j ^ m • F (S.t j)) :
    peek S m v = F 0 := by
  have hc : Hol (fun a => F (a * mon (-(3/10)))) (disc (3/10) 0) := by
    refine h.hol.comp (.mul .id (.const _)) fun a ha => ?_
    have ha' : High (3/10) a := by simpa only [mem_disc, sub_zero] using ha
    exact mem_delta.mpr (by
      simpa only [add_neg_cancel] using ha'.mul_price (.mon (-(3/10))))
  have hz := ExactPrice.mon (1/2)
  unfold peek
  rw [S.extracts 0 hc (hz.price.high (by norm_num)) hz.ne_zero, coeffZ_zero]
  · rw [zero_mul, smul_smul, inv_pow, sq, ← mon_add, show (1:ℝ)/2+1/2=1 by norm_num,
      mul_inv_cancel₀ (ExactPrice.mon 1).ne_zero, one_smul]
  · intro j hj
    change S.a j ^ 2 • S.a j ^ (-2-m) • v j = F (S.a j * _)
    rw [e j hj, smul_smul (S.a j ^ (-2-m)), ← zpow_add₀ (S.ne hj), sub_add_cancel, zpow_neg,
      zpow_ofNat, smul_inv_smul₀ (pow_ne_zero _ (S.ne hj)), ← S.dilate_t j, mon_neg, dilate,
      mul_inv_cancel_right₀ (ExactPrice.mon _).ne_zero]

theorem Samples.eqOn_of_arc {F G : K → A} (h : Arc F) (k : Arc G)
    (e : ∀ j ∈ S.set, F (S.t j) = G (S.t j)) :
    Set.EqOn F G delta := by
  refine h.eqOn_of_coeffZ k fun n => ?_
  let data := fun j => (S.t j ^ (n+2))⁻¹ • F (S.t j)
  have r : ∀ j ∈ S.set, S.t j ^ (n+2) • data j = F (S.t j) := by
    intro j hj
    exact smul_inv_smul₀
      (pow_ne_zero _ ((factor_price hj).mul (.mon (1/5))).ne_zero) _
  have hz := ExactPrice.mon (1/5)
  have gz := hz.price.high (show (0:ℝ) < 1/5 by norm_num)
  apply smul_right_injective A (pow_ne_zero 2 (inv_ne_zero hz.ne_zero))
  dsimp only
  rw [← S.extracts n (delta_eq_disc ▸ h.hol) gz hz.ne_zero r,
    ← S.extracts n (delta_eq_disc ▸ k.hol) gz hz.ne_zero
      (data := data) (fun j hj => (r j hj).trans (e j hj))]

theorem Extends.peek_eq (h : Extends S P m f p F) {x} (hx : x ∈ P.s) :
    peek S m (fun j => f j x) = F 0 x :=
  Laurent.peek_eq (h.arc hx) fun _ hj => h.sample hj hx

theorem Shows.peek_eq (h : Shows S P m f g) {x} (hx : x ∈ P.s) :
    peek S m (fun j => f j x) = g x :=
  let ⟨_,_,u,v⟩ := h
  (u.peek_eq hx).trans (v hx).symm

theorem Order.shows (h : Order S P m f) :
    Shows S P m f (fun x => peek S m (fun j => f j x)) :=
  let ⟨_,h⟩ := h
  h.congr_right fun _ hx => (h.peek_eq hx).symm

theorem Shows.eq_of (h : Shows S P m f g) {y : Y} {f' : K → Y → A} {g' : Y → A}
    (k : Shows S Q m f' g') {x} (hx : x ∈ P.s) (hy : y ∈ Q.s)
    (e : ∀ j ∈ S.set, f j x = f' j y) :
    g x = g' y := by
  rw [← h.peek_eq hx, ← k.peek_eq hy]
  exact peek_congr (fun j => e j)

theorem Shows.unique (h : Shows S P m f g) (k : Shows S P m f g') : Set.EqOn g g' P.s :=
  fun _ hx => h.eq_of k hx hx (fun _ _ => rfl)

theorem Extends.eq_of (h : Extends S P m f p F) {f' G : K → Y → A}
    (k : Extends S Q m f' q G) {x y} (hx : x ∈ P.s) (hy : y ∈ Q.s)
    (e : ∀ j ∈ S.set, f j x = f' j y)
    {t} (ht : t ∈ delta) : F t x = G t y := by
  refine Samples.eqOn_of_arc (S := S) (h.arc hx) (k.arc hy) ?_ ht
  intro j hj
  exact smul_right_injective A (zpow_ne_zero m (S.ne hj))
    ((h.sample hj hx).symm.trans ((e j hj).trans (k.sample hj hy)))

theorem Extends.vanish (h : Extends S P m f p F) {x} (hx : x ∈ P.s)
    (e : ∀ j ∈ S.set, f j x = 0) {t} (ht : t ∈ delta) : F t x = 0 := by
  refine Samples.eqOn_of_arc (S := S) (h.arc hx) (.const 0) ?_ ht
  intro j hj
  exact smul_right_injective A (zpow_ne_zero m (S.ne hj))
    ((h.sample hj hx).symm.trans ((e j hj).trans (smul_zero _).symm))

theorem Shows.vanish (h : Shows S P m f g) {x} (hx : x ∈ P.s)
    (e : ∀ j ∈ S.set, f j x = 0) : g x = 0 :=
  let ⟨_,_,u,v⟩ := h
  (v hx).trans (u.vanish hx e zero_mem_delta)

end

/-! ## Constants, powers, monotonicity -/

section
variable [AddCommGroup A] [Module K A]

theorem Extends.of_fringe (h : Fringe (disk.prod P) p (Function.uncurry F)) :
    Extends S P m (fun j x => S.a j ^ m • F (S.t j) x) p F :=
  ⟨h, fun _ _ _ => rfl⟩

theorem Shows.of_fringe (h : Fringe (disk.prod P) p (Function.uncurry F)) :
    Shows S P 0 (fun j x => F (S.t j) x) (F 0) :=
  (Extends.of_fringe h).shows.congr_left (fun _ _ _ _ => by rw [zpow_zero, one_smul])

theorem Shows.fixed (h : Fringe P p g) :
    Shows S P 0 (fun _ x => g x) g :=
  of_fringe (F := fun _ => g) h.right

theorem Order.fixed (h : Fringe P p g) :
    Order S P 0 (fun _ x => g x) :=
  (Shows.fixed h).order

theorem Shows.const [PriceFinite A] (v : A) :
    Shows S P 0 (fun _ _ => v) (fun _ => v) :=
  let ⟨_,h⟩ := exists_price v
  .fixed (.const h)

theorem Order.const [PriceFinite A] (v : A) :
    Order S P 0 (fun _ _ => v) :=
  (Shows.const v).order

theorem Shows.zero [PriceGroup A] :
    Shows S P m (fun _ _ => (0:A)) (fun _ => 0) :=
  ⟨0,fun _ _ => 0,⟨.zero, fun _ _ _ => (smul_zero _).symm⟩, fun _ _ => rfl⟩

theorem Order.zero [PriceGroup A] :
    Order S P m (fun _ _ => (0:A)) :=
  Shows.zero.order

theorem Shows.scale (h : Shows S P m f g) (n : ℤ) :
    Shows S P (n+m) (fun j x => S.a j ^ n • f j x) g := by
  obtain ⟨_,_,u,v⟩ := h
  refine ⟨_,_,⟨u.fringe, fun hj _ hx => ?_⟩, v⟩
  rw [zpow_add₀ (S.ne hj), mul_smul, u.sample hj hx]

theorem Order.scale (h : Order S P m f) (n : ℤ) :
    Order S P (n+m) (fun j x => S.a j ^ n • f j x) :=
  let ⟨_,u⟩ := h
  (u.scale n).order

theorem Shows.monomial (m : ℤ) :
    Shows S P m (fun j _ => S.a j ^ m) (fun _ => 1) := by
  simpa only [smul_eq_mul, mul_one, add_zero] using
    (const (S := S) (P := P) (1:K)).scale m

theorem Order.monomial (m : ℤ) : Order S P m (fun j _ => S.a j ^ m) :=
  (Shows.monomial m).order

theorem Shows.a : Shows S P 1 (fun j _ => S.a j) (fun _ => 1) :=
  (monomial _).congr_left (fun _ _ _ _ => zpow_one _)

theorem Order.a : Order S P 1 (fun j _ => S.a j) := Shows.a.order

variable [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem Order.lower (h : Order S P m f) (hm : n < m) : Shows S P n f (fun _ => 0) := by
  obtain ⟨p,F,u⟩ := h.extend
  obtain ⟨d, hd, hne⟩ : ∃ d : ℕ, m = n + d ∧ d ≠ 0 := ⟨(m-n).toNat, by omega, by omega⟩
  refine ⟨_,fun t x => dilate t ^ d • F t x,
    ⟨(fringe_dilate.pow d).left.smul u.fringe, fun hj _ hx => ?_⟩, fun _ _ => ?_⟩
  · rw [u.sample hj hx, hd, zpow_add₀ (S.ne hj), zpow_natCast, S.dilate_t, mul_smul]
  · simp only [dilate_zero, zero_pow hne, zero_smul]

theorem Order.mono (h : Order S P m f) (hm : n ≤ m) : Order S P n f := by
  rcases hm.eq_or_lt with rfl|e
  · exact h
  · exact (h.lower e).order

theorem Order.fringe_joint (h : Order S P m f) :
    ∃ p, Fringe ((Pad.loose S.set).prod P) p (Function.uncurry f) := by
  obtain ⟨p,F,u⟩ := h.extend
  have ht : (Pad.loose S.set).Map disk S.t := .loose S.t_lift (fun _ => S.mem)
  refine ⟨_, Fringe.congr
    ((Fringe.loose (S.zpow_lift m) (fun _ hj => (S.zpow_price hj m).price)).left.smul
      (u.fringe.comp (.pair (ht.comp .left) .right))) fun _ hx => (u.sample hx.1 hx.2).symm⟩

theorem Order.fringe (h : Order S P m f) {j} (hj : j ∈ S.set) : ∃ p, Fringe P p (f j) :=
  let ⟨_,u⟩ := h.fringe_joint
  ⟨_,u.fixLeft hj⟩

theorem Order.fringe_of_price (h : Order S P m f) {j} (hj : j ∈ S.set)
    (k : ∀ x ∈ P.s, Price p (f j x)) : Fringe P p (f j) :=
  let ⟨_,u⟩ := h.fringe hj
  u.reprice k

end

/-! ## Arithmetic -/

section
variable [AddCommGroup A] [Module K A] [Cart A]
variable [AddCommGroup A₀] [RepsGroup A A₀]

theorem Shows.add (h : Shows S P m f g) (k : Shows S P m f' g') :
    Shows S P m (fun j x => f j x + f' j x) (fun x => g x + g' x) := by
  obtain ⟨p,F,u,v⟩ := h
  obtain ⟨q,G,w,s⟩ := k
  refine ⟨_,fun t x => F t x + G t x, ⟨(u.fringe.mono (min_le_left p q)).add
    (w.fringe.mono (min_le_right p q)), fun hj _ hx => ?_⟩,
    fun _ hx => congrArg₂ _ (v hx) (s hx)⟩
  rw [u.sample hj hx, w.sample hj hx, smul_add]

theorem Order.add (h : Order S P m f) (k : Order S P m f') :
    Order S P m (fun j x => f j x + f' j x) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.add k).order

theorem Shows.neg (h : Shows S P m f g) :
    Shows S P m (fun j x => -f j x) (fun x => -g x) := by
  obtain ⟨p,F,u,v⟩ := h
  refine ⟨_,fun t x => -F t x, ⟨u.fringe.neg, fun hj _ hx => ?_⟩,
    fun _ hx => congrArg Neg.neg (v hx)⟩
  rw [u.sample hj hx, smul_neg]

theorem Order.neg (h : Order S P m f) :
    Order S P m (fun j x => -f j x) :=
  let ⟨_, h⟩ := h
  h.neg.order

theorem Shows.sub (h : Shows S P m f g) (k : Shows S P m f' g') :
    Shows S P m (fun j x => f j x - f' j x) (fun x => g x - g' x) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem Order.sub (h : Order S P m f) (k : Order S P m f') :
    Order S P m (fun j x => f j x - f' j x) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.sub k).order

variable {ι : Type*} {s : Finset ι} {G : K → X → ι → A} {b : X → ι → A}

theorem Shows.sum
    (h : ∀ i ∈ s, Shows S P m (fun j x => G j x i) (fun x => b x i)) :
    Shows S P m (fun j x => ∑ i ∈ s, G j x i) (fun x => ∑ i ∈ s, b x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun i h' => h i (Finset.mem_insert_of_mem h'))

theorem Order.sum
    (h : ∀ i ∈ s, Order S P m (fun j x => G j x i)) :
    Order S P m (fun j x => ∑ i ∈ s, G j x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun i h' => h i (Finset.mem_insert_of_mem h'))

end

section
variable {b : K → X → B} {b' : X → B}

variable [Ring B] [Module K B] [Cart B]
variable [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

section
variable [AddCommGroup A] [Module K A] [Cart A]
variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable [Module B A] [IsScalarTower K B A] [SMulCommClass K B A] [PriceSMul B A]

theorem Shows.smul (h : Shows S P m b b') (k : Shows S P n f g) :
    Shows S P (m+n) (fun j x => b j x • f j x) (fun x => b' x • g x) := by
  obtain ⟨_,F,u,v⟩ := h
  obtain ⟨_,G,w,s⟩ := k
  refine ⟨_,fun t x => F t x • G t x,
    ⟨u.fringe.smul w.fringe, fun hj _ hx => ?_⟩, fun _ hx => congrArg₂ _ (v hx) (s hx)⟩
  rw [u.sample hj hx, w.sample hj hx, zpow_add₀ (S.ne hj), smul_assoc, mul_smul]
  rw [← smul_comm _ (F _ _)]

theorem Order.smul (h : Order S P m b) (k : Order S P n f) :
    Order S P (m+n) (fun j x => b j x • f j x) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.smul k).order

end

variable [IsScalarTower K B B] [SMulCommClass K B B] [PriceMul B]
variable {v : K → X → B} {v' : X → B}

theorem Shows.mul (h : Shows S P m b b') (k : Shows S P n v v') :
    Shows S P (m+n) (fun j x => b j x * v j x) (fun x => b' x * v' x) :=
  h.smul k

theorem Order.mul (h : Order S P m b) (k : Order S P n v) :
    Order S P (m+n) (fun j x => b j x * v j x) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.mul k).order

theorem Shows.pow (h : Shows S P m b b') (d : ℕ) :
    Shows S P (d*m) (fun j x => b j x ^ d) (fun x => b' x ^ d) := by
  induction d with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; exact .const _
  | succ d ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_succ]
    exact ih.mul h

theorem Order.pow (h : Order S P m b) (d : ℕ) :
    Order S P (d*m) (fun j x => b j x ^ d) :=
  let ⟨_, h⟩ := h
  (h.pow d).order

end

/-! ## Components and arrays -/

section
variable [SMul K A] [SMul K B]
variable {b : K → X → B} {b' : X → B}
variable {v : K → X → A × B} {w : X → A × B}

theorem Shows.map (h : Shows S P m f g) (L : A → B) (e : ∀ c : K, ∀ a, L (c • a) = c • L a)
    (k : ∀ {p v}, Fringe (disk.prod P) p v → Fringe (disk.prod P) p (fun x => L (v x))) :
    Shows S P m (fun j x => L (f j x)) (fun x => L (g x)) := by
  obtain ⟨_,F,u,v⟩ := h
  refine ⟨_,fun t x => L (F t x), ⟨k u.fringe, fun hj _ hx => ?_⟩,
    fun _ hx => congrArg L (v hx)⟩
  rw [u.sample hj hx, e]

theorem Order.map (h : Order S P m f) (L : A → B) (e : ∀ c : K, ∀ a, L (c • a) = c • L a)
    (k : ∀ {p v}, Fringe (disk.prod P) p v → Fringe (disk.prod P) p (fun x => L (v x))) :
    Order S P m (fun j x => L (f j x)) :=
  let ⟨_, h⟩ := h
  (h.map L e k).order

theorem Shows.fst (h : Shows S P m v w) :
    Shows S P m (fun j x => (v j x).1) (fun x => (w x).1) :=
  h.map Prod.fst (fun _ _ => rfl) (fun h => h.fst)

theorem Order.fst (h : Order S P m v) :
    Order S P m (fun j x => (v j x).1) :=
  let ⟨_, h⟩ := h
  h.fst.order

theorem Shows.snd (h : Shows S P m v w) :
    Shows S P m (fun j x => (v j x).2) (fun x => (w x).2) :=
  h.map Prod.snd (fun _ _ => rfl) (fun h => h.snd)

theorem Order.snd (h : Order S P m v) :
    Order S P m (fun j x => (v j x).2) :=
  let ⟨_, h⟩ := h
  h.snd.order

theorem Shows.pair (h : Shows S P m f g) (k : Shows S P m b b') :
    Shows S P m (fun j x => (f j x, b j x)) (fun x => (g x, b' x)) := by
  obtain ⟨p,F,u,v⟩ := h
  obtain ⟨q,G,w,s⟩ := k
  exact ⟨min p q, fun t x => (F t x, G t x), ⟨(u.fringe.mono (min_le_left ..)).pair
    (w.fringe.mono (min_le_right ..)), fun hj _ hx => Prod.ext (u.sample hj hx) (w.sample hj hx)⟩,
    fun _ hx => Prod.ext (v hx) (s hx)⟩

theorem Order.pair (h : Order S P m f) (k : Order S P m b) :
    Order S P m (fun j x => (f j x, b j x)) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.pair k).order

end

section
variable {ι κ : Type}
variable {D D₀ : ι → Type} [∀ i, Reps (D i) (D₀ i)] [∀ i, Prices (D i)] [∀ i, Arcs (D i)]
  [∀ i, SMul K (D i)] {v : K → X → ∀ i, D i} {w : X → ∀ i, D i}

theorem Shows.apply (h : Shows S P m v w) (i : ι) :
    Shows S P m (fun j x => v j x i) (fun x => w x i) :=
  h.map (· i) (fun _ _ => rfl) (fun h => h.apply i)

theorem Order.apply (h : Order S P m v) (i : ι) :
    Order S P m (fun j x => v j x i) :=
  let ⟨_, h⟩ := h
  (h.apply i).order

theorem Shows.pi [Finite ι] (h : ∀ i, Shows S P m (fun j x => v j x i) (fun x => w x i)) :
    Shows S P m v w := by
  choose p F u s using h
  obtain ⟨q,hq⟩ := (Set.finite_range p).bddBelow
  exact ⟨q, fun t x i => F i t x, ⟨.pi (fun i => (u i).fringe.mono (hq ⟨i,rfl⟩)),
    fun hj _ hx => funext fun i => (u i).sample hj hx⟩, fun _ hx => funext fun i => s i hx⟩

theorem Order.pi [Finite ι] (h : ∀ i, Order S P m (fun j x => v j x i)) :
    Order S P m v := by
  choose g k using h
  exact ⟨fun x i => g i x, .pi k⟩

variable [SMul K A] {a : K → X → Matrix ι κ A} {b : X → Matrix ι κ A}

theorem Shows.entry (h : Shows S P m a b) (i : ι) (k : κ) :
    Shows S P m (fun j x => a j x i k) (fun x => b x i k) :=
  h.map (· i k) (fun _ _ => rfl) (fun h => h.entry i k)

theorem Order.entry (h : Order S P m a) (i : ι) (k : κ) :
    Order S P m (fun j x => a j x i k) :=
  let ⟨_, h⟩ := h
  (h.entry i k).order

theorem Shows.matrix [Finite ι] [Finite κ]
    (h : ∀ i k, Shows S P m (fun j x => a j x i k) (fun x => b x i k)) :
    Shows S P m a b :=
  (pi (v := fun j x i k => a j x i k) (w := fun x i k => b x i k)
    (fun i => pi (h i))).map Matrix.of (fun _ _ => rfl) (fun h =>
      .matrix fun i k => (h.apply i).apply k)

theorem Order.matrix [Finite ι] [Finite κ]
    (h : ∀ i k, Order S P m (fun j x => a j x i k)) :
    Order S P m a := by
  choose g k using h
  exact ⟨fun x => Matrix.of fun i j => g i j x, .matrix k⟩

end

section
variable [AddCommGroup A] [Module K A] [Cart A]
variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem Shows.coord (h : Shows S P m f g) :
    Shows S P m (fun j x => Cart.coord (f j x)) (fun x => Cart.coord (g x)) :=
  h.map _ (map_smul _) (fun h => h.coord)

variable [AddCommGroup B] [Module K B] [Cart B]
variable [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

/-- Applying linear maps: sufficient to control each fixed input.
For multilinear operations one can iterate. -/
theorem Shows.linear_fam (h : Shows S P m f g)
    (L : K → X → A →ₗ[K] B) (L₀ : X → A →ₗ[K] B)
    (k : ∀ a, Shows S P n (fun j x => L j x a) (fun x => L₀ x a)) :
    Shows S P (m+n) (fun j x => L j x (f j x)) (fun x => L₀ x (g x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  have r : Shows S P (m+n)
      (fun j x => ∑ i, Cart.coord (f j x) i • L j x (Cart.unit i))
      (fun x => ∑ i, Cart.coord (g x) i • L₀ x (Cart.unit i)) :=
    .sum fun i _ => (h.coord.apply i).smul (k _)
  simpa only [← map_smul, ← map_sum, Cart.sum_coord] using r

theorem Order.linear_fam (h : Order S P m f)
    (L : K → X → A →ₗ[K] B)
    (k : ∀ a, Order S P n (fun j x => L j x a)) :
    Order S P (m+n) (fun j x => L j x (f j x)) := by
  let := Fintype.ofFinite (Cart.Index A)
  obtain ⟨_,h⟩ := h
  have r : Order S P (m+n) (fun j x => ∑ i, Cart.coord (f j x) i • L j x (Cart.unit i)) :=
    .sum fun i _ => (h.coord.apply i).order.smul (k _)
  simpa only [← map_smul, ← map_sum, Cart.sum_coord] using r

theorem Shows.linear (h : Shows S P m f g) (L : A →ₗ[K] B) :
    Shows S P m (fun j x => L (f j x)) (fun x => L (g x)) := by
  simpa only [add_zero] using h.linear_fam (fun _ _ => L) (fun _ => L) (fun _ => .const _)

theorem Order.linear (h : Order S P m f) (L : A →ₗ[K] B) :
    Order S P m (fun j x => L (f j x)) :=
  let ⟨_, h⟩ := h
  (h.linear L).order

variable {C C₀ : Type} [Reps C C₀] [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable [AddCommGroup C₀] [Module ℝ C₀] [RepsCart C C₀]
variable {v : K → X → B} {w : X → B}

theorem Shows.bilinear (h : Shows S P m f g) (k : Shows S P n v w)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Shows S P (m+n) (fun j x => L (f j x) (v j x)) (fun x => L (g x) (w x)) :=
  h.linear_fam (fun j x => L.flip (v j x)) (fun x => L.flip (w x))
    (fun a => k.linear (L a))

theorem Order.bilinear (h : Order S P m f) (k : Order S P n v)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Order S P (m+n) (fun j x => L (f j x) (v j x)) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.bilinear k L).order

end

section
variable {l : K → X → K} {w : X → K} {v : K → X → KC} {r : X → KC}

theorem Shows.ofK (h : Shows S P m l w) :
    Shows S P m (fun j x => KC.ofK (l j x)) (fun x => KC.ofK (w x)) :=
  h.map _ (fun _ _ => by apply KC.ext <;> simp) (fun h => h.ofK)

theorem Order.ofK (h : Order S P m l) :
    Order S P m (fun j x => KC.ofK (l j x)) :=
  let ⟨_, h⟩ := h
  h.ofK.order

theorem Shows.re (h : Shows S P m v r) :
    Shows S P m (fun j x => (v j x).re) (fun x => (r x).re) :=
  h.map _ (fun _ _ => KC.smul_re ..) (fun h => h.re)

theorem Order.re (h : Order S P m v) :
    Order S P m (fun j x => (v j x).re) :=
  let ⟨_, h⟩ := h
  h.re.order

theorem Shows.im (h : Shows S P m v r) :
    Shows S P m (fun j x => (v j x).im) (fun x => (r x).im) :=
  h.map _ (fun _ _ => KC.smul_im ..) (fun h => h.im)

theorem Order.im (h : Order S P m v) :
    Order S P m (fun j x => (v j x).im) :=
  let ⟨_, h⟩ := h
  h.im.order

end

section
open scoped Matrix

variable {ι κ ν : Type}
variable {u : K → X → Matrix ι κ A} {u' : X → Matrix ι κ A}

theorem Shows.transpose [SMul K A] (h : Shows S P m u u') :
    Shows S P m (fun j x => (u j x)ᵀ) (fun x => (u' x)ᵀ) :=
  h.map _ (fun _ _ => rfl) (fun h => .matrix fun _ _ => h.entry _ _)

theorem Order.transpose [SMul K A] (h : Order S P m u) :
    Order S P m (fun j x => (u j x)ᵀ) :=
  let ⟨_, h⟩ := h
  h.transpose.order

variable [Ring A] [Module K A] [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable [IsScalarTower K A A] [SMulCommClass K A A] [PriceMul A]
variable [Fintype κ] {v : K → X → κ → A} {v' : X → κ → A}
variable {w : K → X → κ → A} {w' : X → κ → A}

theorem Shows.dot (h : Shows S P m v v') (k : Shows S P n w w') :
    Shows S P (m+n) (fun j x => v j x ⬝ᵥ w j x) (fun x => v' x ⬝ᵥ w' x) :=
  .sum fun _ _ => (h.apply _).mul (k.apply _)

theorem Order.dot (h : Order S P m v) (k : Order S P n w) :
    Order S P (m+n) (fun j x => v j x ⬝ᵥ w j x) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.dot k).order

variable [Finite ι]

theorem Shows.mulVec (h : Shows S P m u u') (k : Shows S P n v v') :
    Shows S P (m+n) (fun j x => u j x *ᵥ v j x) (fun x => u' x *ᵥ v' x) :=
  .pi fun _ => .sum fun _ _ => (h.entry _ _).mul (k.apply _)

theorem Order.mulVec (h : Order S P m u) (k : Order S P n v) :
    Order S P (m+n) (fun j x => u j x *ᵥ v j x) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.mulVec k).order

variable [Finite ν] {y : K → X → Matrix κ ν A} {y' : X → Matrix κ ν A}

theorem Shows.matMul (h : Shows S P m u u') (k : Shows S P n y y') :
    Shows S P (m+n) (fun j x => u j x * y j x) (fun x => u' x * y' x) :=
  .matrix fun _ _ => .sum fun _ _ => (h.entry _ _).mul (k.entry _ _)

theorem Order.matMul (h : Order S P m u) (k : Order S P n y) :
    Order S P (m+n) (fun j x => u j x * y j x) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.matMul k).order

end

/-! ## Support and gluing -/

section
variable [ArcTheory] [Catalyst.Theory]
variable [AddCommGroup A] [Module K A] [Cart A]
variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

theorem Extends.hem (h : Extends S P m f p F) {T : Set X}
    (e : ∀ j ∈ S.set, ∀ x ∈ P.s, x ∉ T → f j x = 0) :
    Hem (disk.prod P) (Prod.snd ⁻¹' T) p (Function.uncurry F) :=
  ⟨h.fringe, fun hx hn => h.vanish hx.2 (fun j hj => e j hj _ hx.2 hn) hx.1⟩

theorem Order.glue₂ {T U : Set X}
    (d : DetectOn P.s (fun x => x ∈ T)) (e : DetectOn P.s (fun x => x ∈ U))
    (c : ∀ ⦃g⦄, P.Path g → Set.MapsTo g delta T ∨ Set.MapsTo g delta U)
    (h : Order S (P.cut T) m f) (k : Order S (P.cut U) m f) :
    Order S P m f := by
  classical
  obtain ⟨p,F,u⟩ := h.extend
  obtain ⟨q,G,v⟩ := k.extend
  let H t x := if x ∈ T then F t x else G t x
  refine Extends.order (p := min p q) (F := H) ⟨?_,?_⟩
  · let Q := disk.prod P
    have s : Q.Map P _ := Pad.Map.right
    refine Fringe.glue₂ (S := Prod.snd ⁻¹' T) (T := Prod.snd ⁻¹' U)
      (d.comp s.lift s.maps) (e.comp s.lift s.maps) (fun _ hg => c hg.snd) ?_ ?_
    · refine ((u.fringe.mono (min_le_left _ _)).restrict ?_).congr ?_
      · exact fun _ hg => hg.uncut.fst.pair (hg.uncut.snd.cut (fun _ ht => (hg.maps ht).2))
      · exact fun _ hx => (ite_eq_left hx.2).symm
    · refine ((v.fringe.mono (min_le_right _ _)).restrict ?_).congr ?_
      · exact fun _ hg => hg.uncut.fst.pair (hg.uncut.snd.cut (fun _ ht => (hg.maps ht).2))
      rintro ⟨t,x⟩ ⟨⟨ht,hx⟩,hx'⟩
      change G t x = H t x
      unfold H
      split
      · exact v.eq_of u ⟨hx,hx'⟩ ⟨hx,‹_›⟩ (fun _ _ => rfl) ht
      · rfl
  · intro j hj x hx
    unfold H
    split
    · exact u.sample hj ⟨hx,‹_›⟩
    · rcases c (.const hx) with k|k
      · exact (‹¬_› (k zero_mem_delta)).elim
      · exact v.sample hj ⟨hx,k zero_mem_delta⟩

end

end Cubic.Laurent
end

/-!
# Taking limits at prescribed order

Raising order on the basis of pointwise cancellations, differentiating,
and pasting.
-/

section
namespace Cubic.Laurent

open ZoomCalc

variable [Zoom]

open Set

variable {S : Samples} {m n : ℤ}
variable {X X₀ : Type} [Reps X X₀] {P : Pad X}

variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

variable {f f' : K → X → A} {g g' : X → A}

/-! ## Pointwise limits -/

section
omit [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀] [Cart A]

/-- Order for a sampled family of values (no spatial variables). -/
abbrev PointOrder (S : Samples) (m : ℤ) (v : K → A) :=
  Order S (.loose (univ : Set Unit)) m (fun j _ => v j)

abbrev PointShows (S : Samples) (m : ℤ) (v : K → A) (w : A) :=
  Shows S (.loose (univ : Set Unit)) m (fun j _ => v j) (fun _ => w)

theorem Shows.point (h : Shows S P m f g) {x} (hx : x ∈ P.s) :
    PointShows S m (fun j => f j x) (g x) :=
  h.comp (.const hx)

theorem Order.point (h : Order S P m f) {x} (hx : x ∈ P.s) :
    PointOrder S m (fun j => f j x) :=
  h.comp (.const hx)

end

/-! ## Raising the order -/

variable [ArcTheory]

theorem Shows.raise_zero (h : Shows S P m f (fun _ => 0)) : Order S P (m+1) f := by
  obtain ⟨p,F,u,v⟩ := h
  have shifted : Fringe (disk.prod P) p (fun a => shiftZ (fun t => F t a.2) a.1) :=
    .of_delta (fun _ => .shift (fun _ => u.fix) (fun _ => u.arc)) (fun _ hx => (u.arc hx).shift)
  let G t x := mon (-(3/10)) • shiftZ (fun a => F a x) t
  refine Extends.order (F := G)
    ⟨(Fringe.const (Price.mon _)).smul shifted, fun hj _ hx => ?_⟩
  unfold G
  rw [u.sample hj hx, zpow_add₀ (S.ne hj), zpow_one, mul_smul]
  have r : ∀ j, S.a j * mon (-(3/10)) = S.t j := by
    intro j
    rw [← S.dilate_t, dilate, mon_neg, mul_inv_cancel_right₀ (ExactPrice.mon _).ne_zero]
  rw [smul_smul (S.a _), r, smul_shiftZ, ← v hx, sub_zero]

theorem Shows.raise (h : Shows S P m f g) (e : ∀ x ∈ P.s, g x = 0) :
    Order S P (m+1) f :=
  (h.congr_right e).raise_zero

section
variable [Catalyst.Theory]

theorem Order.raise (h : Order S P m f)
    (e : ∀ x ∈ P.s, peek S m (fun j => f j x) = 0) :
    Order S P (m+1) f :=
  h.shows.raise e

omit [Catalyst.Theory] in
/-- Eliminate poles or lower powers, one coefficient at a time. -/
theorem Order.raise_to (h : Order S P m f)
    (e : ∀ i, m ≤ i → i < n → ∀ g, Shows S P i f g → ∀ x ∈ P.s, g x = 0) :
    Order S P n f := by
  rcases le_total n m with l|l
  · exact h.mono l
  induction n, l using Int.leInduction with
  | base => exact h
  | succ n hn ih =>
    obtain ⟨g,u⟩ := ih fun i mi lt => e i mi (by omega)
    exact u.raise (e n hn (by omega) g u)

/-- If a sampled family has finite order, and pointwise has order ≥ n,
it has order ≥ n jointly too (same domain and regularity). -/
theorem Order.of_point (h : Order S P m f)
    (e : ∀ x ∈ P.s, PointOrder S n (fun j => f j x)) :
    Order S P n f :=
  h.raise_to fun _ _ lt _ k x hx =>
    (k.point hx).unique ((e x hx).lower lt) (mem_univ ())

theorem Order.shows_of_point (h : Order S P m f)
    (e : ∀ x ∈ P.s, PointShows S n (fun j => f j x) (g x)) :
    Shows S P n f g :=
  (h.of_point (fun x hx => (e x hx).order)).shows.congr_right fun x hx =>
    (e x hx).peek_eq (mem_univ ())

omit [Catalyst.Theory] in
theorem Shows.same_iff (h : Shows S P m f g) :
    Shows S P m f' g ↔ Order S P (m+1) (fun j x => f j x - f' j x) := by
  constructor
  · exact fun k => (h.sub k).raise (fun _ _ => sub_self _)
  · intro k
    simpa using h.sub (k.lower (by omega))

end

/-! ## Differentiation -/

section
variable [Prices X] [Arcs X] [AddCommGroup X]
variable {M : Mesh X}

omit [ArcTheory] in
theorem Order.holAt (h : Order S M.pad m f) (c : M.Cozy)
    {j} (hj : j ∈ S.set) {x} (hx : x ∈ M.s) : HolAt (f j) x :=
  let ⟨_,u⟩ := h.fringe hj
  u.holAt c hx

omit [ArcTheory] [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀] in
theorem Shows.holAt (h : Shows S M.pad m f g) (c : M.Cozy)
    {x} (hx : x ∈ M.s) : HolAt g x :=
  let ⟨_,u⟩ := h.fringe
  u.holAt c hx

variable [Module K X] [Cart X] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]

section
variable {I I₀ : Type} [Reps I I₀] {Q : Pad I}
variable {u : K → I × X → A} {u' : I × X → A} {v : K → I × X → X} {v' : I × X → X}

theorem Shows.diff_right_var (h : Shows S (Q.prod M.pad) m u u')
    (k : Shows S (Q.prod M.pad) n v v') (c : M.Cozy) :
    Shows S (Q.prod M.pad) (m+n)
      (fun j x => difZ (fun y => u j (x.1, y)) x.2 (v j x))
      (fun x => difZ (fun y => u' (x.1, y)) x.2 (v' x)) := by
  obtain ⟨_,U,hu,eu⟩ := h
  obtain ⟨_,V,hv,ev⟩ := k
  have r : ((disk.prod Q).prod M.pad).Map (disk.prod (Q.prod M.pad)) _ :=
    .pair (.fst .left) (.pair (.snd .left) .right)
  refine ⟨_,fun t x => difZ (fun y => U t (x.1,y)) x.2 (V t x),
    ⟨((hu.fringe.comp r).diff_right_var c (hv.fringe.comp r)).comp
      (.pair (.pair .left (.fst .right)) (.snd .right)), ?_⟩, ?_⟩
  · intro j hj x hx
    have ha := ((hu.fix (S.mem hj)).fixLeft hx.1).holAt c hx.2
    rw [hv.sample hj hx, zpow_add₀ (S.ne hj), mul_smul, ← ha.difZ_dir_smul,
      ← ha.difZ_const_smul]
    exact difZ_congr (Filter.eventually_of_mem (c.nhds hx.2) fun y hy =>
      hu.sample hj (x := (x.1,y)) ⟨hx.1,c.sub hx.2 hy⟩) _
  · intro x hx
    dsimp only
    rw [ev hx]
    exact difZ_congr (Filter.eventually_of_mem (c.nhds hx.2) fun y hy =>
      @eu (x.1,y) ⟨hx.1,c.sub hx.2 hy⟩) _

theorem Order.diff_right_var (h : Order S (Q.prod M.pad) m u)
    (k : Order S (Q.prod M.pad) n v) (c : M.Cozy) :
    Order S (Q.prod M.pad) (m+n)
      (fun j x => difZ (fun y => u j (x.1, y)) x.2 (v j x)) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.diff_right_var k c).order

theorem Shows.diff_right (h : Shows S (Q.prod M.pad) m u u') (c : M.Cozy) (a : X) :
    Shows S (Q.prod M.pad) m
      (fun j x => difZ (fun y => u j (x.1, y)) x.2 a)
      (fun x => difZ (fun y => u' (x.1, y)) x.2 a) := by
  simpa only [add_zero] using h.diff_right_var (.const a) c

theorem Order.diff_right (h : Order S (Q.prod M.pad) m u) (c : M.Cozy) (a : X) :
    Order S (Q.prod M.pad) m
      (fun j x => difZ (fun y => u j (x.1, y)) x.2 a) :=
  let ⟨_, h⟩ := h
  (h.diff_right c a).order

end

variable {v : K → X → X} {v' : X → X}

theorem Shows.diff_var (h : Shows S M.pad m f g) (k : Shows S M.pad n v v')
    (c : M.Cozy) :
    Shows S M.pad (m+n) (fun j x => difZ (f j) x (v j x)) (fun x => difZ g x (v' x)) :=
  ((h.comp .right).diff_right_var (k.comp .right) c).comp (.pair .id .id)

theorem Order.diff_var (h : Order S M.pad m f) (k : Order S M.pad n v)
    (c : M.Cozy) :
    Order S M.pad (m+n) (fun j x => difZ (f j) x (v j x)) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.diff_var k c).order

theorem Shows.diff (h : Shows S M.pad m f g) (c : M.Cozy) (a : X) :
    Shows S M.pad m (fun j x => difZ (f j) x a) (fun x => difZ g x a) := by
  simpa only [add_zero] using h.diff_var (.const a) c

theorem Order.diff (h : Order S M.pad m f) (c : M.Cozy) (a : X) :
    Order S M.pad m (fun j x => difZ (f j) x a) :=
  let ⟨_, h⟩ := h
  (h.diff c a).order

end

/-! ## Complexification -/

section
omit [ArcTheory]

variable {Z Z₀ : Type} [Reps Z Z₀] [Prices Z] [Arcs Z] [AddCommGroup Z] [Module K Z]
  [Cart Z] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
variable [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A]
variable {z : K → X → Z} {w : X → Z}

theorem Shows.via_re (h : Shows S P m z w) :
    Shows S P m (fun j x => Tint.re (z j x)) (fun x => Tint.re (w x)) :=
  (h.linear (Tint.axes K Z).toLinearMap).fst

theorem Order.via_re (h : Order S P m z) :
    Order S P m (fun j x => Tint.re (z j x)) :=
  let ⟨_, h⟩ := h
  h.via_re.order

theorem Shows.via_im (h : Shows S P m z w) :
    Shows S P m (fun j x => Tint.im (z j x)) (fun x => Tint.im (w x)) :=
  (h.linear (Tint.axes K Z).toLinearMap).snd

theorem Order.via_im (h : Order S P m z) :
    Order S P m (fun j x => Tint.im (z j x)) :=
  let ⟨_, h⟩ := h
  h.via_im.order

theorem Shows.via_pack (h : Shows S P m f g) (k : Shows S P m f' g') :
    Shows S P m (fun j x => (Tint.pack (f j x) (f' j x) : Z))
      (fun x => Tint.pack (g x) (g' x)) :=
  (h.pair k).linear (Tint.axes K Z).symm.toLinearMap

theorem Order.via_pack (h : Order S P m f) (k : Order S P m f') :
    Order S P m (fun j x => (Tint.pack (f j x) (f' j x) : Z)) :=
  let ⟨_, h⟩ := h
  let ⟨_, k⟩ := k
  (h.via_pack k).order

theorem Shows.wash [Hue A Z] (h : Shows S P m f g) :
    Shows S P m (fun j x => Tint.wash (f j x)) (fun x => Tint.wash (g x)) :=
  h.via_pack .zero

theorem Order.wash [Hue A Z] (h : Order S P m f) :
    Order S P m (fun j x => Tint.wash (f j x)) :=
  let ⟨_, h⟩ := h
  h.wash.order

include A₀
theorem Shows.bar (h : Shows S P m z w) :
    Shows S P m (fun j x => Tint.bar (z j x)) (fun x => Tint.bar (w x)) :=
  h.via_re.via_pack h.via_im.neg

theorem Order.bar (h : Order S P m z) :
    Order S P m (fun j x => Tint.bar (z j x)) :=
  let ⟨_, h⟩ := h
  h.bar.order

end

/-! ## Pasting with cutoffs -/

section
omit [ArcTheory]
variable {χ : X → K} {p : ℝ} {T : Set X}

/-- If χ is regular and supported in a stable subregion, to show order for
χ • f one only has to control f on that subregion. -/
theorem Shows.paste (h : Shows S (P.cut T) m f g) (k : Hem P T p χ) (s : P.Still T) :
    Shows S P m (fun j x => χ x • f j x) (fun x => χ x • g x) := by
  obtain ⟨_,F,u,v⟩ := h
  refine ⟨_,fun t x => χ x • F t x, ⟨((k.comp .right).smul_cut (u.fringe.restrict ?_)
    (s.preimage .right)).toFringe, ?_⟩, ?_⟩
  · exact fun _ hg => hg.uncut.fst.pair (hg.uncut.snd.cut fun _ ht => (hg.maps ht).2)
  · intro j hj x hx
    by_cases ht : x ∈ T
    · rw [u.sample hj ⟨hx,ht⟩, smul_comm]
    · rw [k.vanish hx ht, zero_smul, zero_smul, smul_zero]
  · intro x hx
    dsimp only
    by_cases ht : x ∈ T
    · rw [v ⟨hx,ht⟩]
    · rw [k.vanish hx ht, zero_smul, zero_smul]

theorem Order.paste (h : Order S (P.cut T) m f) (k : Hem P T p χ) (s : P.Still T) :
    Order S P m (fun j x => χ x • f j x) :=
  let ⟨_, h⟩ := h
  (h.paste k s).order

end

end Cubic.Laurent
end

/-!
# Analytic control of complexified variations

On a disc about a varying background, fringe control of a nonlinearity
implies the corresponding control of its variations, with price cost given
by the width of the disc.
-/

open ZoomCalc

variable [Zoom]

variable {X X₀ : Type} [Reps X X₀] {P : Pad X}
variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable {B B₀ : Type} [Reps B B₀] [Prices B] [Arcs B] [AddCommGroup B] [Module K B]
  [Cart B] [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]
variable {Z Z₀ : Type} [Reps Z Z₀] [Prices Z] [Arcs Z] [AddCommGroup Z] [Module K Z]
  [Cart Z] [AddCommGroup Z₀] [Module ℝ Z₀] [RepsCart Z Z₀]
variable {W W₀ : Type} [Reps W W₀] [Prices W] [Arcs W] [AddCommGroup W] [Module K W]
  [Cart W] [AddCommGroup W₀] [Module ℝ W₀] [RepsCart W W₀]

variable [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A] [Tint.Priced Z A]
variable [Tint W B] [Tint.Plus W B] [Tint.Via K W B] [Tint.Priced W B]

/-! ## Complexification -/

namespace Fringe

variable {f : X → Z} {g g' : X → A} {p : ℝ}

theorem via_axes (h : Fringe P p f) :
    Fringe P p (fun x => (Tint.re (f x), Tint.im (f x))) :=
  h.linearMap (Tint.axes K Z).toLinearMap fun _ => Tint.price_iff.mp

theorem via_re (h : Fringe P p f) : Fringe P p (fun x => Tint.re (f x)) :=
  h.via_axes.fst

theorem via_im (h : Fringe P p f) : Fringe P p (fun x => Tint.im (f x)) :=
  h.via_axes.snd

theorem via_pack (h : Fringe P p g) (k : Fringe P p g') :
    Fringe P p (fun x => (Tint.pack (g x) (g' x) : Z)) := by
  refine (h.pair k).linearMap (Tint.axes K Z).symm.toLinearMap ?_
  intro x hx
  change Price p (Tint.pack x.1 x.2 : Z)
  rw [Tint.price_iff (A := A), Tint.re_pack, Tint.im_pack]
  exact hx

include A₀ in
theorem via_bar (h : Fringe P p f) : Fringe P p (fun x => Tint.bar (f x)) :=
  h.via_re.via_pack h.via_im.neg

theorem via_wash [Hue A Z] (h : Fringe P p g) : Fringe P p (fun x => Tint.wash (g x)) :=
  h.via_pack .zero

end Fringe

/-! ## Taking derivatives in a tube -/

variable [ArcTheory] {f : X → A → B} {y : X → A} {p r q₁ q₂ q₃ : ℝ}

theorem Fringe.diff_in_tube {u : X → A}
    (h : Fringe (P.prod (.whole (disc r 0))) p (fun a => f a.1 (y a.1 + a.2)))
    (hu : Fringe P q₁ u) :
    Fringe (P.prod (.whole (disc r 0))) (p - r + q₁)
      (fun a => difZ (f a.1) (y a.1 + a.2) (u a.1)) := by
  let M := Mesh.disc r (disc r (0 : A))
  have hc : M.Cozy := Mesh.cozy_disc fun _ hx => (disc_eq hx).subset
  have lo : M.pad ≤ .whole (disc r 0) := fun _ k => ⟨k.plot.1, k.maps⟩
  have hi : Pad.whole (disc r 0) ≤ M.pad := by
    intro g k
    refine ⟨⟨k.plot, fun _ ht => ?_⟩, k.maps⟩
    exact (disc_eq k.zero).symm.subset (k.maps ht)
  have der := (h.restrict (Pad.prod_mono le_rfl lo)).diff_right_var hc hu.left
  rw [show p - r + q₁ = p + q₁ - r by ring]
  refine (der.restrict (Pad.prod_mono le_rfl hi)).congr fun _ _ => ?_
  exact difZ_congr_line (Filter.Eventually.of_forall fun _ => congrArg _ (add_assoc ..).symm)

theorem Fringe.diff_tube_center {u : X → A}
    (h : Fringe (P.prod (.whole (disc r 0))) p (fun a => f a.1 (y a.1 + a.2)))
    (hu : Fringe P q₁ u) :
    Fringe P (p - r + q₁) (fun x => difZ (f x) (y x) (u x)) := by
  have h0 : (0 : A) ∈ disc r 0 := mem_disc.mpr (by rw [sub_self]; exact .zero)
  simpa only [add_zero] using (h.diff_in_tube hu).fixRight h0

theorem Fringe.diff2_tube_center {u v : X → A}
    (h : Fringe (P.prod (.whole (disc r 0))) p (fun a => f a.1 (y a.1 + a.2)))
    (hu : Fringe P q₁ u) (hv : Fringe P q₂ v) :
    Fringe P (p - 2*r + (q₁+q₂))
      (fun x => difZ (fun z => difZ (f x) z (v x)) (y x) (u x)) := by
  rw [show p - 2*r + (q₁+q₂) = p - r + q₂ - r + q₁ by ring]
  exact (h.diff_in_tube hv).diff_tube_center hu

theorem Fringe.diff3_tube_center {u v w : X → A}
    (h : Fringe (P.prod (.whole (disc r 0))) p (fun a => f a.1 (y a.1 + a.2)))
    (hu : Fringe P q₁ u) (hv : Fringe P q₂ v) (hw : Fringe P q₃ w) :
    Fringe P (p - 3*r + (q₁+q₂+q₃))
      (fun x => difZ (fun z => difZ (fun t => difZ (f x) t (w x)) z (v x)) (y x) (u x)) := by
  rw [show p - 3*r + (q₁+q₂+q₃) = p - r + q₃ - 2*r + (q₁+q₂) by ring]
  exact (h.diff_in_tube hw).diff2_tube_center hu hv

variable [Hue A Z] [Hue B W] {u v w : X → Z}

theorem Fringe.var1
    (h : Fringe (P.prod (.whole (disc r 0))) p (fun a => f a.1 (y a.1 + a.2)))
    (hu : Fringe P q₁ u) :
    Fringe P (p - r + q₁) (fun x => var1 (f x) (y x) (u x)) :=
  (h.diff_tube_center hu.via_re).via_pack (h.diff_tube_center hu.via_im)

theorem Fringe.var2
    (h : Fringe (P.prod (.whole (disc r 0))) p (fun a => f a.1 (y a.1 + a.2)))
    (hu : Fringe P q₁ u) (hv : Fringe P q₂ v) :
    Fringe P (p - 2*r + (q₁+q₂)) (fun x => var2 (f x) (y x) (u x) (v x)) := by
  unfold G.var2 tint2
  refine .via_pack (.sub ?_ ?_) (.add ?_ ?_)
  · exact h.diff2_tube_center hu.via_re hv.via_re
  · exact h.diff2_tube_center hu.via_im hv.via_im
  · exact h.diff2_tube_center hu.via_im hv.via_re
  · exact h.diff2_tube_center hu.via_re hv.via_im

theorem Fringe.var3
    (h : Fringe (P.prod (.whole (disc r 0))) p (fun a => f a.1 (y a.1 + a.2)))
    (hu : Fringe P q₁ u) (hv : Fringe P q₂ v) (hw : Fringe P q₃ w) :
    Fringe P (p - 3*r + (q₁+q₂+q₃)) (fun x => var3 (f x) (y x) (u x) (v x) (w x)) := by
  unfold G.var3 tint3
  refine .via_pack (.sub (.sub (.sub ?_ ?_) ?_) ?_) (.sub (.add (.add ?_ ?_) ?_) ?_)
  · exact h.diff3_tube_center hu.via_re hv.via_re hw.via_re
  · exact h.diff3_tube_center hu.via_im hv.via_im hw.via_re
  · exact h.diff3_tube_center hu.via_im hv.via_re hw.via_im
  · exact h.diff3_tube_center hu.via_re hv.via_im hw.via_im
  · exact h.diff3_tube_center hu.via_im hv.via_re hw.via_re
  · exact h.diff3_tube_center hu.via_re hv.via_im hw.via_re
  · exact h.diff3_tube_center hu.via_re hv.via_re hw.via_im
  · exact h.diff3_tube_center hu.via_im hv.via_im hw.via_im

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
