module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Channel theory

For the reflecting proof. Closure of the radial localization condition
`Color`. See ADS qecho, qpre (column frequency rule).

* Domains of localization; regularity widths.
* Allowed sites; holomorphy.
* Algebra; quiet fields; limits.
* Calculus; radial primitive even through all middle boxes.
* Regularity through halos.

Use `[Channel.Theory]` for the entire API here. Subclasses in `API`
are implementation details. Proofs separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Echo

open Echo.Rays (Dir Vec)

variable [Request] [Design] [Block] [Loom]

/-- Usable plan at width exponent `r`. -/
structure Wide (P : Plan) (r : ℝ) : Prop extends Good P where
  width : ∃ k, P.Valid k ∧ 2 * k ≤ r

theorem Broad.wide {P R r} (h : Broad P R r) : Wide P r :=
  ⟨h.toGood, h.width⟩

theorem Wide.mono {P r r'} (h : Wide P r) (hl : r ≤ r') : Wide P r' :=
  let ⟨k,hk,hr⟩ := h.width
  ⟨h.toGood, k,hk,hr.trans hl⟩

theorem Good.wide {P k r} (h : Good P) (v : P.Valid k) (hl : 2*k ≤ r) : Wide P r :=
  ⟨h,k,v,hl⟩

/-- A reach crossing the whole middle, for radial primitives. -/
structure Bridge (P : Plan) (R : Reach) : Prop extends Ready P R where
  connected : R.dom.OrdConnected
  left : ∃ x ∈ R.dom, Center P x
  right : ∃ x ∈ R.dom, Edge P x

/-- A radial disk about `x`, allowing zero radius. -/
def window (x radius : K) : Set K := (fun t => x + radius * t) '' delta

open Classical in
/-- Width for quiet fields. In middle patches this steps the varying
null coordinate across one box. -/
def band (P : Plan) (σ : Dir) (R : Reach) (x : K) : K :=
  if x ∈ middle P then stride P σ x else R.rad x

/-- Bound with valuation `p`, uniformly through a domain. -/
def Cost {A : Type} [Prices A] (p : ℝ) (s : Set K) (f : Channel.Field A) :=
  ∀ θ, ∀ x ∈ s, ∀ n, Price p (f θ x n)

def Bounded {A : Type} [Prices A] (s : Set K) (f : Channel.Field A) :=
  ∃ p, Cost p s f

theorem Cost.bounded {A : Type} [Prices A] {p s} {f : Channel.Field A} (h : Cost p s f) :
    Bounded s f := ⟨_, h⟩

/-- A smaller Reach. -/
structure Subreach (P : Plan) (R' R : Reach) : Prop where
  sub : R'.dom ⊆ R.dom
  rad (x) (hx : x ∈ R'.dom) (hm : x ∉ middle P) :
    ∃ a, Price 0 a ∧ R'.rad x = R.rad x * a

section

variable {A : Type} [Sub A] [Prices A] [SMul K A]

open Classical

/-- Divide by `x − a`, assigning radial derivative at `a`. -/
def peel (a : K) (f : Channel.Field A) : Channel.Field A :=
  fun θ x n => if x = a then difZ (fun y => f θ y n) x 1 else (x - a)⁻¹ • f θ x n

/-- Divide by `sin x`. -/
def peelSin (f : Channel.Field A) : Channel.Field A :=
  fun θ x n => if x = 0 then difZ (fun y => f θ y n) x 1 else (K.sin x)⁻¹ • f θ x n

/-- Divide by `cos x`. -/
def peelCos [Neg A] (f : Channel.Field A) : Channel.Field A :=
  fun θ x n =>
    if x = K.pi / 2 then -difZ (fun y => f θ y n) x 1 else (K.cos x)⁻¹ • f θ x n

end

/-- Radial primitive. -/
def prim {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (a : K) (f : Channel.Field A) : Channel.Field A :=
  fun θ x n => ∫ᶻ y in a..x, f θ y n

section
omit [Loom]
variable {x y w a : K} {p : ℝ}

theorem self_mem_window (x w : K) : x ∈ window x w :=
  ⟨0,zero_mem_delta,by simp only [mul_zero, add_zero]⟩

theorem mem_window (hw : w ≠ 0) :
    y ∈ window x w ↔ High 0 ((y - x) / w) := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    simpa only [add_sub_cancel_left,mul_div_cancel_left₀ _ hw] using mem_delta.mp ht
  · exact fun h => ⟨(y-x)/w, mem_delta.mpr h, by
      simp only [mul_div_cancel₀ _ hw, add_sub_cancel]⟩

theorem window_mul_sub (ha : Price 0 a) : window x (w*a) ⊆ window x w := by
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨a*t, mem_delta.mpr (by simpa only [add_zero] using ha.mul_high (mem_delta.mp ht)),
    by simp only [mul_assoc]⟩

theorem window_sub_disc (hw : Price p w) : window x w ⊆ disc p x := by
  rintro _ ⟨t,ht,rfl⟩
  simpa only [mem_disc,add_sub_cancel_left,add_zero] using hw.mul_high (mem_delta.mp ht)

theorem disc_sub_window (hw : Low p w) : disc p x ⊆ window x w :=
  fun _ hy => (mem_window hw.ne_zero).mpr (by simpa only [sub_self] using (mem_disc.mp hy).div hw)

end

section

variable {P : Plan} {R : Reach} {r r' : ℝ} {x : K}

theorem Center.not_middle (h : Center P x) : x ∉ middle P := fun hm => hm.2.1 h
theorem Edge.not_middle (h : Edge P x) : x ∉ middle P := fun hm => hm.2.2 h

theorem center_zero (P : Plan) : Center P 0 := by
  unfold Center; rw [zero_div]; exact .zero
theorem edge_wall (P : Plan) : Edge P (K.pi / 2) := by
  unfold Edge; rw [sub_self, zero_div]; exact .zero

theorem Good.ready_bare (h : Good P) : Ready P (bare P) :=
  ⟨h,.rfl,fun _ hx hm => False.elim (hm hx),fun _ hx hm => False.elim (hm hx)⟩

theorem Wide.broad_bare (h : Wide P r) : Broad P (bare P) r :=
  ⟨h.toGood.ready_bare,h.width,fun _ hx hm => False.elim (hm hx)⟩

theorem Broad.low_radius (h : Broad P R r) (hx : x ∈ R.dom) (hm : x ∉ middle P) :
    Low r (R.rad x) := by
  intro h'
  have ⟨hne,hp⟩ := h.radius x hx hm
  have bad := h'.mul_price hp
  rw [add_neg_cancel, mul_inv_cancel₀ hne] at bad
  exact ExactPrice.one.low bad

theorem Broad.mono (h : Broad P R r) (hl : r ≤ r') : Broad P R r' :=
  ⟨h.toReady,(h.wide.mono hl).width,fun _ hx hm =>
    let l := (h.low_radius hx hm).mono hl
    ⟨l.ne_zero,l.inv⟩⟩

theorem Ready.window_radius (h : Ready P R) (hx : x ∈ R.dom) (hm : x ∉ middle P) :
    window x (R.rad x) ⊆ R.dom \ middle P := by
  rintro _ ⟨t,ht,rfl⟩
  exact h.stay _ hx hm _ ht

theorem Broad.of_low (hr : Ready P R) (hw : Wide P r)
    (h : ∀ x ∈ R.dom, x ∉ middle P → Low r (R.rad x)) : Broad P R r :=
  ⟨hr,hw.width,fun x hx hm => ⟨(h x hx hm).ne_zero,(h x hx hm).inv⟩⟩

theorem band_middle (σ : Dir) (R : Reach) (hm : x ∈ middle P) :
    band P σ R x = stride P σ x := ite_eq_left hm

theorem band_end (σ : Dir) (R : Reach) (hm : x ∉ middle P) :
    band P σ R x = R.rad x := ite_eq_right hm

theorem sub_halo : Set.Icc 0 (K.pi / 2) ⊆ (halo P r).dom := subset_kThick

theorem zero_halo : 0 ∈ (halo P r).dom :=
  sub_halo ⟨le_rfl,div_nonneg K.pi_pos.le zero_le_two⟩

theorem wall_halo : K.pi / 2 ∈ (halo P r).dom :=
  sub_halo ⟨div_nonneg K.pi_pos.le zero_le_two,le_rfl⟩

theorem Center.halo_rad (h : Center P x) (r : ℝ) :
    (halo P r).rad x = mon r + mon P.p * |x| := by
  simp only [halo, ite_eq_left h]

theorem subreach_segment {a b} (h : Set.Icc a b ⊆ R.dom) :
    Subreach P (segment a b) R :=
  ⟨h,fun _ _ _ => ⟨0,.zero,(mul_zero _).symm⟩⟩

end

namespace API

/-! ## Geometry -/

class Domains : Prop where
  -- Good
  pos {P} (h : Good P) : 0 < P.p
  ord_middle {P} (h : Good P) : (middle P).OrdConnected
  one_middle {P} (h : Good P) : 1 ∈ middle P
  center_lt {P} (h : Good P) {x y} : Center P x → y ∈ middle P → x < y
  lt_edge {P} (h : Good P) {x y} : x ∈ middle P → Edge P y → x < y
  not_center {P} (h : Good P) {x} : Edge P x → ¬ Center P x
  center_high {P} (h : Good P) {x} : Center P x → High 0 x
  edge_high {P} (h : Good P) {x} : Edge P x → High 0 (K.pi / 2 - x)
  segment_bridge {P} (h : Good P) {a b} :
    Center P a → Edge P b → Bridge P (segment a b)
  -- Wide
  p_lt {P r} (h : Wide P r) : 2 * P.p < r
  center_of_price {P r} (h : Wide P r) {x} : Price r x → Center P x
  edge_of_price {P r} (h : Wide P r) {x} : Price r (K.pi / 2 - x) → Edge P x
  -- Ready
  price {P R} (h : Ready P R) {x} : x ∈ R.dom → Price 0 x
  rad_price {P R} (h : Ready P R) {x} :
    x ∈ R.dom → x ∉ middle P → Price 0 (R.rad x)

class Strides : Prop where
  stride_price {P} (h : Good P) (σ x) : Price P.p (stride P σ x)
  stride_ne {P} (h : Good P) (σ x) : stride P σ x ≠ 0
  /-- Moving one whole tangent patch. -/
  stride_stay {P} (h : Good P) (σ) {x t} :
    x ∈ middle P → Price 0 t → x + stride P σ x * t ∈ middle P
  stride_left {P} (h : Good P) (σ) {x} :
    x ∈ middle P → Price P.p (stride P σ x / x)
  stride_right {P} (h : Good P) (σ) {x} :
    x ∈ middle P → High 0 (stride P σ x / (K.pi / 2 - x))
  stride_low {P r} (h : Wide P r) (σ x) : Low r (mon P.p * stride P σ x)

  band_price {P R} (h : Ready P R) (σ) {x} : x ∈ R.dom → Price 0 (band P σ R x)
  window_band {P R} (h : Ready P R) (σ) {x} :
    x ∈ R.dom → window x (band P σ R x) ⊆ R.dom
  band_low {P R r} (h : Broad P R r) (σ) {x} :
    x ∈ R.dom → Low r (band P σ R x)
  thick_eq {P R r} (h : Broad P R r) : kThick r R.dom = R.dom
  thick_belt {P R r} (h : Broad P R r) : kThick r (belt R.dom) = belt R.dom

class Halos : Prop where
  edge_halo_rad {P} (h : Good P) (r : ℝ) {x} : Edge P x →
    (halo P r).rad x = mon r + |K.pi / 2 - x|
  broad {P r} (h : Wide P r) : Broad P (halo P r) r
  bridge {P r} (h : Wide P r) : Bridge P (halo P r)
  subreach_halo {P r r'} : r ≤ r' → Subreach P (halo P r') (halo P r)
  /-- Radial radius in halo disks reaching an endpoint is comparable with the floor. -/
  rad_center_floor {P r} (h : Wide P r) {x} :
    Price r x → ExactPrice r ((halo P r).rad x)
  rad_edge_floor {P r} (h : Wide P r) {x} :
    Price r (K.pi / 2 - x) → ExactPrice r ((halo P r).rad x)

end API

namespace Good
export API.Domains (pos ord_middle one_middle center_lt lt_edge not_center center_high edge_high
  segment_bridge)
export API.Strides (stride_price stride_ne stride_stay stride_left stride_right)
export API.Halos (edge_halo_rad)
end Good

namespace Ready
export API.Domains (price rad_price)
export API.Strides (band_price window_band)
end Ready

namespace Wide
export API.Domains (p_lt center_of_price edge_of_price)
export API.Strides (stride_low)
export API.Halos (broad bridge rad_center_floor rad_edge_floor)

theorem ready [API.Halos] {P r} (h : Wide P r) : Ready P (halo P r) :=
  h.broad.toReady

end Wide

namespace Broad
export API.Strides (band_low thick_eq thick_belt)
end Broad

export API.Halos (subreach_halo)

namespace API

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A], $e)

local macro "∀raw " A:ident S:ident ", " e:term : term =>
  `(∀shape $A, ∀ {$S : Type} [Reps $A $S] [AddCommGroup $S] [Module ℝ $S]
      [RepsCart $A $S], $e)

/-! ## Localization -/

class Footprint : Prop where
  /-- Nonvanishing detects an allowed tangent covector. -/
  allowed {P σ R} {f : Channel.Field K} (hf : Color P σ R f) (hr : Ready P R)
      {x} (hx : x ∈ middle P) {n} {l : Phase} (hl : l.Label) :
    Phase.coeff (fun θ => (f θ x n : KC)) l ≠ 0 → ∃ η, Tangential P σ x n l η
  depends : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Color P σ R f → Ready P R →
    ∀ x ∈ R.dom, ∀ n (θ φ : Phase),
    (∀ i, Rays.Hit P (axis σ x n) i → θ i = φ i) → f θ x n = f φ x n
  price {P σ x n l η} (h : Tangential P σ x n l η) (hg : Good P)
      (hx : x ∈ middle P) : Price (-P.p) η
  short {P σ x n l η} (h : Tangential P σ x n l η) (hg : Good P)
      (hx : x ∈ middle P) (i) : Short (l i)
  quiet {P σ x n η} (h : Tangential P σ x n 0 η) (hg : Good P)
      (hx : x ∈ middle P) : Price 0 η
  loud {P σ x n l η} (h : Tangential P σ x n l η) (hg : Good P)
      (hx : x ∈ middle P) (hne : l ≠ 0) : ¬ Price 0 η.1

class Regularity : Prop where
  hol_middle : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Color P σ R f → Ready P R →
    ∀ x ∈ middle P, ∀ θ n,
    Hol f.flat (disc 0 θ ×ˢ window x (mon P.p * stride P σ x) ×ˢ kBall (2*P.p) n)
  hol_end : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Color P σ R f → Ready P R →
    ∀ x ∈ R.dom, x ∉ middle P → ∀ n,
    Hol f.flat (Set.univ ×ˢ window x (R.rad x) ×ˢ kBall P.p n)
  /-- Width in phase always comes at zero cost. -/
  hol : ∀shape A, ∀ {P σ R r} {f : Channel.Field A},
    Color P σ R f → Broad P R r →
    ∀ x ∈ R.dom, ∀ θ n,
    Hol f.flat (disc 0 θ ×ˢ disc r x ×ˢ kBall (2*P.p) n)
  regularZ : ∀raw A S, ∀ {P σ R r} {f : Channel.Field A},
    Color P σ R f → Broad P R r →
    RegularZ r f.flat (belt R.dom)

class Ground : Prop where
  /-- Import phase-independent data. -/
  of_quiet : ∀raw A S, ∀ {P R} (σ)
      (_ : Ready P R) {g : K → KS2 → A},
    LiftsOn (Function.uncurry g) (R.dom ×ˢ Set.univ) →
    (∀ x ∈ R.dom, ∀ n, Hol (g x) (kBall P.p n)) →
    (∀ x ∈ R.dom, ∀ n, Arc (fun t => g (x + band P σ R x * t) n)) →
    Color P σ R (fun _ => g)
  const : ∀shape A, ∀ {P R} (σ) (_ : Ready P R) (a : A),
    Color P σ R (fun _ _ _ => a)
  radius {P R} (σ) (hr : Ready P R) :
    Color P σ R (fun _ x _ => x)
  sin {P R} (σ) (hr : Ready P R) :
    Color P σ R (fun _ x _ => K.sin x)
  cos {P R} (σ) (hr : Ready P R) :
    Color P σ R (fun _ x _ => K.cos x)
  dir {P R} (σ) (hr : Ready P R) :
    Color P σ R (fun _ _ n => n.1)
  heat : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Color P σ R f → ∀ j, Color { P with heat := j } σ R f
  mono : ∀shape A, ∀ {P σ R R'} {f : Channel.Field A},
    Color P σ R f → Subreach P R' R → Color P σ R' f
  translate : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Color P σ R f → Ready P R → ∀ φ,
    Color P σ R (fun θ => f (θ + φ))

class Algebra : Prop where
  add : ∀shape A, ∀ {P σ R} {f g : Channel.Field A},
    Color P σ R f → Color P σ R g → Ready P R →
    Color P σ R (fun θ x n => f θ x n + g θ x n)
  mul {P σ R} {f g : Channel.Field K} :
    Color P σ R f → Color P σ R g → Ready P R →
    Color P σ R (fun θ x n => f θ x n * g θ x n)
  closed : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Ready P R →
    (∀ p, ∃ g, Color P σ R g ∧ Cost p R.dom (fun θ x n => g θ x n - f θ x n)) →
    Color P σ R f

/-! ## Operations -/

class Families : Prop where
  /-- Analytic substitution with a small scalar. -/
  substitute : ∀shape A,
    ∀ {P σ R} {f : K → Channel.Field A} {p q : ℝ} {g : Channel.Field K},
    Ready P R →
    (∀ t ∈ delta, Color P σ R (f t)) →
    (∀ θ, ∀ x ∈ R.dom, ∀ n, Arc (fun t => f t θ x n)) →
    (∀ t ∈ delta, Cost p R.dom (f t)) →
    Color P σ R g → Cost q R.dom g → 0 < q →
    Color P σ R (fun θ x n => f (g θ x n) θ x n)
  difZ : ∀shape A, ∀ {P σ R} {f : K → Channel.Field A} {p : ℝ},
    Ready P R →
    (∀ t ∈ delta, Color P σ R (f t)) →
    (∀ θ, ∀ x ∈ R.dom, ∀ n, Arc (fun t => f t θ x n)) →
    (∀ t ∈ delta, Cost p R.dom (f t)) →
    ∀ a ∈ delta, ∀ v, Color P σ R (fun θ x n => difZ (fun t => f t θ x n) a v)
  integralZ : ∀raw A S, ∀ {P σ R} {α T : Type} [Reps α T] {μ : MeasureZ α}
    [μ.Finite] {f : α → Channel.Field A},
    Ready P R →
    LiftsOn (fun z => (f z.1).flat z.2) (μ.set ×ˢ belt R.dom) →
    (∀ a ∈ μ.set, Color P σ R (f a)) →
    Color P σ R (fun θ x n => ∫ᶻ a, f a θ x n ∂μ)
  inv_near_one {P σ R} {f : Channel.Field K} {p : ℝ} :
    Color P σ R f → Ready P R →
    Cost p R.dom (fun θ x n => f θ x n - 1) → 0 < p →
    Color P σ R (fun θ x n => (f θ x n)⁻¹)

class Primitive : Prop where
  prim : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Color P σ R f → Bridge P R →
    ∀ a ∈ R.dom, a ∉ middle P → Color P σ R (prim a f)
  cost_prim : ∀shape A, ∀ {P σ R} {f : Channel.Field A} {p : ℝ},
    Color P σ R f → Bridge P R → Cost p R.dom f →
    ∀ a ∈ R.dom, Cost p R.dom (Channel.prim a f)

class Derivatives : Prop where
  antipode : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Color P σ R f → Ready P R →
    Color P σ R (fun θ x n => f θ x (-n))
  shift : ∀shape A, ∀ {P σ R r} {f : Channel.Field A},
    Color P σ R f → Broad P R r →
    ∀ {a : K}, High r a → Color P σ R (fun θ x => f θ (x + a))
  phaseDeriv : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Color P σ R f → Ready P R → Bounded R.dom f →
    ∀ v, Color P σ R (fun θ x n => difZ (fun φ => f φ x n) θ v)
  radialDeriv : ∀shape A, ∀ {P σ R r} {f : Channel.Field A},
    Color P σ R f → Broad P R r → Bounded R.dom f →
    Color P σ R (fun θ x n => difZ (fun y => f θ y n) x 1)
  kRderiv : ∀shape A, ∀ {P σ R} {f : Channel.Field A},
    Color P σ R f → Ready P R → Bounded R.dom f →
    ∀ i, Color P σ R (fun θ x => kRderiv i (f θ x))

class Peeling : Prop where
  peel : ∀shape A, ∀ {P σ R r} {f : Channel.Field A} {a},
    Color P σ R f → Broad P R r →
    Center P a ∨ Edge P a →
    (a ∈ R.dom → ∀ θ n, f θ a n = 0) →
    Color P σ R (peel a f)
  peelSin : ∀shape A, ∀ {P σ R r} {f : Channel.Field A},
    Color P σ R f → Broad P R r →
    (0 ∈ R.dom → ∀ θ n, f θ 0 n = 0) →
    Color P σ R (peelSin f)
  peelCos : ∀shape A, ∀ {P σ R r} {f : Channel.Field A},
    Color P σ R f → Broad P R r →
    (K.pi/2 ∈ R.dom → ∀ θ n, f θ (K.pi/2) n = 0) →
    Color P σ R (peelCos f)
  cost_peel : ∀shape A, ∀ {P σ R r} {f : Channel.Field A} {p : ℝ} {a},
    Color P σ R f → Broad P R r → Cost p R.dom f →
    (a ∈ R.dom → ∀ θ n, f θ a n = 0) →
    Cost (p-r) R.dom (Channel.peel a f)
  cost_peelSin : ∀shape A, ∀ {P σ R r} {f : Channel.Field A} {p : ℝ},
    Color P σ R f → Broad P R r → Cost p R.dom f →
    (0 ∈ R.dom → ∀ θ n, f θ 0 n = 0) →
    Cost (p-r) R.dom (Channel.peelSin f)
  cost_peelCos : ∀shape A, ∀ {P σ R r} {f : Channel.Field A} {p : ℝ},
    Color P σ R f → Broad P R r → Cost p R.dom f →
    (K.pi/2 ∈ R.dom → ∀ θ n, f θ (K.pi/2) n = 0) →
    Cost (p-r) R.dom (Channel.peelCos f)

class Through : Prop where
  cool_mk : ∀raw A S, ∀ {P σ r} {f : Channel.Field A},
    Wide P r →
    Column P σ 0 (K.pi/2) f →
    RegularZ r f.flat (belt (Set.Icc 0 (K.pi/2))) →
    (∀ x ∈ Set.Icc 0 (K.pi/2), x ∉ middle P → ∀ θ n,
      Hol (fun y => f θ y n) (window x ((halo P r).rad x) ∩ Set.Icc 0 (K.pi/2))) →
    Cool P σ r f
  cost : ∀shape A, ∀ {P σ r} {f : Channel.Field A} {p : ℝ},
    Cool P σ r f → Wide P r → Cost p (Set.Icc 0 (K.pi/2)) f → Cost p (halo P r).dom f
  bounded : ∀shape A, ∀ {P σ r} {f : Channel.Field A},
    Cool P σ r f → Wide P r → Bounded (halo P r).dom f

end API

class Theory : Prop where
  toDomains : API.Domains
  toStrides : API.Strides
  toHalos : API.Halos
  toFootprint : API.Footprint
  toRegularity : API.Regularity
  toGround : API.Ground
  toAlgebra : API.Algebra
  toFamilies : API.Families
  toPrimitive : API.Primitive
  toDerivatives : API.Derivatives
  toPeeling : API.Peeling
  toThrough : API.Through

attribute [instance]
  Theory.toDomains Theory.toStrides Theory.toHalos Theory.toFootprint
  Theory.toRegularity Theory.toGround Theory.toAlgebra Theory.toFamilies
  Theory.toPrimitive Theory.toDerivatives Theory.toPeeling Theory.toThrough

namespace Tangential
export API.Footprint (price short quiet loud)
end Tangential

namespace Color
export API.Footprint (allowed depends)
export API.Regularity (hol_middle hol_end hol regularZ)
export API.Ground (of_quiet const radius sin cos dir heat mono translate)
export API.Algebra (add mul closed)
export API.Families (substitute difZ integralZ inv_near_one)
export API.Derivatives (antipode shift phaseDeriv radialDeriv kRderiv)
export API.Peeling (peel peelSin peelCos cost_peel cost_peelSin cost_peelCos)
export API.Primitive (prim cost_prim)
end Color

export API.Through (cool_mk)

namespace Cool
export API.Through (cost bounded)
end Cool

/-! ## Consequences -/

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {P : Plan} {σ : Dir} {R : Reach} {f g : Channel.Field A}

section
variable [API.Algebra]

theorem Color.congr (hf : Color P σ R f) (hr : Ready P R)
    (e : ∀ θ, ∀ x ∈ R.dom, ∀ n, f θ x n = g θ x n) :
    Color P σ R g :=
  Color.closed hr fun _ => ⟨f,hf,fun θ x hx n => by
    beta_reduce
    rw [e θ x hx, sub_self]
    exact .zero⟩

theorem Color.smul {s : Channel.Field K}
    (hs : Color P σ R s) (hf : Color P σ R f) (hr : Ready P R) :
    Color P σ R (fun θ x n => s θ x n • f θ x n) := by
  apply Color.of_coord
  intro i
  exact (hs.mul (hf.coord i) hr).congr hr fun θ x _ n => by
    rw [map_smul]
    rfl

variable [API.Ground]

theorem Color.neg (hf : Color P σ R f) (hr : Ready P R) :
    Color P σ R (fun θ x n => -f θ x n) := by
  simpa only [neg_one_smul] using (Color.const σ hr (-1 : K)).smul hf hr

theorem Color.sub (hf : Color P σ R f) (hg : Color P σ R g) (hr : Ready P R) :
    Color P σ R (fun θ x n => f θ x n - g θ x n) := by
  simpa only [sub_eq_add_neg] using hf.add (hg.neg hr) hr

theorem Color.sum {ι : Type} {g : ι → Channel.Field A} {s : Finset ι} (hr : Ready P R)
    (h : ∀ i ∈ s, Color P σ R (g i)) :
    Color P σ R (fun θ x n => ∑ i ∈ s, g i θ x n) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using Color.const σ hr (0 : A)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hr

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem Color.eval_linear (hf : Color P σ R f) (hr : Ready P R)
    (L : Channel.Field (A →ₗ[K] B))
    (hL : ∀ a, Color P σ R (fun θ x n => L θ x n a)) :
    Color P σ R (fun θ x n => L θ x n (f θ x n)) := by
  let := Fintype.ofFinite (Cart.Index A)
  let b := Module.Basis.ofEquivFun (Cart.coord (A := A))
  refine (Color.sum (s := Finset.univ) hr fun i _ => (hf.coord i).smul (hL (b i)) hr).congr hr
    (fun θ x _ n => ?_)
  simpa only [b, Module.Basis.equivFun_ofEquivFun, map_sum, map_smul] using
    congrArg (L θ x n) (b.sum_equivFun (f θ x n))

theorem Color.linear (hf : Color P σ R f) (hr : Ready P R) (L : A →ₗ[K] B) :
    Color P σ R (fun θ x n => L (f θ x n)) :=
  hf.eval_linear hr (fun _ _ _ => L) (fun a => Color.const σ hr (L a))

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

theorem Color.bilinear {g : Channel.Field B}
    (hf : Color P σ R f) (hg : Color P σ R g) (hr : Ready P R)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Color P σ R (fun θ x n => L (f θ x n) (g θ x n)) :=
  hg.eval_linear hr (fun θ x n => L (f θ x n)) (fun b => hf.linear hr (L.flip b))

end

section

variable [API.Ground] {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem Color.of_radius (hr : Ready P R) {g : K → A}
    (hl : LiftsOn g R.dom)
    (ha : ∀ x ∈ R.dom, Arc (fun t => g (x + band P σ R x * t))) :
    Color P σ R (fun _ x _ => g x) :=
  Color.of_quiet σ hr (hl.comp LiftsOn.id.fst (fun _ hx => hx.1))
    (fun x _ _ _ _ _ => Arc.const (g x)) (fun x hx _ => ha x hx)

theorem Color.of_angle (σ : Dir) (hr : Ready P R) {g : KS2 → A}
    (hl : Lifts g) (ha : ∀ n, Hol g (kBall P.p n)) :
    Color P σ R (fun _ _ => g) :=
  Color.of_quiet σ hr (hl.comp LiftsOn.id.snd (fun _ _ => trivial))
    (fun _ _ => ha) (fun _ _ n => Arc.const (g n))

end

section

variable [Theory] {r : ℝ}

theorem Cool.weaken (hf : Cool P σ r f) {r' : ℝ} (h : r ≤ r') : Cool P σ r' f :=
  hf.mono (subreach_halo h)

theorem Cool.column (hf : Cool P σ r f) : Column P σ 0 (K.pi/2) f :=
  hf.mono (subreach_segment sub_halo)

theorem Cool.closed_regularZ {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    (hf : Cool P σ r f) (hw : Wide P r) :
    RegularZ r f.flat (belt (Set.Icc 0 (K.pi/2))) :=
  (hf.regularZ hw.broad).mono (fun _ hx => sub_halo (P := P) hx)

theorem Cool.prim_zero (hf : Cool P σ r f) (hw : Wide P r) :
    Cool P σ r (prim 0 f) :=
  hf.prim hw.bridge 0 zero_halo (center_zero P).not_middle

theorem Cool.prim_wall (hf : Cool P σ r f) (hw : Wide P r) :
    Cool P σ r (prim (K.pi/2) f) :=
  hf.prim hw.bridge _ wall_halo (edge_wall P).not_middle

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Channel
