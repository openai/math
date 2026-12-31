module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesTravel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Knot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac

/-!
# Normal forms along a chord

For the gliding estimates of ADS `dann` (compare F.C on the two
endpoints). We work throughout on the whole short-sector windows
(of a tuned coil). We identify them in **three** coordinate systems
along the ray:

1. a normalized affine parameter,
2. slope,
3. slope as fraction of chord between endpoints (`mark`).

The last needs a launch restriction (the `Crown`, in particular
bounded below on normalized crest; the other two don't).

Do this jointly in launch labels. In particular we get an **exact**
factorization of depth by `mark * (1 - mark)`, times an invertible
`ReelFn` factor (a bounded analytic function on the normalized windows).
This little preparation theorem will make the analysis of drift of
depth, even at the very finest scales in the repository, extremely
simple: we essentially deal with a fixed polynomial in `mark`, even
as launch labels move through much larger ranges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KRing KArith RealLinear

open ZoomCalc Geo DSL
open scoped ZoomCalc.Fast

variable [Zoom]

/-! ## A small calculus on normalized windows -/

/-- Closed unit disc (price, not absolute value). -/
abbrev unitDisc : Set K := {x | Price 0 x}

structure ReelFn (S : Set (Launch K)) (p : ℝ) (f : Launch K → K → K) : Prop where
  hol : Hol (Function.uncurry f) (S ×ˢ unitDisc)
  price {l v} : l ∈ S → Price 0 v → Price p (f l v)

namespace ReelFn

variable {S : Set (Launch K)} {p q : ℝ} {f g : Launch K → K → K}
variable {l : Launch K} {x y : K}

theorem arc (h : ReelFn S p f) {l : K → Launch K} {v : K → K}
    (al : Arc l) (av : Arc v)
    (ml : ∀ t ∈ delta, l t ∈ S) (mv : ∀ t ∈ delta, Price 0 (v t)) :
    Arc (fun t => f (l t) (v t)) :=
  h.hol (al.pair av) (fun _ ht => ⟨ml _ ht, mv _ ht⟩)

theorem mono (h : ReelFn S p f) (w : q ≤ p) : ReelFn S q f :=
  ⟨h.hol, fun hl hv => (h.price hl hv).mono w⟩

theorem restrict (h : ReelFn S p f) {T} (w : T ⊆ S) : ReelFn T p f :=
  ⟨h.hol.mono (fun _ h => ⟨w h.1, h.2⟩), fun hl => h.price (w hl)⟩

theorem congr (h : ReelFn S p f) (e : ∀ l v, l ∈ S → Price 0 v → f l v = g l v) :
    ReelFn S p g :=
  ⟨h.hol.congr (fun _ h => e _ _ h.1 h.2), fun hl hv => e _ _ hl hv ▸ h.price hl hv⟩

theorem const (hx : Price p x) : ReelFn S p (fun _ _ => x) :=
  ⟨.const x, fun _ _ => hx⟩

theorem var : ReelFn S 0 (fun _ v => v) :=
  ⟨Hol.id.snd, fun _ hv => hv⟩

theorem add (h : ReelFn S p f) (k : ReelFn S p g) : ReelFn S p (fun l v => f l v + g l v) :=
  ⟨h.hol.add k.hol, fun hl hv => (h.price hl hv).add (k.price hl hv)⟩

theorem neg (h : ReelFn S p f) : ReelFn S p (fun l v => -f l v) :=
  ⟨h.hol.neg, fun hl hv => (h.price hl hv).neg⟩

theorem sub (h : ReelFn S p f) (k : ReelFn S p g) : ReelFn S p (fun l v => f l v - g l v) :=
  ⟨h.hol.sub k.hol, fun hl hv => (h.price hl hv).sub (k.price hl hv)⟩

theorem mul (h : ReelFn S p f) (k : ReelFn S 0 g) : ReelFn S p (fun l v => f l v * g l v) :=
  ⟨h.hol.mul k.hol, fun hl hv =>
    ((h.price hl hv).mul (k.price hl hv)).mono (le_of_eq (add_zero _).symm)⟩

theorem comp (h : ReelFn S p f) (k : ReelFn S 0 g) : ReelFn S p (fun l v => f l (g l v)) :=
  ⟨h.hol.comp (Hol.id.fst.pair k.hol)
    (fun _ m => ⟨m.1, k.price m.1 m.2⟩), fun hl hv => h.price hl (k.price hl hv)⟩

theorem row (h : ReelFn S p f) (hl : l ∈ S) : Hol (f l) unitDisc :=
  fun _ hv m => h.arc (.const _) hv (fun _ _ => hl) (fun _ ht => m ht)

/-- Divided difference, filled in at zero. -/
def sec (F : K → K) (x y : K) : K := slopeZ F x 1 (y - x)

theorem split (F : K → K) (x y : K) :
    sec F x y * (y - x) = F y - F x := by
  rw [mul_comm, sec, ← smul_eq_mul, smul_slopeZ, smul_eq_mul, mul_one, add_sub_cancel]

private theorem bill (hx : Price 0 x) (hy : y ∈ delta) : Price 0 (x + y • (1 : K)) := by
  rw [smul_eq_mul, mul_one]
  exact hx.add (mem_delta.mp hy).price

variable [ArcTheory]

theorem price_sec (h : ReelFn S p f) (hl : l ∈ S) (hx : Price 0 x) (hy : Price 0 y) :
    Price p (sec (f l) x y) := by
  by_cases d : High 0 (y - x)
  · rw [sec, slopeZ_eq_shiftZ]
    exact (h.row hl (.line ..) (fun _ ht => bill hx ht)).price_shift
      (fun _ ht => h.price hl (bill hx ht)) _ d
  · rw [(eq_div_iff (Low.ne_zero d)).mpr (split ..)]
    exact (((h.price hl hy).sub (h.price hl hx)).div d).mono (by rlinear)

theorem arc_sec (h : ReelFn S p f) {l : K → Launch K} {x y : K → K}
    (al : Arc l) (ax : Arc x) (ay : Arc y)
    (ml : ∀ t ∈ delta, l t ∈ S) (mx : ∀ t ∈ delta, Price 0 (x t)) (my : ∀ t ∈ delta, Price 0 (y t)) :
    Arc (fun t => sec (f (l t)) (x t) (y t)) := by
  have pxy : ∀ t ∈ delta, Price 0 (y t - x t) := fun _ ht => (my _ ht).sub (mx _ ht)
  have dx := fun t ht => (ay.sub ax).high_sub pxy (t := t) ht zero_mem_delta
  by_cases d : High 0 (y 0 - x 0)
  · exact arc_slopeZ (f := fun t => f (l t)) (x := x) (v := fun _ => 1)
      (fun _ ht => h.row (ml _ ht) (.line ..) (fun _ hu => bill (mx _ ht) hu))
      (fun _ hu => h.arc al (ax.add (.const _)) ml (fun _ ht => bill (mx _ ht) hu))
      (ay.sub ax)
      (fun t ht => sub_add_cancel (y t - x t) (y 0 - x 0) ▸ (dx t ht).add d)
  · refine (((h.arc al ay ml my).sub (h.arc al ax ml mx)).div (ay.sub ax) pxy d).congr ?_
    intro t ht
    have dll : Low 0 (y t - x t) := by
      rw [← add_sub_cancel (y 0 - x 0) (y t - x t)]
      exact Low.add d (dx t ht)
    exact ((eq_div_iff dll.ne_zero).mpr (split ..)).symm

theorem slope (h : ReelFn S p f) {k} (a : ReelFn S 0 g) (b : ReelFn S 0 k) :
    ReelFn S p (fun l v => sec (f l) (g l v) (k l v)) :=
  ⟨fun _ ax m => h.arc_sec ax.fst (a.hol ax m) (b.hol ax m) (fun _ ht => (m ht).1)
    (fun _ ht => a.price (m ht).1 (m ht).2) (fun _ ht => b.price (m ht).1 (m ht).2),
   fun hl hx => h.price_sec hl (a.price hl hx) (b.price hl hx)⟩

omit [ArcTheory] in
/-- Amplitudes of secants suffice for fixed points. We let the
target constant `y` also vary analytically. -/
private theorem basin_of_slope {F : K → K}
    (h : ∀ x, Price 0 x → Price 0 (F x))
    (hp : 0 < p)
    (hs : ∀ x y, Price 0 x → Price 0 y → ∃ u, Price p u ∧ F x - F y = u * (x - y)) :
    BasinZ F unitDisc := by
  refine ⟨⟨0, show Price 0 (0 : K) from Price.zero⟩, .price _, fun _ hx _ hy => ⟨_, Price.sub hx hy⟩, fun _ hx => h _ hx,
    p, hp, ?_⟩
  intro x hx y hy q d
  obtain ⟨_, u, e⟩ := hs x y hx hy
  rw [e, add_comm]
  exact u.mul d

/-- Solving `x = A + f x` with a small analytic correction. -/
theorem solve (h : ReelFn S p f) (hp : 0 < p) (k : ReelFn S 0 g) :
    ∃ r, ReelFn S 0 r ∧ ∀ l v, l ∈ S → Price 0 v → r l v = g l v + f l (r l v) := by
  let F l v x := g l v + f l x
  have basin : ∀ l v, l ∈ S → Price 0 v → BasinZ (F l v) unitDisc := by
    intro l v hl hv
    refine basin_of_slope (fun x hx => (k.price hl hv).add ((h.price hl hx).mono hp.le)) hp ?_
    intro x y hx hy
    exact ⟨_, h.price_sec hl hy hx, (add_sub_add_left_eq_sub ..).trans (split ..).symm⟩
  refine ⟨fun l v => fixedZ (F l v) unitDisc, ⟨?_, fun hl hv => (basin _ _ hl hv).mem⟩,
    fun _ _ hl hv => (basin _ _ hl hv).fixed.symm⟩
  intro a ha m
  exact arc_fixedZ (fun t ht => basin _ _ (m ht).1 (m ht).2)
    ⟨fun _ => (0 : K), .const _, fun _ _ => (Price.zero : Price 0 (0 : K))⟩
    (fun _ ax mx => (k.hol ha m).add (h.arc ha.fst ax (fun _ ht => (m ht).1) mx))

end ReelFn

/-- Positive and exactly price zero. -/
structure Gold (x : K) : Prop where
  pos : 0 < x
  exact : ExactPrice 0 x

namespace Gold
variable {x y : K}

theorem low (a : Gold x) : Low 0 x := a.exact.low
theorem price (a : Gold x) : Price 0 x := a.exact.price
theorem ne (a : Gold x) : x ≠ 0 := a.pos.ne'

theorem add (a : Gold x) (b : Gold y) : Gold (x + y) :=
  ⟨add_pos a.pos b.pos, a.price.add b.price, a.low.of_abs_le (by
    rw [abs_of_pos a.pos, abs_of_pos (add_pos a.pos b.pos)]
    exact le_add_of_nonneg_right b.pos.le)⟩

theorem add_small (a : Gold x) (b : High 0 y) : Gold (x + y) := by
  have h := b.abs_lt a.low
  rw [abs_of_pos a.pos, abs_lt] at h
  exact ⟨neg_lt_iff_pos_add'.mp h.1, a.price.add b.price, a.low.add b⟩

theorem sub_small (a : Gold x) (b : High 0 y) : Gold (x - y) :=
  (sub_eq_add_neg x y).symm ▸ a.add_small b.neg

theorem mul (a : Gold x) (b : Gold y) : Gold (x * y) :=
  ⟨mul_pos a.pos b.pos, zero_add (0:ℝ) ▸ a.exact.mul b.exact⟩

theorem div (a : Gold x) (b : Gold y) : Gold (x / y) :=
  ⟨div_pos a.pos b.pos, sub_zero (0:ℝ) ▸ a.exact.div b.exact⟩

theorem sqrt (a : Gold x) : Gold (K.sqrt x) :=
  ⟨K.sqrt_pos.mpr a.pos, zero_div (2:ℝ) ▸ a.exact.sqrt a.pos.le⟩

end Gold

namespace ReelFn
variable {S : Set (Launch K)} {p : ℝ} {f g : Launch K → K → K}

theorem div [ArcTheory] (h : ReelFn S p f) (k : ReelFn S 0 g)
    (b : ∀ {l v}, l ∈ S → Price 0 v → Low 0 (g l v)) :
    ReelFn S p (fun l v => f l v / g l v) where
  hol := h.hol.div k.hol (p := 0) fun _ m => ⟨k.price m.1 m.2, b m.1 m.2⟩
  price hl hv := ((h.price hl hv).div (b hl hv)).mono (by rlinear)

theorem sqrt [ElemTheory] (h : ReelFn S 0 f)
    (b : ∀ {l v}, l ∈ S → Price 0 v → Gold (f l v)) :
    ReelFn S 0 (fun l v => K.sqrt (f l v)) where
  hol := fun _ ha m =>
    have h0 := b (m zero_mem_delta).1 (m zero_mem_delta).2
    (h.hol ha m).sqrt h0.low (fun _ ht => (h.price (m ht).1 (m ht).2).sub h0.price)
  price hl hv := (b hl hv).sqrt.price

/-! ## Factoring the perturbed parabola -/

variable [ArcTheory] [ElemTheory]

/-- The positive root. -/
private theorem root {H : Launch K → K} {B : K}
    (h : ReelFn S p f) (hp : 0 < p) (k : ReelFn S 0 (fun l _ => H l))
    (a : ∀ {l}, l ∈ S → Gold (H l)) (b : Gold B) :
    ∃ x : Launch K → K, ReelFn S 0 (fun l _ => x l) ∧
      ∀ l ∈ S, Gold (x l) ∧ B * x l ^ 2 = H l + f l (x l) := by
  let r l := K.sqrt (H l / B)
  let u l v := K.sqrt ((H l + f l v) / B)
  have ok : ∀ {l v}, l ∈ S → Price 0 v → Gold ((H l + f l v) / B) :=
    fun hl hv => ((a hl).add_small ((h.price hl hv).high hp)).div b
  have rr : ReelFn S 0 (fun l _ => r l) :=
    (k.div (.const b.price) (fun _ _ => b.low)).sqrt (fun hl _ => (a hl).div b)
  have uu : ReelFn S 0 u :=
    ((k.add (h.mono hp.le)).div (.const b.price) (fun _ _ => b.low)).sqrt ok
  have d : ReelFn S p (fun l v => u l v - r l) := by
    let denom : ∀ {l v}, l ∈ S → Price 0 v → Gold (u l v + r l) :=
      fun hl hv => (ok hl hv).sqrt.add ((a hl).div b).sqrt
    apply ((h.div (.const b.price) (fun _ _ => b.low)).div (uu.add rr)
      (fun hl hv => (denom hl hv).low)).congr
    intro l v hl hv
    rw [div_eq_iff (denom hl hv).ne, mul_comm, ← sq_sub_sq]
    dsimp only [u,r]
    rw [K.sq_sqrt (ok hl hv).pos.le, K.sq_sqrt ((a hl).div b).pos.le, add_div, add_sub_cancel_left]
  obtain ⟨w, rw', e⟩ := d.solve hp rr
  refine ⟨fun l => w l 0, rw'.comp (.const .zero), ?_⟩
  intro l hl
  have c := ok hl (rw'.price hl .zero)
  have eq := (e _ _ hl .zero).trans (add_sub_cancel ..)
  beta_reduce
  refine ⟨by rw [eq]; exact c.sqrt, ?_⟩
  nth_rw 1 [eq]
  unfold u
  rw [K.sq_sqrt c.pos.le, mul_div_cancel₀ _ b.ne]

/-- A parabolic expression with small analytic error factors
by its two endpoints, **as an analytic identity**. -/
theorem prepare {H : Launch K → K} {B : K}
    (h : ReelFn S p f) (hp : 0 < p) (k : ReelFn S 0 (fun l _ => H l))
    (a : ∀ {l}, l ∈ S → Gold (H l)) (b : Gold B) :
    ∃ (x y : Launch K → K), ∃ U, ReelFn S 0 (fun l _ => x l) ∧ ReelFn S 0 (fun l _ => y l) ∧
      ReelFn S 0 U ∧
      ∀ l ∈ S, Gold (-x l) ∧ Gold (y l) ∧ ∀ v, Price 0 v → Gold (U l v) ∧
        H l - B * v ^ 2 + f l v = U l v * (v - x l) * (y l - v) := by
  obtain ⟨w, hw, ew⟩ := (h.comp var.neg).root hp k a b
  obtain ⟨y, hy, ey⟩ := h.root hp k a b
  let x l := -w l
  let g l v := sec (f l) (x l) v
  have g' : ReelFn S p g := h.slope hw.neg var
  have u := g'.slope hy var
  refine ⟨x, y, _, hw.neg, hy, (const b.price).sub (u.mono hp.le), ?_⟩
  intro l hl
  have xl : Gold (-x l) := by unfold x; rw [neg_neg]; exact (ew l hl).1
  have yl := (ey l hl).1
  refine ⟨xl, yl, ?_⟩
  intro v hv
  refine ⟨b.sub_small ((u.price hl hv).high hp), ?_⟩
  have ex : B * x l ^ 2 = H l + f l (x l) := by
    rw [show x l = -w l from rfl, neg_sq]; exact (ew l hl).2
  let d (z) := g l z - B * (z + x l)
  have step z : H l - B * z ^ 2 + f l z = d z * (z - x l) := by
    rw [show d z = sec (f l) (x l) z - _ from rfl, sub_mul, split]
    kring [ex]
  have zero : d (y l) = 0 := by
    have ne : y l - x l ≠ 0 := by rw [sub_eq_add_neg]; exact (yl.add xl).ne
    apply (mul_eq_zero.mp _).resolve_right ne
    rw [← step, (ey l hl).2]; kring
  rw [step]
  dsimp only [d] at zero ⊢
  kring [split (g l) (y l) v, zero]

end ReelFn

/-! ## Sector coordinates -/

abbrev Drum := Knot.Sector

namespace Drum
variable (c : Coil) (z : K)

abbrev rack : Set (Launch K) := {l | c.pure z l}

abbrev at_u (l : Launch K) (u : K) : Coord K := (l, c.ℓ * u)

def normAff (a : Coord K) := a.2 / c.ℓ

def slope (l : Launch K) (u : K) := c.wing.warp.slope (at_u c l u)

def un (l : Launch K) (v : K) := normAff c (here c l v)

def X (l : Launch K) (u : K) := c.depth (at_u c l u) / c.diam

def Z (l : Launch K) (u : K) := (c.Y (at_u c l u) - z) / c.ℓ

def speed := c.start z c.k 3

def drop := bend c.b z * speed c z ^ 2

def riseRate := (c.chord z).dτ (pivot z, 0) / 1000

def error (l : Launch K) (u : K) := X c l u - (c.crest l - drop c z * u ^ 2)

variable {c z} {l : Launch K} {u v : K} {a : Coord K} (d : Drum c z)

include d

theorem length : ExactPrice c.fee c.ℓ := d.valid.length
theorem diam : ExactPrice (2 * c.fee) c.diam := d.valid.diam

theorem site (hl : l ∈ rack c z) (hu : Price 0 u) : Knot.Site c z (at_u c l u) :=
  ⟨d, hl, ((d.length.price).mul hu).mono (by rlinear)⟩

theorem aff_price (ha : c.wavy z a) : Price 0 (normAff c a) :=
  (ha.2.div d.length.low).mono (by rlinear)

theorem norm_at (l u) : normAff c (at_u c l u) = u :=
  mul_div_cancel_left₀ _ d.length.low.ne_zero

theorem at_norm (a) : at_u c a.1 (normAff c a) = a :=
  Prod.ext rfl (mul_div_cancel₀ _ d.length.low.ne_zero)

theorem at_un (l v) : at_u c l (un c l v) = here c l v := d.at_norm (here c l v)

theorem slope_un (l v) : slope c l (un c l v) = v := by
  rw [slope, d.at_un]
  exact d.tuned.warp_legal.slope_aff l v

theorem un_slope (l u) : un c l (slope c l u) = u := by
  change c.wing.warp.aff (l, c.wing.warp.slope (l, c.ℓ * u)) / _ = _
  rw [d.tuned.warp_legal.aff_slope]
  exact d.norm_at l u

theorem play : Hol c.spindle.play {a | c.wavy z a} :=
  (d.hol_pos.mono (fun _ => d.valid.window)).congr fun _ ha => (d.tuned.place d.center ha).play.symm

theorem reparam {f : Coord K → K} (h : Hol f {a | c.wavy z a}) :
    Hol (fun a => f (at_u c a.1 a.2)) (rack c z ×ˢ unitDisc) :=
  h.comp (Hol.id.fst.pair ((Hol.const _).mul Hol.id.snd)) (fun _ m => (d.site m.1 m.2).wavy)

omit d in
theorem hol_div {S : Set (Coord K)} {f : Coord K → K} (h : Hol f S) (x : K) :
    Hol (fun a => f a / x) S := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const _)

theorem crest_reel : ReelFn (rack c z) 0 (fun l _ => c.crest l) :=
  ⟨d.reparam d.crest.hol, fun hl hu => d.crest.price (d.site hl hu).wavy⟩

theorem X_reel : ReelFn (rack c z) 0 (X c) :=
  ⟨hol_div (d.reparam (d.play.apply 2)) _, fun hl hu =>
    ((d.site hl hu).short.1.div d.diam.low).mono (by rlinear)⟩

theorem Z_reel : ReelFn (rack c z) 0 (Z c z) :=
  ⟨hol_div ((d.reparam (d.play.apply 3)).sub (.const _)) _, fun hl hu =>
    ((d.site hl hu).short.2.div d.length.low).mono (by rlinear)⟩

omit d in
private theorem k : Gold (1000 : K) :=
  ⟨by norm_num, .ofNat _, Knot.low_small (by norm_num)⟩

private theorem scale : Low c.fee (1000 * c.ℓ) :=
  (k.low.mul d.length.low).mono (by rlinear)

theorem slope_reel : ReelFn (rack c z) 0 (slope c) := by
  have : ReelFn (rack c z) 0 (fun l u => (c.chord z).τ (at_u c l u) / (1000 * c.ℓ)) :=
    ⟨hol_div (d.reparam d.τ_short.hol) _,
      fun hl hu => ((d.τ_short.price (d.site hl hu).wavy).div d.scale).mono (by rlinear)⟩
  exact this.congr fun _ _ hl hu => (d.site hl hu).place.slope.symm

theorem slope_error :
    ReelFn (rack c z) c.buffer (fun l u => slope c l u - riseRate c z * u) where
  hol := d.slope_reel.hol.sub ((Hol.const _).mul Hol.id.snd)
  price {l u} hl hu := by
    have e := (d.safe.τ_short (d.site hl hu).wavy).div d.scale
    rw [slope, (d.site hl hu).place.slope, riseRate]
    have r : ∀ a, a / 1000 * u = a * (at_u c l u).2 / (1000 * c.ℓ) := by
      intro a; dsimp only [at_u]; kring [d.length.low.ne_zero]
    rw [r, ← sub_div]
    exact e.mono (by rlinear)

theorem gold_rate : Gold (riseRate c z) := by
  have h := d.safe.dτ_bound (a := (pivot z,0)) ⟨?_, .zero⟩
  · exact Gold.div ⟨(by norm_num : (0 : K) < 0.95).trans_le h.1, Knot.near_one h⟩ k
  · change High _ (z - z)
    rw [sub_self]; exact High.zero

theorem un_reel [ArcTheory] : ReelFn (rack c z) 0 (un c) := by
  -- solve for normalized affine parameter
  have b : ReelFn (rack c z) 0 (fun _ _ => riseRate c z) := .const d.gold_rate.price
  obtain ⟨r, h, e⟩ :=
    (d.slope_error.neg.div b (fun _ _ => d.gold_rate.low)).solve d.valid.buffer_pos
      (ReelFn.var.div b (fun _ _ => d.gold_rate.low))
  refine h.congr ?_
  intro l v hl hv
  have s : slope c l (r l v) = v := by kring [e l v hl hv, d.gold_rate.ne]
  exact (d.un_slope _ _).symm.trans (congrArg _ s)

theorem slope_price (ha : c.wavy z a) : Price 0 (c.wing.warp.slope a) := by
  have h := d.slope_reel.price ha.1 (d.aff_price ha)
  rw [slope, d.at_norm] at h
  exact h

theorem here_site [ArcTheory] (hl : l ∈ rack c z) (hv : Price 0 v) :
    Knot.Site c z (here c l v) :=
  d.at_un l v ▸ d.site hl (d.un_reel.price hl hv)

/-! ## The normalized depth parabola -/

variable [Jump]

theorem speed_gold : Gold (speed c z) :=
  ⟨(by norm_num : (0 : K) < 0.99).trans_le d.rise.speed.1, Knot.near_one d.rise.speed⟩

theorem bend_gold : Gold (bend c.b z) := by
  have h := d.rise.bend
  have p : 0 < bend c.b z := (by norm_num : (0 : K) < 0.499).trans_le h.1
  exact ⟨p, Price.one.of_le p.le (h.2.trans (by norm_num)),
    Knot.low_small ((by norm_num : (1e-9 : K) ≤ 0.499).trans h.1)⟩

theorem drop_gold : Gold (drop c z) := by
  rw [drop, sq]
  exact d.bend_gold.mul (d.speed_gold.mul d.speed_gold)

theorem match_error (hl : l ∈ rack c z) (hu : Price 0 u) :
    Price c.buffer (Z c z l u - speed c z * u) ∧ Price c.buffer (error c z l u) := by
  have w : c.wavy z (l,0) := ⟨hl, .zero⟩
  have s := d.site hl hu
  obtain ⟨e, f, pe, pf, ez, ex⟩ := d.rise.secant w s.wavy rfl
  have z0 : (c.chord z).z c.toPattern z (l,0) = 0 := by
    rw [Chord.z, Chord.Y, d.safe.launch (d.valid.labels hl)]
    change (z-z)/_ = _
    rw [sub_self, zero_div]
  have x0 : (c.chord z).X c.toPattern (l,0) = c.crest l := by
    rw [Chord.X, Chord.x, d.safe.launch (d.valid.labels hl), Coil.crest,
      (d.tuned.labels d.center hl).crest]
    rfl
  have zz : (c.chord z).z c.toPattern z (at_u c l u) = Z c z l u := by
    rw [Z, Coil.Y, s.place.play]; rfl
  have xx : (c.chord z).X c.toPattern (at_u c l u) = X c l u := by
    rw [X, Coil.depth, s.place.play]; rfl
  rw [z0, zz, sub_zero, sub_zero] at ez
  rw [z0, zz, sub_zero, zero_add, x0, xx] at ex
  change _ = (speed c z + _) * normAff c (at_u c l u) at ez
  rw [d.norm_at, add_mul] at ez
  have p : Price c.buffer (Z c z l u - speed c z * u) := by
    rw [ez, add_sub_cancel_left]
    exact (pe.mul hu).mono (by rlinear)
  refine ⟨p, ?_⟩
  have eq : error c z l u = f * Z c z l u - (Z c z l u - speed c z * u) *
      (Z c z l u + speed c z * u) * bend c.b z := by
    rw [error, drop]
    kring [ex]
  rw [eq]
  zprice [p, pf, hu, d.Z_reel.price hl hu, d.speed_gold.price, d.bend_gold.price]

theorem error_reel : ReelFn (rack c z) c.buffer (error c z) :=
  ⟨d.X_reel.hol.sub (d.crest_reel.hol.sub
    ((Hol.const _).mul (Hol.id.snd.pow 2))), fun hl hu => (d.match_error hl hu).2⟩

def fall (c : Coil) (z : K) := drop c z / (riseRate c z * riseRate c z)

theorem fall_gold : Gold (fall c z) := d.drop_gold.div (d.gold_rate.mul d.gold_rate)

variable [ArcTheory]

theorem depth_error : ReelFn (rack c z) c.buffer
    (fun l v => depth c l v / c.diam - (c.crest l - fall c z * v ^ 2)) := by
  -- change in the quadratic under slope reparametrization
  have r := (d.slope_error.mul (d.slope_reel.add
    ((ReelFn.const d.gold_rate.price).mul ReelFn.var))).mul (.const d.fall_gold.price)
  refine ((d.error_reel.add r).comp d.un_reel).congr ?_
  intro l v _ _
  rw [error, X, d.at_un, d.slope_un, depth, fall]
  kring [d.gold_rate.ne]

theorem Z_error : ReelFn (rack c z) c.buffer
    (fun l v => Z c z l (un c l v) - speed c z / riseRate c z * v) := by
  have e : ReelFn (rack c z) c.buffer (fun l u => Z c z l u - speed c z * u) :=
    ⟨d.Z_reel.hol.sub ((Hol.const _).mul Hol.id.snd), fun hl hu => (d.match_error hl hu).1⟩
  refine ((e.sub (d.slope_error.mul (.const (d.speed_gold.div d.gold_rate).price))).comp
    d.un_reel).congr ?_
  intro l v _ _
  rw [d.slope_un]
  kring [d.gold_rate.ne]

end Drum

/-! ## Unnormalized broad motions, including time and longitude -/

namespace Drum
open scoped Matrix

private theorem vec_get (a : Coord K) (i : Fin 3) :
    Chord.vec a i.castSucc = a.1 i := by fin_cases i <;> rfl

private theorem expand (a : Coord K) :
    a = ∑ i, Chord.vec a i • Wing.unit i := by
  apply Prod.ext
  · funext i
    simp [Prod.fst_sum, Finset.sum_apply, Wing.unit, vec_get]
  · simp [Prod.snd_sum, Wing.unit]; rfl

private theorem readVec {a b : Coord K} {q}
    (h : High q (Chord.vec a - Chord.vec b)) : High q (a - b) := by
  have : High q (a.1 - b.1) := by
    refine high_pi_iff.mpr fun i => ?_
    simpa only [Pi.sub_apply, vec_get] using h.apply i.castSucc
  exact this.pair (h.apply 3)

private theorem plotVec {a : K → Coord K} (ha : Arc a) :
    Arc (Chord.vec ∘ a) := by
  rw [arc_pi_iff]
  intro i
  fin_cases i
  · exact ha.fst.apply 0
  · exact ha.fst.apply 1
  · exact ha.fst.apply 2
  · exact ha.snd

private theorem price_vec {a : Coord K} (ha : Price 0 a) (i) : Price 0 (Chord.vec a i) := by
  fin_cases i
  · exact ha.fst.apply 0
  · exact ha.fst.apply 1
  · exact ha.fst.apply 2
  · exact ha.snd

variable [ArcTheory] {c : Coil} {z : K} (d : Drum c z)
include d

private theorem price_dif {a} (ha : a ∈ c.window z) (v : Coord K) (hv : Price 0 v) :
    Price 0 (difZ (c.chord z).pos a v) := by
  have t : HolAt (c.chord z).pos a := ⟨_, d.safe.pos_rate.hol a ha⟩
  rw [expand v, t.difZ_dir_sum]
  refine Price.sum fun i _ => ?_
  rw [t.difZ_dir_smul]
  exact ((price_vec hv i).smul (price_pi_iff.mpr fun j => (d.safe.jac ha).entry j i)).mono
    (by rlinear)

theorem high_pos {a b q} (ha : a ∈ c.window z) (hq : c.broad ≤ q)
    (m : High q (b - a)) :
    High q ((c.chord z).pos b - (c.chord z).pos a) :=
  ((d.safe.pos_rate.hol a ha).high_sub_of_difZ
    (fun _ t => d.price_dif (Knot.window_disc ha t))
    (m.mono hq) mem_disc_self m).mono (by rlinear)

theorem high_play {a b q} (ha : c.wavy z a) (hb : c.wavy z b) (hq : c.broad ≤ q)
    (m : High q (b - a)) : High q (c.spindle.play b - c.spindle.play a) := by
  rw [(d.tuned.place d.center ha).play, (d.tuned.place d.center hb).play]
  exact d.high_pos (d.valid.window ha) hq m

theorem high_back {a b q} (ha : a ∈ c.region z) (hq : c.broad ≤ q)
    (m : High q (b - a)) :
    High q ((c.chord z).back b - (c.chord z).back a) := by
  have h : Hol (Chord.vec ∘ (c.chord z).back) (disc c.broad a) :=
    fun _ ax mx => plotVec ((d.safe.back_rate.hol a ha) ax mx)
  apply readVec
  refine (h.high_sub_of_difZ (p := 0) ?_ (m.mono hq) mem_disc_self m).mono (by rlinear)
  intro x hx v hv
  rw [← T.Glide.jac_mulVec (h.at_disc hx)]
  change High _ (x - a) at hx
  have t : x ∈ c.region z := by
    refine ⟨?_, (hx.apply 3).sub_trans ha.2⟩
    rw [← sub_add_cancel (x 2) (a 2)]
    exact (hx.apply 2).add ha.1
  exact ((d.safe.readJac t).mulVec hv).mono (by rlinear)

/-! ## Riding along the ray, in slope coordinates -/

variable {l : Launch K} {v : K}

theorem hol_here : Hol (Function.uncurry (here c)) (rack c z ×ˢ unitDisc) :=
  (Hol.id.fst.pair ((Hol.const c.ℓ).mul d.un_reel.hol)).congr fun _ _ => d.at_un _ _

private abbrev track (c : Coil) (l : Launch K) := c.spindle.play ∘ here c l

private theorem hol_track (hl : l ∈ rack c z) : Hol (track c l) unitDisc :=
  fun _ ax mx => d.play (d.hol_here ((Arc.const l).pair ax) (fun _ ht => ⟨hl, mx ht⟩))
    (fun _ ht => (d.here_site hl (mx ht)).wavy)

theorem hol_ride (hl : l ∈ rack c z) : Hol (ride c l) unitDisc :=
  fun _ ax mx => ((d.hol_track hl ax mx).linear (Matrix.toLin' (Knot.mirror c))).congr
    fun _ _ => Knot.mirror_mulVec c _

omit d [ArcTheory] in
theorem openDisc (hv : Price 0 v) : disc 0 v ⊆ unitDisc := by
  intro w hw
  rw [← sub_add_cancel w v]
  exact ((mem_disc.mp hw).price.add hv)

private theorem track_at (hl : l ∈ rack c z) (hv : Price 0 v) : HolAt (track c l) v :=
  ⟨_, (d.hol_track hl).mono (openDisc hv)⟩

private theorem short_speed (hl : l ∈ rack c z) (hv : Price 0 v) :
    Price c.fee (difZ (track c l) v 1) := by
  have hlip : ∀ w ∈ disc 0 v, Price c.fee (track c l w - track c l v) := by
    intro w hw
    have pw : Price 0 w := openDisc hv hw
    refine (d.high_play (d.here_site hl hv).wavy (d.here_site hl pw).wavy
      d.valid.broad_lt_fee.le ?_).price
    rw [← d.at_un, ← d.at_un]
    change High c.fee (l - l, c.ℓ * un c l w - c.ℓ * un c l v)
    rw [sub_self, ← mul_sub, ← ReelFn.split]
    have p := d.un_reel.price_sec hl hv pw
    refine High.pair .zero ?_
    zprice [p, hw, d.length]
  have e := (((d.hol_track hl).mono (openDisc hv)).sub (.const (track c l v))).price_difZ_disc
    hlip mem_disc_self Price.one
  rw [(d.track_at hl hv).difZ_sub (.const _), difZ_const, sub_zero] at e
  simpa only [add_zero, sub_zero] using e

private theorem depth_speed (hl : l ∈ rack c z) (hv : Price 0 v) :
    Price (2 * c.fee) (difZ (track c l) v 1 2) := by
  rw [← (d.track_at hl hv).difZ_apply]
  exact ((((d.hol_track hl).mono (openDisc hv)).apply 2).price_difZ_disc
    (fun _ hw => (d.here_site hl (openDisc hv hw)).short.1) mem_disc_self Price.one).mono
      (by rlinear)

variable [Jump]

private theorem az_speed (hl : l ∈ rack c z) (hv : Price 0 v) :
    ExactPrice c.fee (difZ (track c l) v 1 3) := by
  let r := speed c z / riseRate c z
  let E x := Z c z l (un c l x) - r * x
  have eq : (fun x => track c l x 3) = (fun x => z + c.ℓ • (r • x + E x)) := by
    funext x
    unfold E
    rw [smul_eq_mul r, add_sub_cancel, Z, smul_eq_mul, mul_div_cancel₀ _ d.length.low.ne_zero,
      add_sub_cancel, d.at_un]
    rfl
  have h : HolAt E v := ⟨_, (d.Z_error.row hl).mono (openDisc hv)⟩
  have p : Price c.buffer (difZ E v 1) := by
    have : Price c.buffer (ReelFn.sec E v v) := d.Z_error.price_sec hl hv hv
    simpa only [ReelFn.sec, sub_self, slopeZ_zero] using this
  have m := ((HasDifZ.id.const_smul r).add (h.hasDifZ 1)).const_smul c.ℓ
  rw [← (d.track_at hl hv).difZ_apply, eq, ((HasDifZ.const z).add m).difZ,
    zero_add, smul_eq_mul r, mul_one, smul_eq_mul]
  have g : Gold (r + difZ E v 1) :=
    (d.speed_gold.div d.gold_rate).add_small (p.high d.valid.buffer_pos)
  simpa only [add_zero] using d.length.mul g.exact

theorem ride_speed (hl : l ∈ rack c z) (hv : Price 0 v) :
    let T := difZ (ride c l) v 1
    Price c.fee T ∧ ExactPrice c.fee (T 3) ∧ Price (2 * c.fee) (T 2) := by
  have e : ride c l = fun x => (Matrix.toLin' (Knot.mirror c)) (track c l x) :=
    funext (fun _ => (Knot.mirror_mulVec c _).symm)
  have e' : difZ (ride c l) v 1 = c.place (difZ (track c l) v 1) := by
    rw [e, (d.track_at hl hv).difZ_linear]
    exact Knot.mirror_mulVec _ _
  dsimp only
  rw [e', Coil.place_depth]
  have s := d.short_speed hl hv
  have r := d.az_speed hl hv
  refine ⟨?_, ?_, d.depth_speed hl hv⟩
  · unfold Coil.place
    split
    · refine price_pi_iff.mpr fun i => ?_
      fin_cases i
      · exact (s.apply 0).neg
      · exact (s.apply 1).neg
      · exact s.apply 2
      · exact (s.apply 3).neg
    · exact s
  · unfold Coil.place
    split
    · exact r.neg
    · exact r

end Drum

theorem spin [Jump] [ArcTheory] {c : Coil} (h : c.Tuned) : Spin c where
  slope ha := by
    obtain ⟨_, e, w⟩ := ha
    exact Drum.slope_price ⟨h, e⟩ w
  wavy hl hv := by
    obtain ⟨_, e, w⟩ := hl
    exact (Drum.here_site ⟨h, e⟩ w hv).wave
  band := h.band
  pos ha := (h.place_at ha).pos
  hol {l} hl := by
    obtain ⟨_, e, w⟩ := hl
    exact ⟨fun _ ax mx => Drum.hol_here ⟨h, e⟩ ((Arc.const l).pair ax)
      (fun _ ht => ⟨w, mx ht⟩), Drum.hol_ride ⟨h, e⟩ w⟩
  speed hl hv := by
    obtain ⟨_, e, w⟩ := hl
    exact Drum.ride_speed ⟨h, e⟩ w hv
  depth {a} ha := by
    have g := (Jump.coil h).glint ha
    have p := h.pattern.diam_pos
    have r := (abs_le.mp (g.parabola (1/2) (by norm_num))).2
    rw [map_div₀, map_one, map_ofNat, abs_one] at r
    have dp : c.depth a ≤ (Signals.M c.roof + 1) * c.diam := by
      rw [← div_le_iff₀ p]
      change c.relX a ≤ _
      karith [r, Signals.fuzz_small, g.launch.2,
        (Drum.bend_gold ⟨h, g.center⟩).pos * sq_nonneg (c.relY a)]
    have dl := h.taper.lo.trans g.depth
    constructor
    · rw [abs_le]
      constructor
      · karith [p, dl]
      · unfold Signals.M at dp
        split at dp <;> karith [p, dp]
    · intro e
      simp only [Signals.M, e, Bool.false_eq_true, ↓reduceIte] at dp
      exact abs_le.mpr ⟨by karith [p, dl], by karith [dp]⟩

/-! ## Cauchy estimate and joint drift -/

section
variable {S : Set (Launch K)} {c : Coil} {p r : ℝ}
  {l l' : Launch K} {u v : K}

/-- Closure under small **third-label** change (no restrictions on
other changes). -/
def Elastic (c : Coil) (S : Set (Launch K)) : Prop :=
  ∀ ⦃l l' : Launch K⦄, l ∈ S → High (2 * c.fee) (l' 2 - l 2) → l' ∈ S

variable {f : Launch K → K → K}

theorem ReelFn.move [ArcTheory] (h : ReelFn S p f) (e : Elastic c S) (hl : l ∈ S)
    (hu : Price 0 u) (hr : 0 ≤ r)
    (dl : High (2 * c.fee + r) (l' 2 - l 2)) (dv : High r (v - u)) :
    High (p + r) (f l' v - f l u) := by
  have hl' := e hl (dl.mono (by rlinear [hr]))
  have hv : Price 0 v := sub_add_cancel v u ▸ (dv.mono hr).price.add hu
  obtain ⟨x, hx, px⟩ := dl
  obtain ⟨y, hy, py⟩ := dv
  let s := min (x - 2 * c.fee) y
  have ord : r < s ∧ s ≤ x - 2 * c.fee ∧ s ≤ y :=
    ⟨lt_min (by rlinear [hx]) hy, min_le_left .., min_le_right ..⟩
  refine (h.hol.price_sub_scaled (q := s)
    (fun _ m => h.price m.1 m.2) (x := (l', v)) (y := (l, u)) ⟨hl', hv⟩ ⟨hl, hu⟩ ?_).high
    (by rlinear [ord])
  intro t ht
  replace ht := mem_delta.mp ht
  constructor
  · apply e hl
    change High _ (l 2 + t • mon (-s) • (l' 2 - l 2) - l 2)
    rw [add_sub_cancel_left]
    exact (ht.smul_price ((Price.mon _).smul px)).mono (by rlinear [ord])
  · change Price _ (u + t • mon (-s) • (v - u))
    exact hu.add ((ht.smul_price ((Price.mon _).smul py)).price.mono (by rlinear [ord]))

theorem rack_elastic {z : K} : Elastic c (Drum.rack c z) :=
  fun _ l' hl m => show Price _ (l' 2 - z) from m.price.sub_trans hl

end

/-- A drifting scalar, price zero. -/
structure Flutter (p : ℝ) (u : K → K) : Prop extends Drift p u where
  price {t} : t ∈ ZoomCalc.delta → Price 0 (u t)

/-- Drifting labels with a common analytic set. -/
structure Tracks (c : Coil) (S : Set (Launch K)) (p : ℝ) (l : K → Launch K) : Prop where
  elastic : Elastic c S
  nonneg : 0 ≤ p
  arc : Arc l
  mem {t} : t ∈ delta → l t ∈ S
  delta {t} : t ∈ delta → High (2 * c.fee + p) (l t 2 - l 0 2)

section
variable {p q : ℝ} {u v : K → K} {x : K}

theorem Drift.mono (h : Drift p u) (w : q ≤ p) : Drift q u :=
  ⟨h.arc, fun ht => (h.delta ht).mono w⟩

theorem Drift.congr (h : Drift p u) (e : Set.EqOn u v ZoomCalc.delta) : Drift p v :=
  ⟨h.arc.congr e, fun ht => by rw [← e ht, ← e zero_mem_delta]; exact h.delta ht⟩

theorem Drift.const (x : K) : Drift p (fun _ => x) :=
  ⟨.const _, fun _ => by rw [sub_self]; exact High.zero⟩

theorem Drift.inc (h : Drift p u) {s t} (hs : s ∈ ZoomCalc.delta) (ht : t ∈ ZoomCalc.delta) :
    High p (u t - u s) :=
  (h.delta ht).sub_trans (h.delta hs).sub_symm
theorem Drift.mul_const (h : Drift p u) (k : Price q x) :
    Drift (p + q) (fun t => u t * x) :=
  ⟨h.arc.mul (.const _), fun ht => by rw [← sub_mul]; exact (h.delta ht).mul_price k⟩

theorem Drift.scale (h : Drift p u) (k : Price q x) :
    Drift (p + q) (fun t => x * u t) :=
  (h.mul_const k).congr fun _ _ => mul_comm ..

theorem Drift.flutter (h : Drift p u) (hp : 0 ≤ p) (hu : Price 0 (u 0)) :
    Flutter p u :=
  ⟨h, fun {t} ht => sub_add_cancel (u t) (u 0) ▸ ((h.delta ht).price.mono hp).add hu⟩

theorem Flutter.const (k : Price 0 x) : Flutter p (fun _ => x) :=
  ⟨.const _, fun _ => k⟩

theorem Flutter.congr (h : Flutter p u) (e : Set.EqOn u v ZoomCalc.delta) : Flutter p v :=
  ⟨h.toDrift.congr e, fun ht => e ht ▸ h.price ht⟩

variable {c : Coil} {S : Set (Launch K)} {l : K → Launch K}

theorem Tracks.reel [ArcTheory] {f} (h : Tracks c S p l)
    (k : ReelFn S 0 f) (w : Flutter p u) :
    Flutter p (fun t => f (l t) (u t)) where
  arc := k.arc h.arc w.arc (fun _ => h.mem) (fun _ => w.price)
  delta ht :=
    (k.move h.elastic (h.mem zero_mem_delta) (w.price zero_mem_delta)
      h.nonneg (h.delta ht) (w.delta ht)).mono (by rlinear)
  price ht := k.price (h.mem ht) (w.price ht)

end

/-! ## Crowned racks

We need positive, unit-price crest for the endpoint analysis.
State with the Crown predicate; the extra numerical conditions
aren't important here.
-/

def topRack (c : Coil) (z : K) : Set (Launch K) :=
  {l | l ∈ Drum.rack c z ∧ Crown c 4 l}

variable {c : Coil}

theorem Crown.pos {r l} (h : Crown c r l) : 0 < c.crest l :=
  h.lower.pos (by norm_num)

theorem Crown.low {r l} (h : Crown c r l) : Low 0 (c.crest l) :=
  h.lower.low (by norm_num) (Knot.low_small (by norm_num))

theorem Crown.mono {l} {r r' : K} (h : Crown c r l) (e : r ≤ r') : Crown c r' l :=
  ⟨h.pure, h.lower, h.upper.trans_right e⟩

variable [ArcTheory]

theorem Crown.slide (h : c.Tuned) {l l' : Launch K} {r} (a : Crown c r l)
    (m : High (2 * c.fee) (l' 2 - l 2)) :
    Crown c r l' := by
  obtain ⟨z, e, t⟩ := a.pure
  have d : Drum c z := ⟨h, e⟩
  have g : High 0 (c.crest l' - c.crest l) :=
    (d.crest_reel.move rack_elastic t (Price.zero : Price 0 (0 : K)) (r := 0) le_rfl
      (by rw [add_zero]; exact m) (v := 0) (by rw [sub_self]; exact High.zero)).mono (by rlinear)
  exact ⟨⟨z, e, rack_elastic t m⟩,
    a.lower.perturb_right (Knot.low_small (by norm_num)) g,
    a.upper.perturb (a.upper.low a.pos.le a.low) g⟩

theorem topRack_elastic (h : c.Tuned) {z} : Elastic c (topRack c z) :=
  fun _ _ a m => ⟨rack_elastic a.1 m, a.2.slide h m⟩

/-! ## Factorization at both endpoints -/

omit [ArcTheory] in
private theorem recognize {l} {x y : K} (xl : Gold (-x)) (yr : Gold y)
    (e : ∀ v : K, Price 0 v → (depth c l v = 0 ↔ v = x ∨ v = y)) :
    lo c l = x ∧ hi c l = y := by
  have p : Price 0 x := neg_neg x ▸ xl.price.neg
  have n := neg_pos.mp xl.pos
  have xl' : Price 0 (lo c l) ∧ lo c l < 0 ∧ depth c l (lo c l) = 0 :=
    Classical.epsilon_spec (p := fun v => Price 0 v ∧ v < 0 ∧ depth c l v = 0)
      ⟨x, p, n, (e _ p).mpr (.inl rfl)⟩
  have yr' : Price 0 (hi c l) ∧ 0 < hi c l ∧ depth c l (hi c l) = 0 :=
    Classical.epsilon_spec (p := fun v => Price 0 v ∧ 0 < v ∧ depth c l v = 0)
      ⟨y, yr.price, yr.pos, (e _ yr.price).mpr (.inr rfl)⟩
  exact ⟨((e _ xl'.1).mp xl'.2.2).resolve_right (xl'.2.1.trans yr.pos).ne,
    ((e _ yr'.1).mp yr'.2.2).resolve_left (n.trans yr'.2.1).ne'⟩

/-- The chord has two unit endpoints and factors analytically.
First in slope parameters. -/
structure Braid (c : Coil) (z : K) : Prop where
  left : ReelFn (topRack c z) 0 (fun l _ => lo c l)
  right : ReelFn (topRack c z) 0 (fun l _ => hi c l)
  negative {l} : l ∈ topRack c z → Gold (-lo c l)
  positive {l} : l ∈ topRack c z → Gold (hi c l)
  factor : ∃ U, ReelFn (topRack c z) 0 U ∧
    ∀ l v, l ∈ topRack c z → Price 0 v → Gold (U l v) ∧
      depth c l v = c.diam * U l v * (v - lo c l) * (hi c l - v)

variable {z : K} {l : Launch K}

omit [ArcTheory] in
theorem Drum.crest_gold (d : Drum c z) (hl : l ∈ topRack c z) :
    Gold (c.crest l) :=
  ⟨hl.2.pos, d.crest_reel.price hl.1 .zero, hl.2.low⟩

theorem Drum.braid [ElemTheory] [Jump] (d : Drum c z) : Braid c z := by
  have sub : topRack c z ⊆ rack c z := fun _ h => h.1
  obtain ⟨x, y, U, hx, hy, hU, h⟩ :=
    (d.depth_error.restrict sub).prepare d.valid.buffer_pos (d.crest_reel.restrict sub)
      d.crest_gold d.fall_gold
  simp only [add_sub_cancel] at h
  have eq : ∀ l ∈ topRack c z, lo c l = x l ∧ hi c l = y l := by
    intro l hl
    obtain ⟨xl, yr, e⟩ := h l hl
    refine recognize xl yr fun v hv => ?_
    obtain ⟨p, r⟩ := e v hv
    rw [← div_eq_zero_iff.trans (or_iff_left d.diam.low.ne_zero)]
    rw [r, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    exact or_congr (or_iff_right p.ne) eq_comm
  refine ⟨hx.congr (fun _ _ hl _ => (eq _ hl).1.symm), hy.congr (fun _ _ hl _ => (eq _ hl).2.symm),
    fun hl => (eq _ hl).1.symm ▸ (h _ hl).1, fun hl => (eq _ hl).2.symm ▸ (h _ hl).2.1,
    U, hU, ?_⟩
  intro l v hl hv
  obtain ⟨p, r⟩ := (h _ hl).2.2 v hv
  rw [(eq _ hl).1, (eq _ hl).2, mul_assoc, mul_assoc, ← mul_assoc (U _ _), ← r,
    mul_div_cancel₀ _ d.diam.low.ne_zero]
  exact ⟨p, rfl⟩

namespace Braid

variable (b : Braid c z)
include b
section
omit [ArcTheory]

theorem ends (d : Drum c z) (hl : l ∈ topRack c z) : Ends c l where
  price_lo := neg_neg (lo c l) ▸ (b.negative hl).exact.neg
  price_hi := (b.positive hl).exact
  left := neg_pos.mp (b.negative hl).pos
  right := (b.positive hl).pos
  factor hv := by
    obtain ⟨_, _, e⟩ := b.factor
    obtain ⟨u, r⟩ := e _ _ hl hv
    exact ⟨_, mul_pos d.valid.diam_pos u.pos, by simpa only [add_zero] using d.diam.mul u.exact, r⟩

theorem gap (hl : l ∈ topRack c z) : Gold (hi c l - lo c l) := by
  rw [sub_eq_add_neg]
  exact (b.positive hl).add (b.negative hl)

theorem reel_step : ReelFn (topRack c z) 0 (step c) :=
  b.left.add ((b.right.sub b.left).mul .var)

theorem fraction_step (hl : l ∈ topRack c z) (w) :
    fraction c l (step c l w) = w := by
  rw [fraction, step, add_sub_cancel_left, mul_div_cancel_left₀ _ (b.gap hl).ne]

theorem step_fraction (hl : l ∈ topRack c z) (v) :
    step c l (fraction c l v) = v := by
  rw [step, fraction, mul_div_cancel₀ _ (b.gap hl).ne, add_sub_cancel]

/-- The depth prepared in step coordinates. After the analytic
change, exactly `w * (1-w)` up to a positive unit. -/
theorem poly :
    ∃ U, ReelFn (topRack c z) 0 U ∧
      ∀ l w, l ∈ topRack c z → Price 0 w → Gold (U l w) ∧
        depth c l (step c l w) = c.diam * U l w * (w * (1 - w)) := by
  obtain ⟨U, hU, e⟩ := b.factor
  have gap' := b.right.sub b.left
  refine ⟨_, (hU.comp b.reel_step).mul (gap'.mul gap'), ?_⟩
  intro l w hl hw
  obtain ⟨ug, r⟩ := e _ _ hl (b.reel_step.price hl hw)
  refine ⟨ug.mul ((b.gap hl).mul (b.gap hl)), ?_⟩
  rw [r, step]; kring

end

theorem reel_fraction : ReelFn (topRack c z) 0 (fraction c) :=
  (ReelFn.var.sub b.left).div (b.right.sub b.left) (fun hl _ => (b.gap hl).low)

end Braid

/-! ## Taxi toward the hinge

In affine coordinates (natural for some integrations), go toward
a possible switch transition, or more generally toward any `e` of
high normalized price. If we taxi a fraction `s`, the depth there
is the *convex combination*, with coefficients `1-s` and `s`, of
original depth and depth at least the crest (up to infinitesimal
relative error). This is qualitatively the direction of influence
statement; crucially, the combination is itself analytic with good
prices here.
-/

namespace Drum

variable [Jump] (d : Drum c z)
include d

omit [ArcTheory] in
theorem edge_gold (hl : l ∈ topRack c z) {u} (hu : High 0 u) : Gold (X c l u) := by
  have m := (d.error_reel.price hl.1 hu.price).high d.valid.buffer_pos
  rw [← sub_add_cancel (X c l u) (c.crest l - drop c z * u ^ 2), add_comm]
  have p : High 0 (drop c z * u ^ 2) := by zprice [d.drop_gold.price, hu]
  exact ((d.crest_gold hl).sub_small p).add_small m

omit [ArcTheory] in
theorem up (hl : l ∈ topRack c z) {u} (hu : Price 0 u) : Fuzzy (X c l u) (c.crest l) :=
  (Fuzzy.of_le (sub_le_self _ (mul_nonneg d.drop_gold.pos.le (sq_nonneg u)))).perturb
    hl.2.low ((d.error_reel.price hl.1 hu).high d.valid.buffer_pos)

theorem steer {e s} (he : High 0 e) (hs : s ∈ Set.Icc (0 : K) 1) :
    ∃ W, ReelFn (rack c z) 0 W ∧
      ∀ l u, l ∈ topRack c z → Price 0 u →
        Gold (W l u) ∧ Fuzzy (X c l u) (W l u) ∧
        X c l ((1-s)*u + s*e) = (1-s)*X c l u + s * W l u := by
  let r := 1-s
  have ps := Knot.price01 hs
  have pr : Price 0 r := Price.one.sub ps
  let v (_ : Launch K) u := r * u + s*e
  have vp : ReelFn (rack c z) 0 v :=
    ((ReelFn.const pr).mul .var).add ((ReelFn.const ps).mul (.const he.price))
  have dif : ReelFn (rack c z) 0 (fun _ u => e - u) := (ReelFn.const he.price).sub .var
  have f := d.error_reel.add ((d.error_reel.slope .var vp).mul dif)
  have W := (d.crest_reel.add ((ReelFn.const d.drop_gold.price).mul
    (((ReelFn.const pr).mul (dif.mul dif)).sub
      ((ReelFn.const he.price).mul (.const he.price))))).add
        (f.mono d.valid.buffer_pos.le)
  refine ⟨_, W, ?_⟩
  intro l u hl hu
  have h₁ : c.crest l ≤ c.crest l + drop c z * (r * ((e-u)*(e-u))) :=
    le_add_of_nonneg_right (mul_nonneg d.drop_gold.pos.le
      (mul_nonneg (sub_nonneg.mpr hs.2) (mul_self_nonneg _)))
  have h₂ : Fuzzy (c.crest l) (c.crest l + drop c z * (r * ((e-u)*(e-u)) - e*e)) := by
    apply (Fuzzy.of_le h₁).perturb_right hl.2.low
    rw [mul_sub, add_sub, sub_right_comm, sub_self]
    zprice [he, d.drop_gold.price]
  have raise {x y : K} (h : Fuzzy (c.crest l) x) (e : High 0 y) : Fuzzy (c.crest l) (x+y) :=
    h.perturb_right hl.2.low (by rw [add_sub_cancel_left]; exact e)
  have g := raise h₂ ((f.price hl.1 hu).high d.valid.buffer_pos)
  refine ⟨⟨g.pos hl.2.pos, W.price hl.1 hu, g.low hl.2.pos.le hl.2.low⟩, (d.up hl hu).trans g, ?_⟩
  have eq := ReelFn.split (error c z l) u (v l u)
  unfold v r error at eq ⊢
  kring [eq]

end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
