module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port.Orb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# In and out of gauge; iteration frame

We handle first metric estimates and gauge disturbance, then
change of coordinates and setting up the iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Local metric estimates in the polar chart

Zero-cost bounds (also on the anchor derivatives), and two
perturbation estimates:

* Evaluating the impulse at an approximate metric and conormal.
* Stability of the density at high accuracy under a **gauge increment**
  at the anchor metric kept fixed, not necessarily the current metric.
  Value of increment assumed small to target precision but not second
  derivatives. The price estimate is Taylor (use dual numbers) plus
  linearized covariance. This is used to switch gauges in a narrow
  radial collar.
-/

section

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

open Filter EE.Spot

section Estimates
variable {p r : ℝ}

/-- Zero-cost bounds and closeness at a specified accuracy. -/
structure Twin {A : Type} [Prices A] [Sub A] (p : ℝ) (x y : A) : Prop where
  left : Price 0 x
  right : Price 0 y
  gap : Price p (x - y)

section
omit [Zoom]
variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {x y z : A}

theorem swap (k : Price p (x - y)) : Price p (y - x) := neg_sub x y ▸ k.neg

theorem chain (k : Price p (x - y)) (h : Price p (y - z)) : Price p (x - z) :=
  sub_add_sub_cancel x y z ▸ k.add h

theorem dock (k : Price p (x - y)) (h : Price p y) : Price p x :=
  sub_add_cancel x y ▸ k.add h

namespace Twin

theorem same (k : Price 0 x) : Twin p x x := ⟨k, k, by rw [sub_self]; exact .zero⟩

theorem make (ok : 0 ≤ p) (h : Price 0 y) (k : Price p (x - y)) : Twin p x y :=
  ⟨dock (k.mono ok) h, h, k⟩

theorem low (k : Twin p x y) (ok : 0 < p) (h : Low 0 y) : Low 0 x := by
  have g := h.add (k.gap.high ok)
  rwa [add_comm, sub_add_cancel] at g

theorem add {u v : A} (k : Twin p x y) (h : Twin p u v) : Twin p (x + u) (y + v) :=
  ⟨k.left.add h.left, k.right.add h.right, by rw [add_sub_add_comm]; exact k.gap.add h.gap⟩

theorem neg (k : Twin p x y) : Twin p (-x) (-y) :=
  ⟨k.left.neg, k.right.neg, by rw [← neg_sub']; exact k.gap.neg⟩

end Twin
end

theorem exact_rt {x : K} (k : ExactPrice 0 x) : ExactPrice 0 (rt x) := by
  change ExactPrice 0 (K.sqrt |x|)
  simpa only [zero_div] using k.abs.sqrt (abs_nonneg _)

theorem recip {x : K} (k : Low 0 x) : Price 0 x⁻¹ := neg_zero (G := ℝ) ▸ k.inv

namespace Twin
section
variable {x y u v : K}

theorem mul (k : Twin p x y) (h : Twin p u v) : Twin p (x * u) (y * v) :=
  ⟨mulL k.left h.left, mulL k.right h.right, by
    rw [show x * u - y * v = x * (u - v) + (x - y) * v by ring]
    exact (mulL k.left h.gap).add (mulR k.gap h.right)⟩

theorem inv (k : Twin p x y) (l : Low 0 x) (h : Low 0 y) : Twin p x⁻¹ y⁻¹ :=
  ⟨recip l, recip h, by
    rw [show x⁻¹ - y⁻¹ = x⁻¹ * (y - x) * y⁻¹ by field_simp [l.ne_zero, h.ne_zero]]
    exact mulR (mulL (recip l) (swap k.gap)) (recip h)⟩

theorem root (k : Twin p x y) (l : Low 0 x) (h : Low 0 y) : Twin p (rt x) (rt y) := by
  have l' := exact_rt ⟨k.left, l⟩
  refine ⟨l'.price, (exact_rt ⟨k.right, h⟩).price, ?_⟩
  have pos (z : K) : 0 ≤ rt z := K.sqrt_nonneg _
  have sq (z : K) : rt z ^ 2 = |z| := K.sq_sqrt (abs_nonneg _)
  have lo : Low 0 (rt x + rt y) :=
    l'.low.of_abs_le (by
      rw [abs_of_nonneg (pos _)]
      exact (le_add_of_nonneg_right (pos _)).trans (le_abs_self _))
  rw [← mul_inv_cancel_right₀ lo.ne_zero (rt x - rt y), mul_comm (rt x - rt y),
    ← sq_sub_sq, sq, sq]
  exact mulR (k.gap.of_abs_le (abs_abs_sub_abs_le_abs_sub ..)) (recip lo)

end

abbrev rel (p : ℝ) : EE.Rel K K where
  r _ := Twin p
  mono h _ := h
  add := add
  neg := neg
  mul := mul
  zero := same .zero
  one := same .one
  half := same price_half

section
omit [Zoom]
variable {ι A : Type} [Prices A] [Sub A] {v w : ι → A}

theorem proj (k : Twin p v w) (i) : Twin p (v i) (w i) :=
  ⟨k.left.apply i, k.right.apply i, k.gap.apply i⟩

theorem pi (k : ∀ i, Twin p (v i) (w i)) : Twin p v w :=
  ⟨price_pi_iff.mpr (fun i => (k i).left), price_pi_iff.mpr (fun i => (k i).right),
    price_pi_iff.mpr fun i => (k i).gap⟩

end

variable {a b : M}

theorem entries (k : Twin p a b) : (rel p).mat 0 a b :=
  fun i j => ⟨k.left.entry i j, k.right.entry i j, k.gap.entry i j⟩

theorem mat (k : ∀ i j, Twin p (a i j) (b i j)) : Twin p a b :=
  ⟨price_matrix_iff.mpr (fun i j => (k i j).left), price_matrix_iff.mpr (fun i j => (k i j).right),
    price_matrix_iff.mpr fun i j => (k i j).gap⟩

theorem det (k : Twin p a b) : Twin p a.det b.det := (rel p).det k.entries

end Twin

theorem price_det {a : M} (k : Price 0 a) : Price 0 a.det := by
  simpa only [mul_zero] using k.detZ

theorem price_inver {a : M} (k : Price 0 a) (l : Low 0 a.det) : Price 0 a⁻¹ := by
  simpa only [neg_zero, mul_zero, add_zero] using k.matrix_invZ l

theorem Twin.inver {a b : M} (k : Twin p a b) (l : Low 0 a.det) (h : Low 0 b.det) :
    Twin p a⁻¹ b⁻¹ := by
  have u := price_inver k.left l
  have v := price_inver k.right h
  refine ⟨u, v, ?_⟩
  rw [Matrix.inv_sub_inv (by simp [Matrix.isUnit_iff_isUnit_det, l.ne_zero, h.ne_zero])]
  exact matR (matL u (swap k.gap)) v

open Radial.Strip (sq)
namespace Twin

theorem square {a b : M} {c d : V} (k : Twin p a b)
    (l : Low 0 a.det) (h : Low 0 b.det) (m : Twin p c d) :
    Twin p (sq a c) (sq b d) :=
  (rel p).dotProduct (p := 0) (q := 0) m.proj
    ((rel p).mulVec (q := 0) (k.inver l h).entries m.proj)

theorem hit {a b f : M} {d c c' : V} (k : Twin p a b) (m : Twin p c c')
    (l : Low 0 a.det) (h : Low 0 b.det)
    (s : Low 0 (sq a c)) (t : Low 0 (sq b c')) (u : Price 0 f) (v : Price 0 d) :
    Twin p (strike a f d c) (strike b f d c') := by
  have d0 := (k.det.root l h).inv
    (exact_rt ⟨k.det.left, l⟩).low (exact_rt ⟨k.det.right, h⟩).low
  let P := rel p
  exact mat (P.smul_mat (p := 0) ((k.square l h m).inv s t)
    (P.add_mat
      (P.smul_mat (p := 0) d0.neg (P.rev k.entries (k.inver l h).entries
        (P.raise k.entries (same (p := p) u.neg).entries)))
      (P.sym (p := 0) (q := 0) m.proj (same (p := p) v).proj)))

end Twin

theorem strike_scale (a f d c) (x : K) :
    strike a (x • f) (x • d) c = x • strike a f d c := by
  have eq : EE.sym c (x • d) = x • EE.sym c d := by
    ext i j
    simp only [sym_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [strike, strike, ← smul_neg, EE.raise_smul, EE.rev_smul, eq, smul_comm _ x,
    ← smul_add, smul_comm _ x]

theorem Twin.hit_gap {a b f : M} {d c c' : V} (k : Twin p a b) (m : Twin p c c')
    (l : Low 0 a.det) (h : Low 0 b.det)
    (s : Low 0 (sq a c)) (t : Low 0 (sq b c')) (u : Price r f) (v : Price r d) :
    Price (r + p) (strike a f d c - strike b f d c') := by
  have e := ExactPrice.mon r
  have i := e.low.inv
  have g := k.hit m l h s t ((neg_add_cancel r) ▸ i.smul u) ((neg_add_cancel r) ▸ i.smul v)
  have w := e.price.smul g.gap
  rwa [strike_scale, strike_scale, ← smul_sub, smul_inv_smul₀ e.low.ne_zero] at w

variable {g g' : Field4} {y z : V}

/-- Comparison at a pair of points, for bounded jets. -/
structure Like (p : ℝ) (g : Field4) (y : V) (g' : Field4) (z : V) : Prop where
  val : Twin p (g y) (g' z)
  dm' : Twin p (dm g y) (dm g' z)
  dd : Twin p (ddm g y) (ddm g' z)

theorem Like.conn (k : Like p g y g' z) (l : Low 0 (g y).det) (h : Low 0 (g' z).det) :
    Twin p (christ g y) (christ g' z) :=
  .pi fun i => .pi fun j => .pi fun a => (Twin.rel p).christ
    (k.val.inver l h).entries (fun _ => (k.dm'.proj _).entries) i j a

structure Screen {A : Type} [Prices A] [Arcs A] (r p : ℝ) (y : V) (f : V → A) : Prop where
  hol : Hol f (disc r y)
  bound : ∀ z ∈ disc r y, Price p (f z)

namespace Screen
variable {A : Type} [Prices A] [Arcs A] {f : V → A}

theorem holAt (k : Screen r p y f) : HolAt f y := ⟨r, k.hol⟩

theorem price (k : Screen r p y f) : Price p (f y) := k.bound _ mem_disc_self

theorem of_fair (k : FairZ 0 y f) : Screen 0 0 y f :=
  ⟨k.hol, by simpa only [neg_zero] using k.bound⟩

theorem fair (k : Screen 0 0 y f) : FairZ 0 y f :=
  ⟨le_rfl, k.hol, by simpa only [neg_zero] using k.bound⟩

theorem dif [ArcTheory] [AddCommGroup A] [Module K A] [Cart A] (k : Screen r p y f)
    {v} (h : Price 0 v) : Screen r (p - r) y (fun z => difZ f z v) :=
  ⟨k.hol.hol_difZ_const (.disc ..) _, fun _ w => by
    simpa only [zero_add, add_zero] using k.hol.price_difZ_disc k.bound w h⟩

variable {ι : Type} {t : V → ι → A}

theorem apply (k : Screen r p y t) (i) : Screen r p y (fun z => t z i) :=
  ⟨k.hol.apply _, fun _ w => (k.bound _ w).apply _⟩

theorem pi (k : ∀ i, Screen r p y (fun z => t z i)) : Screen r p y t :=
  ⟨hol_pi_iff.mpr fun i => (k i).hol, fun _ w => price_pi_iff.mpr fun i => (k i).bound _ w⟩

theorem entry (k : Screen r p y g) (i j) : Screen r p y (fun z => g z i j) :=
  ⟨k.hol.entryZ .., fun _ w => (k.bound _ w).entry ..⟩

theorem matrix (k : ∀ i j, Screen r p y (fun z => g z i j)) : Screen r p y g :=
  ⟨hol_matrix_iffZ.mpr fun i j => (k i j).hol,
   fun _ w => price_matrix_iff.mpr fun i j => (k i j).bound _ w⟩

variable [ArcTheory]

theorem dv' {v : V → V} (k : Screen r p y v) : Screen r (p - r) y (dv v) :=
  pi fun i => pi fun j => (k.apply j).dif (price_axis i)

theorem dm' (k : Screen r p y g) : Screen r (p - r) y (dm g) :=
  pi fun i => matrix fun j l => (k.entry j l).dif (price_axis i)

theorem dd (k : Screen r p y g) : Screen r (p - r - r) y (ddm g) :=
  pi fun i => pi fun j => ((k.dm'.apply j).dm').apply i

end Screen

theorem price_fair {A : Type} [Prices A] [Arcs A] {f : V → A} (k : FairZ 0 y f) :
    Price 0 (f y) := (Screen.of_fair k).price

variable [ArcTheory]

theorem fair_dm (k : FairZ 0 y g) : FairZ 0 y (dm g) :=
  Screen.fair (by simpa only [sub_zero] using (Screen.of_fair k).dm')

theorem fair_dd (k : FairZ 0 y g) : FairZ 0 y (ddm g) :=
  Screen.fair (by simpa only [sub_zero] using (Screen.of_fair k).dd)

theorem twin_fair {A : Type} [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
    {f : V → A} (k : FairZ 0 y f) (ok : 0 < p) (h : Price p (z - y)) :
    Twin p (f z) (f y) :=
  .make ok.le (price_fair k) (by simpa only [mul_zero, sub_zero] using k.price_sub (h.high ok) h)

theorem like_fair (k : FairZ 0 y g) (ok : 0 < p) (h : Price p (z - y)) :
    Like p g z g y :=
  ⟨twin_fair k ok h, twin_fair (fair_dm k) ok h, twin_fair (fair_dd k) ok h⟩

theorem like_gap [ZoomTheory] {u : ℝ} (ok : 0 ≤ p) (hr : 0 ≤ r) (margin : p ≤ u - r - r)
    (k : FairZ 0 y g') (s : Screen r u y (g - g')) :
    Like p g y g' y := by
  have ghol : HolAt g y := by
    have j : HolAt (g - g' + g') y := s.holAt.add k.holAt
    rwa [sub_add_cancel] at j
  have a := niceM_zoom.mpr ghol
  have b := niceM_zoom.mpr k.holAt
  refine ⟨.make ok (price_fair k) (s.price.mono (by linarith)),
    .make ok (price_fair (fair_dm k)) ?_, .make ok (price_fair (fair_dd k)) ?_⟩
  · rw [← dm_sub a b]
    exact s.dm'.price.mono (by linarith)
  · rw [← ddm_sub a b]
    exact s.dd.price.mono margin

theorem fair_abs {f : V → K} (k : FairZ 0 y f) (l : Low 0 (f y)) :
    FairZ 0 y (fun z => |f z|) := by
  rcases le_total 0 (f y) with e | e
  · exact k.congr (fun _ h => (abs_of_pos (k.pos e l (by simpa using h))).symm)
  · exact k.neg.congr (fun _ h =>
      (abs_of_neg (neg_pos.mp (k.neg.pos (neg_nonneg.mpr e) l.neg (by simpa using h)))).symm)

theorem fair_vol [ElemTheory] (k : FairZ 0 y g) (l : Low 0 (g y).det) : FairZ 0 y (vol g) := by
  have d : FairZ 0 y (fun z => (g z).det) := by simpa only [mul_zero] using k.det
  have m := (fair_abs d l).sqrt l.abs
  rw [mul_zero, add_zero] at m
  exact m

theorem fair_inv (k : FairZ 0 y g) (l : Low 0 (g y).det) :
    FairZ 0 y (fun z => (g z)⁻¹) := by
  simpa only [mul_zero, add_zero] using k.matrix_inv l

abbrev poly (y : V) : EE.Rel K (V → K) where
  r _ _ f := FairZ 0 y f
  mono h _ := h
  add := FairZ.add
  neg := FairZ.neg
  mul {p q a b c d} h k := by
    have u := h.mul k
    rw [add_zero] at u
    exact u
  zero := FairZ.zero
  one := FairZ.one
  half := FairZ.const₀ price_half

theorem fair_conn (k : FairZ 0 y g) (l : Low 0 (g y).det) : FairZ 0 y (christ g) :=
  .pi le_rfl fun i => .pi le_rfl fun j => .pi le_rfl
    ((poly y).christ_pi (p := 0) (u := 0) (dg := 0) (fair_inv k l).entry
      (fun a => ((fair_dm k).apply a).entry) i j)

theorem fair_density [ElemTheory] {c : K} (k : FairZ 0 y g) (l : Low 0 (g y).det) (m : Price 0 c) :
    FairZ 0 y (density c (vol g) g) :=
  .matrix le_rfl
    ((poly y).density_pi (p := 0) (Λ := 0) (μ := 0) (g := 0) (u := 0) (dg := 0) (ddg := 0)
      (FairZ.const₀ m) (fair_vol k l) k.entry (fair_inv k l).entry
      (fun a => ((fair_dm k).apply a).entry)
      (fun a b => (((fair_dd k).apply a).apply b).entry))

theorem price_lie {X : V → V} (k : FairZ 0 y g) (a : Price p (X y)) (b : Price p (dv X y)) :
    Price p (lieDen X g y) := by
  have u := price_fair k
  have v := price_fair (fair_dm k)
  exact price_matrix_iff.mpr fun i j => Price.sum (s := Finset.univ) fun t _ =>
    (((mulR (a.apply t) ((v.apply t).entry i j)).add
      (mulR ((b.apply t).apply t) (u.entry i j))).sub
      (mulR ((b.apply t).apply i) (u.entry t j))).sub
      (mulR ((b.apply t).apply j) (u.entry i t))

/-! ### Taylor estimate

A polynomial bookkeeping relation. On one side two evaluations,
on the other side a value and formal derivative at a nearby base.
The error target on the *difference* is `d+r`, charging `d` on
the difference itself and `r` on the perturbation of base.
-/
section
omit [ArcTheory]

structure Lag (r d : ℝ) (x : DualNumber K) (a : Bool → K) : Prop where
  stay (i) : Twin r (a i) x.fst
  speed : Price d x.snd
  debt : Price (d + r) ((a true - a false) - x.snd)

namespace Lag
variable {x y : DualNumber K} {a b : Bool → K} {d : ℝ}

theorem still (u : K) (k : Price 0 u) : Lag r d (EE.duo u 0) (fun _ => u) :=
  ⟨fun _ => Twin.same k, show Price d (0 : K) from .zero, by
    change Price (d + r) (u - u - 0)
    rw [sub_self, sub_self]
    exact .zero⟩

theorem neg (k : Lag r d x a) : Lag r d (-x) (-a) :=
  ⟨fun i => (k.stay i).neg, k.speed.neg, by
    rw [TrivSqZeroExt.snd_neg, Pi.neg_apply, Pi.neg_apply, ← neg_sub', ← neg_sub']
    exact k.debt.neg⟩

theorem add (k : Lag r d x a) (h : Lag r d y b) : Lag r d (x + y) (a + b) :=
  ⟨fun i => (k.stay i).add (h.stay i), k.speed.add h.speed, by
    rw [TrivSqZeroExt.snd_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_sub_add_comm]
    exact k.debt.add h.debt⟩

theorem mul (k : Lag r d x a) (h : Lag r d y b) : Lag r d (x * y) (a * b) := by
  have f := k.stay true
  have g := h.stay false
  refine ⟨fun i => (k.stay i).mul (h.stay i), ?_, ?_⟩
  · rw [DualNumber.snd_mul]
    exact (mulL f.right h.speed).add (mulR k.speed g.right)
  rw [DualNumber.snd_mul, Pi.mul_apply, Pi.mul_apply]
  convert (((mulL f.left h.debt).add (mulR k.debt g.left)).add (h.speed.mul f.gap)).add
    (k.speed.mul g.gap) using 1
  ring

abbrev rel (r d : ℝ) : EE.Rel (DualNumber K) (Bool → K) where
  r _ := Lag r d
  mono h _ := h
  mul := mul
  neg := neg
  add := add
  zero := still 0 .zero
  one := still 1 .one
  half := still EE.half price_half

theorem known {u v : K} (k : ∀ i, Twin r (a i) u) (s : Price d v)
    (eq : a true - a false = v) : Lag r d (EE.duo u v) a :=
  ⟨k, s, by rw [eq, EE.duo_snd, sub_self]; exact .zero⟩

theorem ignore {u v : K} (k : ∀ i, Twin r (a i) u) (h : 0 ≤ r)
    (s : Price (d + r) v) (gap : Price (d + r) (a true - a false)) :
    Lag r d (EE.duo u v) a :=
  ⟨k, s.mono (le_add_of_nonneg_right h), gap.sub s⟩

theorem matrix {u v : M} {f : Bool → M} (k : ∀ i, Twin r (f i) u) (s : Price d v)
    (eq : f true - f false = v) : (rel r d).mat_pi 0 (EE.duoM u v) f :=
  fun i j => known (fun b => (k b).entries i j) (s.entry i j) (congrArg (fun m => m i j) eq)

end Lag

theorem density_taylor {d : ℝ} (hr : 0 < r) {a : Bool → Field4} {h : Field4} {c : K}
    (hc : Price 0 c) (k : ∀ i, Like r (a i) y g y) (l : Low 0 (g y).det)
    (s : Price (d + r) (h y)) (s₁ : Price d (dm h y)) (s₂ : Price d (ddm h y))
    (eq : a true y - a false y = h y)
    (e₁ : dm (a true) y - dm (a false) y = dm h y)
    (e₂ : ddm (a true) y - ddm (a false) y = ddm h y) :
    Price (d + r) (density c (vol (a true)) (a true) y - density c (vol (a false)) (a false) y
      - linDensity c (vol g) g h y) := by
  have lo i := (k i).val.det.low hr l
  have gap : Twin (d + r) (a true y) (a false y) :=
    ⟨(k true).val.left, (k false).val.left, eq.symm ▸ s⟩
  have u i := (k i).val.inver (lo i) l
  have v i : Twin r (vol (a i) y) (vol g y) := (k i).val.det.root (lo i) l
  have hi := (u true).right
  have dv : Price (d + r) (EE.linVol (vol g y) (g y)⁻¹ (h y)) :=
    mulL (mulL price_half (v true).right) (price_pair hi s)
  have dt : Price (d + r) (EE.linInv (g y)⁻¹ (h y)) :=
    (matR (matL hi s) hi).neg
  have bill : (Lag.rel r d).mat_pi (9 * 0)
      (EE.duoM (density c (vol g) g y) (linDensity c (vol g) g h y))
      (fun i => density c (vol (a i)) (a i) y) := by
    unfold density linDensity
    rw [← EE.density_duo]
    exact (Lag.rel r d).density_pi
      (Lag.still _ hc)
      (Lag.ignore v hr.le dv (gap.det.root (lo _) (lo _)).gap)
      (Lag.matrix (fun i => (k i).val) (s.mono (le_add_of_nonneg_right hr.le)) eq)
      (fun i j => Lag.ignore (fun b => (u b).entries i j) hr.le (dt.entry i j)
        ((gap.inver (lo _) (lo _)).gap.entry i j))
      (fun i => Lag.matrix (fun b => (k b).dm'.proj i) (s₁.apply i) (congrFun e₁ i))
      (fun i j => Lag.matrix (fun b => ((k b).dd.proj i).proj j) ((s₂.apply i).apply j)
        (congrFun (congrFun e₂ i) j))
  exact price_matrix_iff.mpr fun i j => Lag.debt (bill i j)

end

section
omit [ArcTheory]
variable {w w' : V → V}

theorem deform_congr (k : w =ᶠ[nhdsZ y] w') : deform g w y = deform g w' y := by
  have eq : dv w y = dv w' y :=
    funext fun i => funext fun j => difZ_congr (k.fun_comp fun v => v j) _
  unfold deform nablaCov
  rw [eq, here k]

theorem hol_deform {U : Set V}
    (k : Hol (christ g) U) (h : Hol w U) (d : Hol (dv w) U) :
    Hol (deform g w) U := by
  have e i j : Hol (fun z => nablaCov g w z i j) U :=
    ((d.apply i).apply j).sub (Hol.sum fun a _ => (((k.apply a).apply i).apply j).mul (h.apply a))
  exact hol_matrix_iffZ.mpr fun i j => (e i j).add (e j i)

theorem price_deform (k : Price 0 (christ g y)) (h : Price p (w y)) (d : Price p (dv w y)) :
    Price p (deform g w y) := by
  have e i j : Price p (nablaCov g w y i j) :=
    ((d.apply i).apply j).sub (Price.sum fun a _ => mulL (((k.apply a).apply i).apply j) (h.apply a))
  exact price_matrix_iff.mpr fun i j => (e i j).add (e j i)

theorem Screen.narrow {A : Type} [Prices A] [Arcs A] {f : V → A} {u v : ℝ}
    (k : Screen r p y f) (h : r ≤ u) (j : v ≤ p) : Screen u v y f :=
  ⟨k.hol.mono (fun _ m => High.mono m h), fun _ m => (k.bound _ (High.mono m h)).mono j⟩

theorem deformation_lie [ZoomTheory] [EE.Theory] (k : IsMetricAt g y) {X : V → V}
    (x : niceV X y) (eq : X = fun z => (g z)⁻¹ *ᵥ w z) :
    deform g w y = lieCov X g y := by
  rw [k.lieCov_eq x]
  refine deform_congr (w' := fun z => g z *ᵥ X z) ?_
  exact k.eventually.mono fun z hz => by
    change w z = g z *ᵥ X z
    simp only [eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz.det_ne),
      Matrix.one_mulVec]

end

variable {w : V → V}

theorem Screen.deformed (h : Screen r p y w) (k : FairZ 0 y (christ g)) (m : 0 ≤ r) :
    Screen r (p - r) y (deform g w) := by
  have v := (Screen.of_fair k).narrow m le_rfl
  exact ⟨hol_deform v.hol h.hol h.dv'.hol, fun _ a =>
    price_deform (v.bound _ a) ((h.bound _ a).mono (sub_le_self _ m)) (h.dv'.bound _ a)⟩

variable [ZoomTheory] [EE.Theory] [ElemTheory] {c : K}

theorem price_linear_gauge (hg : IsMetricAt g y) (k : FairZ 0 y g) (l : Low 0 (g y).det)
    (d : Price 0 c) (h : Screen r p y w) (m : 0 ≤ r) :
    Price (p - r) (linDensity c (vol g) g (deform g w) y) := by
  let X := fun z => (g z)⁻¹ *ᵥ w z
  have u := (Screen.of_fair (fair_inv k l)).narrow m le_rfl
  have s : Screen r p y X :=
    ⟨u.hol.mulVecZ h.hol, fun _ a => (zero_add p) ▸ (u.bound _ a).mulVec (h.bound _ a)⟩
  have x := niceV_zoom.mpr s.holAt
  have eq : deform g w =ᶠ[nhdsZ y] lieCov X g :=
    (hg.eventually.and x.eventually).mono fun _ a => deformation_lie a.1 a.2 rfl
  have e : linDensity c (vol g) g (deform g w) y = linDensity c (vol g) g (lieCov X g) y := by
    unfold linDensity
    rw [here eq, dm_congr eq, ddm_congr eq]
  rw [e, hg.linDensity_lie _ hg.isVolumeAt x]
  exact price_lie (fair_density k l d) (s.price.mono (sub_le_self _ m)) s.dv'.price

/-- Stability under gauge increment. `g` is the anchor. `r` is a width for
the gauge covector. The closeness of both metrics to anchor through two
derivatives must be at least twice that width; no derivative beyond two
is needed for these metrics. -/
theorem price_gauge (hg : IsMetricAt g y) (k : FairZ 0 y g) (l : Low 0 (g y).det)
    (d : Price 0 c) (h : Screen r p y w) (m : 0 < r) {a b : Field4}
    (a₀ : niceM a y) (b₀ : niceM b y)
    (ha : Like (2 * r) a y g y) (hb : Like (2 * r) b y g y)
    (eq : a - b =ᶠ[nhdsZ y] deform g w) :
    Price (p - r) (density c (vol a) a y - density c (vol b) b y) := by
  let f : Bool → Field4 := fun i => if i then a else b
  have hf : ∀ i, Like (2 * r) (f i) y g y := fun i => by cases i; exact hb; exact ha
  have s := h.deformed (fair_conn k l) m.le
  have e : p - r - r - r + 2 * r = p - r := by ring
  apply dock _ (price_linear_gauge hg k l d h m.le)
  exact (density_taylor (by positivity) d hf l
    (s.price.mono e.le) (s.dm'.price.mono (sub_le_self _ m.le)) s.dd.price (here eq)
    ((dm_sub a₀ b₀).symm.trans (dm_congr eq)) ((ddm_sub a₀ b₀).symm.trans (ddm_congr eq))).mono e.ge

end Estimates

open Radial.Strip (sq)

variable {p : ℝ} {y z : V} {g f : Field4} {e : Port}

theorem hol_pull {U} {b}
    (j : Hol (jac b) U) (k : Hol (g ∘ embed b) U) : Hol (pull b g) U :=
  (j.transposeZ.matMulZ k).matMulZ j

theorem price_pull {b}
    (j : Price 0 (jac b y)) (k : Price p (g (embed b y))) : Price p (pull b g y) :=
  matR (matL j.transposeZ k) j

theorem pull_sub (b g f) : pull b (g - f) = pull b g - pull b f := by
  funext y
  simp only [pull, Pi.sub_apply, mul_sub, sub_mul]

theorem symm_pull {b} (k : (g (embed b y)).IsSymm) : (pull b g y).IsSymm := by
  rw [Matrix.IsSymm, pull, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    k.eq, mul_assoc]

theorem det_pull (b g y) :
    (pull b g y).det = (jac b y).det ^ 2 * (g (embed b y)).det := by
  rw [pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem tiny {u : K} (k : High 0 u) : |u| < 1 / 10 := by
  have := StdPos.one.dust.exceeds k
  linarith

theorem slice {f : K → Field4} {a : K} (k : Hol (Function.uncurry f) (disc 0 (a, y))) :
    Hol (f a) (disc 0 y) ∧ Hol (fun r => f r y) (disc 0 a) :=
  ⟨k.comp ((Hol.const a).pair .id) (fun _ t => high_prod_iff.mpr
      ⟨by change High _ (a - a); simp, t⟩),
   k.comp (Hol.id.pair (Hol.const y)) (fun _ t => high_prod_iff.mpr
      ⟨t, by change High _ (y - y); simp⟩)⟩

namespace Ready

variable (h : e.Ready)
include h

theorem a_high : High 0 e.a := h.a.high h.spin_pos

variable [AxK.Theory]

theorem embed_disc (b) (k : y ∈ e.pad) : Set.MapsTo (embed b) (disc p y) (disc p (embed b y)) := by
  rintro z ⟨_, a, t⟩
  exact ⟨_, a, Gnomon.price_embed_sub b (h.rad_price k).price t⟩

theorem disc_exterior (b) (k : y ∈ e.pad) (m : z ∈ disc 0 y) :
    2.1 ≤ AxK.srad (embed b z) := by
  have t := (abs_lt.mp (tiny (High.apply m 3))).1
  change -(1 / 10) < z 3 - y 3 at t
  have u := (h.radial_bounds k.1).1
  rw [Gnomon.srad_embed b (by linarith)]
  linarith

variable [ArcTheory]

theorem screen_jac (b) (k : y ∈ e.pad) : Screen 0 0 y (jac b) :=
  ⟨Gnomon.hol_jac_embed .., fun _ a => Gnomon.price_jac_embed _
    (dock ((High.price a).apply 3) (h.rad_price k).price)⟩

theorem price_jac (b) (k : y ∈ e.pad) : Price 0 (jac b y) := (h.screen_jac b k).price

theorem det_jac (b) (k : y ∈ e.pad) : ExactPrice 0 (jac b y).det :=
  ⟨price_det (h.price_jac b k), Gnomon.det_low b (h.pad_price k) (h.rad_price k).low⟩

theorem price_inverse (b) (k : y ∈ e.pad) : Price 0 (jac b y)⁻¹ :=
  price_inver (h.price_jac b k) (h.det_jac b k).low

theorem pull_hol {r} {b} (hr : 0 ≤ r) (k : y ∈ e.pad)
    (m : Hol g (disc r (embed b y))) :
    Hol (pull b g) (disc r y) :=
  hol_pull ((h.screen_jac b k).narrow hr le_rfl).hol
    (m.comp ((Gnomon.hol_embed ..).mono (fun _ t => High.mono t hr)) (h.embed_disc b k))

variable [KerrK.Theory]

theorem hol_kerr (b) (k : y ∈ e.pad) {a} (s : High 0 a) :
    Hol (pull b (KerrK.bl a)) (disc 0 y) := by
  apply h.pull_hol le_rfl k
  have m := KerrK.hol_bl (a := a) (by linarith [tiny s]) (h.disc_exterior b k mem_disc_self)
  exact (slice m).1

theorem fair_kerr (b) (k : y ∈ e.pad) {a} (s : High 0 a) :
    FairZ 0 y (pull b (KerrK.bl a)) :=
  Screen.fair ⟨h.hol_kerr b k s, fun _ t =>
    price_pull ((h.screen_jac b k).bound _ t)
      (KerrK.price_bl (by linarith [tiny s]) (h.disc_exterior b k t))⟩

theorem fair_schwarz (b) (k : y ∈ e.pad) : FairZ 0 y (schwarz b) :=
  h.fair_kerr b k .zero

theorem fair_bg (b) (k : y ∈ e.pad) : FairZ 0 y (pull b e.bg) :=
  h.fair_kerr b k h.a_high

omit [AxK.Theory] in
theorem kerr_gap {x} (k : 2.1 ≤ AxK.srad x) : Price e.spin (e.bg x - KerrK.bl 0 x) := by
  have v : FairZ 0 0 (fun r => KerrK.bl r x) := by
    refine ⟨le_rfl, (slice (KerrK.hol_bl (by norm_num) k)).2, fun r a => ?_⟩
    have s : High 0 r := by simpa only [sub_zero] using show High 0 (r - 0) from a
    rw [neg_zero]
    exact KerrK.price_bl (by linarith [tiny s]) k
  have t : Price e.spin (e.a - 0) := by simpa using h.a
  have j := v.price_sub (t.high h.spin_pos) t
  rw [mul_zero, sub_zero] at j
  exact j

end Ready

def stay (e : Port) (b : Bool) := pull b e.anchor

variable [AxK.Theory] [ArcTheory] [KerrK.Theory]

namespace Ready
variable (h : e.Ready)
include h

theorem screen_bg (b) (k : y ∈ e.pad) :
    Screen 0 e.spin y (pull b e.bg - schwarz b) :=
  ⟨(h.fair_bg b k).hol.sub (h.fair_schwarz b k).hol, fun _ a => by
    rw [schwarz, ← pull_sub]
    exact price_pull ((h.screen_jac b k).bound _ a) (h.kerr_gap (h.disc_exterior b k a))⟩

omit [KerrK.Theory] in
theorem hol_stay (b) (k : y ∈ e.pad) : Hol (e.stay b) (disc 0 y) :=
  h.pull_hol le_rfl k (h.anchor_hol (h.slab_embed b k))

theorem screen_stay (b) (k : y ∈ e.pad) :
    Screen 0 e.spin y (e.stay b - schwarz b) :=
  ⟨(h.hol_stay b k).sub (h.fair_schwarz b k).hol, fun z a => by
    have t : Price e.spin ((e.stay b - pull b e.bg) z) := by
      rw [stay, ← pull_sub]
      exact price_pull ((h.screen_jac b k).bound _ a)
        (h.anchor (h.slab_embed b k) _ (h.embed_disc b k a))
    exact chain t ((h.screen_bg b k).bound _ a)⟩

theorem fair_stay (b) (k : y ∈ e.pad) : FairZ 0 y (e.stay b) := by
  have f := ((h.screen_stay b k).narrow le_rfl h.spin_pos.le).fair
  have v : FairZ 0 y (e.stay b - schwarz b + schwarz b) := f.add (h.fair_schwarz b k)
  rwa [sub_add_cancel] at v

end Ready

/-! ### Background checks -/

def center (y : V) := withRad y 3

/-- Regular and with jets near Schwarzschild on cylinder. -/
structure Tuned (e : Port) (b : Bool) (g : Field4) : Prop where
  nice : ∀ y ∈ e.pad, niceM g y
  symm : ∀ y ∈ e.pad, (g y).IsSymm
  near : ∀ y ∈ e.pad, Like e.spin g y (schwarz b) (center y)

section
omit [ArcTheory] [AxK.Theory] [KerrK.Theory]

section
omit [Zoom]
variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {x u v : A}

theorem Twin.symm (k : Twin p x u) : Twin p u x := ⟨k.right, k.left, swap k.gap⟩

theorem Twin.trans (k : Twin p x u) (h : Twin p u v) : Twin p x v :=
  ⟨k.left, h.right, chain k.gap h.gap⟩

end

theorem Like.symm (k : Like p g y f z) : Like p f z g y :=
  ⟨k.val.symm, k.dm'.symm, k.dd.symm⟩

theorem Like.trans {g' x} (k : Like p g y f z) (h : Like p f z g' x) :
    Like p g y g' x :=
  ⟨k.val.trans h.val, k.dm'.trans h.dm', k.dd.trans h.dd⟩

theorem q_center (y) : q (center y) = q y := q_withRad ..

theorem center_three (y) : center y 3 = 3 := rfl

theorem Ready.price_center (h : e.Ready) (k : y ∈ e.pad) : Price e.spin (center y - y) := by
  apply swap
  nth_rw 1 [← withRad_self y]
  rw [center, withRad, withRad, pt_sub, sub_self, sub_self]
  exact price_pt .zero .zero (h.radial_gap k.1)

theorem low_third : Low 0 (1 / 3 : K) := by
  rw [one_div]
  simpa only [neg_zero] using (cost_nat 3).inv.low

end

theorem center_metric (b y) : schwarz b (center y) = shell (q y) := by
  rw [schwarz_center b (center_three _), q_center]

namespace Tuned
variable {b} (g₀ : e.Tuned b g) (h : e.Ready)
include g₀

theorem shell_gap (k : y ∈ e.pad) : Twin e.spin (g y) (shell (q y)) :=
  center_metric b y ▸ (g₀.near y k).val

include h

theorem det (k : y ∈ e.pad) : Low 0 (g y).det :=
  (g₀.shell_gap k).det.low h.spin_pos (exact_shell_det (h.cone_price k.2)).low

theorem conn (k : y ∈ e.pad) :
    Twin e.spin (christ g y) (christ (schwarz b) (center y)) :=
  (g₀.near _ k).conn (g₀.det h k)
    (by rw [center_metric]; exact (exact_shell_det (h.cone_price k.2)).low)

theorem astral_gap (k : y ∈ e.pad) (l i j) :
    Price e.spin (christ g y l (up i) (up j) - astral (q y) i j l) := by
  rw [← q_center y, ← christ_schwarz b (center_three y)]
  exact (((g₀.conn h k).gap.apply l).apply _).apply _

theorem fair : e.Fair g where
  nice := g₀.nice
  symm := g₀.symm
  det _ := g₀.det h
  normal _ k _ m :=
    ((g₀.shell_gap k).square (g₀.det h k) (exact_shell_det (h.cone_price k.2)).low
      (.make h.spin_pos.le price_ray m)).low h.spin_pos (by rw [sq_shell]; exact low_third)
  pay _ k := (g₀.near _ k).val.left
  pay_d _ k := (g₀.near _ k).dm'.left
  pay_dd _ k := (g₀.near _ k).dd.left

theorem pulse_gap (k : y ∈ e.pad) {c d : V} {m : M}
    (a : Price e.spin (c - ray)) (u : Price p m) (v : Price p d) :
    Price (p + e.spin) (pulse (q y) m d - strike (g y) m d c) := by
  rw [← strike_shell]
  exact swap ((g₀.shell_gap k).hit_gap (.make h.spin_pos.le price_ray a) (g₀.det h k)
    (exact_shell_det (h.cone_price k.2)).low ((g₀.fair h).normal _ k _ a)
    (by rw [sq_shell]; exact low_third) u v)

end Tuned

variable [ZoomTheory]

namespace Ready
variable (h : e.Ready)
include h

omit [ZoomTheory] in
theorem like_center (b) (k : y ∈ e.pad) :
    Like e.spin (schwarz b) y (schwarz b) (center y) :=
  (like_fair (h.fair_schwarz b k) h.spin_pos (h.price_center k)).symm

omit [ArcTheory] [ZoomTheory] [AxK.Theory] in
theorem bg_outer {x} (k : x ∈ e.P.slab) : (e.a, x) ∈ KerrK.outer :=
  ⟨(tiny h.a_high).trans (by norm_num), lt_of_le_of_lt (KerrK.rplus_le _) (by linarith [(h.slab_radius k).1])⟩

theorem tuned_bg (b) : e.Tuned b (pull b e.bg) where
  nice _ k := niceM_zoom.mpr (h.fair_bg b k).holAt
  symm _ k := symm_pull (KerrK.metric_bl (h.bg_outer (h.slab_embed b k))).isSymm
  near _ k :=
    (like_gap h.spin_pos.le le_rfl (by simp) (h.fair_schwarz b k)
      (h.screen_bg b k)).trans (h.like_center b k)

theorem tuned_stay (b) : e.Tuned b (e.stay b) where
  nice _ k := niceM_zoom.mpr (h.fair_stay b k).holAt
  symm _ _ := symm_pull (h.anchor_symm _)
  near _ k :=
    (like_gap h.spin_pos.le le_rfl (by simp) (h.fair_schwarz b k)
      (h.screen_stay b k)).trans (h.like_center b k)

theorem metric_stay (b) (k : y ∈ e.pad) : IsMetricAt (e.stay b) y :=
  ⟨(h.tuned_stay b).nice _ k, .of_forall fun _ => symm_pull (h.anchor_symm _),
    ((h.tuned_stay b).det h k).ne_zero⟩

omit [AxK.Theory] [ArcTheory] [KerrK.Theory] [ZoomTheory] in
theorem seed_fit : e.Fit e.seed where
  toWeft := h.seed
  hol := h.seed_hol
  gap := by rw [sub_self]; exact .zero
  broad _ := by rw [sub_self]; exact .const _

end Ready

namespace Fit
variable (m : e.Fit g) (h : e.Ready)
include m h

omit [AxK.Theory] [ArcTheory] [KerrK.Theory] [ZoomTheory] in
theorem anchor_gap : Price (100 * e.W) (g - e.anchor) :=
  chain (m.gap.mono (by linarith [h.W_pos, h.H_room])) h.seed_gap

section
omit [KerrK.Theory] [ZoomTheory]

theorem hol_pull (b) (k : y ∈ e.pad) : Hol (pull b g) (disc e.W y) :=
  h.pull_hol h.W_pos.le k (m.hol _)

theorem screen_pull (b) (k : y ∈ e.pad) :
    Screen e.W (100 * e.W) y (pull b g - e.stay b) :=
  ⟨(m.hol_pull h b k).sub ((h.hol_stay b k).mono (fun _ a => High.mono a h.W_pos.le)),
    fun _ a => by
      rw [stay, ← pull_sub]
      exact price_pull ((h.screen_jac b k).bound _ (High.mono a h.W_pos.le))
        ((m.anchor_gap h).apply _)⟩

end

theorem tuned (b) : e.Tuned b (pull b g) where
  nice _ k := niceM_zoom.mpr ⟨_, m.hol_pull h b k⟩
  symm _ _ := symm_pull (m.symm _)
  near _ k :=
    (like_gap h.spin_pos.le h.W_pos.le (by linarith [h.W_room, h.W_pos])
      (h.fair_stay b k) (m.screen_pull h b k)).trans ((h.tuned_stay b).near _ k)

theorem fair (b) : e.Fair (pull b g) := (m.tuned h b).fair h

theorem metric (b) (k : y ∈ e.pad) : IsMetricAt g (embed b y) where
  nice := niceM_zoom.mpr ⟨_, m.hol _⟩
  eventually_isSymm := .of_forall m.symm
  det_ne := by
    have t := ((m.fair h b).det _ k).ne_zero
    rw [det_pull] at t
    exact right_ne_zero_of_mul t

end Fit

section
omit [KerrK.Theory] [ZoomTheory]

theorem Reg.screen {b} {F R : Type} [Prices F] [Arcs F] [Reps F R] {u : V → F}
    (m : e.Reg b u) (h : e.Ready) (a : ∀ z ∈ e.pad, Price p (u z)) (k : y ∈ e.pad) :
    Screen (e.spin + e.spin) p y u :=
  ⟨(m.hol _ k).mono (h.disc_cell ..), fun _ t =>
    a _ (h.cell_pad b k (h.disc_cell b _ t))⟩

omit [ArcTheory] [AxK.Theory] in
theorem Screen.add {A : Type} [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
    {u v : V → A} {r} (k : Screen r p y u) (h : Screen r p y v) :
    Screen r p y (u + v) :=
  ⟨k.hol.add h.hol, fun _ a => (k.bound _ a).add (h.bound _ a)⟩

end

namespace Fit
variable (m : e.Fit g) (h : e.Ready) {b : Bool}
include m h

theorem changed (k : y ∈ e.pad) {r} (hr : 0 ≤ r) (s : r ≤ e.W)
    (reg : e.Reg b f) (a : ∀ z ∈ e.pad, Price e.H (f z)) :
    niceM (pull b g + f) y ∧ Like r (pull b g + f) y (e.stay b) y := by
  have j := reg.screen h a k
  refine ⟨niceM_zoom.mpr (HolAt.add ⟨_, m.hol_pull h b k⟩ j.holAt), ?_⟩
  apply like_gap (u := 100 * e.W) hr h.W_pos.le (by linarith) (h.fair_stay b k)
  rw [add_sub_right_comm]
  exact (m.screen_pull h b k).add
    (j.narrow (by linarith [h.W_room, h.W_pos]) (by linarith [h.H_room, h.W_pos]))

/-- Pass between two versions of a polar metric update related by
an anchor gauge. -/
theorem switch [EE.Theory] [ElemTheory] (k : y ∈ e.pad) {f' : Field4} {w : V → V}
    (reg : e.Reg b f) (reg' : e.Reg b f')
    (a : ∀ z ∈ e.pad, Price e.H (f z)) (a' : ∀ z ∈ e.pad, Price e.H (f' z))
    (eq : f - f' =ᶠ[nhdsZ y] deform (e.stay b) w)
    (bound : Screen (e.P.T + e.spin) p y w) :
    Price (p - (e.P.T + e.spin))
      (e.vacuum (pull b g + f) y - e.vacuum (pull b g + f') y) := by
  have t := add_pos h.T_pos h.spin_pos
  have s := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) t.le
  have margin : 2 * (e.P.T + e.spin) ≤ e.W := by
    linarith [h.T_le_spin, h.W_room, h.spin_pos]
  obtain ⟨i, j⟩ := m.changed h k s margin reg a
  obtain ⟨i', j'⟩ := m.changed h k s margin reg' a'
  exact price_gauge (h.metric_stay b k) (h.fair_stay b k)
    ((h.tuned_stay b).det h k) h.cosmo bound t i i' j j' (by rwa [add_sub_add_left_eq_sub])

end Fit

end

/-!
# Regularity and change of coordinates

Operations on the sheet class and covariance (including the
divergence critical for the zeroth moment condition). Extension
of metric patches and iteration frame. The last lemma reduces
the solver to one local step: this takes care of passage between
Cartesian and polar estimates, including the gauge.
-/

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

open Filter EE.Spot
variable {e : Port} {b : Bool} {y : V} {p : ℝ}

namespace Reg

section
variable {ι F R : Type} [Arcs F] [Reps F R] {f : V → ι → F}

theorem pi (k : ∀ i, e.Reg b (fun y => f y i)) : e.Reg b f :=
  ⟨.pi fun i => (k i).lifts, fun _ a => hol_pi_iff.mpr fun i => (k i).hol _ a,
    fun a t => funext fun i => (k i).time a t⟩

theorem proj (k : e.Reg b f) (i) : e.Reg b (fun y => f y i) :=
  ⟨k.lifts.apply i, fun _ a => (k.hol _ a).apply _, fun a t => congrFun (k.time a t) i⟩

end

theorem mul {u v : V → K} (k : e.Reg b u) (j : e.Reg b v) :
    e.Reg b (fun y => u y * v y) := k.smul j

theorem sum {ι : Type} [Fintype ι] {f : V → ι → K}
    (k : ∀ i, e.Reg b (fun y => f y i)) :
    e.Reg b (fun y => ∑ i, f y i) :=
  ⟨(LiftsOn.sum (f := fun i y => f y i) fun i _ => (k i).lifts),
    fun _ a => Hol.sum fun i _ => (k i).hol _ a,
    fun a t => Finset.sum_congr rfl fun i _ => (k i).time a t⟩

variable {u v : V → V}

section
variable {m n : ℕ} {g : V → KMat m n}

theorem matrix (k : ∀ i j, e.Reg b (fun y => g y i j)) : e.Reg b g :=
  ⟨.matrix fun i j => (k i j).lifts, fun _ a => hol_matrix_iffZ.mpr fun i j => (k i j).hol _ a,
    fun a t => Matrix.ext fun i j => (k i j).time a t⟩

theorem entry (k : e.Reg b g) (i j) : e.Reg b (fun y => g y i j) :=
  ⟨k.lifts.entry i j, fun _ a => (k.hol _ a).entryZ i j, fun a t => by rw [k.time a t]⟩

theorem transp (k : e.Reg b g) : e.Reg b (fun y => (g y)ᵀ) :=
  matrix fun i j => k.entry j i

theorem mat {l} {f : V → KMat n l} (k : e.Reg b g) (h : e.Reg b f) :
    e.Reg b (fun y => g y * f y) :=
  matrix fun i j => sum fun t => (k.entry i t).mul (h.entry t j)

end

theorem sym (k : e.Reg b u) (j : e.Reg b v) :
    e.Reg b (fun y => EE.sym (u y) (v y)) :=
  matrix fun i a => ((k.proj i).mul (j.proj a)).add ((j.proj i).mul (k.proj a))

variable {g f : Field4}

theorem vec (k : e.Reg b g) (j : e.Reg b u) :
    e.Reg b (fun y => g y *ᵥ u y) :=
  pi fun i => sum fun a => (k.entry i a).mul (j.proj a)

theorem pair (k : e.Reg b g) (h : e.Reg b f) :
    e.Reg b (fun y => EE.pair (g y) (f y)) :=
  sum fun i => sum fun j => (k.entry i j).mul (h.entry i j)

theorem reverse (k : e.Reg b g) (h : e.Reg b f) :
    e.Reg b (fun y => reverse (g y) (f y)) :=
  ((k.mat h).mat k).sub (((const EE.half).mul (k.pair h)).smul k)

theorem det (k : e.Reg b g) : e.Reg b (fun y => (g y).det) where
  lifts := ⟨fun y => (k.lifts.model y).det, fun _ a _ d => (k.lifts.models a d).det⟩
  hol _ a := (k.hol _ a).detZ
  time a t := by rw [k.time a t]

variable [AxK.Theory] [ArcTheory]

theorem inv {s : V → K} (k : e.Reg b s) (h : e.Ready) (l : ∀ y ∈ e.pad, ExactPrice 0 (s y)) :
    e.Reg b (fun y => (s y)⁻¹) :=
  ⟨k.lifts.inv (fun _ a => (l _ a).low.ne_zero),
    fun _ a => (k.hol _ a).inv (fun _ d => l _ (h.cell_pad _ a d)),
    fun a t => by rw [k.time a t]⟩

theorem inverse (k : e.Reg b g) (h : e.Ready) (l : ∀ y ∈ e.pad, ExactPrice 0 (g y).det) :
    e.Reg b (fun y => (g y)⁻¹) where
  lifts := ⟨fun y => (k.lifts.model y)⁻¹, fun _ a _ d =>
    (k.lifts.models a d).inv_mat (l _ a).low.ne_zero⟩
  hol _ a := (k.hol _ a).matrix_invZ (fun _ d => l _ (h.cell_pad _ a d))
  time a t := by rw [k.time a t]

theorem inverse_fair (k : e.Reg b g) (h : e.Ready) (a : e.Fair g) :
    e.Reg b (fun y => (g y)⁻¹) :=
  k.inverse h (fun _ c => ⟨price_det (a.pay _ c), a.det _ c⟩)

variable [TransferTheory] [FilterTheory]

theorem dm' (k : e.Reg b g) (h : e.Ready) : e.Reg b (dm g) :=
  pi fun i => matrix fun j l => (k.entry j l).dif h (axis i)

theorem conn (k : e.Reg b g) (h : e.Ready) (a : e.Fair g) :
    e.Reg b (christ g) := by
  have der i j l := ((k.dm' h).proj i).entry j l
  exact pi fun i => pi fun j => pi fun l => (const EE.half).mul
    (sum fun r => ((k.inverse_fair h a).entry i r).mul
      (((der j l r).add (der l j r)).sub (der r j l)))

theorem gauge (k : e.Reg b g) (k' : e.Reg b f) (h : e.Ready)
    (a : e.Fair g) (a' : e.Fair f) : e.Reg b (DeT.w g f) := by
  have s := (k.conn h a).sub (k'.conn h a')
  exact k.vec (pi fun i => sum fun j => sum fun l =>
    ((k.inverse_fair h a).entry j l).mul (((s.proj i).proj j).proj l))

theorem deformed (k : e.Reg b u) (h : e.Ready)
    (c : e.Reg b (christ g)) : e.Reg b (deform g u) := by
  have s i j : e.Reg b (fun y => nablaCov g u y i j) :=
    ((k.proj j).dif h (axis i)).sub (sum fun l => (((c.proj l).proj i).proj j).mul (k.proj l))
  exact matrix fun i j => (s i j).add (s j i)

end Reg

section
variable {F R : Type} [Arcs F] [Reps F R] {a : KV 2 → F}

theorem disc_q : Set.MapsTo q (disc p y) (disc p (q y)) :=
  fun _ d => high_pi_iff.mpr fun i => High.apply d i.castSucc.succ

omit [Reps F R] in
theorem hol_q (k : Hol a (disc p (q y))) : Hol (fun z => a (q z)) (disc p y) :=
  k.comp (fun _ t _ => arc_q t) disc_q

theorem Ready.reg_q (h : e.Ready) (b) (l : Lifts a) (k : ∀ x, Hol a (disc 0 x)) :
    e.Reg b (fun y => a (q y)) :=
  ⟨l.comp (liftsOn_q .id) (fun _ _ => trivial),
    fun _ _ => (hol_q (k _)).mono (fun _ t => (h.cell_box _ _ t).1.mono h.T_pos.le),
    fun _ _ => by
      have s (t y) : q (AxK.shiftT t y) = q y := by ext i; fin_cases i <;> rfl
      rw [s]⟩

end

variable {f g : Field4}

section
variable [AxK.Theory] [ArcTheory] [KerrK.Theory]

theorem Reg.pulses {d : V → V} (k : e.Reg b f) (j : e.Reg b d) (h : e.Ready) :
    e.Reg b (fun y => pulse (q y) (f y) (d y)) := by
  have v := (h.reg_q b lifts_volt hol_volt).inv h (fun _ a => exact_volt (h.cone_price a.2))
  have m := (h.reg_q b lifts_shell hol_shell).reverse k
  exact (((Reg.const _).mul v).smul m).add ((Reg.const _).smul ((Reg.const ray).sym j))

end

/-! ## In the chart -/

def sizeJac (b) (y) := |(jac b y).det|

/-- Contravariant density in the polar chart. -/
def stress (b) (f : Field4) := Pier.density b f

theorem stress_apply (b f y) :
    stress b f y = sizeJac b y • ((jac b y)⁻¹ * f (embed b y) * ((jac b y)⁻¹)ᵀ) := rfl

theorem stress_symm (k : (f (embed b y)).IsSymm) : (stress b f y).IsSymm := by
  rw [Matrix.IsSymm, stress_apply, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, k.eq, mul_assoc]

theorem stress_add (b f g) : stress b (f + g) = stress b f + stress b g := by
  funext y
  simp only [stress_apply, Pi.add_apply, mul_add, add_mul, smul_add]

theorem stress_sub (b f g) : stress b (f - g) = stress b f - stress b g := by
  funext y
  simp only [stress_apply, Pi.sub_apply, mul_sub, sub_mul, smul_sub]

def needle (e : Port) (b) (g) := DeT.w (pull b g) (pull b e.bg)
def seam (e : Port) (b) (g) := e.needle b g - e.needle b e.seed

/-- Radial derivative of gauge gap (needle = DeTurck, seam =
difference from seed case). -/
def hem (e : Port) (b) (g) := N (e.seam b g)

theorem sizeJac_sign [AxK.Theory] [ArcTheory] (b y) :
    sizeJac b y = sign b * (jac b y).det := by
  have s : 0 ≤ K.sqrt 27 * y 3 ^ 2 * factor (q y) ^ 3 :=
    mul_nonneg (mul_nonneg (K.sqrt_nonneg _) (sq_nonneg _)) (pow_nonneg (Gnomon.factor_pos _).le _)
  rw [sizeJac, jac, Gnomon.det_embed]
  cases b <;> simp only [sign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
    neg_neg, abs_neg, abs_of_nonneg s]

section
variable [AxK.Theory] [ArcTheory]

namespace Ready
variable (h : e.Ready)
include h

theorem reg_jac (b) : e.Reg b (jac b) :=
  ⟨(Gnomon.lifts_jac_embed b).mono (Set.subset_univ _),
    fun _ _ => (Gnomon.hol_jac_embed ..).mono (h.cell_disc ..),
    fun _ _ => Gnomon.jac_embed_shift ..⟩

theorem reg_inverse (b) : e.Reg b (fun y => (jac b y)⁻¹) :=
  (h.reg_jac b).inverse h (fun _ => h.det_jac b)

theorem reg_size (b) : e.Reg b (sizeJac b) := by
  rw [funext (sizeJac_sign b)]
  exact (Reg.const _).mul (h.reg_jac b).det

theorem reg_stress (b) (k : Weft e.P f) : e.Reg b (stress b f) :=
  (h.reg_size b).smul
    (((h.reg_inverse b).mat (h.reg_embed b k.lifts k.arcs k.time)).mat
      (h.reg_inverse b).transp)

theorem reg_pull (b) (k : e.Reg b (f ∘ embed b)) : e.Reg b (pull b f) :=
  ((h.reg_jac b).transp.mat k).mat (h.reg_jac b)

theorem reg_stay (b) : e.Reg b (e.stay b) := by
  refine h.reg_pull _ ⟨?_, ?_, ?_⟩
  · exact h.anchor_lifts.comp ((Gnomon.lifts_embed b).mono (Set.subset_univ _))
      (fun _ _ => trivial)
  · exact fun _ k => ((h.anchor_hol (h.slab_embed b k)).comp
      (Gnomon.hol_embed ..) (h.embed_disc b k)).mono (h.cell_disc ..)
  · intro y _ t; simp only [Function.comp_apply, Gnomon.embed_shift, h.anchor_time]

omit h [AxK.Theory] [ArcTheory] in
private theorem lifts_slice {u : K → Field4} {a} {D : Set (K × V)}
    (m : LiftsOn (Function.uncurry u) D)
    (em : LiftsOn (embed b) e.pad)
    (d : ∀ y ∈ e.pad, (a, embed b y) ∈ D) :
    LiftsOn (u a ∘ embed b) e.pad :=
  m.comp ((LiftsOn.const a).pair em) (fun _ k => d _ k)

theorem reg_bg [KerrK.Theory] (b) : e.Reg b (pull b e.bg) where
  lifts := by
    have m : LiftsOn (Function.uncurry KerrK.bl) KerrK.outer := ⟨_, KerrK.model_bl⟩
    have em := (Gnomon.lifts_embed b).mono (Set.subset_univ e.pad)
    have v : LiftsOn (e.bg ∘ embed b) e.pad :=
      lifts_slice m em (fun _ a => h.bg_outer (h.slab_embed b a))
    exact ((h.reg_jac b).transp.lifts.matMul v).matMul (h.reg_jac b).lifts
  hol _ a := (h.fair_bg b a).hol.mono (h.cell_disc ..)
  time {y} a t := by
    have eq (t) : e.bg (AxK.shiftT t (embed b y)) = e.bg (embed b y) :=
      (KerrK.toric_bl (h.bg_outer (h.slab_embed b a))).time t
    simp only [pull, jac, Gnomon.jac_embed_shift, Gnomon.embed_shift, eq]

end Ready

namespace Fit
variable (m : e.Fit g) (h : e.Ready)
include m h

theorem reg_pull (b) : e.Reg b (pull b g) :=
  h.reg_pull _ (h.reg_embed b m.lifts m.arcs m.time)

variable [KerrK.Theory] [ZoomTheory] [TransferTheory] [FilterTheory]

theorem reg_needle (b) : e.Reg b (e.needle b g) :=
  (m.reg_pull h b).gauge (h.reg_bg b) h (m.fair h b) ((h.tuned_bg b).fair h)

theorem reg_seam (b) : e.Reg b (e.seam b g) :=
  (m.reg_needle h b).sub (h.seed_fit.reg_needle h b)

theorem reg_hem (b) : e.Reg b (e.hem b g) :=
  (m.reg_seam h b).dif h ray

end Fit

namespace Ready
variable (h : e.Ready)
include h

theorem lifts_stress (b) (k : Lifts f) : LiftsOn (stress b f) e.pad :=
  (h.reg_size b).lifts.smul (((h.reg_inverse b).lifts.matMul
    (k.comp ((Gnomon.lifts_embed b).mono (Set.subset_univ _)) (fun _ _ => trivial))).matMul
    (h.reg_inverse b).transp.lifts)

theorem nice_weft (k : Weft e.P f) {x} (a : x ∈ e.P.slab) : niceM f x := by
  obtain ⟨b, t⟩ := h.exists_side a
  have m := (h.reg_embed b k.lifts k.arcs k.time).holAt h (h.pad_coords a t)
  refine niceM_zoom.mpr ((m.comp ⟨0, Gnomon.hol_coords b (h.vertical_low a)⟩).congr ?_)
  exact mem_nhdsZ.mpr ⟨0, fun _ d => congrArg f (Gnomon.embed_coords (h.side_near a t d))⟩

theorem exact_size (b) (a : y ∈ e.pad) : ExactPrice 0 (sizeJac b y) :=
  (h.det_jac b a).abs

theorem unit_jac (b) (a : y ∈ e.pad) : IsUnit (jac b y).det :=
  isUnit_iff_ne_zero.mpr (h.det_jac b a).low.ne_zero

end Ready
end

/-! ## Covariance -/

section

theorem vacuum_congr (e : Port) (k : f =ᶠ[nhdsZ y] g) :
    e.vacuum f y = e.vacuum g y := by
  unfold vacuum density vol
  rw [here k, dm_congr k, ddm_congr k]

theorem gauge_congr (bg) (k : f =ᶠ[nhdsZ y] g) :
    DeT.w f bg =ᶠ[nhdsZ y] DeT.w g bg :=
  (eventually_eventually_nhdsZ k).mono fun _ m => by
    unfold DeT.w christ
    rw [dm_congr m, here m]

theorem sandwich (A B F : M) (h : A * B = 1) :
    A * (B * F * Bᵀ) * Aᵀ = F := by
  rw [← mul_assoc A, ← mul_assoc A, h, mul_assoc, ← Matrix.transpose_mul, h,
    Matrix.transpose_one, mul_one, one_mul]

theorem vecL {A : M} {v : V} (k : Price 0 A) (h : Price p v) : Price p (A *ᵥ v) := by
  simpa only [zero_add] using k.mulVec h

variable [AxK.Theory] [ArcTheory]

namespace Ready
variable (h : e.Ready)
include h

theorem chart (b) (a : y ∈ e.pad) : IsChartAt (embed b) y :=
  ⟨niceV_zoom.mpr ⟨_, Gnomon.hol_embed b y⟩, (h.det_jac b a).low.ne_zero⟩

theorem stress_price (a : y ∈ e.pad) (k : Price p (f (embed b y))) : Price p (stress b f y) :=
  smulL (h.exact_size b a).price (matR (matL (h.price_inverse b a) k)
    (h.price_inverse b a).transposeZ)

theorem stress_revert (a : y ∈ e.pad) (k : Price p (stress b f y)) :
    Price p (f (embed b y)) := by
  have l := (h.exact_size b a).low
  have u := h.price_jac b a
  have w := smulL (recip l) (matR (matL u k) u.transposeZ)
  rwa [stress_apply, Matrix.mul_smul, Matrix.smul_mul, sandwich _ _ _
    (Matrix.mul_nonsing_inv _ (h.unit_jac b a)), inv_smul_smul₀ l.ne_zero] at w

end Ready

theorem stress_signed (b f) : stress b f = fun y => sign b • pullDen (embed b) f y := by
  funext y
  rw [stress_apply, sizeJac_sign, mul_smul]
  rfl

variable [ZoomTheory] [KerrK.Theory]
namespace Fit
variable (m : e.Fit g) (h : e.Ready)
include m h

section
variable [EE.Theory]

theorem div_stress (k : Weft e.P f) (b) (a : y ∈ e.pad) :
    divDen (pull b g) (stress b f) y =
      sizeJac b y • ((jac b y)⁻¹ *ᵥ divDen g f (embed b y)) := by
  have c := h.chart b a
  have t := h.nice_weft k (h.slab_embed b a)
  have d : divDen (pull b g) (pullDen (embed b) f) y =
      (jac b y).det • ((jac b y)⁻¹ *ᵥ divDen g f (embed b y)) :=
    c.divDen_pull (m.metric h b a) t
  rw [stress_signed, (divDen_linear _).smul _ (nice_pullDen c t), d, sizeJac_sign, mul_smul]

theorem div_price (k : Weft e.P f) (a : y ∈ e.pad)
    (q : Price p (divDen g f (embed b y))) :
    Price p (divDen (pull b g) (stress b f) y) := by
  rw [m.div_stress h k b a]
  exact smulL (h.exact_size b a).price (vecL (h.price_inverse b a) q)

theorem vacuum_pull (b) (a : y ∈ e.pad) :
    e.vacuum (pull b g) y = stress b (e.vacuum g) y := by
  have d : jac b y * e.vacuum (pull b g) y * (jac b y)ᵀ =
      sizeJac b y • e.vacuum g (embed b y) :=
    (h.chart b a).density_push (m.metric h b a) e.cosmo (vol g)
      (ν := vol (EE.Spot.pull (embed b) g)) (sizeJac b y) vol_pull
  rw [stress_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, ← d,
    sandwich _ _ _ (Matrix.nonsing_inv_mul _ (h.unit_jac b a))]

end

theorem needle_pull [Ell.GaugeTheory] (b) (a : y ∈ e.pad) :
    e.needle b g y = (jac b y)ᵀ *ᵥ DeT.w g e.bg (embed b y) :=
  ((h.chart b a).reduced (m.metric h b a) .rfl).w_pull
    (KerrK.metric_bl (h.bg_outer (h.slab_embed b a))) .rfl

theorem seam_price [Ell.GaugeTheory] (a : y ∈ e.pad) (k : Price p (e.seam b g y)) :
    Price p (e.gauge g (embed b y)) := by
  have j := h.price_inverse b a
  unfold seam at k
  rw [Pi.sub_apply, m.needle_pull h b a, h.seed_fit.needle_pull h b a, ← Matrix.mulVec_sub] at k
  have d := vecL j.transposeZ k
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (h.unit_jac b a),
    Matrix.transpose_one, Matrix.one_mulVec] at d
  exact d

variable {g' : Field4} (m' : e.Fit g')
include m'

theorem update_vacuum [EE.Theory] (a : y ∈ e.pad)
    {u : Field4} (eq : u =ᶠ[nhdsZ y] pull b g')
    (k : Price p (e.vacuum u y - e.vacuum (pull b g) y + stress b f y)) :
    Price p ((e.vacuum g' - e.vacuum g + f) (embed b y)) := by
  apply h.stress_revert a
  rw [stress_add, stress_sub, Pi.add_apply, Pi.sub_apply,
    ← m'.vacuum_pull h b a, ← m.vacuum_pull h b a, ← vacuum_congr _ eq]
  exact k

theorem update_hem [TransferTheory] [FilterTheory] (a : y ∈ e.pad)
    {u : Field4} (eq : u =ᶠ[nhdsZ y] pull b g') :
    e.hem b g' y =
      N (DeT.w u (pull b e.bg) - e.needle b g) y + e.hem b g y := by
  have v : DeT.w u (pull b e.bg) - e.needle b g =ᶠ[nhdsZ y] e.seam b g' - e.seam b g := by
    unfold seam
    rw [sub_sub_sub_cancel_right]
    exact (gauge_congr _ eq).sub .rfl
  rw [N, difZ_congr v]
  unfold hem N
  exact (sub_eq_iff_eq_add.mp
    (((m'.reg_seam h b).holAt h a).difZ_sub ((m.reg_seam h b).holAt h a) ray).symm)

end Fit
end

/-! ## Extend the supported corrections -/

section
variable {A B F R : Type} [Reps A B] [Reps F R] [Zero F] {U : Set A} {u : A → F}

theorem lifts_cut {v : A → K} {l r : K}
    (gap : l < r) (lift : LiftsOn v U)
    (small : ∀ x ∈ U, l < v x → u x = 0)
    (good : LiftsOn u {x ∈ U | v x < r}) :
    LiftsOn u U :=
  LiftsOn.glue₂ (.lt lift (.const r)) (.lt (.const l) lift)
    (fun x _ => (lt_or_ge (v x) r).imp_right (lt_of_lt_of_le gap))
    good ((LiftsOn.const 0).congr (fun x a => (small x a.1 a.2).symm))

end

def radius₂ (x : KV 2) : K := x ⬝ᵥ x
def core₂ (e : Port) : K := (0.34 * e.P.p) ^ 2

theorem lifts_radius₂ : Lifts radius₂ :=
  LiftsOn.sum (s := Finset.univ) (f := fun i (x : KV 2) => x i * x i)
    fun i _ => (LiftsOn.id.apply i).mul (.apply .id i)

namespace Ready
variable (h : e.Ready)
include h

theorem radial_gap₂ : e.core₂ < (0.4 * e.P.p) ^ 2 :=
  pow_lt_pow_left₀ (by linarith [h.pStd.pos]) (by linarith [h.pStd.pos]) (by decide)

variable {F R : Type} [Reps F R] [Zero F]

theorem lifts_cone {u : KV 2 → F}
    (l : LiftsOn u e.cone)
    (k : ∀ x ∈ e.cone, e.core₂ < radius₂ x → u x = 0) :
    Lifts (e.cone.indicator u) := by
  refine lifts_cut h.radial_gap₂ lifts_radius₂ (fun x _ d => ?_) ?_
  · exact Set.indicator_apply_eq_zero.mpr (fun a => k x a d)
  · exact (l.congr (fun _ a => (Set.indicator_of_mem a _).symm)).mono
      (fun _ a => h.cone_of_dot a.2.le)

theorem lifts_pad {u : V → F}
    (l : LiftsOn u e.pad)
    (k : ∀ y ∈ e.pad, e.core₂ < radius₂ (q y) ∨ y ∈ e.rim → u y = 0) :
    Lifts (e.pad.indicator u) := by
  refine lifts_cut h.radial_gap₂
    (lifts_radius₂.comp (liftsOn_q .id) (fun _ _ => trivial))
    (fun y _ d => Set.indicator_apply_eq_zero.mpr (fun a => k y a (.inl d))) ?_
  refine lifts_cut (show 0.604 * e.P.ep < 0.605 * e.P.ep by linarith [h.epStd.pos])
    (((e.lifts_r.sub (.const rp)).abs).mono (Set.subset_univ _))
    (fun y _ d => Set.indicator_apply_eq_zero.mpr (fun a => k y a (.inr d))) ?_
  exact (l.congr (fun _ a => (Set.indicator_of_mem a _).symm)).mono
    (fun _ a => ⟨LEstd.of_le a.2.le, h.cone_of_dot a.1.2.le⟩)

end Ready

def returnLeg (e : Port) (b : Bool) (f : Field4) : Field4 :=
  e.pad.indicator fun y => ((jac b y)⁻¹)ᵀ * f y * (jac b y)⁻¹

/-- Extend patches from two polar charts by zero. -/
noncomputable def stitch (e : Port) (f : Bool → Field4) : Field4 := by
  classical
  exact fun x => if x ∈ e.P.slab then
      (if 0 < x 3 then e.returnLeg false (f false) (coords false x)
        else e.returnLeg true (f true) (coords true x))
    else 0

variable {t : Turn}

/-- Field on a chart pad with constraints including support.
Used for various densities or metric corrections; `p` is a price
and `t` controls depth. -/
structure Piece (e : Port) (b : Bool) (t : Turn) (p : ℝ) (f : Field4) : Prop where
  reg : e.Reg b f
  zero : ∀ y ∈ e.shelf b t, f y = 0
  cap : ∀ y ∈ e.pad, e.core₂ < radius₂ (q y) → f y = 0
  symm : ∀ y ∈ e.pad, (f y).IsSymm
  price : ∀ y ∈ e.pad, Price p (f y)

namespace Ready
variable {F : Bool → Field4} {x : V}

theorem stitch_zero (k : x ∉ e.P.slab) : e.stitch F x = 0 := dite_eq_right k

theorem stitch_support : Function.support (e.stitch F) ⊆ e.P.slab :=
  fun _ m => by_contra fun k => m (stitch_zero k)

variable [AxK.Theory] (h : e.Ready)
include h

theorem stitch_side (F : Bool → Field4) (k : 0 < isom b x 3) :
    e.stitch F x = e.returnLeg b (F b) (coords b x) := by
  by_cases a : x ∈ e.P.slab
  · rw [stitch, ite_eq_left a]
    cases b
    · exact ite_eq_left k
    · exact ite_eq_right (not_lt.mpr (neg_pos.mp k).le)
  · rw [stitch_zero a]
    have t : coords b x ∉ e.pad :=
      fun m => a ((Gnomon.embed_coords k) ▸ h.slab_embed b m)
    exact (Set.indicator_of_notMem t _).symm

theorem stitch_embed (F : Bool → Field4) (b) (a : y ∈ e.pad) :
    e.stitch F (embed b y) = ((jac b y)⁻¹)ᵀ * F b y * (jac b y)⁻¹ := by
  rw [h.stitch_side _ (isom_embed_pos b (h.rad_pos a)), Gnomon.coords_embed b (h.rad_pos a)]
  exact Set.indicator_of_mem a _

variable [ArcTheory]

theorem pull_stitch (F : Bool → Field4) (b) (a : y ∈ e.pad) :
    pull b (e.stitch F) y = F b y := by
  rw [pull, h.stitch_embed _ _ a, mul_assoc _ _ (jac b y), mul_assoc _ _ (jac b y),
    Matrix.nonsing_inv_mul _ (h.unit_jac b a), mul_one,
    ← mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (h.unit_jac b a),
    Matrix.transpose_one, one_mul]

theorem stitch_germ (F : Bool → Field4) (g) (b) (a : y ∈ e.pad) :
    pull b g + F b =ᶠ[nhdsZ y] pull b (g + e.stitch F) := by
  refine (h.wide_pad.near a).mono (fun z k => ?_)
  rw [Set.mem_ofPred_eq, Pi.add_apply, ← h.pull_stitch F b k]
  simp only [pull, Pi.add_apply, mul_add, add_mul]

variable (m : ∀ b, e.Piece b t p (F b))
include m

theorem reg_leg (b) : e.Reg b (fun y => ((jac b y)⁻¹)ᵀ * F b y * (jac b y)⁻¹) :=
  ((h.reg_inverse b).transp.mat (m b).reg).mat (h.reg_inverse b)

theorem reg_stitch (b) : e.Reg b (fun y => e.stitch F (embed b y)) :=
  (h.reg_leg m b).congr h (fun _ a => (h.stitch_embed F b a).symm)

theorem lifts_leg (b) : Lifts (e.returnLeg b (F b)) := by
  refine h.lifts_pad (h.reg_leg m b).lifts (fun y a d => ?_)
  have z : F b y = 0 := d.elim ((m b).cap _ a) (fun t => (m b).zero _ (h.shelf_rim a t))
  rw [z, mul_zero, zero_mul]

theorem lifts_stitch : Lifts (e.stitch F) := by
  have side (b) : LiftsOn (e.stitch F) {x | 0 < isom b x 3} := by
    refine ((h.lifts_leg m b).comp ((Gnomon.lifts_coords b).mono ?_) (fun _ _ => trivial)).congr
      (fun _ k => (h.stitch_side F k).symm)
    intro x hx
    cases b
    · exact ne_of_gt hx
    · exact ne_of_lt (neg_pos.mp hx)
  refine lifts_cut (v := fun x => -|x 3|) (l := -1) (r := 0) (by norm_num)
    (LiftsOn.id.apply 3).abs.neg (fun x _ d => stitch_zero ?_) ?_
  · intro a
    linarith [h.slab_vertical a]
  · exact LiftsOn.glue₂ (.lt (LiftsOn.id.apply 3) (.const 0)) (.lt (.const 0) (LiftsOn.id.apply 3))
      (fun _ a => lt_or_gt_of_ne (abs_pos.mp (neg_lt_zero.mp a.2)))
      ((side true).mono (fun _ a => neg_pos.mpr a.2))
      ((side false).mono (fun _ a => a.2))

theorem price_stitch : Price p (e.stitch F) := by
  refine price_pi_iff.mpr fun x => ?_
  by_cases a : x ∈ e.P.slab
  · obtain ⟨b, y, d, rfl⟩ := h.exists_embed a
    rw [h.stitch_embed _ _ d]
    exact matR (matL (h.price_inverse b d).transposeZ ((m b).price _ d)) (h.price_inverse b d)
  · rw [stitch_zero a]
    exact .zero

omit [ArcTheory] in
theorem support_stitch : Function.support (e.stitch F) ⊆ e.P.behind (cost t) := by
  intro x k
  obtain ⟨b, y, d, rfl⟩ := h.exists_embed (stitch_support k)
  by_contra j
  have a : y ∈ e.shelf b t := ⟨d, Pier.cold_of_not (stitch_support k) j⟩
  exact k (by rw [h.stitch_embed _ _ d, (m b).zero _ a, mul_zero, zero_mul])

theorem weft_stitch : Weft e.P (e.stitch F) where
  lifts := h.lifts_stitch m
  symm x := by
    by_cases a : x ∈ e.P.slab
    · obtain ⟨b, y, d, rfl⟩ := h.exists_embed a
      rw [h.stitch_embed _ _ d, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, ((m b).symm _ d).eq, mul_assoc]
    · rw [stitch_zero a]
      exact Matrix.isSymm_zero
  time x t := by
    by_cases a : x ∈ e.P.slab
    · obtain ⟨b, y, d, rfl⟩ := h.exists_embed a
      have j := (h.reg_stitch m b).time d (t / (sign b * K.sqrt 27))
      have s : sign b ≠ 0 := by cases b <;> simp [sign]
      rwa [Gnomon.embed_shift, mul_div_cancel₀ _ (mul_ne_zero s Gnomon.root_ne)] at j
    · refine (stitch_zero (fun i => a ?_)).trans (stitch_zero a).symm
      have z := Pier.slab_shift i (-t)
      rwa [← AxK.shiftT_add, neg_add_cancel, AxK.shiftT_zero] at z
  arcs := h.on_probes stitch_support (h.reg_stitch m)

theorem fit_stitch (fee : e.H ≤ p) (k : e.Fit g) : e.Fit (g + e.stitch F) where
  lifts := k.lifts.add (h.lifts_stitch m)
  symm x := (k.symm x).add ((h.weft_stitch m).symm x)
  time x t := by rw [Pi.add_apply, Pi.add_apply, k.time, (h.weft_stitch m).time]
  arcs := by
    intro w a
    exact (k.arcs w a).add ((h.weft_stitch m).arcs w a)
  hol x := (k.hol x).add ((h.broad stitch_support (h.reg_stitch m) x).mono
    (fun _ a => h.disc_cart _ _ (High.mono a (by linarith [h.W_room, h.spin_pos]))))
  gap := by
    rw [add_sub_right_comm]
    exact k.gap.add ((h.price_stitch m).mono fee)
  broad x := by
    rw [add_sub_right_comm]
    exact (k.broad x).add (h.broad stitch_support (h.reg_stitch m) x)

end Ready

/-! ## Iteration framework -/

/-- The iteration invariant for a metric `g` and error density `f`
(Cartesian). Charge `f` in the hall and `hem` on corresponding
arms. At exit, gauge accuracy follows by integration; see
`Kept.bridge`. -/
structure Kept (e : Port) (s : Turn) (p : ℝ) (g f : Field4) : Prop where
  fit : e.Fit g
  support : Function.support (g - e.seed) ⊆ e.P.behind (cost s)
  equation : ∀ x ∈ e.P.hall (score s), Price p (f x)
  hem (b : Bool) : ∀ y ∈ e.aisle b s ∩ e.arm s, Price p (e.hem b g y)

/-- Also granted: divergence and good exterior errors at better accuracy. -/
structure Funded (e : Port) (s : Turn) (p : ℝ) (g f : Field4) : Prop
    extends Kept e s p g f where
  cap : p ≤ 225 * e.cap
  weft : Weft e.P f
  div : ∀ x ∈ e.P.hall (score s), Price (p + 1e20 * e.boost) (divDen g f x)
  exterior (t : Turn) : s < t →
    ∀ x ∈ e.P.hall 17 ∩ e.P.cold (cost t), Price (300 * e.cap) (f x)

variable {I : Type} {F : I → Field4 → Field4} {i : I} {s : Turn}

theorem Authority.fund (a : e.Authority F) (k : e.Kept s p g (F i g)) (c : p ≤ 225 * e.cap) :
    e.Funded s p g (F i g) where
  toKept := k
  cap := c
  weft := a.reg i k.fit
  div := a.recovery i k.fit (score_lo _) (score_hi _) c k.equation
  exterior t d := a.exterior i k.fit k.support ((by norm_num : (0.33 : ℝ) ≤ 0.35).trans (cost_lo t))
    (cost_lt d) (cost_lo _) (cost_hi _)

namespace Kept

theorem weaken {f' : Field4} {r} (k : e.Kept s p g f) (m : r ≤ p)
    (d : ∀ x ∈ e.P.hall 17, Price r (f' x - f x)) :
    e.Kept s r g f' where
  fit := k.fit
  support := k.support
  equation x a := dock (d _ (Pier.hall_mono (score_hi _) a)) ((k.equation x a).mono m)
  hem b y a := (k.hem b y a).mono m

theorem seed (h : e.Ready) (s) (a : e.Prepared f) :
    e.Kept s e.H e.seed f where
  fit := h.seed_fit
  support := by simp
  equation x k := a.bound x (Pier.hall_mono (score_hi _) k)
  hem b y _ := by
    rw [Port.hem, seam, sub_self]
    have z : N (0 : V → V) y = 0 := difZ_const 0 _ _
    rw [z]
    exact .zero

variable [AxK.Theory] (k : e.Kept s p g f) (h : e.Ready)
include k h

theorem off (d : s < t) (m : y ∈ e.shelf b t) :
    e.seam b g =ᶠ[nhdsZ y] 0 := by
  have eq : pull b g =ᶠ[nhdsZ y] pull b e.seed := by
    refine mem_nhdsZ.mpr ⟨e.P.T + e.spin, fun z nz => ?_⟩
    have c := h.shelf_near m (h.disc_box _ _ nz)
    have v : g (embed b z) = e.seed (embed b z) :=
      by_contra fun u => Pier.cold_not_behind c.2 (cost_lt d) (k.support (sub_ne_zero.mpr u))
    change pull b g z = pull b e.seed z
    rw [pull, pull, v]
  exact (gauge_congr (pull b e.bg) eq).mono (fun _ m => sub_eq_zero.mpr m)

theorem off_hem (d : s < t) (m : y ∈ e.shelf b t) : e.hem b g y = 0 :=
  (difZ_congr (k.off h d m) ray).trans (difZ_const 0 _ _)

variable [ArcTheory] [TransferTheory] [FilterTheory] [ZoomTheory] [KerrK.Theory]
  [IntegrationTheory]

theorem seam_price (m : y ∈ e.aisle b s ∩ e.arm s) : Price p (e.seam b g y) := by
  obtain ⟨γ, u, l, r, endpt, path, dif, c⟩ := h.reaches_arm.segment h m
  obtain ⟨t, d⟩ := exists_gt s
  have z := here (k.off h d (h.shelf_rim (b := b) (path ⟨le_rfl, zero_le_one⟩).1.1 r))
  have reg := k.fit.reg_seam h b
  have a : LiftsOn (fun x => e.seam b g (γ x)) (Set.Icc 0 1) :=
    reg.lifts.comp (l.mono (Set.subset_univ _)) (fun _ v => (path v).1.1)
  have derivative x (v : x ∈ Set.Ioo (0 : K) 1) :
      HasDifZ (fun w => e.seam b g (γ w)) x 1 (u • e.hem b g (γ x)) := by
    have loc := reg.holAt h (path ⟨v.1.le, v.2.le⟩).1.1
    have j := (dif x).comp loc
    rw [loc.difZ_dir_smul] at j
    exact j
  refine price_pi_iff.mpr fun i => ?_
  obtain ⟨x, v, eq⟩ := mean_valueZ (f' := fun x => (u • e.hem b g (γ x)) i)
    zero_lt_one (a.apply i) (fun x v => (derivative x v).apply i)
  rw [endpt, z, Pi.zero_apply, Pi.zero_apply, sub_zero, sub_zero, mul_one] at eq
  rw [eq]
  exact (smulL (c.mono h.spin_pos.le) (k.hem b _ (path ⟨v.1.le, v.2.le⟩))).apply i

theorem bridge [Ell.GaugeTheory] (ok : 200 * e.cap ≤ p) : e.Bridge g f where
  toFit := k.fit
  support := k.support.trans (Pier.behind_mono (cost_lo s))
  equation x m := (k.equation _ (Pier.hall_mono (score_lo s) m)).mono ok
  arms x m r := by
    obtain ⟨b, y, a, rfl⟩ := h.exists_embed m.1
    rw [h.R_embed b a] at r
    exact (k.fit.seam_price h a (k.seam_price h
      ⟨⟨a, Pier.hall_mono (score_lo s) m⟩, h.cuff_waist r⟩)).mono ok

end Kept

/-- A bill for one patch in chart `b`: goals local to the shrinking
aisle, measured before recomputing loads. -/
structure Patch (e : Port) (b : Bool) (t : Turn) (p : ℝ) (g f u : Field4) : Prop
    extends Piece e b t p u where
  accuracy : ∀ y ∈ e.aisle b t, Price (p + e.G)
    (e.vacuum (pull b g + u) y - e.vacuum (pull b g) y + stress b f y)
  gauge : ∀ y ∈ e.aisle b t ∩ e.arm t, Price (p + e.G)
    (N (DeT.w (pull b g + u) (pull b e.bg) - e.needle b g) y + e.hem b g y)

section
variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory] [ZoomTheory]
  [KerrK.Theory] [EE.Theory]

theorem Authority.advance (a : e.Authority F) (h : e.Ready)
    (st : s < t) (lo : e.H ≤ p) (hi : p ≤ 225 * e.cap)
    {r} (k : e.Kept s r g (F i g))
    (doable : ∀ b, ∃ u, e.Patch b t p g (F i g) u) :
    ∃ g', e.Kept t (p + e.G) g' (F i g') := by
  choose D m using doable
  let g' := g + e.stitch D
  have pieces b := (m b).toPiece
  have fit : e.Fit g' := h.fit_stitch pieces lo k.fit
  refine ⟨g', fit, ?_, ?_, ?_⟩
  · rw [show g' - e.seed = (g - e.seed) + e.stitch D from add_sub_right_comm ..]
    exact Function.support_add _ _ |>.trans (Set.union_subset
      (k.support.trans (Pier.behind_mono (cost_lt st).le)) (h.support_stitch pieces))
  · intro x d
    obtain ⟨b, y, z, rfl⟩ := h.exists_embed d.1
    have paid := k.fit.update_vacuum h fit z (h.stitch_germ D g b z) ((m b).accuracy _ ⟨z, d⟩)
    have cheap : Price p (g' - g) := by
      simpa only [g', add_sub_cancel_left] using h.price_stitch pieces
    have stamp := a.stability i k.fit fit hi cheap
    rw [show F i g' - e.vacuum g' - (F i g - e.vacuum g) =
      F i g' - (e.vacuum g' - e.vacuum g + F i g) by abel] at stamp
    exact dock (stamp.apply _) paid
  · intro b y d
    rw [k.fit.update_hem h fit d.1.1 (h.stitch_germ D g b d.1.1)]
    exact (m b).gauge _ d

end

variable [AxK.Theory] [ArcTheory] [TransferTheory] [FilterTheory] [ZoomTheory]
  [KerrK.Theory] [EE.Theory] [IntegrationTheory] [Ell.GaugeTheory]

/-- Reduction to one step: change the controls (allowing a small
loss), and solve two independent local patch problems. The initial
step with prepared moments is included. -/
theorem Authority.finish (a : e.Authority F) (h : e.Ready)
    (step : ∀ {s t : Turn} {p i g}, s < t → e.H ≤ p →
      e.Funded s p g (F i g) →
      ((p = e.H ∧ e.Prepared (F i g)) ∨ e.H + e.G ≤ p) →
      ∃ i', e.Kept s (p - e.G / 100) g (F i' g) ∧
        ∀ b, ∃ u, e.Patch b t p g (F i' g) u) :
    ∃ i g, e.Bridge g (F i g) := by
  by_contra no
  let S := {p : ℝ | e.H ≤ p ∧ ∃ s i g, e.Kept s p g (F i g) ∧
    ((p = e.H ∧ e.Prepared (F i g)) ∨ e.H + e.G ≤ p)}
  have start : S.Nonempty := by
    obtain ⟨i, m⟩ := a.start
    let s : Turn := ⟨1 / 2, by constructor <;> norm_num⟩
    exact ⟨_, le_rfl, s, i, _, Kept.seed h s m, Or.inl ⟨rfl, m⟩⟩
  have cap : 225 * e.cap ∈ upperBounds S := by
    rintro p ⟨-, s, i, g, k, -⟩
    by_contra! bad
    exact no ⟨i, g, k.bridge h (by linarith [h.H_pos, h.cap_room])⟩
  obtain ⟨p, v, tight⟩ := exists_lt_of_lt_csSup start (sub_lt_self _ h.G_pos)
  have hi := cap v
  obtain ⟨lo, s, i, g, k, m⟩ := v
  obtain ⟨t, d⟩ := exists_gt s
  obtain ⟨i', k', w⟩ := step d lo (a.fund k hi) m
  obtain ⟨g', ok⟩ := a.advance h d lo hi k' w
  have v' : p + e.G ∈ S :=
    ⟨le_add_of_le_of_nonneg lo h.G_pos.le, t, i', g', ok, .inr (add_le_add lo le_rfl)⟩
  exact not_lt_of_ge (le_csSup ⟨_, cap⟩ v') (sub_lt_iff_lt_add.mp tight)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Port
