module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue.Ray
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Estimates for the meridian test

Some bookkeeping of comparisons on bounded sets, then estimates
for the meridian rate, then the diagonal argument completing Factory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped FilterAll RealArith

open Ultra Filter Topology Finset
open scoped Real

/-! ## Order shorthand -/

section

variable {x y z w : Hy ℝ}

theorem via (h : x ≲ z) (e : Ev (y = x)) : y ≲ z := Bound.trans (.of_ev_eq e) h

theorem target_eq (h : x ≲ z) (e : Ev (z = w)) : x ≲ w := h.trans (.of_ev_eq e)

theorem both_eq (h : x ≲ z) (e : Ev (y = x)) (f : Ev (z = w)) : y ≲ w :=
  via (target_eq h f) e

theorem ml (h : x ≲ 1) (k : y ≲ z) : x*y ≲ z :=
  target_eq (h.mul k) (filter_all _ => one_mul _)

theorem mr (h : x ≲ z) (k : y ≲ 1) : x*y ≲ z :=
  target_eq (h.mul k) (filter_all _ => mul_one _)

theorem sqb (h : x ≲ 1) : x^2 ≲ 1 := target_eq (h.pow 2) (filter_all _ => one_pow _)

theorem nonzero (h : 1 ≲ x) : Ev (x ≠ 0) := h.nz (filter_all _ => one_ne_zero)

theorem invb (h : 1 ≲ x) : x⁻¹ ≲ 1 :=
  target_eq (h.inv_rev (filter_all _ => one_ne_zero)) (filter_all _ => inv_one)

theorem divb (h : x ≲ z) (k : 1 ≲ y) : x/y ≲ z :=
  via (mr h (invb k)) (filter_all _ => div_eq_mul_inv ..)

theorem cm (h : x*y ≲ z) (k : 1 ≲ x) : y ≲ z :=
  via (ml (invb k) h) (filter_all _ => (inv_mul_cancel_left₀ ¡(nonzero k) _).symm)

theorem dom (h : Ev (|x| ≤ y)) : x ≲ y :=
  .of_abs_le (filter_all _ => (¡h).trans (le_abs_self _))

theorem nz_const {a : ℝ} (p : a ≠ 0) : 1 ≲ a :=
  via ((Bound.refl a).const_mul a⁻¹) (filter_all _ => (inv_mul_cancel₀ p).symm)

theorem above {a : ℝ} (p : 0 < a) (h : Ev (a ≤ x)) : 1 ≲ x :=
  (nz_const p.ne').trans (Bound.of_le (filter_all _ => p.le) h)

theorem no_sq (h : x^2 ≲ y^2) : x ≲ y := by
  by_contra k
  have s : y ≺ x := k
  exact (s.mul s) (by simpa only [sq] using h)

theorem root_compare (h : Ev (x^2 ≤ y^2)) : x ≲ y :=
  .of_abs_le (filter_all _ => sq_le_sq.mp ¡h)

end

theorem Arr.add_error {x y : Hy ℝ} {a : ℝ} (h : x ⇝ a) (k : y-x ≺ 1) : y ⇝ a :=
  (Arr.add (near_zero_iff.mpr k) h).byEq
    (filter_all _ => (sub_add_cancel _ _).symm) (zero_add _)

/-! ## Two bounded expressions within a tolerance -/

structure Close (e x y : Hy ℝ) : Prop where
  left : x ≲ 1
  right : y ≲ 1
  diff : x-y ≲ e

namespace Close

variable {x y z w e : Hy ℝ}

theorem same (h : x ≲ 1) : Close e x x :=
  ⟨h,h, via Bound.zero (filter_all _ => sub_self _)⟩

theorem con (a : ℝ) : Close e a a := same (.const a)

theorem mono {d : Hy ℝ} (h : Close d x y) (k : d ≲ e) : Close e x y :=
  ⟨h.left,h.right,h.diff.trans k⟩

theorem make (h : e ≲ 1) (b : y ≲ 1) (d : x-y ≲ e) : Close e x y :=
  ⟨via ((d.trans h).add b) (filter_all _ => (sub_add_cancel ..).symm), b, d⟩

theorem to_zero (h : e ≲ 1) (d : x ≲ e) : Close e x 0 :=
  make h .zero (via d (filter_all _ => sub_zero _))

theorem symm (h : Close e x y) : Close e y x :=
  ⟨h.right,h.left, via h.diff.neg (filter_all _ => (neg_sub ..).symm)⟩

theorem byEq (h : Close e x y) (p : Ev (z = x)) (q : Ev (w = y)) : Close e z w :=
  ⟨via h.left p, via h.right q, via h.diff (filter_all _ => by rw [¡p,¡q])⟩

theorem near_right (h : Close e x y) (tiny : e ≺ 1) {a} (k : x ⇝ a) : y ⇝ a :=
  k.add_error (h.symm.diff.trans_strict tiny)

theorem add (h : Close e x y) (k : Close e z w) : Close e (x+z) (y+w) :=
  ⟨h.left.add k.left, h.right.add k.right,
    via (h.diff.add k.diff) (filter_all _ => by rarith)⟩

theorem sub (h : Close e x y) (k : Close e z w) : Close e (x-z) (y-w) :=
  ⟨h.left.sub k.left, h.right.sub k.right,
    via (h.diff.sub k.diff) (filter_all _ => by rarith)⟩

theorem mul (h : Close e x y) (k : Close e z w) : Close e (x*z) (y*w) :=
  ⟨ml h.left k.left, ml h.right k.right,
    via ((ml h.left k.diff).add (mr h.diff k.right)) (filter_all _ => by rarith)⟩

theorem sqr (h : Close e x y) : Close e (x^2) (y^2) :=
  (h.mul h).byEq (filter_all _ => sq _) (filter_all _ => sq _)

theorem scale (h : Close e x y) (c : ℝ) : Close e (x/c) (y/c) :=
  (h.mul (.con c⁻¹)).byEq (filter_all _ => div_eq_mul_inv ..) (filter_all _ => div_eq_mul_inv ..)

end Close

/-! Uniform positivity. -/

structure Bright (x : Hy ℝ) : Prop where
  pos : Ev (0 < x)
  lower : 1 ≲ x

namespace Bright

variable {x y : Hy ℝ}

theorem con {a : ℝ} (p : 0 < a) : Bright a :=
  ⟨filter_all _ => p, nz_const p.ne'⟩

theorem nz (h : Bright x) : Ev (x ≠ 0) := nonzero h.lower

theorem grow (h : Bright x) (e : Ev (x ≤ y)) : Bright y :=
  ⟨filter_all _ => lt_of_lt_of_le ¡h.pos ¡e,
    h.lower.trans (Bound.of_le (filter_all _ => (¡h.pos).le) e)⟩

theorem arr {a : ℝ} (h : x ⇝ a) (p : 0 < a) : Bright x :=
  (con (half_pos p)).grow (filter_all _ => (¡((Arr.con _).ev_lt h (half_lt_self p))).le)

theorem mul (h : Bright x) (k : Bright y) : Bright (x*y) :=
  ⟨filter_all _ => mul_pos ¡h.pos ¡k.pos,
    via (h.lower.mul k.lower) (filter_all _ => (one_mul _).symm)⟩

theorem sqr (h : Bright x) : Bright (x^2) := by simp only [sq]; exact h.mul h

theorem dcon {c : ℝ} (h : Bright x) (p : 0 < c) : Bright (x/c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.con (inv_pos.mpr p))

theorem limit (h : Bright x) (k : x ≲ 1) : ∃ a, x ⇝ a ∧ 0 < a := by
  obtain ⟨a,c⟩ := Arr.get k
  have p : 0 ≤ a := (Arr.con 0).le c (filter_all _ => (¡h.pos).le)
  exact ⟨a,c,p.lt_of_ne (fun e => (c.dest e.symm).tiny h.lower)⟩

end Bright

namespace Close

variable {x y z w e : Hy ℝ}

theorem bright (h : Close e x y) (t : e ≺ 1) (p : Bright x) : Bright y := by
  obtain ⟨_,k,l⟩ := p.limit h.left
  exact .arr (h.near_right t k) l

theorem inv (h : Close e x y) (t : e ≺ 1) (p : Bright x) : Close e (x⁻¹) (y⁻¹) := by
  have q := h.bright t p
  exact ⟨invb p.lower, invb q.lower,
    via (divb h.symm.diff (p.mul q).lower)
      (filter_all _ => inv_sub_inv ¡p.nz ¡q.nz)⟩

theorem div (h : Close e x y) (k : Close e z w) (t : e ≺ 1) (p : Bright z) :
    Close e (x/z) (y/w) :=
  (h.mul (k.inv t p)).byEq (filter_all _ => div_eq_mul_inv ..)
    (filter_all _ => div_eq_mul_inv ..)

/-- Tangent inequality at y. -/
theorem log_step {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    Real.log x - Real.log y ≤ (x-y)/y := by
  rw [sub_div,div_self q.ne', ← Real.log_div p.ne' q.ne']
  exact Real.log_le_sub_one_of_pos (div_pos p q)

theorem log (h : Close e x y) (t : e ≺ 1) (p : Bright x) :
    Close e (Real.log x) (Real.log y) := by
  have q := h.bright t p
  obtain ⟨_,a,b⟩ := q.limit h.right
  refine make t.bound (Arr.bound (a.map_nhds (Real.continuousAt_log b.ne'))) ?_
  refine Bound.trans (dom ?_)
    ((divb h.diff q.lower).abs.add (divb h.symm.diff p.lower).abs)
  filter_upwards [p.pos,q.pos] with _ u v
  rw [abs_le]
  exact ⟨by rarith [(log_step v u).trans (le_abs_self _), abs_nonneg ((x-y)/y)],
    by rarith [(log_step u v).trans (le_abs_self _), abs_nonneg ((y-x)/x)]⟩

end Close

/-! Evaluating a chamber term. -/

namespace Site

structure Compare (e : Hy ℝ) (S T : Hy Site) : Prop where
  u : Close e S.u T.u
  r : Close e S.r T.r
  b : Close e S.b T.b
  h : Close e S.h T.h
  z : Close e S.z T.z

namespace Compare

variable {e s : Hy ℝ} {S T : Hy Site} (f : Compare e S T)
include f

theorem B : Close e S.B T.B :=
  ((f.u.sqr.add f.r.sqr).add f.b).scale _

theorem D : Close e S.D T.D :=
  (f.z.mul (((f.u.sqr.add f.r.sqr).sub f.b).scale _)).add (f.u.mul f.h)

theorem A : Close e S.A T.A :=
  ((((f.u.sqr.sub f.r.sqr).sub f.b).scale _).add (f.r.sqr.mul f.z.sqr)).sub
    (f.z.mul f.D)

theorem c (k : s ≲ 1) : Close e (S.c s) (T.c s) :=
  (f.B.add ((Close.same k).mul f.D)).scale _

theorem J (k : s ≲ 1) (t : e ≺ 1) (p : Bright (S.c s)) :
    Close e (S.J s) (T.J s) :=
  (((f.c k).log t p).scale _).sub (f.A.div ((Close.con 4).mul (f.c k)) t
    ((Bright.con (by rarith : (0:ℝ)<4)).mul p))

theorem L (k : s ≲ 1) (t : e ≺ 1) (p : Bright (S.c s))
    {u v l m x y z w : Hy ℝ} (hu : Close e u v) (hl : Close e l m)
    (hx : Close e x y) (hz : Close e z w) :
    Close e (S.L s u l x z) (T.L s v m y w) := by
  have b : Close e (S.dB u l) (T.dB v m) :=
    (f.u.mul hu).add (hl.scale _)
  have sub := (f.u.mul hu).sub (hl.scale 2)
  have d : Close e (S.dD u l x z) (T.dD v m y w) :=
    (((hz.mul (((f.u.sqr.add f.r.sqr).sub f.b).scale _)).add (f.z.mul sub)).add
      (hu.mul f.h)).add (f.u.mul hx)
  have a : Close e (S.dA u l x z) (T.dA v m y w) :=
    (sub.add (f.r.sqr.mul (((Close.con 2).mul f.z).mul hz))).sub
      ((hz.mul f.D).add (f.z.mul d))
  have c : Close e (S.dc s u l x z) (T.dc s v m y w) :=
    (b.add ((Close.same k).mul d)).scale _
  have four := (Close.con 4).mul (f.c k)
  have g := (Bright.con (by rarith : (0:ℝ)<4)).mul p
  exact ((c.div (f.c k) t p).scale _).sub
    (((a.mul four).sub (f.A.mul ((Close.con 4).mul c))).div four.sqr t g.sqr)

theorem tilt (k : s ≲ 1) (t : e ≺ 1) (p : Bright (S.c s)) :
    Close e (S.tilt s) (T.tilt s) :=
  f.L k t p (.con 0) (.con 0) (.con 0) (.con 1)

end Compare

theorem active_bright {S : Hy Site} {s : Hy ℝ}
    (a : Ev (S.Active s)) (p : Bright S.B) :
    Bright (S.c s) :=
  (p.dcon (by rarith : (0:ℝ)<2)).grow (filter_all _ => S.c_ge ¡a)

theorem bright {S : Hy Site} {s : Hy ℝ} (a : Ev (S.Active s))
    (p : Bright S.r) (b : Ev (0 ≤ S.b)) :
    Bright (S.c s) :=
  active_bright a <|
    (p.sqr.dcon (by rarith : (0:ℝ)<2)).grow
      (filter_all _ => by unfold Site.B; rarith [¡b,sq_nonneg S.u])

end Site

/-! ## Ray bounds -/

def Ray.dist (r : Ray) := √r.Y

abbrev Mer (r : Hy Ray) := Ev r.Valid

namespace Mer

variable {r : Hy Ray} (v : Mer r)
include v

theorem b : Ev (0 ≤ r.b) := filter_all _ => (¡v).b
theorem w : Ev (0 ≤ r.w) := filter_all _ => (¡v).w
theorem Y : Ev (0 ≤ r.Y) := filter_all _ => add_nonneg ¡v.b (sq_nonneg _)

theorem dist_sq : Ev (r.dist^2 = r.Y) := filter_all _ => Real.sq_sqrt ¡v.Y

theorem z : r.z ≲ 1 := root_compare (filter_all _ => by
  rw [one_pow]; exact sub_nonneg.mp ¡v.w)

theorem wb : r.w ≲ 1 := Bound.sub .rfl (sqb v.z)

theorem q : r.q ≲ r.dist :=
  root_compare (filter_all _ => by rw [¡v.dist_sq]; exact le_add_of_nonneg_left ¡v.b)

theorem x : r.x ≲ r.dist :=
  root_compare (filter_all _ => by rw [¡v.dist_sq]; exact (¡v).x)

theorem h : r.h ≲ r.dist := v.x.add (mr v.q v.z)

theorem impact : r.b ≲ r.dist^2 :=
  .of_le v.b (filter_all _ => by rw [¡v.dist_sq]; exact le_add_of_nonneg_right (sq_nonneg _))

end Mer

structure View (r : Hy Ray) : Prop where
  v : Mer r
  bound : r.Y ≲ 1

namespace View

variable {r : Hy Ray} (c : View r)
include c

theorem dist : r.dist ≲ 1 :=
  no_sq (both_eq c.bound c.v.dist_sq (filter_all _ => (one_pow _).symm))

theorem q : r.q ≲ 1 := c.v.q.trans c.dist
theorem h : r.h ≲ 1 := c.v.h.trans c.dist
theorem x : r.x ≲ 1 := c.v.x.trans c.dist
theorem b : r.b ≲ 1 := c.v.impact.trans (sqb c.dist)

end View

structure Shot (r : Hy Ray) (T R s a : Hy ℝ) : Prop where
  v : Mer r
  p : Ev (0 < R)
  strong : Ev (r.Strong T R s a)

namespace Shot

variable {r : Hy Ray} {T R s a : Hy ℝ}
    (G : Shot r T R s a)
include G

theorem nz : Ev (R ≠ 0) := filter_all _ => (¡G.p).ne'

theorem live : Ev ((r.site T R).Active s) := filter_all _ => (¡G.strong).live
theorem back : Ev ((r.comp T R).Active a) := filter_all _ => (¡G.strong).back

theorem ps : Ev (|s| = 1) := filter_all _ => (¡G.strong).ps
theorem pa : Ev (|a| = 1) := filter_all _ => (¡G.strong).pa

theorem sb : s ≲ 1 := dom (filter_all _ => (¡G.ps).le)
theorem ab : a ≲ 1 := dom (filter_all _ => (¡G.pa).le)

theorem csite (pr : Bright R) : Bright ((r.site T R).c s) :=
  Site.bright G.live pr G.v.b
theorem ccomp (pr : Bright R) : Bright ((r.comp T R).c a) :=
  Site.bright G.back pr (filter_all _ => le_refl 0)

theorem scaled : Bright (R * R⁻¹) :=
  (Bright.con zero_lt_one).grow (filter_all _ => by rw [mul_inv_cancel₀ ¡G.nz])

theorem spot : Bright ((r.spot T R).c s) :=
  Site.bright (filter_all _ => Site.active_zoom _ _ ¡G.live) G.scaled
    (filter_all _ => mul_nonneg ¡G.v.b (sq_nonneg _))

theorem center : Bright ((r.center T R).c a) :=
  Site.bright (filter_all _ => Site.active_zoom _ _ ¡G.back) G.scaled
    (filter_all _ => mul_nonneg (le_refl 0) (sq_nonneg _))

/-! ## Unweighted rate bound

Normalize at either chamber size or distance. -/

omit G in
theorem over {x y : Hy ℝ} (q : x ≲ y) (p : Ev (y ≠ 0)) : x*y⁻¹ ≲ 1 :=
  target_eq (q.mul (Bound.refl (y⁻¹))) (filter_all _ => mul_inv_cancel₀ ¡p)

omit G in
theorem tiny_ratio {x y : Hy ℝ} (q : x ≺ y) : x*y⁻¹ ≺ 1 := by
  intro h
  exact q (both_eq (h.mul (Bound.refl y)) (filter_all _ => (one_mul _).symm)
    (filter_all _ => inv_mul_cancel_right₀ ¡q.nz x))

theorem zoom_bound {M : Hy ℝ} (t : T ≲ M) (k : R ≲ M) (d : r.dist ≲ M)
    (p : Ev (M ≠ 0))
    (b : Bright (((r.site T R).zoom M⁻¹).c s)) :
    r.rate calm T R s a ≲ R*M⁻¹ := by
  let S : Hy Site := (r.site T R).zoom M⁻¹
  have h : Site.Compare 0 S S := {
    u := .same (over (t.sub (G.v.q.trans d)) p)
    r := .same (over k p)
    b := .same (via (over (G.v.impact.trans (d.pow 2))
      (filter_all _ => pow_ne_zero 2 ¡p))
        (filter_all _ => by change r.b * M⁻¹^2 = _; rw [inv_pow]))
    h := .same (over (G.v.h.trans d) p)
    z := .same G.v.z }
  have l := (h.L G.sb ((Arr.con 0).tiny) b (.con 1) (.con 0) (.con 0) (.con 0)).left
  exact via (mr (Bound.refl (R*M⁻¹)) l).neg
    (filter_all _ => r.calm_zoom _ _ _ _ (inv_ne_zero ¡p))

theorem distant (t : T ≲ R) (d : R ≺ r.dist) :
    r.rate calm T R s a ≲ R*r.dist⁻¹ := by
  let M : Hy ℝ := r.dist
  refine G.zoom_bound (t.trans d.bound) d.bound .rfl d.nz
    (Site.active_bright (filter_all _ => Site.active_zoom _ _ ¡G.live) ?_)
  have h : T*M⁻¹ ⇝ 0 := near_zero_iff.mpr (tiny_ratio (t.trans_strict d))
  refine (Bright.con (by rarith : (0:ℝ)<1/8)).grow ?_
  filter_upwards [(h.pow 2).ev_lt (Arr.con (1/4)) (by rarith), d.nz,
    G.v.dist_sq, G.v.b] with _ small nz dd bb
  have norm : M⁻¹^2 * (r.b + r.q^2) = 1 := by
    rw [show r.b+r.q^2 = M^2 from dd.symm, ← mul_pow, inv_mul_cancel₀ nz,one_pow]
  change 1/8 ≤ (((T-r.q)*M⁻¹)^2 + (R*M⁻¹)^2 + r.b*M⁻¹^2)/2
  rarith [small,norm,sq_nonneg ((2*T-r.q)*M⁻¹),sq_nonneg (R*M⁻¹),mul_nonneg bb (sq_nonneg M⁻¹)]

theorem calm_bound (t : T ≲ R) : r.rate calm T R s a ≲ 1 := by
  by_cases d : r.dist ≲ R
  · exact (G.zoom_bound t .rfl d G.nz G.spot).trans (over .rfl G.nz)
  · exact (G.distant t d).trans (tiny_ratio d).bound

/-! ## Ideal chamber

Comparison on the small end, where chamber size dominates ray distance.
The limiting rate sees the axial angle. -/

theorem model {e : Hy ℝ} (b : e ≲ 1)
    (t : T*R⁻¹ - (-1) ≲ e) (d : r.dist*R⁻¹ ≲ e) :
    Site.Compare e (r.spot T R) (Site.ideal r.z) := by
  have q := (G.v.q.mul (Bound.refl (R⁻¹))).trans d
  have h := (G.v.h.mul (Bound.refl (R⁻¹))).trans d
  refine ⟨Close.make b (.const (-1)) ?_, Close.make b (.const 1) ?_,
    Close.to_zero b ?_, Close.to_zero b h, .same G.v.z⟩
  · exact via (t.sub q) (filter_all _ => by
      change (T-r.q)*R⁻¹ - (-1) = _; rarith)
  · exact via Bound.zero (filter_all _ => by
      change R*R⁻¹ - 1 = 0; rw [mul_inv_cancel₀ ¡G.nz,sub_self])
  · refine (G.v.impact.mul (Bound.refl (R⁻¹^2))).trans ?_
    exact via (ml (d.trans b) d)
      (filter_all _ => by rw [← mul_pow,sq])

theorem sign_loss {e : Hy ℝ} (m : Site.Compare e (r.spot T R) (Site.ideal r.z)) :
    |r.z| - s*r.z ≲ e := by
  refine Bound.trans (dom ?_) (m.D.diff.abs.const_mul 2)
  filter_upwards [G.ps,G.live] with _ p l
  let x := (r.spot T R).D
  have pay : s*x = |x| := (Site.active_zoom _ _ l).2
  rw [Site.D_ideal]
  change _ ≤ 2*|x-r.z|
  have q : |r.z| ≤ |x| + |x-r.z| := by
    simpa only [sub_sub_cancel] using abs_sub x (x-r.z)
  have t : s*(x-r.z) ≤ |x-r.z| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,p,one_mul]
  have nn : s*r.z ≤ |r.z| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,p,one_mul]
  rw [abs_of_nonneg (sub_nonneg.mpr nn)]
  rarith [q,t,pay]

theorem ideal_calm {e : Hy ℝ} (b : e ≺ 1)
    (m : Site.Compare e (r.spot T R) (Site.ideal r.z)) :
    2*r.rate calm T R s a - |r.z| ≲ e := by
  have pg := (m.c G.sb).bright b G.spot
  have l := m.L G.sb b G.spot (.con 1) (.con 0) (.con 0) (.con 0)
  refine via ((l.diff.const_mul (-2)).sub (G.sign_loss m)) ?_
  filter_upwards [pg.nz,G.ps,G.nz] with _ good p nz
  rw [r.calm_zoom _ _ _ _ (inv_ne_zero nz), mul_inv_cancel₀ nz,
    Site.L_ideal good p 0, Ray.spot]
  rarith

theorem center_model {e : Hy ℝ} (b : e ≲ 1)
    (t : T*R⁻¹ - (-1) ≲ e) :
    Site.Compare e (r.center T R) (Site.ideal r.z) := by
  refine ⟨Close.make b (.const (-1)) t, Close.make b (.const 1) ?_,
    Close.to_zero b ?_, Close.to_zero b ?_, .same G.v.z⟩
  · exact via Bound.zero (filter_all _ => by
      change R*R⁻¹ - 1 = 0; rw [mul_inv_cancel₀ ¡G.nz,sub_self])
  · exact via Bound.zero (filter_all _ => zero_mul _)
  · exact via Bound.zero (filter_all _ => zero_mul _)

theorem centered (c : View r) (b : R⁻¹ ≲ 1) (t : T*R⁻¹ ≲ 1) :
    Site.Compare (R⁻¹) (r.spot T R) (r.center T R) := by
  refine ⟨Close.make b t ?_, .same (over .rfl G.nz),
    Close.make b (mr Bound.zero (sqb b)) ?_,
    Close.make b (mr Bound.zero b) ?_, .same G.v.z⟩
  · exact via (ml c.q.neg .rfl) (filter_all _ => by
      change (T-r.q)*R⁻¹ - T*R⁻¹ = _; rarith)
  · exact via (ml c.b (ml b .rfl)) (filter_all _ => by
      change r.b*R⁻¹^2 - 0*R⁻¹^2 = _; rarith)
  · exact via (ml c.h .rfl) (filter_all _ => by
      change r.h*R⁻¹ - 0*R⁻¹ = _; rarith)

end Shot

/-! ## Dial behavior -/

theorem sqsmall {x : Hy ℝ} (h : x ≲ 1) : x^2 ≲ x :=
  via (ml h .rfl) (filter_all _ => sq _)

theorem cancel {x y z : Hy ℝ} (h : x*y ≲ x*z) (p : Ev (x ≠ 0)) :
    y ≲ z :=
  both_eq ((Bound.refl (x⁻¹)).mul h)
    (filter_all _ => (inv_mul_cancel_left₀ ¡p _).symm)
    (filter_all _ => inv_mul_cancel_left₀ ¡p _)

structure Tuning (d : Hy Dial) : Prop where
  ok : Ev d.OK
  small : d.τ ≺ 1
  cutoff : d.L ≲ 1
  split : Ev (2*d.κ ≤ d.τ)

namespace Tuning

variable {d : Hy Dial} (f : Tuning d)
include f

theorem tk : d.κ ≲ d.τ :=
  dom (filter_all _ => by
    have p := (¡f.ok).k
    rw [abs_of_pos p]; rarith [p,¡f.split])

theorem k : d.κ ≺ 1 := f.tk.trans_strict f.small
theorem eps : d.ε ≲ d.κ := sqsmall f.k.bound
theorem square : d.τ^2 ≺ 1 := (sqsmall f.small.bound).trans_strict f.small

theorem nz : Ev (d.τ ≠ 0) := filter_all _ => (¡f.ok).t.ne'

theorem sign (x : Hy ℝ) : d.sign x ≲ 1 := dom (filter_all _ => (¡f.ok).sign_le x)

theorem damp (x : Hy ℝ) : d.damp x ≲ 1 :=
  dom (filter_all _ => by
    rw [abs_of_pos ((¡f.ok).damp_pos x)]
    exact (¡f.ok).damp_le x)

theorem smooth {x y : Hy ℝ} (h : x ≲ y) (p : d.κ ≲ y) : d.ρ x ≲ y :=
  no_sq (via ((h.pow 2).add ((f.eps.trans p).pow 2)) (filter_all _ => (¡f.ok).rad_sq x))

variable {r : Hy Ray} (c : View r)
include c

theorem core : d.core r.z r.x ≲ 1 :=
  (((f.cutoff.const_mul 2).add (.const 2)).sub (f.smooth c.x f.k.bound)).sub (f.damp _)

theorem max : max (d.L-r.Y) 0 ≲ 1 :=
  Bound.trans (.of_abs_le (filter_all _ => by
    rcases max_choice (d.L-r.Y) 0 with e|e
    · rw [e]
    · rw [e,abs_zero]; exact abs_nonneg _))
    (f.cutoff.sub c.bound)

theorem χ : d.χ r ≲ 1 := sqb (f.max c)

theorem g : d.g r ≲ d.τ :=
  mr (mr (mr .rfl (f.χ c)) (sqb (f.damp _))) (f.sign _)

theorem t : (d.kick r).t ≲ d.τ^2 :=
  mr .rfl (ml ((f.max c).const_mul _) (f.core c))

theorem kick : (d.kick r).k ≲ d.τ^2 :=
  (target_eq (f.tk.mul (f.g c)) (filter_all _ => (sq _).symm)).add
    (mr (mr .rfl (f.χ c)) (f.sign _))

theorem dz : r.dz (d.kick r) ≲ d.τ^2 :=
  (mr (f.t c) c.h).add (mr (f.kick c) c.v.wb)

theorem v : r.v (d.kick r) ≲ d.τ^2 :=
  (mr (f.t c) c.b).add (mr (f.kick c) c.h)

theorem du : Close (d.τ^2) (r.du (d.kick r)) 1 :=
  .make f.square.bound .rfl (via (f.v c) (filter_all _ => add_sub_cancel_left ..))

theorem db : r.db (d.kick r) ≲ d.τ :=
  ((mr (f.g c) c.h).add (ml c.q ((f.v c).trans (sqsmall f.small.bound)))).const_mul _

theorem tilt_gain : Close (d.τ^2) (r.dh (d.kick r)) (d.g r * r.w) :=
  .make f.square.bound (mr ((f.g c).trans f.small.bound) c.v.wb)
    (via ((ml c.q (f.dz c)).sub (ml c.v.z (f.v c))) (filter_all _ => by
      change (d.g r * r.w - _ + _) - _ = _
      rarith))

theorem dh : r.dh (d.kick r) ≲ d.τ :=
  via (((f.tilt_gain c).diff.trans (sqsmall f.small.bound)).add (mr (f.g c) c.v.wb))
    (filter_all _ => (sub_add_cancel ..).symm)

end Tuning

/-! Small toll forces equatorial alignment. -/

structure Align (r : Hy Ray) (e : Hy ℝ) : Prop where
  z : r.z ≲ e
  h : r.h ≲ e
  b : r.b ≲ e

theorem Align.mono {r : Hy Ray} {e d : Hy ℝ} (a : Align r e) (g : e ≲ d) : Align r d :=
  ⟨a.z.trans g, a.h.trans g, a.b.trans g⟩

namespace Tuning

variable {d : Hy Dial} (f : Tuning d)
include f

theorem toll_z {r : Hy Ray} (v : Mer r) : Ev (|r.z| ≤ d.toll r) := by
  filter_upwards [f.ok,v.w] with _ ok w
  have u := ok.t
  have p := d.χ_nonneg r
  exact le_add_of_nonneg_right (by positivity)

theorem sign_small {x : Hy ℝ} (h : d.sign x ≺ 1) : x ≲ d.ε := by
  refine dom ?_
  have quarter : Ev (|d.sign x| < 1/2) :=
    filter_all _ => by simpa using ¡(h.lt_mul (by rarith : (0:ℝ)<1/2))
  filter_upwards [quarter,f.ok] with _ k o
  rw [Dial.sign,abs_div,abs_of_pos (o.rad_pos x), div_lt_iff₀ (o.rad_pos x)] at k
  apply le_of_sq_le_sq _ o.ep.le
  have a := pow_le_pow_left₀ (abs_nonneg _) k.le 2
  rw [sq_abs] at a ⊢
  rarith [a,o.rad_sq x,sq_nonneg x]

theorem full {x : Hy ℝ} (h : x ≲ d.τ) : Bright (d.damp x) := by
  refine ⟨filter_all _ => (¡f.ok).damp_pos x, ?_⟩
  have k := (Bound.refl d.τ).add (f.smooth h f.tk)
  exact cancel (both_eq k (filter_all _ => mul_one _)
    (filter_all _ => (mul_div_cancel₀ d.τ ((¡f.ok).den x).ne').symm))
      (filter_all _ => ((¡f.ok).den x).ne')

theorem align {r : Hy Ray} (c : View r) (inside : Ev (r.Y ≤ d.L-1))
    (cheap : d.toll r ≺ d.τ) : Align r d.κ := by
  have z := (dom (f.toll_z c.v)).trans cheap.bound
  have small := z.trans_strict f.small
  have zn : r.z ⇝ 0 := near_zero_iff.mpr small
  have w : Bright r.w :=
    .arr ((Arr.con 1).sub (zn.pow 2)) (by rarith)
  have g := f.full (x := d.tilt r) (z.sub (mr f.tk c.x))
  have chi : Bright (d.χ r) := by
    apply Bright.sqr
    refine (Bright.con zero_lt_one).grow ?_
    exact filter_all _ => le_max_of_le_left (by rarith [¡inside])
  have ap : d.aperture r ≲ d.ε := by
    apply f.sign_small
    intro nz
    have pos := ((chi.mul g.sqr).lower.mul (nz.trans (abs_same _).2)).mul w.lower
    apply cheap
    have k : d.τ ≲ d.τ * d.χ r * (d.damp (d.tilt r))^2 * |d.sign (d.aperture r)| * r.w :=
      both_eq ((Bound.refl d.τ).mul pos) (filter_all _ => by rarith)
        (filter_all _ => by rarith)
    refine k.trans (dom ?_)
    filter_upwards [f.ok,c.v.w] with _ o wr
    have l := o.t
    have j := d.χ_nonneg r
    rw [abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have ck : r.z ≲ d.κ :=
    Bound.trans (dom (filter_all _ => (div_le_iff₀' (by rarith : (0:ℝ)<2)).mp
        (le_max_left ..))) ((ap.trans f.eps).const_mul 2)
  have x : r.x ≲ d.κ :=
    cancel (Bound.trans (dom (filter_all _ => by
      rw [abs_mul, abs_of_pos (¡f.ok).k]; exact le_max_right ..))
      (target_eq ap (filter_all _ => sq _))) (filter_all _ => (¡f.ok).k.ne')
  have h : r.h ≲ d.κ := x.add (ml c.q ck)
  refine ⟨ck,h,cm (via ((h.pow 2).trans (sqsmall f.k.bound)) ?_) w.lower⟩
  exact filter_all _ => by rw [(¡c.v).eq,mul_comm]

end Tuning

/-! ## Inner chambers -/

def fee (r : Ray) (K : Kick) (T R m s a : ℝ) :=
  m / R * r.rate K T R s a

structure NearCore (T R m : Hy ℝ) (t b c : ℝ) : Prop where
  p : 0 < b
  time : T ⇝ t
  radius : R ⇝ b
  mass : m ⇝ c

namespace NearCore

variable {T R m : Hy ℝ} {t b c : ℝ} (h : NearCore T R m t b c)
include h

theorem bright : Bright R := .arr h.radius h.p
theorem bound : m/R ≲ 1 := (h.mass.div h.radius h.p.ne').bound
theorem tr : T ≲ R := h.time.bound.trans h.bright.lower

variable {r : Hy Ray} {s a : Hy ℝ} (G : Shot r T R s a)
include G

theorem bounded : fee r calm T R m s a ≲ 1 :=
  ml h.bound (G.calm_bound h.tr)

/-- Used to choose the cutoff. -/
theorem decay (far : 1 ≺ r.Y) : fee r calm T R m s a ≺ 1 := by
  have d : 1 ≺ r.dist := by
    intro q
    exact far (via (sqb q) (filter_all _ => (¡G.v.dist_sq).symm))
  have e := h.radius.bound.trans_strict d
  exact (ml h.bound (G.distant h.tr e)).trans_strict (Shot.tiny_ratio e)

omit h G in
theorem off {r : Ray} {d : Dial} (y : d.L ≤ r.Y) : d.kick r = calm := by
  simp [Dial.kick,Dial.g,Dial.χ,Dial.chip,max_eq_right (sub_nonpos.mpr y),calm]

theorem weight_effect {d : Hy Dial} (f : Tuning d) :
    fee r (d.kick r) T R m s a - fee r calm T R m s a ≺ 1 := by
  by_cases inb : Ev (r.Y ≤ d.L)
  swap
  · refine Bound.trans_strict (.of_ev_eq ?_) (Arr.con 0).tiny
    exact filter_all _ => by rw [off (le_of_not_ge ¡(ev_not.mpr inb)), sub_self]
  have c : View r := ⟨G.v,(Bound.of_le G.v.Y inb).trans f.cutoff⟩
  have x : Site.Compare d.τ (r.site T R) (r.site T R) :=
    ⟨.same (h.time.bound.sub c.q), .same h.radius.bound, .same c.b, .same c.h, .same G.v.z⟩
  have y : Site.Compare d.τ (r.comp T R) (r.comp T R) :=
    ⟨.same h.time.bound, .same h.radius.bound, .con 0, .con 0, .same G.v.z⟩
  have k := sqsmall f.small.bound
  have z := Close.to_zero f.small.bound ((f.dz c).trans k)
  have front := x.L G.sb f.small (G.csite h.bright) ((f.du c).mono k)
    (.to_zero f.small.bound (f.db c)) (.to_zero f.small.bound (f.dh c)) z
  have back := y.L G.ab f.small (G.ccomp h.bright) (.con 0) (.con 0) (.con 0) z
  have cost := (Close.same h.bound).mul ((Close.same h.radius.bound).mul (back.sub front))
  refine (via cost.diff ?_).trans_strict f.small
  exact filter_all _ => by
    unfold fee Ray.rate; rw [Ray.quiet, (r.comp T R).zero, zero_sub]
    rfl

/-- With equatorial alignment, recover the radial rates on the pair. -/
theorem radial {q : ℝ} (hq : r.q ⇝ q) {e : Hy ℝ} (tiny : e ≺ 1) (a' : Align r e) :
    (m * r.delay T R s a ⇝ c * (Pair.F (t-q) b - Pair.F t b)) ∧
    (fee r calm T R m s a ⇝ c * (-Pair.f (t-q) b)) := by
  have z := Close.to_zero tiny.bound a'.z
  have x : Site.Compare e (r.site T R) (Site.flat (T-r.q) R) :=
    ⟨.same (h.time.bound.sub hq.bound), .same h.radius.bound,
      .to_zero tiny.bound a'.b, .to_zero tiny.bound a'.h, z⟩
  have y : Site.Compare e (r.comp T R) (Site.flat T R) :=
    ⟨.same h.time.bound, .same h.radius.bound, .con 0, .con 0, z⟩
  constructor
  · refine h.mass.mul (((y.J G.ab tiny (G.ccomp h.bright)).sub
      (x.J G.sb tiny (G.csite h.bright))).symm.near_right tiny ?_)
    refine (((h.time.sub hq).F h.radius h.p).sub (h.time.F h.radius h.p)).src ?_
    exact filter_all _ => by
      rw [Site.J_flat _ _ ¡G.p, Site.J_flat _ _ ¡G.p]
      rarith
  · have front := x.L G.sb tiny (G.csite h.bright) (.con 1) (.con 0) (.con 0) (.con 0)
    have e := front.symm.near_right tiny (((h.time.sub hq).f h.radius h.p).src
      (filter_all _ => Site.L_flat _ _ ¡G.p))
    exact (h.mass.mul e.neg).src (filter_all _ => by
      rw [fee, Ray.rate, Ray.quiet, ← mul_assoc, div_mul_cancel₀ _ ¡G.nz])

end NearCore

/-! ## Large chambers on a bounded set of rays

Spacing assumptions here:
the radius inverse and the detuning are smaller than τ²,
and the tilt coefficient κ is even much smaller than the radius
inverse.
-/

/-- Size and detuning bounds. -/
structure Remote (e T R : Hy ℝ) : Prop where
  size : R⁻¹ ≲ e
  time : T*R⁻¹ - (-1) ≲ e

/-- Test of a large chamber, for bounded rays. -/
structure Visit (r : Hy Ray) (d : Hy Dial) (T R s a : Hy ℝ) : Prop where
  G : Shot r T R s a
  c : View r
  f : Tuning d
  remote : Remote (d.τ^2) T R
  split : d.κ * R ≲ d.τ^2

namespace Visit

variable {r : Hy Ray} {d : Hy Dial} {T R s a : Hy ℝ}
    (v : Visit r d T R s a)
include v

theorem spot :
    Site.Compare (d.τ^2) (r.spot T R) (Site.ideal r.z) :=
  v.G.model v.f.square.bound v.remote.time (ml v.c.dist v.remote.size)

theorem center :
    Site.Compare (d.τ^2) (r.center T R) (Site.ideal r.z) :=
  Shot.center_model v.G v.f.square.bound v.remote.time

theorem inv : R⁻¹ ⇝ 0 := near_zero_iff.mpr (v.remote.size.trans_strict v.f.square)

theorem coeff : r.coeff T R ⇝ 1 := by
  have u := v.spot.u.symm.near_right v.f.square (.con (-1))
  have k := v.spot.r.symm.near_right v.f.square (.con 1)
  have b := v.spot.b.symm.near_right v.f.square (.con 0)
  obtain ⟨_,q⟩ := Arr.get v.c.q
  exact (((((u.pow 2).add (k.pow 2)).sub b).div (.con 2) (by rarith)).add
    ((u.mul q).mul v.inv)).dest (by rarith)

theorem slope : -(r.spot T R).u / r.coeff T R ⇝ 1 :=
  ((v.spot.u.symm.near_right v.f.square (.con (-1))).neg.div v.coeff one_ne_zero).dest
    (by rarith)

theorem beta : r.beta T R ⇝ 0 := (v.slope.mul v.inv).dest (mul_zero _)

theorem between : Ev (2*d.κ < r.beta T R) := by
  have k : d.κ * R ⇝ 0 := near_zero_iff.mpr (v.split.trans_strict v.f.square)
  filter_upwards [((Arr.con 2).mul k).ev_lt v.slope (by rarith),v.G.p] with _ h p
  rw [Ray.beta, ← div_eq_mul_inv]
  exact (lt_div_iff₀ p).mpr (by rw [mul_assoc]; exact h)

theorem angles : Ev (0 ≤ a*r.z ∧ 0 ≤ s*(r.z - r.beta T R * r.x)) :=
  filter_all _ => (¡v.G.strong).angles ¡v.G.p ¡(v.coeff.ev_pos zero_lt_one)

theorem loss : |r.z| - s*r.z ≲ d.τ^2 := v.G.sign_loss v.spot

theorem expand :
    2*r.rate (d.kick r) T R s a -
      (|r.z| + s*d.g r*r.w + 2*(R*(r.swing T R s a * r.dz (d.kick r)))) ≲ d.τ^2 := by
  have b := Close.to_zero v.f.square.bound
    (ml ((v.f.db v.c).trans v.f.small.bound) v.remote.size)
  have k := (v.spot.L v.G.sb v.f.square v.G.spot
    (v.f.du v.c) b (v.f.tilt_gain v.c) (.con 0)).diff
  refine via ((k.const_mul (-2)).sub v.loss) ?_
  have br := (v.spot.c v.G.sb).bright v.f.square v.G.spot
  exact filter_all _ => by rw [Ray.scaled _ _ _ _ _ _ ¡v.G.nz,
    Site.L_ideal ¡br.nz ¡v.G.ps]; rarith

theorem same (eq : Ev (s = a)) :
    R * (r.swing T R s a * r.dz (d.kick r)) ≲ d.τ^2 := by
  have diff := ((v.G.centered v.c v.inv.bound v.center.u.left).tilt
    v.G.sb v.inv.tiny v.G.spot).symm.diff
  have swing : R * r.swing T R s a ≲ 1 :=
    both_eq ((Bound.refl R).mul diff) (filter_all _ => by rw [Ray.swing, ¡eq])
      (filter_all _ => mul_inv_cancel₀ ¡v.G.nz)
  exact via (ml swing (v.f.dz v.c)) (filter_all _ => (mul_assoc ..).symm)

theorem opposite (eq : Ev (s = -a)) :
    r.swing T R s a * a ⇝ 1 := by
  have z : r.z ≲ d.τ^2 := Bound.trans (dom (filter_all _ => by
    rw [¡eq,neg_mul]; rarith [(¡v.angles).1])) v.loss
  have cz := Close.to_zero v.f.square.bound z
  have x : Site.Compare (d.τ^2) (r.spot T R) (Site.ideal 0) :=
    ⟨v.spot.u,v.spot.r,v.spot.b,v.spot.h,cz⟩
  have y : Site.Compare (d.τ^2) (r.center T R) (Site.ideal 0) :=
    ⟨v.center.u,v.center.r,v.center.b,v.center.h,cz⟩
  have k := ((y.tilt v.G.ab v.f.square v.G.center).sub
    (x.tilt v.G.sb v.f.square v.G.spot)).mul (.same v.G.ab)
  refine k.symm.near_right v.f.square ((Arr.con 1).src ?_)
  exact filter_all _ => by
    rw [Site.tilt_zero, Site.tilt_zero, ¡eq]
    have p : a^2 = 1 := by rw [← sq_abs,¡v.G.pa,one_pow]
    rarith [p]

theorem mismatch (eq : Ev (s = -a)) :
    Ev (d.toll r ≤
      |r.z| + s*d.g r*r.w + 2*(R*(r.swing T R s a * r.dz (d.kick r)))) := by
  have k : R⁻¹/d.τ ≲ d.τ :=
    cancel (both_eq v.remote.size (filter_all _ => mul_div_cancel₀ _ ¡v.f.nz)
      (filter_all _ => sq _)) v.f.nz
  have drop := ((Arr.con 4).mul (near_zero_iff.mpr (k.trans_strict v.f.small))).ev_lt
    (v.opposite eq) (by rarith)
  obtain ⟨_,q⟩ := Arr.get v.c.q
  have test := (Arr.con (-1)).ev_lt ((v.beta.mul q).dest (zero_mul _)) (by rarith)
  filter_upwards [v.f.ok,v.c.v,v.between,v.beta.ev_lt (Arr.con 1) zero_lt_one,test,v.G.pa,
    v.angles,v.f.split,v.G.p,drop,eq] with _ ok valid b b1 q p h sep rp g n
  have boost : 4 ≤ R * r.swing T R s a * a * d.τ := by
    rw [← mul_div_assoc] at g
    have l := (div_le_iff₀ ok.t).mp g.le
    rarith [mul_le_mul_of_nonneg_left l rp.le, mul_inv_cancel₀ rp.ne']
  have pay := ok.mismatched valid (lt_trans (mul_pos (by rarith) ok.k) b) b1.le q.le
    p h.1 (by rw [← neg_nonneg, ← neg_mul, ← n]; exact h.2) sep boost
  calc
    _ ≤ _ := pay
    _ = _ := by rw [n]; rarith

/-- The rate pays for the toll up to errors O(τ²), negligible
even after accumulating over the full stack. -/
theorem pay :
    ∃ y : Hy ℝ, y ≲ d.τ^2 ∧ Ev (d.toll r ≤ 2*r.rate (d.kick r) T R s a + y) := by
  by_cases eq : Ev (s = a)
  · refine ⟨_, (v.expand.add ((v.same eq).const_mul 2)).neg, ?_⟩
    filter_upwards [v.f.ok,v.c.v.w,v.angles,v.between,v.G.pa,eq] with _ o w h b p e
    rw [e] at h ⊢
    rarith [o.matched w b.le p h.1 h.2, Dial.sign_pay p h.1]
  · have m : Ev (s = -a) :=
      filter_all _ => ((abs_eq_abs.mp ((¡v.G.ps).trans (¡v.G.pa).symm))).resolve_left
        ¡(ev_not.mpr eq)
    exact ⟨_, v.expand.neg, filter_all _ => by rarith [¡(v.mismatch m)]⟩

omit v in
theorem segment (T q : ℝ) {R : ℝ} (nz : R ≠ 0) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1,
      R * (Pair.F ((T-q)*R⁻¹) 1 - Pair.F (T*R⁻¹) 1) = q * Pair.f ((T-x*q)*R⁻¹) 1 := by
  let F x := Pair.F ((T-x*q)*R⁻¹) 1
  let V x := q * Pair.f ((T-x*q)*R⁻¹) 1 * R⁻¹
  have d (x) : HasDerivAt F (V x) x := by
    refine ((F_deriv _ zero_lt_one).comp x
      ((((hasDerivAt_id' x).mul_const q).const_sub T).mul_const R⁻¹)).congr_deriv ?_
    unfold V; rarith
  obtain ⟨x,h,e⟩ := exists_hasDerivAt_eq_slope F V zero_lt_one
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => d x)
  unfold F V at e
  rw [one_mul,zero_mul,sub_zero,sub_zero,div_one] at e
  exact ⟨x,h,by rw [← e, mul_left_comm, mul_inv_cancel₀ nz, mul_one]⟩

theorem level :
    R * (Pair.F ((T-r.q)*R⁻¹) 1 - Pair.F (T*R⁻¹) 1) ≲ d.τ^2 := by
  obtain ⟨x,h⟩ : ∃ x : Hy ℝ, Ev (x ∈ Set.Ioo (0:ℝ) 1 ∧
      R * (Pair.F ((T-r.q)*R⁻¹) 1 - Pair.F (T*R⁻¹) 1) =
      r.q * Pair.f ((T-x*r.q)*R⁻¹) 1) :=
    ev_exists.mp (filter_all _ => segment _ _ ¡v.G.nz)
  have xb : x ≲ 1 := .of_le (filter_all _ => (¡h).1.1.le)
    (filter_all _ => (¡h).1.2.le)
  let u : Hy ℝ := (T-x*r.q)*R⁻¹
  have w : Close (d.τ^2) u (-1) :=
    .make v.f.square.bound (.const _) (via
      (v.remote.time.sub (ml (ml xb v.c.q) v.remote.size))
      (filter_all _ => by unfold u; rarith))
  have b : Bright (u^2 + 1^2) :=
    (Bright.con (pow_pos zero_lt_one 2)).grow
      (filter_all _ => le_add_of_nonneg_left (sq_nonneg _))
  have k : u^2 - 1^2 ≲ d.τ^2 :=
    via w.sqr.diff (filter_all _ => by rw [neg_sq])
  exact via (ml v.c.q (divb (ml w.left k) b.sqr.lower)) (filter_all _ => (¡h).2)

theorem tick (eq : Align r d.κ) :
    R * r.delay T R s a ≲ d.τ^2 := by
  have z := Close.to_zero v.f.k.bound eq.z
  have one : Close d.κ (R*R⁻¹) 1 :=
    .make v.f.k.bound .rfl
      (via Bound.zero (filter_all _ => by rw [mul_inv_cancel₀ ¡v.G.nz, sub_self]))
  have x : Site.Compare d.κ (r.spot T R) (Site.flat ((T-r.q)*R⁻¹) 1) :=
    ⟨.same v.spot.u.left, one, .to_zero v.f.k.bound (mr eq.b (sqb v.inv.bound)),
      .to_zero v.f.k.bound (mr eq.h v.inv.bound), z⟩
  have y : Site.Compare d.κ (r.center T R) (Site.flat (T*R⁻¹) 1) :=
    ⟨.same v.center.u.left, one, .to_zero v.f.k.bound (mr Bound.zero (sqb v.inv.bound)),
      .to_zero v.f.k.bound (mr Bound.zero v.inv.bound), z⟩
  have err := ((y.J v.G.ab v.f.k v.G.center).sub (x.J v.G.sb v.f.k v.G.spot)).diff
  refine via (((err.mul (Bound.refl R)).trans v.split).add v.level) ?_
  exact filter_all _ => by
    rw [Site.J_flat _ _ zero_lt_one, Site.J_flat _ _ zero_lt_one,
      r.delay_zoom T R s a ¡v.G.v ¡v.G.p ¡v.G.strong]
    rarith

end Visit

/-!
# Finishing the design

Use diagonal stacks: number of chambers and spacing both go to
infinity. On meridians, add up chamber contributions. The far
chambers enforce axial alignment at bounded distance. Thus a bad ray
would have to limit to radial data on the primary-pair zero level,
and the pair calculation rules it out.
-/

/-- A stack and meridian probe; allows varying stack length. -/
structure Sample where
  n : ℕ
  b : Pattern n
  o : Fin n
  s : Fin n
  h : ℝ
  d : Dial
  p : Probe n

abbrev Slot (x : Hy Sample) := [UIdx] → Fin x.n
abbrev Score (x : Hy Sample) := [UIdx] → Fin x.n → ℝ

namespace Sample

variable (x : Sample)

def core (K : Kick) := x.p.gain x.b K x.s + x.p.gain x.b K x.o

def K := x.d.kick x.p.toRay

def total (f : Fin x.n → ℝ) := ∑ i ∈ tail x.n, weight x.b i * f i

structure Good (c : Inner) : Prop where
  pos : 0 < x.h
  small : x.h ≤ 1/4
  batch : Batch c x.h x.b x.o x.s
  shape : x.b.Shape
  probe : x.p.Admissible x.b
  ok : x.d.OK
  split : 2*x.d.κ ≤ x.d.τ
  thin (i) : x.d.κ * x.b.R i ≤ x.d.τ^2
  tune : x.d.τ = x.h^2

def Bad (k : ℕ) := ∑ i, x.p.gain x.b x.K i < -tol k

/-- Deficit in the toll estimate for twice the chamber rate. -/
def loss (fee : ℝ) (i : Fin x.n) := max (fee - 2*x.p.speed x.b x.K i) 0

def delay (i : Fin x.n) :=
  x.b.R i * x.p.delay (x.b.T i) (x.b.R i) (x.p.s i) (x.p.a i)

namespace Good

variable {x} {c : Inner} (g : x.Good c)
include g

theorem w (i) : 0 < weight x.b i := div_pos (g.shape.m_pos i) (g.shape.R_pos i)

theorem cost {k : ℕ} (bad : x.Bad k) (fee : ℝ) :
    load x.b * fee + 2*x.core x.K < -2*tol k + x.total (x.loss fee) := by
  have est : load x.b * fee ≤ x.total (x.loss fee) +
      2*∑ i ∈ tail x.n, x.p.gain x.b x.K i := by
    rw [load, total, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [Probe.gain, mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_max_left ..)) (g.w i).le
  rw [Bad,decomp g.batch.os g.batch.ss] at bad
  rw [core]
  rarith [bad, est]

theorem zero : x.p.tick x.b x.s + x.p.tick x.b x.o + x.total x.delay = 0 := by
  have z := g.probe.zero
  rw [decomp g.batch.os g.batch.ss, ← add_assoc] at z
  have : x.total x.delay = ∑ i ∈ tail x.n, x.p.tick x.b i := by
    refine sum_congr rfl fun i _ => ?_
    rw [weight, delay, ← mul_assoc, div_mul_cancel₀ _ (g.shape.R_pos i).ne']
    rfl
  rwa [this]

theorem load_pos : 0 < load x.b := pos_of_mul_pos_right
  (lt_trans zero_lt_one g.batch.crowd.1) (pow_nonneg g.pos.le 3)

theorem pick (f : Fin x.n → ℝ) :
    ∃ i, Outer i ∧ |x.total f| ≤ load x.b * |f i| := by
  have ne : (tail x.n).Nonempty := by
    by_contra hf
    rw [not_nonempty_iff_eq_empty] at hf
    have := g.load_pos
    rwa [load,hf,sum_empty,lt_self_iff_false] at this
  obtain ⟨i,hi,h⟩ := exists_max_image _ (fun i => |f i|) ne
  refine ⟨i,mem_tail.mp hi,(abs_sum_le_sum_abs ..).trans ?_⟩
  rw [load,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul,abs_of_pos (g.w j)]
  exact mul_le_mul_of_nonneg_left (h j hj) (g.w j).le

end Good

def hide {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (i j : ι) := if i = j then 0 else f j

theorem split (f : Fin x.n → ℝ) {i} (hi : Outer i) :
    x.total f = weight x.b i * f i + x.total (hide f i) := by
  have e : i ∈ tail x.n := mem_tail.mpr hi
  simp only [total]
  rw [← add_sum_erase _ _ e, ← add_sum_erase _ (fun j => _ * hide f i j) e]
  simp only [hide,ite_true,mul_zero,zero_add]
  exact congrArg _ (sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1.symm])

end Sample

structure Trial (c : Inner) (x : Hy Sample) : Prop where
  good : Ev (x.Good c)
  tiny : x.h ≺ 1

namespace Trial

variable {x : Hy Sample} {c : Inner} (t : Trial c x)
include t

/-! ## Inner chambers -/

theorem arr {y : Hy ℝ} {a : ℝ} (h : Ev (|y-a| < x.h)) : y ⇝ a :=
  (Arr.con a).add_error ((dom (filter_all _ => (¡h).le)).trans_strict t.tiny)

theorem left : NearCore (x.b.T x.s) (x.b.R x.s) (x.b.m x.s) (-c.a) 1 1 :=
  ⟨zero_lt_one,t.arr (filter_all _ => (¡t.good).batch.small.1),
    t.arr (filter_all _ => (¡t.good).batch.small.2.1),
    t.arr (filter_all _ => (¡t.good).batch.small.2.2)⟩

theorem right : NearCore (x.b.T x.o) (x.b.R x.o) (x.b.m x.o) (3-c.a) 2 c.m :=
  ⟨two_pos,t.arr (filter_all _ => (¡t.good).batch.big.1),
    t.arr (filter_all _ => (¡t.good).batch.big.2.1),
    t.arr (filter_all _ => (¡t.good).batch.big.2.2)⟩

theorem mer : Mer x.p.toRay := filter_all _ => (¡t.good).probe.valid

theorem shot (i : Slot x) : Shot x.p.toRay (x.b.T i) (x.b.R i) (x.p.s i) (x.p.a i) :=
  ⟨t.mer,filter_all _ => (¡t.good).shape.R_pos i,filter_all _ => (¡t.good).probe.strong i⟩

theorem bounded : x.core calm ≲ 1 :=
  (t.left.bounded (t.shot x.s)).add (t.right.bounded (t.shot x.o))

theorem decay (h : 1 ≺ x.p.Y) : x.core calm ≺ 1 :=
  (t.left.decay (t.shot x.s) h).add (t.right.decay (t.shot x.o) h)

theorem difference (f : Tuning x.d) : x.core x.K - x.core calm ≺ 1 := by
  simp only [Sample.core, add_sub_add_comm]
  exact (t.left.weight_effect (t.shot x.s) f).add (t.right.weight_effect (t.shot x.o) f)

end Trial

/-- Fix a cutoff outside which the pair cannot account for the required loss. -/
def Safe (c : Inner) (k : ℕ) (L : ℝ) :=
  ∀ x : Sample, x.Good c → x.h ≤ L⁻¹ → x.core calm < -tol k/2 → x.p.Y ≤ L-1

theorem safe_exists (c : Inner) (k : ℕ) : ∃ L, 1 ≤ L ∧ Safe c k L := by
  by_contra neg
  have fail (L : ℝ) (hl : 1 ≤ L) : ¬ Safe c k L := fun h => neg ⟨L,hl,h⟩
  unfold Safe at fail
  push Not at fail
  obtain ⟨L,hL⟩ := exists_near (atTop : Filter ℝ)
  change High L at hL
  obtain ⟨x,h⟩ := ev_exists.mp (filter_all _ => fail L ¡(hL.ge 1))
  have t : Trial c x := ⟨filter_all _ => (¡h).1, (Bound.of_le
    (filter_all _ => (¡h).1.pos.le) (filter_all _ => (¡h).2.1)).trans_strict hL.inv.tiny⟩
  have far : 1 ≺ x.p.Y := by
    intro b
    obtain ⟨C,H⟩ := bound_one_iff.mp b
    exact ev_const.mp (filter_all _ => (lt_of_le_of_lt (le_sub_iff_add_le.mpr ¡(hL.ge (C+1))) (¡h).2.2.2).not_ge
      ((le_abs_self _).trans ¡H))
  have decay : x.core calm ⇝ 0 := near_zero_iff.mpr (t.decay far)
  have low : -tol k/2 < 0 := by rarith [tolerance k]
  exact ev_const.mp (filter_all _ => (¡h).2.2.1.not_ge (¡(decay.tendsto.eventually (lt_mem_nhds low))).le)

/-! ## Scale bookkeeping

Outer weight load is of order h⁻³, multiplying error τ²=h⁴. -/

namespace Trial

variable {x : Hy Sample} {c : Inner} (t : Trial c x)
include t

theorem load_bound : x.h^3 * load x.b ≲ 1 :=
  bound_one_iff.mpr ⟨2, filter_all _ => by
    have h := (¡t.good).batch.crowd
    exact (abs_of_pos (zero_lt_one.trans h.1)).trans_le h.2.le⟩

theorem full : 1 ≲ x.h^3 * load x.b :=
  above zero_lt_one (filter_all _ => (¡t.good).batch.crowd.1.le)

theorem tune : Ev (x.d.τ = x.h^2) := filter_all _ => (¡t.good).tune

theorem tuning (l : x.d.L ≲ 1) : Tuning x.d :=
  ⟨filter_all _ => (¡t.good).ok,
    (via (sqsmall t.tiny.bound) t.tune).trans_strict t.tiny,
    l, filter_all _ => (¡t.good).split⟩

theorem errors : load x.b * x.d.τ^2 ≺ 1 :=
  (via (ml t.load_bound (Bound.refl x.h)) (filter_all _ => by rw [¡t.tune]; ring)).trans_strict t.tiny

theorem save {y : Hy ℝ} (h : load x.b * y ≲ 1) : y ≺ x.d.τ := by
  have a : y ≲ x.h^3 :=
    cm (via (mr (Bound.refl (x.h^3)) h) (filter_all _ => mul_assoc ..)) t.full
  apply (target_eq a (filter_all _ => (show x.h^3 = x.h * x.d.τ by rw [¡t.tune]; ring))).trans_strict
  have p : Ev (x.d.τ ≠ 0) := filter_all _ => (¡t.good).ok.t.ne'
  exact (t.tiny.mul_bound .rfl p).trans_bound (.of_ev_eq (filter_all _ => one_mul _))

theorem small_total (f : Score x)
    (price : ∀ i : Slot x, Ev (Outer i) → f i ≲ x.d.τ^2) :
    x.total f ≺ 1 := by
  have : ∀ [UIdx], Nonempty (Fin x.n) := fun [_] => ⟨x.o⟩
  obtain ⟨i,h⟩ := ev_exists'.mp (filter_all _ => (¡t.good).pick f)
  exact ((dom (filter_all _ => (¡h).2)).trans (Bound.mul .rfl
    (price i (filter_all _ => (¡h).1)).abs)).trans_strict t.errors

theorem thin {i : Slot x} (hi : Ev (Outer i)) : weight x.b i ≺ 1 :=
  (Bound.of_le (filter_all _ => ((¡t.good).w i).le)
    (filter_all _ => ((¡t.good).batch.far i ¡hi).2.2.le)).trans_strict t.tiny

/-- We can tolerate one exceptional bounded contribution. -/
theorem tolerate (f : Score x)
    (b : ∀ i : Slot x, Ev (Outer i) → f i ≲ 1)
    (pair : ∀ i j : Slot x, Ev (Outer i) → Ev (Outer j) → Ev (i < j) →
      f i ≲ x.d.τ^2 ∨ f j ≲ x.d.τ^2) : x.total f ≺ 1 := by
  by_cases agg : ∀ i : Slot x, Ev (Outer i) → f i ≲ x.d.τ^2
  · exact t.small_total f agg
  push Not at agg
  obtain ⟨i,hi,bad⟩ := agg
  have one : weight x.b i * f i ≺ 1 := (mr .rfl (b i hi)).trans_strict (t.thin hi)
  have rest : x.total (Sample.hide f i) ≺ 1 := by
    apply t.small_total
    intro j hj
    have cmp : Ev (i < j ∨ i = j ∨ j < i) := filter_all _ => lt_trichotomy i j
    rw [ev_or,ev_or] at cmp
    rcases cmp with l|e|r
    · exact via ((pair i j hi hj l).resolve_left bad) (filter_all _ => ite_eq_right (¡l).ne)
    · exact via .zero (filter_all _ => ite_eq_left ¡e)
    · exact via ((pair j i hj hi r).resolve_right bad) (filter_all _ => ite_eq_right (¡r).ne')
  exact Bound.trans_strict (.of_ev_eq (filter_all _ => x.split _ ¡hi)) (one.add rest)

/-! ### Geometry of outer chambers -/

theorem power (n : ℕ) (h : n = 1 ∨ n = 2) : x.h^16 ≲ (x.d.τ^2)^n := by
  apply Bound.of_le (filter_all _ => pow_nonneg (¡t.good).pos.le _)
  filter_upwards [t.good] with _ g
  rw [g.tune,← pow_mul,← pow_mul]
  exact pow_le_pow_of_le_one g.pos.le (g.small.trans (by norm_num)) (by omega)

theorem remote {i : Slot x} (hi : Ev (Outer i)) : Remote (x.d.τ^2) (x.b.T i) (x.b.R i) := by
  have size := t.power 1 (Or.inl rfl)
  simp only [pow_one] at size
  constructor
  · refine (Bound.of_le (filter_all _ => inv_nonneg.mpr (¡(t.shot i).p).le) ?_).trans size
    exact filter_all _ => by rw [← one_div]; exact ((¡t.good).batch.far i ¡hi).2.1.le
  · simp only [← div_eq_mul_inv]
    exact (dom (filter_all _ => ((¡t.good).batch.far i ¡hi).1.le)).trans size

theorem gap {i j : Slot x} (hj : Ev (Outer j)) (cmp : Ev (i < j)) :
    x.b.R i ≲ x.d.τ^2 * (x.d.τ^2 * x.b.R j) := by
  have lo : x.b.R i ≲ x.h^16 * x.b.R j := by
    apply Bound.of_le (filter_all _ => (¡(t.shot i).p).le)
    exact filter_all _ => (div_le_iff₀ ¡(t.shot j).p).mp ((¡t.good).batch.gaps i j ¡cmp ¡hj).le
  simp only [← mul_assoc, ← sq]
  exact lo.trans ((t.power 2 (Or.inr rfl)).mul .rfl)

variable (f : Tuning x.d)
include f

theorem time {i : Slot x} (hi : Ev (Outer i)) : x.b.T i ≲ x.b.R i := by
  have a := ((t.remote hi).time.trans f.square.bound).add (.const (-1))
  simp only [sub_add_cancel] at a
  exact via (ml a .rfl) (filter_all _ => (inv_mul_cancel_right₀ ¡(t.shot i).nz _).symm)

/-! ### Bounded and unbounded probing distances -/

theorem visit (v : View x.p.toRay) {i : Slot x} (hi : Ev (Outer i)) :
    Visit x.p.toRay x.d (x.b.T i) (x.b.R i) (x.p.s i) (x.p.a i) :=
  ⟨t.shot i,v,f,t.remote hi,
    .of_le (filter_all _ => (mul_pos (¡f.ok).k ¡(t.shot i).p).le)
      (filter_all _ => (¡t.good).thin i)⟩

omit t f in
theorem loss {fee y e : Hy ℝ} {i : Slot x} (b : y ≲ e)
    (h : Ev (fee ≤ 2*x.p.speed x.b x.K i + y)) : x.loss fee i ≲ e := by
  refine (Bound.of_le (filter_all _ => le_max_right ..) ?_).trans b.abs
  exact filter_all _ => max_le ((sub_le_iff_le_add'.mpr ¡h).trans (le_abs_self _)) (abs_nonneg _)

theorem compact (v : View x.p.toRay) : x.total (x.loss (x.d.toll x.p.toRay)) ≺ 1 := by
  apply t.small_total
  intro i hi
  obtain ⟨y,b,h⟩ := (t.visit f v hi).pay
  exact loss b h

theorem delay (v : View x.p.toRay) (a : Align x.p.toRay x.d.κ) : x.total x.delay ≺ 1 :=
  t.small_total _ (fun _ hi => (t.visit f v hi).tick a)

section
variable (off : Ev (x.K = calm))
include off

omit t f in
theorem calm_loss {e : Hy ℝ} {i : Slot x}
    (b : x.p.speed x.b calm i ≲ e) : x.loss 0 i ≲ e :=
  loss (b.const_mul 2).neg (filter_all _ => by rw [¡off,add_neg_cancel])

omit t f off in
theorem over {x y z : Hy ℝ} (h : x ≲ z*y) (p : Ev (y ≠ 0)) : x*y⁻¹ ≲ z :=
  target_eq (h.mul .rfl) (filter_all _ => mul_inv_cancel_right₀ ¡p z)

theorem large {i : Slot x} (hi : Ev (Outer i)) (d : x.p.dist ≲ x.d.τ^2 * x.b.R i) :
    x.loss 0 i ≲ x.d.τ^2 := by
  have G := t.shot i
  have m := G.model f.square.bound (t.remote hi).time (over d G.nz)
  apply loss (G.ideal_calm f.square m).neg
  exact filter_all _ => by rw [¡off,Probe.speed,neg_sub,add_sub_cancel]; exact abs_nonneg _

theorem small {i : Slot x} (hi : Ev (Outer i)) (d : x.b.R i ≲ x.d.τ^2 * x.p.dist) :
    x.loss 0 i ≲ x.d.τ^2 := by
  have G := t.shot i
  have nz := (d.trans (ml f.square.bound .rfl)).nz G.nz
  have s := d.trans_strict (f.square.mul_bound .rfl nz)
  simp only [one_mul] at s
  exact calm_loss off ((G.distant (t.time f hi) s).trans (over d nz))

theorem far : x.total (x.loss 0) ≺ 1 := by
  apply t.tolerate
  · exact fun i hi => calm_loss off ((t.shot i).calm_bound (t.time f hi))
  · intro i j hi hj cmp
    rcases bound_total x.p.dist (x.d.τ^2 * x.b.R j) with low|high
    · exact Or.inr (t.large f off hj low)
    · exact Or.inl (t.small f off hi ((t.gap hj cmp).trans (Bound.mul .rfl high)))

end

theorem outside (h : ¬ View x.p.toRay) : x.total (x.loss 0) ≺ 1 := by
  apply t.far f
  have y : Ev (x.d.L ≤ x.p.Y) := by
    by_contra k
    exact h ⟨t.mer,(Bound.of_le t.mer.Y
      (filter_all _ => le_of_not_ge ¡(ev_not.mpr k))).trans f.cutoff⟩
  exact filter_all _ => NearCore.off ¡y

/-! ### Any loss in total rate must be paid by the core pair
and forces alignment. -/

variable {k : ℕ} (bad : Ev (x.Bad k))
include bad

theorem force {fee : Hy ℝ} (tiny : x.total (x.loss fee) ≺ 1) (p : Ev (0 ≤ fee)) :
    Ev (x.core calm < -tol k/2) ∧ fee ≺ x.d.τ := by
  have e := tiny.sub ((t.difference f).add (t.difference f))
  have neg : Ev (load x.b * fee + 2*x.core calm < -tol k) := by
    have lim := near_zero_iff.mpr e
    filter_upwards [t.good,bad,lim.tendsto.eventually (gt_mem_nhds (tolerance k))] with _ g b h
    rarith [g.cost b fee,h]
  have nn : Ev (0 ≤ load x.b * fee) := filter_all _ => mul_nonneg (¡t.good).load_pos.le ¡p
  constructor
  · filter_upwards [neg,nn] with _ a b
    rarith [a,b]
  · apply t.save
    refine (Bound.of_le nn ?_).trans (t.bounded.const_mul (-2))
    filter_upwards [neg] with _ a
    rarith [a,tolerance k]

theorem paid (v : View x.p.toRay) :
    Ev (x.core calm < -tol k/2) ∧ x.d.toll x.p.toRay ≺ x.d.τ :=
  t.force f bad (t.compact f v)
    (filter_all _ => (abs_nonneg _).trans ¡(f.toll_z t.mer))

theorem lost : Ev (x.core calm < -tol k/2) := by
  by_cases v : View x.p.toRay
  · exact (t.paid f bad v).1
  · exact (t.force f bad (t.outside f v) (filter_all _ => le_rfl)).1

omit bad in
theorem limit (v : View x.p.toRay) (a : Align x.p.toRay x.d.κ) :
    ∃ r, x.core calm ⇝ r ∧ 0 ≤ r := by
  obtain ⟨q,l⟩ := Arr.get v.q
  obtain ⟨d,r⟩ := t.left.radial (t.shot x.s) l f.k a
  obtain ⟨u,s⟩ := t.right.radial (t.shot x.o) l f.k a
  have e : -c.a - q = -(c.a+q) := by ring
  have g : 3-c.a-q = -(c.a+q-3) := by ring
  have even (y b : ℝ) : Pair.F (-y) b = Pair.F y b := by simp [Pair.F]
  have odd (y b : ℝ) : -Pair.f (-y) b = Pair.f y b := by simp [Pair.f,neg_div]
  have far : x.total x.delay ⇝ 0 := near_zero_iff.mpr (t.delay f v a)
  have arrive : 0 ⇝ pairLevel c.m (c.a+q) - pairLevel c.m c.a := by
    refine ((d.add u).add far).byEq (filter_all _ => (¡t.good).zero.symm) ?_
    rw [e,g,show 3-c.a = -(c.a-3) by ring,even,even,even,even]
    unfold pairLevel
    ring
  refine ⟨_, (r.add s).dest ?_, c.level _ (sub_eq_zero.mp (arrive.unique (Arr.con 0)))⟩
  rw [e,g,odd,odd,one_mul]
  rfl

theorem impossible (safe : Ev (Safe c k x.d.L ∧ x.h ≤ x.d.L⁻¹)) : False := by
  have loss := t.lost f bad
  have inside : Ev (x.p.Y ≤ x.d.L-1) :=
    filter_all _ => (¡safe).1 x ¡t.good (¡safe).2 ¡loss
  have v : View x.p.toRay := ⟨t.mer,(Bound.of_le t.mer.Y inside).trans
    (f.cutoff.sub .rfl)⟩
  obtain ⟨r,lim,p⟩ := t.limit f v (f.align v inside (t.paid f bad v).2)
  have lo : -tol k/2 < r := by rarith [p,tolerance k]
  exact ev_const.mp (filter_all _ =>
    (¡loss).not_ge (¡(lim.tendsto.eventually (lt_mem_nhds lo))).le)

end Trial

/-! ## Provider -/

theorem tuning {n : ℕ} {b : Pattern n} (sh : b.Shape) {L h : ℝ}
    (l : 1 ≤ L) (p : 0 < h) (s : h ≤ 1/4) :
    ∃ d : Dial, d.L = L ∧ d.OK ∧ 2*d.κ ≤ d.τ ∧
      (∀ i, d.κ * b.R i ≤ d.τ^2) ∧ d.τ = h^2 := by
  let τ := h^2
  have tp : 0 < τ := pow_pos p _
  have ts : τ ≤ 1 := pow_le_one₀ p.le (by rarith [s])
  have low : τ^2 ≤ τ := by simpa [sq] using mul_le_mul_of_nonneg_left ts tp.le
  let D := 2 + ∑ i, b.R i
  have two : 2 ≤ D := le_add_of_nonneg_right (sum_nonneg fun i _ => (sh.R_pos i).le)
  have dp : 0 < D := two_pos.trans_le two
  let z := τ^2 / D
  have zp : 0 < z := div_pos (pow_pos tp _) dp
  have prod {y : ℝ} (h : y ≤ D) : z*y ≤ τ^2 :=
    (mul_le_mul_of_nonneg_left h zp.le).trans (div_mul_cancel₀ _ dp.ne').le
  have split : 2*z ≤ τ := (mul_comm ..).trans_le ((prod two).trans low)
  have tiny : z ≤ 1 := by rarith [split,ts]
  refine ⟨⟨L,τ,z⟩, rfl, ⟨l,tp,zp,tiny⟩, split, fun i => prod ?_, rfl⟩
  exact (single_le_sum (fun j _ => (sh.R_pos j).le) (mem_univ i)).trans
    (le_add_of_nonneg_left two_pos.le)

/-- Any stack to batch specifications, at a suitable parameter,
passes the meridian test. -/
theorem passes (c : Inner) (k : ℕ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/4 ∧
      ∀ (n : ℕ) (b : Pattern n) (o s : Fin n),
        Batch c h b o s → b.Shape → Route.Pass b k := by
  obtain ⟨L,l,safe⟩ := safe_exists c k
  by_contra neg
  push Not at neg
  have make (h : ℝ) (p : 0 < h) (s : h ≤ 1/4) :
      ∃ x : Sample, x.h = h ∧ x.d.L = L ∧ x.Good c ∧ x.Bad k := by
    obtain ⟨n,b,o,i,batch,sh,no⟩ := neg h p s
    obtain ⟨d,eq,ok,split,thin,tune⟩ := tuning sh l p s
    obtain ⟨q,test,bad⟩ := offending ok.weight b sh k no
    exact ⟨⟨n,b,o,i,h,d,q⟩, rfl, eq,
      ⟨p,s,batch,sh,test,ok,split,thin,tune⟩, bad⟩
  obtain ⟨D,hi⟩ := exists_near (atTop : Filter ℝ)
  change High D at hi
  have small : Ev (D⁻¹ ≤ 1/4) :=
    hi.inv.tendsto.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨x,h⟩ := ev_exists.mp (filter_all _ => make D⁻¹ (inv_pos.mpr ¡hi.pos) ¡small)
  have tiny : x.h ⇝ 0 := hi.inv.src (filter_all _ => (¡h).1)
  have t : Trial c x := ⟨filter_all _ => (¡h).2.2.1,tiny.tiny⟩
  have cut : x.d.L ≲ 1 := via (.const L) (filter_all _ => (¡h).2.1)
  refine t.impossible (t.tuning cut) (filter_all _ => (¡h).2.2.2) ?_
  have lp : 0 < L⁻¹ := inv_pos.mpr (zero_lt_one.trans_le l)
  filter_upwards [h,tiny.tendsto.eventually (ge_mem_nhds lp)] with _ a s
  rw [a.2.1]
  exact ⟨safe,s⟩

open Wave.WStable Wave.WStable.HorizontalTest

theorem factory [Horizontal] [StackHoriz] [Blue] [BlueTest]
    [AlgebraBase] [Refined] : Factory where
  build g hg hs k := by
    obtain ⟨c⟩ := inner_exists
    obtain ⟨_,p,s,pass⟩ := passes c k
    obtain ⟨n,b,_,_,⟨ge,good,width,horiz⟩,batch⟩ := batch_exists c hg hs p s
    exact ⟨n,b,ge,good,width,horiz,(BlueTest.ok_iff ..).mpr
      (pass _ _ _ _ batch good.toShape)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Catalogue.factory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue
