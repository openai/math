module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Profile
import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-!
# Slow saddle at a branch

Work in the diagonal frame to be described in Foot. We will want a
positive off-diagonal linearization (Metzler velocity). A pure radial
multiplier slowing the basic saddle Hamiltonian needn't give this
for the powers we want; instead add an angular correction:

* `z = (X²-Y²)/r²`, m is the log slope of the profile g,
  with subsequent derivatives n, t (all in log radius).
* Use Hamiltonian `H = g (X²-Y²) (1/2 + m z²/16)`.
* Then H_XX is g times a polynomial in (z,m,n,t).
  If the slope is frozen in [0,4] (n=t=0), this polynomial has
  uniformly positive Bernstein coefficients in m (`frozen`).
  Use that n,t are uniformly tiny.
* The velocity linearization has norm at most slightly over 1
  in this frame, since m can be large only where g is very small.

Also record ordinary-scale jets relative to a local length unit:
radius plus regularization mesh. This directly bounds the rate of
change of the escape weight 1/g even very close to centers.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian.Long
open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology

set_option autoImplicit false

variable [Scale]

def rate : 𝓡 := 1 + 1 / 10 ^ 7

namespace Bend

/-! Certificate for the Hessian; at the actual parameters μ=m,

* H_X = g X (1 + A);
* B is the z derivative of A;
* g D is the log-radius derivative of g(1+A);
* H_XX = g P, H_XY = g (XY/r²) Q.

We polarize so A,B,D,P−1,Q are linear in (μ,n,t). -/

def w (z : 𝓡) := z / 2 + (3 / 8) * z ^ 2
def w' (z : 𝓡) := 1 / 2 + (3 / 4) * z

def term (z μ j : 𝓡) := μ * w z + j * z ^ 3

def j (m μ n : 𝓡) := ((m - 4) * μ + n) / 16

def A z m μ n := term z μ (j m μ n)

def B z m μ n := μ * w' z + j m μ n * (3 * z ^ 2)

def D z m μ n t := μ + m * A z m μ n + term z n (j (2 * m) n t)

def P z m μ n t := 1 + (A z m μ n + (1 + z) / 2 * (D z m μ n t + 2 * (1 - z) * B z m μ n))

def Q z m μ n t := D z m μ n t - 2 * (1 + z) * B z m μ n

variable {z m μ n t e : 𝓡}

lemma frozen (z) (hm : m ∈ Icc 0 4) : 1 / 4 ≤ P z m m 0 0 := by
  let b := m / 4
  let a := 1 - b
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hm.2)
  have hb : 0 ≤ b := div_nonneg hm.1 (by norm_num)
  have e : P z m m 0 0 - 1 / 4 =
      a ^ 3 * (3 / 4) +
      3 * a ^ 2 * b * ((z ^ 2 - 2 * z / 3 - 1) ^ 2 + (7 / 18) * (z + 9 / 7) ^ 2 + 37 / 84) +
      3 * a * b ^ 2 * ((z ^ 2 - 3 * z - 3) ^ 2 / 3 + 5 / 12) +
      b ^ 3 * ((13 / 2) * (z + 11 / 13) ^ 2 + 5 / 52) := by
    unfold a b P D B A term j w w'
    ring
  rw [← sub_nonneg, e]
  clear e hm
  clear_value a b
  positivity

open Cap (one two)

lemma coarse (hz : Cap z 1) (hm : Cap m 4)
    (hu : Cap μ e) (hn : Cap n e) (ht : Cap t e) :
    Cap (P z m μ n t - 1) (100 * e) ∧ Cap (Q z m μ n t) (100 * e) := by
  have ge := hu.nn
  have three : Cap 3 3 := .self (by norm_num)
  have J {x u v} (hx : Cap x 8) (h : Cap u e) (k : Cap v e) : Cap (j x u v) e :=
    have four : Cap 4 4 := .self (by norm_num)
    ((((hx.sub four).mul h).add k).div (by norm_num)).mono (by linear_combination (3 / 16) * ge)
  have T {x y} (h : Cap x e) (k : Cap y e) : Cap (term z x y) (2 * e) :=
    have p := (hz.div zero_le_two).add ((three.div (b := 8) (by norm_num)).mul (hz.pow 2))
    ((h.mul p).add (k.mul (hz.pow 3))).mono (by linear_combination ge / 8)
  have h := J (hm.mono (by norm_num)) hu hn
  have g := J ((two.mul hm).mono (by norm_num)) hn ht
  have p := T hu h
  have q := (hu.mul ((one.div zero_le_two).add
    ((three.div (b := 4) (by norm_num)).mul hz))).add (h.mul (three.mul (hz.pow 2)))
  have d := (hu.add (hm.mul p)).add (T hn g)
  constructor
  · rw [P, add_sub_cancel_left]
    exact (p.add (((one.add hz).div zero_le_two).mul
      (d.add ((two.mul (one.sub hz)).mul q)))).mono (by linear_combination 70 * ge)
  · exact (d.sub ((two.mul (one.add hz)).mul q)).mono (by linear_combination 72 * ge)

lemma split (z m μ n t) :
    P z m μ n t = P z m μ 0 0 + (P z m 0 n t - 1) := by
  unfold P D B A term j
  ring

open Corner (ν ν_pos)

lemma lower (hz : Cap z 1) (hm : m ∈ Icc 0 4)
    (hn : Cap n ν) (ht : Cap t ν) :
    1 / 8 ≤ P z m m n t := by
  have h := (coarse hz (.of_mem hm) (μ := 0) (Cap.of_mem ⟨le_rfl, ν_pos.le⟩) hn ht).1
  rw [split]
  exact (add_le_add (frozen z hm) (abs_le.mp h).1).trans' (by unfold ν; norm_num)

lemma upper (hz : Cap z 1) (hm : m ∈ Icc 0 4)
    (hn : Cap n ν) (ht : Cap t ν) {g} (hg : g ∈ Ioc (0 : 𝓡) 1)
    (h : g * m ≤ 1 / 10 ^ 12) :
    g * (|P z m m n t| + |Q z m m n t|) ≤ rate := by
  have l := le_add_of_nonneg_left (a := ν) hm.1
  obtain ⟨p, q⟩ := coarse hz (.of_mem hm)
    (.of_mem ⟨hm.1, le_add_of_nonneg_right ν_pos.le⟩) (hn.mono l) (ht.mono l)
  have p' := p.add one
  rw [sub_add_cancel] at p'
  refine (mul_le_mul_of_nonneg_left (add_le_add p' q) hg.1.le).trans ?_
  unfold rate ν
  linear_combination (1 + 100 / 10 ^ 24) * hg.2 + 200 * h

end Bend

/-! ## The field -/

lemma ham_neg {H : Plane → 𝓡} (he : ∀ x, H (-x) = H x) (x) :
    ham H (-x) = - ham H x := by
  have e : fderiv 𝓡 H (-x) = -fderiv 𝓡 H x := by
    simpa [he] using fderiv_comp_smul (-1 : 𝓡) (f := H) (x := -x)
  unfold ham; rw [e]; rfl

/-- Local length scale, radius floored by mesh. -/
def size (x : Plane) := max mesh (rad x)
lemma rad_size (x) : rad x ≤ size x := le_max_right ..
lemma mesh_size (x) : mesh ≤ size x := le_max_left ..
lemma size_pos (x) : 0 < size x := mesh_pos.trans_le (mesh_size x)

namespace Corner

variable (i : Corner)

/-- The profile as a function on the plane; the slowdown factor. -/
def gain (x) := i.g (clog (size x))
def wait (x) := (i.gain x)⁻¹

def S (x : Plane) := clog (rad x)
def diff (x : Plane) := x.1 ^ 2 - x.2 ^ 2
def Z (x : Plane) := diff x / rsq x

/-- Bent Hamiltonian. -/
def h (x) := diff x * (i.g (S x) * (1 / 2 + i.m (S x) * (Z x) ^ 2 / 16))
def vel := ham i.h

lemma gain_mem (x) : i.gain x ∈ Ioc (0 : 𝓡) 1 := i.g_mem _
lemma one_wait (x) : 1 ≤ i.wait x := (one_le_inv₀ (i.gain_mem x).1).mpr (i.gain_mem x).2

variable {x : Plane}

lemma twice : mesh < 2 * mesh := by linear_combination mesh_pos

lemma inside (hx : rad x ≤ 2 * mesh) :
    i.gain x = i.g (clog mesh) ∧
    i.h x = diff x * (i.g (clog mesh) * (1 / 2)) := by
  refine ⟨(i.inner (size_pos _) (max_le twice.le hx)).1, ?_⟩
  rcases eq_or_ne x 0 with rfl | hn
  · simp [h, diff]
  obtain ⟨a, b⟩ := i.inner (rad_pos.mpr hn) hx
  rw [h, S, a, b, zero_mul, zero_div, add_zero]

lemma gain_eq (hx : x ≠ 0) : i.gain x = i.g (S x) := by
  rw [gain, S, size]
  rcases le_total mesh (rad x) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, (i.inner (rad_pos.mpr hx) (h.trans twice.le)).1]

private lemma regular_both : Regular (fun x => (i.gain x, i.h x)) := by
  refine (RegularOn.union ?_ ?_ ((OpenRep.Ioi 0).preimage ni_rad)
    ((OpenRep.Iio (2 * mesh)).preimage ni_rad)).mono
      (fun x _ => (lt_or_ge 0 (rad x)).imp id (fun h => h.trans_lt two))
  · set U := rad ⁻¹' Ioi 0
    have n : ∀ x ∈ U, x ≠ 0 := fun _ hx => rad_pos.mp hx
    have s : RegularOn S U :=
      (Asymptotic.RegOn.rad RegularOn.id n).clog fun x hx => (rad_pos.mpr (n x hx)).ne'
    have g : RegularOn (fun x => i.g (S x)) U := i.regular_g.comp s (mapsTo_univ ..)
    have m : RegularOn (fun x => i.m (S x)) U := i.regular_m.comp s (mapsTo_univ ..)
    have z : RegularOn Z U :=
      .div (by unfold diff; fun_prop) (by fun_prop) (fun x hx => (rsq_pos.mpr (n x hx)).ne')
    refine (g.congr (fun x hx => i.gain_eq (n x hx))).prod ?_
    unfold h diff; fun_prop (disch := intros; norm_num)
  · refine RegularOn.congr ?_ (fun x hx =>
      congrArg₂ Prod.mk (i.inside (le_of_lt hx)).1 (i.inside (le_of_lt hx)).2)
    unfold diff; fun_prop

lemma regular_gain : Regular i.gain := i.regular_both.fst
lemma regular_wait : Regular i.wait := i.regular_gain.inv fun x _ => (i.gain_mem x).1.ne'
lemma regular_h : Regular i.h := i.regular_both.snd

lemma regular_vel : Regular i.vel := by
  rw [vel, ham_dirDerivWithin]
  exact (i.regular_h.cd uniqueDiffOn_univ _).neg.prod (i.regular_h.cd uniqueDiffOn_univ _)

lemma div_vel (x) : div2 i.vel x = 0 := div2_ham (i.regular_h.regAt univ_mem)

lemma vel_neg : ∀ x, i.vel (-x) = -i.vel x :=
  ham_neg fun _ => by simp [h, diff, S, Z]

lemma vel_zero : i.vel 0 = 0 := Function.Odd.map_zero i.vel_neg

lemma wait_even (x) : i.wait (-x) = i.wait x := by simp [wait, gain, size]

/-! ## Computing the linearization -/

lemma swap_s (x) : S x.swap = S x := by
  have e : rsq x.swap = rsq x := add_comm ..
  simp only [S, rad, e]

lemma swap_h (x) : i.h x.swap = -i.h x := by
  have e : rsq x.swap = rsq x := add_comm ..
  have d : diff x.swap = -diff x := (neg_sub ..).symm
  rw [h, h, swap_s, Z, Z, d, e, neg_div, neg_sq, neg_mul]

open Bend

private lemma chain {v : Plane} {F : Plane → 𝓡} {f : 𝓡 → 𝓡} {a b}
    (h : HasRegularDerivAlongAt x v F a) (r : RegularAt f (F x)) (d : HasDerivAt f b (F x)) :
    HasRegularDerivAlongAt x v (fun y => f (F y)) (a * b) := by
  refine HasRegularDerivAlongAt.comp ⟨r, ?_⟩ h
  simpa [dirDerivWithin_of_hasDerivAt d] using dirDerivWithin_smul_dir (x := F x) univ f a 1

private def ds (x v : Plane) := dot x v / rsq x
private def dz (x v : Plane) :=
  (2 * (v.1 * x.1 - v.2 * x.2)) / rsq x - 2 * Z x * ds x v

private lemma dd (x v) :
    HasRegularDerivAlongAt x v diff (2 * (v.1 * x.1 - v.2 * x.2)) := by
  unfold diff; jets
  norm_num; ring

private lemma cS (hx : x ≠ 0) (v) : HasRegularDerivAlongAt x v S (ds x v) := by
  have p := (rad_pos.mpr hx).ne'
  refine (chain (Asymptotic.CDAt.rad HasRegularDerivAlongAt.id hx)
    (RegularAt.id.clog p) (hasDerivAt_clog p)).of_eq ?_
  rw [ds, ← sq_rad]; ring

private lemma cZ (hx : x ≠ 0) (v) : HasRegularDerivAlongAt x v Z (dz x v) := by
  refine ((dd x v).div (Asymptotic.CDAt.rsq HasRegularDerivAlongAt.id) (rsq_pos.mpr hx).ne').of_eq ?_
  unfold dz Z ds
  have p := (rsq_pos.mpr hx).ne'
  field_simp

-- H_X = X times this factor.
private def factor_x (x) :=
  i.g (S x) * (1 + A (Z x) (i.m (S x)) (i.m (S x)) (i.n (S x)))

private def dx (x : Plane) := x.1 * i.factor_x x

private lemma dh (hx : x ≠ 0) : HasRegularDerivAlongAt x (1, 0) i.h (i.dx x) := by
  have d := dd x (1, 0)
  have s := cS hx (1, 0)
  have z := cZ hx (1, 0)
  have g := chain s (i.regular_g.regAt univ_mem) (i.dg _)
  have m := chain s (i.regular_m.regAt univ_mem) (i.dm _)
  unfold h
  jets
  unfold dx factor_x A term Bend.w j dz ds Z dot
  ring

private lemma swap_ne (hx : x ≠ 0) : x.swap ≠ 0 :=
  fun e => hx (congrArg Prod.swap e)

private lemma sw (x v : Plane) : HasRegularDerivAlongAt x v Prod.swap v.swap :=
  HasRegularDerivAlongAt.id.snd.prod HasRegularDerivAlongAt.id.fst

private lemma vel_form (hx : x ≠ 0) :
    i.vel x = (i.dx x.swap, i.dx x) := by
  rw [vel, ham_dirDerivWithin]
  have g := ((i.dh (swap_ne hx)).neg.comp (sw x (0, 1))).eqn
  simp only [i.swap_h, neg_neg] at g
  exact Prod.ext (neg_eq_iff_eq_neg.mpr g) (i.dh hx).eqn

lemma wait_outer (hx : radius ≤ rad x) : i.wait x = 1 := by
  rw [wait, gain, (i.last (clog_le_clog radius_fat.pos (hx.trans (rad_size x)))).1, inv_one]

lemma vel_outer (hx : radius < rad x) : i.vel x = x.swap := by
  have h : hi < S x := clog_lt_clog radius_fat.pos hx
  obtain ⟨a, b⟩ := i.last h.le
  have e : i.m =ᶠ[𝓝 (S x)] fun _ => 0 :=
    (lt_mem_nhds h).mono fun _ t => (i.last t.le).2
  have n : i.n (S x) = 0 :=
    (i.dm _).unique ((hasDerivAt_const ..).congr_of_eventuallyEq e)
  rw [i.vel_form (rad_pos.mp (radius_fat.pos.trans hx))]
  simp [dx, factor_x, swap_s, a, b, n, A, term, j]
  rfl

private lemma d_factor (hx : x ≠ 0) (v) :
    HasRegularDerivAlongAt x v i.factor_x
      (i.g (S x) * (ds x v * D (Z x) (i.m (S x)) (i.m (S x)) (i.n (S x)) (i.t (S x))
        + dz x v * B (Z x) (i.m (S x)) (i.m (S x)) (i.n (S x)))) := by
  have reg_n : Regular i.n :=
    (i.regular_m.cd uniqueDiffOn_univ 1).congr fun _ _ => (dirDerivWithin_of_hasDerivAt (i.dm _)).symm
  have s := cS hx v
  have z := cZ hx v
  have g := chain s (i.regular_g.regAt univ_mem) (i.dg _)
  have m := chain s (i.regular_m.regAt univ_mem) (i.dm _)
  have n := chain s (reg_n.regAt univ_mem) (i.dn _)
  have w' : HasRegularDerivAlongAt x v (fun y => Bend.w (Z y)) (dz x v * Bend.w' (Z x)) := by
    unfold Bend.w Bend.w'; jets; ring
  have J : HasRegularDerivAlongAt x v (fun y => j (i.m (S y)) (i.m (S y)) (i.n (S y)))
      (ds x v * j (2 * i.m (S x)) (i.n (S x)) (i.t (S x))) := by
    unfold j; jets; ring
  unfold factor_x D B A term
  jets; ring

-- X row of the Hessian, acting on v.
private def row (x v : Plane) :=
  let z := Z x
  let s := S x
  i.g s * (v.1 * P z (i.m s) (i.m s) (i.n s) (i.t s)
    + v.2 * (x.1 * x.2 / rsq x) * Q z (i.m s) (i.m s) (i.n s) (i.t s))

private lemma ddx (hx : x ≠ 0) (v) : HasRegularDerivAlongAt x v i.dx (i.row x v) := by
  refine (HasRegularDerivAlongAt.id.fst.mul (i.d_factor hx v)).of_eq ?_
  have e : (1 + Z x) / 2 = x.1 ^ 2 / rsq x := by
    have p := (rsq_pos.mpr hx).ne'
    rw [Z]; field_simp
    unfold rsq diff; ring
  simp only [factor_x, row, P, Q, dz, ds, dot, e]
  ring

private lemma rows (hx : x ≠ 0) (v) :
    dirDerivWithin univ v i.vel x = (i.row x.swap v.swap, i.row x v) := by
  have e : i.vel =ᶠ[𝓝 x] fun y => (i.dx y.swap, i.dx y) :=
    (eventually_ne_nhds hx).mono fun _ => i.vel_form
  rw [dirDerivWithin_univ, e.fderiv_eq, ← dirDerivWithin_univ]
  exact (((i.ddx (swap_ne hx) _).comp (sw x v)).prod (i.ddx hx v)).eqn

private lemma Z_cap (hx : x ≠ 0) : Cap (Z x) 1 := by
  have p := rsq_pos.mpr hx
  rw [Cap, Z, abs_div, abs_of_pos p, div_le_one p]
  exact (Cap.self (sq_nonneg _)).sub (Cap.self (sq_nonneg _))

private lemma lower (hx : x ≠ 0) :
    i.g (S x) * (1 / 8) ≤ i.row x (1, 0) := by
  simpa only [row, one_mul, zero_mul, add_zero] using
    mul_le_mul_of_nonneg_left
      (Bend.lower (Z_cap hx) (i.m_mem (S x)) (i.cap_n _) (i.cap_t _)) (i.g_mem (S x)).1.le

private lemma cross (hx : x ≠ 0) : Cap (x.1 * x.2 / rsq x) 1 := by
  have p := rsq_pos.mpr hx
  rw [Cap, abs_div, abs_of_pos p, div_le_one p, ← sq_rad, sq]
  exact (show Cap x.1 (rad x) from abs_fst_le_rad x).mul (abs_snd_le_rad x)

private lemma upper (hx : x ≠ 0) {v : Plane} {r} (a : Cap v.1 r) (b : Cap v.2 r) :
    Cap (i.row x v) (rate * r) := by
  have s (w) : Cap w |w| := le_rfl
  have g := i.g_mem (S x)
  refine ((Cap.self g.1.le).mul ((a.mul (s _)).add ((b.mul (cross hx)).mul (s _)))).mono ?_
  rw [mul_one, ← mul_add, mul_comm r, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Bend.upper (Z_cap hx) (i.m_mem _) (i.cap_n _) (i.cap_t _) g (i.gentle _)) a.nn

-- Extend the bounds to x=0 by continuity.
private lemma dense_le {f g : Plane → 𝓡} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, x ≠ 0 → f x ≤ g x) (x) : f x ≤ g x :=
  have d : Dense {x : Plane | x ≠ 0} :=
    ((dense_compl_singleton (0 : 𝓡)).prod dense_univ).mono fun _ p e => p.1 (congrArg Prod.fst e)
  closure_minimal (fun z => h z) (isClosed_le hf hg) (d x)

private lemma cont (v) : Continuous (dirDerivWithin univ v i.vel) :=
  continuousOn_univ.mp (i.regular_vel.cd uniqueDiffOn_univ v).continuousOn

/-- Off-diagonal coefficients are positive and bounded below in terms of the gain. -/
lemma cooperative (x) :
    i.gain x * (1 / 8) ≤ (fderiv 𝓡 i.vel x (1, 0)).2 ∧
    i.gain x * (1 / 8) ≤ (fderiv 𝓡 i.vel x (0, 1)).1 := by
  have c : Continuous (fun x => i.gain x * (1 / 8)) :=
    (continuousOn_univ.mp i.regular_gain.continuousOn).mul (continuous_const (y := 1 / 8))
  rw [← dirDerivWithin_univ, ← dirDerivWithin_univ]
  refine ⟨dense_le c (i.cont _).snd (fun z hz => ?_) x,
    dense_le c (i.cont _).fst (fun z hz => ?_) x⟩
  · rw [i.rows hz, i.gain_eq hz]
    exact i.lower hz
  · rw [i.rows hz, i.gain_eq hz, ← swap_s]
    exact i.lower (swap_ne hz)

lemma bound (x v) : cmag (fderiv 𝓡 i.vel x v) ≤ rate * cmag v := by
  rw [← dirDerivWithin_univ]
  refine dense_le ((continuousOn_univ.mp ni_cmag.continuousOn).comp (i.cont v))
    continuous_const (fun z hz => ?_) x
  rw [Function.comp_apply, i.rows hz, cmag_plane, cmag_plane]
  exact max_le (i.upper (swap_ne hz) (le_max_right ..) (le_max_left ..))
    (i.upper hz (le_max_left ..) (le_max_right ..))

end Corner

/-! ## Jets -/

section
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]

lemma AO.diff {f : Plane → Y} {x r A B} (h : AO r f x A)
    (v) (hv : cmag v ≼ₐ B * r) : AJ r (dirDerivWithin univ v f) x (B * A) :=
  h.dirDerivWithin_span (.of_scaled (R := r) hv fun p hp => by
    change cmag _ ≼ₐ r
    ptrop [hp])

lemma cost_der {f : Plane → Y} {x r A} (h : AO r f x A) (hr : r ≠ 0) (v) :
    cmag (fderiv 𝓡 f x v) ≼ₐ cmag v / r * A := by
  rw [← dirDerivWithin_univ]
  exact (h.diff v (by ptrop [hr])).eval

end

lemma jet_ham {H : Plane → 𝓡} {x r A} (h : AO r H x A) (hr : r ≠ 0) :
    AJ r (ham H) x (r⁻¹ * A) := by
  rw [ham_dirDerivWithin]
  exact (h.diff _ (by ptrop [hr])).neg.prod (h.diff _ (by ptrop [hr]))

namespace Corner
variable (i : Corner)

lemma local_jets (x) :
    AJ (size x) i.gain x (i.gain x) ∧
    AJ (size x) i.h x (i.gain x * size x ^ 2) := by
  have id : AJ (size x) (fun y => y) x (size x) := .id (by ptrop [rad_size x]) Subset.rfl
  have d : AJ (size x) diff x (size x ^ 2) := (id.fst.pow 2).sub (id.snd.pow 2)
  have c : AJ (size x) (fun _ => 1 / 2 : Plane → 𝓡) x 1 := .const (by ptrop)
  rcases lt_or_ge (rad x) (2 * mesh) with u | u
  · have e := (continuous_rad.continuousAt.eventually (gt_mem_nhds u)).mono
      (fun y (h : rad y < _) => i.inside h.le)
    rw [(i.inside u.le).1]
    have j : AJ (size x) (fun _ => i.g (clog mesh)) x (i.g (clog mesh)) := .const (by ptrop)
    exact ⟨j.congr (e.mono fun _ => And.left),
      ((d.mul (j.mul c)).congr (e.mono fun _ => And.right)).mono (by ptrop)⟩
  have p := two.trans_le u
  have n := rad_pos.mp p
  have e : size x = rad x := max_eq_right (twice.le.trans u)
  have s : AO (size x) S x 1 :=
    ((Asymptotic.VJet.rad id n (by ptrop [e])).offset.mono (by ptrop [e])).clog p.ne'
  have z : AJ (size x) Z x 1 :=
    (d.div (Asymptotic.VJet.rsq id) (rsq_pos.mpr n).ne' (by ptrop [e])).mono (by ptrop)
  have g := (i.jet_g _).comp s.map
  have m := (i.jet_m _).comp s.map
  rw [i.gain_eq n]
  refine ⟨g.congr ((eventually_ne_nhds n).mono fun _ => i.gain_eq), ?_⟩
  exact (d.mul (g.mul (c.add (((m.mul (z.pow 2)).div
    (.const (A := 1) (by ptrop)) (by norm_num) (by ptrop)).mono (by ptrop))))).mono (by ptrop)

lemma vel_jet (x) : AJ (size x) i.vel x (i.gain x * size x) :=
  (jet_ham (i.local_jets x).2.offset (size_pos x).ne').mono (by ptrop)

lemma wait_jet (x) : AJ (size x) i.wait x (i.wait x) :=
  (i.local_jets x).1.inv (i.gain_mem x).1.ne' (by ptrop)

lemma wait_der (x) : Limited (fderiv 𝓡 i.wait x (i.vel x)) := by
  have h := cost_der (i.wait_jet x).offset (size_pos _).ne' (i.vel x)
  have e : i.wait x = (i.gain x)⁻¹ := rfl
  ptrop [h, (i.vel_jet x).eval, e]

lemma vel_der (x v) :
    cmag (fderiv 𝓡 i.vel x v) ≼ₐ i.gain x * cmag v := by
  ptrop [cost_der (i.vel_jet x).offset (size_pos _).ne' v]

lemma vel_scaled {w : VScale} {x s} (hx : w.le s (size x)) :
    VJetOffset w (w.ball s) i.vel x s := by
  have ne := (size_pos x).ne'
  have h₁ : w.le (s * (size x)⁻¹) 1 := by
    simpa [ne] using hx.mul (w.refl (size x)⁻¹)
  obtain ⟨a, b⟩ := i.gain_mem x
  have j : AO (size x) i.vel x (size x) := (i.vel_jet x).offset.mono (by ptrop [a, b])
  simpa [mul_assoc, ne] using (j.ball_promote w).shrink_ball h₁

end Corner

end HarmonicTransfer.Meridian.Long

end

end OAI.MathematicalPhysics.NavierStokes
