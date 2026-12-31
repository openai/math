module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Round
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# One cylinder of the spherical model

One cylinder's potential and metric algebra (V C5.5). `Model` bundles the hypotheses
and choice of side. Time runs toward escape in direction `d = −sign`.
Away from center, use the outgoing chart of `SphericalFit`; `T, U` are respectively
the oriented velocities in y and outgoing time, `N` the angular velocity.
`Scale` records the product metric formula. Pairing null momenta against time,
radial and angular vectors gives `Basic` (the velocity/momentum dictionary) and
`constraint` (the null condition). Time change by `B`: cylinder time velocity 1
corresponds to oriented outgoing velocity `Z/B`, oriented y velocity `R/B`.
Finally verify `horizon` with explicit lift, and `cert_speed` from an exterior
causal slope inequality.

At the top we add a few rules for `Moves`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set

section

open scoped Matrix

/-- Cross product as continuous bilinear map. -/
def Passage.crossCLM : X 3 →L[ℝ] X 3 →L[ℝ] X 3 :=
  crossProduct.toContinuousBilinearMap

namespace Moves

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x v : E}

lemma along {f : E → F} {y w} {g : F → G} (hf : Moves f x v y w)
    (hg : DifferentiableAt ℝ g y) :
    Moves (fun a => g (f a)) x v (g y) (fderiv ℝ g y w) :=
  hf.trans (of_diff hg)

lemma deriv_real {f : E → ℝ} {y w} {g : ℝ → ℝ} {d} (hf : Moves f x v y w)
    (hg : HasDerivAt g d y) :
    Moves (fun a => g (f a)) x v (g y) (d * w) :=
  (hf.deriv hg).change rfl (mul_comm ..)

lemma len_ang {n} {f : E → X n} {y w} (hf : Moves f x v y w) (hy : y ≠ 0) :
    Moves (fun a => StableAttractors.len (f a)) x v (StableAttractors.len y) (ang y ⬝ᵥ w) :=
  (hf.along (differentiableAt_len hy)).change rfl (fderiv_len_ang hy w)

lemma ang {n} {f : E → X n} {y w} (hf : Moves f x v y w) (hy : y ≠ 0) :
    Moves (fun a => ang (f a)) x v (ang y) (fderiv ℝ ang y w) :=
  hf.along (differentiableAt_ang hy)

lemma cross {f g : E → X 3} {y w z u}
    (hf : Moves f x v y w) (hg : Moves g x v z u) :
    Moves (fun a => f a ⨯₃ g a) x v (y ⨯₃ z) (y ⨯₃ u + w ⨯₃ z) :=
  (hf.map Passage.crossCLM).clm_apply hg

end Moves

end

namespace Passage
open Cyl

open Ray
open scoped Matrix

structure Model where
  a : Profile
  g : Pair
  h : Round a g
  s : Side

abbrev Round.on {a g} (h : Round a g) (s : Side) : Model := ⟨a, g, h, s⟩

namespace Model
open scoped Price

variable (M : Model)

abbrev G := M.g M.s

abbrev c := M.a.c M.s

abbrev Y := M.a.Y M.s

abbrev F := M.a.F M.s

abbrev V := M.a.pot M.s

abbrev κ := M.a.rate M.s

/-- Repelling time orientation. -/
def d : ℝ := -M.s.sign

def Y' := deriv M.Y

def f (r) := deriv M.F r / M.Y' r

def W (r) := M.V (M.Y r)

def e (z) := H M.G 0 0 z

/-- Angular momentum. -/
def J (z : Phase 3) := z.1 ⨯₃ z.2

/-- Outgoing-coordinate radial momentum, with sign chosen for nonnegativity. -/
def Z (z) := M.f (len z.1) * M.e z - M.d * (ang z.1 ⬝ᵥ z.2) / M.Y' (len z.1)

/-- Oriented radial velocity in rescaled clock. -/
def R (z) := M.e z - M.W (len z.1) * M.Z z

/-- Time change. -/
def B (z) := M.Z z + M.f (len z.1) * M.R z

lemma d_cases : M.d = 1 ∨ M.d = -1 := by
  unfold d
  cases M.s <;> simp [Side.sign]

lemma dsq : M.d ^ 2 = 1 := by price [M.d_cases]

lemma abs_d : |M.d| = 1 := by price [M.d_cases]

lemma sign : M.s.sign = -M.d := (neg_neg _).symm

section potential

variable {r : ℝ}

lemma horiz : M.V M.c = 0 := M.h.horizon _

lemma dec {y} (hy : y ≤ M.c) : deriv M.V y < 0 := M.h.dec _ y hy

lemma κ_eq : deriv M.V M.c = -(2 * M.κ) := by
  change deriv M.V M.c = -(2 * (-deriv M.V M.c / 2))
  price

lemma rate_pos : 0 < M.κ := by price [M.dec (le_refl _), M.κ_eq]

lemma regV (y) : CAt 2 M.V y :=
  (M.h.reg _).comp y (contDiffAt_const.mul contDiffAt_id)

lemma regY (hr : r ∈ Ioc 0 1) : CAt 3 M.Y r := (M.h.regY _ _ hr).1

lemma regF (hr : r ∈ Ioc 0 1) : CAt 3 M.F r := (M.h.regF _ _ hr).1

lemma regY' (hr : r ∈ Ioc 0 1) : CAt 2 M.Y' r := (M.regY hr).derivWithin le_rfl

lemma Y_pos (hr : r ∈ Ioc 0 1) : 0 < M.Y' r := (M.h.regY _ _ hr).2

lemma f_pos (hr : r ∈ Ioc 0 1) : 0 < M.f r :=
  div_pos (M.h.regF _ _ hr).2 (M.Y_pos hr)

lemma regf (hr : r ∈ Ioc 0 1) : CAt 2 M.f r :=
  ((M.regF hr).derivWithin le_rfl).div (M.regY' hr) (M.Y_pos hr).ne'

lemma regW (hr : r ∈ Ioc 0 1) : CAt 2 M.W r :=
  (M.regV _).comp _ ((M.regY hr).of_le (by decide))

lemma derY (hr : r ∈ Ioc 0 1) : HasDerivAt M.Y (M.Y' r) r :=
  ((M.regY hr).differentiableAt (by decide)).hasDerivAt

lemma derF (hr : r ∈ Ioc 0 1) : HasDerivAt M.F (M.f r * M.Y' r) r := by
  rw [f, div_mul_cancel₀ _ (M.Y_pos hr).ne']
  exact ((M.regF hr).differentiableAt (by decide)).hasDerivAt

lemma derV (y) : HasDerivAt M.V (deriv M.V y) y :=
  ((M.regV y).differentiableAt (by decide)).hasDerivAt

lemma derW (hr : r ∈ Ioc 0 1) :
    HasDerivAt M.W (deriv M.V (M.Y r) * M.Y' r) r :=
  (M.derV _).comp r (M.derY hr)

lemma hrad : (0.25 : ℝ) ∈ Ioc 0 1 := by price

lemma Y_zero : M.Y 0.25 = M.c := M.h.pos _

lemma W_zero : M.W 0.25 = 0 := by rw [W, M.Y_zero, M.horiz]

lemma Y_mono : StrictMonoOn M.Y (Ioc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioc ..)
    (fun _ hx => (M.regY hx).continuousAt.continuousWithinAt)
    (fun _ hx => M.Y_pos (interior_subset hx))

lemma Y_le (hr : r ∈ Ioc 0 1) (hb : r ≤ 0.25) : M.Y r ≤ M.c :=
  (M.Y_mono.monotoneOn hr hrad hb).trans_eq M.Y_zero

lemma W_pos (hr : r ∈ Ioc 0 1) (hb : r < 0.25) : 0 < M.W r := by
  have ha : StrictAntiOn M.V (Iic M.c) :=
    strictAntiOn_of_deriv_neg (convex_Iic ..)
      (fun y _ => (M.regV y).continuousAt.continuousWithinAt)
      (fun _ hy => M.dec (mem_Iic.mp (interior_subset hy)))
  have h := (M.Y_mono hr hrad hb).trans_eq M.Y_zero
  exact M.horiz ▸ ha h.le (mem_Iic.mpr le_rfl) h

lemma W_nonneg (hr : r ∈ Ioc 0 1) (hb : r ≤ 0.25) : 0 ≤ M.W r := by
  rcases hb.lt_or_eq with h | rfl
  · exact (M.W_pos hr h).le
  · exact M.W_zero.ge

abbrev opp := M.h.on M.s.other

lemma Y_one : M.Y 1 = -M.opp.Y 0.5 := by
  change M.a.Y M.s 1 = -M.a.Y M.s.other 0.5
  cases M.s with
  | inner =>
    have h := M.h.over 1 (by price)
    rwa [show (1.5 : ℝ) - 1 = 0.5 by price] at h
  | outer =>
    have h := M.h.over 0.5 (by price)
    rw [show (1.5 : ℝ) - 0.5 = 1 by price] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm

lemma Y_lt (hr : r ∈ Ioc 0 1) : M.Y r < -M.opp.c := by
  have h := M.Y_mono.monotoneOn hr (by price : (1 : ℝ) ∈ Ioc 0 1) hr.2
  price only [h, M.Y_one, M.opp.Y_zero,
    M.opp.Y_mono hrad (by price) (by price : (0.25 : ℝ) < 0.5)]

lemma W_neg (hr : r ∈ Ioc 0 1) (hb : 0.25 < r) : M.W r < 0 := by
  apply M.h.neg
  have h : M.a.c M.s < M.Y r := M.Y_zero.symm.trans_lt (M.Y_mono hrad hr hb)
  have h' : M.Y r < -M.a.c M.s.other := M.Y_lt hr
  revert h h'
  cases M.s <;> simp only [Side.other, Side.sign] <;> intro h h' <;> price

end potential

section geometry

/-! Metric formulas expressed at events (t,x). -/

variable {x : X 3}

lemma good (hx : len x ≤ 1) (t) : GoodAt 20 M.G (X.cons t x) :=
  M.h.good.good _ _ (show rad _ ≤ 1 by rwa [rad_cons])

lemma temp (hx : len x ≤ 1) (t) : Temporal (M.G (X.cons t x)) :=
  (M.good hx t).temporal

/-- Oriented y velocity. -/
def T (x : X 3) (v : X 4) := M.d * M.Y' (len x) * (ang x ⬝ᵥ X.tail v)

/-- Oriented outgoing-coordinate velocity. -/
def U (x : X 3) (v : X 4) := v 0 - M.f (len x) * M.T x v

def N (x : X 3) (v : X 4) := fderiv ℝ ang x (X.tail v)

variable (hx : len x ∈ Ioc 0 1)
include hx

lemma quad (t : ℝ) (v : X 4) :
    M.a.quad M.s (X.cons t x) v =
      len (N x v) ^ 2 - M.W (len x) * M.U x v ^ 2 - 2 * M.U x v * M.T x v := by
  have i := Moves.id (X.cons t x) v
  have xt : Moves X.tail (X.cons t x) v x (X.tail v) := i.tail
  have hx₀ := len_pos.mp hx.1
  have r := xt.len_ang hx₀
  have hy : fderiv ℝ (M.a.y M.s) (X.cons t x) v = M.d * M.T x v := by
    apply (r.deriv_real (M.derY hx)).velocity.trans
    rw [T]; price +ideal only [M.dsq]
  have hu : fderiv ℝ (M.a.outgoing M.s) (X.cons t x) v = M.d * M.U x v := by
    have tc := (Moves.const _ _ M.d).mul (i.apply 0)
    apply (tc.sub (r.deriv_real (M.derF hx))).velocity.trans
    rw [U, T]; price +defeq +ideal only [M.dsq]
  have hn : fderiv ℝ (fun z : X 4 => ang (X.tail z)) (X.cons t x) v = N x v :=
    (xt.ang hx₀).velocity
  simp only [Profile.quad, hu, hy, hn]
  change _ - M.W (len x) * _ - _ = _
  rcases M.d_cases with hd | hd <;> rw [hd] <;> price only

structure Scale (t : ℝ) (x : X 3) (l : ℝ) : Prop where
  pos : 0 < l
  quad (v) : (M.G (X.cons t x)).bil v v =
    l * (len (N x v) ^ 2 - M.W (len x) * M.U x v ^ 2 - 2 * M.U x v * M.T x v)
  bil (v w) : (M.G (X.cons t x)).bil v w =
    l * (N x v ⬝ᵥ N x w - M.W (len x) * M.U x v * M.U x w -
      M.U x v * M.T x w - M.T x v * M.U x w)

lemma scale (t) : ∃ l, M.Scale t x l := by
  obtain ⟨l, hl, h⟩ := M.h.metric M.s (X.cons t x) hx
  change ∀ v, (M.G _).bil v v = _ at h
  simp only [M.quad hx] at h
  refine ⟨l, hl, h, fun v w => ?_⟩
  have hn : N x (v + w) = N x v + N x w := by rw [N, X.tail_add, map_add]; rfl
  have ht : M.T x (v + w) = M.T x v + M.T x w := by
    rw [T, X.tail_add, dotProduct_add, mul_add]; rfl
  have hu : M.U x (v + w) = M.U x v + M.U x w := by
    simp only [U, Pi.add_apply, ht]; price only
  have e := h (v + w)
  rw [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_add_right,
    (M.temp hx.2 t).lorentz.symm.bil w v, h, h, hu, ht, hn, len_add_sq] at e
  price +defeq only [e]

omit hx

lemma T_dt : M.T x (X.cons 1 0) = 0 := by
  rw [T, X.tail_cons, dotProduct_zero, mul_zero]

lemma U_dt : M.U x (X.cons 1 0) = 1 := by
  rw [U, T_dt, mul_zero, sub_zero, X.cons_zero]

lemma N_dt : N x (X.cons 1 0) = 0 := by rw [N, X.tail_cons, map_zero]

include hx

lemma ang_unit : ang x ⬝ᵥ ang x = 1 := dot_of_mem_shell (ang_mem (len_pos.mp hx.1))

lemma T_rad : M.T x (X.cons 0 (ang x)) = M.d * M.Y' (len x) := by
  rw [T, X.tail_cons, ang_unit hx, mul_one]

lemma N_rad : N x (X.cons 0 (ang x)) = 0 := by
  rw [N, X.tail_cons, fderiv_ang (len_pos.mp hx.1), tanPart, ang_unit hx,
    one_smul, sub_self, smul_zero]

lemma temporal_margin : 0 < 2 - M.W (len x) * M.f (len x) := by
  have h0 : X.cons 0 (ang x) ≠ 0 := fun e =>
    ne_zero_of_mem_shell (ang_mem (len_pos.mp hx.1)) (congrArg X.tail e)
  have hp := (M.temp hx.2 0).pos h0 (by simp [dtCov])
  obtain ⟨l, h⟩ := M.scale hx 0
  rw [h.quad, N_rad hx, U, X.cons_zero, len_zero] at hp
  have hpos :
      0 < (l * M.f (len x) * M.T x (X.cons 0 (ang x)) ^ 2) *
        (2 - M.W (len x) * M.f (len x)) := by price +defeq only [hp]
  exact pos_of_mul_pos_right hpos
    (mul_nonneg (mul_nonneg h.pos.le (M.f_pos hx).le) (sq_nonneg _))

omit hx

private lemma future_scalar {w f t u v : ℝ}
    (hf : 0 < f) (hw : 0 < 2 - w * f) (hv : 0 < v)
    (he : u + f * t = v) (hc : 0 ≤ u * (2 * t + w * u)) :
    0 ≤ u ∧ 0 ≤ 2 * t + w * u := by
  rcases mul_nonneg_iff.mp hc with h | h
  · exact h
  · have n : (2 - w * f) * u + f * (2 * t + w * u) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw.le h.1)
        (mul_nonpos_of_nonneg_of_nonpos hf.le h.2)
    price only [n, he, hv]

include hx

lemma future {t} {v} (hv : (M.G (X.cons t x)).bil v v ≤ 0) (ht : 0 < v 0) :
    0 ≤ M.U x v ∧ 0 ≤ 2 * M.T x v + M.W (len x) * M.U x v := by
  apply future_scalar (u := M.U x v) (M.f_pos hx) (M.temporal_margin hx) ht (sub_add_cancel _ _)
  obtain ⟨l, h⟩ := M.scale hx t
  rw [h.quad] at hv
  price only [nonpos_of_mul_nonpos_right hv h.pos, sq_nonneg (len (N x v))]

lemma slope {t} {v} (hv : (M.G (X.cons t x)).bil v v ≤ 0) (ht : v 0 = 1) :
    -M.W (len x) ≤
      (2 - M.W (len x) * M.f (len x)) * M.T x v := by
  have h := (M.future hx hv (ht.symm ▸ zero_lt_one)).2
  rw [U, ht] at h
  price only [h]

omit hx

lemma at_center (t : ℝ) : ∃ l > 0, ∀ v w,
    (M.G (X.cons t 0)).bil v w = l * (X.tail v ⬝ᵥ X.tail w - v 0 * w 0) := by
  obtain ⟨_, _, _, hp, _, h⟩ := M.h.center M.s
  obtain ⟨l, hl, e⟩ := h (X.cons t 0) (by rwa [rad_cons, len_zero])
  change ∀ v, (M.G _).bil v v = _ at e
  simp only [Profile.flat, X.tail_cons, smul_zero, add_zero] at e
  refine ⟨l, hl, fun v w => ?_⟩
  have hg := M.temp (x := 0) (by simp) t
  have he := e (v + w)
  rw [Mat.bil_add_left, Mat.bil_add_right, Mat.bil_add_right,
    hg.lorentz.symm.bil w v, e, e, X.tail_add, Pi.add_apply, len_add_sq] at he
  price +defeq only [he]

lemma center_time (t) : Timelike (M.G (X.cons t 0)) dtCov (X.cons 1 0) := by
  obtain ⟨l, hl, h⟩ := M.at_center t
  refine ⟨?_, by simp [dtCov]⟩
  rw [h, X.tail_cons, X.cons_zero, zero_dotProduct]
  price only [hl]

end geometry

section momentum

variable {z : Phase 3}

lemma stationary (t : ℝ) (x : X 3) : M.G (X.cons t x) = M.G (X.cons 0 x) := by
  have h := M.h.periodic M.s t (X.cons 0 x)
  rwa [← X.cons_add, zero_add, add_zero] at h

lemma H_eq (t) : H M.G 0 t = M.e := by
  funext z
  unfold H event
  rw [M.stationary]
  rfl

abbrev rhs₀ := hamil M.e

abbrev v (z) := event 1 (M.rhs₀ z)

lemma rhs_eq (t) : rhs M.G 0 t = M.rhs₀ := by
  unfold rhs
  rw [M.H_eq]

lemma rayGood (hx : len z.1 ≤ 1) (hp : z.2 ≠ 0) (t) : Ray.Good M.G 0 t z :=
  good_null.mpr ⟨(M.good hx t).of_le (by decide), hp⟩

lemma null (hx : len z.1 ≤ 1) (hp : z.2 ≠ 0) :
    (M.G (X.cons 0 z.1)).bil (M.v z) (M.v z) = 0 :=
  (M.rayGood hx hp 0).lightlike.1

lemma lower (hx : len z.1 ≤ 1) (hp : z.2 ≠ 0) (t x) :
    (M.G (X.cons 0 z.1)).bil (X.cons t x) (M.v z) =
      tick M.G 0 0 z * (t * -M.e z + x ⬝ᵥ z.2) := by
  have h := M.rayGood hx hp 0
  change (M.G (event 0 z)).bil _ (event 1 (rhs M.G 0 0 z)) = _
  rw [h.base, Mat.bil_smul_right, Mat.bil_eq_dot, h.mv_velocity]
  rw [Ray.momentum, cov, X.dot_cons]
  rfl

lemma dot_ext {n} {x y : X n} (h : ∀ a : X n, a ⬝ᵥ x = a ⬝ᵥ y) : x = y := by
  funext i
  simpa using h (Pi.single i 1)

lemma center (hx : z.1 = 0) (hp : z.2 ≠ 0) :
    (M.rhs₀ z).1 = ang z.2 ∧ M.e z = len z.2 := by
  have hx' : len z.1 ≤ 1 := by simp [hx]
  have ht := (M.rayGood hx' hp 0).tick_pos
  obtain ⟨l, hl, h⟩ := M.at_center 0
  rw [← hx] at h
  have hv : len (M.rhs₀ z).1 = 1 := by
    have H := M.null hx' hp
    rw [h] at H
    change l * ((M.rhs₀ z).1 ⬝ᵥ (M.rhs₀ z).1 - 1 * 1) = 0 at H
    rw [← len_sq_dot] at H
    price only [H, hl, len_nonneg (M.rhs₀ z).1]
  have hpv : l • (M.rhs₀ z).1 = tick M.G 0 0 z • z.2 := by
    apply dot_ext
    intro a
    rw [dotProduct_smul, dotProduct_smul]
    have E := M.lower hx' hp 0 a
    rw [h, X.cons_zero, zero_mul, zero_mul, zero_add, sub_zero] at E
    exact E
  have E := congrArg ang hpv
  rw [ang_smul hl, ang_smul ht, ang_of_mem hv] at E
  have t : z.2 ⬝ᵥ (M.rhs₀ z).1 = M.e z := (M.rayGood hx' hp 0).taut_rhs
  refine ⟨E, ?_⟩
  rw [← t, E, ang, dotProduct_smul, ← len_sq_dot, smul_eq_mul, sq, inv_mul_cancel_left₀
    (len_ne_zero.mpr hp)]

variable (hx : len z.1 ∈ Ioc 0 1) (hp : z.2 ≠ 0)

structure Basic (z : Phase 3) : Prop where
  pos : 0 < M.B z
  u : M.Z z = M.B z * M.U z.1 (M.v z)
  t : M.R z = M.B z * M.T z.1 (M.v z)
  ang : J z = M.B z • (ang z.1 ⨯₃ N z.1 (M.v z))

lemma ang_cross (x : X 3) (a : X 3) :
    ang x ⬝ᵥ (a ⨯₃ x) = 0 := by
  rw [ang, smul_dotProduct, dot_cross_self, smul_zero]

lemma rot_der {x : X 3} (hx : x ≠ 0) (a : X 3) :
    fderiv ℝ ang x (a ⨯₃ x) = a ⨯₃ ang x := by
  rw [fderiv_ang hx, tanPart_of_dot (ang_cross x _), ang, map_smul]

include hx hp

lemma basic : M.Basic z := by
  obtain ⟨l, h⟩ := M.scale hx 0
  have ht := (M.rayGood hx.2 hp 0).tick_pos
  let b := l / tick M.G 0 0 z
  have aux {m q} (e : tick M.G 0 0 z * m = l * q) : m = b * q := by
    unfold b
    rw [div_mul_eq_mul_div, eq_div_iff ht.ne', ← e, mul_comm]
  -- Pair momentum against a vector: metric against v, with scale b
  have pair (t w) := aux ((M.lower hx.2 hp t w).symm.trans (h.bil _ _))
  -- Time
  have e0 := pair 1 0
  rw [T_dt, U_dt, N_dt, zero_dotProduct, zero_dotProduct] at e0
  have eh : M.e z =
      b * (M.W (len z.1) * M.U z.1 (M.v z) + M.T z.1 (M.v z)) := by price only [e0]
  -- Radial
  have er := pair 0 (ang z.1)
  rw [N_rad hx, U, T_rad M hx, X.cons_zero, zero_dotProduct, zero_mul, zero_add] at er
  have zu : M.Z z = b * M.U z.1 (M.v z) := by
    rw [Z, eh, er]
    price +ideal only [M.dsq, M.Y_pos hx]
  have rt : M.R z = b * M.T z.1 (M.v z) := by
    rw [R, zu, eh]
    price only
  -- Recover time factor
  have be : M.B z = b := by
    rw [B, zu, rt, U, show M.v z 0 = 1 by rfl]
    price only
  refine ⟨be.symm ▸ div_pos h.pos ht, by rwa [be], by rwa [be], ?_⟩
  -- Angular, tested against rotations
  rw [be]
  apply dot_ext
  intro a
  let w := X.cons 0 (a ⨯₃ z.1)
  have tw : M.T z.1 w = 0 := by
    rw [T, X.tail_cons, ang_cross, mul_zero]
  have uw : M.U z.1 w = 0 := by rw [U, tw, mul_zero, sub_zero]; rfl
  have nw : N z.1 w = a ⨯₃ ang z.1 := rot_der (len_pos.mp hx.1) _
  have ee := pair 0 (a ⨯₃ z.1)
  rw [zero_mul, zero_add, tw, uw, nw] at ee
  rw [J, ← triple_product_permutation z.2, dotProduct_comm, ee, dotProduct_smul,
    ← triple_product_permutation (N z.1 (M.v z)), dotProduct_comm (N z.1 (M.v z)), smul_eq_mul]
  simp only [mul_zero, zero_mul, sub_zero]

lemma B_pos : 0 < M.B z := (M.basic hx hp).pos

lemma Z_nonneg : 0 ≤ M.Z z := by
  rw [(M.basic hx hp).u]
  apply mul_nonneg (M.B_pos hx hp).le
  exact (M.future hx (M.null hx.2 hp).le (show (0 : ℝ) < 1 by norm_num)).1

omit hx hp in
lemma N_dot {x : X 3} (hx : x ≠ 0) (v) : ang x ⬝ᵥ N x v = 0 := by
  rw [N, fderiv_ang hx, dotProduct_smul, dot_tanPart (ang_mem hx), smul_zero]

lemma angle_speed : fderiv ℝ ang z.1 (M.rhs₀ z).1 =
    (M.B z)⁻¹ • (J z ⨯₃ ang z.1) := by
  change N z.1 (M.v z) = _
  rw [(M.basic hx hp).ang, map_smul, LinearMap.smul_apply, inv_smul_smul₀ (M.B_pos hx hp).ne',
    cross_cross_eq_smul_sub_smul, ang_unit hx, one_smul, dotProduct_comm, N_dot (len_pos.mp hx.1),
    zero_smul, sub_zero]

lemma radial_speed :
    M.Y' (len z.1) * fderiv ℝ len z.1 (M.rhs₀ z).1 =
      M.d * M.R z / M.B z := by
  rw [fderiv_len_ang (len_pos.mp hx.1)]
  rw [(M.basic hx hp).t, T]
  change _ = M.d * (M.B z * (M.d * _ * (ang z.1 ⬝ᵥ (M.rhs₀ z).1))) / _
  price +ideal only [M.dsq, M.B_pos hx hp]

lemma constraint :
    J z ⬝ᵥ J z - 2 * M.e z * M.Z z + M.W (len z.1) * M.Z z ^ 2 = 0 := by
  obtain ⟨l, h⟩ := M.scale hx 0
  have hv := M.null hx.2 hp
  rw [h.quad, len_sq_dot] at hv
  have hv' := (mul_eq_zero.mp hv).resolve_left h.pos.ne'
  have he : M.e z = M.R z + M.W (len z.1) * M.Z z := (sub_add_cancel ..).symm
  rw [(M.basic hx hp).ang, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    cross_dot_cross, ang_unit hx, one_mul, N_dot (len_pos.mp hx.1), zero_mul, sub_zero,
    he, (M.basic hx hp).u, (M.basic hx hp).t]
  price +ideal +defeq only [hv']

lemma constraint_R :
    M.R z ^ 2 = M.e z ^ 2 - M.W (len z.1) * len (J z) ^ 2 := by
  rw [R, len_sq_dot]
  price +ideal +defeq only [M.constraint hx hp]

lemma constraint_Z :
    len (J z) ^ 2 = (M.e z + M.R z) * M.Z z := by
  rw [R, len_sq_dot]
  price +defeq only [M.constraint hx hp]

omit hx hp in
lemma R_eq (z) : M.R z = M.e z - M.W (len z.1) * M.Z z := rfl

lemma oriented : 0 ≤ M.e z + M.R z := by
  have hf := (M.future hx (M.null hx.2 hp).le
    (show (0 : ℝ) < 1 by norm_num)).2
  have he : M.e z = M.R z + M.W (len z.1) * M.Z z := (sub_add_cancel ..).symm
  rw [he, (M.basic hx hp).u, (M.basic hx hp).t]
  price only [mul_nonneg (M.B_pos hx hp).le hf]

lemma outgoing (hz : M.Z z = 0) :
    J z = 0 ∧ M.R z = M.e z ∧ 0 < M.e z := by
  have r : M.R z = M.e z := by rw [R, hz, mul_zero, sub_zero]
  have hb := M.B_pos hx hp
  rw [B, hz, r, zero_add] at hb
  exact ⟨len_eq_zero.mp (by price only [M.constraint_Z hx hp, hz]), r,
    pos_of_mul_pos_right hb (M.f_pos hx).le⟩

lemma e_nonneg (hi : len z.1 ≤ 0.25) : 0 ≤ M.e z := by
  price only [M.R_eq z, M.W_nonneg hx hi, M.Z_nonneg hx hp, M.oriented hx hp]

lemma e_pos (hi : len z.1 < 0.25) : 0 < M.e z := by
  rcases (M.Z_nonneg hx hp).eq_or_lt with hz | hz
  · exact (M.outgoing hx hp hz.symm).2.2
  price only [hz, M.R_eq z, M.W_pos hx hi, M.oriented hx hp]

omit hx hp

lemma horiz_R (hi : len z.1 = 0.25) : M.R z = M.e z := by
  rw [R, hi, M.W_zero, zero_mul, sub_zero]

lemma angular_basis {a x : X 3} (ha : a ≠ 0) (h : a ⨯₃ x = 0) :
    x = (ang a ⬝ᵥ x) • ang a := by
  have t : ang a ⨯₃ x = 0 := by rw [ang, map_smul, LinearMap.smul_apply, h, smul_zero]
  have hh := cross_cross_eq_smul_sub_smul (ang a) x (ang a)
  rw [t, LinearMap.map_zero, LinearMap.zero_apply, dot_of_mem_shell (ang_mem ha),
    one_smul, dotProduct_comm] at hh
  exact sub_eq_zero.mp hh.symm

include hx hp

lemma generator (hi : len z.1 = 0.25) (he : M.e z = 0) :
    M.B z = M.Z z ∧
    z.2 = (M.Y' 0.25 * M.Z z) • (M.s.sign • ang z.1) := by
  have r := M.horiz_R hi
  have j : J z = 0 :=
    len_eq_zero.mp (by price only [he, r, M.constraint_Z hx hp])
  refine ⟨by rw [B, r, he, mul_zero, add_zero], (angular_basis (len_pos.mp hx.1) j).trans ?_⟩
  rw [smul_smul]
  congr 1
  rw [M.sign, ← hi, Z, he]
  price +ideal only [M.dsq, M.Y_pos hx]

lemma generator_e (hi : len z.1 = 0.25)
    {l : ℝ} (hl : 0 < l) (hg : z.2 = l • (M.s.sign • ang z.1)) :
    M.e z = 0 := by
  have he : z.2 ⬝ᵥ (M.rhs₀ z).1 = M.e z := (M.rayGood hx.2 hp 0).taut_rhs
  rw [hg, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, M.sign] at he
  have hy := (M.basic hx hp).t
  rw [M.horiz_R hi, T] at hy
  change M.e z = _ * (_ * (ang z.1 ⬝ᵥ (M.rhs₀ z).1)) at hy
  price only [hy, he, hl, M.B_pos hx hp, M.Y_pos hx]

omit hx hp

lemma e_dil {c} (hc : 0 ≤ c) (z) : M.e (dil c z) = c * M.e z := by
  simpa only [mul_zero] using! ham_dil (M.G (event 0 z)) 0 hc z.2

lemma J_dil (c z) : J (dil c z) = c • J z := map_smul _ _ _

lemma Z_dil {c} (hc : 0 ≤ c) (z) : M.Z (dil c z) = c * M.Z z := by
  rw [Z, M.e_dil hc, Z]
  change M.f (len z.1) * _ - M.d * (ang z.1 ⬝ᵥ c • z.2) / M.Y' (len z.1) = _
  rw [dotProduct_smul, smul_eq_mul]; price only

end momentum

section horizon

lemma sign_unit {x : X 3} (hx : x ∈ shell 3) : M.s.sign • x ∈ shell 3 := by
  change len _ = _
  rw [len_smul, M.sign, abs_neg, M.abs_d, one_mul]; exact hx

lemma normal_cons (t : ℝ) {x : X 3} (hx : 0 < len x) :
    normal M.s sphereH (X.cons t x) = X.cons 0 (M.s.sign • ang x) := by
  rw [normal, ← mul_zero M.s.sign, X.cons_smul]
  congr 1
  funext i
  let n := X.cons 0 (ang x)
  let y := X.cons t x
  let v : X 4 := Pi.single i 1
  change fderiv ℝ (fun z => rad z - 0.25) y v = _
  have hi : n ⬝ᵥ v = n i := by simp [v]
  rw [fderiv_sub_const, fderiv_rad (x := y) hx]
  unfold n at hi
  rw [X.dot_tail, X.cons_zero, X.tail_cons, zero_mul, zero_add] at hi
  exact hi

lemma horizon (k) : IsHorizon k M.s M.G univ sphereH where
  radial _ := rfl
  axis _ := rfl
  reg _ _ _ := contDiffAt_const
  range _ _ := by unfold sphereH; price
  null y _ := by
    rw [← X.cons_tail y]
    generalize y 0 = t
    generalize X.tail y = x
    intro hx
    have hi : len x = 0.25 := sub_eq_zero.mp hx
    have hr : len x ∈ Ioc 0 1 := hi ▸ hrad
    have hp := ne_zero_of_mem_shell (M.sign_unit (ang_mem (len_pos.mp hr.1)))
    rw [M.normal_cons t hr.1, M.stationary]
    have he := M.generator_e (z := (x, _)) hr hp hi one_pos (one_smul ..).symm
    change ham (M.G (X.cons 0 x)) 0 (M.s.sign • ang x) = 0 at he
    have h := lightlike_vel (M.temp hr.2 0) hp
    rwa [vel, cov, he, neg_zero] at h

def pole (θ : X 3) : Phase 3 :=
  ((0.25 : ℝ) • θ, M.s.sign • θ)

lemma pole_r {θ} (hθ : θ ∈ shell 3) : len (M.pole θ).1 = 0.25 := by
  change len θ = 1 at hθ
  simp only [pole, len_smul, hθ, mul_one]
  price

lemma pole_ang {θ} (hθ : θ ∈ shell 3) : ang (M.pole θ).1 = θ :=
  (ang_smul (by price : (0 : ℝ) < 0.25) _).trans (ang_of_mem hθ)

lemma pole_freq {θ} (hθ : θ ∈ shell 3) : freq (M.pole θ) = 1 := M.sign_unit hθ

lemma pole_ne {θ} (hθ : θ ∈ shell 3) : (M.pole θ).2 ≠ 0 :=
  ne_zero_of_mem_shell (M.sign_unit hθ)

lemma lift (t) {θ} (hθ : θ ≠ 0) :
    horLift M.s sphereH t θ = M.pole (ang θ) := by
  have hu := ang_mem hθ
  let x := (M.pole (ang θ)).1
  have hr : 0 < len x := lt_of_lt_of_eq (by price) (M.pole_r hu).symm
  refine Prod.ext rfl ?_
  change ang (X.tail (normal M.s sphereH (X.cons t x))) = _
  rw [M.normal_cons _ hr, X.tail_cons, show ang x = _ from M.pole_ang hu]
  exact ang_of_mem (M.sign_unit hu)

lemma pole_e {θ} (hθ : θ ∈ shell 3) : M.e (M.pole θ) = 0 :=
  M.generator_e ((M.pole_r hθ).symm ▸ hrad) (M.pole_ne hθ) (M.pole_r hθ) one_pos
    (by rw [one_smul, M.pole_ang hθ]; rfl)

lemma generator_pole {z} (hi : len z.1 = 0.25) (hp : z.2 ≠ 0) (he : M.e z = 0) :
    freq z = M.Y' 0.25 * M.Z z ∧ dir z = M.pole (ang z.1) := by
  have hr : len z.1 ∈ Ioc 0 1 := hi ▸ hrad
  have hu : len (M.s.sign • ang z.1) = 1 :=
    M.sign_unit (ang_mem (len_pos.mp hr.1))
  obtain ⟨hb, hg⟩ := M.generator hr hp hi he
  have hpos := mul_pos (M.Y_pos hrad) ((M.B_pos hr hp).trans_eq hb)
  have hf : freq z = _ := show freq z = M.Y' 0.25 * M.Z z by
    rw [freq, hg, len_smul, hu, mul_one, abs_of_pos hpos]
  refine ⟨hf, Prod.ext ?_ ?_⟩
  · exact show z.1 = (0.25 : ℝ) • _ by rw [← hi, len_smul_ang]
  · change (freq z)⁻¹ • z.2 = M.s.sign • ang z.1
    rw [hf, hg, inv_smul_smul₀ hpos.ne']

end horizon

lemma cert_speed :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∀ x ∈ tube 1, 0.25 ≤ rad x →
      ∀ v : X 4, v 0 = 1 → Future (M.G x) dtCov v →
        c * (rad x - 0.25) ≤ -M.s.sign * fderiv ℝ rad x v := by
  let g (r) := (2 - M.W r * M.f r) * M.Y' r
  let q (r) := -dslope M.W 0.25 r / g r
  have hg {r} (hr : r ∈ Ioc 0 1) : 0 < g r := by
    have hx : len (Pi.single (0 : Fin 3) r) = r :=
      (len_single ..).trans (abs_of_pos hr.1)
    exact mul_pos (hx ▸ M.temporal_margin (hx.symm ▸ hr)) (M.Y_pos hr)
  have sub : Icc (0.25 : ℝ) 1 ⊆ Ioc 0 1 := fun _ h => by price
  have hc : ContinuousOn q (Ioc 0 1) := by
    have h : ContinuousOn (dslope M.W 0.25) (Ioc 0 1) :=
      (continuousOn_dslope (Ioc_mem_nhds hrad.1 (by price))).mpr
        ⟨fun _ h => (M.regW h).continuousAt.continuousWithinAt, (M.derW hrad).differentiableAt⟩
    apply h.neg.div _ (fun r hr => (hg hr).ne')
    intro r hr
    exact ((continuousAt_const.sub ((M.regW hr).continuousAt.mul
      (M.regf hr).continuousAt)).mul (M.regY' hr).continuousAt).continuousWithinAt
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hrad.2) (hc.mono sub)
  have he (r) : (r - 0.25) * dslope M.W 0.25 r = M.W r := by
    simpa only [M.W_zero, sub_zero, smul_eq_mul] using sub_smul_dslope M.W 0.25 r
  have hq : 0 < q s := by
    refine div_pos (neg_pos.mpr ?_) (hg (sub hs))
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, dslope_same, (M.derW hrad).deriv, M.Y_zero]
      exact mul_neg_of_neg_of_pos (M.dec le_rfl) (M.Y_pos hrad)
    · price only [he s, h, M.W_neg (sub hs) h]
  refine ⟨min 1 (q s), by price only [hq], ?_⟩
  intro x
  rw [← X.cons_tail x]
  generalize x 0 = t
  generalize X.tail x = y
  intro hx h v ht hv
  have hy : len y ∈ Icc 0.25 1 := ⟨h, hx⟩
  apply le_trans (mul_le_mul_of_nonneg_right
    ((min_le_right ..).trans (hm hy)) (sub_nonneg.mpr h))
  rw [rad_cons, fderiv_rad (show 0 < rad (X.cons t y) from (sub hy).1), X.tail_cons]
  unfold q
  rw [div_mul_eq_mul_div, div_le_iff₀ (hg (sub hy)), neg_mul, mul_comm _ (len y - _),
    he, M.sign, neg_neg]
  apply (M.slope (sub hy) hv.1 ht).trans_eq
  unfold T g; price +defeq only

end Model

end Passage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
