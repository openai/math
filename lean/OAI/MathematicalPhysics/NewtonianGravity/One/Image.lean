module

public import OAI.MathematicalPhysics.NewtonianGravity.One.ImageDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
public import OAI.MathematicalPhysics.NewtonianGravity.One.Train.Speed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Terminal ticket chart

Paper I §J.4. Algebra of the change of variables of `ImageDefs`.
Inversion on the good geographic and ellipse patches
(`Train.Offer.inverse`, `Train.Book.inverse`), and openness.
Compatibility with the kinetic formulas of the sticking prediction
and changes of frame and units.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Geographic NC
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastCoord OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM

set_option maxSynthPendingDepth 3

@[expose] section
namespace HalfChartCache

-- Use standard box/cache also on the Center block in Look.
scoped instance (d : ℕ) : FastBox (Center d) := {}
scoped instance (priority := 1001) (d : ℕ) : Coord (Center d) := inferInstance
scoped instance (d : ℕ) : NCInner (V d) := inferInstance

end HalfChartCache
end
open scoped HalfChartCache

/-! ## Ellipse coordinates -/

namespace Ell

variable {d : ℕ} {J : Biv d} {v ℓ : V d} {x : Ray d} {c : Biv d × ℝ}

/-! ### Apocenter coordinates -/

lemma encode_scale (x : Ray d) (t : ℝ) :
    encode (x.1, t • x.2) = t • encode x := by
  unfold encode
  vector

private def probe (c : Biv d × ℝ) : V d := c.2 • axis d 0 - spin c.1 (axis d 0)

private def dir (c : Biv d × ℝ) : V d := spin c.1 (probe c)

private lemma dir_pos (hc : spin c.1 (axis d 0) ≠ 0) : 0 < ⟪axis d 0, dir c⟫ := by
  rw [dir, real_inner_comm, spin_skew, probe, inner_sub_left, real_inner_smul_left,
    inner_self_spin, real_inner_self_eq_norm_sq]
  est [norm_pos_iff.mpr hc]

private lemma dir_ne (hc : spin c.1 (axis d 0) ≠ 0) : dir c ≠ 0 := by
  intro h
  have := dir_pos hc
  rw [h, inner_zero_right] at this
  exact lt_irrefl _ this

private lemma inner_probe (c : Biv d × ℝ) (u : V d) :
    ⟪u, probe c⟫ = c.2 * ⟪axis d 0, u⟫ + ⟪axis d 0, spin c.1 u⟫ := by
  unfold probe
  vector [spin_skew c.1 u (axis d 0)]

lemma Patch.recover_p (hx : Patch x) : spin (encode x).1 x.1 = x.2 := by
  change spin (wedge x.1 x.2) x.1 = _
  rw [spin_wedge, real_inner_self_eq_norm_sq, hx.ray.1, one_pow, one_smul,
    real_inner_comm, hx.ray.2, zero_smul, sub_zero]

lemma Patch.spin_ne (hx : Patch x) : spin (encode x).1 (axis d 0) ≠ 0 := by
  have h : 0 < ⟪spin (encode x).1 (axis d 0), x.2⟫ := by
    change 0 < ⟪spin (wedge x.1 x.2) (axis d 0), x.2⟫
    rw [spin_wedge, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_smul_left, hx.ray.2, real_inner_comm]
    est [hx.pos, norm_pos_iff.mpr hx.ne]
  intro e0
  rw [e0, inner_zero_left] at h
  exact lt_irrefl _ h

lemma decode_encode (hx : Patch x) : decode (encode x) = x := by
  have hp : ⟪x.1, probe (encode x)⟫ = 0 := by
    rw [inner_probe, hx.recover_p]
    change -_ / _ * _ + _ = _
    rw [div_mul_cancel₀ _ hx.pos.ne', neg_add_cancel]
  -- Hence the direction vector is a multiple of x.1.
  let t := - ⟪x.2, probe (encode x)⟫
  have hd : dir (encode x) = t • x.1 := by
    change spin (wedge x.1 x.2) _ = (-_) • _
    rw [spin_wedge, hp, zero_smul, zero_sub, neg_smul]
  have ht : 0 < t := by
    have h := dir_pos hx.spin_ne
    rw [hd, real_inner_smul_right] at h
    est [h, hx.pos]
  change (unitDir (dir (encode x)), spin (encode x).1 (unitDir (dir (encode x)))) = x
  rw [hd, unitDir_smul ht, unitDir_eq_self hx.ray.1, hx.recover_p]

private lemma wedge_decode (hd : d = 2 ∨ d = 3) (hc : spin c.1 (axis d 0) ≠ 0) :
    wedge (decode c).1 (decode c).2 = c.1 := by
  have hu : ⟪(decode c).1, (decode c).1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖unitDir (dir c)‖ ^ 2 = _
    rw [norm_unitDir (dir_ne hc), one_pow]
  change wedge _ (spin c.1 (decode c).1) = _
  rcases hd with rfl | rfl
  · rw [biv_two (wedge _ _), ← inner_perp_left, spin_two, smul_apply,
      real_inner_smul_right, inner_perp_perp, hu, mul_one, ← biv_two]
  · have hperp : ⟪(decode c).1, c.1⟫ = 0 := by
      change ⟪_ • dir c, c.1⟫ = 0
      rw [real_inner_smul_left, dir, spin_three, inner_wedge_left', mul_zero]
    rw [spin_three, wedge_wedge', hu, hperp, one_smul, zero_smul, sub_zero]

lemma patch_decode (hd : d = 2 ∨ d = 3) (hc : spin c.1 (axis d 0) ≠ 0) : Patch (decode c) where
  ray := ⟨norm_unitDir (dir_ne hc), inner_self_spin ..⟩
  pos := by
    change 0 < ⟪axis d 0, ‖dir c‖⁻¹ • dir c⟫
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (dir_ne hc))) (dir_pos hc)
  ne := by
    intro h
    apply hc
    rw [← wedge_decode hd hc, h]
    vector

lemma encode_decode (hd : d = 2 ∨ d = 3) (hc : spin c.1 (axis d 0) ≠ 0) :
    encode (decode c) = c := by
  refine Prod.ext (wedge_decode hd hc) ((div_eq_iff (patch_decode hd hc).pos.ne').mpr ?_)
  have h : ⟪(decode c).1, probe c⟫ = 0 := by
    change ⟪_ • dir c, _⟫ = 0
    rw [real_inner_smul_left, dir, inner_spin_self, mul_zero]
  rw [inner_probe] at h
  exact (neg_eq_iff_add_eq_zero).mpr ((add_comm ..).trans h)

/-! ### The velocity constraint -/

section

variable (hd : d = 2 ∨ d = 3)
include hd

private lemma axis_unit : ⟪axis d 0, axis d 0⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_axis (by omega), one_pow]

lemma inner_transverse (ℓ : V d) : ⟪axis d 0, transverse ℓ⟫ = 0 := by
  unfold transverse
  vector [axis_unit hd]

lemma spin_mom (hv : ⟪axis d 0, v⟫ ≠ 0) (J : Biv d) (ℓ : V d) :
    spin (mom J v ℓ) (axis d 0) = transverse ℓ := by
  unfold mom
  vector [hv, inner_self_spin J (axis d 0), inner_transverse hd ℓ,
    spin_wedge v (spin J (axis d 0) - transverse ℓ) (axis d 0)]

omit hd in
lemma mom_fits (J : Biv d) (v ℓ : V d) : Fits J v (mom J v ℓ) :=
  ⟨⟪axis d 0, v⟫⁻¹ • (spin J (axis d 0) - transverse ℓ), by rw [mom, sub_sub_cancel, map_smul]⟩

omit hd in
lemma mom_eq (hv : ⟪axis d 0, v⟫ ≠ 0) {G : Biv d} (h : Fits J v G)
    (hg : spin G (axis d 0) = transverse ℓ) : mom J v ℓ = G := by
  obtain ⟨p, hp⟩ := h
  have he : spin J (axis d 0) - transverse ℓ = spin (J - G) (axis d 0) := by
    vector [hg]
  rw [mom, he, hp, spin_wedge]
  vector [hv, hp, wedge_self v]

lemma inner_read (x : Ray d) : ⟪axis d 0, read x⟫ = (encode x).2 := by
  unfold read
  vector [axis_unit hd, inner_self_spin (encode x).1 (axis d 0)]

lemma transverse_read (x : Ray d) :
    transverse (read x) = spin (encode x).1 (axis d 0) := by
  rw [transverse, inner_read hd, read, add_sub_cancel_left]

lemma Patch.transverse_ne (hx : Patch x) : transverse (read x) ≠ 0 :=
  transverse_read hd x ▸ hx.spin_ne

lemma mom_read (hv : ⟪axis d 0, v⟫ ≠ 0) (h : Fits J v (encode x).1) :
    mom J v (read x) = (encode x).1 :=
  mom_eq hv h (transverse_read hd x).symm

lemma put_read (hv : ⟪axis d 0, v⟫ ≠ 0) (hx : Patch x) (h : Fits J v (encode x).1) :
    put J v (read x) = x := by
  rw [put, mom_read hd hv h, inner_read hd, decode_encode hx]

variable (hv : ⟪axis d 0, v⟫ ≠ 0) (hℓ : transverse ℓ ≠ 0)
include hv hℓ

lemma patch_put (j : Biv d) : Patch (put j v ℓ) :=
  patch_decode hd (by simpa only [spin_mom hd hv])

lemma encode_put (j : Biv d) :
    encode (put j v ℓ) = (mom j v ℓ, ⟪axis d 0, ℓ⟫) :=
  encode_decode hd (by simpa only [spin_mom hd hv])

lemma read_put (j : Biv d) : read (put j v ℓ) = ℓ := by
  rw [read, encode_put hd hv hℓ, spin_mom hd hv, transverse, add_sub_cancel]

end

/-! ### Regularity -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {z : E}

@[nc] lemma ncAt_encode {f : E → Ray d} (hf : NCAt f z) (h : ⟪axis d 0, (f z).1⟫ ≠ 0) :
    NCAt (fun t => encode (f t)) z := by
  unfold encode
  nc

@[nc] lemma ncAt_read {f : E → Ray d} (hf : NCAt f z) (h : ⟪axis d 0, (f z).1⟫ ≠ 0) :
    NCAt (fun t => read (f t)) z := by
  unfold read
  nc

@[nc] lemma ncAt_decode {f : E → Biv d × ℝ} (hf : NCAt f z) (h : spin (f z).1 (axis d 0) ≠ 0) :
    NCAt (fun t => decode (f t)) z := by
  have hd : NCAt (fun t => dir (f t)) z := by
    unfold dir probe
    nc
  change NCAt (fun t => (unitDir (dir (f t)), spin (f t).1 (unitDir (dir (f t))))) _
  unfold unitDir
  nc [dir_ne h, norm_ne_zero_iff.mpr (dir_ne h)]

variable {j : E → Biv d} {u L : E → V d}

@[nc] lemma ncAt_transverse (hL : NCAt L z) :
    NCAt (fun t => transverse (L t)) z := by
  unfold transverse
  nc

@[nc] lemma ncAt_mom (hj : NCAt j z) (hu : NCAt u z) (hL : NCAt L z)
    (hv : ⟪axis d 0, u z⟫ ≠ 0) :
    NCAt (fun t => mom (j t) (u t) (L t)) z := by
  unfold mom
  nc

@[nc] lemma ncAt_put (hj : NCAt j z) (hu : NCAt u z) (hL : NCAt L z)
    (hd : d = 2 ∨ d = 3) (hv : ⟪axis d 0, u z⟫ ≠ 0) (hℓ : transverse (L z) ≠ 0) :
    NCAt (fun t => put (j t) (u t) (L t)) z := by
  unfold put
  nc
  simpa only [spin_mom hd hv]

end Ell

/-! ## Prediction from a look -/

namespace Train

variable {d : ℕ} {ι κ : Type}

lemma bindingOf_pos {U : Triple.Scale} (hU : U.Pos) (u : ℝ) :
    0 < bindingOf U u := by
  rw [bindingOf]
  est [hU.vel]

section

variable (T : Train ι κ) {m : Mass ι}

lemma circOf_pos (hm : m.Pos) {U : Triple.Scale} (hU : U.Pos) (u : ℝ) :
    0 < T.circOf m U u := by
  rw [circOf, Kepler.action]
  est [bindingOf_pos hU u, T.k_pos hm]

variable [Fintype κ] {i : Option κ} {y : Y κ d} {e : ℝ}

lemma vSpeed_units (T : Train ι κ) (m : Mass ι) (i) (y : Y κ d) (e) (v : V d) :
    T.vSpeed m i (T.units m i y e) v = T.speed m i y e v := rfl

private lemma binding_aux {U : Triple.Scale} (hU : U.Pos) {r : ℝ} (hr : 0 < r) (v : ℝ) :
    bindingOf U (Real.sqrt r / U.vel * v) = U.energy / 2 + r * v ^ 2 / 2 := by
  unfold bindingOf
  vector [hU.vel_sq, hU.vel, Real.sq_sqrt hr.le]

variable (hm : m.Pos) (he : e < Y.kinetic (Y.joined (T.sep m) i) y)
include hm he

lemma bindingOf_speed (v : V d) :
    bindingOf (T.units m i y e) (T.speed m i y e v) = T.bind m i y e v := by
  rw [speed, speedCoeff, binding_aux (T.units_pos hm he) (Y.red_pos (T.sep_pos hm) i),
    T.units_energy hm he, T.bind_eq hm]
  est

lemma circOf_speed (v : V d) :
    T.circOf m (T.units m i y e) (T.speed m i y e v) = T.circ m i y e v := by
  rw [circOf, T.bindingOf_speed hm he, circ]

end

/-! ### Building an image from two geographic rays -/

@[expose] section

variable (T : Train ι κ) (m : Mass ι) (i : Option κ) (s : Side) (sgn : ℝ)
    (U : Triple.Scale) (w : Spinor d)

/-- Build split velocity from speed and direction-ray. -/
def splitVelocity (u : ℝ) (n : V d) : V d :=
  (s.time (T.rel m i) * U.vel * u) • n

/-- Build image from the two geographic rays. -/
def buildImage (u : ℝ) (Q : V d →L[ℝ] V d) (x : Rays d) : V d × Ray d :=
  (T.splitVelocity m i s U u (Q x.1.1),
    Q x.2.1, T.circOf m U u • Q x.2.2)

lemma image_eq (b : Look d) :
    T.image m i s sgn U w b =
      T.buildImage m i s U b.speed (sgn • w.frame)
        (reduced b.yaw (w.I / T.circOf m U b.speed) b.shape) := rfl

end

/-! ### Change of frame and units -/

section

variable (T : Train ι κ) (m : Mass ι) (i : Option κ) (s : Side) (sgn : ℝ)
  {σ : ℝ} {U U' : Triple.Scale} {w w' : Spinor d}
  (hσ : 0 < σ) (hv : U'.vel = σ * U.vel) {Q : V d →L[ℝ] V d}
  (hI : w'.I = σ⁻¹ * w.I) (hQ : w'.frame = Q * w.frame)

include hv

lemma bindingOf_rescale (u : ℝ) : bindingOf U' u = σ ^ 2 * bindingOf U u := by
  rw [bindingOf, bindingOf, hv, mul_pow, mul_assoc, mul_div_assoc]

include hσ

lemma circOf_rescale (u : ℝ) : T.circOf m U' u = σ⁻¹ * T.circOf m U u := by
  rw [circOf, bindingOf_rescale hv, ← mul_neg, action_rescale _ _ hσ, circOf]

omit hσ in
lemma splitVelocity_rescale (u : ℝ) (R : V d →L[ℝ] V d) (n : V d) :
    T.splitVelocity m i s U' u (R n) = σ • R (T.splitVelocity m i s U u n) := by
  unfold splitVelocity
  vector [hv]

include hI

lemma ratio_rescale (u : ℝ) : w'.I / T.circOf m U' u = w.I / T.circOf m U u := by
  rw [hI, T.circOf_rescale m hσ hv, mul_div_mul_left _ _ (inv_pos.mpr hσ).ne']

include hQ

lemma image_rescale (b : Look d) :
    T.image m i s sgn U' w' b =
      let x := T.image m i s sgn U w b
      (σ • Q x.1, Q x.2.1, σ⁻¹ • Q x.2.2) := by
  rw [image_eq, image_eq, T.ratio_rescale m hσ hv hI, hQ, ← mul_smul_comm]
  generalize reduced .. = x
  dsimp only [buildImage]
  simp only [mul_apply_eq_comp, T.splitVelocity_rescale m i s hv,
    T.circOf_rescale m hσ hv, mul_smul, map_smul]

end

/-! ### Splitting and reading velocity -/

section

private lemma abs_orientation (s : Side) (i : Option κ) :
    |s.time 1 * sign i| = 1 := by
  rw [abs_mul, abs_sign]
  cases s <;> simp [Side.time]

variable (T : Train ι κ) {m : Mass ι} (i : Option κ) (s : Side)

private lemma velocity_eq (m : Mass ι) (U : Triple.Scale) (u : ℝ) (n : V d) :
    T.splitVelocity m i s U u n =
      (s.time 1 * sign i * (u / (Real.sqrt (Y.red (T.sep m) i) / U.vel))) • n := by
  rw [splitVelocity, rel, div_div_eq_mul_div]
  congr 1
  cases s <;> simp only [Side.time] <;> est

variable {U : Triple.Scale} (hm : m.Pos) (hU : U.Pos)
include hm hU

private lemma coeff_pos : 0 < Real.sqrt (Y.red (T.sep m) i) / U.vel :=
  div_pos (Real.sqrt_pos_of_pos (Y.red_pos (T.sep_pos hm) i)) hU.vel

lemma vSpeed_splitVelocity {u : ℝ} {n : V d} (hu : 0 < u) (hn : ‖n‖ = 1) :
    T.vSpeed m i U (T.splitVelocity m i s U u n) = u := by
  have hc := T.coeff_pos i hm hU
  rw [vSpeed, velocity_eq, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_mul,
      abs_orientation, one_mul, abs_of_pos (div_pos hu hc), mul_div_cancel₀ _ hc.ne']

lemma splitVelocity_vSpeed (v : V d) :
    T.splitVelocity m i s U (T.vSpeed m i U v) (ray i (s.time 1) v) = v := by
  rw [velocity_eq, vSpeed, ray, smul_smul, mul_div_cancel_left₀ _ (T.coeff_pos i hm hU).ne',
    mul_right_comm, ← sq, ← sq_abs, abs_orientation, one_pow, one_mul, norm_smul_unitDir]

lemma splitVelocity_factor_ne {u : ℝ} (hu : 0 < u) :
    s.time (T.rel m i) * U.vel * u ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ hU.vel.ne') hu.ne'
  cases s <;> simp [Side.time, T.rel_ne hm i]

lemma ray_splitVelocity {u : ℝ} {n : V d} (hu : 0 < u) (hn : ‖n‖ = 1) :
    ray i (s.time 1) (T.splitVelocity m i s U u n) = n := by
  have h := T.splitVelocity_vSpeed i s hm hU (T.splitVelocity m i s U u n)
  rw [T.vSpeed_splitVelocity i s hm hU hu hn] at h
  exact smul_right_injective _ (T.splitVelocity_factor_ne i s hm hU hu) h

end

/-! ### The angular constraint -/

lemma isOrth_signedFrame (hd : d = 2 ∨ d = 3) {sgn : ℝ} (hs : |sgn| = 1)
    {w : Spinor d} (hw : w ≠ 0) :
    IsOrth (sgn • w.frame) := by
  intro x
  rw [smul_apply, norm_smul, Real.norm_eq_abs, hs, one_mul,
    (Spinor.isRot_frame hd hw).isOrth x]

private lemma fits_aux {sgn : ℝ} (hs : |sgn| = 1) (w : Spinor d) (x : Rays d)
    {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0)
    (h : totalJ x = (w.I / c) • north d) :
    let R := sgn • w.frame
    Ell.Fits w.J (a • R x.1.1) (wedge (R x.2.1) (c • R x.2.2)) := by
  dsimp only
  refine ⟨(c / a) • ((sgn • w.frame) x.1.2), ?_⟩
  unfold totalJ at h
  change w.I • wedgeMap w.frame (north d) - _ = _
  vector [hc, ha, hs, sq_abs sgn, congrArg (wedgeMap w.frame) h,
    wedgeMap_wedge w.frame x.1.1 x.1.2, wedgeMap_wedge w.frame x.2.1 x.2.2]

section

variable (T : Train ι κ) {m : Mass ι} (i : Option κ) (s : Side)

lemma fits_buildImage (hm : m.Pos) {sgn : ℝ} (hs : |sgn| = 1)
    {U : Triple.Scale} (hU : U.Pos) (w : Spinor d)
    {u : ℝ} (hu : 0 < u) (x : Rays d)
    (h : totalJ x = (w.I / T.circOf m U u) • north d) :
    let y := T.buildImage m i s U u (sgn • w.frame) x
    Ell.Fits w.J y.1 (Ell.encode y.2).1 :=
  fits_aux hs w x (T.circOf_pos hm hU u).ne' (T.splitVelocity_factor_ne i s hm hU hu) h

lemma isRay_buildImage (m : Mass ι) (U : Triple.Scale) (u : ℝ)
    {Q : V d →L[ℝ] V d} (hQ : IsOrth Q) {x : Rays d} (hx : IsRays x) :
    IsRay (T.buildImage m i s U u Q x).2 := by
  dsimp only [buildImage, IsRay]
  rw [hQ.norm_map, real_inner_smul_right, hQ.inner_map_map, hx.2.2, mul_zero]
  exact ⟨hx.2.1, rfl⟩

end

/-! ### Preparing the inverse -/

section

variable (T : Train ι κ) (m : Mass ι) (i : Option κ) (s : Side)

@[expose] def viewBack (U : Triple.Scale) (Q : V d →L[ℝ] V d)
    (y : V d × Ray d) : ℝ × V d × Ray d :=
  let u := T.vSpeed m i U y.1
  let c := T.circOf m U u
  let R := vadj Q
  (u, R (ray i (s.time 1) y.1), R y.2.1, c⁻¹ • R y.2.2)

lemma request_eq (sgn : ℝ) (U : Triple.Scale) (w : Spinor d) (t : Ticket d) :
    T.request m i s sgn U w t =
      let y := T.viewBack m i s U (sgn • w.frame) (t.1, Ell.put w.J t.1 t.2)
      ((y.1, readZ y.2.1 y.2.2), longitude 0 y.2.1) := rfl

lemma viewBack_buildImage {m : Mass ι} (hm : m.Pos)
    {U : Triple.Scale} (hU : U.Pos) {Q : V d →L[ℝ] V d} (hQ : IsOrth Q)
    {u : ℝ} (hu : 0 < u) {x : Rays d} (hx : IsRays x) :
    T.viewBack m i s U Q (T.buildImage m i s U u Q x) = (u, x.1.1, x.2) := by
  have hn := (hQ _).trans hx.1.1
  dsimp only [viewBack, buildImage]
  rw [T.vSpeed_splitVelocity i s hm hU hu hn, T.ray_splitVelocity i s hm hU hu hn]
  rw [hQ.vadj_apply_map, hQ.vadj_apply_map, map_smul, hQ.vadj_apply_map,
    inv_smul_smul₀ (T.circOf_pos hm hU u).ne']

end

/-! ### Regularity (NC) -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}

section

variable {b : E → Look d}

@[nc] lemma ncAt_lookSpeed (hb : NCAt b x) :
    NCAt (fun z => (b z).speed) x := hb.fst.fst

@[nc] lemma ncAt_lookYaw (hb : NCAt b x) :
    NCAt (fun z => (b z).yaw) x := hb.snd

@[nc] lemma ncAt_lookShape (hb : NCAt b x) :
    NCAt (fun z => (b z).shape) x := hb.fst.snd

end

variable {U : E → Triple.Scale} {u : E → ℝ}

@[nc] lemma ncAt_time (s : Side) (hu : NCAt u x) :
    NCAt (fun z => s.time (u z)) x := by
  cases s
  · exact hu
  · exact hu.neg

@[nc] lemma ncAt_bindingOf (hU : NCAt U x) (hu : NCAt u x) (hp : (U x).Pos) :
    NCAt (fun z => bindingOf (U z) (u z)) x := by
  unfold bindingOf
  nc

variable [Fintype ι] (T : Train ι κ)
    {m : E → Mass ι}
    (hm : NCAt m x) (hU : NCAt U x)
    (hp : (m x).Pos) (hpU : (U x).Pos)

include hm hU hp hpU

@[nc] lemma ncAt_circOf (hu : NCAt u x) :
    NCAt (fun z => T.circOf (m z) (U z) (u z)) x := by
  unfold circOf Kepler.action
  nc <;> est [bindingOf_pos hpU (u x)]

variable {i : Option κ} {s : Side}

@[nc] lemma ncAt_splitVelocity (hu : NCAt u x) {n : E → V d} (hn : NCAt n x) :
    NCAt (fun z => T.splitVelocity (m z) i s (U z) (u z) (n z)) x := by
  unfold splitVelocity
  nc

variable {Q : E → V d →L[ℝ] V d}

@[nc] lemma ncAt_buildImage (hu : NCAt u x) (hQ : NCAt Q x)
    {y : E → Rays d} (hy : NCAt y x) :
    NCAt (fun z => T.buildImage (m z) i s (U z) (u z) (Q z) (y z)) x := by
  unfold buildImage
  nc

@[nc] lemma ncAt_image {sgn : E → ℝ} {w : E → Spinor d} {b : E → Look d}
    (hs : NCAt sgn x) (hw : NCAt w x) (hb : NCAt b x)
    (hd : d = 2 ∨ d = 3) (h : w x ≠ 0)
    (hr : ReducedOK ((w x).I / T.circOf (m x) (U x) (b x).speed) (b x).shape) :
    NCAt (fun z => T.image (m z) i s (sgn z) (U z) (w z) (b z)) x := by
  simp only [image_eq]
  nc [(T.circOf_pos hp hpU (b x).speed).ne']

variable [Fintype κ]

@[nc] lemma ncAt_vSpeed {v : E → V d} (hv : NCAt v x) (hne : v x ≠ 0) :
    NCAt (fun z => T.vSpeed (m z) i (U z) (v z)) x := by
  unfold vSpeed
  nc [T.sep_pos hp, (Y.red_pos (T.sep_pos hp) i).ne', hpU.vel.ne']

@[nc] lemma ncAt_viewBack (hQ : NCAt Q x) {y : E → V d × Ray d}
    (hy : NCAt y x) (hv : (y x).1 ≠ 0) :
    NCAt (fun z => T.viewBack (m z) i s (U z) (Q z) (y z)) x := by
  unfold viewBack
  nc
  exact (T.circOf_pos hp hpU _).ne'

end Train

/-!
## Terminal ticket chart

Paper I §J.4. At fixed straight units and spinor, near the valid references,
the two formulas `Train.offer` and `Train.request` are inverse analytic charts.

* `Offer` states just open conditions on a look: positive speed, geographic
  domain, longitude small, predicted ellipse and velocity in ticket patch.
  Also conditions on the parameters (units and spinor).
* `Book` states a ticket is the image of such a look.
  The inversion formula holds for offers: ellipse reconstruction followed
  by geographic readout.
* For fixed discrete parameters, masses and inversion sign,
  `Book` is open as both parameters and ticket vary, by equal-dimensional IFT.
* Computability: both formulas, **with** masses, units and spinor
  as inputs, are locally NC on these patches.

Thus the 2d variables in the tickets are free analytic parameters and
translate to labels in a known way; we know not just the prediction from
the labels but the labels themselves.
-/

namespace Train

open Set Filter Topology

variable {d : ℕ} {ι κ : Type}

section
variable (T : Train ι κ) (m : Mass ι) (i : Option κ) (s : Side) (sgn : ℝ)
    (U : Triple.Scale) (w : Spinor d)

@[expose] section

structure Offer (b : Look d) : Prop where
  dim : d = 2 ∨ d = 3
  mass : m.Pos
  flip : |sgn| = 1
  units : U.Pos
  spin : w ≠ 0
  speed : 0 < b.speed
  angle : |b.yaw| < Real.pi / 2
  reduced : ReducedOK (w.I / T.circOf m U b.speed) b.shape
  velocity : ⟪axis d 0, (T.image m i s sgn U w b).1⟫ ≠ 0
  pos : 0 < ⟪axis d 0, (T.image m i s sgn U w b).2.1⟫
  momentum : (T.image m i s sgn U w b).2.2 ≠ 0

def Book (t : Ticket d) : Prop :=
  ∃ b, T.Offer m i s sgn U w b ∧ T.offer m i s sgn U w b = t

end

end

/-! ### Geographic readout -/

private lemma reducedFacts (hd : d = 2 ∨ d = 3) {θ j : ℝ} {c : Center d}
    (hθ : |θ| < Real.pi / 2) (hr : ReducedOK j c) :
    let z := reduced θ j c
    GeoOK z ∧ totalJ z = j • north d ∧ LongitudeOK 0 z.1.1 ∧
      longitude 0 z.1.1 = θ ∧ readZ z.1.1 z.2 = c := by
  refine ⟨geoOK_reduced hd hr _, totalJ_reduced hd hr _, ?_,
    longitude_reduced hd hr (by rwa [sub_zero]), readZ_reduced hd hr _⟩
  rw [reduced, full_fst]
  apply longitudeOK_attFrame hd (fullOK_reducedAtt hd hr _)
  simpa only [pair1_reducedAtt hd, sub_zero]

private lemma ncAt_readZ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Coord E] {x : E} {n : E → V d} {r : E → Ray d}
    (hd : d = 2 ∨ d = 3) (hn : NCAt n x) (hr : NCAt r x)
    (hs : spin (north d) (n x) ≠ 0) (ha : 1 + ⟪n x, (r x).1⟫ ≠ 0) :
    NCAt (fun z => readZ (n z) (r z)) x := by
  unfold readZ
  nc
  rwa [vadj_inner_right, geoFrame, mkFrame_axis_zero hd]

/-! ### Inversion -/

variable {T : Train ι κ} {m : Mass ι} {i : Option κ} {s : Side} {sgn : ℝ}
    {U : Triple.Scale} {w : Spinor d} {b : Look d} {t : Ticket d}

namespace Offer

variable (h : T.Offer m i s sgn U w b)
include h

private lemma geo :
    GeoOK (Geographic.reduced b.yaw (w.I / T.circOf m U b.speed) b.shape) :=
  (reducedFacts h.dim h.angle h.reduced).1

private lemma orth : IsOrth (sgn • w.frame) := isOrth_signedFrame h.dim h.flip h.spin

lemma patch : Ell.Patch (T.image m i s sgn U w b).2 := by
  refine ⟨?_, h.pos, h.momentum⟩
  rw [image_eq]
  exact T.isRay_buildImage i s m U b.speed h.orth h.geo.1

lemma fits :
    let y := T.image m i s sgn U w b
    Ell.Fits w.J y.1 (Ell.encode y.2).1 := by
  rw [image_eq]
  exact T.fits_buildImage i s h.mass h.flip h.units w h.speed _
    (reducedFacts h.dim h.angle h.reduced).2.1

lemma image_of_ticket :
    let a := T.offer m i s sgn U w b
    T.image m i s sgn U w b = (a.1, Ell.put w.J a.1 a.2) := by
  dsimp only [offer]
  rw [Ell.put_read h.dim h.velocity h.patch h.fits]

private lemma back :
    let a := T.offer m i s sgn U w b
    let z := Geographic.reduced b.yaw (w.I / T.circOf m U b.speed) b.shape
    T.viewBack m i s U (sgn • w.frame) (a.1, Ell.put w.J a.1 a.2) = (b.speed, z.1.1, z.2) := by
  dsimp only
  rw [← h.image_of_ticket, image_eq]
  exact T.viewBack_buildImage i s h.mass h.units h.orth h.speed h.geo.1

lemma inverse : T.request m i s sgn U w (T.offer m i s sgn U w b) = b := by
  obtain ⟨hl, hr⟩ := (reducedFacts h.dim h.angle h.reduced).2.2.2
  simp only [request_eq, h.back, hl, hr]

lemma book : T.Book m i s sgn U w (T.offer m i s sgn U w b) := ⟨b, h, rfl⟩

end Offer

namespace Book
variable (h : T.Book m i s sgn U w t)
include h

lemma offered : T.Offer m i s sgn U w (T.request m i s sgn U w t) := by
  obtain ⟨_, hb, rfl⟩ := h
  rw [hb.inverse]
  exact hb

lemma inverse : T.offer m i s sgn U w (T.request m i s sgn U w t) = t := by
  obtain ⟨_, hb, rfl⟩ := h
  rw [hb.inverse]

lemma image_request :
    T.image m i s sgn U w (T.request m i s sgn U w t) =
      (t.1, Ell.put w.J t.1 t.2) := by
  rw [h.offered.image_of_ticket, h.inverse]

lemma velocity : ⟪axis d 0, t.1⟫ ≠ 0 := by
  have hv := h.offered.velocity
  rw [h.image_request] at hv
  exact hv

lemma transverse : Ell.transverse t.2 ≠ 0 := by
  obtain ⟨_, hb, rfl⟩ := h
  dsimp only [offer]
  exact hb.patch.transverse_ne hb.dim

end Book

/-! ### Computability -/

section

variable [Fintype ι] [Fintype κ]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}
    {m : E → Mass ι} {sgn : E → ℝ} {U : E → Triple.Scale} {w : E → Spinor d}
    (hm : NCAt m x) (hs : NCAt sgn x) (hU : NCAt U x) (hw : NCAt w x)
include hm hs hU hw

omit [Fintype κ] in
lemma ncAt_offer {b : E → Look d} (hb : NCAt b x)
    (h : T.Offer (m x) i s (sgn x) (U x) (w x) (b x)) :
    NCAt (fun z => T.offer (m z) i s (sgn z) (U z) (w z) (b z)) x := by
  unfold offer
  nc [h.mass, h.dim, h.units, h.spin, h.reduced, h.pos.ne']

@[nc] lemma ncAt_request {t : E → Ticket d} (ht : NCAt t x)
    (h : T.Book (m x) i s (sgn x) (U x) (w x) (t x)) :
    NCAt (fun z => T.request (m z) i s (sgn z) (U z) (w z) (t z)) x := by
  let y (z : E) := T.viewBack (m z) i s (U z) (sgn z • (w z).frame)
    ((t z).1, Ell.put (w z).J (t z).1 (t z).2)
  have hv : (t x).1 ≠ 0 := fun e => h.velocity (by rw [e, inner_zero_right])
  have hb := h.offered
  have hy : NCAt y x := by
    unfold y
    nc [hb.mass, hb.dim, hb.units, hb.spin, h.velocity, h.transverse]
  simp only [request_eq]
  change NCAt (fun z => (((y z).1, readZ (y z).2.1 (y z).2.2), longitude 0 (y z).2.1)) x
  have he := hb.back
  rw [h.inverse] at he
  change y x = _ at he
  refine (hy.fst.pair (ncAt_readZ hb.dim hy.snd.fst hy.snd.snd ?_ ?_)).pair ?_
  · rw [he]
    exact hb.geo.2.1
  · rw [he]
    exact hb.geo.2.2
  · nc
    rw [he]
    exact ne_of_gt (reducedFacts hb.dim hb.angle hb.reduced).2.2.1

omit [Fintype κ] in
private lemma near_offer {b : E → Look d} (hb : NCAt b x)
    (h : T.Offer (m x) i s (sgn x) (U x) (w x) (b x)) :
    ∀ᶠ z in 𝓝 x, (m z).Pos → |sgn z| = 1 →
      T.Offer (m z) i s (sgn z) (U z) (w z) (b z) := by
  have image : NCAt (fun z => T.image (m z) i s (sgn z) (U z) (w z) (b z)) x := by
    nc [h.dim, h.mass, h.units, h.spin, h.reduced]
  have e : NCAt (fun _ => axis d 0) x := by nc
  have red : ∀ᶠ z in 𝓝 x,
      ReducedOK ((w z).I / T.circOf (m z) (U z) (b z).speed) (b z).shape := by
    by_cases hd : d = 3
    · have ha : NCAt (fun z => Center.area d (b z).shape) x := by nc
      have hr : NCAt (fun z => (w z).I / T.circOf (m z) (U z) (b z).speed) x := by
        nc [h.mass, h.units, (T.circOf_pos h.mass h.units (b x).speed).ne']
      exact (ha.continuousAt.abs.tendsto.eventually_lt hr.continuousAt.abs.tendsto
        (h.reduced hd)).mono fun _ hy _ => hy
    exact .of_forall fun _ he => False.elim (hd he)
  have hu : ∀ᶠ z in 𝓝 x, (U z).Pos :=
    hU.continuousAt.tendsto.eventually (Triple.Scale.isOpen_pos.mem_nhds h.units)
  filter_upwards [hu, hw.continuousAt.eventually_ne h.spin,
    (ncAt_lookSpeed hb).continuousAt.eventually (lt_mem_nhds h.speed),
    (ncAt_lookYaw hb).continuousAt.abs.eventually (gt_mem_nhds h.angle), red,
    (e.inner image.fst).continuousAt.eventually_ne h.velocity,
    (e.inner image.snd.fst).continuousAt.eventually (lt_mem_nhds h.pos),
    image.snd.snd.continuousAt.eventually_ne h.momentum]
    with z hu hne hp ha hr hv hd hg
  exact fun h₁ h₂ => ⟨h.dim, h₁, h₂, hu, hne, hp, ha, hr, hv, hd, hg⟩

end

/-! ### The chart with parameters -/

private lemma analytic_slice
    {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : A × B → C} {a : A} {b : B} (hf : AnalyticAt ℝ f (a, b)) :
    AnalyticAt ℝ (fun y => f (a, y)) b :=
  AnalyticAt.comp (f := fun y => (a, y)) hf (analyticAt_const.prod analyticAt_id)

variable [Fintype ι]

abbrev AtEnv (d : ℕ) (A : Type) := (Triple.Scale × Spinor d) × A
private abbrev Param (ι : Type) (d : ℕ) (A : Type) := (Mass ι × ℝ) × AtEnv d A

lemma Offer.eventually (h : T.Offer m i s sgn U w b) :
    ∀ᶠ z : AtEnv d (Look d) in 𝓝 ((U, w), b),
      T.Offer m i s sgn z.1.1 z.1.2 z.2 := by
  have x : NCAt (fun z : Param ι d (Look d) => z) ((m, sgn), (U, w), b) := .id
  have h' := near_offer x.fst.fst x.fst.snd x.snd.fst.fst x.snd.fst.snd x.snd.snd h
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h').mono fun _ hz =>
    hz h.mass h.flip

lemma Offer.analyticAt (h : T.Offer m i s sgn U w b) :
    AnalyticAt ℝ (fun z : AtEnv d (Look d) => T.offer m i s sgn z.1.1 z.1.2 z.2)
      ((U, w), b) := by
  have x : NCAt (fun z : Param ι d (Look d) => z) ((m, sgn), (U, w), b) := .id
  have h' := ncAt_offer x.fst.fst x.fst.snd x.snd.fst.fst x.snd.fst.snd x.snd.snd h
  exact analytic_slice h'.analyticAt

variable [Fintype κ]

lemma Book.analyticAt (h : T.Book m i s sgn U w t) :
    AnalyticAt ℝ (fun z : AtEnv d (Ticket d) => T.request m i s sgn z.1.1 z.1.2 z.2)
      ((U, w), t) := by
  have x : NCAt (fun z : Param ι d (Ticket d) => z) ((m, sgn), (U, w), t) := .id
  have h' := ncAt_request x.fst.fst x.fst.snd x.snd.fst.fst x.snd.fst.snd x.snd.snd h
  exact analytic_slice h'.analyticAt

private lemma map_nhds_left {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (h : Module.finrank ℝ A = Module.finrank ℝ B)
    {f : A → B} {g : B → A} {x : A}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g (f x))
    (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    (fderiv ℝ f x).IsInvertible ∧ Filter.map f (𝓝 x) = 𝓝 (f x) := by
  have inj : Function.Injective (fderiv ℝ f x) := by
    have hgf' : g ∘ f =ᶠ[𝓝 x] id := hgf
    have hd := hgf'.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x hg.differentiableAt hf.differentiableAt, fderiv_id] at hd
    exact Function.LeftInverse.injective (g := fderiv ℝ g (f x))
      (fun v => DFunLike.congr_fun hd v)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := (fderiv ℝ f x).toLinearMap)).mp inj
  let e := (LinearEquiv.ofBijective _ ⟨inj, surj⟩).toContinuousLinearEquiv
  exact ⟨⟨e, rfl⟩, hf.hasStrictFDerivAt.map_nhds_eq_of_equiv (f' := e)⟩

private lemma dim_eq (hd : d = 2 ∨ d = 3) :
    Module.finrank ℝ (Look d) = Module.finrank ℝ (Ticket d) := by
  unfold Look Ticket
  rw [Module.finrank_prod, Module.finrank_prod, (Center.toQP d).toLinearEquiv.finrank_eq]
  rcases hd with rfl | rfl <;> simp [Module.finrank_prod, V]

lemma Book.eventually (h : T.Book m i s sgn U w t) :
    ∀ᶠ z : AtEnv d (Ticket d) in 𝓝 ((U, w), t),
      T.Book m i s sgn z.1.1 z.1.2 z.2 := by
  obtain ⟨b, hb, rfl⟩ := h
  let f (x : AtEnv d (Look d)) :=
    (x.1, T.offer m i s sgn x.1.1 x.1.2 x.2)
  have e : Filter.map f (𝓝 ((U, w), b)) = 𝓝 (f ((U, w), b)) := by
    apply (map_nhds_left ?_ (analyticAt_fst.prod hb.analyticAt)
      (analyticAt_fst.prod hb.book.analyticAt) ?_).2
    · rw [Module.finrank_prod, dim_eq hb.dim, ← Module.finrank_prod]
    exact hb.eventually.mono fun _ hx => Prod.ext rfl hx.inverse
  exact e ▸ eventually_map.mpr (hb.eventually.mono fun _ hx => hx.book)

lemma Book.invertible (h : T.Book m i s sgn U w t) :
    (fderiv ℝ (T.request m i s sgn U w) t).IsInvertible := by
  apply (map_nhds_left (dim_eq h.offered.dim).symm
    (analytic_slice h.analyticAt) (analytic_slice h.offered.analyticAt) ?_).1
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually).mono
    fun _ h => h.inverse

end Train

end OAI.MathematicalPhysics.NewtonianGravity.One
