module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.TrailAPI
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
public import OAI.MathematicalPhysics.NewtonianGravity.Setting
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.PowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lifts of frame changes; through drift and action scale

## Special changes of frame

We use position-preserving lifts `spin` to add pure scalar bias, e.g. the through
slots' common bias, or to add whole turns to longitude at unchanged clock.

The change of gauge `unit` scales offsets by h while changing primitive. The
primitive adjustment is quadratic at zero offset, important in CF. The identity
`arr_rescale` handles desired instructions under this change of frame.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

open Two Final

variable {d : ℕ}

/-! ### Central arrows -/

/-- Identity on reduced coordinates; primitive depends only on parameters. -/
@[expose] def spin (d : ℕ) (b : Param → ℝ) : Arr d :=
  ⟨1, fun x => b x.1⟩

theorem spin_f (b) (x) : (spin d b).f x = x.2 := rfl

theorem spin_eval (b) (x) : (spin d b).eval x = x := rfl

theorem spin_K (b) (x) : (spin d b).K x = b x.1 := rfl

theorem spin_zero (d) : spin d (fun _ => 0) = 1 := rfl

theorem spin_add (d) (b₁ b₂) :
    spin d (fun p => b₁ p + b₂ p) = spin d b₁ * spin d b₂ :=
  Arr.ext rfl (funext fun x => add_comm (b₁ x.1) (b₂ x.1))

theorem spin_neg (d) (b) : spin d (fun p => -b p) = (spin d b)⁻¹ := rfl

theorem spin_pow (d) (b) (i : ℕ) :
    spin d b ^ i = spin d (fun p => i * b p) := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, spin_zero]
  | succ i ih =>
    rw [pow_succ, ih, ← spin_add]
    simp only [Nat.cast_succ, add_mul, one_mul]

theorem spin_commute (b) (a : Arr d) : Commute (spin d b) a :=
  Arr.ext rfl (funext fun x => add_comm (a.K x) (b x.1))

variable {x : Loc d} {g : Prim d}

private theorem spin_df (b) (x v : Loc d) :
    fderiv ℝ (spin d b).f x v = v.2 :=
  DFunLike.congr_fun hasFDerivAt_snd.fderiv v

private theorem spin_dK {b} (hb : DifferentiableAt ℝ b x.1) (v : Loc d) :
    fderiv ℝ (spin d b).K x v = fderiv ℝ b x.1 v.1 :=
  DFunLike.congr_fun (hb.hasFDerivAt.comp x hasFDerivAt_fst).fderiv v

theorem spin_yaw {b} (hb : DifferentiableAt ℝ b x.1) (t : Prim d) :
    (spin d b).yaw t x = - fderiv ℝ b x.1 ej := by
  rw [Arr.yaw, spin_df, map_zero, spin_dK hb, zero_sub]

theorem spin_reg {b} (hg : g.Good x.1) (hb : AnalyticAt ℝ b x.1) :
    (spin d b).Reg g g x where
  source := hg
  target := hg
  analytic_f := analyticAt_snd
  analytic_K := hb.comp analyticAt_fst
  exact_nhds := by
    filter_upwards [(continuous_fst.tendsto x).eventually hb.eventually_analyticAt] with z hz v
    rw [spin_dK hz.differentiableAt, map_zero, spin_df, spin_eval, sub_self]

/-! ### Four-π turns -/

theorem totalYaw_neg (N) : totalYaw (-N) = -totalYaw N := by
  rw [totalYaw, Int.cast_neg, mul_neg]
  rfl

theorem whole_eq_spin (N) :
    whole (d := d) N = spin d (fun p => -totalYaw N * p.1) := rfl

theorem whole_f (N) (x : Loc d) : (whole N).f x = x.2 := rfl

theorem whole_eval (N) (x : Loc d) : (whole N).eval x = x := rfl

theorem whole_K (N) (x : Loc d) : (whole N).K x = -totalYaw N * x.1.1 := rfl

theorem whole_neg (N) : whole (d := d) (-N) = (whole N)⁻¹ := by
  rw [whole_eq_spin, whole_eq_spin, ← spin_neg]
  simp only [totalYaw_neg, neg_mul, neg_neg]

theorem whole_commute (N) (a : Arr d) : Commute (whole N) a :=
  spin_commute (fun p => -totalYaw N * p.1) a

theorem whole_reg (N) (hg : g.Good x.1) : (whole N).Reg g g x :=
  spin_reg hg (analyticAt_const.mul analyticAt_fst)

theorem whole_yaw (N) (t : Prim d) (x) :
    (whole N).yaw t x = totalYaw N := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := x.1)).const_mul (-totalYaw N)
  rw [whole_eq_spin, spin_yaw h.differentiableAt, h.fderiv]
  change -(-totalYaw N * 1) = _
  rw [mul_one, neg_neg]

theorem whole_clock (N) (t : Prim d) (x) :
    (whole N).clock t x = 0 := by
  rw [Arr.clock, whole_K, whole_yaw]
  est

/-! ### Quadratic primitive correction -/

/-- Half the position-momentum pairing. -/
@[expose] def pau (z : PC d) : ℝ :=
  (1 / 2 : ℝ) * Prim.bil 0 z z

theorem pau_zero : pau (0 : PC d) = 0 := by rw [pau, map_zero, mul_zero]

theorem pau_smul (h : ℝ) (z : PC d) : pau (h • z) = h ^ 2 * pau z := by
  rw [pau, pau, map_smul, map_smul, smul_apply]
  est

theorem pau_analyticAt (z : PC d) : AnalyticAt ℝ pau z :=
  analyticAt_const.mul (((Prim.bil 0).analyticAt_bilinear (z, z)).comp
    (f := fun w => (w, w)) (analyticAt_id.prod analyticAt_id))

theorem pau_fderiv (z v : PC d) :
    fderiv ℝ pau z v = (1 / 2 : ℝ) * (Prim.bil 0 z v + Prim.bil 0 v z) :=
  DFunLike.congr_fun (((Prim.bil 0).hasFDerivAt.clm_apply (hasFDerivAt_id z)).const_mul
    (1 / 2 : ℝ)).fderiv v

theorem ab_pau {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r B : ℝ} {f : E → PC d} {x : E} (h : ABound r f x B) :
    ABound r (fun y => pau (f y)) x (‖Prim.bil (0 : Rn d)‖ * B ^ 2) :=
  ((ABound.const (1 / 2 : ℝ)).mul (ABound.bilin (Prim.bil 0) h h)).mono (by est)

private theorem bil_half (z v : PC d) :
    Prim.bil (fun _ => 1 / 2) z v = (Prim.bil 0 z v - Prim.bil 0 v z) / 2 := by
  obtain ⟨x, rfl⟩ := (pairsPC d).surjective z
  obtain ⟨y, rfl⟩ := (pairsPC d).surjective v
  rw [bil_half_pairsPC, bil_zero_pairsPC, bil_zero_pairsPC, Pairs.bracket_apply]

/-! ### Unit change -/

theorem good_unit {s : Param → ℝ} {p h}
    (hh : h ≠ 0) (hg : (Prim.level (d := d) s).Good p) :
    (symmetric d (hScale s h)).Good p := by
  have ha : AnalyticAt ℝ s p := hg.2
  exact ⟨mul_pos (sq_pos_of_ne_zero hh) hg.1, analyticAt_const.mul ha⟩

variable (s : Param → ℝ) {h : ℝ}

theorem unit_f (hh : h ≠ 0) (x) : (unit d s h).f x = h • x.2 := by
  simp only [Arr.f, unit, dite_eq_left hh]
  rfl

theorem unit_eval (hh : h ≠ 0) (x) : (unit d s h).eval x = (x.1, h • x.2) :=
  Prod.ext rfl (unit_f s hh x)

theorem unit_K (h : ℝ) (x) :
    (unit d s h).K x = s x.1 * pau (h • x.2) := by
  simp only [unit, hScale, pau_smul]
  rw [pau]
  est

theorem unit_df (hh : h ≠ 0) (x v : Loc d) :
    fderiv ℝ (unit d s h).f x v = h • v.2 := by
  rw [funext (unit_f s hh)]
  exact DFunLike.congr_fun ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_smul h).fderiv v

variable {s}

private theorem unit_dK (h) (hs : DifferentiableAt ℝ s x.1) (v : Loc d) :
    fderiv ℝ (unit d s h).K x v =
      s x.1 * fderiv ℝ pau (h • x.2) (h • v.2) + pau (h • x.2) * fderiv ℝ s x.1 v.1 := by
  rw [funext (unit_K s h)]
  have hp := (pau_analyticAt (h • x.2)).differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun ((hs.hasFDerivAt.comp x hasFDerivAt_fst).mul
    (hp.comp x (hasFDerivAt_snd.const_smul h))).fderiv v

private theorem unit_exact (hh : h ≠ 0) (hs : DifferentiableAt ℝ s x.1) :
    (unit d s h).Exact (symmetric d (hScale s h)) (Prim.level s) x := by
  intro v
  rw [unit_dK h hs, unit_df _ hh, unit_eval _ hh, map_zero, mul_zero, add_zero, pau_fderiv]
  simp only [Prim.beta, Prim.level, symmetric, hScale, bil_half, map_smul, smul_apply]
  est

theorem unit_yaw (hh : h ≠ 0) (hs : DifferentiableAt ℝ s x.1) (t : Prim d) :
    (unit d s h).yaw t x = - fderiv ℝ s x.1 ej * pau (h • x.2) := by
  rw [Arr.yaw, unit_df _ hh, smul_zero, map_zero, unit_dK h hs, smul_zero, map_zero,
    mul_zero, zero_add, zero_sub, neg_mul, mul_comm]

theorem unit_reg (hh : h ≠ 0) (hg : (Prim.level (d := d) s).Good x.1) :
    (unit d s h).Reg (symmetric d (hScale s h)) (Prim.level s) x := by
  have hs : AnalyticAt ℝ s x.1 := hg.2
  have hz : AnalyticAt ℝ (fun y => h • y.2) x :=
    (show AnalyticAt ℝ (fun _ => h) x from analyticAt_const).smul
      (show AnalyticAt ℝ Prod.snd x from analyticAt_snd)
  refine ⟨good_unit hh hg, hg, ?_, ?_, ?_⟩
  · rwa [funext (unit_f s hh)]
  · rw [funext (unit_K s h)]
    exact (hs.comp analyticAt_fst).mul ((pau_analyticAt _).comp hz)
  · exact ((continuous_fst.tendsto x).eventually hs.eventually_analyticAt).mono
      fun _ ha => unit_exact hh ha.differentiableAt

theorem unit_inv_f (s) (hh : h ≠ 0) (x) :
    ((unit d s h)⁻¹).f x = h⁻¹ • x.2 := by
  have e := congrArg Prod.snd ((unit d s h).eval_eval_inv x)
  rw [unit_eval _ hh] at e
  rw [← e, inv_smul_smul₀ hh]
  rfl

theorem unit_inv_eval (s) (hh : h ≠ 0) (x) :
    ((unit d s h)⁻¹).eval x = (x.1, h⁻¹ • x.2) :=
  Prod.ext rfl (unit_inv_f s hh x)

theorem unit_inv_K (s) (hh : h ≠ 0) (x) :
    ((unit d s h)⁻¹).K x = -(s x.1 * pau x.2) := by
  rw [Arr.K_inv, unit_K, unit_inv_eval _ hh, smul_inv_smul₀ hh]

theorem unit_inv_reg (hh : h ≠ 0) (hg : (Prim.level (d := d) s).Good x.1) :
    ((unit d s h)⁻¹).Reg (Prim.level s) (symmetric d (hScale s h)) x := by
  rw [← (unit d s h).eval_eval_inv x]
  exact (unit_reg (x := ((unit d s h)⁻¹).eval x) hh hg).inv

theorem unit_inv_yaw (hh : h ≠ 0) (hg : (Prim.level (d := d) s).Good x.1) :
    ((unit d s h)⁻¹).yaw (symmetric d (hScale s h)) x =
      fderiv ℝ s x.1 ej * pau x.2 := by
  have r := unit_reg (x := ((unit d s h)⁻¹).eval x) hh hg
  have hs : AnalyticAt ℝ s (((unit d s h)⁻¹).eval x).1 := hg.2
  have e := r.yaw_inv
  rw [Arr.eval_eval_inv, unit_yaw hh hs.differentiableAt, unit_inv_eval _ hh,
    smul_inv_smul₀ hh, neg_mul, neg_neg] at e
  exact e

/-! ### Rescaled instructions -/

theorem cot_pau (A : Lift d ℝ) (z : Pairs d ℝ) :
    A.cot z = A.k z + pau (pairsPC d z) - pau (pairsPC d (A.f z)) := by
  rw [Lift.cot, pau, pau, bil_zero_pairsPC, bil_zero_pairsPC, Rat.smul_def]
  push_cast
  est

private theorem ext_f {a b : Arr d}
    (hf : ∀ x, a.f x = b.f x) (hk : ∀ x, a.K x = b.K x) : a = b :=
  Arr.ext (funext fun p => Equiv.ext fun z => hf (p, z)) (funext hk)

theorem f_mul (a b : Arr d) (x) : (a * b).f x = a.f (b.eval x) := rfl

private theorem arr_rescale_unit {A : Lift d ℂ} (ha : A.Real) (s) (u : ℝˣ) :
    (Lift.rescale (Units.map Complex.ofRealHom.toMonoidHom u) A).arr s * unit d s u =
      unit d s u * A.arrSym (hScale s u) := by
  have h := Lift.realPart_eq (ha.rel.rescale u)
  apply ext_f
  · intro x
    rw [f_mul, f_mul, Lift.arr_f, unit_f _ u.ne_zero, Arr.snd_eval, unit_f _ u.ne_zero,
      map_smul, ← Units.smul_def, h, Lift.f_rescale_smul, Units.smul_def, map_smul,
      Arr.snd_eval, Lift.arrSym_f]
  · intro x
    rw [Arr.K_mul, Arr.K_mul, Lift.arr_K, h, unit_K, Lift.arrSym_K, unit_K, Arr.fst_eval,
      Arr.snd_eval, unit_f _ u.ne_zero, map_smul]
    rw [← Units.smul_def u ((pairsPC d).symm _), Lift.cot_rescale_smul, cot_pau,
      (pairsPC d).apply_symm_apply, pau_smul, Arr.fst_eval, Arr.snd_eval, Lift.arrSym_f, pau_smul]
    unfold hScale
    est

/-- Intertwining with the rescaled instruction (in level gauge). -/
theorem arr_rescale {A : Lift d ℂ} (ha : A.Real) (s) (hh : h ≠ 0) :
    (Lift.rescale (Units.mk0 (h : ℂ) (Complex.ofReal_ne_zero.mpr hh)) A).arr s *
      unit d s h =
      unit d s h * A.arrSym (hScale s h) := by
  let u := Units.mk0 h hh
  rw [show Units.mk0 (h : ℂ) (Complex.ofReal_ne_zero.mpr hh) =
    Units.map Complex.ofRealHom.toMonoidHom u from Units.ext rfl]
  exact arr_rescale_unit ha s u

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE

/-!
## Through drift and action scale

The through biases accumulate in central `drift` arrows. Here are formulas for
them, and estimates including derivatives in spin.

The estimates are fixed-index, given calm laboratory parameters (`Calm`),
available eventually (`Lab.Good.calm`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Metric Two Final

variable {d : ℕ} {A : CB.Alphabet d} {E : CB.Engine A}

namespace CE

/-! ### Drift as spin -/

/-- Signed slot count. -/
@[expose] def signed (fwd : Bool) (i : ℕ) : ℝ :=
  bif fwd then i else -(i : ℝ)

theorem signed_not (fwd i) : signed (!fwd) i = -signed fwd i := by
  cases fwd
  · exact (neg_neg _).symm
  · rfl

theorem norm_signed (fwd i) : ‖signed fwd i‖ = i := by
  cases fwd <;> simp [signed]

section
variable (l : Lab E) (fwd : Bool) (n i : ℕ)

theorem drift_zero : drift l fwd n 0 = 1 := pow_zero _

theorem drift_add (j) :
    drift l fwd n (i + j) = drift l fwd n i * drift l fwd n j :=
  pow_add _ _ _

theorem drift_one : drift l fwd n 1 = Lab.orient fwd (l.shift n) :=
  pow_one _

theorem drift_inv : (drift l fwd n i)⁻¹ = drift l (!fwd) n i := by
  unfold drift; rw [← inv_pow]
  cases fwd
  · simp [Lab.orient]
  · rfl

theorem drift_eq_spin :
    drift l fwd n i = spin d (fun p => signed fwd i * l.bias n p) := by
  cases fwd
  · change (spin d (l.bias n))⁻¹ ^ i = _
    rw [inv_pow, spin_pow, ← spin_neg]
    simp only [signed, Bool.cond_false, neg_mul]
  · exact spin_pow d (l.bias n) i

theorem drift_f (x) : (drift l fwd n i).f x = x.2 := by rw [drift_eq_spin, spin_f]

theorem drift_eval (x) : (drift l fwd n i).eval x = x := by rw [drift_eq_spin, spin_eval]

theorem drift_K (x) : (drift l fwd n i).K x = signed fwd i * l.bias n x.1 := by
  rw [drift_eq_spin, spin_K]

theorem drift_commute (a) : Commute (drift l fwd n i) a := by
  rw [drift_eq_spin]
  exact spin_commute _ _

end

/-! ### Bounds on scale and bias -/

@[expose] def sj (l : Lab E) (n : ℕ) (p : Param) : ℝ :=
  fderiv ℝ (l.s n) p ej

@[expose] def bj (l : Lab E) (n : ℕ) (p : Param) : ℝ :=
  fderiv ℝ (l.bias n) p ej

structure Calm (l : Lab E) (k : Knobs) (n : ℕ) : Prop where
  rad_pos : 0 < l.rad
  pos : ∀ p ∈ l.params, 0 < l.s n p
  scale : ABound (3 * l.rad / 4) (l.s n) l.ref 1
  sj_bound : ABound (3 * l.rad / 4) (sj l n) l.ref 1
  bias : ABound (3 * l.rad / 4) (l.bias n) l.ref (scaleL n ^ (2 * Lab.compact k))
  bj_bound : ABound (3 * l.rad / 4) (bj l n) l.ref (scaleL n ^ (2 * Lab.compact k))

namespace Calm

variable {l : Lab E} {k : Knobs} {n : ℕ}
  (h : Calm l k n) {p : Param} {x : Loc d}
include h

theorem inner : l.rad / 2 < 3 * l.rad / 4 := by est [h.rad_pos]

theorem good (hp : dist p l.ref ≤ l.rad / 2) : (l.g n).Good p :=
  ⟨h.pos _ (mem_closedBall.mpr (hp.trans (half_le_self h.rad_pos.le))),
    h.scale.analytic _ (mem_ball.mpr (hp.trans_lt h.inner))⟩

theorem scale_diff (hp : dist p l.ref ≤ l.rad / 2) : DifferentiableAt ℝ (l.s n) p :=
  (h.good hp).2.differentiableAt

theorem bias_analytic (hp : dist p l.ref ≤ l.rad / 2) : AnalyticAt ℝ (l.bias n) p :=
  h.bias.analytic _ (mem_ball.mpr (hp.trans_lt h.inner))

theorem drift_reg (hx : dist x.1 l.ref ≤ l.rad / 2) (fwd i) :
    (drift l fwd n i).Reg (l.g n) (l.g n) x := by
  rw [drift_eq_spin]
  exact spin_reg (h.good hx) (analyticAt_const.mul (h.bias_analytic hx))

theorem drift_yaw (hx : dist x.1 l.ref ≤ l.rad / 2) (fwd i) (t : Prim d) :
    (drift l fwd n i).yaw t x = -(signed fwd i * bj l n x.1) := by
  have hd := (h.bias_analytic hx).differentiableAt.hasFDerivAt.const_mul (signed fwd i)
  rw [drift_eq_spin, spin_yaw hd.differentiableAt, hd.fderiv]
  rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℝ} {z : X}

section
variable {a : X → Param}
  (ha : ABound r (fun y => a y - l.ref) z (l.rad / 2))
include ha

theorem scale_comp : ABound r (fun y => l.s n (a y)) z 1 :=
  h.scale.comp_lt ha h.inner

theorem sj_comp : ABound r (fun y => sj l n (a y)) z 1 :=
  h.sj_bound.comp_lt ha h.inner

theorem bias_comp :
    ABound r (fun y => l.bias n (a y)) z (scaleL n ^ (2 * Lab.compact k)) :=
  h.bias.comp_lt ha h.inner

theorem bj_comp :
    ABound r (fun y => bj l n (a y)) z (scaleL n ^ (2 * Lab.compact k)) :=
  h.bj_bound.comp_lt ha h.inner

end

theorem drift_control {c : X → Loc d} {B : ℝ}
    (hc : ABound r (fun y => (c y).1 - l.ref) z (l.rad / 2))
    (hw : ABound r (fun y => (c y).2) z B)
    (fwd i) :
    Controlled (l.g n) (drift l fwd n i) c z r
      (max B (i * scaleL n ^ (2 * Lab.compact k))) := by
  have in_dom {y} (hy : y ∈ ball z r) : dist (c y).1 l.ref ≤ l.rad / 2 :=
    (dist_eq_norm _ _).trans_le (hc.bound y hy)
  refine ⟨fun _ hy => h.drift_reg (in_dom hy) _ _, ?_⟩
  have hi : ABound r (fun _ => signed fwd i) z i :=
    (ABound.const _).mono (norm_signed ..).le
  let a (y) := (c y).1
  refine (hw.prodMk (ab_pair (hi.mul (h.bias_comp (a := a) hc))
    (hi.mul (h.bj_comp (a := a) hc)).neg)).congr fun y hy => ?_
  simp only [Function.comp_apply, readout, drift_f, drift_K, h.drift_yaw (in_dom hy), a]

end Calm

/-! ### Availability -/

theorem big {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ n in atTop, B ≤ scaleL n ^ a :=
  tendsto_atTop.mp ((tendsto_rpow_atTop ha).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) B

private theorem derivative_bound {r : ℝ} (hr : 0 < r)
    {f : Param → ℝ} {M B : ℝ} {p : Param}
    (hf : ABound r f p M) (hM : M ≤ B) (hd : 2 * (M / (r - 3 * r / 4)) ≤ B) :
    ABound (3 * r / 4) f p B ∧ ABound (3 * r / 4) (fun y => fderiv ℝ f y ej) p B := by
  have hs : 3 * r / 4 < r := by est [hr]
  refine ⟨(hf.shrink hs.le).mono hM,
    ((hf.fderiv hs).clm_apply (ABound.const ej)).mono ?_⟩
  have hnorm : ‖ej‖ = 1 := by simp [ej, Prod.norm_def]
  rwa [hnorm, mul_one]

end CE

open CE

theorem Lab.Good.calm {l : Lab E} {k : Knobs} (hl : l.Good k) :
    ∀ᶠ n in atTop, Calm l k n := by
  obtain ⟨C, axes, hC, hon⟩ := hl.bounds
  let s := min k.b (Lab.compact k) / 10
  have hs : 0 < s := div_pos (lt_min (k.lo_pos _) (k.lo_pos _)) (by norm_num)
  let d₀ := l.rad - 3 * l.rad / 4
  have hd : 0 < d₀ := by unfold d₀; est [hl.rad]
  have href : l.ref ∈ l.params := mem_closedBall_self hl.rad.le
  filter_upwards [hon, big hs C, big hs d₀⁻¹, big hs 2,
      eventually_gt_atTop 0] with n h hC' hd' h2 hn
  have hb : PowBase (scaleL n) s := ⟨one_lt_pow₀ one_lt_two hn.ne', h2⟩
  have hc : ‖C‖ ≤ scaleL n ^ s := by rwa [Real.norm_of_nonneg hC.le]
  have hd' : scaleL n ^ (-s) ≤ d₀ := by
    rw [Real.rpow_neg hb.pos.le]
    exact (inv_le_comm₀ (hb.rpow_pos s) hd).mpr hd'
  have ht : ‖l.τ n‖ ≤ C * scaleL n ^ (-k.b) := by
    rw [Real.norm_of_nonneg ((hb.rpow_pos _).le.trans h.scale.depth.left)]
    exact h.scale.depth.right
  have hs₁ : s ≤ k.b / 10 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have hs₂ : s ≤ Lab.compact k / 10 := div_le_div_of_nonneg_right (min_le_right ..) (by norm_num)
  obtain ⟨h_s, h_sj⟩ := derivative_bound (B := 1) hl.rad (h.scale.scale l.ref href)
    (by power_bound hb [hc, ht]; est [hs, hs₁])
    (by power_bound hb [hc, ht] [hd']; est [hs, hs₁])
  obtain ⟨h_b, h_bj⟩ := derivative_bound (B := scaleL n ^ (2 * Lab.compact k))
    hl.rad (h.through.bias l.ref href)
    (by power_bound hb; est [hs, hs₂])
    (by power_bound hb [] [hd']; est [hs, hs₂])
  exact ⟨hl.rad, h.scale.pos, h_s, h_sj, h_b, h_bj⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three
