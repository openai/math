module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Toll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Bounds and field calculus for tube continuation

After the statement in `Seam`, we develop some basic vocabulary and
operations for the proof of tube continuation.

## Size bookkeeping

The main tool for estimates is an external notion of valuation at
the small scale w of the problem. By definition,
`Size v x` means that the norm is bounded by `w ^ v` with a budget
of subpower losses. We use the same terminology for e.g. a profile
estimate at size v. Increasing v strengthens the estimate; v=0 is
unit size.

This helps streamline arguments like

* "Each step wins a power": strict gain in the size exponent. Even
  unquantified, can bootstrap with such improvements: see `optimum`,
  `boost`.
* Interpolating away arbitrary losses. A size bound v−ε for each
  ε>0 is already a size bound v (`size_of_lt`).
* Negligible errors: size v for all v.

The tactic `toll` can do some of the arithmetic of these estimates;
see `Tube.Toll`. In particular `Gain` for strict gain, `Ghost` for
negligible and `Mild` for unspecified polynomial bound capture
general patterns here.

E.g., to say a smooth periodic field f has negligible derivatives
on the slab:

    Ghost (Spot slab p) f

The rate p here is irrelevant; see `Ghost.rate`, `Ghost.negl`.
`Spot s p v` in general means: size v on s, with each derivative
costing p in the exponent. `Peak s v` has no derivative estimates.
Both include the qualitative smoothness and periodicity `Fine`.

## Parameter conventions

* Work throughout under `Setup`, carrying the input data. Estimate
  theorems typically take `[Setup] [Ready] [Pick]` (or fewer).
  This lets us write e.g. `Spot slab q₀ 0 side` for a bound on the
  side field for an arbitrary single parameter. See also
  `given` (input estimates at this parameter).
* Internal constructions for a single unspecified parameter
  typically take `[Setup] [UIdx] [Load]`, with `Load` the data at a
  parameter. See `Loaded` (basic internal goodness properties)
  and `loaded` (automatically good in the estimate setting).
* For the dependence on parameters, we use `vary`, e.g.:
  under `[Setup] [UIdx]`, write `Family (vary side)`
  to say the side field gives a continuous family of smooth periodic
  fields. Here `vary side a` gives the side field using the `Load`
  at a. Often convenient to write
  `letI : Load := data a` and then just `side` when a is fixed.
  `Rack` bundles regularity at this level.
* Compare `Ev` (quantifying ultrafilter indices `UIdx`) and `vary`
  (handling `Load` under variation of parameters). Both use
  instance-implicit arguments. Estimates typically use a single
  `Pick` to avoid writing `vary`; these are enough for uniformity,
  cf `all_pick`.

## Other contents

* Closure rules including sums over internal index sets.
* `Cts`, `Family`: parameter dependence.
* Estimates for `Tame` input fields.
* Instance speed setting (optional): `open scoped Fleet` after
  `open scoped FastInstances FastInstances.Normed`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Toll.Tactic DecArith FilterAll RealArith Ultra.Grow
open Ultra
open scoped FastInstances FastInstances.Normed

variable [Setup]

/-! ## Valuations -/

lemma wpos [UIdx] : 0 < w := Setup.pos

lemma wle [UIdx] : w ≤ 1 := Setup.lt.le

lemma wppos [UIdx] (a : ℝ) : 0 < w ^ a :=
  Real.rpow_pos_of_pos wpos _

lemma wple [UIdx] {a b : ℝ} (h : a ≤ b) : w ^ b ≤ w ^ a :=
  Real.rpow_le_rpow_of_exponent_ge wpos wle h

lemma wp_add [UIdx] (a c : ℝ) : w ^ (a+c) = w ^ a * w ^ c :=
  Real.rpow_add wpos _ _

lemma wp_inv [UIdx] (a : ℝ) : w⁻¹ ^ a = w ^ (-a) :=
  (Real.inv_rpow wpos.le a).trans (Real.rpow_neg wpos.le a).symm

lemma inv_huge : Huge 0 w⁻¹ := by
  intro x hx
  obtain ⟨r,hr⟩ := std_zero_iff.mp hx
  have hpos : Ev (0 < w) := .of_forall wpos
  ugrow [Setup.tiny, hr, hpos]

variable {a c : ℝ}

lemma wp_bound (h : c ≤ a) : w ^ a ≲[loss] w ^ c :=
  loss.of_bound (.of_le (.of_forall (wppos _).le) (.of_forall (wple h)))

lemma wp_strict (h : c < a) : w ^ a ≺[loss] w ^ c := by
  have u : w⁻¹ ^ (-a) ≺[loss] w⁻¹ ^ (-c) :=
    (inv_huge.rpow_lt_rpow (.const _) (.const _)).mpr
      (.of_forall (neg_lt_neg h))
  simpa only [wp_inv, neg_neg] using u

variable {E F G : Type}
section
variable [SeminormedAddCommGroup E] {x : Hy E}

lemma size_iff_test :
    Size a x ↔ ∀ c < a, Ev (‖x‖ ≤ w ^ c) := by
  rw [Size, loss, inv_huge.bound_subpow_iff]
  constructor
  · intro h c hca
    filter_upwards [h (a-c) (.const _) (.of_forall (sub_pos.mpr hca))] with i hi
    rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (wppos _), wp_inv,
      ← Real.rpow_add wpos, neg_sub, sub_add_cancel] at hi
    exact hi
  · intro h ε hε hεp
    obtain ⟨r,hr⟩ := std_zero_iff.mp hε
    have rp : 0 < r := ev_const.mp (filter_all _ => ¡hr ▸ ¡hεp)
    filter_upwards [hr, h (-r+a) (by rarith [rp])] with i hi ha
    rw [hi, abs_of_nonneg (norm_nonneg _), abs_of_pos (wppos _), wp_inv,
      ← Real.rpow_add wpos]
    exact ha

lemma Size.test (hx : Size a x) (h : c < a) : Ev (‖x‖ ≤ w ^ c) :=
  size_iff_test.mp hx c h

lemma Size.of_le (hx : Ev (‖x‖ ≤ w ^ a)) : Size a x :=
  loss.of_bound (.of_le (.of_forall (norm_nonneg _)) hx)

lemma size_of_lt (hx : ∀ c < a, Size c x) : Size a x := by
  apply size_iff_test.mpr
  intro c hca
  obtain ⟨d,hcd,hda⟩ := exists_between hca
  exact (hx d hda).test hcd

lemma gain_iff_strict : Gain Size a x ↔ ‖x‖ ≺[loss] w ^ a := by
  constructor
  · rintro ⟨c,h,hx⟩
    exact fun hn => wp_strict h (hn.trans hx)
  · intro h
    simp only [Ultra.Budget.StrictBound, loss, inv_huge.bound_subpow_iff,
      not_forall] at h
    obtain ⟨ε,hε,hεp,h⟩ := h
    obtain ⟨r,hr⟩ := std_zero_iff.mp hε
    have rp : 0 < r := ev_const.mp (filter_all _ => ¡hr ▸ ¡hεp)
    refine ⟨r+a, by rarith [rp], Size.of_le ?_⟩
    filter_upwards [hr, ev_not.mpr h] with i hi h
    rw [hi, abs_of_nonneg (norm_nonneg _), abs_of_pos (wppos _), wp_inv,
      Real.rpow_neg wpos.le] at h
    rw [Real.rpow_add wpos]
    exact (inv_mul_le_iff₀ (wppos _)).mp (le_of_not_ge h)

lemma Tiny.test (hx : Tiny x) (a : ℝ) : Ev (‖x‖ ≤ w ^ a) :=
  (hx (a+1)).test (lt_add_one a)

lemma tiny_of_test (hx : ∀ a : ℝ, Ev (‖x‖ ≤ w ^ a)) : Tiny x :=
  fun a => Size.of_le (hx a)

end

namespace Size

section
variable [Norm E] {x y : Hy E}

lemma bound (hx : Size a x) : ‖x‖ ≲[loss] w ^ a := hx

lemma mono (hx : Size a x) (h : c ≤ a) : Size c x :=
  hx.bound.trans (wp_bound h)

lemma congr (hx : Size a x) (h : Ev (x = y)) : Size a y :=
  (.trans (.of_abs_le (filter_all _ => by rw [¡h])) hx.bound :
    ‖y‖ ≲[loss] w ^ a)

lemma unit : Size 0 x ↔ ‖x‖ ≲[loss] 1 := by simp only [Size, Real.rpow_zero]

lemma const (x : E) : Size 0 x :=
  unit.mpr (loss.of_bound (.const _))

end

section
variable [SeminormedAddCommGroup E] {x y : Hy E}

lemma zero : Size a (E := E) 0 :=
  .of_le (.of_forall (by rw [norm_zero]; exact (wppos _).le))

lemma add (hx : Size a x) (hy : Size a y) : Size a (x + y) := by
  unfold Size
  vgrow [hx.bound, hy.bound]

lemma neg (hx : Size a x) : Size a (-x) := by
  simpa only [Size, norm_neg] using hx

lemma sub (hx : Size a x) (hy : Size a y) : Size a (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma norm_iff : Size a ‖x‖ ↔ Size a x := by
  simp only [Size, Real.norm_of_nonneg (norm_nonneg _)]

lemma norm (hx : Size a x) : Size a ‖x‖ := norm_iff.mpr hx

end

lemma real {x : Hy ℝ} : Size a x ↔ x ≲[loss] w ^ a := by
  unfold Size
  constructor <;> intro h <;> vgrow [h]

lemma wp (a : ℝ) : Size a (w ^ a) := real.mpr (.refl _)

lemma width : Size 1 w := by simpa only [Real.rpow_one] using wp 1

lemma product {x y : Hy ℝ} (hx : Size a x) (hy : Size c y) :
    Size (a+c) (x*y) :=
  real.mpr (by
    simpa only [wp_add] using
      (real.mp hx).mul (real.mp hy))

lemma smaller [Norm E] {x : Hy E} {y : Hy ℝ}
    (hy : Size a y) (hx : ‖x‖ ≲[loss] y) : Size a x :=
  hx.trans (real.mp hy)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : Hy E} {y : Hy F}

lemma app {L : Hy (E →L[ℝ] F)} (hL : Size a L) (hx : Size c x) :
    Size (a+c) (L x) :=
  smaller (hL.norm.product hx.norm)
    (loss.of_bound (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm x))))

lemma lin (L : E →L[ℝ] F) (hx : Size a x) : Size a (L x) := by
  simpa only [zero_add] using (const L).app hx

lemma bilin (B : E →L[ℝ] F →L[ℝ] G) (hx : Size a x) (hy : Size c y) :
    Size (a+c) (B x y) :=
  (hx.lin B).app hy

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def Extensions.IsLinearMap.tubeCL {f : E → F} (hf : IsLinearMap ℝ f) : E →L[ℝ] F :=
  (hf.mk' f).toContinuousLinearMap

open Size.Extensions

omit [FiniteDimensional ℝ F] in
lemma map {f : E → F} (hf : IsLinearMap ℝ f) (hx : Size a x) : Size a (f x) :=
  hx.lin hf.tubeCL

lemma bi {f : E → F → G} (hf : IsBilinearMap ℝ f)
    (hx : Size a x) (hy : Size c y) :
    Size (a+c) (f x y) :=
  bilin hf.toContinuousBilinearMap hx hy

end Size

open Toll

def single : Basket UIdx where
  test a x := Size a (x inferInstance)
  mono h hx := hx.mono h
  zero _ := Size.zero
  add hx hy := hx.add hy
  map hf hx := hx.map hf

@[toll_rule]
theorem sizeRule [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    SyntaxFor (Size (E := E)) single (fiber E) (fun x => @x) :=
  fun _ _ => Iff.rfl

@[toll_rule]
theorem singleTimes : Times single single single :=
  fun h hx hy => Size.bi h hx hy

section
omit [Setup]

variable [AddCommMonoid E] [Module ℝ E]
  [AddCommMonoid F] [Module ℝ F]

@[toll_rule] theorem linFst : IsLinearMap ℝ (Prod.fst (α := E) (β := F)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

@[toll_rule] theorem linSnd : IsLinearMap ℝ (Prod.snd (α := E) (β := F)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

@[toll_rule] theorem biSMul : IsBilinearMap ℝ ((· • ·) : ℝ → E → E) :=
  ⟨add_smul, smul_assoc, smul_add, fun _ _ _ => smul_comm ..⟩

@[toll_rule] theorem biMul : IsBilinearMap ℝ ((· * ·) : ℝ → ℝ → ℝ) :=
  biSMul

end

/-! ## Smooth periodic fields -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped _root_.ContDiff

open Size.Extensions

namespace Fine
omit [Setup]

variable {f g : Fld E} {u : Fld F}

theorem diff (hf : Fine f) : Differentiable ℝ f :=
  hf.cd.differentiable (by simp)

theorem const (x : E) : Fine (fun _ => x) :=
  ⟨contDiff_const, fun _ _ => rfl⟩

theorem zero : Fine (E := E) 0 := const _

theorem post {φ : E → F} (hf : Fine f)
    (h : ∀ x, ContDiffAt ℝ ∞ φ (f x)) : Fine (φ ∘ f) :=
  ⟨contDiff_iff_contDiffAt.mpr fun x => (h x).comp x hf.cd.contDiffAt,
    fun x k => congrArg φ (hf.periodic x k)⟩

theorem add (hf : Fine f) (hg : Fine g) : Fine (f+g) :=
  ⟨hf.cd.add hg.cd, fun x k => congrArg₂ (· + ·) (hf.periodic x k) (hg.periodic x k)⟩

theorem neg (hf : Fine f) : Fine (-f) :=
  ⟨hf.cd.neg, fun x k => congrArg Neg.neg (hf.periodic x k)⟩

theorem sub (hf : Fine f) (hg : Fine g) : Fine (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem lin (L : E →L[ℝ] F) (hf : Fine f) : Fine (fun x => L (f x)) :=
  hf.post fun _ => L.contDiff.contDiffAt

theorem pair (hf : Fine f) (hu : Fine u) : Fine (fun x => (f x,u x)) :=
  ⟨hf.cd.prodMk hu.cd, fun x k =>
    congrArg₂ Prod.mk (hf.periodic x k) (hu.periodic x k)⟩

theorem smul (a : ℝ) (hf : Fine f) : Fine (a • f) :=
  ⟨contDiff_const.smul hf.cd, fun x k => congrArg (a • ·) (hf.periodic x k)⟩

theorem bilin (L : E →L[ℝ] F →L[ℝ] G) (hf : Fine f) (hu : Fine u) :
    Fine (fun x => L (f x) (u x)) :=
  ⟨(hf.lin L).cd.clm_apply hu.cd, fun x k =>
    congrArg₂ (fun e y => L e y) (hf.periodic x k) (hu.periodic x k)⟩

theorem map [FiniteDimensional ℝ E] {L : E → F} (h : IsLinearMap ℝ L)
    (hf : Fine f) : Fine (fun x => L (f x)) :=
  hf.lin h.tubeCL

theorem bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : E → F → G}
    (h : IsBilinearMap ℝ L) (hf : Fine f) (hu : Fine u) :
    Fine (fun x => L (f x) (u x)) :=
  hf.bilin h.toContinuousBilinearMap hu

protected theorem pd (hf : Fine f) (i : Fin 4) : Fine (pd i f) := by
  refine ⟨hf.cd.pd _ (by simp), fun x k => ?_⟩
  have e : (fun y => f (y + lat k)) = f := funext fun y => hf.periodic y k
  unfold pd
  rw [← fderiv_comp_add_right, e]

protected theorem pds (hf : Fine f) (l : Word) : Fine (pds l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd i

theorem pi {ι : Type} [Fintype ι] {f : ι → Fld E} (hf : ∀ i, Fine (f i)) :
    Fine (fun x i => f i x) :=
  ⟨contDiff_pi.mpr (fun i => (hf i).cd), fun x k =>
   funext fun i => (hf i).periodic x k⟩

theorem parts (hf : Fine f) : Fine (CEFE.parts f) :=
  pi hf.pd

end Fine

/-! ## Smooth bounds -/

variable {p p' v v' : ℝ}

abbrev Zone := Hy (Set (V 4))

/-- Isotropic profile on a region. This generalizes `Smooth`; in the
proof we usually work directly with `Spot`. -/
structure Spot (s : Zone) (p v : ℝ) (f : HF E) : Prop where
  fine : Ev (Fine f)
  est (l : Word) (x : Hy (V 4)) : Ev (x ∈ s) → Size (v - p*l.length) (pds l f x)

lemma Smooth.spot {f : HF E} (hf : Smooth p v f) : Spot slab p v f :=
  ⟨hf.fine, hf.est⟩

lemma Spot.smooth {f : HF E} (hf : Spot slab p v f) : Smooth p v f :=
  ⟨hf.fine, hf.est⟩

variable {s t : Zone}

namespace Spot

variable {f g : HF E} {u : HF F}

lemma congr (hf : Spot s p v f) (h : Ev (f = g)) : Spot s p v g :=
  ⟨filter_all _ => ¡h ▸ ¡hf.fine,
   fun l x hx => (hf.est l x hx).congr (filter_all _ => by rw [¡h])⟩

lemma val (hf : Spot s p v f) {x : Hy (V 4)} (hx : Ev (x ∈ s)) : Size v (f x) := by
  simpa only [pds_nil, List.length_nil, Nat.cast_zero, mul_zero, sub_zero] using hf.est [] x hx

lemma mono (hf : Spot s p v f) (hv : v' ≤ v) : Spot s p v' f :=
  ⟨hf.fine, fun l x hx => (hf.est l x hx).mono (by rarith [hv])⟩

lemma rate (hf : Spot s p v f) (hp : p ≤ p') : Spot s p' v f :=
  ⟨hf.fine, fun l x hx =>
    (hf.est l x hx).mono (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)) _)⟩

private lemma bill [UIdx] (p v : ℝ) (l : Word) :
    w ^ (v - p*l.length) = w ^ v * (l.map fun _ => w ^ (-p)).prod := by
  rw [TiltAt.prod_map_const, sub_eq_add_neg, wp_add, ← neg_mul,
    Real.rpow_mul_natCast wpos.le]

lemma tilt (hf : Spot s p v f) {x : Hy (V 4)} (hx : Ev (x ∈ s)) :
    TiltAt loss (w ^ v) (fun _ => w ^ (-p)) f x :=
  ⟨filter_all _ => fun _ => (wppos _).ne',
   fun k => filter_all _ => ¡hf.fine |>.cd.contDiffAt |>.of_le (WithTop.coe_le_coe.mpr le_top),
   fun l => by simpa only [Size, bill] using hf.est l x hx⟩

lemma ofTilt (hf : Ev (Fine f))
    (h : ∀ x : Hy (V 4), Ev (x ∈ s) →
      TiltAt loss (w ^ v) (fun _ => w ^ (-p)) f x) : Spot s p v f :=
  ⟨hf, fun l x hx => by
    simpa only [Size, bill] using (h x hx).bound l⟩

lemma const {c : Hy E} (hc : Size v c) : Spot s p v (fun _ => c) :=
  ofTilt (.of_forall (Fine.const _))
    (fun _ _ => .const (filter_all _ => fun _ => (wppos _).ne') hc)

lemma zero : Spot s p v (E := E) 0 := const Size.zero

lemma add (hf : Spot s p v f) (hg : Spot s p v g) : Spot s p v (f + g) :=
  ofTilt (filter_all _ => Fine.add ¡hf.fine ¡hg.fine)
    (fun _ hx => (hf.tilt hx).add (hg.tilt hx))

lemma lin (L : E →L[ℝ] F) (hf : Spot s p v f) :
    Spot s p v (fun x => L (f x)) :=
  ofTilt (filter_all _ => Fine.lin L ¡hf.fine) (fun _ hx => (hf.tilt hx).map L)

lemma bilin (L : E →L[ℝ] F →L[ℝ] G)
    (hf : Spot s p v f) (hu : Spot s p v' u) :
    Spot s p (v+v') (fun x => L (f x) (u x)) :=
  ofTilt (filter_all _ => Fine.bilin L ¡hf.fine ¡hu.fine) (fun _ hx => by
    simpa only [wp_add] using (hf.tilt hx).bilinear L (hu.tilt hx))

lemma map [FiniteDimensional ℝ E] {L : E → F} (hL : IsLinearMap ℝ L)
    (hf : Spot s p v f) :
    Spot s p v (fun x => L (f x)) :=
  hf.lin hL.tubeCL

lemma bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : E → F → G} (hL : IsBilinearMap ℝ L)
    (hf : Spot s p v f) (hu : Spot s p v' u) :
    Spot s p (v+v') (fun x => L (f x) (u x)) :=
  bilin hL.toContinuousBilinearMap hf hu

protected lemma pd (hf : Spot s p v f) (i : Fin 4) :
    Spot s p (v-p) (pd i f) :=
  ofTilt (filter_all _ => Fine.pd ¡hf.fine i) (fun _ hx => by
    simpa only [sub_eq_add_neg, wp_add] using (hf.tilt hx).pd i)

protected lemma pds (hf : Spot s p v f) (l : Word) :
    Spot s p (v-p*l.length) (pds l f) := by
  induction l with
  | nil =>
    simpa only [List.length_nil, Nat.cast_zero, mul_zero, sub_zero, pds_nil] using hf
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (ih.pd i).mono (by rarith)

end Spot

/-- Index type used to register field estimates with `toll`. -/
abbrev Site := UIdx × V 4

def sleek (s : Zone) (p : ℝ) : Basket Site where
  test v f := Spot s p v (fun x => f (inferInstance,x))
  mono h hf := hf.mono h
  zero _ := Spot.zero
  add hf hg := Spot.add hf hg
  map h hf := Spot.map h hf

@[toll_rule]
theorem spotRule [FiniteDimensional ℝ E] :
    SyntaxFor (Spot (E := E) s p) (sleek s p) (fiber E)
      (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
theorem sleekTimes : Times (sleek s p) (sleek s p) (sleek s p) :=
  fun h hx hy => Spot.bi h hx hy

@[toll_rule]
theorem sleekRate (h : p ≤ p') : Weaker (sleek s p) (sleek s p') :=
  fun hx => Spot.rate hx h

@[toll_rule]
theorem smoothRule [FiniteDimensional ℝ E] :
    SyntaxFor (Smooth (E := E) p) (sleek slab p) (fiber E)
      (fun f d => @f d.1 d.2) :=
  fun _ _ => ⟨Smooth.spot, Spot.smooth⟩

/-! ### A couple of examples -/

example {x y : Hy ℝ} (hx : Size 2 x) (hy : Size 1 y) : Size 2 (x-y*y) := by
  toll [hx, hy]

example [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (B : E → F → G) (hB : IsBilinearMap ℝ B)
    {x : HF E} {y : HF F} {z : HF G}
    (hx : Gain (Smooth p) v x) (hy : Smooth p v' y) (hz : Ghost (Smooth p) z) :
    Gain (Smooth p) (v + v') ((fun i => B (x i) (y i)) + z) := by
  toll [hB, hx, hy, hz]

/-! Optional additional instance shortcuts for use on normed spaces and
their finite products (as for `FastInstances`). -/

namespace Fleet

variable (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

scoped instance (priority := 1100) : FiniteDimensional ℝ (E × F) := inferInstance

scoped instance (priority := 1100) (ι : Type) [Fintype ι] :
    FiniteDimensional ℝ (ι → E) := inferInstance

attribute [scoped instance 5000] Pi.instAdd Pi.instSub Pi.instNeg

@[reducible] scoped instance (priority := 1100) add : Add E := inferInstance
@[reducible] scoped instance (priority := 1100) sub : Sub E := inferInstance
@[reducible] scoped instance (priority := 1100) neg : Neg E := inferInstance

end Fleet

open scoped Fleet

/-! More closure rules; the charge range can be hyperfinite. -/

open _root_.Filter Topology
variable {ι : Type}

section
omit [NormedSpace ℝ E]

lemma Size.pi [Fintype ι] {x : Hy (ι → E)} (h : ∀ i, Size v (x i)) :
    Size v x := by
  refine size_iff_test.mpr fun c hc => ?_
  have hh : Ev (∀ i, ‖x i‖ ≤ w ^ c) := eventually_all.mpr fun i => (h i).test hc
  exact hh.mono fun hi => (pi_norm_le_iff_of_nonneg (wppos _).le).mpr hi

omit [Setup] in
lemma bound_hsum {B : Budget} {d m : Hy ℝ} {u : Hy (Finset ι)} {f : Hy (ι → E)}
    (hu : Nat.cast u.card ≲[B] d)
    (h : ∀ i : Hy ι, Ev (i ∈ u) → ‖f i‖ ≲[B] m) :
    ‖∑ i ∈ u, f i‖ ≲[B] d * m := by
  by_cases hne : Ev u.Nonempty
  · obtain ⟨i, hi⟩ := ev_exists.mp (hne.mono fun he => u.exists_max_image (fun j => ‖f j‖) he)
    obtain ⟨hi, hmax⟩ := ev_and.mp hi
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hu.mul (h i hi))
    exact hmax.mono fun hm => by
      rw [← nsmul_eq_mul]
      exact (norm_sum_le _ _).trans (u.sum_le_card_nsmul _ _ hm)
  · exact .of_abs_le ((ev_not.mpr hne).mono fun he => by
      rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, norm_zero, abs_zero]
      exact abs_nonneg _)

lemma Size.hsum {u : Hy (Finset ι)} {f : Hy (ι → E)}
    (hu : Size 0 (Nat.cast (R := ℝ) u.card))
    (h : ∀ i : Hy ι, Ev (i ∈ u) → Size v (f i)) :
    Size v (∑ i ∈ u, f i) := by
  simpa only [Size, Real.rpow_zero, one_mul] using
    bound_hsum (Size.real.mp hu) (f := f) h

end

omit [Setup] in
lemma Fine.low {f : Fld E} (hf : Fine f) {n : ℕ} {x : V 4} :
    ContDiffAt ℝ n f x :=
  hf.cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

omit [Setup] in
lemma Fine.sum {u : Finset ι} {f : ι → Fld E}
    (hf : ∀ i ∈ u, Fine (f i)) : Fine (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

namespace Spot

lemma pi [Fintype ι] {f : Hy (ι → Fld E)} (hf : ∀ i, Spot s p v (f i)) :
    Spot s p v (fun x i => f i x) :=
  ofTilt ((show Ev (∀ i, Fine (f i)) from
      eventually_all.mpr fun i => (hf i).fine).mono fun he => Fine.pi he)
    (fun _ hx => .pi (.of_forall fun _ => (wppos _).ne') (fun i => (hf i).tilt hx))

lemma parts {f : HF E} (hf : Spot s p v f) :
    Spot s p (v-p) (CEFE.parts f) :=
  pi hf.pd

lemma hsum {u : Hy (Finset ι)} {f : Hy (ι → Fld E)}
    (hu : Size 0 (Nat.cast (R := ℝ) u.card))
    (h : ∀ i : Hy ι, Ev (i ∈ u) → Spot s p v (f i)) :
    Spot s p v (∑ i ∈ u, f i) := by
  have hf : Ev (∀ i ∈ u, Fine (f i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).fine
  refine ⟨filter_all _ => Fine.sum ¡hf, fun l x hx => ?_⟩
  exact (Size.hsum (f := fun i => pds l (f i) x)
      hu fun i hi => (h i hi).est l x hx).congr
    (hf.mono fun hh => (pds_sum fun i hi => (hh i hi).low).symm)

variable {f g : HF E}

lemma neg (hf : Spot s p v f) : Spot s p v (-f) :=
  ofTilt (filter_all _ => Fine.neg ¡hf.fine)
    (fun _ hx => (hf.tilt hx).neg)

lemma sub (hf : Spot s p v f) (hg : Spot s p v g) : Spot s p v (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma shrink (hf : Spot s p v f) (ht : Ev (t ⊆ s)) : Spot t p v f :=
  ⟨hf.fine, fun l x hx => hf.est l x (filter_all _ => (¡ht) ¡hx)⟩

lemma ofLocal (hf : Spot s p v f) (hg : Ev (Fine g))
    (e : ∀ x : Hy (V 4), Ev (x ∈ s) → Ev (f =ᶠ[𝓝 x] g)) :
    Spot s p v g :=
  ofTilt hg (fun x hx => (hf.tilt hx).congr ((e x hx).mono fun he => he.symm))

lemma union (hs : Spot s p v f) (ht : Spot t p v f) : Spot (s ∪ t) p v f :=
  ⟨hs.fine, fun l x hx =>
    (ev_or.mp hx).elim (hs.est l x) (ht.est l x)⟩

lemma ofLt (h : ∀ c < v, Spot s p c f) : Spot s p v f :=
  ⟨(h _ (sub_one_lt v)).fine, fun l x hx => size_of_lt fun d hd => by
    have h' := (h (d+p*l.length) (by rarith [hd])).est l x hx
    exact h'.mono (by rarith)⟩

end Spot

/-! ## Peak estimates and negligible errors -/

/-- Value bound on a region. -/
structure Peak (s : Zone) (v : ℝ) (f : HF E) : Prop where
  fine : Ev (Fine f)
  val {x : Hy (V 4)} : Ev (x ∈ s) → Size v (f x)

variable {f g : HF E}

lemma Spot.peak (hf : Spot s p v f) : Peak s v f :=
  ⟨hf.fine, hf.val⟩

namespace Peak

lemma mono (hf : Peak s v f) (h : v' ≤ v) : Peak s v' f :=
  ⟨hf.fine, fun hx => (hf.val hx).mono h⟩

lemma shrink (hf : Peak s v f) (ht : Ev (t ⊆ s)) : Peak t v f :=
  ⟨hf.fine, fun hx => hf.val (filter_all _ => (¡ht) ¡hx)⟩

lemma test (hf : Peak s v f) (h : c < v) :
    Ev (∀ x ∈ s, ‖f x‖ ≤ w ^ c) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (hf.val hx).test h

lemma ofLe (hf : Ev (Fine f)) (h : Ev (∀ x ∈ s, ‖f x‖ ≤ w ^ v)) : Peak s v f :=
  ⟨hf, fun hx => Size.of_le (filter_all _ => (¡h) _ ¡hx)⟩

lemma eqOn (hf : Peak s v f) (hg : Ev (Fine g))
    (e : Ev (s.EqOn f g)) : Peak s v g :=
  ⟨hg, fun hx => (hf.val hx).congr (filter_all _ => (¡e) ¡hx)⟩

lemma ofLt (h : ∀ c < v, Peak s c f) : Peak s v f :=
  ⟨(h _ (sub_one_lt v)).fine, fun hx => size_of_lt fun c hc => (h c hc).val hx⟩

lemma union (hs : Peak s v f) (ht : Peak t v f) : Peak (s ∪ t) v f :=
  ⟨hs.fine, fun hx => (ev_or.mp hx).elim hs.val ht.val⟩

lemma zero : Peak s v (E := E) 0 :=
  ⟨.of_forall Fine.zero, fun _ => Size.zero⟩

lemma add (hf : Peak s v f) (hg : Peak s v g) : Peak s v (f + g) :=
  ⟨filter_all _ => Fine.add ¡hf.fine ¡hg.fine,
   fun hx => (hf.val hx).add (hg.val hx)⟩

variable [FiniteDimensional ℝ E]

lemma map {L : E → F} (h : IsLinearMap ℝ L) (hf : Peak s v f) :
    Peak s v (fun x => L (f x)) :=
  ⟨filter_all _ => Fine.map h ¡hf.fine, fun hx => (hf.val hx).map h⟩

lemma bi [FiniteDimensional ℝ F] {L : E → F → G}
    (h : IsBilinearMap ℝ L) (hf : Peak s v f) {u : HF F} (hu : Peak s v' u) :
    Peak s (v+v') (fun x => L (f x) (u x)) :=
  ⟨filter_all _ => Fine.bi h ¡hf.fine ¡hu.fine,
   fun hx => Size.bi h (hf.val hx) (hu.val hx)⟩

end Peak

def summit (s : Zone) : Basket Site where
  test v f := Peak s v (fun x => f (inferInstance,x))
  mono h hf := hf.mono h
  zero _ := Peak.zero
  add hf hg := Peak.add hf hg
  map h hf := Peak.map h hf

@[toll_rule]
theorem peakRule [FiniteDimensional ℝ E] :
    SyntaxFor (Peak (E := E) s) (summit s) (fiber E)
      (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
theorem summitTimes : Times (summit s) (summit s) (summit s) :=
  fun h hx hy => Peak.bi h hx hy

@[toll_rule]
theorem sleekPeak : Weaker (sleek s p) (summit s) :=
  fun hx => Spot.peak hx

@[toll_rule]
theorem summitSleek : Times (summit s) (sleek s p) (summit s) :=
  fun h hx hy => Peak.bi h hx (Spot.peak hy)

/-- Characterization in terms of derivative-wise value bounds. -/
lemma spot_iff :
    Spot s p v f ↔ ∀ l : Word, Peak s (v-p*l.length) (pds l f) :=
  ⟨fun h l => (h.pds l).peak,
   fun h => ⟨(h []).fine, fun l _ => (h l).val⟩⟩

lemma Negl.ghost (hf : Negl s f) (h : Ev (Fine f)) (p : ℝ) :
    Ghost (Spot s p) f :=
  fun _ => ⟨h, fun l x hx => hf l x hx _⟩

lemma Ghost.negl (hf : Ghost (Spot s p) f) : Negl s f :=
  fun l x hx a => ((hf (a+p*l.length)).est l x hx).mono (by rarith)

lemma Ghost.rate (hf : Ghost (Spot s p) f) (p' : ℝ) :
    Ghost (Spot s p') f :=
  hf.negl.ghost (hf 0).fine p'

lemma Negl.shrink (hf : Negl s f) (ht : Ev (t ⊆ s)) : Negl t f :=
  fun l x hx => hf l x (filter_all _ => (¡ht) ¡hx)

omit [NormedSpace ℝ E] in
lemma uniform_gain {s : Hy (Set ι)} {f : Hy (ι → E)}
    (h : ∀ i : Hy ι, Ev (i ∈ s) → Gain Size v (f i)) :
    ∃ c > v, Ev (∀ i ∈ s, ‖f i‖ ≤ w ^ c) := by
  obtain ⟨u, hm, hv, ht⟩ := exists_seq_strictAnti_tendsto v
  obtain ⟨n, hn⟩ := uniformize (fun n i => i ∈ s → ‖f i‖ ≤ w ^ u n)
    (.of_forall fun _ _ _ hmn hm' hi => (hm' hi).trans (wple (hm.antitone hmn))) (by
      intro i
      by_cases hi : Ev (i ∈ s)
      · obtain ⟨c,hc,hf⟩ := h i hi
        obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hc)).exists
        exact ⟨n, ev_imp.mpr fun _ => hf.test hn⟩
      · exact ⟨0, ev_imp.mpr fun hh => (hi hh).elim⟩)
  exact ⟨u n, hv n, hn⟩

lemma peak_gain (hf : Ev (Fine f))
    (h : ∀ x : Hy (V 4), Ev (x ∈ s) → Gain Size v (f x)) :
    Gain (Peak s) v f := by
  obtain ⟨c,hc,hle⟩ := uniform_gain h
  exact ⟨c,hc,Peak.ofLe hf hle⟩

/-! ## A frequent bootstrap pattern

Suppose a quantity has some power bound. Often, if not negligible,
it has an optimal valuation. Hence a step yielding a strict gain,
even if unquantified, can force negligibility.
-/

omit [Setup] in
theorem optimum (P : ℝ → Prop) (m : Antitone P)
    (closed : ∀ a : ℝ, (∀ c < a, P c) → P a)
    (start : ∃ a, P a) (hh : ¬∀ a, P a) :
    ∃ a, P a ∧ ∀ c, P c → c ≤ a := by
  obtain ⟨d,hd⟩ := not_forall.mp hh
  have hb : BddAbove {a | P a} :=
    ⟨d, fun _ hc => le_of_not_ge fun h => hd (m h hc)⟩
  refine ⟨sSup {a | P a}, closed _ (fun c hc => ?_), fun _ => le_csSup hb⟩
  obtain ⟨d,hd,hcd⟩ := exists_lt_of_lt_csSup (s := {a | P a}) start hc
  exact m hcd.le hd

omit [Setup] in
theorem boost (P : ℝ → Prop) (m : Antitone P)
    (closed : ∀ a : ℝ, (∀ c < a, P c) → P a)
    (start : P a)
    (step : ∀ c ≥ a, P c → ∃ d > c, P d) :
    ∀ c, P c := by
  by_contra hh
  obtain ⟨c,hc,opt⟩ := optimum P m closed ⟨_,start⟩ hh
  obtain ⟨d,hcd,hd⟩ := step c (opt a start) hc
  exact hcd.not_ge (opt d hd)

omit [NormedSpace ℝ E] in
lemma size_optimum {x : Hy E} (hm : Mild Size x) (ht : ¬Tiny x) :
    ∃ a : ℝ, ‖x‖ ≐[loss] w ^ a := by
  obtain ⟨a,ha,opt⟩ := optimum (fun a => Size a x) (fun _ _ h hx => hx.mono h)
    (fun _ => size_of_lt) hm ht
  refine ⟨a,ha,?_⟩
  by_contra hh
  obtain ⟨c,hac,hc⟩ := gain_iff_strict.mpr hh
  exact hac.not_ge (opt c hc)

lemma loss_powers : loss.StdPowers 0 := Budget.subpow_powers ..

lemma wp_mul [UIdx] (a c : ℝ) : w ^ (a*c) = (w ^ a) ^ c := Real.rpow_mul wpos.le _ _

lemma size_rpow_iff {x : Hy ℝ} (hx : Ev (0 ≤ x)) (h : 0 < c) :
    Size (v*c) (x ^ c) ↔ Size v x := by
  simp only [Size.real, wp_mul]
  exact Budget.bound_rpow_iff loss_powers (.const _) (.of_forall h) hx
    (.of_forall (wppos _).le)

lemma size_sq_iff {x : Hy ℝ} (hx : Ev (0 ≤ x)) :
    Size (v*2) (x ^ 2) ↔ Size v x := by
  simpa only [Real.rpow_two] using size_rpow_iff (v := v) hx (show 0 < (2 : ℝ) by rarith)

/-! ## Parameter dependence

`Cts` means smooth everywhere with joint convergence of all partials.
-/

omit [Setup] in
lemma tends_of_pds {l : Filter ι} {f : ι → Fld E} {g : Fld E} {x : V 4}
    (hf : ∀ᶠ i in l, ContDiff ℝ ∞ (f i)) (hg : ContDiff ℝ ∞ g)
    (t : ∀ m : Word, Tendsto (fun z => pds m (f z.1) z.2)
      (l ×ˢ 𝓝 x) (𝓝 (pds m g x))) :
    TendsCAt ∞ l f g x := by
  have hp {h : Fld E} (hh : ContDiff ℝ ∞ h) (m : Word) (y : V 4) :
      DifferentiableAt ℝ (pds m h) y :=
    (hh.pds (m := ∞) m (WithTop.coe_le_coe.mpr le_top)).differentiable (by simp) y
  apply TendsCAt.infty
  intro N
  suffices ∀ m : Word, TendsCAt N l (fun i => pds m (f i)) (pds m g) x from this []
  induction N with
  | zero =>
    intro m
    rw [Nat.cast_zero]
    exact TendsCAt.zero (t m)
      ((tendsto_fst.eventually hf).mono fun _ h => (hp h m _).continuousAt)
      (.of_forall fun _ => (hp hg m _).continuousAt)
  | succ N ih =>
    intro m
    rw [Nat.cast_succ]
    refine TendsCAt.succ (t m)
      ((tendsto_fst.eventually hf).mono fun _ h => hp h m _)
      (.of_forall (hp hg m)) ?_
    let L (j : Fin 4) := ContinuousLinearMap.smulRightL ℝ (V 4) E
      (ContinuousLinearMap.proj j)
    have rep (h : Fld E) : fderiv ℝ (pds m h) =
        fun y => ∑ j, L j (pds (j::m) h y) := by
      funext y
      apply ContinuousLinearMap.ext
      intro v
      rw [fderiv_apply_eq_sum_pd, sum_apply]
      rfl
    simp only [rep]
    exact TendsCAt.sum (fun j _ => (ih (j::m)).clm (L j))

section
variable {f g : Par → Fld E} {u : Par → Fld F}

namespace Cts

lemma cd (hf : Cts f) (a : Par) : ContDiff ℝ ∞ (f a) :=
  contDiff_iff_contDiffAt.mpr fun x => (hf a x).contDiffAt

lemma joint (hf : Cts f) : Continuous (fun z : Par × V 4 => f z.1 z.2) :=
  continuous_iff_continuousAt.mpr fun z => by
    rw [ContinuousAt, nhds_prod_eq]
    exact (hf z.1 z.2).tendsto

lemma ofJoint (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (h : ∀ l : Word, Continuous (fun z : Par × V 4 => pds l (f z.1) z.2)) :
    Cts f :=
  fun a x => tends_of_pds (.of_forall hf) (hf a) fun l => by
    have t := (h l).continuousAt (x := (a,x))
    rw [ContinuousAt, nhds_prod_eq] at t
    exact t

lemma fixed {f : Fld E} (hf : ContDiff ℝ ∞ f) : Cts (fun _ => f) :=
  fun _ _ => hf.contDiffAt.tendsCAt

lemma const {c : Par → E} (hc : Continuous c) : Cts (fun a _ => c a) :=
  fun _ _ => tendsCAt_const hc.continuousAt

protected lemma pd (hf : Cts f) (i : Fin 4) : Cts (fun a => pd i (f a)) :=
  fun _ _ => ((hf ..).fderiv_right (by simp)).clm_apply tendsCAt_fixed

protected lemma pds (hf : Cts f) (l : Word) : Cts (fun a => pds l (f a)) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.pd i

lemma post {φ : E → F} (hf : Cts f)
    (h : ∀ a x, ContDiffAt ℝ ∞ φ (f a x)) :
    Cts (fun a => φ ∘ f a) :=
  fun a x => (hf a x).post (h a x)

lemma pair (hf : Cts f) (hu : Cts u) :
    Cts (fun a x => (f a x, u a x)) :=
  fun a x => (hf a x).prodMk (hu a x)

lemma comp {g : Par → Fld (V 4)} (hf : Cts f) (hg : Cts g) :
    Cts (fun a => f a ∘ g a) :=
  fun a x => (hg a x).andThen (hf a _)

lemma pi [Fintype ι] {f : ι → Par → Fld E} (hf : ∀ i, Cts (f i)) :
    Cts (fun a x i => f i a x) :=
  fun a x => TendsCAt.pi (fun i => hf i a x)

lemma add (hf : Cts f) (hg : Cts g) : Cts (f+g) :=
  fun a x => (hf a x).add (hg a x)

lemma neg (hf : Cts f) : Cts (-f) :=
  fun a x => (hf a x).neg

lemma sub (hf : Cts f) (hg : Cts g) : Cts (f-g) :=
  fun a x => (hf a x).sub (hg a x)

end Cts

namespace Family

lemma fine (hf : Family f) (a : Par) : Fine (f a) :=
  ⟨hf.cts.cd a, hf.periodic a⟩

lemma mk' (hc : Cts f) (hf : ∀ a, Fine (f a)) : Family f :=
  ⟨hc, fun a => (hf a).periodic⟩

lemma fixed {f : Fld E} (hf : Fine f) : Family (fun _ => f) :=
  mk' (.fixed hf.cd) fun _ => hf

lemma zero : Family (E := E) 0 := fixed Fine.zero

lemma const {c : Par → E} (hc : Continuous c) : Family (fun a _ => c a) :=
  mk' (.const hc) fun _ => .const _

protected lemma pd (hf : Family f) (i : Fin 4) :
    Family (fun a => pd i (f a)) :=
  mk' (hf.cts.pd i) fun _ => (hf.fine _).pd i

protected lemma pds (hf : Family f) (l : Word) :
    Family (fun a => pds l (f a)) :=
  mk' (hf.cts.pds l) fun _ => (hf.fine _).pds l

lemma add (hf : Family f) (hg : Family g) : Family (f+g) :=
  mk' (hf.cts.add hg.cts) fun _ => (hf.fine _).add (hg.fine _)

lemma neg (hf : Family f) : Family (-f) :=
  mk' hf.cts.neg fun _ => (hf.fine _).neg

lemma sub (hf : Family f) (hg : Family g) : Family (f-g) :=
  mk' (hf.cts.sub hg.cts) fun _ => (hf.fine _).sub (hg.fine _)

lemma pair (hf : Family f) (hu : Family u) :
    Family (fun a x => (f a x, u a x)) :=
  mk' (hf.cts.pair hu.cts) fun _ => (hf.fine _).pair (hu.fine _)

lemma post {φ : E → F} (hf : Family f)
    (h : ∀ a x, ContDiffAt ℝ ∞ φ (f a x)) :
    Family (fun a => φ ∘ f a) :=
  mk' (hf.cts.post h) fun a => (hf.fine a).post (h a)

lemma pi [Fintype ι] {f : ι → Par → Fld E} (hf : ∀ i, Family (f i)) :
    Family (fun a x i => f i a x) :=
  mk' (.pi fun i => (hf i).cts) fun _ => .pi fun i => (hf i).fine _

lemma parts (hf : Family f) : Family (fun a => CEFE.parts (f a)) :=
  pi hf.pd

lemma lin (L : E →L[ℝ] F) (hf : Family f) :
    Family (fun a x => L (f a x)) :=
  hf.post fun _ _ => L.contDiff.contDiffAt

lemma bilin (L : E →L[ℝ] F →L[ℝ] G) (hf : Family f) (hu : Family u) :
    Family (fun a x => L (f a x) (u a x)) :=
  ((hf.lin L).pair hu).post fun _ _ => contDiffAt_fst.clm_apply contDiffAt_snd

lemma map [FiniteDimensional ℝ E] {L : E → F} (h : IsLinearMap ℝ L)
    (hf : Family f) : Family (fun a x => L (f a x)) :=
  hf.lin h.tubeCL

lemma bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : E → F → G} (h : IsBilinearMap ℝ L) (hf : Family f) (hu : Family u) :
    Family (fun a x => L (f a x) (u a x)) :=
  bilin h.toContinuousBilinearMap hf hu

lemma sum {s : Finset ι} {f : ι → Par → Fld E} (hf : ∀ i ∈ s, Family (f i)) :
    Family (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

end Family
end

/-! ## Basic consequences of tame input bounds -/

namespace Tame

variable {x : Hy (V 4)} {l : Word}

lemma low (hf : Tame s f) (hl : l.length ≤ 20) (hx : Ev (x ∈ s)) :
    ‖pds l f x‖ ≲ 1 := by
  simpa only [Nat.sub_eq_zero_of_le hl, Nat.cast_zero, mul_zero, Real.rpow_zero]
    using hf l x hx

lemma val (hf : Tame s f) (hx : Ev (x ∈ s)) : ‖f x‖ ≲ 1 :=
  hf.low (l := []) (by decide) hx

lemma jet (hf : Tame s f) (hx : Ev (x ∈ s)) (hc : Ev (ContDiffAt ℝ ∞ f x)) :
    JetAt Budget.base 20 1 f x :=
  .of_std_pds (filter_all _ => (¡hc).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun _ hl => Budget.bound_base.mpr (hf.low hl hx))

lemma tilt (hf : Tame s f) (hx : Ev (x ∈ s)) (hc : Ev (ContDiffAt ℝ ∞ f x))
    (hl : l.length ≤ 20) :
    TiltAt Budget.base 1 (fun _ => w ^ (-q₀)) (pds l f) x := by
  refine ⟨.of_forall fun _ => (wppos _).ne',
    fun k => filter_all _ => (¡hc).pds l (WithTop.coe_le_coe.mpr le_top), fun m => ?_⟩
  simp only [TiltAt.prod_map_const, one_mul]
  apply Budget.bound_base.mpr
  have hb := hf (m ++ l) x hx
  simp only [pds_append, List.length_append] at hb
  refine hb.trans (.of_le (.of_forall (wppos _).le) (.of_forall ?_))
  intro _
  rw [← Real.rpow_mul_natCast wpos.le]
  apply wple
  apply mul_le_mul_of_nonpos_left (Nat.cast_le.mpr ?_) (by unfold q₀; darith)
  exact Nat.sub_le_iff_le_add.mpr (Nat.add_le_add_left hl _)

lemma spotPds (hf : Tame s f) (hc : Ev (Fine f)) (hl : l.length ≤ 20) :
    Spot s q₀ 0 (pds l f) :=
  .ofTilt (filter_all _ => (¡hc).pds l) (fun _ hx => by
    simp only [Real.rpow_zero]
    exact (hf.tilt hx (filter_all _ => (¡hc).cd.contDiffAt) hl).mono_budget loss.base_le)

lemma spot (hf : Tame s f) (hc : Ev (Fine f)) : Spot s q₀ 0 f :=
  hf.spotPds hc (l := []) (by decide)

end Tame

/-! ## Internal inputs -/

lemma τpos [UIdx] : 0 < τ := wppos _

lemma τle [UIdx] : τ ≤ 1 := by
  simpa only [τ, Real.rpow_zero] using wple Setup.b_pos.le

lemma crossing_after [UIdx] : firstTime < crossing := by
  unfold firstTime
  rarith [τpos]

lemma wp_small (h : 0 < a) : w ^ a ≺ 1 := by
  simpa only [Real.rpow_zero] using (wp_strict h).strict

lemma wp_lt (h : 0 < a) (hc : 0 < c) : Ev (w ^ a < c) :=
  (wp_small h).lt_mul hc |>.mono fun hi => by
    simpa only [abs_of_pos (wppos _), abs_one, mul_one] using hi

structure Span [UIdx] : Prop where
  after : -0.05 < firstTime
  cross : crossing ≤ 0.2

lemma Span.gap [UIdx] (h : Span) : 0.05 < topTime - firstTime := by
  unfold topTime
  darith [h.cross, crossing_after]

lemma Span.order [UIdx] (h : Span) : firstTime < topTime := by darith [h.gap]

lemma span [Ready] : Ev Span := by
  have ht : Ev (τ < 0.025) := wp_lt Setup.b_pos (by darith)
  filter_upwards [Ready.location, ht] with i hi ht
  refine ⟨?_, hi.2⟩
  unfold firstTime
  darith [hi.1, ht]

/-- Some basic goodness properties we can rely on internally. -/
structure Loaded [UIdx] [Load] : Prop extends Span, Geometry, ExactHistory where
  chartCd (s : Bool) : ContDiff ℝ ∞ (chart s)
  refFine : Fine refSol
  sideFine : Fine side
  targetFine : Fine target
  historyFine : Fine history
  calmFine : Fine calm
  hazeFine (s : Bool) : Fine (haze s)
  tonesFine (k : Charge) : Fine (tones k)
  thread : ∀ x ∈ slab, CEFE.Thread (frame x) 0
  facing : ∀ x ∈ slab, side x ∈ Set.Icc 0 5 → CEFE.timelike (sideNormal x)

omit [Setup] in
lemma Within.ev {X : Type} [TopologicalSpace X] {p : X → Prop} {x : Hy X}
    (h : Within p x) : Ev (p x) := by
  obtain ⟨_, _, hp, hx⟩ := h
  exact hx.mono fun hi => hp _ hi

section
variable [Ready] [Pick]

lemma given : InputsAt := Ready.atPick

lemma loaded : Ev Loaded := by
  have ht : Ev (∀ x ∈ slab, CEFE.Thread (frame x) 0) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (given.frameMargin x hx).ev
  have hf : Ev (∀ x ∈ slab, side x ∈ Set.Icc 0 5 → CEFE.timelike (sideNormal x)) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hd =>
      (given.sideMargin x (hx.and hd)).ev
  filter_upwards [Ready.inputs, span, given.geom, given.exactHist, ht, hf]
    with i hu hs hg he ht hf
  exact ⟨hs,hg,he,fun s => (hu.chartCts s).cd param,
    hu.refFamily.fine param, hu.sideFamily.fine param, hu.targetFamily.fine param,
    hu.historyFamily.fine param, hu.calmFamily.fine param,
    fun s => (hu.hazeFamily s).fine param, fun k => (hu.tonesFamily k).fine param,
    ht,hf⟩

lemma spotRef : Spot slab q₀ 0 refSol :=
  given.refTame.spot (filter_all _ => (¡loaded).refFine)

lemma spotSide : Spot slab q₀ 0 side :=
  given.sideTame.spot (filter_all _ => (¡loaded).sideFine)

end

lemma all_pick {P : Hy (Par → Prop)} (h : ∀ [Pick], Ev (P param)) : Ev (∀ a, P a) :=
  ev_forall.mpr fun a => @h ⟨a⟩

structure Rack [UIdx] : Prop extends Inputs where
  loaded : ∀ p, vary Loaded p

lemma rack [Ready] : Ev Rack :=
  have h : Ev (∀ p, vary Loaded p) := all_pick loaded
  filter_all _ => ⟨¡Ready.inputs, ¡h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
