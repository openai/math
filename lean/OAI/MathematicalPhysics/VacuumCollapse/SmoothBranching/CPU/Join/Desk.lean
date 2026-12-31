module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Algebra
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUWordJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The joining procedure (Cl3)

A finite algebraic construction followed by estimates. For the second part
of this file see `Track` and `Good` below.

## Algebra

Linear extensions of differentiation and integration for word curves,
and the algebraic part of the obstruction/correction procedure.
See `Desk` below.

In the join problem the left-composition equations are linear, and
covariant under attaching a constant word on the right. We want linear
response maps **everywhere defined**, including on bad inputs. We also
want to keep using this covariance easily, even though the calculations
lead through derivatives and integrals of somewhat involved expressions.
Scalar Hamel extensions do this for us: upgraded naturally (e.g. via
double dual) they continue to commute with right multiplications whenever
the curve has bounded word depth. No regularity needed for those formal
calculations. On good inputs we have the usual calculus in any case.

This also means we don't have to repeatedly move curves into finite
dimensional boxes to integrate (ambient word space not complete).

Parts of the construction work for any normed space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Join

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
open scoped Extensions.Matrix

sb_fix_matrix
open scoped FastInstances

noncomputable section

section
namespace Hamel

open Module MeasureTheory Set Filter
open scoped Topology ContDiff

private theorem ex_d (x : ℝ) :
    ∃ l : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ g : ℝ → ℝ, DifferentiableAt ℝ g x → l g = deriv g x := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {g | DifferentiableAt ℝ g x}
      add_mem' := fun h k => DifferentiableAt.add h k
      zero_mem' := differentiableAt_const _
      smul_mem' := fun c _ h => DifferentiableAt.const_smul h c }
  let l : S →ₗ[ℝ] ℝ :=
    { toFun := fun g => deriv g.1 x
      map_add' := fun g h => deriv_add g.2 h.2
      map_smul' := fun c g => deriv_const_smul c g.2 }
  obtain ⟨e, he⟩ := l.exists_extend
  exact ⟨e, fun g hg => LinearMap.congr_fun he ⟨g, hg⟩⟩

private theorem ex_int (a b : ℝ) :
    ∃ l : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ g : ℝ → ℝ,
      IntervalIntegrable g volume a b → l g = ∫ x in a..b, g x := by
  let S : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {g | IntervalIntegrable g volume a b}
      add_mem' := fun h k => IntervalIntegrable.add h k
      zero_mem' := intervalIntegrable_const
      smul_mem' := fun c _ h => IntervalIntegrable.const_mul h c }
  let l : S →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x in a..b, g.1 x
      map_add' := fun g h => intervalIntegral.integral_add g.2 h.2
      map_smul' := fun c g => intervalIntegral.integral_const_mul c g.1 }
  obtain ⟨e, he⟩ := l.exists_extend
  exact ⟨e, fun g hg => LinearMap.congr_fun he ⟨g, hg⟩⟩

open scoped FastInstances.Normed

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Curve runs in some finite-dimensional box. -/
@[expose] def Small (f : ℝ → E) : Prop :=
  ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧ ∀ x, f x ∈ S

variable {f : ℝ → E} (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)

private def into : (ℝ → E) →ₗ[ℝ] Dual ℝ (Dual ℝ E) where
  toFun g := {
    toFun := fun p => L (fun x => p (g x))
    map_add' p q := L.map_add _ _
    map_smul' c p := L.map_smul c _ }
  map_add' g h := LinearMap.ext fun p => by
    change L (fun x => p (g x + h x)) = L _ + L _
    rw [← map_add]
    congr; ext; exact p.map_add _ _
  map_smul' c g := LinearMap.ext fun p => by
    change L (fun x => p (c • g x)) = c • L _
    rw [← map_smul]
    congr; ext; exact p.map_smul _ _

-- Opacity for the primitive Hamel operations avoids reduction
-- costs in longer calculations.

private opaque choice :
    {p : (ℝ → E) →ₗ[ℝ] E // ∀ (g : ℝ → E) y,
      (∀ q : E →ₗ[ℝ] ℝ, q y = L (fun x => q (g x))) → p g = y} :=
  ⟨((Dual.eval ℝ E).exists_leftInverse_of_injective (eval_ker ..)).choose ∘ₗ into L, by
    intro g y h
    have hi : into L g = Dual.eval ℝ E y := LinearMap.ext fun q => (h q).symm
    rw [LinearMap.comp_apply, hi]
    exact LinearMap.congr_fun
      ((Dual.eval ℝ E).exists_leftInverse_of_injective (eval_ker ..)).choose_spec y⟩

/-- Lift of a scalar functional, natural on finite-rank curves. -/
def lift : (ℝ → E) →ₗ[ℝ] E := (choice L).val

private theorem lift_eq {y : E}
    (h : ∀ p : E →ₗ[ℝ] ℝ, p y = L (fun x => p (f x))) : lift L f = y :=
  (choice L).property f y h

theorem lift_scalar (hf : Small f) (p : E →ₗ[ℝ] ℝ) :
    p (lift L f) = L (fun x => p (f x)) := by
  obtain ⟨S, _, hf⟩ := hf
  let g x : S := ⟨_, hf x⟩
  obtain ⟨y, hy⟩ := (bijective_dual_eval ℝ S).surjective (into L g)
  have h (q : E →ₗ[ℝ] ℝ) : q y = L (fun x => q (f x)) :=
    LinearMap.congr_fun hy (q ∘ₗ S.subtype)
  rw [lift_eq L h]
  exact h p

theorem lift_map (hf : Small f) (p : E →ₗ[ℝ] F) :
    lift L (fun x => p (f x)) = p (lift L f) :=
  lift_eq L fun q => lift_scalar L hf (q ∘ₗ p)

/-! ## Derivative and integral
The scalar extensions. -/

/-- Curve derivative. -/
def diff : (ℝ → E) →ₗ[ℝ] (ℝ → E) := LinearMap.pi fun x => lift (ex_d x).choose

/-- Curve integral. -/
def integrate (a b : ℝ) : (ℝ → E) →ₗ[ℝ] E := lift (ex_int a b).choose

variable {x a b : ℝ}

theorem diff_map (h : Small f) (p : E →ₗ[ℝ] F) (x : ℝ) :
    diff (fun y => p (f y)) x = p (diff f x) :=
  lift_map _ h p

theorem integrate_map (h : Small f) (p : E →ₗ[ℝ] F) :
    integrate a b (fun y => p (f y)) = p (integrate a b f) :=
  lift_map _ h p

lemma diff_eq_of_germ {g : ℝ → E} (h : f =ᶠ[𝓝 x] g) : diff f x = diff g x := by
  suffices diff (f-g) x = 0 by rwa [map_sub, Pi.sub_apply, sub_eq_zero] at this
  apply lift_eq
  intro p
  have hd : HasDerivAt (fun y => p ((f-g) y)) 0 x :=
    (hasDerivAt_const x 0).congr_of_eventuallyEq (h.mono fun y hy => by
      simp only [Pi.sub_apply, hy, sub_self, map_zero])
  rw [map_zero, (ex_d x).choose_spec _ hd.differentiableAt, hd.deriv]

lemma diff_germ {g : ℝ → E} (h : f =ᶠ[𝓝 x] g) : diff f =ᶠ[𝓝 x] diff g :=
  h.eventuallyEq_nhds.mono fun _ => diff_eq_of_germ

variable [FiniteDimensional ℝ E]

theorem diff_eq (hf : DifferentiableAt ℝ f x) :
    diff f x = deriv f x := by
  apply lift_eq
  intro p
  have h := p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
  exact (h.deriv.symm).trans ((ex_d x).choose_spec _ h.differentiableAt).symm

theorem integrate_eq (hf : ContinuousOn f (uIcc a b)) :
    integrate a b f = ∫ x in a..b, f x := by
  apply lift_eq
  intro p
  let m := p.toContinuousLinearMap
  have h : IntervalIntegrable (fun y => m (f y)) volume a b :=
    (m.continuous.comp_continuousOn hf).intervalIntegrable
  exact (m.intervalIntegral_comp_comm hf.intervalIntegrable).symm.trans
    ((ex_int a b).choose_spec _ h).symm

end Hamel
end

section

open Weyl MeasureTheory Set Filter Hamel
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances.Elementwise

variable {m n : Type} {f : ℝ → WOp m n} {d : ℕ}

/-- Global word size bound for curves. -/
@[expose] def Fits (d : ℕ) (f : ℝ → WOp m n) : Prop :=
  ∀ t, (f t).depth ≤ d

namespace Fits

variable {a b t : ℝ} {g : ℝ → WOp m n} (h : Fits d f)

theorem zero (d : ℕ) : Fits d (0 : ℝ → WOp m n) := by simp [Fits]

include h

theorem mono {e : ℕ} (he : d ≤ e) : Fits e f :=
  fun x => (h x).trans he

theorem add (k : Fits d g) : Fits d (f + g) :=
  fun x => WOp.depth_add_le (h x) (k x)

theorem sub (k : Fits d g) : Fits d (f - g) :=
  fun x => WOp.depth_sub_le (h x) (k x)

theorem neg : Fits d (-f) := by simpa [Fits] using h

theorem smul (c : ℝ → ℝ) : Fits d (fun t => c t • f t) :=
  fun t => (WOp.depth_smul ..).trans (h t)

variable [Fintype m] [Fintype n]

theorem small : Small f :=
  ⟨WOp.box m n d, inferInstance, fun x => WOp.mem_box.mpr (h x)⟩

private theorem of_lift (L : (ℝ → ℝ) →ₗ[ℝ] ℝ) : (lift L f).depth ≤ d := by
  refine WOp.depth_le.mpr (WOp.on_iff.mpr fun r hr => ?_)
  have he : (fun x => WOp.coeffₗ r (f x)) = 0 :=
    funext fun x => (WOp.depth_le.mp (h x)).eq_zero hr
  change WOp.coeffₗ r (lift L f) = 0
  rw [← lift_map L h.small, he, map_zero]

theorem depth_integrate : (integrate a b f).depth ≤ d := h.of_lift _

theorem diff_fits : Fits d (diff f) := fun _ => h.of_lift _

theorem coeff_integrate (hc : ContinuousOn f (uIcc a b)) (r : Mono) :
    (integrate a b f).coeff r = ∫ t in a..b, (f t).coeff r :=
  (integrate_map h.small (WOp.coeffₗ r)).symm.trans <|
    integrate_eq ((WOp.coeffL r).continuous.comp_continuousOn hc)

theorem integrate_zero (he : ∀ t ∈ uIcc a b, f t = 0) :
    integrate a b f = 0 := by
  have hc : ContinuousOn f (uIcc a b) := continuousOn_const.congr he
  refine WOp.ext fun r => ?_
  rw [WOp.coeff_zero, h.coeff_integrate hc]
  rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  exact fun t ht => by rw [he t ht, WOp.coeff_zero]

theorem diff_apply (hc : DifferentiableAt ℝ f t) : diff f t = deriv f t := by
  refine WOp.ext fun r => ?_
  have hd : HasDerivAt (fun x => WOp.coeffₗ r (f x)) _ t :=
    (WOp.coeffL (m := m) (n := n) r).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
  exact (diff_map h.small (WOp.coeffₗ r) t).symm.trans
    ((diff_eq hd.differentiableAt).trans hd.deriv)

theorem norm_integrate_le {C : ℝ} (hc : ContinuousOn f (uIcc a b))
    (hC : ∀ t ∈ uIcc a b, ‖f t‖ ≤ C) :
    ‖integrate a b f‖ ≤ C * |b - a| := by
  refine WOp.norm_le.mpr fun r => ?_
  rw [h.coeff_integrate hc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
    (WOp.norm_coeff_le ..).trans (hC t (uIoc_subset_uIcc ht))

theorem integrate_add {s : Set ℝ} (hs : s.OrdConnected) (hc : ContinuousOn f s)
    (ha : a ∈ s) (ht : t ∈ s) (hb : b ∈ s) :
    integrate a t f + integrate t b f = integrate a b f := by
  refine WOp.ext fun r => ?_
  rw [WOp.coeff_add, h.coeff_integrate (hc.mono <| hs.uIcc_subset ha ht),
    h.coeff_integrate (hc.mono <| hs.uIcc_subset ht hb),
    h.coeff_integrate (hc.mono <| hs.uIcc_subset ha hb)]
  have hcc := (WOp.coeffL r).continuous.comp_continuousOn hc
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hcc.mono <| hs.uIcc_subset ha ht).intervalIntegrable)
    ((hcc.mono <| hs.uIcc_subset ht hb).intervalIntegrable)

end Fits

section Transport

open scoped FastInstances.Normed

/-! We record a matrix version of Duhamel's formula used coefficientwise.
It's convenient not to differentiate under the integral sign; only
regularity in t of a single fundamental solution is needed. -/

variable [Fintype m] [Fintype n]

private theorem duhamel_aux
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [Mul B] [One B]
    (act : B → E → E) (bl : ∃ L : B →L[ℝ] E →L[ℝ] E, act = fun x y => L x y)
    (hm : ∀ x y z, act (x * y) z = act x (act y z)) (hi : ∀ z, act 1 z = z)
    {s : Set ℝ} (hs : s.OrdConnected) (ho : IsOpen s) {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s)
    {K : ℝ → ℝ → B} {A : B}
    (hc : ContinuousOn (K a) s)
    (hd : HasDerivAt (fun u => K u a) (A * K t a) t)
    (hK : ∀ u ∈ s, ∀ v ∈ s, K u a * K a v = K u v)
    (hid : K t t = 1)
    {Y X : ℝ → E}
    (hY : ContinuousOn Y s)
    (hX : ∀ u ∈ s, X u = ∫ v in a..u, act (K u v) (Y v)) :
    HasDerivAt X (act A (X t) + Y t) t := by
  obtain ⟨act, rfl⟩ := bl
  dsimp only at hm hi hX ⊢
  let P v := act (K a v) (Y v)
  let Q u := ∫ v in a..u, P v
  have hp : ContinuousOn P s := (act.continuous.comp_continuousOn hc).clm_apply hY
  have hp' (u) (hu : u ∈ s) : IntervalIntegrable P volume a u :=
    (hp.mono (hs.uIcc_subset ha hu)).intervalIntegrable
  have hx (u) (hu : u ∈ s) : X u = act (K u a) (Q u) := by
    rw [hX u hu]
    refine (intervalIntegral.integral_congr ?_).trans
      ((act (K u a)).intervalIntegral_comp_comm (hp' u hu))
    intro v hv
    dsimp only
    rw [← hK u hu v (hs.uIcc_subset ha hu hv)]
    exact hm ..
  have hq : HasDerivAt Q (P t) t :=
    intervalIntegral.integral_hasDerivAt_right (hp' t ht)
      (hp.stronglyMeasurableAtFilter ho t ht) (hp.continuousAt (ho.mem_nhds ht))
  rw [hx t ht, ← hm]
  have h' : HasDerivAt (fun u => act (K u a)) _ t :=
    act.hasFDerivAt.comp_hasDerivAt t hd
  have h := h'.clm_apply hq
  have he : act (K t a) (P t) = Y t := by
    unfold P
    rw [← hm, hK t ht t ht, hid, hi]
  rw [he] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds ht] with u hu using hx u hu

/-- Duhamel on an open interval. -/
theorem duhamel [DecidableEq m]
    {s : Set ℝ} (hs : s.OrdConnected) {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s) (ho : IsOpen s)
    {K : ℝ → ℝ → Matrix m m ℝ} {A : Matrix m m ℝ}
    (hc : ContinuousOn (K a) s)
    (hd : HasDerivAt (fun u => K u a) (A * K t a) t)
    (hK : ∀ u ∈ s, ∀ v ∈ s, K u a * K a v = K u v)
    (hid : K t t = 1)
    {Y X : ℝ → Matrix m n ℝ}
    (hY : ContinuousOn Y s)
    (hX : ∀ u ∈ s, X u = ∫ v in a..u, K u v * Y v) :
    HasDerivAt X (A * X t + Y t) t :=
  duhamel_aux (· * ·) ⟨matrixMulB, rfl⟩ Matrix.mul_assoc Matrix.one_mul
    hs ho ha ht hc hd hK hid hY hX

end Transport

/-! ## Second-order operators on word paths -/

abbrev Path (m n : Type) := ℝ → WOp m n

abbrev Op (m : Type) := Fin 3 → Path m m

-- Shortcuts for instance search with the linear maps on word paths.

namespace FastPath

variable (m n : Type)

@[reducible] scoped instance (priority := 2001) : AddCommMonoid (Path m n) := inferInstance
@[reducible] scoped instance (priority := 2001) : Module ℝ (Path m n) := inferInstance

end FastPath

open scoped FastPath

variable {r : Type}

/-- Scalar weight action. -/
def wt (c : ℝ → ℝ) : Path m n →ₗ[ℝ] Path m n where
  toFun x t := c t • x t
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' a _ := funext fun _ => smul_comm _ a _

theorem wt_eval (c) (x : Path m n) (t) : wt c x t = c t • x t := by rfl

def mulPath [Fintype r] : Path m r →ₗ[ℝ] Path r n →ₗ[ℝ] Path m n where
  toFun x := {
    toFun y t := x t * y t
    map_add' _ _ := funext fun _ => WOp.mul_add ..
    map_smul' _ _ := funext fun _ => WOp.mul_smul .. }
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => WOp.add_mul ..
  map_smul' _ _ := LinearMap.ext fun _ => funext fun _ => WOp.smul_mul ..

theorem mulPath_eval [Fintype r] (x : Path m r) (y : Path r n) (t) :
    mulPath x y t = x t * y t := by rfl

/-- Right multiplication by a constant word. -/
def post [Fintype r] (Z : WOp r n) : Path m r →ₗ[ℝ] Path m n :=
  mulPath.flip (fun _ => Z)

theorem post_eval [Fintype r] (x : Path m r) (Z : WOp r n) (t) :
    post Z x t = x t * Z := by rfl

section

variable [Fintype m] [Fintype n]

-- Here and on other basic operations below, we use opacity to
-- keep longer expressions inexpensive to kernel check.

/-- Differential action. -/
irreducible_def act : Op m →ₗ[ℝ] Path m n →ₗ[ℝ] Path m n :=
  let D : Path m n →ₗ[ℝ] Path m n := diff
  let L (j : Fin 3) : Op m →ₗ[ℝ] Path m n →ₗ[ℝ] Path m n := mulPath ∘ₗ LinearMap.proj j
  L 0 + (L 1).compl₂ D + (L 2).compl₂ (D ∘ₗ D)

theorem act_apply (I : Op m) (x : Path m n) :
    act I x = mulPath (I 0) x + mulPath (I 1) (diff x) + mulPath (I 2) (diff (diff x)) := by
  rw [act]; rfl

/-- Differential action commutator with a scalar. -/
irreducible_def brkt (c : ℝ → ℝ) : Op m →ₗ[ℝ] Path m n →ₗ[ℝ] Path m n :=
  act.compl₂ (wt c) - act.compr₂ (wt c)

theorem brkt_apply (c) (I : Op m) (x : Path m n) :
    brkt c I x = act I (wt c x) - wt c (act I x) := by
  rw [brkt]; rfl

end

lemma Fits.weight (h : Fits d f) (c) : Fits d (wt c f) := h.smul c

lemma Fits.mul [Fintype r] {x : Path m r} {y : Path r n} {e : ℕ}
    (hx : Fits d x) (hy : Fits e y) : Fits (d+e) (mulPath x y) :=
  fun t => (WOp.depth_mul_le ..).trans (Nat.add_le_add (hx t) (hy t))

lemma Fits.mul_left [Fintype r] {x : Path m r} {y : Path r n}
    (hy : Fits d y) (hx : Fits 0 x) : Fits d (mulPath x y) :=
  (hx.mul hy).mono (Nat.zero_add _).le

lemma Fits.of_C (x : ℝ → Matrix m n ℝ) : Fits 0 (fun t => WOp.C (x t)) :=
  fun _ => (WOp.depth_C _).le

lemma wt_post [Fintype n] (c) (x : Path m n) (Z : WOp n r) :
    wt c (post Z x) = post Z (wt c x) :=
  funext fun _ => (WOp.smul_mul ..).symm

section

variable [Fintype m] [Fintype n]

lemma Fits.action {I : Op m} {e : ℕ} (h : Fits d f) (hi : ∀ j, Fits e (I j)) :
    Fits (e+d) (act I f) := by
  rw [act_apply]
  exact (((hi _).mul h).add ((hi _).mul h.diff_fits)).add
    ((hi _).mul h.diff_fits.diff_fits)

lemma diff_post (h : Fits d f) (Z : WOp n n) :
    diff (post Z f) = post Z (diff f) :=
  funext (diff_map h.small (WOp.mulₗ.flip Z))

lemma integrate_post (h : Fits d f) (Z : WOp n n) (a b : ℝ) :
    integrate a b (post Z f) = integrate a b f * Z :=
  integrate_map h.small (WOp.mulₗ.flip Z)

lemma mulPath_post [Fintype r] (x : Path m r) (y : Path r n) (Z : WOp n n) :
    mulPath x (post Z y) = post Z (mulPath x y) :=
  funext fun _ => (WOp.mul_assoc ..).symm

lemma act_post (I : Op m) (h : Fits d f) (Z : WOp n n) :
    act I (post Z f) = post Z (act I f) := by
  rw [act_apply, act_apply, diff_post h, diff_post h.diff_fits]
  simp only [mulPath_post, map_add]

lemma brkt_post (c) (I : Op m) (h : Fits d f) (Z : WOp n n) :
    brkt c I (post Z f) = post Z (brkt c I f) := by
  rw [brkt_apply, brkt_apply, wt_post, act_post I h, act_post I (h.weight _), wt_post, map_sub]

end

section

variable [Fintype m] [Fintype n] {t : ℝ}

lemma act_congr (I : Op m) {g : Path m n} (h : f =ᶠ[𝓝 t] g) :
    act I f t = act I g t := by
  simp only [act_apply, Pi.add_apply, mulPath_eval, h.eq_of_nhds,
    diff_eq_of_germ h, diff_eq_of_germ (diff_germ h)]

lemma brkt_zero (I : Op m) (x : Path m n) {c : ℝ → ℝ}
    (h : ∀ᶠ u in 𝓝 t, c u = c t) :
    brkt c I x t = 0 := by
  have he : wt c x =ᶠ[𝓝 t] c t • x := h.mono fun u hu => by rw [wt_eval, hu]; rfl
  rw [brkt_apply, Pi.sub_apply, wt_eval, act_congr _ he, map_smul, Pi.smul_apply, sub_self]

end

/-! ## The join resolvent, raw linear algebra

Source path `x` represents the forcing **in the comoving representation**.
All coefficients act on the left. We're trying to solve, on an interval,

  `(G - act noise) u = x - H * o`

with support/decay and bounds; we obtain an obstruction word `o` and solution `u`.

Here `G = ∂ - A` is a leading transport part, and `H` a compensator bump.
First solve the leading problem with `act noise` ignored: use the integrated
slow projection as obstruction (cancel it by the bump), take retarded
solution with the leading propagator. Then do a finite Picard correction
on the right hand side.

Everything here apart from multiplication on the right acts on the output
slot, leaving the type `n` of the input index free. We include right action
lemmas needed for the receiving gauge calculation.
-/

/-- Data for the join resolvent, with `r` the index of the receiver (`Fin 2`
in our application) and `m` the full wave polarization index. -/
structure Desk (m r : Type) where
  start : ℝ
  stop : ℝ
  A : ℝ → Matrix m m ℝ
  K : ℝ → ℝ → Matrix m m ℝ
  proj : ℝ → Matrix r m ℝ
  inj : ℝ → Matrix m r ℝ
  noise : Op m

namespace Desk

variable (D : Desk m r)

@[expose] def lo := D.start - 2

@[expose] def band := Ioo (D.start - 4) (D.stop + 2)

@[expose] def step (t : ℝ) := Real.smoothTransition (t - D.start + 1)

@[expose] def bump := deriv D.step

@[expose] def lift : Path m r := fun t => WOp.C (D.inj t)

@[expose] def H := wt D.bump D.lift

section Shape

lemma H_fits : Fits 0 D.H := (Fits.of_C D.inj).weight _

lemma step_smooth : ContDiff ℝ ∞ D.step :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).add contDiff_const)

lemma bump_deriv (t) : HasDerivAt D.step (D.bump t) t :=
  (D.step_smooth.differentiable (by simp) t).hasDerivAt

lemma bump_cont : Continuous D.bump :=
  D.step_smooth.continuous_deriv (by simp)

lemma step_zero {t} (h : t ≤ D.start - 1) : D.step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

lemma step_one {t} (h : D.start ≤ t) : D.step t = 1 :=
  Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (sub_nonneg.mpr h))

lemma step_const {t} (ht : t ∉ Icc (D.start - 1) D.start) :
    ∀ᶠ u in 𝓝 t, D.step u = D.step t := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h|h
  · exact (gt_mem_nhds h).mono fun _ hu =>
      (D.step_zero hu.le).trans (D.step_zero h.le).symm
  · exact (lt_mem_nhds h).mono fun _ hu =>
      (D.step_one hu.le).trans (D.step_one h.le).symm

lemma bump_zero {t} (ht : t ∉ Icc (D.start - 1) D.start) : D.bump t = 0 :=
  ((hasDerivAt_const t (D.step t)).congr_of_eventuallyEq (D.step_const ht)).deriv

end Shape

/-! Definitions -/

section

variable [Fintype m] [Fintype r] [Fintype n]

/-- Transport part. -/
def G : Path m n →ₗ[ℝ] Path m n :=
  (diff : Path m n →ₗ[ℝ] Path m n) - mulPath (fun t => WOp.C (D.A t))

/-- Compensator. -/
def mark : WOp r n →ₗ[ℝ] Path m n :=
  mulPath D.H ∘ₗ LinearMap.const

/-- Integrated slow projection. -/
irreducible_def test : Path m n →ₗ[ℝ] WOp r n :=
  integrate D.lo D.stop ∘ₗ mulPath (fun t => WOp.C (D.proj t))

/-- Forcing with zero projection integral. -/
def center : Path m n →ₗ[ℝ] Path m n :=
  LinearMap.id - D.mark ∘ₗ D.test

/-- Retarded solution to the transport equation. -/
irreducible_def ret : Path m n →ₗ[ℝ] Path m n :=
  LinearMap.pi fun t => integrate D.lo t ∘ₗ mulPath (fun v => WOp.C (D.K t v))

/-- Retarded solution with centering (`G (R x) = center x`). -/
irreducible_def R : Path m n →ₗ[ℝ] Path m n :=
  D.ret ∘ₗ D.center

/-- Corrected forcing after Picard steps. -/
irreducible_def drive : ℕ → Path m n →ₗ[ℝ] Path m n :=
  Nat.rec LinearMap.id (fun _ f => LinearMap.id + act D.noise ∘ₗ D.R ∘ₗ f)

irreducible_def solve (j : ℕ) : Path m n →ₗ[ℝ] Path m n :=
  D.R ∘ₗ D.drive j

irreducible_def obs (j : ℕ) : Path m n →ₗ[ℝ] WOp r n :=
  D.test ∘ₗ D.drive j

end

lemma mark_eval [Fintype r] (Z : WOp r n) (t) : D.mark Z t = D.H t * Z := by rfl

lemma mark_one [Fintype m] [Fintype r] [DecidableEq r] : D.mark (1 : WOp r r) = D.H :=
  funext fun _ => WOp.mul_one _

lemma mark_fits [Fintype r] {Z : WOp r n} (h : Z.depth ≤ d) : Fits d (D.mark Z) :=
  Fits.mul_left (fun _ => h) D.H_fits

variable [Fintype m] [Fintype n]

lemma G_eval (x : Path m n) (t) :
    D.G x t = diff x t - WOp.C (D.A t) * x t := by rfl

lemma ret_eval (x : Path m n) (t) :
    D.ret x t = integrate D.lo t (fun v => WOp.C (D.K t v) * x v) := by
  rw [ret]; rfl

lemma ret_fits (h : Fits d f) : Fits d (D.ret f) := by
  intro t; rw [ret_eval]
  exact (h.mul_left (Fits.of_C (D.K t))).depth_integrate

variable [Fintype r]

lemma test_apply (x : Path m n) :
    D.test x = integrate D.lo D.stop (fun t => WOp.C (D.proj t) * x t) := by
  rw [test]; rfl

lemma center_apply (x : Path m n) : D.center x = x - D.mark (D.test x) := by rfl

lemma R_apply (x : Path m n) : D.R x = D.ret (D.center x) := by
  rw [R]; rfl

lemma drive_zero (x : Path m n) : D.drive 0 x = x := by rw [drive]; rfl

lemma drive_succ (j) (x : Path m n) :
    D.drive (j+1) x = x + act D.noise (D.R (D.drive j x)) := by rw [drive, drive]; rfl

lemma solve_apply (j) (x : Path m n) :
    D.solve j x = D.R (D.drive j x) := by
  rw [solve]; rfl

lemma obs_apply (j) (x : Path m n) :
    D.obs j x = D.test (D.drive j x) := by
  rw [obs]; rfl

lemma test_depth (h : Fits d f) : (D.test f).depth ≤ d := by
  rw [test_apply]
  exact (h.mul_left (Fits.of_C D.proj)).depth_integrate

lemma center_fits (h : Fits d f) : Fits d (D.center f) :=
  h.sub (D.mark_fits (D.test_depth h))

lemma R_fits (h : Fits d f) : Fits d (D.R f) := by
  rw [R_apply]
  exact D.ret_fits (D.center_fits h)

/-! Right covariance -/

lemma test_post (h : Fits d f) (Z : WOp n n) :
    D.test (post Z f) = D.test f * Z := by
  rw [test_apply, test_apply]
  let P : Path r m := fun t => WOp.C (D.proj t)
  change integrate _ _ (mulPath P (post Z f)) = _
  rw [mulPath_post, integrate_post (h.mul_left (Fits.of_C _))]
  rfl

lemma mark_right (Y : WOp r n) (Z : WOp n n) :
    D.mark (Y * Z) = post Z (D.mark Y) :=
  funext fun _ => (WOp.mul_assoc ..).symm

lemma R_post (h : Fits d f) (Z : WOp n n) :
    D.R (post Z f) = post Z (D.R f) := by
  have he : D.center (post Z f) = post Z (D.center f) := by
    rw [center_apply, center_apply, test_post _ h, mark_right, map_sub]
  rw [R_apply, R_apply, he]
  funext t
  rw [ret_eval, post_eval, ret_eval]
  let k : Path m m := fun s => WOp.C (D.K t s)
  change integrate _ _ (mulPath k _) = _
  rw [mulPath_post, integrate_post ((D.center_fits h).mul_left (Fits.of_C _))]
  rfl

lemma obs_post {e : ℕ} (hi : ∀ k, Fits e (D.noise k)) (j) (h : Fits d f) (Z : WOp n n) :
    D.obs j (post Z f) = D.obs j f * Z := by
  have hh : (∃ d, Fits d (D.drive j f)) ∧ D.drive j (post Z f) = post Z (D.drive j f) := by
    induction j with
    | zero => rw [drive_zero, drive_zero]; exact ⟨⟨_, h⟩, rfl⟩
    | succ j ih =>
      obtain ⟨⟨b, hb⟩, eq⟩ := ih
      rw [drive_succ, drive_succ, eq]
      constructor
      · exact ⟨_, (h.mono (le_max_left ..)).add
          (((D.R_fits hb).action hi).mono (le_max_right ..))⟩
      · rw [D.R_post hb, act_post _ (D.R_fits hb), map_add]
  obtain ⟨⟨_, hb⟩, eq⟩ := hh
  rw [obs_apply, obs_apply, eq, D.test_post hb]

end Desk

section

variable [Fintype m] [Fintype n] [Fintype r]

omit [Fintype n] [Fintype r] in
lemma Fits.left_C (h : Fits d f) (M : ℝ → Matrix r m ℝ) :
    Fits d (fun t => WOp.C (M t) * f t) := h.mul_left (Fits.of_C _)

lemma Fits.continuousOn_left (h : Fits d f)
    {M : ℝ → Matrix r m ℝ} {I : Set ℝ} (hm : ContinuousOn M I) (hf : ContinuousOn f I) :
    ContinuousOn (fun t => WOp.C (M t) * f t) I := by
  have hc : ContinuousOn (fun t => WOp.C (M t)) I :=
    (WOp.singleL 0).continuous.comp_continuousOn hm
  refine (((WOp.boxMul 0 d).continuous.comp_continuousOn hc).clm_apply hf).congr ?_
  exact fun t _ => (WOp.boxMul_eq (Fits.of_C M t) (h t)).symm

end

namespace Desk

variable (D : Desk m r)

/-- Leading transport identities. -/
structure Ready [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r] : Prop where
  sep : D.start + 1 ≤ D.stop
  left (t) : D.proj t * D.inj t = 1
  id (t) : D.K t t = 1
  comp (t u v) : D.K t u * D.K u v = D.K t v
  ode (t u) : HasDerivAt (fun v => D.K v u) (D.A t * D.K t u) t
  continuous (t) : Continuous (D.K t)

lemma open_band : IsOpen D.band := isOpen_Ioo

lemma interval : D.band.OrdConnected := ordConnected_Ioo

variable [Fintype m] [Fintype r]

@[expose] def fast (t u : ℝ) := D.K t u - D.inj t * D.proj u

variable [Fintype n] [DecidableEq m] [DecidableEq r]

namespace Ready

variable {D} (g : D.Ready) {t : ℝ}

include g

lemma lo_mem : D.lo ∈ D.band :=
  ⟨sub_lt_sub_left (by norm_num) _, by unfold lo; linarith only [g.sep]⟩

lemma stop_mem : D.stop ∈ D.band :=
  ⟨by linarith only [g.sep], lt_add_of_pos_right _ (by norm_num)⟩

lemma ret_ode (h : Fits d f) (hc : ContinuousOn f D.band) (ht : t ∈ D.band) :
    HasDerivAt (D.ret f) (WOp.C (D.A t) * D.ret f t + f t) t := by
  refine WOp.hasDerivAt_of_coeff (Eventually.of_forall (D.ret_fits h)) (fun r => ?_)
  rw [WOp.coeff_add, WOp.coeff_C_mul]
  refine duhamel D.interval g.lo_mem ht D.open_band (g.continuous _).continuousOn
    (g.ode ..) (fun _ _ _ _ => g.comp ..) (g.id _)
    ((WOp.coeffL r).continuous.comp_continuousOn hc) (fun u hu => ?_)
  rw [ret_eval, (h.left_C _).coeff_integrate
    ((h.continuousOn_left (g.continuous _).continuousOn hc).mono
      (D.interval.uIcc_subset g.lo_mem hu))]
  simp only [WOp.coeff_C_mul]
  rfl

lemma transport (h : Fits d f) (hc : ContinuousOn f D.band) (ht : t ∈ D.band) :
    D.G (D.ret f) t = f t := by
  have he := g.ret_ode h hc ht
  rw [G_eval, (D.ret_fits h).diff_apply he.differentiableAt, he.deriv,
    add_sub_cancel_left]

lemma test_mark (Z : WOp r n) : D.test (D.mark Z) = Z := by
  have hb : integrate D.lo D.stop D.bump = 1 := by
    rw [integrate_eq D.bump_cont.continuousOn,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => D.bump_deriv t)
        (D.bump_cont.intervalIntegrable ..),
      step_one _ (by linarith only [g.sep]), step_zero _ (by unfold lo; linarith), sub_zero]
  let L := LinearMap.toSpanSingleton ℝ _ Z
  have he : (fun t => WOp.C (D.proj t) * D.mark Z t) = fun t => L (D.bump t) := by
    funext t
    rw [mark_eval, ← WOp.mul_assoc, H, wt_eval, lift, WOp.mul_smul,
      ← WOp.C_mul, g.left, WOp.C_one, WOp.smul_mul, WOp.one_mul]
    rfl
  have hs : Hamel.Small D.bump := ⟨⊤, inferInstance, fun _ => Submodule.mem_top⟩
  rw [test_apply, he, integrate_map hs, hb]
  exact one_smul ℝ _

lemma test_center (x : Path m n) : D.test (D.center x) = 0 := by
  rw [center_apply, map_sub, g.test_mark, sub_self]

/-- Split a centered retarded solution into its fast and back-integrated slow pieces. -/
lemma split_ret (h : Fits d f) (hc : ContinuousOn f D.band)
    (hp : ContinuousOn D.proj D.band)
    (ht : t ∈ D.band) (h0 : D.test f = 0) :
    D.ret f t = integrate D.lo t (fun u => WOp.C (D.fast t u) * f u)
      - D.lift t * integrate t D.stop (fun u => WOp.C (D.proj u) * f u) := by
  rw [test_apply] at h0
  let p u := WOp.C (D.proj u) * f u
  let L := WOp.mulₗ (D.lift t) (n := n)
  have e : integrate D.lo t p + integrate t D.stop p = 0 :=
    ((h.left_C _).integrate_add D.interval (h.continuousOn_left hp hc)
      g.lo_mem ht g.stop_mem).trans h0
  have he : (fun u => WOp.C (D.fast t u) * f u) =
      (fun u => WOp.C (D.K t u) * f u) - fun u => L (p u) := by
    funext u
    rw [fast, map_sub, WOp.sub_mul, WOp.C_mul, WOp.mul_assoc]
    rfl
  have hs : Hamel.Small p := (h.left_C _).small
  rw [ret_eval, he, map_sub, integrate_map hs]
  change _ = _ - L (integrate t D.stop p)
  rw [sub_sub, ← map_add, e, map_zero, sub_zero]

end Ready
end Desk

/-! ## Equations and correction formulas -/

lemma Fits.diff_deriv [Fintype m] [Fintype n] (h : Fits d f)
    {t : ℝ} (hc : ContDiffAt ℝ 1 f t) :
    diff f =ᶠ[𝓝 t] deriv f := by
  filter_upwards [hc.eventually (by decide)] with u hu
  exact h.diff_apply (hu.differentiableAt one_ne_zero)

lemma act_eq [Fintype m] [Fintype n] (I : Op m) (h : Fits d f)
    {t : ℝ} (hc : ContDiffAt ℝ 2 f t) :
    act I f t = ∑ j, I j t * iteratedDeriv j.val f t := by
  have he := h.diff_deriv (hc.of_le (by decide))
  have hd : ContDiffAt ℝ 1 (diff f) t :=
    (hc.derivWithin (by decide)).congr_of_eventuallyEq he
  rw [Fin.sum_univ_three]
  change _ = _ * iteratedDeriv 0 f t + _ * iteratedDeriv 1 f t + _ * iteratedDeriv 2 f t
  rw [iteratedDeriv_zero, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  simp only [act_apply, Pi.add_apply, mulPath_eval,
    (h.diff_fits.diff_deriv hd).eq_of_nhds, he.eq_of_nhds, he.deriv_eq]

namespace Desk

variable (D : Desk m r)

/-- A trim to enforce literal endpoint zeros. -/
@[expose] def mask (t : ℝ) :=
  Real.smoothTransition (t - D.lo) * Real.smoothTransition (D.stop - t)

lemma mask_one {t} (ht : t ∈ Icc (D.start-1) (D.stop-1)) : D.mask t = 1 := by
  rw [mask, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · linarith only [ht.2]
  · unfold lo; linarith only [ht.1]

lemma mask_zero {t} (ht : t ∉ Icc D.lo D.stop) : D.mask t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with h|h
  · rw [mask, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le), zero_mul]
  · rw [mask, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le), mul_zero]

/-- Receive-side commutator for the nominal operator; defined using
the explicit leading transport commutator, for convenience. -/
@[expose] def ask [Fintype m] [Fintype n] : Path m n →ₗ[ℝ] Path m n :=
  wt D.bump - brkt D.step D.noise

lemma ask_apply [Fintype m] [Fintype n] (x : Path m n) :
    D.ask x = wt D.bump x - brkt D.step D.noise x := rfl

lemma ask_post [Fintype m] [Fintype n] (h : Fits d f) (Z : WOp n n) :
    D.ask (post Z f) = post Z (D.ask f) := by
  rw [ask_apply, ask_apply, wt_post, brkt_post _ _ h, map_sub]

@[expose] def principal [Fintype m] [DecidableEq m] : Op m :=
  fun j t => if j = 0 then -WOp.C (D.A t) else if j = 1 then 1 else 0

@[expose] def wave [Fintype m] [DecidableEq m] (B : Op m) : Op m :=
  D.principal - D.noise + B

variable [Fintype m] [Fintype n]

section

variable [DecidableEq m] {t : ℝ}

lemma act_principal (x : Path m n) : act D.principal x = D.G x := by
  funext t
  simp [act_apply, mulPath_eval, principal, G_eval, sub_eq_add_neg, add_comm]

lemma act_wave (B : Op m) (x : Path m n) :
    act (D.wave B) x = D.G x - act D.noise x + act B x := by
  rw [wave, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, act_principal]

lemma brkt_principal (h : Fits d f) (hc : DifferentiableAt ℝ f t) :
    brkt D.step D.principal f t = wt D.bump f t := by
  have hd : HasDerivAt (wt D.step f) (D.step t • deriv f t + D.bump t • f t) t :=
    (D.bump_deriv t).smul hc.hasDerivAt
  rw [brkt_apply, act_principal, act_principal, Pi.sub_apply, G_eval, wt_eval, wt_eval,
    (h.weight _).diff_apply hd.differentiableAt, hd.deriv, wt_eval, G_eval, h.diff_apply hc,
    WOp.mul_smul, smul_sub]
  abel

lemma brkt_wave (B : Op m) (h : Fits d f) (hc : DifferentiableAt ℝ f t) :
    brkt D.step (D.wave B) f t = (D.ask f + brkt D.step B f) t := by
  rw [wave, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    Pi.add_apply, Pi.sub_apply, brkt_principal _ h hc]
  rfl

end

variable [Fintype r]

/-- Picard gap; also the remaining equation defect up to sign. -/
@[expose] def gap (j : ℕ) (x : Path m n) : Path m n :=
  D.drive (j+1) x - D.drive j x

lemma gap_zero (x : Path m n) : D.gap 0 x = act D.noise (D.R x) := by
  rw [gap, drive_succ, drive_zero, add_sub_cancel_left]

lemma gap_succ (j) (x : Path m n) : D.gap (j+1) x = act D.noise (D.R (D.gap j x)) := by
  rw [gap, gap, drive_succ, drive_succ, add_sub_add_left_eq_sub, map_sub, map_sub]

/-- Identity on a solve, assuming the leading transport equation
holds at that time. -/
lemma balance [DecidableEq m] (j) (x : Path m n) {t : ℝ}
    (ht : D.G (D.solve j x) t = D.center (D.drive j x) t) (B : Op m) :
    act (D.wave B) (D.solve j x) t =
      (x - D.mark (D.obs j x) - D.gap j x + act B (D.solve j x)) t := by
  rw [act_wave, Pi.add_apply, Pi.sub_apply, ht, center_apply,
    solve_apply, obs_apply, gap, drive_succ]
  simp only [Pi.sub_apply, Pi.add_apply]
  abel

/-! ## The first-order correction

Here `x` is the nominal source, `y` its first variation, `B` the indicial
operator variation. We must also vary the operator on the repair of `x`.
The data to record in the table are

* `obs j x` nominal;
* `obs j (adjust j x y B)` variation.

The actual join combines both solutions, trimmed.

Below in `patch_balance` the right-hand terms are respectively:
a tail cut, a quadratic error,
and a deep Picard error.
-/

/-- Adjustment of the first-order source. -/
@[expose] def adjust (j : ℕ) (x y : Path m n) (B : Op m) : Path m n :=
  y - act B (D.solve j x)

/-- The first-order recorded entry for a linear family. -/
irreducible_def entry (j : ℕ) (x : Path m n) {E : Type} [AddCommGroup E] [Module ℝ E]
    (y : E →ₗ[ℝ] Path m n) (B : E →ₗ[ℝ] Op m) :
    E →ₗ[ℝ] WOp r n :=
  D.obs j ∘ₗ (y - (act.flip (D.solve j x)) ∘ₗ B)

lemma entry_apply (j) (x : Path m n) {E : Type} [AddCommGroup E] [Module ℝ E]
    (y : E →ₗ[ℝ] Path m n) (B : E →ₗ[ℝ] Op m) (e : E) :
    D.entry j x y B e = D.obs j (D.adjust j x (y e) (B e)) := by
  rw [entry]; rfl

@[expose] def patch (j : ℕ) (x y : Path m n) (B : Op m) : Path m n :=
  wt D.mask (D.solve j (x + D.adjust j x y B))

lemma patch_zero (j) (x y : Path m n) (B : Op m) {t} (ht : t ∉ Icc D.lo D.stop) :
    D.patch j x y B t = 0 := by
  rw [patch, wt_eval, mask_zero _ ht, zero_smul]

lemma patch_balance [DecidableEq m] (j) (x y : Path m n) (B : Op m) (t) :
    let z := D.adjust j x y B
    let u := D.solve j (x + z)
    D.G u t = D.center (D.drive j (x + z)) t →
      act (D.wave B) (D.patch j x y B) t -
        (x t + y t - D.H t * (D.obs j x + D.obs j z)) =
        act (D.wave B) (wt D.mask u - u) t +
          act B (D.solve j z) t -
          D.gap j (x + z) t := by
  intro z u ht
  rw [map_sub, Pi.sub_apply, D.balance _ _ ht, map_add (D.obs j), map_add (D.solve j),
    map_add (act B), patch]
  simp only [Pi.add_apply, Pi.sub_apply, mark_eval]
  have he : z t = y t - act B (D.solve j x) t := rfl
  rw [he]
  abel

end Desk

namespace Desk

variable [Fintype m] [Fintype n] (D : Desk m r)

/-- The receiving commutator source, first variation.
Its nominal counterpart is `ask`. -/
irreducible_def inquire (x : Path m n) {E : Type} [AddCommGroup E] [Module ℝ E]
    (l : E →ₗ[ℝ] Path m n) (B : E →ₗ[ℝ] Op m) :
    E →ₗ[ℝ] Path m n :=
  D.ask ∘ₗ l + (brkt D.step).flip x ∘ₗ B

lemma inquire_apply (x : Path m n) {E : Type} [AddCommGroup E] [Module ℝ E]
    (l : E →ₗ[ℝ] Path m n) (B : E →ₗ[ℝ] Op m) (e : E) :
    D.inquire x l B e = D.ask (l e) + brkt D.step (B e) x := by
  rw [inquire]; rfl

/-- Quadratic error relative to the literal commutator. -/
lemma receive_source [DecidableEq m] (x l : Path m n) (B : Op m) {t}
    (h : Fits d (x+l)) (hc : DifferentiableAt ℝ (x+l) t) :
    brkt D.step (D.wave B) (x+l) t =
      ((D.ask x + (D.ask l + brkt D.step B x)) + brkt D.step B l) t := by
  rw [D.brkt_wave B h hc, map_add, map_add]
  simp only [add_assoc]

end Desk

end

/-!
## Join estimates (Cl3)

An anchored join ends very late in the desk's time coordinate. The retarded
solver is used **with** an obstruction test. When that test is cleared, the
retarded answer tails off exponentially: its fast part by hyperbolicity,
its slow part by writing the integral backwards. (We don't need this
argument on a whole half-axis.)

Here we track this decay and run finite iterations with control of many
derivatives. The iteration handles identified noise terms — those present
in the nominal operator, not yet artifacts of a low field variation. That
variation will be handled in one additional correction, so we can report
the final test in linear form.

The interface `Good` abstracts ingredients from the bridge developments;
in particular, the finite-dimensional evolution and its slow tapes. Most
estimates are at the convenient coarse jet scale ρ up through a convenient
very large bound, with the same coarse depth control throughout.

Level conventions here: the smoothness means bounds at every level-1205
standard order. Thus we needn't track order losses — even in the correction
iteration (`rounds` is standard there). 1205 is well below available jet
orders. Depths will in general be larger still; we use closure properties
of being standard at 1255 to control them, rather than counting.
-/

@[expose] section

open scoped FilterAll RealArith Ultra.LocalTactic Ultra.ShowStd Ultra.UPar

open Ultra Param Weyl Set Filter Hamel
open scoped FastPath FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Matrix.Norms.Elementwise Topology ContDiff

variable {s p m n r : Type} {k j : Hy ℕ} {a b t u : Hy ℝ}

/-- Global depth bound on the path, standard at the depth level. -/
def Slim (f : Hy (Path m n)) : Prop :=
  ∃ d : Hy ℕ, Std 1255 d ∧ Ev (Fits d f)

namespace Slim
variable {x y : Hy (Path m n)}

lemma depth (h : Slim x) (t : Hy ℝ) : Std 1255 (x t).depth := by
  obtain ⟨_, hd, v⟩ := h
  exact hd.of_le (v.mono fun h => h t)

lemma shallow (h : Slim x) : Shallow x t := by
  obtain ⟨_, hd, v⟩ := h
  exact ⟨_, hd.mono (by decide), v.mono fun w => .of_forall w⟩

lemma congr (h : Slim x) (e : Ev (x = y)) : Slim y := by
  obtain ⟨_, hd, v⟩ := h
  exact ⟨_, hd, (v.and e).mono fun w => (congrArg (Fits _) w.2).mp w.1⟩

lemma add (h : Slim x) (g : Slim y) : Slim (x+y) := by
  obtain ⟨_, hd, v⟩ := h
  obtain ⟨_, he, u⟩ := g
  exact ⟨_, hd.map₂ he max, (v.and u).mono fun w =>
    (w.1.mono (le_max_left ..)).add (w.2.mono (le_max_right ..))⟩

lemma neg (h : Slim x) : Slim (-x) := by
  obtain ⟨_, hd, v⟩ := h
  exact ⟨_, hd, v.mono Fits.neg⟩

lemma mul [Fintype n] {z : Hy (Path n r)} (h : Slim x) (g : Slim z) :
    Slim (mulPath x z) := by
  obtain ⟨_, hd, v⟩ := h
  obtain ⟨_, he, u⟩ := g
  exact ⟨_, hd.map₂ he (·+·), (v.and u).mono fun w => w.1.mul w.2⟩
end Slim

variable [Scale]

/-- Extra price corresponding to exponential decay on the band. -/
def lag : Hy (Desk s p → ℝ → ℝ) :=
  fun D t => (t - D.start + 4) / L

/-- The one flag: true for the fast estimate, false for ordinary costs. -/
def price (q : Bool) : Hy (Desk s p → ℝ → ℝ → ℝ) :=
  fun D t a => if q then a + lag D t else a

/-- Uniform jet estimates on the band. In fast mode we require zero below
the activation time even off the band; in either mode the depth control is
also global. -/
@[mk_iff] structure Track (D : Hy (Desk s p)) (q : Bool) (a : Hy ℝ)
    [Fintype m] [Fintype n] (x : Hy (Path m n)) : Prop where
  slim : Slim x
  zero (hq : q = true) : Ev (∀ t, t < D.start - 1 → x t = 0)
  jet {t : Hy ℝ} {k : Hy ℕ} : Ev (t ∈ D.band) → Std 1205 k → Jet k ρ (price q D t a) x t

variable [Fintype m] [Fintype n]

@[local_rule]
lemma local_Track (D : Hy (Desk s p)) (q : Bool) :
    Local 1205 (fun v : Hy (ℝ × Path m n) =>
      Track D q v.1 v.2) := by
  simp only [track_iff]
  show_local <;> decide

section
variable {D : Hy (Desk s p)} {q : Bool} {x y : Hy (Path m n)}

namespace Track

lemma of_eq (h : Track D q a x) (e : Ev (y = x)) : Track D q a y where
  slim := h.slim.congr (e.mono Eq.symm)
  zero u := filter_all _ => fun t ht => (congrFun ¡e t).trans ((¡(h.zero u)) t ht)
  jet v hk := (h.jet v hk).congr (e.mono fun w => .of_forall (congrFun w))

variable [Fact Scale.Ok]

lemma mono (h : Track D q a x) (e : Ev (b ≤ a)) : Track D q b x := by
  refine ⟨h.slim, h.zero, fun v hk => (h.jet v hk).mono_cost ?_⟩
  cases q
  · exact e
  · exact e.mono fun h => add_le_add_left h _

lemma slow (h : Track D q a x) : Track D false a x := by
  cases q
  · exact h
  refine ⟨h.slim, by simp, fun v hk => (h.jet v hk).mono_cost ?_⟩
  exact filter_all _ => le_add_of_nonneg_right (div_nonneg
    (by rarith [(¡v).1]) (¡(scaleOk.L_pos)).le)

lemma val (h : Track D q a x) (ht : Ev (t ∈ D.band)) : Cost a (x t) :=
  (h.slow.jet ht (.const 0)).val

lemma add (h : Track D q a x) (g : Track D q a y) : Track D q a (x+y) where
  slim := h.slim.add g.slim
  zero u := filter_all _ => fun t v => by
    rw [Pi.add_apply, (¡(h.zero u)) t v, (¡(g.zero u)) t v, add_zero]
  jet v hk := (h.jet v hk).add (g.jet v hk)

lemma neg (h : Track D q a x) : Track D q a (-x) where
  slim := h.slim.neg
  zero u := filter_all _ => fun t v => by
    rw [Pi.neg_apply, (¡(h.zero u)) t v, neg_zero]
  jet v hk := (h.jet v hk).neg

lemma sub (h : Track D q a x) (g : Track D q a y) : Track D q a (x-y) :=
  (h.add g.neg).of_eq (.of_forall (sub_eq_add_neg ..))

lemma const {Z : Hy (WOp m n)} (hZ : Cost a Z)
    (hd : Std 1255 Z.depth) : Track D false a (fun _ => Z) :=
  ⟨⟨_, hd, .of_forall (fun _ => le_rfl)⟩, by simp, fun _ _ => Jet.const hZ⟩

lemma mul [Fintype r] {z : Hy (Path n r)} (h : Track D false a x)
    (g : Track D q b z) : Track D q (a+b) (mulPath x z) where
  slim := h.slim.mul g.slim
  zero u := filter_all _ => fun t v => by
    rw [mulPath_eval, (¡(g.zero u)) t v, WOp.mul_zero]
  jet v hk := by
    have w := (h.jet v hk).word_mul (g.jet v hk) (hk.mono (by decide)) h.slim.shallow g.slim.shallow
    refine (w.congr_cost ?_).congr ?_
    · cases q
      · exact .of_forall rfl
      · exact .of_forall (add_assoc ..).symm
    · exact .of_forall (.of_forall (mulPath_eval _ _))

lemma weight {c : Hy (ℝ → ℝ)} (h : Track D q a x)
    (hc : ∀ {t : Hy ℝ} {k : Hy ℕ}, Std YY k → Jet k ρ 0 c t) : Track D q a (wt c x) where
  slim := by
    obtain ⟨_, hd, v⟩ := h.slim
    exact ⟨_, hd, v.mono fun w => w.weight _⟩
  zero u := filter_all _ => fun t v => by
    rw [wt_eval, (¡(h.zero u)) t v, smul_zero]
  jet v hk := ((hc (hk.mono (by decide))).smul (h.jet v hk) (hk.mono (by decide))
    |>.congr_cost (.of_forall (zero_add _))).congr
    (.of_forall (.of_forall (wt_eval _ _)))

end Track

/-! ### Derivative and cutoff rules -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : Hy (ℝ → E)} {c : Hy ℝ}

lemma jet_deriv (h : Jet (k+1) c a f t) :
    Jet k c (a-c) (deriv f) t := by
  refine ⟨filter_all _ => (¡h.cd).derivWithin (by simp), fun j e => ?_⟩
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ',
    Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub_swap] using
    h.iter (e.mono Nat.succ_le_succ)

lemma jet_step (he : Ev (∀ᶠ u in 𝓝 t, HasDerivAt f (g u) u))
    (hf : Jet k c a f t) (hg : Jet k c (a-c) g t) : Jet (k+1) c a f t := by
  refine ⟨?_, fun j e => ?_⟩
  · exact filter_all _ => by
      rw [Nat.cast_add, Nat.cast_one]
      refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨_, ¡he, fun u h => h.hasFDerivAt⟩, ?_⟩
      exact ContDiffAt.smulRight (f := fun _ => ContinuousLinearMap.id ℝ ℝ)
        contDiffAt_const (¡hg.cd)
  · rcases ev_or.mp (e.mono Nat.le_succ_iff.mp) with low|eq
    · exact hf.iter low
    have h : Jet k c (a-c) (deriv f) t :=
      hg.congr (he.mono fun h => h.mono fun _ h => h.deriv)
    refine Budget.Bound.trans (.of_ev_eq ?_) ((h.iter (.of_forall le_rfl)).trans (.of_ev_eq ?_))
    · exact filter_all _ => by
        simp only [¡eq, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ']
    · exact filter_all _ => by
        rw [¡eq, Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub_swap]

end

omit [Scale] in
lemma rho_nonneg : Ev (0 ≤ ρ) := by upar

variable [Fact Scale.Ok]

private lemma jet_transition (hk : Std YY k) :
    Jet k 0 0 Real.smoothTransition t := by
  rcases ev_or.mp (.of_forall (lt_or_ge t 0)) with low|h
  · exact Jet.zero.congr (filter_all _ =>
      (gt_mem_nhds ¡low).mono fun _ h => Real.smoothTransition.zero_of_nonpos h.le)
  rcases ev_or.mp (.of_forall (lt_or_ge 1 t)) with high|g
  · refine (Jet.const (c := 1) ?_).congr (filter_all _ =>
      (lt_mem_nhds ¡high).mono fun _ h => Real.smoothTransition.one_of_one_le h.le)
    exact .of_ev_eq (.of_forall (by simp))
  have w : Ev (t ∈ Icc 0 1) := h.and g
  exact (Warm.of_compact (.const _) (.of_forall fun [_] => isCompact_Icc) w).jet (.const _) hk
    (.of_forall fun _ _ => Real.smoothTransition.contDiff.contDiffAt)

lemma jet_step_zero (hk : Std YY k) : Jet k 0 0 D.step t :=
  (jet_transition hk).comp_centered
    (Jet.id_sub.congr (.of_forall (.of_forall fun _ => by rarith))) hk

lemma jet_step_fn (hk : Std YY k) : Jet k ρ 0 D.step t :=
  (jet_step_zero hk).mono_p rho_nonneg

lemma jet_bump (hk : Std YY k) : Jet k ρ 0 D.bump t :=
  (jet_deriv (jet_step_zero (hk.map (·+1)))).mono rho_nonneg (.of_forall (by simp))

lemma jet_mask (hk : Std YY k) : Jet k ρ 0 D.mask t := by
  refine (Jet.mul ?_ ?_ hk).mono rho_nonneg (.of_forall (zero_add _).ge)
  · exact (jet_transition hk).comp_centered
      (Jet.id_sub.congr (.of_forall (.of_forall fun _ => by rarith))) hk
  · exact (jet_transition hk).comp_centered
      (Jet.id_sub.neg.congr (.of_forall (.of_forall fun _ => by rarith))) hk

lemma hh_exp : Ev (∀ c : ℝ, hh ^ c = Real.exp (-L * c)) :=
  filter_all _ => fun _ => by rw [Real.rpow_def_of_pos ¡scaleOk.pos, L, Real.log_inv, neg_neg]

lemma hh_shift {c : Hy ℝ} (hc : Std YY c) (e : Ev ((b-a) * L ≤ c)) :
    hh ^ a ≲[sub] hh ^ b := by
  have h := sub.bound_one.mpr (sub_powers.std_ok (hc.map Real.exp))
  refine Budget.Bound.trans (.of_le ((scaleOk.rpow_pos a).mono le_of_lt) ?_)
    (h.mul_left (.refl _))
  exact filter_all _ => by
    rw [(¡hh_exp) a, (¡hh_exp) b, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by rarith [¡e])

lemma lag_spec (D : Hy (Desk s p)) (t : Hy ℝ) :
    Ev (lag D t * L = t-D.start+4) :=
  scaleOk.L_pos.mono fun h => div_mul_cancel₀ _ h.ne'

lemma Track.quick {c : Hy ℝ} (h : Track D false a x)
    (hc : Std YY c) (e : Ev (∀ t, t ∉ Icc (D.start-1) (D.start+c) → x t = 0)) :
    Track D true a x where
  slim := h.slim
  zero _ := e.mono fun w _ v => w _ (fun z => v.not_ge z.1)
  jet {t k} v hk := by
    rcases ev_or.mp (.of_forall (lt_or_ge (D.start+c) t)) with hi|lo
    · exact Jet.zero.congr (filter_all _ =>
        (lt_mem_nhds ¡hi).mono fun _ h => (¡e) _ (fun z => h.not_ge z.2))
    · change Jet k ρ (a + lag D t) x t
      have hv : Jet k ρ a x t := h.jet v hk
      refine ⟨hv.cd, fun j w => (hv.iter w).trans (hh_shift (hc.map (·+4)) ?_)⟩
      exact filter_all _ => by rarith [¡(lag_spec D t), ¡lo]

lemma Track.bump (h : Track D q a x) : Track D true a (wt D.bump x) := by
  refine (h.slow.weight jet_bump).quick (.const 0)
    (.of_forall fun t v => ?_)
  rw [add_zero] at v
  rw [wt_eval, D.bump_zero v, zero_smul]

omit [Fact Scale.Ok] in
lemma Track.diffOp (h : Track D q a x) :
    Track D q (a-ρ) (diff x) where
  slim := by
    obtain ⟨_, hd, v⟩ := h.slim
    exact ⟨_, hd, v.mono fun w => w.diff_fits⟩
  zero u := (h.zero u).mono fun z t ht => by
    have : x =ᶠ[𝓝 t] 0 := (gt_mem_nhds ht).mono fun _ v => z _ v
    rw [diff_eq_of_germ this, map_zero, Pi.zero_apply]
  jet {_ k} v hk := by
    have hv := h.jet v (hk.map (·+1))
    refine ((jet_deriv hv).congr_cost ?_).congr ?_
    · cases q
      · exact .of_forall rfl
      · exact .of_forall (by intro; simp only [price, ↓reduceIte]; rarith)
    obtain ⟨_, _, d⟩ := h.slim
    exact filter_all _ => (¡d).diff_deriv
      ((¡hv.cd).of_le (by exact_mod_cast Nat.succ_pos k))

/-- Ordinary tracking of the three coefficient paths of a second-order operator. -/
def Runs (D : Hy (Desk s p)) (a : Hy ℝ) (I : Hy (Op m)) :=
  ∀ i : Fin 3, Track D false a (I i)

variable {I : Hy (Op m)}

lemma Runs.mono (h : Runs D a I) (e : Ev (b ≤ a)) : Runs D b I :=
  fun i => (h i).mono e

lemma Runs.action (h : Runs D a I) (g : Track D q b x) :
    Track D q (a+b-2*ρ) (act I x) := by
  refine Track.of_eq (.add (.add ?_ ?_) ?_) (.of_forall (act_apply ..))
  · exact ((h 0).mul g).mono (by upar)
  · exact ((h 1).mul g.diffOp).mono (by upar)
  · exact ((h 2).mul g.diffOp.diffOp).mono (by upar)

lemma Runs.bracket (h : Runs D a I) (g : Track D q b x) :
    Track D true (a+b-2*ρ) (brkt D.step I x) := by
  have v := h.action (g.slow.weight (jet_step_fn (D := D)))
  have w := (h.action g.slow).weight (jet_step_fn (D := D))
  refine ((v.sub w).of_eq (.of_forall (brkt_apply ..))).quick (.const 0) ?_
  exact .of_forall fun _ e => brkt_zero _ _ (D.step_const (by rwa [add_zero] at e))

/-! ### Single reports -/

/-- Cost and a coarse depth bound on a word. -/
structure Bill (a : Hy ℝ) (z : Hy (WOp m n)) : Prop where
  cost : Cost a z
  depth : Std 1255 z.depth

namespace Bill
variable {z w : Hy (WOp m n)}

omit [Fact Scale.Ok] in
lemma of_eq (h : Bill a z) (e : Ev (w = z)) : Bill a w :=
  ⟨h.cost.of_eq e, h.depth.congr (e.mono fun r => congrArg _ r.symm)⟩

lemma mono (h : Bill a z) (e : Ev (b ≤ a)) : Bill b z :=
  ⟨h.cost.mono e, h.depth⟩

lemma mul [Fintype r] {y : Hy (WOp n r)} (h : Bill a z) (g : Bill b y) :
    Bill (a+b) (z*y) :=
  ⟨cost_word_mul scaleOk h.cost g.cost (h.depth.mono (by decide)) (g.depth.mono (by decide)),
    (h.depth.map₂ g.depth (·+·)).of_le (.of_forall (WOp.depth_mul_le ..))⟩

omit [Fact Scale.Ok] in
lemma C {z : Hy (Matrix m n ℝ)} (h : Cost a z) : Bill a (WOp.C z) :=
  ⟨Budget.Bound.trans (.of_ev_eq (.of_forall (WOp.norm_C _))) h,
   (Std.const 0).congr (.of_forall (WOp.depth_C _).symm)⟩

end Bill

lemma Track.bill (h : Track D q a x) (ht : Ev (t ∈ D.band)) : Bill a (x t) :=
  ⟨h.val ht, h.slim.depth t⟩

omit [Fact Scale.Ok] in
lemma Track.cont (h : Track D q a x) : Ev (ContinuousOn x D.band) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun v =>
    (h.jet v (.const 0)).cd.mono fun h => h.continuousAt.continuousWithinAt

lemma Track.integral [Fintype r] (h : Track D q a x)
    {c : Hy ℝ} {P : Hy (ℝ → Matrix r m ℝ)}
    (hp : Ev (ContinuousOn P D.band)) (ht : Ev (t ∈ D.band)) (hu : Ev (u ∈ D.band))
    (e : Cost b (u-t))
    (val : ∀ v : Hy ℝ, Ev (v ∈ D.band) → Ev (v ∈ uIcc t u) →
      Cost c (WOp.C (P v) * x v)) :
    Bill (c+b) (integrate t u (fun v => WOp.C (P v) * x v)) := by
  obtain ⟨_, hd, hx⟩ := h.slim
  let f : Hy (Path r n) := fun v => WOp.C (P v) * x v
  have hs : Ev (uIcc t u ⊆ D.band) := filter_all _ => D.interval.uIcc_subset ¡ht ¡hu
  have hc : Ev (ContinuousOn f (uIcc t u)) := filter_all _ =>
    ((¡hx).continuousOn_left ¡hp ¡h.cont).mono ¡hs
  have ex : Ev (∃ v ∈ uIcc t u, IsMaxOn (fun w => ‖f w‖) (uIcc t u) v) :=
    hc.mono fun h => isCompact_uIcc.exists_isMaxOn nonempty_uIcc h.norm
  obtain ⟨v, hv⟩ := ev_exists.mp ex
  refine ⟨((val v (filter_all _ => (¡hs) (¡hv).1) hv.left).norm.mul e.abs).of_le ?_,
    hd.of_le (hx.mono fun w => (w.left_C P).depth_integrate)⟩
  exact filter_all _ =>
    ((¡hx).left_C P).norm_integrate_le ¡hc (fun _ w => (¡hv).2 w)

end

/-! ## The two-ended estimate -/

@[upar_def] def cap : Hy ℕ := giant 1250

variable [Fintype r] [DecidableEq m] [DecidableEq r]

/-- Data for the retarded solver, obstruction test, and iterative correction. -/
structure Good (D : Hy (Desk m r)) : Prop where
  ready : Ev D.Ready
  short : Cost 0 (D.stop - D.start)
  long : Ev (10 * (A : ℝ) * L ≤ D.stop - D.start)
  proj (t : Hy ℝ) : Jet cap ρ 0 D.proj t
  inj (t : Hy ℝ) : Jet cap ρ 0 D.inj t
  conn (t : Hy ℝ) : Jet cap ρ 0 D.A t
  fast {t u : Hy ℝ} : Ev (u ≤ t) →
    ‖D.fast t u‖ ≲[sub] Real.exp (-(t-u))
  flow {t u : Hy ℝ} : Ev (u ≤ t) → Jet 1 0 0 (Function.uncurry D.K) (t, u)
  noise : Runs D (2*β) D.noise

omit [Scale] in
lemma le_cap (hk : Std 1205 k) : Ev (k ≤ cap) :=
  (hk.lt_giant (l := 1250) (by decide)).mono le_of_lt

variable {D : Hy (Desk m r)} {x y : Hy (Path m n)} {q : Bool}

namespace Good
variable (g : Good D)
include g

lemma lo : Ev (D.lo ∈ D.band) := g.ready.mono Desk.Ready.lo_mem
lemma stop : Ev (D.stop ∈ D.band) := g.ready.mono Desk.Ready.stop_mem

lemma proj_cont : Ev (Continuous D.proj) := by
  simp only [continuous_iff_continuousAt]
  exact ev_forall.mpr fun t => (g.proj t).cd.mono fun h => h.continuousAt

variable [Fact Scale.Ok]

lemma lift : Track D false 0 D.lift :=
  ⟨⟨_, .const 0, .of_forall (Fits.of_C _)⟩, by simp,
    fun _ hk => (g.inj _).word_C.of_le (le_cap hk)⟩

lemma connPath : Track D false 0 (fun t => WOp.C (D.A t)) :=
  ⟨⟨_, .const 0, .of_forall (Fits.of_C _)⟩, by simp,
    fun _ hk => (g.conn _).word_C.of_le (le_cap hk)⟩

omit [Fact Scale.Ok] in
lemma width (ht : Ev (t ∈ D.band)) (hu : Ev (u ∈ D.band)) :
    Cost 0 (t-u) := by
  refine (g.short.add (Cost.const 6)).of_le ?_
  exact filter_all _ => abs_le.mpr (by
    constructor
    · rarith [(¡ht).1, (¡hu).2]
    · rarith [(¡hu).1, (¡ht).2])

lemma test (h : Track D q a x) : Bill a (D.test x) := by
  refine ((h.integral (c := a) (g.proj_cont.mono Continuous.continuousOn) g.lo g.stop
    (g.width g.stop g.lo) ?_).mono (.of_forall (add_zero _).ge)).of_eq
      (.of_forall (D.test_apply _))
  intro v hv _
  exact (((Bill.C (g.proj v).val).mul (h.bill hv)).mono (.of_forall (zero_add _).ge)).cost

lemma H : Track D true 0 D.H := g.lift.bump

lemma mark {z : Hy (WOp r n)} (h : Bill a z) :
    Track D true a (D.mark z) := by
  refine ((g.lift.mul (.const h.cost h.depth)).bump.mono
    (.of_forall (zero_add _).ge)).of_eq (.of_forall (funext fun t => ?_))
  rw [D.mark_eval, Desk.H, wt_eval, WOp.smul_mul, wt_eval, mulPath_eval]

lemma center (h : Track D true a x) :
    Track D true a (D.center x) :=
  (h.sub (g.mark (g.test h))).of_eq (.of_forall (D.center_apply _))

private lemma decay (e : Ev (u ≤ t)) :
    Cost (lag D t - lag D u) (D.fast t u) := by
  refine (g.fast e).trans (.of_ev_eq ?_)
  exact filter_all _ => by
    rw [¡hh_exp]
    exact congrArg _ (by rarith [¡(lag_spec D t), ¡(lag_spec D u)])

private lemma fast_int (h : Track D true a x)
    (ht : Ev (t ∈ D.band)) (e : Ev (D.lo ≤ t)) :
    Cost (a + lag D t) (integrate D.lo t (fun u => WOp.C (D.fast t u) * x u)) := by
  have hp : Ev (ContinuousOn (D.fast t) D.band) := filter_all _ =>
    (((¡g.ready).continuous t).sub (continuous_const.matrix_mul ¡g.proj_cont)).continuousOn
  refine (h.integral (c := a + lag D t) hp g.lo ht (g.width ht g.lo) ?_).cost.mono
    (.of_forall (add_zero _).ge)
  intro v hv hi
  have b : Ev (v ≤ t) := filter_all _ => le_trans (¡hi).2 (max_le ¡e le_rfl)
  have i : Bill (a + lag D v) (x v) := ⟨(h.jet hv (.const 0)).val, h.slim.depth _⟩
  exact ((Bill.C (g.decay b)).mul i).cost.mono (.of_forall (by intro; rarith))

private lemma tail_int (h : Track D true a x) (ht : Ev (t ∈ D.band)) :
    Bill (a + lag D t) (integrate t D.stop (fun u => WOp.C (D.proj u) * x u)) := by
  refine (h.integral (c := a + lag D t) (g.proj_cont.mono Continuous.continuousOn)
    ht g.stop (g.width g.stop ht) ?_).mono (.of_forall (add_zero _).ge)
  intro v hv hi
  have i : Bill (a + lag D v) (x v) := ⟨(h.jet hv (.const 0)).val, h.slim.depth _⟩
  refine ((Bill.C (g.proj v).val).mul i).cost.bound.trans (hh_shift (.const 2) ?_)
  have z : Ev (t-2 ≤ v) := filter_all _ =>
    le_trans (le_min (by rarith) (by rarith [(¡ht).2])) (¡hi).1
  exact filter_all _ => by rarith [¡(lag_spec D t), ¡(lag_spec D v), ¡z]

omit g [Fact Scale.Ok] [DecidableEq m] [DecidableEq r] [Fintype r] in
private lemma ret_zero (h : Track D true a x) :
    Ev (∀ t, t < D.start - 1 → D.ret x t = 0) := by
  obtain ⟨_, _, d⟩ := h.slim
  exact filter_all _ => fun t ht => by
    rw [D.ret_eval]
    refine ((¡d).left_C _).integrate_zero (fun v hv => ?_)
    have hv' := lt_of_le_of_lt hv.2 (max_lt (by unfold Desk.lo; rarith) ht)
    change WOp.C (D.K t v) * x v = 0
    rw [(¡(h.zero rfl)) v hv', WOp.mul_zero]

private lemma ret_value (h : Track D true a x) (z : Ev (D.test x = 0))
    (ht : Ev (t ∈ D.band)) : Cost (a + lag D t) (D.ret x t) := by
  rcases ev_or.mp (.of_forall (lt_or_ge t D.lo)) with low|e
  · exact Cost.of_zero (filter_all _ => (¡(ret_zero h)) _
      ((¡low).trans (by unfold Desk.lo; rarith)))
  have y := (g.lift.bill ht).mul (g.tail_int h ht)
  refine ((g.fast_int h ht e).sub (y.cost.mono (.of_forall (zero_add _).ge))).of_eq ?_
  obtain ⟨_, _, d⟩ := h.slim
  exact filter_all _ =>
    (¡g.ready).split_ret ¡d ¡h.cont (¡g.proj_cont).continuousOn ¡ht ¡z

lemma ret (h : Track D true a x) (z : Ev (D.test x = 0)) :
    Track D true a (D.ret x) := by
  obtain ⟨_, hd, d⟩ := h.slim
  have s : Slim (D.ret x) := ⟨_, hd, d.mono fun v => D.ret_fits v⟩
  refine ⟨s, fun _ => ret_zero h, fun {t k} ht hk => ?_⟩
  have ode : Ev (∀ᶠ v in 𝓝 t,
      HasDerivAt (D.ret x) (WOp.C (D.A v) * D.ret x v + x v) v) :=
    filter_all _ => (D.open_band.eventually_mem ¡ht).mono
      fun _ => (¡g.ready).ret_ode ¡d ¡h.cont
  have loc : Local 1205 (fun i : Hy ℕ =>
      Jet i ρ (a + lag D t) (D.ret x) t) := by
    show_local
    decide
  refine loc.induction (Jet.order_zero_iff.mpr ⟨?_, g.ret_value h z ht⟩) ?_
    k hk
  · exact ode.mono fun h => contDiffAt_zero.mpr
      ⟨_, h, fun _ v => v.continuousAt.continuousWithinAt⟩
  intro i hi ih
  refine jet_step ode ih (Jet.mono_cost (Jet.add ?_ (h.jet ht hi))
    (rho_nonneg.mono (sub_le_self _)))
  have c := g.connPath
  exact ((c.jet ht hi).word_mul ih (hi.mono (by decide)) c.slim.shallow s.shallow).congr_cost
    (.of_forall (zero_add _))

lemma R (h : Track D true a x) : Track D true a (D.R x) :=
  (g.ret (g.center h) (g.ready.mono fun d => d.test_center _)).of_eq
    (.of_forall (D.R_apply _))

lemma transport (h : Track D true a x) (ht : Ev (t ∈ D.band)) :
    Ev (D.G (D.R x) t = D.center x t) := by
  obtain ⟨_, _, d⟩ := (g.center h).slim
  exact filter_all _ => by
    rw [D.R_apply]
    exact (¡g.ready).transport ¡d ¡(g.center h).cont ¡ht

lemma drive (h : Track D true a x) (hj : Std 1205 j) : Track D true a (D.drive j x) := by
  have loc : Local 1205 (fun i : Hy ℕ => Track D true a (D.drive i x)) := by
    show_local
  refine loc.induction (h.of_eq (.of_forall (D.drive_zero _))) (fun i _ ih => ?_) j hj
  exact (h.add ((g.noise.action (g.R ih)).mono (by upar))).of_eq
    (.of_forall (D.drive_succ ..))

lemma gap (h : Track D true a x) (hj : Std 1205 j) :
    Track D true (a+(j+1 : ℝ)*β) (D.gap j x) := by
  have loc : Local 1205 (fun i : Hy ℕ => Track D true (a+(i+1 : ℝ)*β) (D.gap i x)) := by
    show_local
  refine loc.induction ?_ (fun i _ ih => ?_) j hj
  · exact ((g.noise.action (g.R h)).mono (by upar)).of_eq (.of_forall (D.gap_zero ..))
  · exact ((g.noise.action (g.R ih)).mono (by upar)).of_eq (.of_forall (D.gap_succ ..))

end Good

@[upar_def] def rounds : Hy ℕ := giant 1202 + 1

omit [Scale] in
lemma rounds_std : Std 1205 rounds := by unfold rounds; show_std []

variable [Fact Scale.Ok]

namespace Good
variable (g : Good D)
include g

lemma solve (h : Track D true a x) : Track D true a (D.solve rounds x) :=
  (g.R (g.drive h rounds_std)).of_eq (.of_forall (D.solve_apply ..))

lemma transport_solve (h : Track D true a x) (ht : Ev (t ∈ D.band)) :
    Ev (D.G (D.solve rounds x) t = D.center (D.drive rounds x) t) :=
  filter_all _ => by
    rw [D.solve_apply]
    exact ¡(g.transport (g.drive h rounds_std) ht)

lemma obs (h : Track D true a x) : Bill a (D.obs rounds x) :=
  (g.test (g.drive h rounds_std)).of_eq (.of_forall (D.obs_apply ..))

lemma obs_sub_test (h : Track D true a x) :
    Bill (a+β) (D.obs rounds x - D.test x) := by
  let j : Hy ℕ := giant 1202
  have hj : Std 1205 j := by unfold j; show_std []
  have w := g.test (g.noise.action (g.R (g.drive h hj)))
  refine (w.of_eq ?_).mono (by upar)
  exact .of_forall (by
    intro
    rw [D.obs_apply, rounds, D.drive_succ, map_add, add_sub_cancel_left])

lemma ask (h : Track D q a x) : Track D true a (D.ask x) :=
  (h.bump.sub ((g.noise.bracket h).mono (by upar))).of_eq (.of_forall (D.ask_apply _))

/-! ## The cut-off patch -/

private lemma trim (h : Track D true a x) :
    Track D false (a + 3 * (A : ℝ)) (wt D.mask x - x) := by
  have w := (h.weight (jet_mask (D := D))).sub h
  refine ⟨w.slim, by simp, fun {t _} ht hk => ?_⟩
  rcases ev_or.mp (.of_forall (lt_or_ge t (D.stop-1))) with lo|hi
  · exact Jet.zero.congr (filter_all _ => (gt_mem_nhds ¡lo).mono fun y hy => by
      change wt D.mask x y - x y = 0
      rw [wt_eval, sub_eq_zero]
      rcases lt_or_ge y (D.start-1) with l|l
      · rw [(¡(h.zero rfl)) y l, smul_zero]
      rw [D.mask_one ⟨l, hy.le⟩, one_smul])
  · refine (w.jet ht hk).mono_cost ?_
    have hz : Ev (0 ≤ (A : ℝ) * L) := scaleOk.L_pos.mono fun h =>
      mul_nonneg (Nat.cast_nonneg _) h.le
    exact filter_all _ => add_le_add_right (le_of_mul_le_mul_right
      (by rarith [¡hi, ¡hz, ¡g.long, ¡(lag_spec D t)]) ¡scaleOk.L_pos) _

private lemma G (h : Track D q a x) : Track D q (a-ρ) (D.G x) :=
  (h.diffOp.sub ((g.connPath.mul h).mono (by upar))).of_eq
    (.of_forall (funext fun t => by rw [D.G_eval, Pi.sub_apply, mulPath_eval]))

variable {B : Hy (Op m)}

lemma act_wave (hB : Runs D 0 B) (h : Track D q a x) :
    Track D q (a-2*ρ) (act (D.wave B) x) := by
  refine Track.of_eq (.add (.sub ?_ ?_) ?_) (.of_forall (D.act_wave ..))
  · exact (g.G h).mono (by upar)
  · exact (g.noise.action h).mono (by upar)
  · exact (hB.action h).mono (by upar)

lemma adjust {c : Hy ℝ} (hx : Track D true a x) (hy : Track D true b y)
    (hB : Runs D c B) (e : Ev (b ≤ c+a-2*ρ)) :
    Track D true b (D.adjust rounds x y B) :=
  hy.sub ((hB.action (g.solve hx)).mono e)

variable (hx : Track D true (-4) x) (hy : Track D true ((A : ℝ)-200) y)
  (hB : Runs D ((A : ℝ)-200) B)
include hx hy hB

private lemma approx :
    Track D true ((A : ℝ)-300) (D.adjust rounds x y B) :=
  g.adjust hx (hy.mono (by upar)) hB (by upar)

lemma patch :
    Track D true (-4) (D.patch rounds x y B) :=
  (g.solve (hx.add ((g.approx hx hy hB).mono (by upar)))).weight jet_mask

/-- The equation for a patch with a first variation of the operator and
the RHS. The test report, appearing as amplitude for the short injected
column D.H, is the sum of a nominal and an exactly linear term (cf.
`Desk.entry_apply`). The equation only needs to hold through nearly
twice the accuracy A. -/
lemma patch_error (ht : Ev (t ∈ D.band)) :
    Cost (1.98 * (A : ℝ))
      (act (D.wave B) (D.patch rounds x y B) t -
        (x t + y t - D.H t * (D.obs rounds x + D.obs rounds (D.adjust rounds x y B)))) := by
  have hz := g.approx hx hy hB
  have hv := hx.add (hz.mono (by upar))
  refine Cost.of_eq (.sub (.add ?_ ?_) ?_)
    ((g.transport_solve hv ht).mono (D.patch_balance rounds x y B t))
  · exact ((g.act_wave (hB.mono (by upar)) (g.trim (g.solve hv))).val ht).mono (by upar)
  · exact ((hB.action (g.solve hz)).val ht).mono (by upar)
  · exact ((g.gap hv rounds_std).val ht).mono (by upar)

omit hx hy hB

private lemma jet_conclusion (h : Track D q a x)
    (cut : Ev (∀ t, t ∉ Icc D.lo D.stop → x t = 0))
    (e : Ev (b ≤ a-2*ρ)) : Jet 2 0 b x t := by
  by_cases v : Ev (t ∈ D.band)
  · refine (h.slow.jet v (.const 2)).mono_each ?_
    exact filter_all _ => fun j hj => by
      have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
      change _ ≤ a - j * ρ
      rarith [¡e, mul_le_mul_of_nonneg_right hj' ¡rho_nonneg]
  · exact Jet.zero.congr (filter_all _ => by
      have w : t ∉ Icc D.lo D.stop := fun z =>
        (¡(ev_not.mpr v)) (D.interval.out ¡g.lo ¡g.stop z)
      exact (isClosed_Icc.isOpen_compl.eventually_mem w).mono (¡cut))

lemma H_jet : Jet 2 0 (-2) D.H t := by
  refine g.jet_conclusion g.H ?_ (by upar)
  exact g.ready.mono fun h t v => by
    have w : t ∉ Icc (D.start - 1) D.start := fun z =>
      v ⟨by unfold Desk.lo; rarith [z.1], by rarith [z.2, h.sep]⟩
    rw [Desk.H, wt_eval, D.bump_zero w, zero_smul]

include hx hy hB in
lemma patch_jet : Jet 2 0 (-20) (D.patch rounds x y B) t :=
  g.jet_conclusion (g.patch hx hy hB)
    (.of_forall fun _ h => D.patch_zero rounds x y B h) (by upar)

end Good

/-! ## Sharp accounting for narrow inputs -/

/-- A write-like pulse at price a: costs ρ less than a but is supported on a
ρ-scale interval. Thus the test recovers the full price, and so does `obs`
thanks to the correction improving price by β. -/
structure Flash (D : Hy (Desk m r)) (a : Hy ℝ) (x : Hy (Path m n)) : Prop where
  track : Track D true (a-ρ) x
  narrow : ∃ l u : Hy ℝ, Cost ρ (u-l) ∧
    Ev (D.start ≤ l ∧ l ≤ u ∧ u ≤ D.stop ∧ ∀ t, x t ≠ 0 → t ∈ Ioo l u)

omit [Fintype r] [DecidableEq r] [DecidableEq m] in
lemma Flash.pack (h : Track D false (a-ρ) x) {c : Hy ℝ}
    (zone : ∀ t : Hy ℝ, Mic ρ c t → Ev (t ∈ Icc D.start D.stop) ∧ Lim (t-D.start))
    (pin : ∀ t : Hy ℝ, Ev (x t ≠ 0) → Mic ρ c t) : Flash D a x := by
  obtain ⟨C, hC, cpos, w⟩ := sub.uniform (fun t => x t ≠ 0) (fun t => t-c) (fun _ => hh ^ ρ)
    fun t e => (Cost.of_bound (pin t e).bound).real
  let v : Hy ℝ := (C+1) * (hh ^ ρ)
  have hv : Cost ρ v :=
    ((Cost.of_real_one (sub.bound_one.mpr hC)).add (Cost.const 1)).mul_left
      (Cost.of_real (.refl _))
  have near {y : Hy ℝ} (e : Cost ρ (y-c)) : Mic ρ c y :=
    Mic.of_pos (by unfold ρ; show_std []) (by upar) e
  obtain ⟨left, _⟩ := zone (c-v) (near (hv.neg.of_eq (.of_forall (by intro; rarith))))
  obtain ⟨right, b⟩ := zone (c+v) (near (hv.of_eq (.of_forall (add_sub_cancel_left ..))))
  have pos : Ev (0 < hh ^ ρ) := scaleOk.rpow_pos _
  have pack : Ev (∀ t, x t ≠ 0 → t ∈ Ioo (c-v) (c+v)) := filter_all _ => fun t ht => by
    have i := (¡w) t ht
    rw [abs_of_pos ¡pos] at i
    unfold v
    constructor
    · rarith [(abs_le.mp i).1, ¡pos]
    · rarith [(abs_le.mp i).2, ¡pos]
  refine ⟨?_, c-v, c+v, (hv.add hv).of_eq (.of_forall (by intro; rarith)),
    filter_all _ => ⟨(¡left).1, by
      have z : 0 < v := mul_pos (add_pos ¡cpos one_pos) ¡pos
      rarith [z], (¡right).2, ¡pack⟩⟩
  · obtain ⟨B, hB, k⟩ := (Budget.level YY).bound_one.mp b
    refine h.quick hB (filter_all _ => fun t ht => by
      by_contra ne
      have w := (¡pack) t ne
      exact ht ⟨by rarith [w.1, (¡left).1], by rarith [w.2, (abs_le.mp ¡k).2]⟩)

omit [Scale] [Fact Scale.Ok] in
private lemma Desk.Ready.test_range {D : Desk m r} {x : Path m n} {d : ℕ}
    (g : D.Ready) (h : Fits d x) (hc : ContinuousOn x D.band) (hp : Continuous D.proj)
    {l u : ℝ} (hl : D.start ≤ l) (e : l ≤ u) (hu : u ≤ D.stop)
    (v : ∀ t, x t ≠ 0 → t ∈ Ioo l u) :
    D.test x = integrate l u (fun t => WOp.C (D.proj t) * x t) := by
  have low : D.lo ≤ l := (sub_le_self _ (by norm_num)).trans hl
  have hl' := D.interval.out g.lo_mem g.stop_mem ⟨low, e.trans hu⟩
  have hu' := D.interval.out g.lo_mem g.stop_mem ⟨low.trans e, hu⟩
  have a := (h.left_C D.proj)
  have c := h.continuousOn_left hp.continuousOn hc
  have z (t) (ht : t ∉ Ioo l u) : WOp.C (D.proj t) * x t = 0 := by
    have hx : x t = 0 := by_contra fun ne => ht (v t ne)
    rw [hx, WOp.mul_zero]
  rw [D.test_apply, ← a.integrate_add D.interval c g.lo_mem hl' g.stop_mem,
      ← a.integrate_add D.interval c hl' hu' g.stop_mem,
      a.integrate_zero, a.integrate_zero (a := u), add_zero, zero_add]
  · rw [uIcc_of_le hu]
    exact fun t ht => z t fun w => w.2.not_ge ht.1
  · rw [uIcc_of_le low]
    exact fun t ht => z t fun w => w.1.not_ge ht.2

namespace Good
variable (g : Good D)
include g

lemma test_flash (h : Flash D a x) : Cost a (D.test x) := by
  obtain ⟨l, u, hc, v⟩ := h.narrow
  obtain ⟨_, _, d⟩ := h.track.slim
  have hl : Ev (l ∈ D.band) := v.mono fun w => by
    constructor
    · rarith [w.1]
    · rarith [w.2.1, w.2.2.1]
  have hu : Ev (u ∈ D.band) := v.mono fun w => by
    constructor
    · rarith [w.1, w.2.1]
    · rarith [w.2.2.1]
  refine ((h.track.integral (c := 0+(a-ρ)) (g.proj_cont.mono Continuous.continuousOn)
    hl hu hc (fun t ht _ => ((Bill.C (g.proj t).val).mul (h.track.bill ht)).cost)).cost.mono
      (by upar)).of_eq ?_
  exact filter_all _ => (¡g.ready).test_range ¡d ¡h.track.cont ¡g.proj_cont
    (¡v).1 (¡v).2.1 (¡v).2.2.1 (¡v).2.2.2

lemma obs_flash (h : Flash D a x) : Cost a (D.obs rounds x) :=
  (((g.obs_sub_test h.track).cost.mono (by upar)).add (g.test_flash h)).congr
    (.of_forall (sub_add_cancel ..))

omit [Fact Scale.Ok] in
lemma test_coeff (h : Flash D a x) :
    Ev (∀ z : Mono, (D.test x).coeff z = ∫ t in D.start..D.stop, D.proj t * (x t).coeff z) := by
  obtain ⟨l, u, _, v⟩ := h.narrow
  obtain ⟨_, _, d⟩ := h.track.slim
  exact filter_all _ => fun z => by
    obtain ⟨hl, e, hu, w⟩ := ¡v
    have e' := hl.trans (e.trans hu)
    have hs : D.start ∈ D.band := ⟨by rarith, by rarith [e']⟩
    have c := ((¡d).continuousOn_left (¡g.proj_cont).continuousOn ¡h.track.cont).mono
      (D.interval.uIcc_subset hs ¡g.stop)
    rw [(¡g.ready).test_range ¡d ¡h.track.cont ¡g.proj_cont le_rfl e' le_rfl
          (fun t ht => Ioo_subset_Ioo hl hu (w t ht)),
        ((¡d).left_C D.proj).coeff_integrate c]
    simp only [WOp.coeff_C_mul]

end Good

end
end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Join
