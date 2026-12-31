module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Propagators of finite systems

For `Rf`, we model Galerkin flows on unconstrained Fourier arrays. Here we provide
a few tools for linear equations whose generators are finite matrices, possibly
time-dependent.

* `prop A t s` for evolution from s to t along y' = A y.
* `respond A s f` for zero-initial solution with additive source f.
* `FGenOn T S A` as hypothesis for estimates on a particular interval.

We first solve linear equations in finitely many coordinates. We identify
both endpoints and derivatives of propagators by evolving dual rows backwards.
This proves Duhamel's formula, also for solutions not supported on the finite set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

variable {I J : Type}

/-! ## Definitions -/

@[expose] public section

/-- The generator is supported in the finite square S × S, with continuous entries on T. -/
structure FGenOn (T : Set ℝ) (S : Set I) (A : ℝ → Op I I) : Prop where
  interval : IsPreconnected T
  finite : S.Finite
  box {t} : t ∈ T → Box S S (A t)
  cont : EntryContinuousOn T A

/-- Characterization of propagators by homogeneous solution endpoints. -/
private def PropSpec (A : ℝ → Op I I) (t s : ℝ) (U : Op I I) : Prop :=
  ∀ y : Traj I,
    PathDerivOn (uIcc s t) y (fun r => A r (y r)) →
    U (y s) = y t

end

/-- Evolution operator `prop A t s` from s to t for the generator A. -/
public def prop (A : ℝ → Op I I) (t s : ℝ) : Op I I :=
  Classical.epsilon (PropSpec A t s)

/-- Zero-initial response. -/
public def respond (A : ℝ → Op I I) (s : ℝ) : Traj I →ₗ[ℂ] Traj I :=
  LinearMap.pi fun t => LinearMap.pi fun i => hinterval s t ∘ₗ LinearMap.pi fun r =>
    LinearMap.proj i ∘ₗ prop A t r ∘ₗ LinearMap.proj r

namespace FGenOn

variable {T T' : Set ℝ} {S S' : Set I} {A B : ℝ → Op I I} {t s u : ℝ}

public theorem mono (h : FGenOn T S A) (hi : IsPreconnected T') (ht : T' ⊆ T) :
    FGenOn T' S A :=
  ⟨hi, h.finite, fun ha => h.box (ht ha),
    fun i j => (h.cont i j).mono ht⟩

public theorem enlarge (h : FGenOn T S A) (hs : S ⊆ S') (hs' : S'.Finite) :
    FGenOn T S' A :=
  ⟨h.interval, hs', fun ht => (h.box ht).mono hs hs, h.cont⟩

public theorem add (ha : FGenOn T S A) (hb : FGenOn T S B) :
    FGenOn T S (A + B) :=
  ⟨ha.interval, ha.finite,
    fun ht => (ha.box ht).add (hb.box ht),
    fun i j => (ha.cont i j).add (hb.cont i j)⟩

/-! ## Existence via finite systems -/

private def toMV [Fintype J] :
    (J → J → ℂ) →ₗ[ℝ] (Arr J →L[ℝ] Arr J) where
  toFun a := LinearMap.toContinuousLinearMap {
    toFun x i := ∑ j, a i j * x j
    map_add' x y := funext fun i => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' c x := funext fun i => by simp only [Pi.smul_apply, RingHom.id_apply,
      mul_smul_comm, Finset.smul_sum]
  }
  map_add' a b := by
    apply ContinuousLinearMap.ext; intro x; funext i
    change ∑ j, (a i j + b i j) * x j = (∑ j, a i j * x j) + ∑ j, b i j * x j
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    apply ContinuousLinearMap.ext; intro x; funext i
    change ∑ j, (c • a i j) * x j = c • ∑ j, a i j * x j
    simp only [smul_mul_assoc, Finset.smul_sum]

private theorem odeFinite [Fintype J] (hT : IsPreconnected T)
    (a : ℝ → J → J → ℂ) (ha : ∀ i j, ContinuousOn (fun r => a r i j) T)
    {f : Traj J} (hf : ContinuousOn f T) (hs : s ∈ T) (x : Arr J) :
    ∃ y : Traj J, y s = x ∧ ∀ i, ∀ t ∈ T, HasDerivWithinAt (fun r => y r i)
      ((∑ j, a t i j * y t j) + f t i) T t := by
  have hc : ContinuousOn a T := continuousOn_pi.mpr fun i => continuousOn_pi.mpr (ha i)
  have hc' : ContinuousOn (fun r => toMV (a r)) T :=
    toMV.continuous_of_finiteDimensional.comp_continuousOn hc
  obtain ⟨y, h0, h⟩ := exists_linear_ode hT hc' hf hs x
  exact ⟨y, h0, fun i t ht => hasDerivWithinAt_pi.mp (h t ht) i⟩

public theorem exists_solution (h : FGenOn T S A)
    {f : Traj I} (hf : ContinuousOn f T) (hs : s ∈ T) (x : Arr I) :
    ∃ y, y s = x ∧ PathDerivOn T y (fun t => A t (y t) + f t) := by
  classical
  let := h.finite.fintype
  have hfs : ContinuousOn (fun r i => f r (i : S)) T :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mp hf i
  obtain ⟨v, hv0, hv⟩ := odeFinite h.interval
    (fun r i j => mat (A r) (i : S) (j : S))
    (fun i j => h.cont i j) hfs hs (fun i => x i)
  have other (i : I) : ∃ g : ℝ → ℂ, g s = x i ∧
      ∀ t ∈ T, HasDerivWithinAt g (f t i) T t := by
    simpa only [zero_apply, zero_add] using
      (exists_linear_ode (A := fun _ => (0 : ℂ →L[ℝ] ℂ)) h.interval continuousOn_const
        (continuousOn_pi.mp hf i) hs (x i))
  choose w hw0 hw using other
  let y : Traj I := fun r i => if hi : i ∈ S then v r ⟨i, hi⟩ else w i r
  have yv (r) (i : S) : y r i = v r i := dite_eq_left i.2
  have yw (i : I) (hi : i ∉ S) (r) : y r i = w i r := dite_eq_right hi
  refine ⟨y, funext fun i => ?_, ?_⟩
  · by_cases hi : i ∈ S
    · exact (yv s ⟨i, hi⟩).trans (congrFun hv0 ⟨i, hi⟩)
    · exact (yw i hi s).trans (hw0 i)
  · intro i t ht
    change HasDerivWithinAt _ (A t (y t) i + f t i) T t
    by_cases hi : i ∈ S
    · have eq : (fun r => y r i) = (fun r => v r ⟨i, hi⟩) :=
        funext fun r => yv r ⟨i, hi⟩
      rw [eq, (h.box ht).inp.apply_eq_sum]
      simp only [yv]
      exact hv _ t ht
    · rw [(h.box ht).out.write (y t) i hi, zero_add, funext (yw i hi)]
      exact hw i t ht

public theorem exists_hom (h : FGenOn T S A) (hs : s ∈ T) (x : Arr I) :
    ∃ y, y s = x ∧ PathDerivOn T y (fun t => A t (y t)) := by
  simpa only [add_zero] using h.exists_solution
    (f := fun _ => 0) continuousOn_const hs x

private theorem ftc (hi : IsPreconnected T) (hs : s ∈ T) (ht : t ∈ T)
    {y f : ℝ → ℂ} (hf : ContinuousOn f T)
    (h : ∀ r ∈ T, HasDerivWithinAt y (f r) T r) :
    ∫ r in s..t, f r = y t - y s := by
  have sub := hi.ordConnected.uIcc_subset hs ht
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right ?_ ?_
    (hf.mono sub).intervalIntegrable
  · exact fun r hr => (h r (sub hr)).continuousWithinAt.mono sub
  · intro r hr
    exact ((h r (sub ⟨hr.1.le, hr.2.le⟩)).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds hr.1 hr.2) sub)).hasDerivWithinAt

private theorem isConst (hi : IsPreconnected T) (hs : s ∈ T) (ht : t ∈ T)
    {y : ℝ → ℂ} (h : ∀ r ∈ T, HasDerivWithinAt y 0 T r) :
    y s = y t := by
  have he := ftc hi hs ht continuousOn_const h
  rw [intervalIntegral.integral_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

/-- If initial data and forcing are supported, so is the solution. -/
public theorem solution_supported (h : FGenOn T S A) {f y : Traj I}
    (hy : PathDerivOn T y (fun t => A t (y t) + f t))
    (hf : ∀ t ∈ T, Supported S (f t)) (hs : s ∈ T) (hx : Supported S (y s))
    (ht : t ∈ T) :
    Supported S (y t) := by
  intro i hi
  have e : y t i = y s i := by
    apply isConst h.interval ht hs (y := (y · i))
    intro r hr
    have := hy i r hr
    simp only [Pi.add_apply, (h.box hr).out.write _ i hi, hf r hr i hi, add_zero] at this
    exact this
  exact e.trans (hx i hi)

/-! ## Duality -/

-- Transported rows: pairing with the row along arbitrary y(t)
-- differentiates against y'−A y.

private structure Tests (T : Set ℝ) (A : ℝ → Op I I) (t : ℝ) (i : I)
    (R : ℝ → Arr I →ₗ[ℂ] ℂ) : Prop where
  last (x) : R t x = x i
  cont {y : Traj I} : ContinuousOn y T → ContinuousOn (fun r => R r (y r)) T
  deriv {y z : Traj I} : PathDerivOn T y z → ∀ r ∈ T,
    HasDerivWithinAt (fun u => R u (y u)) (R r (z r - A r (y r))) T r

private theorem row_aux (h : FGenOn T S A) (ht : t ∈ T) (i : S) :
    ∃ R, Tests T A t i R := by
  let := h.finite.fintype
  obtain ⟨p, hlast, hp⟩ := odeFinite h.interval
    (fun r j k => -mat (A r) (k : S) (j : S))
    (fun j k => (h.cont k j).neg) (f := fun _ => 0) continuousOn_const ht (unit i)
  simp only [Pi.zero_apply, add_zero] at hp
  let R (r : ℝ) : Arr I →ₗ[ℂ] ℂ := ∑ j : S, p r j • LinearMap.proj (j : I)
  have e (r x) : R r x = ∑ j : S, p r j * x j := by
    unfold R
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x
    classical
    rw [e, hlast]
    simp [unit, indicator_apply]
  · intro y hy
    simp only [e]
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ (continuousOn_pi.mp hy j)
    exact fun r hr => (hp j r hr).continuousWithinAt
  · intro y z hy r hr
    simp only [e, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have cancel :
        ∑ j : S, p r j * A r (y r) j =
          -∑ j : S, (∑ k : S, -mat (A r) k j * p r k) * y r j := by
      simp only [neg_mul, Finset.sum_neg_distrib, neg_neg,
        (h.box hr).inp.apply_eq_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [← mul_assoc, mul_comm (p r k)]
    rw [cancel, sub_neg_eq_add, add_comm, ← Finset.sum_add_distrib]
    exact HasDerivWithinAt.fun_sum fun j _ => (hp j r hr).mul (hy _ r hr)

private theorem row (h : FGenOn T S A) (ht : t ∈ T) (i : I) :
    ∃ R, Tests T A t i R :=
  row_aux (h.enlarge (subset_insert _ _) (h.finite.insert i)) ht ⟨i, mem_insert _ _⟩

private theorem Tests.conserve {R} {i} (h : Tests T A t i R)
    (hT : IsPreconnected T) (ht : t ∈ T) {y : Traj I}
    (hy : PathDerivOn T y (fun r => A r (y r))) (hs : s ∈ T) :
    R s (y s) = y t i := by
  rw [← h.last (y t)]
  apply isConst hT hs ht (y := fun r => R r (y r))
  intro r hr
  simpa only [sub_self, map_zero] using h.deriv hy r hr

private theorem spec (h : FGenOn (uIcc s t) S A) :
    PropSpec A t s (prop A t s) := by
  choose R hR using h.row right_mem_uIcc
  apply Classical.epsilon_spec
  refine ⟨LinearMap.pi fun i => R i s, fun y hy => funext fun i => ?_⟩
  exact (hR i).conserve h.interval right_mem_uIcc hy left_mem_uIcc

/-! ## Propagator properties -/

public theorem endpoint (h : FGenOn T S A) {y : Traj I}
    (hy : PathDerivOn T y (fun r => A r (y r))) (ht : t ∈ T) (hs : s ∈ T) :
    prop A t s (y s) = y t := by
  have sub := h.interval.ordConnected.uIcc_subset hs ht
  exact (h.mono isPreconnected_uIcc sub).spec _ fun i r hr =>
    (hy i r (sub hr)).mono sub

public theorem prop_deriv (h : FGenOn T S A) (hs : s ∈ T) (x : Arr I) :
    PathDerivOn T (fun t => prop A t s x)
      (fun t => A t (prop A t s x)) := by
  obtain ⟨y, rfl, hy⟩ := h.exists_hom hs x
  have e : EqOn y (fun t => prop A t s (y s)) T :=
    fun _ ht => (h.endpoint hy ht hs).symm
  exact hy.congr e (fun _ ht => congrArg _ (e ht))

end FGenOn

public theorem prop_self (A : ℝ → Op I I) (s : ℝ) :
    prop A s s = LinearMap.id := by
  have e : PropSpec A s s (prop A s s) :=
    Classical.epsilon_spec ⟨LinearMap.id, fun _ _ => rfl⟩
  refine LinearMap.ext fun x => e (fun _ => x) ?_
  rw [uIcc_self]
  rintro i _ rfl
  exact HasFDerivWithinAt.singleton

public theorem respond_self (A : ℝ → Op I I) (s : ℝ) (f : Traj I) :
    respond A s f s = 0 := by
  funext i
  change hinterval s s (fun r => prop A s r (f r) i) = 0
  rw [hinterval, sub_self]
  rfl

namespace FGenOn
variable {T : Set ℝ} {S : Set I} {A B : ℝ → Op I I} {t s u : ℝ}

public theorem comp (h : FGenOn T S A) (ht : t ∈ T) (hu : u ∈ T) (hs : s ∈ T) :
    prop A t u ∘ₗ prop A u s = prop A t s :=
  LinearMap.ext fun x => h.endpoint (h.prop_deriv hs x) ht hu

private theorem row_prop (h : FGenOn T S A) (ht : t ∈ T) (i : I) :
    ∃ R, Tests T A t i R ∧ ∀ r ∈ T, ∀ x, prop A t r x i = R r x := by
  obtain ⟨R, hR⟩ := h.row ht i
  refine ⟨R, hR, fun r hr x => ?_⟩
  obtain ⟨y, rfl, hy⟩ := h.exists_hom hr x
  rw [h.endpoint hy ht hr]
  exact (hR.conserve h.interval ht hy hr).symm

/-- Differentiating data transported to fixed time. -/
public theorem transport_deriv (h : FGenOn T S A) (ht : t ∈ T)
    {y z : Traj I} (hy : PathDerivOn T y z) :
    PathDerivOn T (fun r => prop A t r (y r))
      (fun r => prop A t r (z r - A r (y r))) := by
  intro i r hr
  obtain ⟨R, hR, e⟩ := h.row_prop ht i
  dsimp only
  rw [e r hr]
  exact (hR.deriv hy r hr).congr (fun _ hu => e _ hu _) (e r hr _)

public theorem transport_cont (h : FGenOn T S A) (ht : t ∈ T)
    {y : Traj I} (hy : ContinuousOn y T) :
    ContinuousOn (fun r => prop A t r (y r)) T := by
  refine continuousOn_pi.mpr fun i => ?_
  obtain ⟨R, hR, e⟩ := h.row_prop ht i
  exact (hR.cont hy).congr fun r hr => e r hr _

public theorem prop_deriv_start (h : FGenOn T S A) (ht : t ∈ T) (x : Arr I) :
    PathDerivOn T (fun r => prop A t r x)
      (fun r => - prop A t r (A r x)) := by
  have hy : PathDerivOn T (fun _ => x) (fun _ => 0) :=
    fun i r _ => hasDerivWithinAt_const _ _ _
  simpa only [zero_sub, map_neg] using h.transport_deriv ht hy

public theorem respond_eq (h : FGenOn T S A) (hs : s ∈ T) (ht : t ∈ T)
    {f : Traj I} (hf : ContinuousOn f T) (i : I) :
    respond A s f t i = ∫ r in s..t, prop A t r (f r) i := by
  have hc := continuousOn_pi.mp (h.transport_cont ht hf) i
  have hi : IntervalIntegrable _ volume s t :=
    (hc.mono (h.interval.ordConnected.uIcc_subset hs ht)).intervalIntegrable
  exact congrArg₂ (· - ·) (hintegral_eq _ hi.1) (hintegral_eq _ hi.2)

/-- Duhamel formula. -/
public theorem duhamel (h : FGenOn T S A) (hs : s ∈ T) (ht : t ∈ T)
    {y f : Traj I} (hf : ContinuousOn f T)
    (hy : PathDerivOn T y (fun r => A r (y r) + f r)) :
    y t = prop A t s (y s) + respond A s f t := by
  have hd := h.transport_deriv ht hy
  simp only [add_sub_cancel_left] at hd
  funext i
  rw [Pi.add_apply, h.respond_eq hs ht hf,
    ftc h.interval hs ht (continuousOn_pi.mp (h.transport_cont ht hf) i) (hd i)]
  dsimp only
  rw [prop_self, LinearMap.id_apply, add_sub_cancel]

public theorem respond_deriv (h : FGenOn T S A) (hs : s ∈ T)
    {f : Traj I} (hf : ContinuousOn f T) :
    PathDerivOn T (respond A s f) (fun t => A t (respond A s f t) + f t) := by
  obtain ⟨y, h0, hy⟩ := h.exists_solution hf hs 0
  have e : EqOn (respond A s f) y T := by
    intro t ht
    simpa only [h0, map_zero, zero_add] using (h.duhamel hs ht hf hy).symm
  exact hy.congr e.symm (fun t ht => congrArg (fun x => A t x + f t) (e.symm ht))

/-! ## Support of evolution -/

public theorem prop_supported (h : FGenOn T S A) (hs : s ∈ T) (ht : t ∈ T)
    {x : Arr I} (hx : Supported S x) :
    Supported S (prop A t s x) :=
  h.solution_supported (f := fun _ => 0)
    (by simpa only [add_zero] using h.prop_deriv hs x)
    (fun _ _ => supported_zero) hs (by rw [prop_self]; exact hx) ht

public theorem respond_supported (h : FGenOn T S A) (hs : s ∈ T) (ht : t ∈ T)
    {f : Traj I} (hf : ContinuousOn f T) (hsupp : ∀ t ∈ T, Supported S (f t)) :
    Supported S (respond A s f t) :=
  h.solution_supported (h.respond_deriv hs hf) hsupp hs
    (by rw [respond_self]; exact supported_zero) ht

public theorem prop_sub_writes (h : FGenOn T S A) (hs : s ∈ T) (ht : t ∈ T) :
    OutSupp S (prop A t s - LinearMap.id) := by
  apply OutSupp.of_write
  intro x i hi
  change prop A t s x i - x i = 0
  have e : prop A t s x i = prop A s s x i := by
    apply isConst h.interval ht hs (y := fun r => prop A r s x i)
    intro r hr
    have := h.prop_deriv hs x i r hr
    dsimp only at this
    rwa [(h.box hr).out.write _ i hi] at this
  rw [e, prop_self, LinearMap.id_apply, sub_self]

public theorem prop_sub_reads (h : FGenOn T S A) (hs : s ∈ T) (ht : t ∈ T) :
    InSupp S (prop A t s - LinearMap.id) := by
  apply InSupp.of_read
  intro x y e
  rw [← sub_eq_zero, ← map_sub, LinearMap.sub_apply, sub_eq_zero]
  have hy : PathDerivOn T (fun _ => x - y) (fun r => A r (x - y)) := by
    intro i r hr
    dsimp only
    rw [map_sub, (h.box hr).inp.read e, sub_self]
    exact hasDerivWithinAt_const _ _ _
  exact h.endpoint hy ht hs

public theorem prop_sub_box (h : FGenOn T S A) (hs : s ∈ T) (ht : t ∈ T) :
    Box S S (prop A t s - LinearMap.id) :=
  ⟨h.prop_sub_reads hs ht, h.prop_sub_writes hs ht⟩

/-! ## Dependence and uniqueness -/

public theorem unique (h : FGenOn T S A) (hs : s ∈ T) {f y z : Traj I}
    (hy : PathDerivOn T y (fun t => A t (y t) + f t))
    (hz : PathDerivOn T z (fun t => A t (z t) + f t))
    (h0 : y s = z s) :
    EqOn y z T := by
  have hd : PathDerivOn T (y - z) (fun t => A t ((y - z) t)) :=
    (hy.sub hz).congr_deriv fun _ _ => by
      simp only [Pi.sub_apply, add_sub_add_right_eq_sub, map_sub]
  intro t ht
  have e := h.endpoint hd ht hs
  simp only [Pi.sub_apply, h0, sub_self, map_zero] at e
  exact sub_eq_zero.mp e.symm

public theorem congr (h : FGenOn T S A) (e : EqOn A B T) : FGenOn T S B :=
  ⟨h.interval, h.finite,
    fun ht => e ht ▸ h.box ht,
    fun i j => (h.cont i j).congr fun _ ht => by rw [← e ht]⟩

public theorem prop_congr (h : FGenOn T S A) (e : EqOn A B T)
    (hs : s ∈ T) (ht : t ∈ T) : prop A t s = prop B t s := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl, hy⟩ := h.exists_hom hs x
  exact (h.endpoint hy ht hs).trans
    ((h.congr e).endpoint (hy.congr_deriv fun _ hr => by rw [← e hr]) ht hs).symm

public theorem respond_congr (h : FGenOn T S A) (e : EqOn A B T)
    (hs : s ∈ T) {f g : Traj I} (hf : ContinuousOn f T) (ef : EqOn f g T) :
    EqOn (respond A s f) (respond B s g) T := by
  have hg := hf.congr ef.symm
  refine h.unique hs (h.respond_deriv hs hf)
    (((h.congr e).respond_deriv hs hg).congr_deriv fun t ht => ?_) ?_
  · rw [e ht, ef ht]
  · rw [respond_self, respond_self]

end FGenOn

/-! ## Continuity -/

section
variable {α : Type*} [TopologicalSpace α] {V : Set α} {S : Set I}

/-- Applying a continuous family of operators reading finitely many coordinates. -/
public theorem continuousOn_apply_of_inSupp {A : α → Op I J}
    (hf : S.Finite) (ha : ∀ r ∈ V, InSupp S (A r))
    (ha' : ∀ j i, ContinuousOn (fun r => mat (A r) j i) V)
    {x : α → Arr I} (hx : ContinuousOn x V) :
    ContinuousOn (fun r => A r (x r)) V := by
  let := hf.fintype
  refine continuousOn_pi.mpr fun j => ContinuousOn.congr
    (f := fun r => ∑ i : S, mat (A r) j i * x r i) ?_ ?_
  · exact continuousOn_finsetSum _ fun i _ => (ha' j i).mul (continuousOn_pi.mp hx i)
  · exact fun r hr => (ha r hr).apply_eq_sum _ _

namespace FGenOn
variable {T : Set ℝ} {A : ℝ → Op I I}

public theorem cont_apply (h : FGenOn T S A)
    {x : Traj I} (hx : ContinuousOn x T) :
    ContinuousOn (fun r => A r (x r)) T :=
  continuousOn_apply_of_inSupp h.finite (fun _ hr => (h.box hr).inp) h.cont hx

private theorem prop_cont_aux (h : FGenOn T S A)
    {t s : α → ℝ}
    (hm : ∀ r ∈ V, t r ∈ T ∧ s r ∈ T)
    (hc : ∀ x, ContinuousOn (fun r => prop A (t r) (s r) x) V)
    {x : α → Arr I} (hx : ContinuousOn x V) :
    ContinuousOn (fun r => prop A (t r) (s r) (x r)) V := by
  let U (r) := prop A (t r) (s r) - LinearMap.id
  have hU : ContinuousOn (fun r => U r (x r)) V := by
    refine continuousOn_apply_of_inSupp h.finite ?_ ?_ hx
    · exact fun r hr => h.prop_sub_reads (hm r hr).2 (hm r hr).1
    · exact fun j i => (continuousOn_pi.mp (hc (unit i)) j).sub continuousOn_const
  refine (hU.add hx).congr fun r _ => ?_
  exact (sub_add_cancel (prop A (t r) (s r) (x r)) (x r)).symm

public theorem prop_cont (h : FGenOn T S A)
    {t s : α → ℝ}
    (ht : ContinuousOn t V) (htm : MapsTo t V T)
    (hs : ContinuousOn s V) (hsm : MapsTo s V T)
    {x : α → Arr I} (hx : ContinuousOn x V) :
    ContinuousOn (fun r => prop A (t r) (s r) (x r)) V := by
  rcases V.eq_empty_or_nonempty with e | ⟨r, hr⟩
  · rw [e]; exact continuousOn_empty _
  obtain ⟨u, hu⟩ : T.Nonempty := ⟨t r, htm hr⟩
  have hu₁ : ContinuousOn (fun r => prop A u (s r) (x r)) V :=
    h.prop_cont_aux (fun _ hr => ⟨hu, hsm hr⟩)
      (fun z => (h.prop_deriv_start hu z).continuousOn.comp hs hsm) hx
  have hu₂ : ContinuousOn (fun r => prop A (t r) u (prop A u (s r) (x r))) V :=
    h.prop_cont_aux (fun _ hr => ⟨htm hr, hu⟩)
      (fun z => (h.prop_deriv hu z).continuousOn.comp ht htm) hu₁
  exact hu₂.congr fun _ hr => DFunLike.congr_fun (h.comp (htm hr) hu (hsm hr)).symm _

end FGenOn
end

/-! ## Duhamel perturbation -/

/-- Formula at operator level by Hamel integration. -/
public theorem respond_def (A : ℝ → Op I I) (s : ℝ) (f : Traj I) (t : ℝ) :
    respond A s f t = arrInt s t (fun r => prop A t r (f r)) := by
  unfold respond
  rfl

public theorem FGenOn.perturb {A B : ℝ → Op I I} {T : Set ℝ} {S S' : Set I}
    (ha : FGenOn T S A) (hb : FGenOn T S' B)
    {t s} (hs : s ∈ T) (ht : t ∈ T) :
    prop A t s = prop B t s +
      opInt s t (fun r => prop B t r ∘ₗ (A r - B r) ∘ₗ prop A r s) := by
  refine LinearMap.ext fun x => ?_
  let y (r) := prop A r s x
  let f (r) := (A r - B r) (y r)
  have hy : PathDerivOn T y (fun r => B r (y r) + f r) :=
    (ha.prop_deriv hs x).congr_deriv fun r _ => (add_sub_cancel _ _).symm
  have hf : ContinuousOn f T :=
    (ha.cont_apply hy.continuousOn).sub (hb.cont_apply hy.continuousOn)
  have e := hb.duhamel hs ht hf hy
  have : y s = x := by unfold y; rw [prop_self, LinearMap.id_apply]
  rw [this] at e
  exact e

/-! ## Intertwining propagators -/

namespace FGenOn

variable {T : Set ℝ} {S : Set I} {S' : Set J} {A : ℝ → Op I I} {B : ℝ → Op J J}
variable {s t : ℝ}

public theorem prop_intertwine (ha : FGenOn T S A) (hb : FGenOn T S' B)
    (f : Arr I → Arr J)
    (hd : ∀ y z, PathDerivOn T y z → PathDerivOn T (f ∘ y) (f ∘ z))
    (hf : ∀ t ∈ T, ∀ x, f (A t x) = B t (f x))
    (hs : s ∈ T) (ht : t ∈ T) (x : Arr I) :
    f (prop A t s x) = prop B t s (f x) := by
  obtain ⟨y, rfl, hy⟩ := ha.exists_hom hs x
  have hfy : PathDerivOn T (f ∘ y) (fun r => B r ((f ∘ y) r)) :=
    (hd _ _ hy).congr_deriv (fun _ hr => hf _ hr _)
  rw [ha.endpoint hy ht hs]
  exact (hb.endpoint hfy ht hs).symm

public theorem respond_intertwine (ha : FGenOn T S A) (hb : FGenOn T S' B)
    (f : Arr I →ₗ[ℝ] Arr J)
    (hd : ∀ y z, PathDerivOn T y z → PathDerivOn T (f ∘ y) (f ∘ z))
    (hf : ∀ t ∈ T, ∀ x, f (A t x) = B t (f x))
    {g : Traj I} {k : Traj J}
    (hg : ContinuousOn g T) (hk : ContinuousOn k T)
    (he : EqOn (f ∘ g) k T)
    (hs : s ∈ T) : EqOn (f ∘ respond A s g) (respond B s k) T := by
  refine hb.unique hs ((hd _ _ (ha.respond_deriv hs hg)).congr_deriv ?_)
    (hb.respond_deriv hs hk) ?_
  · intro r hr
    dsimp only [Function.comp_apply]
    rw [map_add, hf _ hr, ← he hr]
    rfl
  · simp only [Function.comp_apply, respond_self, map_zero]

end FGenOn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
