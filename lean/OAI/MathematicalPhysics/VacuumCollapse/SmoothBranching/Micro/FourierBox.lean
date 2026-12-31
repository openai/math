module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Operator boxes: algebra and calculus

Adjoints, submatrices, finite multiplication, differentiation and integration of
arrays and operators. The pointwise calculus, with an intermediate finite support
condition when exchanging operations, allows working with total operators and exact
product rules in finite-box evolution equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

variable {I J K E : Type} {s : Set I} {t : Set J} {u : Set K}

theorem apply_eq_sum [Fintype s] {T : Op I J} {x : Arr I}
    (h : InSupp s T ∨ Supported s x) (j) :
    T x j = ∑ i : s, mat T j i * x i := by
  rcases h with h|h
  · exact h.apply_eq_sum _ _
  calc T x j
    _ = T (∑ i : s, x i • unit (i : I)) j := by rw [h.sum_unit]
    _ = _ := by
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm ..

theorem mat_comp_sum [Fintype t] {S : Op J K} {T : Op I J}
    (h : InSupp t S ∨ OutSupp t T) (k i) :
    mat (S ∘ₗ T) k i = ∑ j : t, mat S k j * mat T j i :=
  apply_eq_sum (x := T (unit i)) (h.imp_right fun ht => ht.write _) _

/-! ## Submatrices -/

theorem subMat_apply (T : Op I J) (j : t) (i : s) :
    subMat s t T j i = mat T j i := rfl

theorem subMat_projOp (s : Set I) [DecidableEq s] :
    subMat s s (projOp s) = 1 := by
  ext i j
  rw [subMat_apply, mat, projOp_mem _ i.2]
  classical
  simp [Matrix.one_apply, unit, Pi.single_apply, Subtype.val_inj]

theorem subMat_comp [Fintype t] (s : Set I) (u : Set K) {S : Op J K} {T : Op I J}
    (h : InSupp t S ∨ OutSupp t T) :
    subMat s u (S ∘ₗ T) = subMat t u S * subMat s t T :=
  Matrix.ext fun _ _ => mat_comp_sum h _ _

theorem subMat_adj (s : Set I) (t : Set J) (T : Op I J) :
    subMat t s (adj T) = (subMat s t T).conjTranspose :=
  Matrix.ext fun _ _ => mat_adj ..

theorem Box.ext_subMat {S T : Op I J} (hS : Box s t S) (hT : Box s t T)
    (hs : s.Finite) (h : subMat s t S = subMat s t T) :
    S = T :=
  hS.ext hT hs fun j hj i hi =>
    congrArg (fun m : Matrix t s ℂ => m ⟨j,hj⟩ ⟨i,hi⟩) h

open Classical in
theorem inclMat_def (A : Matrix t s ℂ) : inclMat s t A =
    liftK (fun j i => if h : j ∈ t ∧ i ∈ s then A ⟨j,h.1⟩ ⟨i,h.2⟩ else 0) :=
  rfl

theorem box_inclMat (A : Matrix t s ℂ) : Box s t (inclMat s t A) := by
  rw [inclMat_def, liftK]
  refine ⟨InSupp.of_read ?_, OutSupp.of_write ?_⟩
  · intro x y h
    funext j
    rw [liftWith_apply, liftWith_apply]
    refine congrArg hsum (funext fun i => ?_)
    split
    · rename_i hi
      rw [h hi.2]
    · rw [zero_mul, zero_mul]
  · intro x j hj
    rw [liftWith_apply]
    refine (congrArg hsum (funext fun i => ?_)).trans (map_zero hsum)
    rw [dite_eq_right fun h => hj h.1, zero_mul]
    rfl

theorem subMat_inclMat (A : Matrix t s ℂ) : subMat s t (inclMat s t A) = A := by
  ext j i
  rw [subMat_apply, inclMat_def, mat_liftK, dite_eq_left ⟨j.2, i.2⟩]

theorem Box.inclMat_subMat {T : Op I J} (h : Box s t T) (hs : s.Finite) :
    inclMat s t (subMat s t T) = T :=
  (box_inclMat _).ext_subMat h hs (subMat_inclMat _)

theorem inclMat_one [DecidableEq s] (hs : s.Finite) :
    inclMat s s 1 = projOp s := by
  rw [← subMat_projOp s, (box_projOp s).inclMat_subMat hs]

theorem inclMat_mul [Fintype t] (hs : s.Finite) (A : Matrix u t ℂ) (B : Matrix t s ℂ) :
    inclMat s u (A * B) = inclMat t u A ∘ₗ inclMat s t B :=
  (box_inclMat _).ext_subMat ((box_inclMat _).comp (box_inclMat _)) hs <| by
    rw [subMat_inclMat, subMat_comp _ _ (.inl (box_inclMat _).inp),
      subMat_inclMat, subMat_inclMat]

theorem inclMat_conjTranspose (ht : t.Finite) (A : Matrix t s ℂ) :
    inclMat t s A.conjTranspose = adj (inclMat s t A) :=
  (box_inclMat _).ext_subMat (box_inclMat _).adjoint ht <| by
    rw [subMat_inclMat, subMat_adj, subMat_inclMat]

/-! ## Coordinatewise functionals -/

section
variable (L : Arr E →ₗ[ℂ] ℂ)

theorem arrFunctional_apply (x : E → Arr I) (i) :
    arrFunctional L x i = L (fun r => x r i) := rfl

theorem opFunctional_apply (T : E → Op I J) (x) :
    opFunctional L T x = arrFunctional L (fun r => T r x) := rfl

theorem mat_opFunctional (T : E → Op I J) (j i) :
    mat (opFunctional L T) j i = L (fun r => mat (T r) j i) := rfl

theorem supported_arrFunctional {x : E → Arr I} (h : ∀ r, Supported s (x r)) :
    Supported s (arrFunctional L x) :=
  fun _ hi => (congrArg L (funext fun r => h r _ hi)).trans (map_zero L)

theorem inSupp_opFunctional {T : E → Op I J} (h : ∀ r, InSupp s (T r)) :
    InSupp s (opFunctional L T) :=
  .of_read fun _ _ e => congrArg (arrFunctional L) (funext fun r => (h r).read e)

theorem outSupp_opFunctional {T : E → Op I J} (h : ∀ r, OutSupp t (T r)) :
    OutSupp t (opFunctional L T) :=
  .of_write fun _ => supported_arrFunctional L fun r => (h r).write _

theorem box_opFunctional {T : E → Op I J} (h : ∀ r, Box s t (T r)) :
    Box s t (opFunctional L T) :=
  ⟨inSupp_opFunctional L (fun r => (h r).inp), outSupp_opFunctional L fun r => (h r).out⟩

theorem arrFunctional_apply_const {T : Op I J} {x : E → Arr I} (hs : s.Finite)
    (h : InSupp s T ∨ ∀ r, Supported s (x r)) :
    arrFunctional L (fun r => T (x r)) = T (arrFunctional L x) := by
  let := hs.fintype
  funext j
  rw [arrFunctional_apply, apply_eq_sum (h.imp_right (supported_arrFunctional L))]
  calc L _
    _ = L (∑ i : s, mat T j i • (fun r => x r i)) :=
      congrArg L (funext fun r => by
        rw [Finset.sum_apply, apply_eq_sum (h.imp_right (· r))]
        rfl)
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ => map_smul L _ _

theorem opFunctional_comp_const (T : E → Op J K) (S : Op I J) :
    opFunctional L (fun r => T r ∘ₗ S) = opFunctional L T ∘ₗ S := rfl

theorem opFunctional_const_comp {T : Op J K} {S : E → Op I J} (ht : t.Finite)
    (h : InSupp t T ∨ ∀ r, OutSupp t (S r)) :
    opFunctional L (fun r => T ∘ₗ S r) = T ∘ₗ opFunctional L S :=
  LinearMap.ext fun x => arrFunctional_apply_const L (x := fun r => S r x) ht
    (h.imp_right fun hS r => (hS r).write _)

theorem opFunctional_adj (hL : ∀ f, L (star f) = star (L f))
    {T : E → Op I J} (ht : t.Finite) (h : ∀ r, OutSupp t (T r)) :
    opFunctional L (fun r => adj (T r)) = adj (opFunctional L T) :=
  (inSupp_opFunctional L fun r => (h r).adjoint).ext
    (outSupp_opFunctional L h).adjoint ht (fun i j _ => by
      simp only [mat_opFunctional, mat_adj]
      exact hL (fun r => mat (T r) j i))

end

/-! ## Differentiation -/

variable {a : ℝ}

def HasArrDerivAt (x : ℝ → Arr I) (x' : Arr I) (a : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun r => x r i) (x' i) a

def HasOpDerivAt (T : ℝ → Op I J) (T' : Op I J) (a : ℝ) : Prop :=
  ∀ x, HasArrDerivAt (fun r => T r x) (T' x) a

theorem darr_apply (x : ℝ → Arr I) (a i) : darr x a i = tdiff a (fun r => x r i) := rfl

theorem dop_apply (T : ℝ → Op I J) (a x) :
    dop T a x = darr (fun r => T r x) a := rfl

theorem mat_dop (T : ℝ → Op I J) (a j i) :
    mat (dop T a) j i = tdiff a (fun r => mat (T r) j i) := rfl

theorem tdiff_eq_of_hasDerivAt {f : Arr ℝ} {f' : ℂ} (h : HasDerivAt f f' a) :
    tdiff a f = f' :=
  (tdiff_eq h.differentiableAt).trans h.deriv

theorem hasDerivAt_tdiff {f : Arr ℝ} (h : DifferentiableAt ℝ f a) :
    HasDerivAt f (tdiff a f) a :=
  (tdiff_eq h).symm ▸ h.hasDerivAt

theorem tdiff_congr {f g : Arr ℝ} (h : f =ᶠ[𝓝 a] g) :
    tdiff a f = tdiff a g := by
  rw [← sub_eq_zero, ← map_sub]
  refine tdiff_eq_of_hasDerivAt ((hasDerivAt_const a (0 : ℂ)).congr_of_eventuallyEq ?_)
  exact h.mono fun _ e => sub_eq_zero.mpr e

section
variable {x y : ℝ → Arr I} {x' y' : Arr I} {T S : ℝ → Op I J} {T' S' : Op I J}

theorem darr_congr (h : x =ᶠ[𝓝 a] y) : darr x a = darr y a :=
  funext fun i => tdiff_congr (f := fun r => x r i) (g := fun r => y r i)
    (h.mono fun _ e => congrFun e i)

theorem dop_congr (h : T =ᶠ[𝓝 a] S) : dop T a = dop S a :=
  LinearMap.ext fun x => darr_congr (x := fun r => T r x) (y := fun r => S r x)
    (h.mono fun _ e => DFunLike.congr_fun e x)

theorem supported_darr (h : ∀ r, Supported s (x r)) (a) : Supported s (darr x a) :=
  supported_arrFunctional _ h

theorem inSupp_dop (h : ∀ r, InSupp s (T r)) (a) : InSupp s (dop T a) :=
  inSupp_opFunctional _ h

theorem outSupp_dop (h : ∀ r, OutSupp t (T r)) (a) : OutSupp t (dop T a) :=
  outSupp_opFunctional _ h

theorem box_dop (h : ∀ r, Box s t (T r)) (a) : Box s t (dop T a) :=
  box_opFunctional _ h

theorem ArrDiffAt.hasArrDerivAt (h : ArrDiffAt x a) : HasArrDerivAt x (darr x a) a :=
  fun i => hasDerivAt_tdiff (h i)

theorem HasArrDerivAt.arrDiffAt (h : HasArrDerivAt x x' a) : ArrDiffAt x a :=
  fun i => (h i).differentiableAt

theorem HasArrDerivAt.darr_eq (h : HasArrDerivAt x x' a) : darr x a = x' :=
  funext fun i => tdiff_eq_of_hasDerivAt (h i)

theorem OpDiffAt.hasOpDerivAt (h : OpDiffAt T a) : HasOpDerivAt T (dop T a) a :=
  fun x => ArrDiffAt.hasArrDerivAt (h x)

theorem HasOpDerivAt.opDiffAt (h : HasOpDerivAt T T' a) : OpDiffAt T a :=
  fun x => (h x).arrDiffAt

theorem HasOpDerivAt.dop_eq (h : HasOpDerivAt T T' a) : dop T a = T' :=
  LinearMap.ext fun x => (h x).darr_eq

theorem HasOpDerivAt.hasDerivAt_mat (h : HasOpDerivAt T T' a) (j i) :
    HasDerivAt (fun r => mat (T r) j i) (mat T' j i) a :=
  h _ _

theorem hasArrDerivAt_const (a) (v : Arr I) : HasArrDerivAt (fun _ => v) 0 a :=
  fun _ => hasDerivAt_const _ _

theorem HasArrDerivAt.add (hx : HasArrDerivAt x x' a) (hy : HasArrDerivAt y y' a) :
    HasArrDerivAt (x + y) (x' + y') a :=
  fun i => (hx i).add (hy i)

theorem HasArrDerivAt.sub (hx : HasArrDerivAt x x' a) (hy : HasArrDerivAt y y' a) :
    HasArrDerivAt (x - y) (x' - y') a :=
  fun i => (hx i).sub (hy i)

theorem HasArrDerivAt.neg (hx : HasArrDerivAt x x' a) :
    HasArrDerivAt (-x) (-x') a :=
  fun i => (hx i).neg

theorem HasArrDerivAt.const_smul (hx : HasArrDerivAt x x' a) (c : ℂ) :
    HasArrDerivAt (c • x) (c • x') a :=
  fun i => (hx i).const_mul c

theorem HasArrDerivAt.smul (hx : HasArrDerivAt x x' a) {c : ℝ → ℂ} {c' : ℂ} (hc : HasDerivAt c c' a) :
    HasArrDerivAt (fun r => c r • x r) (c' • x a + c a • x') a :=
  fun i => hc.mul (hx i)

theorem hasOpDerivAt_const (a) (v : Op I J) : HasOpDerivAt (fun _ => v) 0 a :=
  fun _ _ => hasDerivAt_const _ _

theorem HasOpDerivAt.add (hx : HasOpDerivAt T T' a) (hy : HasOpDerivAt S S' a) :
    HasOpDerivAt (T + S) (T' + S') a :=
  fun x j => (hx x j).add (hy x j)

theorem HasOpDerivAt.sub (hx : HasOpDerivAt T T' a) (hy : HasOpDerivAt S S' a) :
    HasOpDerivAt (T - S) (T' - S') a :=
  fun x j => (hx x j).sub (hy x j)

theorem HasOpDerivAt.neg (hx : HasOpDerivAt T T' a) :
    HasOpDerivAt (-T) (-T') a :=
  fun x j => (hx x j).neg

theorem HasOpDerivAt.const_smul (hx : HasOpDerivAt T T' a) (c : ℂ) :
    HasOpDerivAt (c • T) (c • T') a :=
  fun x j => (hx x j).const_mul c

theorem HasOpDerivAt.smul (hx : HasOpDerivAt T T' a) {c : ℝ → ℂ} {c' : ℂ} (hc : HasDerivAt c c' a) :
    HasOpDerivAt (fun r => c r • T r) (c' • T a + c a • T') a :=
  fun x j => hc.mul (hx x j)

theorem hasOpDerivAt_of_mat (hs : s.Finite) (hT : ∀ r, InSupp s (T r)) (hT' : InSupp s T')
    (h : ∀ j i, i ∈ s → HasDerivAt (fun r => mat (T r) j i) (mat T' j i) a) :
    HasOpDerivAt T T' a := by
  let := hs.fintype
  intro v j
  simp_rw [(hT _).apply_eq_sum v, hT'.apply_eq_sum v]
  exact HasDerivAt.fun_sum fun i _ => (h j i i.2).mul_const _

theorem opDiffAt_of_mat (hs : s.Finite) (hT : ∀ r, InSupp s (T r))
    (h : ∀ j i, i ∈ s → DifferentiableAt ℝ (fun r => mat (T r) j i) a) :
    OpDiffAt T a :=
  (hasOpDerivAt_of_mat hs hT (inSupp_dop hT a)
    (fun j i hi => hasDerivAt_tdiff (h j i hi))).opDiffAt

theorem dop_adj (ht : t.Finite) (h : ∀ r, OutSupp t (T r)) (a) :
    dop (fun r => adj (T r)) a = adj (dop T a) :=
  opFunctional_adj _ (tdiff_star _) ht h

theorem HasOpDerivAt.adjoint (hT : HasOpDerivAt T T' a)
    (ht : t.Finite) (h : ∀ r, OutSupp t (T r)) :
    HasOpDerivAt (fun r => adj (T r)) (adj T') a := by
  have h' : OutSupp t T' := hT.dop_eq ▸ outSupp_dop h a
  refine hasOpDerivAt_of_mat ht (fun r => (h r).adjoint) h'.adjoint ?_
  simp_rw [mat_adj]
  exact fun i j _ => (hT.hasDerivAt_mat j i).star

theorem OpDiffAt.adjoint (hT : OpDiffAt T a) (ht : t.Finite) (h : ∀ r, OutSupp t (T r)) :
    OpDiffAt (fun r => adj (T r)) a :=
  (hT.hasOpDerivAt.adjoint ht h).opDiffAt

theorem HasOpDerivAt.apply (hT : HasOpDerivAt T T' a) (hx : HasArrDerivAt x x' a)
    (hs : s.Finite) (h : (∀ r, InSupp s (T r)) ∨ ∀ r, Supported s (x r)) :
    HasArrDerivAt (fun r => T r (x r)) (T' (x a) + T a x') a := by
  let := hs.fintype
  intro j
  have e : (fun r => T r (x r) j) = fun r => ∑ i : s, mat (T r) j i * x r i :=
    funext fun r => apply_eq_sum (h.imp (· r) (· r)) _
  have h1 : InSupp s T' ∨ Supported s (x a) :=
    h.imp (fun h => hT.dop_eq ▸ inSupp_dop h a) (· a)
  have h2 : InSupp s (T a) ∨ Supported s x' :=
    h.imp (· a) (fun h => hx.darr_eq ▸ supported_darr h a)
  rw [e, Pi.add_apply, apply_eq_sum h1, apply_eq_sum h2, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hT.hasDerivAt_mat j i).mul (hx i)

theorem OpDiffAt.apply (hT : OpDiffAt T a) (hx : ArrDiffAt x a)
    (hs : s.Finite) (h : (∀ r, InSupp s (T r)) ∨ ∀ r, Supported s (x r)) :
    ArrDiffAt (fun r => T r (x r)) a :=
  (hT.hasOpDerivAt.apply hx.hasArrDerivAt hs h).arrDiffAt

theorem darr_apply_op (hT : OpDiffAt T a) (hx : ArrDiffAt x a)
    (hs : s.Finite) (h : (∀ r, InSupp s (T r)) ∨ ∀ r, Supported s (x r)) :
    darr (fun r => T r (x r)) a = dop T a (x a) + T a (darr x a) :=
  (hT.hasOpDerivAt.apply hx.hasArrDerivAt hs h).darr_eq

variable {U : ℝ → Op J K} {U' : Op J K}

theorem HasOpDerivAt.comp (hU : HasOpDerivAt U U' a) (hT : HasOpDerivAt T T' a)
    (ht : t.Finite) (h : (∀ r, InSupp t (U r)) ∨ ∀ r, OutSupp t (T r)) :
    HasOpDerivAt (fun r => U r ∘ₗ T r) (U' ∘ₗ T a + U a ∘ₗ T') a :=
  fun x => hU.apply (hT x) ht (h.imp_right fun h r => (h r).write _)

theorem OpDiffAt.comp (hU : OpDiffAt U a) (hT : OpDiffAt T a)
    (ht : t.Finite) (h : (∀ r, InSupp t (U r)) ∨ ∀ r, OutSupp t (T r)) :
    OpDiffAt (fun r => U r ∘ₗ T r) a :=
  (hU.hasOpDerivAt.comp hT.hasOpDerivAt ht h).opDiffAt

theorem dop_comp (hU : OpDiffAt U a) (hT : OpDiffAt T a)
    (ht : t.Finite) (h : (∀ r, InSupp t (U r)) ∨ ∀ r, OutSupp t (T r)) :
    dop (fun r => U r ∘ₗ T r) a = dop U a ∘ₗ T a + U a ∘ₗ dop T a :=
  (hU.hasOpDerivAt.comp hT.hasOpDerivAt ht h).dop_eq

end

/-! ## Interval integrals -/

variable {b : ℝ}

theorem hinterval_eq {f : Arr ℝ} (h : IntervalIntegrable f volume a b) :
    hinterval a b f = ∫ r in a..b, f r := by
  rw [hinterval, LinearMap.sub_apply, hintegral_eq _ h.1, hintegral_eq _ h.2]
  rfl

theorem hinterval_star (a b : ℝ) (f : Arr ℝ) :
    hinterval a b (star f) = star (hinterval a b f) := by
  rw [hinterval, LinearMap.sub_apply, LinearMap.sub_apply, hintegral_star,
    hintegral_star, star_sub]

theorem hinterval_congr {f g : Arr ℝ} (h : Set.EqOn f g (Set.uIcc a b)) :
    hinterval a b f = hinterval a b g := by
  rw [← sub_eq_zero, ← map_sub]
  have hc : ContinuousOn (f - g) (Set.uIcc a b) :=
    continuousOn_const (c := (0 : ℂ)) |>.congr fun _ hr => sub_eq_zero.mpr (h hr)
  rw [hinterval_eq hc.intervalIntegrable, intervalIntegral.integral_congr
    (f := f - g) (g := fun _ => 0) (fun _ hr => sub_eq_zero.mpr (h hr)),
    intervalIntegral.integral_zero]

theorem arrInt_apply (a b : ℝ) (x : ℝ → Arr I) (i) :
    arrInt a b x i = hinterval a b (fun r => x r i) := rfl

theorem opInt_apply (a b : ℝ) (T : ℝ → Op I J) (v) :
    opInt a b T v = arrInt a b (fun r => T r v) := rfl

theorem mat_opInt (a b : ℝ) (T : ℝ → Op I J) (j i) :
    mat (opInt a b T) j i = hinterval a b (fun r => mat (T r) j i) := rfl

section
variable {x y : ℝ → Arr I} {T S : ℝ → Op I J}

theorem arrInt_congr (h : Set.EqOn x y (Set.uIcc a b)) : arrInt a b x = arrInt a b y :=
  funext fun i => hinterval_congr (f := fun r => x r i) (g := fun r => y r i)
    (fun _ hr => congrFun (h hr) i)

theorem opInt_congr (h : Set.EqOn T S (Set.uIcc a b)) : opInt a b T = opInt a b S :=
  LinearMap.ext fun x => arrInt_congr (x := fun r => T r x) (y := fun r => S r x)
    (fun _ hr => DFunLike.congr_fun (h hr) x)

theorem supported_arrInt (h : ∀ r, Supported s (x r)) (a b) : Supported s (arrInt a b x) :=
  supported_arrFunctional _ h

theorem inSupp_opInt (h : ∀ r, InSupp s (T r)) (a b) : InSupp s (opInt a b T) :=
  inSupp_opFunctional _ h

theorem outSupp_opInt (h : ∀ r, OutSupp t (T r)) (a b) : OutSupp t (opInt a b T) :=
  outSupp_opFunctional _ h

theorem box_opInt (h : ∀ r, Box s t (T r)) (a b) : Box s t (opInt a b T) :=
  box_opFunctional _ h

theorem hinterval_eq_sub {f f' : Arr ℝ}
    (h : ∀ r ∈ Set.uIcc a b, HasDerivAt f (f' r) r)
    (hc : IntervalIntegrable f' volume a b) :
    hinterval a b f' = f b - f a :=
  (hinterval_eq hc).trans (intervalIntegral.integral_eq_sub_of_hasDerivAt h hc)

theorem arrInt_eq_sub (h : ∀ r ∈ Set.uIcc a b, HasArrDerivAt x (y r) r)
    (hc : ∀ i, IntervalIntegrable (fun r => y r i) volume a b) :
    arrInt a b y = x b - x a :=
  funext fun i => hinterval_eq_sub (fun r hr => h r hr i) (hc i)

theorem opInt_eq_sub (h : ∀ r ∈ Set.uIcc a b, HasOpDerivAt T (S r) r)
    (hc : ∀ v j, IntervalIntegrable (fun r => S r v j) volume a b) :
    opInt a b S = T b - T a :=
  LinearMap.ext fun v => arrInt_eq_sub (fun r hr => h r hr v) (hc v)

variable {p : Set ℝ} [hp : p.OrdConnected]

theorem hasDerivAt_hinterval {f : Arr ℝ}
    (h : ContinuousOn f p) (ha : a ∈ p) (hb : p ∈ 𝓝 b) :
    HasDerivAt (fun r => hinterval a r f) (f b) b := by
  have hi r (hr : r ∈ p) : IntervalIntegrable f volume a r :=
    (h.mono (hp.uIcc_subset ha hr)).intervalIntegrable
  exact (intervalIntegral.integral_hasDerivAt_right (hi b (mem_of_mem_nhds hb))
    ((h.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior b
      (mem_interior_iff_mem_nhds.mpr hb)) (h.continuousAt hb)).congr_of_eventuallyEq
    (eventually_mem_set.mpr hb |>.mono fun r hr => hinterval_eq (hi r hr))

theorem hasArrDerivAt_arrInt (h : ∀ i, ContinuousOn (fun r => x r i) p)
    (ha : a ∈ p) (hb : p ∈ 𝓝 b) :
    HasArrDerivAt (fun r => arrInt a r x) (x b) b :=
  fun i => hasDerivAt_hinterval (h i) ha hb

theorem hasOpDerivAt_opInt (h : ∀ v j, ContinuousOn (fun r => T r v j) p)
    (ha : a ∈ p) (hb : p ∈ 𝓝 b) :
    HasOpDerivAt (fun r => opInt a r T) (T b) b :=
  fun v => hasArrDerivAt_arrInt (h v) ha hb

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
