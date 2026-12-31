module

public import Mathlib.Topology.Algebra.Group.Units

public import OAI.Probability.Langlands.CovarianceProducts
public import OAI.Analysis.Langlands.Scale
public import OAI.NumberTheory.Langlands.UFrame.Hyper
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Norm budgets and growth control on covariances

Power estimates for sequences, including matrices in Frobenius norm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Analysis.Langlands

open Filter Topology
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {Ω : Type*} {U : UFrame Ω}

lemma limited_of_limit {x : Ω → ℝ} {z : ℝ} (h : Tendsto x U.f (𝓝 z)) :
    Limited (U.cls x) := by
  obtain ⟨n,hn⟩ := exists_nat_gt |z|
  rw [limited_iff]
  refine ⟨n, ?_⟩
  ultra
  exact h.abs.eventually (ge_mem_nhds hn)

lemma limited_std (U : UFrame Ω) (x : ℝ) : Limited (U.std x) :=
  limited_of_limit tendsto_const_nhds

/-- `Budget s`: moderate norm with respect to scale s. -/
def Budget {X : Type*} [SeminormedAddCommGroup X] (s : U.H ℝ) (x : Ω → X) : Prop :=
  Moderate s (U.cls fun w => ‖x w‖)

variable {s : U.H ℝ}
variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
variable {x y : Ω → X}

lemma Budget.norm (hx : Budget s x) : Moderate s (U.cls fun w => ‖x w‖) := hx

lemma Budget.congr (hx : Budget s x) (e : x =ᶠ[U.f] y) : Budget s y := by
  have H : (U.cls fun w => ‖x w‖) = U.cls fun w => ‖y w‖ := by
    ultra; filter_upwards [e]; exact fun _ => congrArg _
  rwa [Budget, ←H]

lemma Budget.mono {s' : U.H ℝ} (hx : Budget s x) (hs : Moderate s' s) :
    Budget s' x := hs.trans hx

lemma Budget.bound {a : U.H ℝ} (h : Moderate s a)
    (hx : U.cls (fun w => ‖x w‖) ≤ a) : Budget s x :=
  h.of_le (by ultra with i; exact norm_nonneg _) hx

lemma Budget.of_limit {z : X} (h : Tendsto x U.f (𝓝 z)) : Budget s x :=
  (limited_of_limit h.norm).moderate

lemma Budget.const (z : X) : Budget s (fun _ => z) := .of_limit tendsto_const_nhds

lemma budget_real {r : Ω → ℝ} : Budget s r ↔ Moderate s (U.cls r) := by
  rw [←moderate_abs, Budget]
  rfl

lemma Budget.neg (hx : Budget s x) : Budget s fun i => -x i := by
  simpa only [Budget, norm_neg] using hx

lemma Budget.add (hx : Budget s x) (hy : Budget s y) :
    Budget s fun i => x i + y i := by
  refine .bound (hx.norm.add hy.norm) ?_
  ultra with i
  exact norm_add_le ..

lemma Budget.sub (hx : Budget s x) (hy : Budget s y) :
    Budget s fun i => x i - y i := by simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Budget.sum {I : Type*} {f : I → Ω → X} {t : Finset I}
    (h : ∀ i ∈ t, Budget s (f i)) :
    Budget s fun w => ∑ i ∈ t, f i w := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction f (Budget s) (fun _ _ => Budget.add) (Budget.const 0) h

lemma Budget.clm [NormedSpace ℝ X] [NormedSpace ℝ Y]
    (hx : Budget s x) (L : X →L[ℝ] Y) :
    Budget s fun i => L (x i) := by
  refine .bound ((limited_std U ‖L‖).moderate.mul hx.norm) ?_
  ultra with i
  exact L.le_opNorm _

lemma Budget.mul {R : Type*} [SeminormedRing R] {x y : Ω → R}
    (hx : Budget s x) (hy : Budget s y) :
    Budget s fun i => x i * y i := by
  refine .bound (hx.norm.mul hy.norm) ?_
  ultra with i
  exact norm_mul_le ..

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable {A : Ω → Matrix I J ℂ}

lemma Budget.mmul (h : Budget s A) {B : Ω → Matrix J K ℂ} (g : Budget s B) :
    Budget s fun w => A w * B w := by
  refine .bound (h.norm.mul g.norm) ?_
  ultra with i
  exact Matrix.frobenius_norm_mul ..

lemma Budget.entry (h : Budget s A) (i j) : Budget s fun w => A w i j := by
  let L : Matrix I J ℂ →ₗ[ℝ] ℂ := {
    toFun x := x i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact h.clm L.toContinuousLinearMap

lemma budget_matrix : Budget s A ↔ ∀ i j, Budget s fun w => A w i j := by
  classical
  refine ⟨fun h => h.entry, fun h => ?_⟩
  let f : I → J → Ω → Matrix I J ℂ := fun i j w => Matrix.single i j (A w i j)
  have e : A = fun w => ∑ i, ∑ j, f i j w :=
    funext fun w => Matrix.matrix_eq_sum_single (A w)
  rw [e]
  apply Budget.sum (f := fun i w => ∑ j, f i j w)
  intro i _
  apply Budget.sum (f := f i)
  intro j _
  let L : ℂ →ₗ[ℝ] Matrix I J ℂ := Matrix.singleLinearMap ℝ i j
  exact (h i j).clm L.toContinuousLinearMap

open _root_.Matrix

lemma Budget.star (h : Budget s A) : Budget s fun w => (A w)ᴴ := by
  simpa only [Budget, Matrix.frobenius_norm_conjTranspose] using h

lemma Budget.prod {L : Type*} [Fintype L] {B : Ω → Matrix K L ℂ}
    (h : Budget s A) (g : Budget s B) :
    Budget s fun w => Matrix.fromBlocks (A w) 0 0 (B w) := by
  rw [budget_matrix]
  rintro (i|i) (j|j)
  · exact h.entry ..
  · exact Budget.const _
  · exact Budget.const _
  · exact g.entry ..

lemma budget_diagonal [DecidableEq I] {x : Ω → I → ℂ}
    (h : ∀ i, Budget s fun w => x w i) :
    Budget s fun w => diagonal (x w) := by
  rw [budget_matrix]
  intro i j
  by_cases e : i = j
  · simpa only [e, diagonal_apply_eq] using h j
  · simpa only [diagonal_apply_ne _ e] using (Budget.const (s := s) (0 : ℂ))

end OAI.NumberTheory.Langlands.BlochKato.Cal

/-! ## Covariances -/

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open Probability.Langlands.Cov Filter Topology _root_.Matrix
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {Ω : Type} {U : UFrame Ω}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Matrix and inverse both within budget. -/
def Safe (s : U.H ℝ) (F : Ω → Frame I) : Prop :=
  Budget s (fun w => (F w).val) ∧ Budget s (fun w => (F w)⁻¹.val)

/-- Covariance and inverse both within budget. -/
def Tame (s : U.H ℝ) (Q : Ω → Point I) : Prop :=
  Safe s (fun w => (Q w).unit)

/- For matrix manipulations use inverse as unit rather than matrix inverse. -/

variable {s : U.H ℝ} {F G : Ω → Frame I} {Q : Ω → Point I}

lemma Safe.const (A : Frame I) : Safe s fun _ => A :=
  ⟨Budget.const _, Budget.const _⟩

lemma Safe.mul (h : Safe s F) (g : Safe s G) : Safe s fun w => F w * G w := by
  refine ⟨h.1.mmul g.1, ?_⟩
  simpa only [_root_.mul_inv_rev, Units.val_mul] using g.2.mmul h.2

lemma Safe.inv (h : Safe s F) : Safe s fun w => (F w)⁻¹ := ⟨h.2, h.1⟩

lemma Safe.star (h : Safe s F) : Safe s fun w => star (F w) := ⟨h.1.star, h.2.star⟩

lemma Tame.const (P : Point I) : Tame s fun _ => P := Safe.const _

lemma Tame.act (h : Tame s Q) (f : Safe s F) :
    Tame s fun w => F w • Q w := by
  have e : (fun w => (F w • Q w).unit) = (fun w => F w * (Q w).unit * star (F w)) :=
    funext fun _ => Units.ext rfl
  rw [Tame, e]
  exact (f.mul h).mul f.star

lemma Safe.actOne (f : Safe s F) : Tame s fun w => F w • (1 : Point I) := (Tame.const _).act f

lemma Safe.prod (h : Safe s F) {G : Ω → Frame J} (g : Safe s G) :
    Safe s fun w => (F w).prod (G w) :=
  ⟨h.1.prod g.1, h.2.prod g.2⟩

lemma Tame.prod (h : Tame s Q) {R : Ω → Point J} (g : Tame s R) :
    Tame s fun w => (Q w).prod (R w) := by
  have e : (fun w => ((Q w).prod (R w)).unit) =
      (fun w => (Q w).unit.prod (R w).unit) :=
    funext fun _ => Units.ext rfl
  rw [Tame, e]
  exact Safe.prod h g

lemma Safe.of_limit (A : Frame I) (h : Tendsto F U.f (𝓝 A)) : Safe s F :=
  ⟨Budget.of_limit ((Units.continuous_val.tendsto _).comp h),
   Budget.of_limit ((Units.continuous_val.tendsto _).comp h.inv)⟩

lemma Tame.of_limit (P : Point I) (h : Tendsto Q U.f (𝓝 P)) : Tame s Q := by
  apply Safe.of_limit P.unit
  apply Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr
  exact (Point.continuous_val.tendsto _).comp h

end OAI.NumberTheory.Langlands.BlochKato.Cal
