module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjStatic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Adj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import Mathlib.Analysis.Calculus.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjStaticProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Tilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchFlat

/-! ADc3. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Implant

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

/-!
# Scalar and vector adjoint on harmonic conformal patches

For symmetry breaking in the insertion step (ADc3).

We use a scalar Hessian equation and an elementary integrability
identity: skew after differentiating, eliminate the unknown Hessian.
At a point of simple spectrum of the coefficient matrix this kills
the scalar. For the vector part we explicitly integrate the Euclidean
conformal Killing equation.
-/

section

open Constraint _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

local notation "ι" => Fin 3

abbrev Field := V 3 → ℝ

variable {U : Set (V 3)} {x : V 3} {w P : Field} {y : Source}

/-! ## Elementary derivative steps -/

def δ (i j : ι) : ℝ := if i = j then 1 else 0

lemma δ_symm (i j : ι) : δ i j = δ j i := by simp [δ, eq_comm]

structure Has (i : ι) (x : V 3) (f : Field) (a : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  pd_eq : pd i f x = a

namespace Has
variable {i : ι} {f g : Field} {a b : ℝ}

lemma add (h : Has i x f a) (k : Has i x g b) :
    Has i x (fun z => f z + g z) (a + b) :=
  ⟨h.diff.add k.diff, by rw [pd_fun_add h.diff k.diff, h.pd_eq, k.pd_eq]⟩

lemma sub (h : Has i x f a) (k : Has i x g b) :
    Has i x (fun z => f z - g z) (a - b) :=
  ⟨h.diff.sub k.diff, by rw [pd_fun_sub h.diff k.diff, h.pd_eq, k.pd_eq]⟩

lemma mul (h : Has i x f a) (k : Has i x g b) :
    Has i x (fun z => f z * g z) (a * g x + f x * b) :=
  ⟨h.diff.mul k.diff, by rw [pd_fun_mul h.diff k.diff, h.pd_eq, k.pd_eq]⟩

lemma scale (h : Has i x f a) (b : ℝ) :
    Has i x (fun z => b * f z) (b * a) :=
  ⟨h.diff.const_mul b, by rw [pd_const_mul, h.pd_eq]⟩

lemma unique (h : Has i x f a) (k : Has i x g b)
    (e : f =ᶠ[𝓝 x] g) : a = b := by rw [← h.pd_eq, e.pd_eq, k.pd_eq]

lemma zero (h : Has i x f a) (e : f =ᶠ[𝓝 x] 0) : a = 0 := by
  rw [← h.pd_eq, e.pd_eq, pd_zero]

lemma proj (j : ι) : Has i x (fun z => z j) (δ j i) :=
  ⟨differentiableAt_apply j x, pd_proj j⟩

end Has

lemma has (i : ι) (h : ContDiffAt ℝ ∞ w x) : Has i x w (pd i w x) :=
  ⟨h.differentiableAt (by decide), rfl⟩

lemma constant (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ x ∈ U, ∀ i, Has i x w 0) : ∃ c, ∀ x ∈ U, w x = c := by
  refine ho.exists_is_const_of_fderiv_eq_zero hc
    (fun _ hx => (h _ hx 0).diff.differentiableWithinAt) ?_
  intro x hx
  refine ContinuousLinearMap.ext fun z => ?_
  rw [fderiv_apply_eq_sum_pd]
  simp [fun i => (h _ hx i).pd_eq]

lemma third (h : ContDiffAt ℝ ∞ w x) (i j k : ι) :
    pd k (pd i (pd j w)) x = pd i (pd k (pd j w)) x :=
  pd_comm (h.pd j (by decide)) k i

/-! ## The equations -/

def lap (w : Field) : Field := fun x => ∑ i, pd i (pd i w) x

structure Regular (w : Field) (x : V 3) : Prop where
  pos : 0 < w x
  cd : ContDiffAt ℝ ∞ w x
  lap : lap w x = 0

lemma cd_data {k : ℕ∞ω} (h : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (Static.data w) x :=
  ((h.pow _).smul contDiffAt_const).prodMk contDiffAt_const

lemma det_data (h : 0 < w x) : 0 < (Static.data w x).1.det := by
  simp only [Static.data, Matrix.det_smul, Matrix.det_one]; positivity

def S (w P : Field) : Field := fun x => ∑ i, pd i w x * pd i P x

def Hess (w P : Field) (i j : ι) : Field :=
  fun x => w x * pd i (pd j P) x - 3 * (pd i w x * pd j P x)

structure Scalar (U : Set (V 3)) (w P : Field) : Prop where
  op : IsOpen U
  reg {x : V 3} : x ∈ U → Regular w x
  cd {x : V 3} : x ∈ U → ContDiffAt ℝ ∞ P x
  eq {x : V 3} : x ∈ U → ∀ i j, Hess w P i j x + Hess P w i j x +
    (2 * δ i j) * S w P x = 0

structure Shift (U : Set (V 3)) (w L : Field) (X : ι → Field) : Prop where
  op : IsOpen U
  cL {x : V 3} : x ∈ U → ContDiffAt ℝ ∞ L x
  cX {x : V 3} : x ∈ U → ∀ i, ContDiffAt ℝ ∞ (X i) x
  conf {x : V 3} : x ∈ U → ∀ i j, pd i (X j) x + pd j (X i) x = (2 * δ i j) * L x
  fix {x : V 3} : x ∈ U → w x * L x + 2 * (∑ i, X i x * pd i w x) = 0

lemma equations [Change.API] [Static.API] (ho : IsOpen U) (r : ∀ x ∈ U, Regular w x)
    (h : AdjKernel 0 (Static.data w) y U) :
    Scalar U w (Static.p w y) ∧
    Shift U w (Static.factor (Static.shift w y)) (fun i x => Static.shift w y x i) := by

  have cy {x : V 3} (hx : x ∈ U) : ContDiffAt ℝ ∞ y x := contDiffAt_infty.mpr fun k =>
    (Adj.boot (k := k) h ho hx ((cd_data (r _ hx).cd).of_le
      (WithTop.coe_le_coe.mpr le_top)) (det_data (r _ hx).pos)).of_le
        le_self_add
  have v {x : V 3} (hx : x ∈ U) : ContDiffAt ℝ ∞ (Static.shift w y) x :=
    (((r _ hx).cd.pow _).inv (pow_ne_zero _ (r _ hx).pos.ne')).smul (cy hx).snd
  have eq {x : V 3} (hx : x ∈ U) := (Static.API.equations ho hx (r _ hx).pos
    ((r _ hx).cd.of_le (by decide)) (r _ hx).lap h).2.2.2
  refine ⟨⟨ho, r _, fun hx => ((r _ hx).cd.pow _).mul (cy hx).fst, ?_⟩, ⟨ho, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx i j
    have e := (eq hx).1 i j
    unfold Hess S δ
    split_ifs at * <;> linear_combination e
  · intro x hx
    exact (ContDiffAt.sum fun i _ => contDiffAt_pi.mp ((v hx).pd (m := ∞) i le_rfl) i).div_const _
  · exact fun hx i => contDiffAt_pi.mp (v hx) i
  · intro x hx i j
    have d := (v hx).differentiableAt (by decide)
    rw [pd_apply d, pd_apply d, (eq hx).2.1]
    unfold δ
    split <;> ring
  · intro x hx
    have e := (eq hx).2.2
    rw [fderiv_apply_eq_sum_pd] at e
    simp only [smul_eq_mul] at e
    linear_combination 2 * e

/-! ## Scalar integrability -/

def gap (w P : Field) (i : ι) : Field := fun x => w x * pd i P x - P x * pd i w x

def A (w : Field) := Hess w w

lemma cd_Hess (h : ContDiffAt ℝ ∞ w x) (g : ContDiffAt ℝ ∞ P x) (i j : ι) :
    ContDiffAt ℝ ∞ (Hess w P i j) x :=
  (h.mul ((g.pd (m := ∞) j le_rfl).pd i le_rfl)).sub
    (contDiffAt_const.mul ((h.pd i le_rfl).mul (g.pd j le_rfl)))

lemma skew_Hess (h : ContDiffAt ℝ ∞ w x) (g : ContDiffAt ℝ ∞ P x) (i j k : ι) :
    pd k (Hess w P i j) x - pd i (Hess w P k j) x =
      4 * (pd k w x * pd i (pd j P) x - pd i w x * pd k (pd j P) x) := by
  unfold Hess
  have d (i k : ι) := (((has k h).mul (has k ((g.pd (m := ∞) j le_rfl).pd i le_rfl))).sub
    (((has k (h.pd i le_rfl)).mul (has k (g.pd j le_rfl))).scale 3)).pd_eq
  rw [d, d, third g, pd_comm (h.of_le (by decide)) k i]
  ring

namespace Scalar
variable (h : Scalar U w P)
include h

lemma obstruction (hx : x ∈ U) (i j k : ι) :
    let B := fun k => w x ^ 2 * pd k (S w P) x / 2 - 2 * w x * pd k w x * S w P x
    gap w P k x * A w i j x + δ i j * B k =
      gap w P i x * A w k j x + δ k j * B i := by
  have f := (h.reg hx).cd
  have g := h.cd hx
  have c : ContDiffAt ℝ ∞ (S w P) x :=
    .sum fun i _ => (f.pd i le_rfl).mul (g.pd i le_rfl)
  have e (i k : ι) := (((has k (cd_Hess f g i j)).add (has k (cd_Hess g f i j))).add
    ((has k c).scale (2*δ i j))).zero
      ((h.op.eventually_mem hx).mono fun _ hz => h.eq hz i j)
  have o := skew_Hess f g i j k
  have s := skew_Hess g f i j k
  have u := h.eq hx i j
  have v := h.eq hx k j
  dsimp [gap, A, Hess]
  unfold Hess at u v
  linear_combination (w x ^ 2 / 4) * (e i k - e k i - o - s)
    - w x * pd k w x * u + w x * pd i w x * v

variable {i j k : ι}

lemma row (hx : x ∈ U) (ik : i ≠ k) (jk : j ≠ k) :
    gap w P k x * (A w i i x - A w j j x) =
      gap w P i x * A w k i x - gap w P j x * A w k j x := by
  have a := h.obstruction hx i i k
  have b := h.obstruction hx j j k
  simp [δ, ik.symm, jk.symm] at a b
  linear_combination a - b

lemma cross (hx : x ∈ U) (ij : i ≠ j) (kj : k ≠ j) :
    gap w P k x * A w i j x = gap w P i x * A w k j x := by
  simpa [δ, ij, kj] using h.obstruction hx i j k

end Scalar

def Simple (w : Field) (x : V 3) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → A w i j x = 0 ∧ A w i i x ≠ A w j j x

lemma others : ∀ k : ι, ∃ i j : ι, i ≠ k ∧ j ≠ k ∧ i ≠ j := by decide

namespace Scalar
variable (h : Scalar U w P) (hx : x ∈ U) (s : Simple w x)
include h hx s

lemma gap_zero (k : ι) : gap w P k x = 0 := by
  obtain ⟨i, j, ik, jk, ij⟩ := others k
  have e := h.row hx ik jk
  rw [(s ik.symm).1, (s jk.symm).1, mul_zero, mul_zero, sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (s ij).2)

lemma gap_pd_zero (l k : ι) : pd l (gap w P k) x = 0 := by
  obtain ⟨i, j, ik, jk, ij⟩ := others k
  have f := (h.reg hx).cd
  have g := h.cd hx
  have c (t : ι) : ContDiffAt ℝ ∞ (gap w P t) x :=
    (f.mul (g.pd t le_rfl)).sub (g.mul (f.pd t le_rfl))
  have a (i j : ι) : ContDiffAt ℝ ∞ (A w i j) x := cd_Hess f f i j
  have d := ((has l (c k)).mul ((has l (a i i)).sub (has l (a j j)))).unique
    (((has l (c i)).mul (has l (a k i))).sub ((has l (c j)).mul (has l (a k j))))
    ((h.op.eventually_mem hx).mono fun _ hz => h.row hz ik jk)
  simpa [(s ik.symm).1, (s jk.symm).1, h.gap_zero hx s,
    sub_ne_zero.mpr (s ij).2] using d

lemma zero : P x = 0 := by
  have f := (h.reg hx).cd
  have g := h.cd hx
  have d (i : ι) : P x * A w i i x = -w x * S w P x := by
    have a := h.gap_zero hx s i
    have b := h.gap_pd_zero hx s i i
    have e := h.eq hx i i
    unfold gap at a b
    rw [(((has i f).mul (has i (g.pd i le_rfl))).sub
      ((has i g).mul (has i (f.pd i le_rfl)))).pd_eq] at b
    simp [Hess, δ] at e
    unfold A Hess
    linear_combination w x / 2 * (e - b) + 3 * pd i w x * a

  by_contra n
  exact (s (by decide : (0 : ι) ≠ 1)).2 (mul_left_cancel₀ n ((d 0).trans (d 1).symm))

lemma pd_zero (k : ι) : pd k P x = 0 := by
  simpa [gap, h.zero hx s, (h.reg hx).pos.ne'] using h.gap_zero hx s k

end Scalar

/-! ## Euclidean conformal Killing fields -/

namespace Shift
variable {L : Field} {X : ι → Field} (h : Shift U w L X)
include h

lemma prolong (hx : x ∈ U) (i j k : ι) :
    pd i (pd j (X k)) x =
      δ i k * pd j L x + δ j k * pd i L x - δ i j * pd k L x := by
  have e (i j k : ι) := ((has i ((h.cX hx k).pd j le_rfl)).add
    (has i ((h.cX hx j).pd k le_rfl))).unique
    ((has i (h.cL hx)).scale (2 * δ j k))
    ((h.op.eventually_mem hx).mono fun _ hz => h.conf hz j k)
  have c (k : ι) := pd_comm ((h.cX hx k).of_le (by decide))
  linear_combination
    (e i j k + e j i k - e k i j + c k i j - c j i k - c i j k) / 2

lemma L_flat (hx : x ∈ U) (i j : ι) : pd i (pd j L) x = 0 := by
  have pair (i j k : ι) (ik : i ≠ k) (jk : j ≠ k) :
      pd i (pd j L) x + δ i j * pd k (pd k L) x = 0 := by
    have d (l i : ι) :=
      (has l (((h.cX hx k).pd (m := ∞) j le_rfl).pd i le_rfl)).unique
        ((((has l ((h.cL hx).pd j le_rfl)).scale (δ i k)).add
          ((has l ((h.cL hx).pd i le_rfl)).scale (δ j k))).sub
          ((has l ((h.cL hx).pd k le_rfl)).scale (δ i j)))
        ((h.op.eventually_mem hx).mono fun _ hz => h.prolong hz i j k)
    have e := third (h.cX hx k) k j i
    rw [d, d] at e
    simp [δ, jk, ik, jk.symm] at e ⊢
    linear_combination e
  have p (i j : ι) (ij : i ≠ j) : pd i (pd i L) x + pd j (pd j L) x = 0 := by
    simpa [δ] using pair i i j ij ij
  by_cases ij : i = j
  · subst j
    obtain ⟨j, k, ji, ki, jk⟩ := others i
    linear_combination (p j i ji + p k i ki - p j k jk) / 2
  · obtain ⟨k, ik, jk⟩ := (by decide : ∀ i j : ι, ∃ k, i ≠ k ∧ j ≠ k) i j
    simpa [δ, ij] using pair i j k ik jk

end Shift

lemma dot_has (i : ι) (x v : V 3) : Has i x (fun z => v ⬝ᵥ z) (v i) := by
  refine ⟨?_, ?_⟩
  · unfold dotProduct
    fun_prop
  · unfold dotProduct
    rw [pd_fun_sum (by intros; fun_prop)]
    simp [pd_const_mul, pd_proj]

lemma sq_has (i : ι) (x : V 3) : Has i x (fun z => z ⬝ᵥ z) (2 * x i) := by
  refine ⟨?_, ?_⟩
  · unfold dotProduct
    fun_prop
  · unfold dotProduct
    rw [pd_fun_sum (by intros; fun_prop)]
    simp [pd_fun_mul (differentiableAt_apply _ _) (differentiableAt_apply _ _),
      pd_proj, Finset.sum_add_distrib, two_mul]

lemma Has.of_eq {i : ι} {a b : ℝ} (h : Has i x w a) (e : a = b) :
    Has i x w b := e ▸ h

namespace Shift
variable {L : Field} {X : ι → Field} (h : Shift U w L X)
include h

lemma polynomial (conn : IsConnected U) :
    ∃ (a : ℝ) (b : V 3) (R : ι → V 3) (c : V 3),
      (∀ i j, R i j + R j i = 0) ∧
      ∀ x ∈ U, L x = a + b ⬝ᵥ x ∧
        ∀ j, X j x = c j + L x * x j + R j ⬝ᵥ x - (b j/2) * (x ⬝ᵥ x) := by

  choose b be using fun j => constant h.op conn.2 fun x hx i =>
    (has i ((h.cL hx).pd j le_rfl)).of_eq (h.L_flat hx i j)
  have d {x} (hx : x ∈ U) (i : ι) := (has i (h.cL hx)).of_eq (be i x hx)
  obtain ⟨a, ae⟩ := constant h.op conn.2 fun x hx i =>
    ((d hx i).sub (dot_has i x b)).of_eq (sub_self _)
  choose R re using fun j i => constant h.op conn.2 fun x hx k =>
    ((((has k ((h.cX hx j).pd i le_rfl)).sub ((d hx k).scale (δ j i))).sub
      ((Has.proj j).scale (b i))).add ((Has.proj i).scale (b j))).of_eq (by
        rw [h.prolong hx, δ_symm j i, δ_symm j k, δ_symm i k, be _ _ hx, be _ _ hx, be _ _ hx]
        ring)
  choose c ce using fun j => constant h.op conn.2 fun x hx i =>
    ((((has i (h.cX hx j)).sub ((d hx i).mul (Has.proj j))).sub (dot_has i x (R j))).add
      ((sq_has i x).scale (b j/2))).of_eq (by rw [← re j i x hx]; ring)
  refine ⟨a, b, R, c, ?_, fun x hx => ⟨by rw [← ae x hx]; ring, fun j => ?_⟩⟩
  · obtain ⟨x, hx⟩ := conn.1
    intro i j
    rw [← re i j x hx, ← re j i x hx, δ_symm j i]
    linear_combination h.conf hx i j
  · rw [← ce j x hx]; ring

end Shift

/-- Conclusion at simple spectrum in the absence of conformal shifts. -/
lemma vanish [Change.API] [Static.API] (ho : IsOpen U) (conn : IsPreconnected U)
    (r : ∀ x ∈ U, Regular w x) (hx : x ∈ U) (s : Simple w x)
    (no : ∀ L X, Shift U w L X → ∀ i, EqOn (X i) 0 U)
    (h : AdjKernel 0 (Static.data w) y U) : EqOn y 0 U := by
  obtain ⟨g, f⟩ := equations ho r h
  have v {z} (hz : z ∈ U) (i : ι) : (y z).2 i = 0 := by
    simpa [Static.shift, (r _ hz).pos.ne'] using no _ _ f i hz
  have p : Adj.sc y x = 0 := by
    simpa [Static.p, (r _ hx).pos.ne'] using g.zero hx s
  refine Adj.vanish_jet h ho (fun z hz => Adj.cd_coef (k := 1)
    ((cd_data (r _ hz).cd).of_le (by decide)) (det_data (r _ hz).pos)) conn
    subset_rfl hx (Prod.ext p (funext (v hx))) (fun i => ?_) ?_
  · have a := g.pd_zero hx s i
    unfold Static.p at a
    have d : DifferentiableAt ℝ (Adj.sc y) x :=
      ((h.1.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)).fst
    rw [pd_fun_mul (((r _ hx).cd.pow 7).differentiableAt (by decide)) d] at a
    simpa [p, (r _ hx).pos.ne'] using a
  · have e (i : ι) : Adj.vec y i =ᶠ[𝓝 x] 0 := (ho.eventually_mem hx).mono fun _ hz => v hz i
    intro i j
    rw [(e j).pd_eq, (e i).pd_eq, pd_zero, pd_zero]

end

/-!
# Monopole and tilted models

Two uses of scalar integrability: classification for a static
Schwarzschild annulus; and destruction of scalar adjoint in a
quadratically tilted patch. There is also no vector adjoint in
such a patch: impose on the conformal Killing polynomial the
identity preserving the metric; continue it off the origin
and test on axes.
-/

section

open Constraint _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

local notation "ι" => Fin 3

/-! ## Radial formulas -/

def invr : Field := fun x => (rad x)⁻¹

variable {x : V 3} {k : ℕ∞ω}

lemma Has.chain {f : Field} {a b : ℝ} {i : ι} {g : ℝ → ℝ} (h : Has i x f a)
    (d : HasDerivAt g b (f x)) : Has i x (g ∘ f) (b * a) := by
  have e := d.comp_hasFDerivAt x h.diff.hasFDerivAt
  refine ⟨e.differentiableAt, e.pd.trans ?_⟩
  rw [smul_apply, ← h.pd_eq]
  rfl

lemma rad_has (h : x ≠ 0) (i : ι) : Has i x rad (invr x * x i) :=
  ⟨differentiableAt_rad h, by simp [pd, fderiv_rad h, dir, invr]⟩

lemma invr_pos (h : x ≠ 0) : 0 < invr x := inv_pos.mpr (rad_pos_iff.mpr h)

lemma cd_invr (h : x ≠ 0) : ContDiffAt ℝ k invr x :=
  (contDiffAt_rad h).inv (rad_pos_iff.mpr h).ne'

lemma invr_pd (h : x ≠ 0) (i : ι) : pd i invr x = -(invr x ^ 3) * x i :=
  ((rad_has h i).chain (hasDerivAt_inv (rad_pos_iff.mpr h).ne')).pd_eq.trans (by
    unfold invr
    rw [← inv_pow]
    ring)

lemma invr_pp (h : x ≠ 0) (i j : ι) : pd i (pd j invr) x =
    3 * invr x ^ 5 * x i * x j - invr x ^ 3 * δ j i := by
  have d := ((has i (cd_invr h)).chain ((hasDerivAt_pow 3 _).neg)).mul (Has.proj j)
  have e : pd j invr =ᶠ[𝓝 x] _ := (eventually_ne_nhds h).mono fun _ hz => invr_pd hz j
  rw [e.pd_eq]
  refine d.pd_eq.trans ?_
  simp [Function.comp, invr_pd h]
  ring

lemma sq_sum (h : x ≠ 0) : invr x ^ 2 * ∑ i, (x i * x i) = 1 := by
  change _ * (x ⬝ᵥ x) = 1
  rw [← rad_sq, invr, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (rad_pos_iff.mpr h).ne')]

lemma lap_invr (h : x ≠ 0) : lap invr x = 0 := by
  simp [lap, invr_pp h, δ, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination (3 * invr x ^ 3) * sq_sum h

lemma lap_radial (h : x ≠ 0) {g g' : ℝ → ℝ} (d : ∀ t, HasDerivAt g (g' t) t)
    {b : ℝ} (d' : HasDerivAt g' b (invr x)) : lap (g ∘ invr) x = b * invr x ^ 4 := by
  have p (i : ι) : pd i (pd i (g ∘ invr)) x =
      b * invr x ^ 6 * (x i * x i) + g' (invr x) * pd i (pd i invr) x := by
    have e : pd i (g ∘ invr) =ᶠ[𝓝 x] _ := (eventually_ne_nhds h).mono fun _ hz =>
      ((has i (cd_invr hz)).chain (d _)).pd_eq
    refine e.pd_eq.trans ((((has i (cd_invr h)).chain d').mul
      (has i ((cd_invr (k := ∞) h).pd i le_rfl))).pd_eq.trans ?_)
    rw [invr_pd h]
    dsimp only [Function.comp_apply]
    ring
  simp only [lap, p, Finset.sum_add_distrib, ← Finset.mul_sum]
  have z := lap_invr h
  unfold lap at z
  rw [z]
  linear_combination b * invr x ^ 4 * sq_sum h

section Linearity
variable {f g : Field}

lemma lap_congr (e : f =ᶠ[𝓝 x] g) : lap f x = lap g x :=
  Finset.sum_congr rfl fun i _ => (e.pd i).pd_eq

lemma lap_scale (a : ℝ) : lap (fun z => a * f z) x = a * lap f x := by
  simp only [lap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show pd i _ = _ from funext fun _ => pd_const_mul a, pd_const_mul]

lemma lap_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    lap (fun z => f z + g z) x = lap f x + lap g x := by
  unfold lap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have D {f : Field} (h : ContDiffAt ℝ ∞ f x) :=
    (h.of_le (by decide : (1:ℕ∞ω) ≤ ∞)).eventually (by decide)
  have e : pd i (fun z => f z + g z) =ᶠ[𝓝 x] _ :=
    ((D hf).and (D hg)).mono fun _ h =>
      pd_fun_add (h.1.differentiableAt (by decide)) (h.2.differentiableAt (by decide))
  exact e.pd_eq.trans ((has i (hf.pd i le_rfl)).add (has i (hg.pd i le_rfl))).pd_eq

end Linearity

/-! ## Tilted model -/

def weight : V 3 := ![-3, 1, 2]

def quad : Field := fun x => ∑ i, weight i * (x i * x i)

def mono (m : ℝ) : Field := fun x => 1 + m * invr x

def model (m h : ℝ) : Field := fun x => mono m x + h * quad x

lemma weight_ne (i : ι) : weight i ≠ 0 := by
  fin_cases i <;> norm_num [weight]

lemma weight_inj : Function.Injective weight := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [weight]

lemma cd_quad : ContDiff ℝ k quad := by unfold quad; fun_prop

lemma pd_quad (i : ι) : pd i quad = fun x => 2 * weight i * x i := by
  funext z
  unfold quad
  rw [pd_fun_sum (by intros; fun_prop)]
  simp [pd_const_mul, pd_fun_mul (differentiableAt_apply _ _) (differentiableAt_apply _ _),
    pd_proj, mul_add, Finset.sum_add_distrib]
  ring

lemma lap_quad : lap quad x = 0 := by
  simp [lap, pd_quad, pd_const_mul, pd_proj, Fin.sum_univ_succ, weight]
  norm_num

variable {m h : ℝ}

lemma cd_mono (z : x ≠ 0 ∨ m = 0) : ContDiffAt ℝ k (mono m) x := by
  rcases z with z | rfl
  · exact contDiffAt_const.add (contDiffAt_const.mul (cd_invr z))
  · unfold mono; simp [ contDiffAt_const]

lemma mono_pd (m : ℝ) (i : ι) : pd i (mono m) = fun x => m * pd i invr x :=
  funext fun _ => by unfold mono; rw [pd_const_add, pd_const_mul]

lemma lap_mono (z : x ≠ 0 ∨ m = 0) : lap (mono m) x = 0 := by
  simp only [lap, mono_pd, pd_const_mul, ← Finset.mul_sum]
  change m * lap invr x = 0
  rcases z with z | rfl
  · rw [lap_invr z, mul_zero]
  · rw [zero_mul]

lemma cd_model (z : x ≠ 0 ∨ m = 0) : ContDiffAt ℝ k (model m h) x :=
  (cd_mono z).add (contDiffAt_const.mul cd_quad.contDiffAt)

lemma regular_model (z : x ≠ 0 ∨ m = 0) (p : 0 < model m h x) :
    Regular (model m h) x := by
  refine ⟨p, cd_model z, ?_⟩
  unfold model
  rw [lap_add (cd_mono z) (contDiffAt_const.mul cd_quad.contDiffAt), lap_mono z,
    lap_scale, lap_quad, mul_zero, zero_add]

lemma first (z : x ≠ 0 ∨ m = 0) (i : ι) :
    pd i (model m h) x = pd i (mono m) x + h * (2 * weight i * x i) := by
  rw [← (pd_quad i ▸ rfl : pd i quad x = 2 * weight i * x i)]
  exact ((has i (cd_mono z)).add ((has i cd_quad.contDiffAt).scale _)).pd_eq

lemma second (z : x ≠ 0 ∨ m = 0) (i j : ι) :
    pd i (pd j (model m h)) x =
      m * pd i (pd j invr) x + h * (2 * weight j * δ j i) := by
  have ev : ∀ᶠ y in 𝓝 x, y ≠ 0 ∨ m = 0 :=
    z.elim (fun zx => (eventually_ne_nhds zx).mono fun _ => Or.inl)
      (fun e => .of_forall fun _ => Or.inr e)
  have e : pd j (model m h) =ᶠ[𝓝 x] _ := ev.mono fun _ z => first z j
  have c := has i ((cd_mono (k := ∞) z).pd j le_rfl)
  rw [e.pd_eq, (c.add (((Has.proj j).scale _).scale _)).pd_eq, mono_pd, pd_const_mul]

lemma first_diag (z : x ≠ 0) (i : ι) :
    pd i (model m h) x = x i * (-m * invr x ^ 3 + 2 * h * weight i) := by
  simp only [first (.inl z), mono_pd, invr_pd z]
  ring

lemma mono_A (m : ℝ) (z : x ≠ 0) (i j : ι) :
    A (mono m) i j x =
      m * (3 * invr x ^ 5 * x i * x j - mono m x * invr x ^ 3 * δ j i) := by
  unfold A Hess
  simp only [mono_pd, pd_const_mul, invr_pd z, invr_pp z]
  unfold mono
  ring

/-! ## Simplicity on the axis -/

def axis (i : ι) (r : ℝ) : V 3 := Pi.single i r

lemma rad_axis (i : ι) (r : ℝ) : rad (axis i r) = |r| := by
  simp [rad, axis, ← sq, Real.sqrt_sq_eq_abs]

lemma simple_flat (hn : h ≠ 0) : Simple (model 0 h) 0 := by
  have a (i j : ι) : A (model 0 h) i j 0 = h * (2 * weight j * δ j i) := by
    unfold A Hess
    rw [second (.inr rfl), first (.inr rfl), first (.inr rfl)]
    simp [mono_pd, model]
    simp [mono, quad]
  intro i j ij
  simp [a, δ, ij.symm, hn, weight_inj.ne ij]

lemma axis_ne (i : ι) {r : ℝ} (t : r ≠ 0) : axis i r ≠ 0 :=
  rad_pos_iff.mp (by rw [rad_axis]; exact abs_pos.mpr t)

lemma simple_mono (pm : 0 < m) {r : ℝ} (t : r ≠ 0) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), Simple (model m h) (axis 0 r) := by
  let x := axis 0 r
  have z : x ≠ 0 := axis_ne 0 t
  have e : model m 0 = mono m := by funext; simp [model]
  have c : Continuous (fun h => model m h x) := by unfold model; fun_prop
  have p : 0 < model m 0 x := by
    rw [e]
    exact add_pos zero_lt_one (mul_pos pm (invr_pos z))
  have ca (i : ι) : Continuous (fun h => A (model m h) i i x) := by
    unfold A Hess
    simp only [second (.inl z), first (.inl z)]
    fun_prop

  have zero (i : ι) (ni : i ≠ 0) : x i = 0 := Pi.single_eq_of_ne ni _
  have sep : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i : ι, i ≠ 0 →
      A (model m h) 0 0 x ≠ A (model m h) i i x := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun ni =>
      (isOpen_ne_fun (ca 0) (ca i)).eventually_mem ?_
    simp only [mem_ofPred_eq]
    rw [e, mono_A _ z, mono_A _ z]
    simp [δ, pm.ne', -zero_sub, zero i ni, show x 0 = r by simp [x, axis], t, (invr_pos z).ne']
  filter_upwards [sep.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    (c.continuousAt.eventually (lt_mem_nhds p)).filter_mono nhdsWithin_le_nhds]
    with h se (nh : h ≠ 0) (ph : 0 < model m h x)
  change Simple _ x
  intro i j ij
  constructor
  · unfold A Hess
    rw [second (.inl z), first_diag z, first_diag z, invr_pp z]
    rcases eq_or_ne i 0 with rfl | ni
    · simp [zero _ ij.symm, δ, ij.symm]
    · simp [zero _ ni, δ, ij.symm]
  rcases eq_or_ne i 0 with rfl | ni
  · exact se j ij.symm
  rcases eq_or_ne j 0 with rfl | nj
  · exact (se i ni).symm
  unfold A Hess
  simp only [second (.inl z), first_diag z, invr_pp z, zero i ni, zero j nj]
  simp [δ, ph.ne', nh, weight_inj.ne ij]

/-! ## Eliminate shifts -/

structure Poly where
  m : ℝ
  h : ℝ
  a : ℝ
  b : V 3
  R : ι → V 3
  c : V 3
  skew : ∀ i j, R i j + R j i = 0

namespace Poly
variable (p : Poly)

def w := model p.m p.h
def L (x : V 3) := p.a + p.b ⬝ᵥ x
def X (i : ι) (x : V 3) :=
  p.c i + p.L x * x i + p.R i ⬝ᵥ x - (p.b i/2) * (x ⬝ᵥ x)
def err (x : V 3) := p.w x * p.L x + 2 * (∑ i, p.X i x * pd i p.w x)

lemma unique {x : V 3} (z : x ≠ 0) (e : p.err =ᶠ[𝓝 x] 0) :
    ∀ v : V 3, v ≠ 0 → p.err v = 0 := by
  have n : AnalyticOnNhd ℝ p.err (rad ⁻¹' Ioi 0) := by
    intro v hv
    apply ContDiffAt.analyticAt
    have c : ContDiffAt ℝ ω p.L v := by unfold L dotProduct; fun_prop
    have d (i : ι) : ContDiffAt ℝ ω (p.X i) v := by unfold X dotProduct; fun_prop
    have g : ContDiffAt ℝ ω p.w v := cd_model (.inl (rad_pos_iff.mp hv))
    exact (g.mul c).add (contDiffAt_const.mul (ContDiffAt.sum fun i _ => (d i).mul (g.pd i le_rfl)))
  exact fun _ r => n.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_Ioi.preimage_rad (by decide)) (rad_pos_iff.mpr z) e (rad_pos_iff.mpr r)

lemma skew_self (i : ι) : p.R i i = 0 := by
  linear_combination p.skew i i / 2

def bta (i : ι) := p.h * weight i

lemma axis_test (e : ∀ v : V 3, v ≠ 0 → p.err v = 0) (i : ι) {r : ℝ} (nr : r ≠ 0) :
    (1 + p.m * |r|⁻¹ + p.bta i * (r*r)) * (p.a + p.b i * r) +
      2 * ((p.c i + p.a * r + (p.b i/2) * (r*r)) *
         (r * (-p.m * |r|⁻¹ ^ 3 + 2 * p.bta i))) = 0 := by
  have z := axis_ne i nr
  have g := e _ z
  have w : p.w (axis i r) = 1 + p.m * |r|⁻¹ + p.bta i * (r*r) := by
    unfold Poly.w model mono invr
    rw [rad_axis]
    simp [axis, quad, Pi.single_apply, bta, mul_assoc]
  unfold err at g
  rw [w] at g
  unfold Poly.w at g
  simp only [first_diag z, invr, rad_axis] at g
  simp [X, L, axis, Pi.single_apply, p.skew_self] at g
  unfold bta at *
  linear_combination g

lemma axis_coeff (e : ∀ v : V 3, v ≠ 0 → p.err v = 0) (i : ι) (nh : p.h ≠ 0) :
    p.a = 0 ∧ p.b i = 0 ∧ p.c i = 0 := by
  have test (t : ℝ) (ht : 0 < t) :
      p.a * (t - p.m + 5 * p.bta i * t^3) = 0 ∧
      t^3 * p.b i + 3 * p.bta i * p.b i * t^5 +
        2 * p.c i * (-p.m + 2 * p.bta i * t^3) = 0 := by
    have r := p.axis_test e i ht.ne'
    have s := p.axis_test e i (neg_ne_zero.mpr ht.ne')
    rw [abs_neg] at s
    rw [abs_of_pos ht] at s r
    constructor
    · linear_combination (norm := (field_simp; ring)) t * (r+s)/2
    · linear_combination (norm := (field_simp; ring)) t^2 * (r-s)/2
  obtain ⟨a, f⟩ := test 1 (by norm_num)
  obtain ⟨b, g⟩ := test 2 (by norm_num)
  obtain ⟨c, h⟩ := test 3 (by norm_num)
  have n : p.bta i ≠ 0 := mul_ne_zero nh (weight_ne i)
  constructor
  · linear_combination ((26 * (b-a)) - 7 * (c-a))/12
  have z : p.bta i * p.b i = 0 := by
    linear_combination (7*(h-f) - 26*(g-f)) / 2664
  have u := (mul_eq_zero.mp z).resolve_left n
  refine ⟨u, (mul_eq_zero.mp ?_).resolve_left n⟩
  rw [u] at f g
  linear_combination (g-f)/28

lemma zero (e : ∀ v : V 3, v ≠ 0 → p.err v = 0) (nh : p.h ≠ 0)
    (i : ι) (x : V 3) : p.X i x = 0 := by
  have b : p.b = 0 := funext fun k => (p.axis_coeff e k nh).2.1
  have l (v : V 3) : p.L v = 0 := by simp [L, (p.axis_coeff e i nh).1, b]
  have u (j : ι) (v : V 3) : p.X j v = p.R j ⬝ᵥ v := by
    simp [X, l, b, (p.axis_coeff e j nh).2.2]
  suffices p.R i = 0 by rw [u, this, zero_dotProduct]
  funext j
  change p.R i j = 0
  by_cases ij : i = j
  · exact ij ▸ p.skew_self _
  let v := axis i 1 + axis j 1
  have z : v ≠ 0 := by
    intro hv
    simpa [v, axis, ij] using congrFun hv i
  let d := -p.m * invr v ^ 3
  have g := e _ z
  simp only [err, l, mul_zero, zero_add, u, w, first_diag z] at g
  rw [show -p.m * _ = d from rfl] at g
  simp [v, axis, dotProduct_add, Pi.single_apply, add_mul, Finset.sum_add_distrib] at g

  simp [mul_add, Finset.sum_add_distrib, p.skew_self] at g
  refine (mul_eq_zero.mp ?_).resolve_left
    (mul_ne_zero nh (sub_ne_zero.mpr (weight_inj.ne ij)))
  linear_combination (g - (d + 2 * p.h * weight j) * p.skew i j) / 2

end Poly

variable {U : Set (V 3)}

lemma Shift.zero {L : Field} {X : ι → Field}
    (hn : h ≠ 0) (conn : IsConnected U) (s : Shift U (model m h) L X)
    (i : ι) : EqOn (X i) 0 U := by
  obtain ⟨a, b, R, c, skew, r⟩ := s.polynomial conn
  let p : Poly := ⟨m, h, a, b, R, c, skew⟩
  have e (j : ι) (v : V 3) (hv : v ∈ U) : X j v = p.X j v := by
    rw [(r v hv).2, (r v hv).1]
    rfl
  obtain ⟨x, hx, z⟩ := (dense_compl_singleton 0).inter_open_nonempty U s.op conn.nonempty
  have t := p.unique (x := x) z (by
    filter_upwards [s.op.eventually_mem hx] with v hv
    have g := s.fix hv
    simp only [(r v hv).1, fun j => e j v hv] at g
    exact g)
  exact fun v hv => (e i v hv).trans (p.zero t hn i v)

lemma tilted_vanish [Change.API] [Static.API] (hn : h ≠ 0)
    (ho : IsOpen U) (conn : IsPreconnected U)
    (r : ∀ x ∈ U, Regular (model m h) x) (hx : x ∈ U) (d : Simple (model m h) x)
    {y : Source} (g : AdjKernel 0 (Static.data (model m h)) y U) :
    EqOn y 0 U :=
  vanish ho conn r hx d (fun _ _ => Shift.zero hn ⟨⟨x, hx⟩, conn⟩) g

/-! ## Scalar adjoint on the static annulus -/

lemma freq_coord (x : V 3) (j : ι) : ∃ᶠ y in 𝓝 x, y j ≠ 0 :=
  (mem_closure_iff_frequently.mp (dense_pi univ (fun _ _ => dense_compl_singleton 0) x)).mono
    fun _ h => h j (mem_univ j)

namespace Scalar
variable {P : Field} (g : Scalar U (mono m) P) (n : m ≠ 0)
  (z : ∀ x ∈ U, x ≠ 0)
include g n z

lemma radial (hx : x ∈ U) (i k : ι) :
    pd i P x * x k = pd k P x * x i := by
  obtain ⟨j, ij, kj⟩ := (by decide : ∀ i k : ι, ∃ j, i ≠ j ∧ k ≠ j) i k
  have c (i k : ι) : ContinuousAt (fun y => pd i P y * y k) x :=
    ((g.cd hx).pd (m := ∞) i le_rfl).continuousAt.mul (continuous_apply k).continuousAt
  by_contra ne
  obtain ⟨y, p, hy, d⟩ := ((freq_coord x j).and_eventually ((g.op.eventually_mem hx).and
    (((c i k).prodMk_nhds (c k i)).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem ne)))).exists
  have a := z _ hy
  have e := g.cross hy kj ij
  simp [mono_A m a, δ, ij.symm, kj.symm, gap, mono_pd, invr_pd a] at e
  have nz : mono m y * m * (3 * invr y ^ 5) * y j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (g.reg hy).pos.ne' n)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (invr_pos a).ne'))) p
  suffices pd i P y * y k = pd k P y * y i from d this
  apply mul_left_cancel₀ nz
  linear_combination e

lemma static_first (hx : x ∈ U) (i : ι) :
    pd i P x * mono (-m) x = pd i (mono (-m)) x * P x := by
  have a := z _ hx
  obtain ⟨j, ij⟩ : ∃ j, i ≠ j := (by decide : ∀ i : ι, ∃ j, i ≠ j) i
  have d (i : ι) := has j ((g.cd hx).pd i le_rfl)
  have u := ((d i).mul (Has.proj j)).unique ((d j).mul (Has.proj i))
    ((g.op.eventually_mem hx).mono fun _ hy => g.radial n z hy i j)
  have s : S (mono m) P x * x i = -m * invr x * pd i P x := by
    calc
      _ = -m * invr x ^ 3 * pd i P x * ∑ k, (x k * x k) := by
        unfold S
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mono_pd, invr_pd a]
        linear_combination - m * invr x ^ 3 * x k * g.radial n z hx k i
      _ = _ := by
        linear_combination - m * invr x * pd i P x * sq_sum a
  have ji := g.eq hx j i
  have jj := g.eq hx j j
  simp [Hess, δ, ij, ij.symm, mono_pd, pd_const_mul, invr_pp a, invr_pd a] at ji jj u ⊢
  -- Subtract the two equations and use differentiated radiality.

  unfold mono at s ji jj ⊢
  linear_combination
    x i * jj - x j * ji + (1 + m * invr x) * u - 2 * s
      + 3 * m * invr x ^ 3 * x j * g.radial n z hx i j

lemma static_classification (conn : IsPreconnected U)
    (nz : ∀ x ∈ U, mono (-m) x ≠ 0) : ∃ c, ∀ x ∈ U, P x = c * mono (-m) x := by
  let r := mono (-m)
  let f := fun x => P x / r x
  have e (x : V 3) (hx : x ∈ U) : P x = f x * r x := (div_mul_cancel₀ _ (nz x hx)).symm
  have d (x : V 3) (hx : x ∈ U) (i : ι) : Has i x f 0 := by
    have nr : r x ≠ 0 := nz x hx
    have cr : ContDiffAt ℝ ∞ r x := cd_mono (.inl (z _ hx))
    have h := has i (show ContDiffAt ℝ ∞ f x from (g.cd hx).div cr nr)
    have u := (has i (g.cd hx)).unique (h.mul (has i cr))
      ((g.op.eventually_mem hx).mono e)
    have a := g.static_first n z hx i
    rw [u, e x hx] at a
    refine h.of_eq ((mul_eq_zero.mp ?_).resolve_right (mul_ne_zero nr nr))
    change _ * r x = pd i r x * _ at a
    linear_combination a
  obtain ⟨c, h⟩ := constant g.op conn d
  exact ⟨c, fun x hx => by rw [← h x hx]; exact e x hx⟩

end Scalar

end

/-!
# Local obstruction results for insertion

* A mirror-symmetric perturbation, near Euclidean data.
* A single nonnegative scalar column suffices, besides vector columns, on a
  static annulus region. This will allow solving on that region by time
  symmetry and varying just one parameter.
-/

open Constraint _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

local notation "ι" => Fin 3

open Patch PDE MeasureTheory

variable {x : V 3} {w : Field}

lemma valid_data (p : 0 < w x) : Data.ValidAt (Static.data w) x :=
  ⟨Matrix.PosDef.one.smul (pow_pos p _), Matrix.isSymm_zero⟩

lemma vac_iff {v : Data} (h : v.ValidAt x) : v.VacAt x ↔ Res 0 v x = 0 := by
  rw [Patch.res_zero_at _ h, mul_zero]
  exact ⟨fun p => ⟨p.ham, p.mom⟩, fun p => ⟨h, p.1, p.2⟩⟩

lemma Regular.vac [Change.API] [CurvatureAPI] (g : Regular w x) :
    Data.VacAt (Static.data w) x := by
  rw [vac_iff (valid_data g.pos), Static.res g.pos (g.cd.of_le (by decide))]
  rw [← Implant.lap, g.lap, mul_zero]
  rfl

lemma zero_mass (x : V 3) : model 0 0 x = 1 := by simp [model, mono]

lemma mirror_zero (h : ℝ) : Patch.mirror (Static.data (model 0 h)) =
    Static.data (model 0 h) := by
  funext z
  simp [Static.data, Patch.mirror, model, mono, quad]

lemma joint {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {x : F} {t : E} {k : ℕ∞ω}
    (h : ContDiffAt ℝ k (Function.uncurry f) (t, x)) :
    TendsCAt k (𝓝 t) f (f t) x :=
  ((tendsCAt_const tendsto_id).prodMk contDiffAt_id.tendsCAt).andThen h.tendsCAt

theorem makeTiltAPI [Static.API] [Change.API] [CurvatureAPI] : TiltAPI where
  exists_perturbation j {ε} e := by
    intro U B
    let K : Set (V 3) := {x | rad x ≤ 3}
    have compact := isCompact_rad_le (n := 3) 3
    have c : ContDiff ℝ ∞ (Function.uncurry (model 0)) := by
      unfold Function.uncurry model mono
      simp only [zero_mul, add_zero]
      exact contDiff_const.add (contDiff_fst.mul (cd_quad.comp contDiff_snd))
    have p : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x ∈ K, 0 < model 0 h x :=
      compact.eventually_forall_of_forall_eventually (fun x _ =>
        c.continuous.continuousAt.eventually (lt_mem_nhds (show 0 < model 0 0 x by
          rw [zero_mass]; exact zero_lt_one)))
    have a : TendsCOn j (𝓝 (0 : ℝ)) (fun h => Static.data (model 0 h)) Data.euclidean K := by
      rw [show Data.euclidean = Static.data (model 0 0) from
        funext fun x => by simp [Static.data, zero_mass, Data.euclidean]]
      intro x _
      exact joint (((((c.of_le (WithTop.coe_le_coe.mpr le_top)).pow _).smul
        contDiff_const).prodMk contDiff_const).contDiffAt)
    obtain ⟨h, ⟨p, b⟩, n⟩ := (((p.and (Patch.cBall_sub compact a e)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    have UK : U ⊆ K := fun x hx => (show rad x < 3 from hx).le
    have BU : B ⊆ U := fun _ hx => lt_trans hx (by norm_num : (1:ℝ)<3)
    have g (x : V 3) (hx : x ∈ U) := regular_model (.inr rfl) (p x (UK hx))
    refine ⟨_, ⟨fun x hx => (cd_data (g x hx).cd).contDiffWithinAt,
      fun x hx => valid_data (g x hx).pos⟩, fun x hx => (g x hx).vac,
      mirror_zero h, b.restrict UK, fun y => ?_⟩
    exact tilted_vanish n (isOpen_Iio.preimage continuous_rad)
      (isPreconnected_Iio.preimage_rad (by decide)) (fun x hx => g x (BU hx))
      (show 0 ∈ B by simp [B]) (simple_flat n)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Direct.Implant.makeTiltAPI

/-! ## Columns -/

structure Column (D : Set (V 3)) where
  val : Field
  nn : ∀ x, 0 ≤ val x
  cd : ContDiff ℝ ∞ val
  supp : tsupport val ⊆ interior D
  point : V 3
  pos : 0 < val point

namespace Column
variable {D : Set (V 3)} (C : Column D)

lemma track {E F : Type} [Zero E] [Zero F] {f : V 3 → E} {g : V 3 → F}
    (h : tsupport f ⊆ interior D) (e : ∀ x, f x = 0 → g x = 0) :
    tsupport g ⊆ interior D :=
  (closure_mono (fun x (hx : x ∈ Function.support g) z => hx (e x z))).trans h

def space : Submodule ℝ Source where
  carrier := {f | ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior D ∧
    ∃ c, ∀ x, (f x).1 = c * C.val x}
  zero_mem' := ⟨contDiff_const, by simp, 0, by simp⟩
  add_mem' := by
    rintro f g ⟨a, s, c, e⟩ ⟨b, t, d, l⟩
    exact ⟨a.add b, (tsupport_add f g).trans (union_subset s t),
      c+d, fun x => by simp [e, l, add_mul]⟩
  smul_mem' := by
    rintro r f ⟨a, s, c, e⟩
    exact ⟨contDiff_const.smul a, track s (by intro x z; simp [z]),
      r*c, fun x => by simp [e, mul_assoc]⟩

def src : Source := fun x => (C.val x, 0)

lemma mem : C.src ∈ C.space :=
  ⟨C.cd.prodMk contDiff_const, track C.supp (by intro x z; ext <;> simp [src, z]),
    1, fun x => (one_mul _).symm⟩

lemma point_mem : C.point ∈ interior D := C.supp (subset_closure C.pos.ne')

lemma away {G : Type} [Zero G] {g : V 3 → G} (h : tsupport g ⊆ interior D)
    (hx : x ∉ interior D) : g =ᶠ[𝓝 x] 0 := by
  have e : x ∈ (tsupport g)ᶜ := compl_subset_compl.mpr h hx
  exact ((isClosed_tsupport _).isOpen_compl.eventually_mem e).mono fun _ z =>
    Classical.byContradiction fun n => z (subset_closure n)

lemma symm : ∀ g ∈ C.space, turnS g ∈ C.space := by
  intro g h
  exact ⟨h.1.fst.prodMk h.1.snd.neg, track h.2.1 (by intro z e; ext <;> simp [turnS, e]), h.2.2⟩

lemma vanishes {f : Source} (h : f ∈ C.space) (s : turnS f = f)
    (e : (f C.point).1 = 0) : f = 0 := by
  obtain ⟨c, l⟩ := h.2.2
  rw [l] at e
  obtain rfl := (mul_eq_zero.mp e).resolve_right C.pos.ne'
  funext x
  refine Prod.ext (by rw [l, zero_mul]; rfl) ?_
  exact neg_eq_self.mp (congrArg Prod.snd (congrFun s x))

open Constraint.Adj
variable {y : Source}

variable (orth : ∀ g ∈ C.space, ∫ x, pair y g x = 0)
include orth

lemma scalar_zero (hd : Region D) (cy : ContinuousOn y (interior D))
    (one_sign : ∃ c, ∀ x ∈ interior D, ∃ s : ℝ, 0 < s ∧ sc y x = c * s) :
    EqOn (sc y) 0 (interior D) := by
  obtain ⟨c, e⟩ := one_sign
  let f := pair y (c • C.src)
  have eq (x : V 3) : f x = sc y x * (c * C.val x) := by
    simp [f, pair, src, sc, vec]
  have sup : tsupport f ⊆ interior D := track C.supp (by intro x z; simp [eq, z])
  have cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ interior D
    · rw [funext eq]
      exact (cy.continuousAt (isOpen_interior.mem_nhds hx)).fst.mul
        (continuousAt_const.mul C.cd.continuous.continuousAt)
    · exact continuousAt_const.congr (away sup hx).symm
  have nn : 0 ≤ f := by
    intro x
    by_cases hx : x ∈ interior D
    · obtain ⟨s, p, v⟩ := e x hx
      change 0 ≤ f x
      rw [eq, v, mul_mul_mul_comm]
      exact mul_nonneg (mul_self_nonneg _) (mul_nonneg p.le (C.nn x))
    · exact (away sup hx).self_of_nhds.ge

  have compact : HasCompactSupport f :=
    hd.compact.of_isClosed_subset (isClosed_tsupport _) (sup.trans interior_subset)
  have z : c = 0 := by
    by_contra n
    apply (orth _ (C.space.smul_mem c C.mem)).not_gt
    apply integral_pos_of_integrable_nonneg_nonzero (x := C.point) cont
      (cont.integrable_of_hasCompactSupport compact) nn
    obtain ⟨s, p, v⟩ := e _ C.point_mem
    rw [eq, v]
    exact mul_ne_zero (mul_ne_zero n p.ne') (mul_ne_zero n C.pos.ne')
  intro x hx
  obtain ⟨_, _, v⟩ := e x hx
  rw [v, z, zero_mul]
  rfl

lemma orth_all (z : EqOn (sc y) 0 (interior D)) (g : Source)
    (cg : ContDiff ℝ ∞ g) (sup : tsupport g ⊆ interior D) :
    ∫ x, pair y g x = 0 := by
  let v : Source := fun x => (0, (g x).2)
  have e : pair y g = pair y v := by
    funext x
    unfold pair
    congr 1
    by_cases h : x ∈ interior D
    · rw [z h]; simp
    · simp [sc, v, (away sup h).self_of_nhds]
  rw [e]
  exact orth _ ⟨contDiff_const.prodMk cg.snd,
    track sup (fun x h => Prod.ext rfl (show (g x).2 = _ from congrArg Prod.snd h)),
    0, fun _ => (zero_mul _).symm⟩

omit orth

end Column

/-! ## Unit static end -/

abbrev endW := mono (1/2)

abbrev reference : Data := Static.data endW

lemma end_regular (n : x ≠ 0) : Regular endW x :=
  ⟨add_pos zero_lt_one (mul_pos (by norm_num) (invr_pos n)), cd_mono (.inl n), lap_mono (.inl n)⟩

lemma reference_good {U : Set (V 3)} (u : ∀ x ∈ U, x ≠ 0) :
    Patch.Good U reference :=
  ⟨fun _ hx => (cd_data (end_regular (u _ hx)).cd).contDiffWithinAt,
    fun _ hx => valid_data (end_regular (u _ hx)).pos⟩

/-- Column detection on a piece of static annulus. -/
lemma Column.detector [Static.API] [Change.API] {D : Set (V 3)} (C : Column D)
    (hd : Region D) (far : ∀ x ∈ D, 1 < rad x) : Detects 0 reference D C.space := by
  refine ⟨fun g h => ⟨h.1, h.2.1⟩, ?_⟩
  intro y h orth
  have n (x) (hx : x ∈ interior D) : x ≠ 0 :=
    rad_pos_iff.mp (zero_lt_one.trans (far x (interior_subset hx)))
  obtain ⟨_, s, _⟩ := detect_small hd (reference_good n) 0
  refine s.detects y h (fun g hg =>
    C.orth_all orth (C.scalar_zero orth hd h.1.continuousOn ?_) g
      (s.cols g hg).1 (s.cols g hg).2)

  have p (x) (hx : x ∈ interior D) : 0 < mono (-(1/2)) x := by
    have l : invr x < 1 := inv_lt_one_of_one_lt₀ (far x (interior_subset hx))
    unfold mono
    linarith
  obtain ⟨c, e⟩ := (equations isOpen_interior (fun x hx => end_regular (n x hx)) h).1
    |>.static_classification (by norm_num) n hd.interior_connected.2 (fun x hx => (p x hx).ne')
  refine ⟨c, fun x hx => ?_⟩
  have u := pow_pos (end_regular (n x hx)).pos 7
  refine ⟨_, div_pos (p x hx) u, ?_⟩
  rw [← mul_div_assoc, eq_div_iff u.ne', mul_comm]
  exact e x hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Implant
