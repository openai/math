module

public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.Analysis.AsymptoticField.JetTactic
public import OAI.Analysis.AsymptoticField.JetScale
public import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Matrix jets and local inversion

* Matrix symbol bounds (for `JetBound`/`jets`), including getting a
  jet for the Jacobian.
* Local inversion estimates by linearization: in `fill_closedBall`
  we cover a closed ball using a bound on the inverse derivative;
  then in particular we obtain isometric bijections on unit balls
  (`unit_iso_det` + `unit_fill_det`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

namespace JetBound

variable [Scale] {m n l : Type} [Fintype m] [Fintype n] [Fintype l]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {P : Set X} {x : X} {a b : ℝ}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {A : X → Matrix m n E}

theorem rowApply (h : JetBound P A x a) (i : m) : JetBound P (fun y => A y i) x a :=
  (show JetBound P (fun y i => A y i) x a from h).apply i

theorem entry (h : JetBound P A x a) (i : m) (j : n) : JetBound P (fun y => A y i j) x a :=
  (h.rowApply i).apply j

theorem of_entry (ha : 0 ≤ a) (h : ∀ i j, JetBound P (fun y => A y i j) x a) :
    JetBound P A x a :=
  JetBound.pi ha fun i => JetBound.pi ha fun j => h i j

theorem matrix_of {f : X → m → n → E} (h : JetBound P f x a) :
    JetBound P (fun y => Matrix.of (f y)) x a :=
  h

theorem transpose (h : JetBound P A x a) : JetBound P (fun y => (A y)ᵀ) x a :=
  of_entry h.nonneg fun i j => h.entry j i

theorem col (h : JetBound P A x a) (j : n) : JetBound P (fun y => (A y).col j) x a :=
  pi h.nonneg fun i => h.entry i j

theorem row (h : JetBound P A x a) (i : m) : JetBound P (fun y => (A y).row i) x a :=
  h.rowApply i

theorem submatrix {m' n' : Type} [Fintype m'] [Fintype n']
    (h : JetBound P A x a) (i : m' → m) (j : n' → n) :
    JetBound P (fun y => (A y).submatrix i j) x a :=
  of_entry h.nonneg fun _ _ => h.entry _ _

end

variable {𝕜 : Type} [RCLike 𝕜]

theorem matMul {A : X → Matrix l m (Col 𝕜)} {B : X → Matrix m n (Col 𝕜)}
    (h : JetBound P A x a) (k : JetBound P B x b) :
    JetBound P (fun y => A y * B y) x (a * b) := by
  have hp := mul_nonneg h.nonneg k.nonneg
  refine of_entry hp fun i j => ?_
  simp only [Matrix.mul_apply]
  exact sum hp fun r _ => (h.entry i r).mul (k.entry r j)

theorem mulVec {A : X → Matrix m n (Col 𝕜)} {v : X → n → Col 𝕜}
    (h : JetBound P A x a) (k : JetBound P v x b) :
    JetBound P (fun y => A y *ᵥ v y) x (a * b) := by
  have hp := mul_nonneg h.nonneg k.nonneg
  exact pi hp fun i => sum hp fun j _ => (h.entry i j).mul (k.apply j)

theorem vecMul {A : X → Matrix m n (Col 𝕜)} {v : X → m → Col 𝕜}
    (k : JetBound P v x a) (h : JetBound P A x b) :
    JetBound P (fun y => v y ᵥ* A y) x (a * b) := by
  have hp := mul_nonneg k.nonneg h.nonneg
  exact pi hp fun j => sum hp fun i _ => (k.apply i).mul (h.entry i j)

theorem vecMulVec {v : X → m → Col 𝕜} {w : X → n → Col 𝕜}
    (h : JetBound P v x a) (k : JetBound P w x b) :
    JetBound P (fun y => Matrix.vecMulVec (v y) (w y)) x (a * b) :=
  of_entry (mul_nonneg h.nonneg k.nonneg) fun i j => (h.apply i).mul (k.apply j)

section
variable {A : X → Matrix m m (Col 𝕜)}

theorem trace (h : JetBound P A x a) : JetBound P (fun y => (A y).trace) x a :=
  sum h.nonneg fun i _ => h.entry i i

theorem det [DecidableEq m] (h : JetBound P A x a) :
    JetBound P (fun y => (A y).det) x (a ^ Fintype.card m) := by
  exact det_price_rule (fun f => JetBound P f x)
    (by simpa using JetBound.const (P := P) (x := x) (1 : Col 𝕜))
    mul neg sum h.nonneg h.entry

end

section
variable {d : ℕ} {A : X → Matrix (Fin d) (Fin d) (Col 𝕜)}

theorem adjugate (h : JetBound P A x a) :
    JetBound P (fun y => (A y).adjugate) x (a ^ (d - 1)) := by
  refine of_entry (pow_nonneg h.nonneg _) fun i j => ?_
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
    refine ((JetBound.const _).mul (h.submatrix _ _).det).mono ?_
    simp

theorem matInv_of_det (h : JetBound P A x a)
    (hd : JetBound P (fun y => (A y).det) x b)
    (hn : (A x).det ≠ 0) (hb : b ≤ ‖(A x).det‖) :
    JetBound P (fun y => (A y)⁻¹) x (b⁻¹ * a ^ (d - 1)) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  have hi := hd.inv hn hb
  exact of_entry (mul_nonneg hi.nonneg h.adjugate.nonneg)
    fun i j => hi.mul (h.adjugate.entry i j)

theorem matInv (h : JetBound P A x a) (hn : (A x).det ≠ 0) (ha : a ^ d ≤ ‖(A x).det‖) :
    JetBound P (fun y => (A y)⁻¹) x ((a ^ d)⁻¹ * a ^ (d - 1)) :=
  h.matInv_of_det (by simpa using h.det) hn ha

end

attribute [jet_rule] matrix_of transpose col row submatrix matMul mulVec vecMul vecMulVec
  trace det adjugate matInv
attribute [jet_rule low] entry rowApply

end JetBound

variable [Scale]

section

variable {d e : ℕ}
variable {E : Type} {E₀ : ℕ → Type}
variable [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {a : ℝ}
variable {f : AsymptoticVector d → Fin e → E} {Q : Set (AsymptoticVector d)} {y : AsymptoticVector d}

theorem JetBound.jacobianWithin_of_asymptoticUnitVec_mem
    (h : JetBound Q f y a) (hc : ∀ j, asymptoticUnitVec j ∈ Q) :
    JetBound Q (jacobianWithin univ f) y a :=
  of_entry h.nonneg fun i j => (h.cd (hc j)).apply i

theorem PositiveOrderJetBound.of_jacobianWithin_ball {r A : ℝ}
    {f : AsymptoticVector d → AsymptoticVector e}
    (hf : RegularAt f y) (hj : JetBound {v | ‖v‖ ≤ r} (jacobianWithin univ f) y a)
    (ha : a * r ≤ A) : PositiveOrderJetBound {v | ‖v‖ ≤ r} f y {w | ‖w‖ ≤ A} := by
  refine ⟨hf, fun vs hv hn => ?_⟩
  induction vs using List.reverseRecOn with
  | nil => contradiction
  | append_singleton vs v _ =>
    rw [cds_append, cds_singleton,
      show dirDerivWithin univ v f = fun z => jacobianWithin univ f z *ᵥ v from
        funext fun z => (jacobianWithin_mulVec _ _ _ v).symm]
    rw [List.forall_mem_append] at hv
    exact ((hj.mulVec (JetBound.const v)).bound vs hv.1).trans
      ((mul_le_mul_of_nonneg_left (hv.2 v (by simp)) hj.nonneg).trans ha)

theorem PositiveOrderJetBound.cjac (h : PositiveOrderJetBound Q f y {w | ‖w‖ ≤ a}) {r : ℝ}
    (hr : 0 < r) (hQ : Metric.closedBall 0 r ⊆ Q) :
    JetBound Q (jacobianWithin univ f) y (a / r) := by
  have ha := (h.cjet_dirDerivWithin (hQ (Metric.mem_closedBall_self hr.le))).nonneg
  refine .of_entry (div_nonneg ha hr.le) fun i j => ?_
  simpa [norm_asymptoticUnitVec] using! (h.dirDerivWithin_of_ball_subset hr hQ
    (asymptoticUnitVec j)).apply i

theorem JetBound.cjac (h : JetBound Q f y a) {r : ℝ} (hr : 0 < r)
    (hQ : Metric.closedBall 0 r ⊆ Q) :
    JetBound Q (jacobianWithin univ f) y (a / r) :=
  h.map.cjac hr hQ

end

open Filter Topology

theorem NearlyInternalOn.jacobianWithin_cjet {d e : ℕ} {Y Z : Type} {Y₀ Z₀ : ℕ → Type} [Model Z Z₀]
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : Z → AsymptoticVector d → Fin e → Y} {S P : Set (AsymptoticVector d)} {W : Set Z} {A : ℝ}
    (hg : NearlyInternalOn (fun p => f p.1 p.2) (W ×ˢ S))
    (hr : ∀ z ∈ W, RegularOn (f z) S) (hp : P ∈ 𝓝 0) (hth : JetThick S P)
    (hb : ∀ z ∈ W, ∀ x ∈ S, JetBound P (f z) x A) :
    NearlyInternalOn (fun p => jacobianWithin univ (f p.1) p.2) (W ×ˢ S) :=
  .of_entry fun i j => (hg.cds_cjet_right hr hp hth hb [asymptoticUnitVec j]).apply i

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {A : ℝ}

theorem JetBound.jacobianWithin_slice {d e : ℕ}
    {P : Set (X × AsymptoticVector d)} {p : X × AsymptoticVector d}
    {f : X × AsymptoticVector d → AsymptoticVector e} (h : JetBound P f p A)
    {r : ℝ} (hr : 0 < r) (hp : ∀ y, ‖y‖ ≤ r → (0, y) ∈ P) :
    JetBound P (fun q => AsymptoticField.jacobianWithin univ
      (fun y => f (q.1, y)) q.2) p (A / r) := by
  refine .of_entry (div_nonneg h.nonneg hr.le) fun i j => ?_
  refine ((h.dirDerivWithin_of_width (0, asymptoticUnitVec j) hr ?_).apply i).congr ?_
  · intro c hc
    rw [Prod.smul_mk, smul_zero]
    exact hp _ (by simp [norm_smul, norm_asymptoticUnitVec, hc])
  · filter_upwards [h.reg.eventually] with q hq
    rcases q with ⟨t, x⟩
    rw [jacobianWithin_apply, hq.dirDerivWithin_right]

end

/-! ## Inverting on small balls -/

open Metric

alias segment_closedBall := seg_closedBall'
alias norm_eq_of_near := um_eq_of_near

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {S : Set X} {f : X → Y} {x y z : X} {A r : ℝ}

/-- Approximate a difference by w if the segment derivatives lie close. -/
theorem RegularOn.approx_sub (hf : RegularOn f S) (hs : IsOpen S)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • (y - x) ∈ S)
    {w : Y}
    (hd : ∀ t ∈ Icc (0 : 𝓡) 1, ‖AsymptoticField.dirDerivWithin univ
      (y - x) f (x + t • (y - x)) - w‖ ≤ A) :
    ‖f y - f x - w‖ ≤ A := by
  rw [← uIcc_of_le zero_le_one] at h hd
  simpa using hf.ni.dc_segment (w := w) (A := A)
    (fun y hy => ((hf.regAt (hs.mem_nhds hy)).diff.hasFDerivAt).hasFDerivWithinAt)
    h (fun t ht => by simpa only [AsymptoticField.dirDerivWithin, fderivWithin_univ] using hd t ht)

omit [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] in
theorem JetBound.unit_dirDerivWithin (hf : JetBound {v | ‖v‖ ≤ 1} f x A) (v) :
    JetBound {v | ‖v‖ ≤ 1} (AsymptoticField.dirDerivWithin univ v f) x (‖v‖ * A) := by
  simpa using hf.dirDerivWithin_of_ball_subset zero_lt_one
    (fun _ => mem_closedBall_zero_iff.mp) v

theorem RegularOn.lip_unit (hf : RegularOn f S) (hs : IsOpen S)
    (h : ∀ t ∈ Icc (0 : 𝓡) 1, x + t • (y - x) ∈ S)
    (hj : ∀ u ∈ S, JetBound {v | ‖v‖ ≤ 1} f u A) :
    ‖f y - f x‖ ≤ ‖y - x‖ * A := by
  rw [um_box_eq] at hj
  simpa using hf.lip_of_cjet hs h zero_lt_one hj

/-- On a closed ball, linearize a difference at the center. -/
theorem RegularOn.approx_closedBall (hf : RegularOn f S) (hs : IsOpen S) {R : ℝ}
    (hj : ∀ u ∈ S, JetBound (closedBall 0 R) f u A) (hR : 0 < R)
    (sub : closedBall z r ⊆ S)
    (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    ‖f y - f x - AsymptoticField.dirDerivWithin univ (y - x) f z‖ ≤ r * (A / R / R) * ‖y - x‖ := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have hz := mem_closedBall_self (x := z) (dist_nonneg.trans hx)
  apply hf.approx_sub hs (fun t ht => sub (segment_closedBall hx hy ht))
  intro t ht
  have hu := segment_closedBall hx hy ht
  apply le_trans ((hf.cds_univ hs [y - x]).lip_of_cjet hs
    (fun _ h => sub (segment_closedBall hz hu h)) hR
    (fun u h => (hj u h).dirDerivWithin_ball hR (y - x)))
  rw [mul_div_assoc, mul_comm ‖y - x‖, ← mul_assoc, ← dist_eq_norm]
  have ha := (hj _ (sub hz)).nonneg
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) (norm_nonneg _)

/-- Fill a ball when the center derivative is sufficiently invertible. -/
theorem RegularOn.fill_closedBall (hf : RegularOn f S) (hs : IsOpen S) {R K : ℝ}
    (hj : ∀ u ∈ S, JetBound (closedBall 0 R) f u A) (hR : 0 < R)
    (sub : closedBall z r ⊆ S) (hK : 0 ≤ K)
    (onto : Function.Surjective fun v => AsymptoticField.dirDerivWithin univ v f z)
    (lower : ∀ v, ‖v‖ ≤ K * ‖AsymptoticField.dirDerivWithin univ v f z‖)
    (small : K * (r * (A / R / R)) < 1)
    {u : Y} (hu : K * dist u (f z) ≤ r) : u ∈ f '' closedBall z r := by
  have : CompleteSpace X := ModelVectorSpace.complete
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  let D := fderivWithin 𝓡 f univ z
  change ∀ v, ‖v‖ ≤ K * ‖D v‖ at lower
  -- Iterate T(x) := x - D⁻¹(f(x) - u).
  choose T hT using show ∀ x, ∃ y, D y = D x - (f x - u) from fun x => onto _
  have hr := (mul_nonneg hK dist_nonneg).trans hu
  have hz : z ∈ closedBall z r := mem_closedBall_self hr
  have hdist {x y} (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
      dist (T y) (T x) ≤ K * (r * (A / R / R)) * dist y x := by
    rw [dist_eq_norm]
    apply (lower _).trans
    rw [map_sub, hT, hT, sub_sub_sub_comm, ← map_sub, sub_sub_sub_cancel_right,
      norm_sub_rev, dist_eq_norm, mul_assoc K]
    exact mul_le_mul_of_nonneg_left (hf.approx_closedBall hs hj hR sub hx hy) hK
  have mt : MapsTo T (closedBall z r) (closedBall z r) := by
    intro x hx
    refine (IsUltrametricDist.dist_triangle_max _ (T z) _).trans
      (max_le ((hdist hz hx).trans
        ((mul_le_of_le_one_left dist_nonneg small.le).trans hx)) ?_)
    rw [dist_eq_norm]
    apply (lower _).trans
    rw [map_sub, hT, sub_sub_cancel_left, neg_sub, ← dist_eq_norm]
    exact hu
  obtain ⟨x, hx, he, -⟩ := exists_fix_norm isClosed_closedBall.isComplete hz mt small
    (fun _ hy _ hx => by simpa only [dist_eq_norm] using hdist hx hy)
  refine ⟨x, hx, ?_⟩
  have e := hT x
  rw [he] at e
  simpa [sub_eq_zero] using e.symm

variable (hf : RegularOn f (ball z 1)) (hj : ∀ u ∈ ball z 1, JetBound {v | ‖v‖ ≤ 1} f u 1)
include hf hj

theorem unit_approx (hr : r < 1) (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
    ‖f y - f x - dirDerivWithin univ (y - x) f z‖ ≤ r * ‖y - x‖ := by
  rw [um_box_eq] at hj
  simpa using hf.approx_closedBall isOpen_ball hj zero_lt_one (closedBall_subset_ball hr) hx hy

variable (hi : ∀ v, ‖dirDerivWithin univ v f z‖ = ‖v‖)
include hi

theorem unit_iso (hx : x ∈ ball z 1) (hy : y ∈ ball z 1) :
    ‖f y - f x‖ = ‖y - x‖ := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have hr := max_lt (mem_ball.mp hx) (mem_ball.mp hy)
  rw [← hi]
  apply um_eq_rel hr
  rw [hi]
  exact unit_approx hf hj hr (mem_closedBall.mpr (le_max_left ..))
    (mem_closedBall.mpr (le_max_right ..))

theorem unit_fill (hs : Function.Surjective fun v => dirDerivWithin univ v f z) :
    SurjOn f (ball z 1) (ball (f z) 1) := by
  rw [um_box_eq] at hj
  intro u hu
  have hr : dist u (f z) < 1 := hu
  exact (image_mono (closedBall_subset_ball hr))
    (hf.fill_closedBall isOpen_ball hj zero_lt_one (closedBall_subset_ball hr)
      zero_le_one hs (by simp [hi]) (by simpa) (by simp))

end

/-! ## Via the Jacobian determinant -/

variable {d : ℕ} {f : AsymptoticVector d → AsymptoticVector d} {z : AsymptoticVector d}

theorem surjective_dirDerivWithin (hd : (jacobianWithin univ f z).det ≠ 0) :
    Function.Surjective fun v => dirDerivWithin univ v f z :=
  Function.RightInverse.surjective (dirDerivWithin_inv_jacobianWithin_mulVec hd)

theorem JetBound.dirDerivWithin_lower {R A K : ℝ} (h : JetBound (closedBall 0 R) f z A) (hR : 0 < R)
    (hd : (AsymptoticField.jacobianWithin univ f z).det ≠ 0)
    (fee : ‖(AsymptoticField.jacobianWithin univ f z).det‖⁻¹ * (A / R) ^ (d - 1) ≤ K)
    (v) : ‖v‖ ≤ K * ‖AsymptoticField.dirDerivWithin univ v f z‖ := by
  exact norm_le_mul_norm_dirDerivWithin hd
    ((norm_inv_matrix_bound (norm_pos_iff.mpr hd) le_rfl (h.cjac hR Subset.rfl).norm).trans fee)
    v

theorem JetBound.dirDerivWithin_iso (h : JetBound {v | ‖v‖ ≤ 1} f z 1)
    (hd : ‖(AsymptoticField.jacobianWithin univ f z).det‖ = 1) (v) :
    ‖AsymptoticField.dirDerivWithin univ v f z‖ = ‖v‖ := by
  have hc : JetBound (closedBall 0 1) f z 1 := by rwa [← um_box_eq]
  have hu := norm_pos_iff.mp (hd.symm ▸ zero_lt_one)
  exact le_antisymm (by simpa using (h.unit_dirDerivWithin v).norm) (by
    simpa using hc.dirDerivWithin_lower (K := 1) zero_lt_one hu (by simp [hd]) v)

theorem unit_iso_det (hf : RegularOn f (ball z 1))
    (hj : ∀ u ∈ ball z 1, JetBound {v | ‖v‖ ≤ 1} f u 1)
    (hd : ‖(jacobianWithin univ f z).det‖ = 1)
    {x y} (hx : x ∈ ball z 1) (hy : y ∈ ball z 1) :
    ‖f y - f x‖ = ‖y - x‖ :=
  unit_iso hf hj ((hj z (mem_ball_self zero_lt_one)).dirDerivWithin_iso hd) hx hy

theorem unit_fill_det (hf : RegularOn f (ball z 1))
    (hj : ∀ u ∈ ball z 1, JetBound {v | ‖v‖ ≤ 1} f u 1)
    (hd : ‖(jacobianWithin univ f z).det‖ = 1) :
    SurjOn f (ball z 1) (ball (f z) 1) := by
  exact unit_fill hf hj ((hj z (mem_ball_self zero_lt_one)).dirDerivWithin_iso hd)
    (surjective_dirDerivWithin (norm_pos_iff.mp (hd.symm ▸ zero_lt_one)))

end AsymptoticField

end

end OAI.Analysis
