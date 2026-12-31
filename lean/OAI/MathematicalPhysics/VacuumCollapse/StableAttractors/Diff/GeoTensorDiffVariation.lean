module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities

/-!
# Linearized identities of differential geometry on differential rings

Includes linearized Bianchi by varying the exact identity (dual numbers);
two covariant formulas for dRic (one exhibiting the wave operator);
variations along conformal and gauge directions.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

set_option autoImplicit false

open scoped TensRing

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
variable (D : Diff ι R)

local notation "half" => algebraMap ℚ R (1/2)

section Linearity

variable (g gi h k : ι → ι → R)

theorem dChrist_add :
    D.dChrist g gi (h + k) = D.dChrist g gi h + D.dChrist g gi k := by
  funext a i j
  unfold dChrist christ dInv
  simp only [Pi.add_apply, D.add]
  tens_ring

theorem dRic_add :
    D.dRic g gi (h + k) = D.dRic g gi h + D.dRic g gi k := by
  funext i j
  unfold dRic dCurvature
  simp only [Pi.add_apply, dChrist_add, D.add]
  tens_ring

theorem dChrist_smul {c : R} (hc : ∀ i, D i c = 0) :
    D.dChrist g gi (c • h) = c • D.dChrist g gi h := by
  funext a i j
  unfold dChrist christ dInv
  simp only [Pi.smul_apply, smul_eq_mul, D.mul, hc]
  tens_ring

theorem dRic_smul {c : R} (hc : ∀ i, D i c = 0) :
    D.dRic g gi (c • h) = c • D.dRic g gi h := by
  funext i j
  unfold dRic dCurvature
  simp only [Pi.smul_apply, dChrist_smul _ _ _ _ hc, smul_eq_mul, D.mul, hc]
  tens_ring

end Linearity

variable {g gi h : ι → ι → R}

open scoped DualNumber
open TrivSqZeroExt

variable [DecidableEq ι]

/-! ## Linearized symmetries and Bianchi -/

theorem dRic_symm (hg : Pair g gi) (hh : Symm h) :
    Symm (D.dRic g gi h) := by
  intro i j
  have p := D.onDual.ric_symm (hg.dual hh) i j
  rw [ric_dual] at p
  exact congrArg snd p

theorem dEin_symm (hg : Pair g gi) (hh : Symm h) :
    Symm (D.dEin g gi h) := by
  intro i j
  have p := D.onDual.ein_symm (hg.dual hh) i j
  rw [ein_dual] at p
  exact congrArg snd p

set_option backward.isDefEq.respectTransparency.types false in
theorem dEin_bianchi_add (hg : Pair g gi) (hh : Symm h)
    {Λ : R} (hd : ∀ i, D i Λ = 0) :
    D.div2 g gi (D.dEin g gi h + Λ • h) = -D.dDiv2 g gi h (D.ein g gi + Λ • g) := by
  let A : R[ε] := ⟨Λ, 0⟩
  have hA (i : ι) : D.onDual i A = 0 := ext (hd i) (D.zero i)
  have aux (T S : ι → ι → R) :
      dual2 T S + A • dual2 g h = dual2 (T + Λ • g) (S + Λ • h) := by
    funext i j
    simp only [A, dual2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ext rfl ?_
    simp only [snd_add, snd_mk, DualNumber.snd_mul, fst_mk, zero_mul, add_zero]
  funext i
  have p := congrFun (D.onDual.div2_ein_add (hg.dual hh) hA) i
  rw [ein_dual, aux, div2_dual] at p
  exact eq_neg_of_add_eq_zero_left (congrArg snd p)

theorem dEin_bianchi (hg : Pair g gi) (hh : Symm h) :
    D.div2 g gi (D.dEin g gi h) = -D.dDiv2 g gi h (D.ein g gi) := by
  simpa only [zero_smul, add_zero] using D.dEin_bianchi_add hg hh D.zero

/-! ## Covariant formulas -/

omit [DecidableEq ι] in
private theorem nabla32_symm (g gi : ι → ι → R) (hh : Symm h) (i j : ι) :
    Symm (D.nabla3 g gi (D.nabla2 g gi h) i j) := by
  intro k l
  unfold nabla3
  rw [D.nabla2_symm g gi hh j k l]
  tens_ring [D.nabla2_symm g gi hh]

private theorem hess_trace (hg : Pair g gi) (h : ι → ι → R) (i j : ι) :
    D.hess g gi (trace gi h) i j =
      ∑ k, ∑ l, gi k l * D.nabla3 g gi (D.nabla2 g gi h) i j k l := by
  unfold hess nabla1
  simp only [D.trace_nabla hg h]
  unfold trace nabla3
  simp only [D.sum, D.mul]
  tens_ring [D.metric_compat_inv hg]

theorem dChrist_nabla (hg : Pair g gi) (hh : Symm h) (a i j : ι) :
    D.dChrist g gi h a i j = ∑ k, gi a k *
      (D.nabla2 g gi h i j k + D.nabla2 g gi h j i k - D.nabla2 g gi h k i j) * half := by
  have hd : D.christ g (dInv gi h) a i j =
      -∑ k, ∑ l, gi a k * h k l * D.christ g gi l i j := by
    unfold christ dInv
    tens_ring
  unfold dChrist nabla2
  rw [hd, christ]
  tens_ring [hh, D.christ_symm hg.symm gi]

theorem dRic_nabla (hg : Pair g gi) (hh : Symm h) (i j : ι) :
    let H := D.nabla3 g gi (D.nabla2 g gi h)
    2 * D.dRic g gi h i j = ∑ k, ∑ l, gi k l *
      (H k i j l + H k j i l - H k l i j - (H i j k l + H j i k l) * half) := by
  intro H
  -- Tensor derivative of the connection variation.
  let A := D.dChrist g gi h
  let Γ := D.christ g gi
  have cov (p a i j : ι) :
      D p (A a i j) =
        (∑ l, gi a l * (H p i j l + H p j i l - H p l i j) * half) +
          ∑ b, (Γ b p i * A a b j + Γ b p j * A a i b - Γ a p b * A b i j) := by
    unfold H A Γ nabla3
    simp only [D.dChrist_nabla hg hh, D.sum, D.mul, D.sub, D.add, D.rat]
    tens_ring [D.metric_compat_inv hg]
  unfold A Γ H at cov
  unfold H dRic dCurvature
  tens_ring [cov, hg.symm_inv, D.christ_symm hg.symm gi, D.nabla32_symm g gi hh,
    ← D.hess_trace hg h, D.hess_symm hg (trace gi h)]

theorem dRic_wave (hg : Pair g gi) (hh : Symm h) (i j : ι) :
    2 * D.dRic g gi h i j = -D.box2 g gi h i j +
      D.nabla1 g gi (D.div2 g gi h) i j + D.nabla1 g gi (D.div2 g gi h) j i -
      D.hess g gi (trace gi h) i j +
      (∑ k, ∑ l, gi k l * (D.ric g gi i k * h j l + D.ric g gi j k * h i l)) -
      2 * ∑ k, ∑ l, ∑ a, ∑ b,
        D.riem g gi i k j l * gi k a * gi l b * h a b := by
  have dv (i j : ι) :
      D.nabla1 g gi (D.div2 g gi h) i j =
        ∑ k, ∑ l, gi k l * D.nabla3 g gi (D.nabla2 g gi h) i k l j := by
    unfold nabla1 div2 nabla3
    simp only [D.sum, D.mul]
    tens_ring [D.metric_compat_inv hg]
  unfold box2
  rw [D.dRic_nabla hg hh, dv, dv]
  -- Commute derivatives and express curvature terms via Riemann.
  tens_ring [← D.hess_trace hg h, D.hess_symm hg (trace gi h),
    hg.symm_inv, D.nabla32_symm g gi hh, D.nabla2_comm hg h,
    D.curvature_riem hg, D.ric_riem hg, hh, D.riem_exchange hg, D.riem_skew_left hg]

theorem dRic_conformal (hg : Pair g gi) (f : R) (i j : ι) :
    D.dRic g gi (f • g) i j =
      -(((Fintype.card ι : R) - 2) * half * D.hess g gi f i j) -
        D.box g gi f * half * g i j := by
  have hs : Symm (f • g) := fun a b => congrArg (f * ·) (hg.symm a b)
  have dd (i j k l : ι) :
      D.nabla3 g gi (D.nabla2 g gi (f • g)) i j k l =
        D.hess g gi f i j * g k l := by
    unfold nabla3 hess nabla1
    simp only [D.nabla2_smul_metric hg, D.mul]
    tens_ring [D.metric_compat hg]
  unfold box trace
  tens_ring [D.dRic_nabla hg hs, dd, hg.symm, hg.symm_inv, hg.mul, D.hess_symm hg f]

theorem dScal_conformal (hg : Pair g gi) (f : R) :
    D.dScal g gi (f • g) =
      -(((Fintype.card ι : R) - 1) * D.box g gi f) - f * D.scal g gi := by
  have dr := D.dRic_conformal hg f
  unfold dScal dInv scal box trace
  unfold box trace at dr
  simp only [Pi.smul_apply, smul_eq_mul]
  tens_ring [dr, hg.symm, hg.symm_inv, hg.mul]

theorem dRic_self (hg : Pair g gi) :
    D.dRic g gi g = 0 := by
  funext i j
  simpa [box, trace, hess, nabla1] using D.dRic_conformal hg 1 i j

theorem dEin_self (hg : Pair g gi) :
    D.dEin g gi g = 0 := by
  have ds : D.dScal g gi g = -D.scal g gi := by
    simpa [box, trace, hess, nabla1] using D.dScal_conformal hg 1
  funext i j
  unfold dEin
  simp [ds, D.dRic_self hg]

/-! ## Infinitesimal covariance -/

private theorem dInv_lie (hg : Pair g gi) (V : ι → R) (i j : ι) :
    dInv gi (D.lie V g) i j =
      ∑ a, (V a * D a (gi i j) - D a (V i) * gi a j - D a (V j) * gi i a) := by
  have dg (a i j : ι) : D a (gi i j) =
      -∑ b, ∑ c, gi i b * D a (g b c) * gi c j :=
    deriv_metric_inv (D.derivation a) hg i j
  unfold dInv lie
  tens_ring [dg, hg.symm, hg.symm_inv, hg.mul]

omit [DecidableEq ι] in
/-- Infinitesimal covariance for an arbitrary connection. -/
private theorem dCurvature_affine (V : ι → R) {Γ H : ι → ι → ι → R}
    (h : ∀ a i j, H a i j = D i (D j (V a)) +
      ∑ k, (V k * D k (Γ a i j) - D k (V a) * Γ k i j +
        D i (V k) * Γ a k j + D j (V k) * Γ a i k)) (a b i j : ι) :
    let C := D.curvature Γ
    D.dCurvature Γ H a b i j =
      ∑ k, (V k * D k (C a b i j) - D k (V a) * C k b i j +
        D b (V k) * C a k i j + D i (V k) * C a b k j + D j (V k) * C a b i k) := by
  intro C
  unfold dCurvature C curvature
  simp only [h, D.add, D.sum, D.sub, D.mul]
  tens_ring [D.swapMat (fun b a => D b (V a)), D.swapVec V, D.swapArray3 Γ]

theorem dChrist_lie (hg : Pair g gi) (V : ι → R) (k i j : ι) :
    D.dChrist g gi (D.lie V g) k i j = D i (D j (V k)) +
      ∑ a, (V a * D a (D.christ g gi k i j) - D a (V k) * D.christ g gi a i j +
        D i (V a) * D.christ g gi k a j + D j (V a) * D.christ g gi k i a) := by
  unfold dChrist christ
  simp only [D.dInv_lie hg]
  unfold lie
  simp only [D.sum, D.add, D.sub, D.mul, D.rat]
  tens_ring [D.swapMat g, D.swapVec V, hg.symm, hg.symm_inv, hg.mul]

theorem dRic_lie (hg : Pair g gi) (V : ι → R) :
    D.dRic g gi (D.lie V g) = D.lie V (D.ric g gi) := by
  funext i j
  unfold dRic
  simp only [D.dCurvature_affine V (D.dChrist_lie hg V)]
  unfold lie ric
  simp only [D.sum]
  tens_ring

theorem dScal_lie (hg : Pair g gi) (V : ι → R) :
    D.dScal g gi (D.lie V g) = ∑ i, V i * D i (D.scal g gi) := by
  unfold dScal scal trace
  rw [D.dRic_lie hg]
  simp only [D.dInv_lie hg, D.sum, D.mul]
  unfold lie
  tens_ring

theorem dEin_lie (hg : Pair g gi) (V : ι → R) :
    D.dEin g gi (D.lie V g) = D.lie V (D.ein g gi) := by
  funext i j
  unfold dEin
  rw [D.dRic_lie hg, D.dScal_lie hg]
  unfold lie ein
  simp only [D.sub, D.mul, D.rat]
  tens_ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff
