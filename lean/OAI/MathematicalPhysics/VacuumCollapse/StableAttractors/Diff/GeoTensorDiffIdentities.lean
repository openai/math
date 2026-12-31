module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# Differential ring identities of differential geometry

We prove curvature symmetries using the ∂∂g + ΓΓ formula. Also Ricci
commutators, Bochner for a closed one-form, and Bianchi (also contracted).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

set_option autoImplicit false

open scoped TensRing

variable {ι R : Type} [CommRing R] [Fintype ι]
variable (D : Diff ι R) {g gi T : ι → ι → R}

-- Symmetry templates for tens_ring (it won't rewrite below e.g. D).

section
omit [Fintype ι]

private theorem d_symm (hg : Symm g) (i j k : ι) :
    D i (g j k) = D i (g k j) := by rw [hg]

private theorem dd_symm (hg : Symm g) (i j k l : ι) :
    D i (D j (g k l)) = D i (D j (g l k)) := by rw [hg]

theorem swapVec (v : ι → R) (i j a : ι) :
    D i (D j (v a)) = D j (D i (v a)) := D.swap ..

theorem swapMat (T : ι → ι → R) (i j a b : ι) :
    D i (D j (T a b)) = D j (D i (T a b)) := D.swap ..

theorem swapArray3 (T : ι → ι → ι → R) (i j a b c : ι) :
    D i (D j (T a b c)) = D j (D i (T a b c)) := D.swap ..

end

theorem lie_symm (V : ι → R) (hT : Symm T) : Symm (D.lie V T) := by
  intro i j
  apply Finset.sum_congr rfl
  intro k _
  rw [hT i j, hT k j, hT i k, add_right_comm]

variable [Algebra ℚ R]

theorem christ_symm (hg : Symm g) (gi : ι → ι → R) (k : ι) :
    Symm (D.christ g gi k) := by
  intro i j
  apply Finset.sum_congr rfl
  intro l _
  rw [hg i j, add_comm (D i _)]

theorem nabla2_symm (g gi : ι → ι → R) (hT : Symm T) (i : ι) :
    Symm (D.nabla2 g gi T i) := by
  intro j k
  unfold nabla2
  rw [hT j k]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [hT a k, hT j a, add_comm]

theorem riem_skew_right (g gi : ι → ι → R) (a b i j : ι) :
    D.riem g gi a b i j = -D.riem g gi a b j i := by
  unfold riem curvature
  tens_ring

variable [DecidableEq ι]
local notation "half" => algebraMap ℚ R (1/2)

theorem christ_lower (hg : Pair g gi) (a i j : ι) :
    ∑ k, g a k * D.christ g gi k i j =
      (D i (g j a) + D j (g i a) - D a (g i j)) * half := by
  unfold christ
  tens_ring [hg.mul]

theorem metric_compat (hg : Pair g gi) (i j k : ι) :
    D i (g j k) = ∑ a, (D.christ g gi a i j * g a k + D.christ g gi a i k * g j a) := by
  tens_ring [hg.symm, D.d_symm hg.symm, D.christ_lower hg]

theorem nabla2_metric (hg : Pair g gi) : D.nabla2 g gi g = 0 := by
  funext i j k
  exact sub_eq_zero.mpr (D.metric_compat hg i j k)

theorem deriv_metric_inv (δ : Derivation ℚ R R) (hg : Pair g gi) (i j : ι) :
    δ (gi i j) = dInv gi (fun a b => δ (g a b)) i j := by
  have hd (a b : ι) := congrArg δ (hg.mul a b)
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, apply_ite δ,
    Derivation.map_one_eq_zero, map_zero, ite_self] at hd
  unfold dInv
  tens_ring [hd, hg.inv.mul]

theorem metric_compat_inv (hg : Pair g gi) (i j k : ι) :
    D i (gi j k) = -∑ a,
      (D.christ g gi j i a * gi a k + D.christ g gi k i a * gi j a) := by
  have hn : D i (gi j k) = dInv gi (fun a b => D i (g a b)) j k :=
    deriv_metric_inv (D.derivation i) hg j k
  rw [hn]
  unfold dInv
  tens_ring [D.metric_compat hg, hg.symm, hg.symm_inv, hg.mul]

theorem trace_nabla (hg : Pair g gi) (T : ι → ι → R) (i : ι) :
    D i (trace gi T) = trace gi (D.nabla2 g gi T i) := by
  unfold trace nabla2
  simp only [D.sum, D.mul]
  tens_ring [D.metric_compat_inv hg]

theorem nabla1_lower (hg : Pair g gi) (V : ι → R) (i j : ι) :
    D.nabla1 g gi (mv g V) i j = ∑ k, D.nablaV g gi V i k * g k j := by
  unfold nabla1 mv nablaV
  simp only [D.sum, D.mul]
  tens_ring [D.metric_compat hg, hg.symm]

theorem nablaV_raise (hg : Pair g gi) (ω : ι → R) (i j : ι) :
    D.nablaV g gi (mv gi ω) i j = ∑ k, D.nabla1 g gi ω i k * gi k j := by
  unfold nablaV mv nabla1
  simp only [D.sum, D.mul]
  tens_ring [D.metric_compat_inv hg, hg.symm_inv]

theorem lie_nablaV (hg : Pair g gi) (V : ι → R) (i j : ι) :
    D.lie V g i j = ∑ k, (D.nablaV g gi V i k * g k j + D.nablaV g gi V j k * g i k) := by
  unfold lie nablaV
  tens_ring [D.metric_compat hg, D.christ_symm hg.symm gi]

theorem lie_raise (hg : Pair g gi) (ω : ι → R) (i j : ι) :
    D.lie (mv gi ω) g i j = D.nabla1 g gi ω i j + D.nabla1 g gi ω j i := by
  rw [D.lie_nablaV hg]
  tens_ring [D.nablaV_raise hg ω, hg.symm, hg.symm_inv, hg.mul]

theorem nabla1_closed (hg : Pair g gi) {ω : ι → R} (hω : D.IsClosed ω) :
    Symm (D.nabla1 g gi ω) := by
  intro i j
  unfold nabla1
  tens_ring [hω, D.christ_symm hg.symm gi]

theorem hess_symm (hg : Pair g gi) (f : R) :
    Symm (D.hess g gi f) :=
  D.nabla1_closed hg fun i j => D.swap i j _

theorem lie_gradVec (hg : Pair g gi) (f : R) (i j : ι) :
    D.lie (D.gradVec gi f) g i j = 2 * D.hess g gi f i j := by
  have h := D.hess_symm hg f i j
  unfold hess at h ⊢
  unfold gradVec
  rw [D.lie_raise hg, ← h, two_mul]

theorem nabla2_smul_metric (hg : Pair g gi) (f : R) (i j k : ι) :
    D.nabla2 g gi (f • g) i j k = D i f * g j k := by
  unfold nabla2
  simp only [Pi.smul_apply, smul_eq_mul, D.mul]
  tens_ring [D.metric_compat hg]

theorem div2_smul_metric (hg : Pair g gi) (f : R) (i : ι) :
    D.div2 g gi (f • g) i = D i f := by
  unfold div2
  tens_ring [D.nabla2_smul_metric hg f, hg.inv.mul]

/-! ## Curvature -/

theorem curvature_riem (hg : Pair g gi) (a b i j : ι) :
    D.curvature (D.christ g gi) a b i j = ∑ c, gi a c * D.riem g gi c b i j := by
  unfold riem
  tens_ring [hg.inv.mul]

theorem ric_riem (hg : Pair g gi) (b j : ι) :
    D.ric g gi b j = ∑ i, ∑ a, gi i a * D.riem g gi a b i j :=
  Finset.sum_congr rfl fun _ _ => D.curvature_riem hg ..

theorem riem_formula (hg : Pair g gi) (a b i j : ι) :
    D.riem g gi a b i j =
      (D i (D b (g a j)) - D i (D a (g b j)) -
       D j (D b (g a i)) + D j (D a (g b i))) * half +
      ∑ c, ∑ k, g c k * (D.christ g gi c a j * D.christ g gi k b i -
        D.christ g gi c a i * D.christ g gi k b j) := by
  have h (a i j k : ι) := congrArg (D k) (D.christ_lower hg a i j)
  simp only [D.sum, D.mul, D.add, D.sub, D.rat, mul_zero, add_zero] at h
  unfold riem curvature
  tens_ring [hg.symm, D.christ_symm hg.symm gi, D.dd_symm hg.symm, D.swapMat g,
    D.metric_compat hg, h]

theorem riem_skew_left (hg : Pair g gi) (a b i j : ι) :
    D.riem g gi a b i j = -D.riem g gi b a i j := by
  rw [D.riem_formula hg, D.riem_formula hg]
  tens_ring [hg.symm]

theorem riem_exchange (hg : Pair g gi) (a b i j : ι) :
    D.riem g gi a b i j = D.riem g gi i j a b := by
  rw [D.riem_formula hg, D.riem_formula hg]
  tens_ring [hg.symm, D.christ_symm hg.symm gi, D.dd_symm hg.symm, D.swapMat g]

theorem riem_cyclic (hg : Pair g gi) (a b i j : ι) :
    D.riem g gi a b i j + D.riem g gi a i j b + D.riem g gi a j b i = 0 := by
  rw [D.riem_formula hg, D.riem_formula hg, D.riem_formula hg]
  tens_ring [hg.symm, D.christ_symm hg.symm gi, D.dd_symm hg.symm, D.swapMat g]

theorem ric_symm (hg : Pair g gi) :
    Symm (D.ric g gi) := by
  intro i j
  rw [D.ric_riem hg, D.ric_riem hg]
  tens_ring [D.riem_exchange hg, hg.symm_inv]

theorem ein_symm (hg : Pair g gi) :
    Symm (D.ein g gi) := by
  intro i j
  unfold ein
  rw [D.ric_symm hg, hg.symm]

theorem nabla1_comm (hg : Pair g gi) (ω : ι → R) (i j k : ι) :
    D.nabla2 g gi (D.nabla1 g gi ω) i j k - D.nabla2 g gi (D.nabla1 g gi ω) j i k =
      -∑ a, D.curvature (D.christ g gi) a k i j * ω a := by
  unfold nabla2 nabla1 curvature
  simp only [D.sub, D.sum, D.mul]
  tens_ring [D.christ_symm hg.symm gi, D.swapVec ω]

theorem nabla2_comm (hg : Pair g gi) (T : ι → ι → R) (i j k l : ι) :
    D.nabla3 g gi (D.nabla2 g gi T) i j k l - D.nabla3 g gi (D.nabla2 g gi T) j i k l =
      -∑ a, (D.curvature (D.christ g gi) a k i j * T a l +
        D.curvature (D.christ g gi) a l i j * T k a) := by
  unfold nabla3 nabla2 curvature
  simp only [D.sub, D.sum, D.mul, D.add]
  tens_ring [D.christ_symm hg.symm gi, D.swapMat T]

theorem bochner (hg : Pair g gi) {ω : ι → R} (hω : D.IsClosed ω) :
    let v := mv gi ω
    let b := D.nabla1 g gi ω
    D.box g gi (bil gi ω ω) * half =
      bil (D.ric g gi) v v + (∑ i, v i * D i (trace gi b)) + pair gi b b := by
  intro v b
  -- First derivative of the squared norm.
  have dn (i : ι) : D i (bil gi ω ω) = 2 * ∑ j, v j * b i j := by
    unfold bil v mv b nabla1
    simp only [D.sum, D.mul]
    tens_ring [hg.symm_inv, D.metric_compat_inv hg]
  -- Differentiate again.
  have hn (i j : ι) : D.hess g gi (bil gi ω ω) i j =
      2 * ∑ k, (D.nablaV g gi v i k * b j k + v k * D.nabla2 g gi b i j k) := by
    unfold hess nabla1 nablaV nabla2
    simp only [dn, D.mul, D.sum, D.ofNat]
    tens_ring
  -- Commute to compute the divergence of b.
  have tr (k : ι) :
      ∑ i, ∑ j, gi i j * D.nabla2 g gi b i j k =
        D k (trace gi b) + ∑ l, D.ric g gi l k * v l := by
    rw [D.trace_nabla hg]
    unfold trace v mv b
    tens_ring [D.nabla2_symm g gi (D.nabla1_closed hg hω), D.nabla1_comm hg ω,
      D.curvature_riem hg, D.ric_riem hg, D.riem_skew_left hg, hg.symm_inv]
  unfold bil at hn
  unfold trace at tr
  unfold box trace bil pair
  tens_ring [hn, tr, D.nablaV_raise hg ω, hg.symm_inv]

/-! ## Differential Bianchi -/

private theorem nabla_riem_skew_left (hg : Pair g gi) (k a b i j : ι) :
    D.nabla4 g gi (D.riem g gi) k a b i j = -D.nabla4 g gi (D.riem g gi) k b a i j := by
  unfold nabla4
  rw [D.riem_skew_left hg a b i j, D.neg]
  tens_ring [D.riem_skew_left hg]

omit [DecidableEq ι] in
private theorem nabla_riem_skew_right (g gi : ι → ι → R) (k a b i j : ι) :
    D.nabla4 g gi (D.riem g gi) k a b i j = -D.nabla4 g gi (D.riem g gi) k a b j i := by
  unfold nabla4
  rw [D.riem_skew_right g gi a b i j, D.neg]
  tens_ring [D.riem_skew_right g gi]

private theorem nabla_ric (hg : Pair g gi) (k b j : ι) :
    D.nabla2 g gi (D.ric g gi) k b j =
      ∑ i, ∑ a, gi i a * D.nabla4 g gi (D.riem g gi) k a b i j := by
  unfold nabla2 nabla4
  simp only [D.ric_riem hg, D.sum, D.mul]
  tens_ring [D.metric_compat_inv hg]

omit [DecidableEq ι] in
private theorem div2_add (g gi T S : ι → ι → R) (i : ι) :
    D.div2 g gi (T + S) i = D.div2 g gi T i + D.div2 g gi S i := by
  unfold div2 nabla2
  simp only [Pi.add_apply, D.add]
  tens_ring

theorem riem_bianchi (hg : Pair g gi) (a b i j k : ι) :
    D.nabla4 g gi (D.riem g gi) k a b i j + D.nabla4 g gi (D.riem g gi) i a b j k +
      D.nabla4 g gi (D.riem g gi) j a b k i = 0 := by
  -- Bundle-covariant derivative on the first two slots only.
  let Γ := D.christ g gi
  let C := D.curvature Γ
  let F (k a b i j : ι) := D k (C a b i j) +
    ∑ c, (Γ a k c * C c b i j - Γ c k b * C a c i j)
  have cyc (a b i j k : ι) : F k a b i j + F i a b j k + F j a b k i = 0 := by
    unfold F C curvature
    simp only [D.add, D.sub, D.sum, D.mul]
    tens_ring [D.swapArray3 Γ]
  -- Lower the index and account for the other two slots.
  have cov (k a b i j : ι) :
      D.nabla4 g gi (D.riem g gi) k a b i j =
        (∑ c, g a c * F k c b i j) -
          ∑ d, (Γ d k i * D.riem g gi a b d j + Γ d k j * D.riem g gi a b i d) := by
    unfold nabla4 riem F C Γ
    simp only [D.sum, D.mul]
    tens_ring [D.metric_compat hg]
  unfold Γ at cov
  tens_ring [cov, cyc, D.riem_skew_right g gi, D.christ_symm hg.symm gi]

theorem div_riem (hg : Pair g gi) (b i j : ι) :
    ∑ k, ∑ a, gi k a * D.nabla4 g gi (D.riem g gi) k a b i j =
      D.nabla2 g gi (D.ric g gi) i b j - D.nabla2 g gi (D.ric g gi) j b i := by
  tens_ring [D.riem_bianchi hg, D.nabla_riem_skew_right g gi, D.nabla_ric hg]

theorem div2_ric (hg : Pair g gi) (j : ι) :
    D.div2 g gi (D.ric g gi) j = D j (D.scal g gi) * half := by
  unfold div2 scal
  rw [D.trace_nabla hg]
  unfold trace
  tens_ring [← D.div_riem hg, D.nabla_ric hg, D.nabla_riem_skew_left hg, hg.symm_inv]

theorem div2_ein (hg : Pair g gi) :
    D.div2 g gi (D.ein g gi) = 0 := by
  funext i
  have h : D.ein g gi = D.ric g gi + (-(D.scal g gi * half)) • g := by
    funext a b
    simp only [ein, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]
  rw [h, D.div2_add, D.div2_ric hg, D.div2_smul_metric hg, D.neg, D.mul, D.rat]
  simp

theorem div2_ein_add (hg : Pair g gi) {Λ : R} (hd : ∀ i, D i Λ = 0) :
    D.div2 g gi (D.ein g gi + Λ • g) = 0 := by
  funext i
  rw [D.div2_add, D.div2_ein hg, D.div2_smul_metric hg, hd, add_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff
