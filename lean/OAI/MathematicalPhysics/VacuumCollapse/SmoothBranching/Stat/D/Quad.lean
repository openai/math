module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.JetCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Quadratic and cubic vertices (V.D.1)

The Taylor coefficients of the Einstein operator as graded symmetric tensors.
Coordinates in flattened jets; actions complexify by multilinearity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false

public section

noncomputable section

open scoped Extensions.Matrix

open EAlg WJ Filter
open scoped Topology ContDiff FastInstances

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "J" => Jets ℝ

variable {g : J}

@[expose] def Jets.Regular (g : J) : Prop := (mat (g.part .val)).det ≠ 0

theorem Jets.Regular.eventually (hg : g.Regular) : ∀ᶠ g' in 𝓝 g, g'.Regular := by
  have hv : Continuous (fun g : J => g.part .val) :=
    continuous_pi fun _ => continuous_apply _
  exact (mat.continuous.comp hv).matrix_det.continuousAt.eventually_ne hg

theorem Jets.scale_regular (g : J) (r : ℝ) :
    (g.scale r).Regular ↔ g.Regular := by
  unfold Regular
  rw [Jets.part_scale, show DiffSlot.val.order = 0 from rfl, pow_zero, one_smul]

theorem Jets.Regular.scale (hg : g.Regular) (r : ℝ) : (g.scale r).Regular :=
  (Jets.scale_regular _ _).mpr hg

theorem Jets.toWJ_scale {K : Type} [RCLike K] (r : ℝ) (u : Jets K) :
    (u.scale r).toWJ = scaleJet2 r u.toWJ := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change r ^ 0 • u.toWJ.1.1 = _
    rw [pow_zero, one_smul]; rfl
  · funext i
    change r ^ 1 • u.toWJ.1.2 i = _
    rw [pow_one]; rfl

/-- Einstein operator on flattened jets, density normalization. -/
@[expose] def einMap (g : J) : G := ein 0 g.toWJ

theorem einMap_scale (g : J) (r : ℝ) :
    einMap (g.scale r) = r ^ 2 • einMap g := by
  rw [einMap, Jets.toWJ_scale, ein_scale_zero, einMap]

theorem einMap_cd (hg : g.Regular) : ContDiffAt ℝ ω einMap g :=
  ein_cd contDiffAt_const (Jets.wjEquiv (K := ℝ)).contDiff.contDiffAt hg

theorem fderiv_einMap_ein (hg : g.Regular) (u : J) :
    fderiv ℝ einMap g u = fderiv ℝ (ein 0) g.toWJ u.toWJ := by
  have he : DifferentiableAt ℝ (ein 0) g.toWJ :=
    (ein_cd (n := 1) (x := g.toWJ) contDiffAt_const contDiffAt_id hg).differentiableAt one_ne_zero
  exact DFunLike.congr_fun (he.hasFDerivAt.comp g (Jets.wjEquiv (K := ℝ)).hasFDerivAt).fderiv u

/-! ## Building Taylor coefficients -/

private structure Law (n : ℕ) (f : J → G) : Prop where
  cd ⦃g : J⦄ : g.Regular → ContDiffAt ℝ ω f g
  equiv (r : ℝ) (g : J) : r ^ n • f (g.scale r) = r ^ 2 • f g

private theorem law0 : Law 0 einMap :=
  ⟨fun _ => einMap_cd, fun r g => by rw [pow_zero, one_smul, einMap_scale]⟩

open Classical in
private def step (a : ℝ) (i : JetIx) (f : J → G) (g : J) : G :=
  if g.Regular then a⁻¹ • fderiv ℝ f g (Pi.single i 1) else 0

section

variable {n : ℕ} {f : J → G}

private theorem Law.diff (hf : Law n f) (hg : g.Regular) : DifferentiableAt ℝ f g :=
  (hf.cd hg).differentiableAt (by decide)

private theorem Law.next (hf : Law n f) (a : ℝ) (i : JetIx) :
    Law (i.1.order + n) (step a i f) where
  cd _ hg := by
    refine ContDiffAt.congr_of_eventuallyEq (f := fun g => a⁻¹ • fderiv ℝ f g (Pi.single i 1))
      (contDiffAt_const.fun_smul (((hf.cd hg).fderiv_right le_top).clm_apply contDiffAt_const))
      (hg.eventually.mono fun _ h => ite_eq_left h)
  equiv r g := by
    by_cases hg : g.Regular
    · let l : J →L[ℝ] J := LinearMap.toContinuousLinearMap
        { toFun := Jets.scale r, map_add' := Jets.scale_add r, map_smul' := Jets.scale_smul r }
      have hl := ((hf.diff (hg.scale r)).hasFDerivAt.comp g l.hasFDerivAt).const_smul (r ^ n)
      have hr := (hf.diff hg).hasFDerivAt.const_smul (r ^ 2)
      have e := DFunLike.congr_fun (hl.unique
        (hr.congr_of_eventuallyEq (Eventually.of_forall (hf.equiv r)))) (Pi.single i 1)
      have s : l (Pi.single i 1) = r ^ i.1.order • Pi.single i 1 := by
        funext j
        change r ^ j.1.order • (Pi.single i 1 : J) j = r ^ i.1.order • (Pi.single i 1 : J) j
        rcases eq_or_ne j i with rfl | h
        · rfl
        rw [Pi.single_eq_of_ne h, smul_zero, smul_zero]
      change r ^ n • fderiv ℝ f (g.scale r) (l _) = r ^ 2 • fderiv ℝ f g _ at e
      rw [s, map_smul, smul_comm, ← mul_smul, ← pow_add] at e
      unfold step
      rw [ite_eq_left (hg.scale r), ite_eq_left hg, smul_comm _ a⁻¹, e, smul_comm]
    · have hs := mt (Jets.scale_regular g r).mp hg
      simp only [step, ite_eq_right hs, ite_eq_right hg, smul_zero]

private theorem Law.fderiv_step (hf : Law n f) (a : ℝ) (i : JetIx)
    (hg : g.Regular) (u : J) :
    fderiv ℝ (step a i f) g u =
      a⁻¹ • fderiv ℝ (fderiv ℝ f) g u (Pi.single i 1) := by
  let l : (J →L[ℝ] G) →L[ℝ] G := a⁻¹ • ContinuousLinearMap.apply ℝ G (Pi.single i 1)
  have h := ((hf.cd hg).fderiv_right (m := 1) le_top).differentiableAt one_ne_zero
  exact DFunLike.congr_fun ((l.hasFDerivAt.comp g h.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := step a i f) (hg.eventually.mono fun _ h => ite_eq_left h)).fderiv u

private theorem Law.symm (hf : Law n f) (a b : ℝ) (i j : JetIx) :
    step b i (step a j f) = step b j (step a i f) := by
  funext g
  conv_lhs => rw [step]
  conv_rhs => rw [step]
  split
  · rename_i hg
    rw [hf.fderiv_step _ _ hg, hf.fderiv_step _ _ hg,
      (hf.cd hg).isSymmSndFDerivAt le_top (Pi.single i 1)]
  · rfl

private theorem step_contract (f : J → G) {a : ℝ} (ha : a ≠ 0) (hg : g.Regular) (u : J) :
    fderiv ℝ f g u = a • contract (fun i => step a i f g) u := by
  simp only [step, ite_eq_left hg, smul_contract', smul_inv_smul₀ ha]
  rw [contract_eq_sum]
  exact (reassemble (fderiv ℝ f g) (map_add _) (map_smul _) u).symm

private structure Final (n : ℕ) (f : J → G) : Prop extends Law n f where
  sing ⦃g : J⦄ : ¬g.Regular → f g = 0

private theorem Law.finish (hf : Law n f) (a : ℝ) (i : JetIx) :
    Final (i.1.order + n) (step a i f) :=
  ⟨hf.next a i, fun _ h => ite_eq_right h⟩

private theorem Final.cont (hf : Final n f) (g : J) : Continuous (fun r : ℝ => f (g.scale r)) := by
  by_cases hg : g.Regular
  · have h : Continuous (fun r : ℝ => g.scale r) :=
      (Jets.scale_contDiff (n := 0)).continuous.comp (continuous_id.prodMk continuous_const)
    exact continuous_iff_continuousAt.mpr fun r =>
      (hf.cd (hg.scale r)).continuousAt.comp (f := fun t => g.scale t) h.continuousAt
  rw [show (fun r : ℝ => f (g.scale r)) = fun _ => 0 from funext fun r =>
    hf.sing (mt (g.scale_regular r).mp hg)]
  exact continuous_const

private theorem Final.zero (hf : Final n f) (g : J) (hn : 2 < n) : f g = 0 := by
  have eq : (fun r : ℝ => r ^ (n - 2) • f (g.scale r)) = fun _ => f g := by
    refine Continuous.ext_on (dense_compl_singleton 0) ((continuous_id.pow _).smul (hf.cont g))
      continuous_const fun r (hr : r ≠ 0) => ?_
    apply smul_right_injective _ (pow_ne_zero 2 hr)
    dsimp only
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hn.le, hf.equiv]
  simpa only [zero_pow (Nat.sub_pos_of_lt hn).ne', zero_smul] using (congrFun eq 0).symm

private theorem Final.weight (hf : Final n f) (g : J) (r : ℝ) :
    r ^ (2 - n) • f g = f (g.scale r) := by
  rcases lt_or_ge 2 n with h | h
  · rw [hf.zero _ h, hf.zero _ h, smul_zero]
  refine congrFun (Continuous.ext_on (dense_compl_singleton 0)
    (show Continuous (fun t : ℝ => t ^ (2 - n) • f g) from
      (continuous_id.pow _).smul continuous_const)
    (hf.cont g) (fun t (ht : t ≠ 0) => ?_)) r
  apply smul_right_injective _ (pow_ne_zero n ht)
  dsimp only
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le h, hf.equiv]

end

/-! ## Taylor coefficients -/

/-- Coefficients of the first derivative of `einMap`. -/
def einLin (g : J) : C1 :=
  fun i => step 1 i einMap g

/-- Quadratic coefficient (includes Taylor factor 1/2). -/
def quad (g : J) : C2 :=
  fun i j => step 2 i (step 1 j einMap) g

/-- Cubic coefficient (includes Taylor factor 1/6). -/
def cubic (g : J) : C3 :=
  fun i j k => step 3 i (step 2 j (step 1 k einMap)) g

private theorem final1 (i : JetIx) : Final i.1.order (fun g => einLin g i) :=
  law0.finish 1 i

private theorem final2 (i j : JetIx) :
    Final (i.1.order + j.1.order) (fun g => quad g i j) :=
  (final1 j).toLaw.finish 2 i

private theorem final3 (i j k : JetIx) :
    Final (i.1.order + j.1.order + k.1.order) (fun g => cubic g i j k) := by
  rw [add_assoc]
  exact (final2 j k).toLaw.finish 3 i

theorem einLin_cd (hg : g.Regular) : ContDiffAt ℝ ω einLin g :=
  contDiffAt_pi.mpr fun i => (final1 i).cd hg

theorem quad_cd (hg : g.Regular) : ContDiffAt ℝ ω quad g :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (final2 i j).cd hg

theorem cubic_cd (hg : g.Regular) : ContDiffAt ℝ ω cubic g :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k =>
    (final3 i j k).cd hg

theorem quad_symmetric (g : J) : Symmetric₂ (quad g) :=
  fun i j => congrFun (law0.symm 1 2 i j) g

theorem cubic_symmetric (g : J) : Symmetric₃ (cubic g) where
  left i j := funext fun k => congrFun ((final1 k).toLaw.symm 2 3 i j) g
  right i j k := by rw [cubic, cubic, law0.symm 1 2 j k]

theorem quad_graded (g : J) : Graded₂ (quad g) :=
  fun i j => (final2 i j).zero g

theorem cubic_graded (g : J) : Graded₃ (cubic g) :=
  fun i j k => (final3 i j k).zero g

theorem weight_einLin (r : ℝ) (g : J) :
    weight₁ r (einLin g) = einLin (g.scale r) :=
  funext fun i => (final1 i).weight g r

theorem weight_quad (r : ℝ) (g : J) :
    weight₂ r (quad g) = quad (g.scale r) :=
  funext fun i => funext fun j => (final2 i j).weight g r

theorem weight_cubic (r : ℝ) (g : J) :
    weight₃ r (cubic g) = cubic (g.scale r) :=
  funext fun i => funext fun j => funext fun k => (final3 i j k).weight g r

theorem fderiv_einMap (hg : g.Regular) (u : J) :
    fderiv ℝ einMap g u = contract (einLin g) u :=
  (step_contract einMap one_ne_zero hg u).trans (one_smul ..)

theorem fderiv_einLin (hg : g.Regular) (u : J) :
    fderiv ℝ einLin g u = (2 : ℝ) • contract (quad g) u := by
  funext j
  let p : C1 →L[ℝ] G := ContinuousLinearMap.proj j
  rw [Pi.smul_apply, contract_apply]
  have hd := ((einLin_cd hg).differentiableAt (by decide)).hasFDerivAt
  exact (DFunLike.congr_fun (p.hasFDerivAt.comp g hd).fderiv u).symm.trans
    (step_contract _ two_ne_zero hg u)

theorem fderiv_quad (hg : g.Regular) (u : J) :
    fderiv ℝ quad g u = (3 : ℝ) • contract (cubic g) u := by
  funext j k
  let p : C2 →L[ℝ] G :=
    (ContinuousLinearMap.proj k : C1 →L[ℝ] G).comp (ContinuousLinearMap.proj j)
  rw [Pi.smul_apply, Pi.smul_apply, contract_apply, contract_apply]
  have hd := ((quad_cd hg).differentiableAt (by decide)).hasFDerivAt
  exact (DFunLike.congr_fun (p.hasFDerivAt.comp g hd).fderiv u).symm.trans
    (step_contract _ (by norm_num) hg u)

/-! ## Top part -/

/-- Principal quadratic vertex. -/
@[expose] def quadTop (g : G) : C2 :=
  quad (Jets.const g)

theorem weight_quad_zero (g : J) :
    weight₂ 0 (quad g) = quadTop (g.part .val) := by
  rw [weight_quad, Jets.scale_zero]
  rfl

theorem quadTop_symmetric (g : G) : Symmetric₂ (quadTop g) :=
  quad_symmetric _

theorem quadTop_homogeneous (g : G) : Homogeneous₂ (quadTop g) := by
  have h := (quad_graded (Jets.const g)).homogeneous
  rwa [weight_quad_zero] at h

@[expose] def Jets.constL : G →L[ℝ] J := LinearMap.toContinuousLinearMap
  { toFun := const
    map_add' := fun _ _ => Jets.ext fun d => by
      rw [part_add]
      cases d
      · rfl
      · exact (add_zero (0 : G)).symm
      · exact (add_zero (0 : G)).symm
    map_smul' := fun r _ => Jets.ext fun d => by
      rw [part_smul]
      cases d
      · rfl
      · exact (smul_zero r).symm
      · exact (smul_zero r).symm }

theorem quadTop_cd {g : G} (hg : (mat g).det ≠ 0) : ContDiffAt ℝ ω quadTop g :=
  (quad_cd (g := Jets.constL g) hg).comp g Jets.constL.contDiff.contDiffAt

attribute [local irreducible] quad cubic einLin

@[expose] def contractL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : J) : (JetIx → E) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => contract c u
      map_add' := fun _ _ => add_contract ..
      map_smul' := fun _ _ => smul_contract .. }

private theorem line_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

theorem einMap_line (hg : g.Regular) (u : J) :
    deriv (deriv (fun t : ℝ => einMap (g + t • u))) 0 =
      (2 : ℝ) • act₂ (quad g) u u := by
  have e0 : g + (0 : ℝ) • u = g := by rw [zero_smul, add_zero]
  have hr : (g + (0 : ℝ) • u).Regular := e0.symm ▸ hg
  let a : C1 →L[ℝ] G := contractL u
  have eq : deriv (fun t : ℝ => einMap (g + t • u)) =ᶠ[𝓝 0]
      fun t => a (einLin (g + t • u)) := by
    refine ((line_deriv g u 0).continuousAt.eventually hr.eventually).mono fun t ht => ?_
    exact ((law0.diff ht).hasFDerivAt.comp_hasDerivAt t
      (line_deriv g u t)).deriv.trans (fderiv_einMap ht u)
  have hd := ((einLin_cd hr).differentiableAt (by decide)).hasFDerivAt
  have h := a.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 (line_deriv g u 0))
  refine (h.congr_of_eventuallyEq eq).deriv.trans ?_
  rw [e0, fderiv_einLin hg, map_smul, act₂_contract, act₁_real]
  rfl

private theorem twice {f : ℝ → G} {v : G} (hf : ContDiffAt ℝ ω f 0)
    (hd : HasDerivAt f v 0) :
    deriv (deriv (fun t : ℝ => t • f t)) 0 = (2 : ℝ) • v := by
  have e : deriv (fun t : ℝ => t • f t) =ᶠ[𝓝 0] fun t => t • deriv f t + f t := by
    refine (hf.eventually (by decide)).mono fun t ht => ?_
    exact (deriv_fun_smul differentiableAt_id (ht.differentiableAt (by decide))).trans (by
      rw [(hasDerivAt_id' t).deriv, one_smul])
  have hd₂ : DifferentiableAt ℝ (deriv f) 0 :=
    ((hf.fderiv_right le_top).clm_apply contDiffAt_const).differentiableAt
      (show (1 : ℕ∞ω) ≠ 0 from one_ne_zero)
  have h := ((hasDerivAt_id' (0 : ℝ)).smul hd₂.hasDerivAt).add hd
  refine (h.congr_of_eventuallyEq e).deriv.trans ?_
  rw [zero_smul, one_smul, zero_add, hd.deriv, two_smul]

open Matrix

private def mv (v : G) : Mat 10 10 →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A *ᵥ v
      map_add' := fun _ _ => add_mulVec ..
      map_smul' := fun _ _ => smul_mulVec .. }

/-- Direct quadratic vertex at a constant background. -/
theorem quadTop_diag {g : G} (hg : (mat g).det ≠ 0) (u : J) :
    act₂ (quadTop g) u u =
      ein 0 ((g, u.toWJ.1.2), 0) -
      ∑ i, ∑ j, dA g i j (u.part .val) *ᵥ u.toWJ.2 i j := by
  let v := u.part .val
  let k (t : ℝ) := g + t • v
  let f (t : ℝ) := ein 0 ((k t, u.toWJ.1.2), 0)
  let p (i j : Ix) := mv (u.toWJ.2 i j)
  have hk : ContDiffAt ℝ ω k 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have k0 : k 0 = g := by unfold k; rw [zero_smul, add_zero]
  have hk0 : (mat (k 0)).det ≠ 0 := by rwa [k0]
  have hf : ContDiffAt ℝ ω f 0 :=
    ein_cd contDiffAt_const ((hk.prodMk contDiffAt_const).prodMk contDiffAt_const) hk0
  have hA (i j : Ix) : ContDiffAt ℝ ω (fun g => einA g i j) (k 0) :=
    einA_cd contDiffAt_id hk0 i j
  have hp (i j : Ix) : HasDerivAt (fun t => p i j (einA (k t) i j))
      (dA (k 0) i j v *ᵥ u.toWJ.2 i j) 0 :=
    (p i j).hasFDerivAt.comp_hasDerivAt 0
      (((hA i j).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 (line_deriv g v 0))
  let h (t : ℝ) := t • f t - ∑ i, ∑ j, p i j (einA (k t) i j)
  have hc : ContDiffAt ℝ ω h 0 :=
    (contDiffAt_id.smul hf).sub (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (p i j).contDiff.comp_contDiffAt 0 ((hA i j).comp 0 hk))
  have hd : HasDerivAt h
      (ein 0 ((g, u.toWJ.1.2), 0) -
        ∑ i, ∑ j, dA g i j (u.part .val) *ᵥ u.toWJ.2 i j) 0 := by
    rw [← k0]
    refine HasDerivAt.sub ?_ (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hp i j)
    have dz : HasDerivAt ((fun t : ℝ => t) • f) (f 0) 0 := by
      simpa only [zero_smul, one_smul, zero_add] using
        (hasDerivAt_id' (0 : ℝ)).smul (hf.differentiableAt (by decide)).hasDerivAt
    exact dz
  have eq (t : ℝ) : einMap (Jets.const g + t • u) = t • h t := by
    rw [einMap, Jets.toWJ_add, Jets.toWJ_smul]
    have z : ein 0 ((k t, t • u.toWJ.1.2), 0) = t ^ 2 • f t := by
      simpa only [scaleJet2, scaleJet1, smul_zero] using ein_scale_zero t ((k t, u.toWJ.1.2), 0)
    change ein 0 ((k t, 0 + t • u.toWJ.1.2), 0 + t • u.toWJ.2) = _
    rw [zero_add, zero_add, ein_hess, z]
    simp only [Pi.smul_apply, mulVec_smul, ← Finset.smul_sum, h, sq, mul_smul, smul_sub]
    rfl
  apply smul_right_injective _ (show (2 : ℝ) ≠ 0 from two_ne_zero)
  dsimp only
  rw [quadTop, ← einMap_line (by exact hg), funext eq, twice hc hd]

private def cross (g e : G) (u v : J) : ℝ :=
    (∑ i, ∑ j, u.toWJ.1.2 i ⬝ᵥ (dA g i j e *ᵥ v.toWJ.1.2 j)) / 2 -
    e ⬝ᵥ (∑ i, ∑ j, dA g i j (u.toWJ.1.2 i) *ᵥ v.toWJ.1.2 j) -
    e ⬝ᵥ (∑ i, ∑ j, dA g i j (u.part .val) *ᵥ v.toWJ.2 i j)

private theorem cross_diag {g : G} (hg : (mat g).det ≠ 0) (e : G) (u : J) :
    e ⬝ᵥ act₂ (quadTop g) u u = cross g e u u := by
  rw [quadTop_diag hg]
  simp only [ein, Pi.zero_apply, mulVec_zero, Finset.sum_const_zero, sub_zero, dotProduct_sub]
  rw [dotProduct_comm, moms_fst_dot, zero_mul, add_zero]
  rfl

private theorem cross_quadTop {g : G} (hg : (mat g).det ≠ 0) (e : G) (u v : J) :
    2 * (e ⬝ᵥ act₂ (quadTop g) u v) = cross g e u v + cross g e v u := by
  have hb : cross g e (u + v) (u + v) =
      (cross g e u u + cross g e u v) + (cross g e v u + cross g e v v) := by
    simp only [cross, Jets.toWJ_add, Jets.part_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      map_add, add_mulVec, mulVec_add, add_dotProduct, dotProduct_add, Finset.sum_add_distrib,
      add_div]
    abel
  have h := cross_diag hg e (u + v)
  simp only [act₂_add_left, act₂_add_right, dotProduct_add, cross_diag hg,
    (quadTop_symmetric g).act v u, hb] at h
  linear_combination h

namespace Quad

/-- Mixed symbol and metric derivative. -/
@[expose] def mix (g : G) (ζ η : V 4) : Mat 10 10 :=
  ∑ i, ∑ j, (ζ i * η j) • einA g i j

@[expose] def dMix (g : G) (ζ η : V 4) (e : G) : Mat 10 10 :=
  ∑ i, ∑ j, (ζ i * η j) • dA g i j e

theorem mix_diag (g : G) (ζ : V 4) : mix g ζ ζ = einSymbol g ζ :=
  (einSymbol_eq g ζ).symm

theorem hasDerivAt_mix {g : G} (hg : (mat g).det ≠ 0) (ζ η : V 4) (e : G) :
    HasDerivAt (fun t : ℝ => mix (g + t • e) ζ η) (dMix g ζ η e) 0 := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hd := ((einA_cd (n := 1) contDiffAt_id hg i j).differentiableAt one_ne_zero).hasFDerivAt
  have hd' : HasFDerivAt (fun g => einA g i j) (dA g i j) (g + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact hd
  exact (hd'.comp_hasDerivAt 0 (line_deriv g e 0)).const_smul (ζ i * η j)

theorem dMix_add_left (g : G) (ζ ζ' η : V 4) (e : G) :
    dMix g (ζ + ζ') η e = dMix g ζ η e + dMix g ζ' η e := by
  simp only [dMix, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

theorem dMix_neg_left (g : G) (ζ η : V 4) (e : G) :
    dMix g (-ζ) η e = -dMix g ζ η e := by
  simp only [dMix, Pi.neg_apply, neg_mul, neg_smul, Finset.sum_neg_distrib]

theorem dMix_neg_right (g : G) (ζ η : V 4) (e : G) :
    dMix g ζ (-η) e = -dMix g ζ η e := by
  simp only [dMix, Pi.neg_apply, mul_neg, neg_smul, Finset.sum_neg_distrib]

private theorem cross_plane (g e : G) (ζ η : V 4) (u v : G) :
    cross g e (Jets.plane ζ u) (Jets.plane η v) =
      (u ⬝ᵥ (dMix g ζ η e *ᵥ v)) / 2 -
      e ⬝ᵥ (dMix g ζ η u *ᵥ v) -
      e ⬝ᵥ (dMix g η η u *ᵥ v) := by
  simp only [cross, Jets.toWJ, Jets.part_plane, DiffSlot.monom, dMix, one_smul,
    map_smul, sum_mulVec, smul_mulVec, mulVec_smul, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, mul_smul]
  simp only [smul_eq_mul, mul_left_comm]

end Quad

open Quad

/-- Polarized Euler identity for two phases, real form (no factors of i).
Three placements of the differentiated Legendre symbol, with the first
symmetrized explicitly. Keep the sums in the last two uncollected. -/
theorem quadTop_plane {g : G} (hg : (mat g).det ≠ 0) (ζ η : V 4) (u v e : G) :
    2 * (e ⬝ᵥ act₂ (quadTop g) (Jets.plane ζ u) (Jets.plane η v)) =
      ((u ⬝ᵥ (dMix g ζ η e *ᵥ v)) / 2 -
        e ⬝ᵥ (dMix g ζ η u *ᵥ v) - e ⬝ᵥ (dMix g η η u *ᵥ v)) +
      ((v ⬝ᵥ (dMix g η ζ e *ᵥ u)) / 2 -
        e ⬝ᵥ (dMix g η ζ v *ᵥ u) - e ⬝ᵥ (dMix g ζ ζ v *ᵥ u)) := by
  rw [cross_quadTop hg, cross_plane, cross_plane]

theorem quadTop_plane_opposite {g : G} (hg : (mat g).det ≠ 0) (ζ : V 4) (u e : G) :
    2 * (e ⬝ᵥ act₂ (quadTop g) (Jets.plane ζ u) (Jets.plane (-ζ) u)) =
      -(u ⬝ᵥ (dMix g ζ ζ e *ᵥ u)) := by
  simp only [quadTop_plane hg, dMix_neg_left, dMix_neg_right, neg_mulVec, dotProduct_neg]
  ring

/-! ## Double null cancellation (V.D1)

Short algebra proof: each metric derivative of each mixed-symbol term in
`quadTop_plane` vanishes doubly separately. Indeed to first order the waves
admit a common null flag: the space of covectors aligned at the base point
and orthogonal, to first order, to a reference null covector. Their pairings
all vanish to first order, and each of the polarization tensors viewed
as an endomorphism preserves this space by the Lorenz condition.

No resonance hypothesis is needed except alignment at that point.
-/

local notation "X" => V 4

namespace Quad
open scoped SmoothAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

/-- Vanishing to first order inclusive. -/
structure Vanishes (f : E → ℝ) (x : E) : Prop where
  value : f x = 0
  deriv : HasFDerivAt f (0 : E →L[ℝ] ℝ) x

namespace Vanishes

variable {f g : E → ℝ}

private theorem congr (h : Vanishes f x) (he : g =ᶠ[𝓝 x] f) : Vanishes g x :=
  ⟨he.self_of_nhds.trans h.value, h.deriv.congr_of_eventuallyEq he⟩

private theorem zero : Vanishes (fun _ => (0 : ℝ)) x :=
  ⟨rfl, hasFDerivAt_const _ _⟩

private theorem add (hf : Vanishes f x) (hg : Vanishes g x) :
    Vanishes (fun y => f y + g y) x where
  value := by rw [hf.value, hg.value, add_zero]
  deriv := by simpa only [add_zero] using! hf.deriv.add hg.deriv

private theorem sub (hf : Vanishes f x) (hg : Vanishes g x) :
    Vanishes (fun y => f y - g y) x where
  value := by rw [hf.value, hg.value, sub_zero]
  deriv := by simpa only [sub_zero] using! hf.deriv.sub hg.deriv

private theorem left (hg : Vanishes g x) (hf : ContDiffAt ℝ 1 f x) :
    Vanishes (fun y => f y * g y) x where
  value := by rw [hg.value, mul_zero]
  deriv := by
    simpa only [hg.value, zero_smul, smul_zero, add_zero]
      using! (hf.differentiableAt one_ne_zero).hasFDerivAt.mul hg.deriv

private theorem times (hg : Vanishes g x) (r : ℝ) :
    Vanishes (fun y => r * g y) x :=
  hg.left contDiffAt_const

private theorem dot {ξ η : E → X}
    (hf : ContDiffAt ℝ 1 ξ x) (hg : ContDiffAt ℝ 1 η x)
    (hz : ξ x = 0) (hw : η x = 0) : Vanishes (fun y => ξ y ⬝ᵥ η y) x where
  value := by rw [hz, zero_dotProduct]
  deriv := by
    rw [← Finset.sum_const_zero (s := Finset.univ (α := Ix))]
    refine HasFDerivAt.fun_sum fun i _ => ?_
    simpa only [hz, hw, Pi.zero_apply, zero_smul, add_zero] using!
      ((contDiffAt_pi.mp hf i).differentiableAt one_ne_zero).hasFDerivAt.mul
        ((contDiffAt_pi.mp hg i).differentiableAt one_ne_zero).hasFDerivAt

end Vanishes

private def pair (g : G) (ξ η : X) : ℝ := ξ ⬝ᵥ ((mat g)⁻¹ *ᵥ η)
private def act (g u : G) (ξ : X) : X := mat u *ᵥ (mat g)⁻¹ *ᵥ ξ
private def lvec (g u : G) (ξ : X) : X := lorenz g ξ *ᵥ u

private theorem pc (g : G) (ξ η : X) : pair g ξ η = pair g η ξ := by
  rw [pair, pair, dot_mv, (isSymm_mat g).inv.eq, dotProduct_comm]

private theorem pd (g : G) (ξ η ζ : X) : pair g (ξ - η) ζ = pair g ξ ζ - pair g η ζ :=
  sub_dotProduct ..

private theorem ps (g : G) (a : ℝ) (ξ η : X) : pair g (a • ξ) η = a * pair g ξ η :=
  smul_dotProduct ..

private theorem l_adj (g u : G) (ξ η : X) :
    pair g (lvec g u ξ) η = pair g (lvec g u η) ξ := by
  rw [pair, pair, lvec, lvec, lorenz_mulVec, lorenz_mulVec, mv_dot,
    (isSymm_mat _).eq, dotProduct_comm]

private structure Base (g : E → G) (n : E → X) (x : E) : Prop where
  cg : ContDiffAt ℝ 1 g x
  det : (mat (g x)).det ≠ 0
  cn : ContDiffAt ℝ 1 n x
  null : ∀ᶠ y in 𝓝 x, pair (g y) (n y) (n y) = 0

private structure Aligned (g : E → G) (n ξ : E → X) (x : E) : Prop where
  cd : ContDiffAt ℝ 1 ξ x
  col : ∃ c : ℝ, ξ x = c • n x
  orth : Vanishes (fun y => pair (g y) (ξ y) (n y)) x

/-- Smooth null covector and polarization, aligned with `n` at the test point. -/
structure NullWave (g : E → G) (n ξ : E → X) (u : E → G) (x : E) : Prop where
  cx : ContDiffAt ℝ 1 ξ x
  cu : ContDiffAt ℝ 1 u x
  null : ∀ᶠ y in 𝓝 x, quadChar (g y) (ξ y) = 0
  lor : ∀ᶠ y in 𝓝 x, lorenz (g y) (ξ y) *ᵥ u y = 0
  col : ∃ c : ℝ, c ≠ 0 ∧ ξ x = c • n x

section
variable {g u : E → G} {n ξ η : E → X}

private theorem Base.reg (h : Base g n x) : ∀ᶠ y in 𝓝 x, (mat (g y)).det ≠ 0 :=
  (mat.continuous.matrix_det.continuousAt.comp h.cg.continuousAt).eventually_ne h.det

private theorem Aligned.sub (a : Aligned g n ξ x) (b : Aligned g n η x) :
    Aligned g n (fun y => ξ y - η y) x where
  cd := a.cd.sub b.cd
  col :=
    let ⟨c, hc⟩ := a.col
    let ⟨d, hd⟩ := b.col
    ⟨c - d, by rw [hc, hd, sub_smul]⟩
  orth := (a.orth.sub b.orth).congr (Eventually.of_forall fun _ => pd ..)

private theorem Aligned.smul (a : Aligned g n ξ x) {f : E → ℝ} (hf : ContDiffAt ℝ 1 f x) :
    Aligned g n (fun y => f y • ξ y) x where
  cd := hf.smul a.cd
  col :=
    let ⟨c, hc⟩ := a.col
    ⟨f x * c, by rw [hc, mul_smul]⟩
  orth := (a.orth.left hf).congr (Eventually.of_forall fun _ => ps ..)

private theorem Base.prod (h : Base g n x) (hξ : ContDiffAt ℝ 1 ξ x) (hη : ContDiffAt ℝ 1 η x)
    (hx : ξ x = 0) (hy : η x = 0) :
    Vanishes (fun y => pair (g y) (ξ y) (η y)) x := by
  refine Vanishes.dot hξ ?_ hx (by rw [hy, mulVec_zero])
  have := h.cg
  smooth_at
  exact h.det

private theorem Base.both (h : Base g n x) (a : Aligned g n ξ x) (b : Aligned g n η x) :
    Vanishes (fun y => pair (g y) (ξ y) (η y)) x := by
  obtain ⟨c, hc⟩ := a.col
  obtain ⟨d, hd⟩ := b.col
  have p := h.prod (ξ := fun y => ξ y - c • n y) (η := fun y => η y - d • n y)
    (a.cd.sub (contDiffAt_const.fun_smul h.cn)) (b.cd.sub (contDiffAt_const.fun_smul h.cn))
    (sub_eq_zero.mpr hc) (sub_eq_zero.mpr hd)
  refine ((p.add (a.orth.times d)).add (b.orth.times c)).congr (h.null.mono fun y hy => ?_)
  dsimp only
  rw [pd, ps, pc _ _ (_ - _), pc _ _ (_ - _), pd, pd, ps, ps, hy,
    pc _ (η y) (ξ y), pc _ (n y) (ξ y)]
  ring

private theorem Base.aligned (h : Base g n x) (a : NullWave g n ξ u x) : Aligned g n ξ x := by
  obtain ⟨c, hc, hc'⟩ := a.col
  refine ⟨a.cx, ⟨c, hc'⟩, ?_⟩
  let δ := fun y => ξ y - c • n y
  have d : ContDiffAt ℝ 1 δ x := a.cx.sub (contDiffAt_const.fun_smul h.cn)
  have e : δ x = 0 := sub_eq_zero.mpr hc'
  refine ((h.prod d d e e).times (-1 / (2 * c))).congr ?_
  filter_upwards [h.null, a.null] with y hn (hz : pair _ _ _ = 0)
  dsimp only [δ]
  rw [pd, ps, pc _ _ (_ - _), pc _ _ (_ - _), pd, pd, ps, ps, hn, hz, pc _ (n y)]
  field_simp
  ring

private theorem Base.lv (h : Base g n x) (a : NullWave g n ξ u x)
    (b : Aligned g n η x) :
    Aligned g n (fun y => lvec (g y) (u y) (η y)) x := by
  let f := fun y => lvec (g y) (u y) (η y)
  have cf : ContDiffAt ℝ 1 f x := by
    have := h.cg
    have := a.cu
    have := b.cd
    unfold f lvec
    smooth_at [lorenz_cd]
    exact h.det
  obtain ⟨c, hc, he⟩ := a.col
  have ez : f x = 0 := by
    obtain ⟨d, hd⟩ := b.col
    have : η x = (d * c⁻¹) • ξ x := by rw [hd, he, mul_smul, inv_smul_smul₀ hc]
    unfold f lvec
    rw [this, lorenz_smul, smul_mulVec, a.lor.self_of_nhds, smul_zero]
  refine ⟨cf, ⟨0, ez.trans (zero_smul _ _).symm⟩, ?_⟩
  have p := h.prod (η := fun y => n y - c⁻¹ • ξ y) cf
    (h.cn.sub (contDiffAt_const.fun_smul a.cx)) ez
    (by rw [he, inv_smul_smul₀ hc, sub_self])
  refine p.congr (a.lor.mono fun y hy => ?_)
  dsimp only [f]
  rw [pc _ _ (_ - _), pd, ps, pc _ (ξ y), l_adj _ _ (η y) (ξ y)]
  have z : pair (g y) (lvec (g y) (u y) (ξ y)) (η y) = 0 := by
    rw [lvec, hy, pair, zero_dotProduct]
  rw [z, mul_zero, sub_zero, pc]

private theorem Aligned.congr (a : Aligned g n ξ x) (he : η =ᶠ[𝓝 x] ξ) :
    Aligned g n η x where
  cd := a.cd.congr_of_eventuallyEq he
  col := by rw [he.self_of_nhds]; exact a.col
  orth := a.orth.congr (he.mono fun y h => by dsimp; rw [h])

private theorem Base.actA (h : Base g n x) (a : NullWave g n ξ u x)
    (b : Aligned g n η x) :
    Aligned g n (fun y => act (g y) (u y) (η y)) x := by
  have c := ((tr_cd h.cg a.cu h.det).div_const (2 : ℝ)).neg
  refine ((h.lv a b).sub (b.smul c)).congr (h.reg.mono fun y hy => ?_)
  simp only [act, lvec, lorenz_formula hy, neg_smul, sub_neg_eq_add, sub_add_cancel]

end

section

variable {ι : Type} [Fintype ι]

private theorem dot_d {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ}
    (a : HasDerivAt u u' 0) (b : HasDerivAt v v' 0) :
    HasDerivAt (fun t => u t ⬝ᵥ v t) (u' ⬝ᵥ v 0 + u 0 ⬝ᵥ v') 0 := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp a i).mul (hasDerivAt_pi.mp b i)

private theorem mv_d {A : ℝ → Mat 4 4} {B : Mat 4 4} {v : ℝ → X} {w : X}
    (a : HasDerivAt A B 0) (b : HasDerivAt v w 0) :
    HasDerivAt (fun t => A t *ᵥ v t) (B *ᵥ v 0 + A 0 *ᵥ w) 0 := by
  have a' : HasDerivAt (fun t => (A t : Ix → Ix → ℝ)) (B : Ix → Ix → ℝ) 0 := a
  exact hasDerivAt_pi.mpr fun i => dot_d (hasDerivAt_pi.mp a' i) b

private theorem sharp_d {g e : G} (hg : (mat g).det ≠ 0)
    {v : ℝ → X} {w : X} (b : HasDerivAt v w 0) :
    HasDerivAt (fun t => (mat (g + t • e))⁻¹ *ᵥ v t)
      ((mat g)⁻¹ *ᵥ (w - act g e (v 0))) 0 := by
  let p (t : ℝ) := mat (g + t • e)
  have hp : HasDerivAt p (mat e) 0 :=
    mat.hasFDerivAt.comp_hasDerivAt 0 (line_deriv g e 0)
  have p0 : p 0 = mat g := by unfold p; rw [zero_smul, add_zero]
  have h : (p 0).det ≠ 0 := by rwa [p0]
  have d : HasDerivAt (fun t => (p t)⁻¹)
      (fderiv ℝ (fun A => A⁻¹) (p 0) (mat e)) 0 :=
    (differentiableAt_matrix_inv h).hasFDerivAt.comp_hasDerivAt 0 hp
  have := mv_d d b
  rw [fderiv_matrix_inv h, p0, neg_mulVec, neg_add_eq_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_sub] at this
  exact this

end

/-- A curve of germs through first order in an auxiliary variable.
Both coefficients have property `P`. Used for variation in the metric. -/
private def Through {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : (E → F) → E → Prop) (f : E → ℝ → F) (x : E) : Prop :=
  P (fun y => f y 0) x ∧ ∃ d : E → F, P d x ∧ ∀ᶠ y in 𝓝 x, HasDerivAt (f y) (d y) 0

private def One (f : E → ℝ) (x : E) := ContDiffAt ℝ 1 f x

private theorem Through.of_cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : E → F} {W : F × ℝ → ℝ}
    (hz : ContDiffAt ℝ 1 z x) (hW : ContDiffAt ℝ 2 W (z x, 0)) :
    Through One (fun y t => W (z y, t)) x := by
  have cs := hz.prodMk (contDiffAt_const (c := (0 : ℝ)))
  refine ⟨(hW.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp x cs,
    (fun y => fderiv ℝ W (z y, 0) (0, 1)),
    ((hW.fderiv_right (m := 1) (by decide)).comp x cs).clm_apply contDiffAt_const,
    (cs.continuousAt.eventually (hW.eventually (by decide))).mono fun y hy => ?_⟩
  exact (hy.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const 0 (z y)).prodMk (hasDerivAt_id' _))

private theorem Through.weight {f g : E → ℝ → ℝ}
    (hf : Through One f x) (hg : Through Vanishes g x) :
    Through Vanishes (fun y t => f y t * g y t) x := by
  obtain ⟨a, d, b, hd⟩ := hf
  obtain ⟨c, e, p, he⟩ := hg
  refine ⟨c.left a, (fun y => d y * g y 0 + f y 0 * e y), (c.left b).add (p.left a), ?_⟩
  filter_upwards [hd, he] with y u v
  exact u.mul v

section
variable {g u v e : E → G} {n ξ η θ ζ τ : E → X}

private theorem Aligned.zero (g : E → G) (n : E → X) :
    Aligned g n (fun _ => 0) x where
  cd := contDiffAt_const
  col := ⟨0, (zero_smul _ _).symm⟩
  orth := by
    simp only [pair, zero_dotProduct]
    exact Vanishes.zero

private theorem Aligned.through (a : Aligned g n ξ x) :
    Through (Aligned g n) (fun y _ => ξ y) x :=
  ⟨a, (fun _ => 0), Aligned.zero g n, Eventually.of_forall (fun _ => hasDerivAt_const ..)⟩

private theorem Base.pair_t (h : Base g n x) (a : NullWave g n ξ e x)
    {v w : E → ℝ → X}
    (b : Through (Aligned g n) v x) (c : Through (Aligned g n) w x) :
    Through Vanishes (fun y t => pair (g y + t • e y) (v y t) (w y t)) x := by
  obtain ⟨cv, d, cd, hd⟩ := b
  obtain ⟨cw, z, cz, hz⟩ := c
  refine ⟨?_, (fun y => pair (g y) (d y) (w y 0) +
    pair (g y) (v y 0) (z y - act (g y) (e y) (w y 0))),
    (h.both cd cw).add (h.both cv (cz.sub (h.actA a cw))), ?_⟩
  · simp only [zero_smul, add_zero]; exact h.both cv cw
  filter_upwards [h.reg, hd, hz] with y hy dy zy
  have := dot_d dy (sharp_d (e := e y) hy zy)
  rw [zero_smul, add_zero] at this
  exact this

private theorem line_reg {g : G} (hg : (mat g).det ≠ 0) (e : G) :
    ∀ᶠ t : ℝ in 𝓝 0, (mat (g + t • e)).det ≠ 0 := by
  have hc := mat.continuous.matrix_det.continuousAt.comp (line_deriv g e 0).continuousAt
  exact hc.eventually_ne (by simpa only [Function.comp_apply, zero_smul, add_zero] using hg)

private theorem Base.lv_t (h : Base g n x) (a : NullWave g n ξ e x)
    (b : NullWave g n η u x) (c : Aligned g n ζ x) :
    Through (Aligned g n) (fun y t => lvec (g y + t • e y) (u y) (ζ y)) x := by
  obtain ⟨_, d, cd, hd⟩ := Through.of_cd
    (W := fun z : (G × G × G) × ℝ => tr (z.1.1 + z.2 • z.1.2.1) z.1.2.2 / 2)
    (h.cg.prodMk (a.cu.prodMk b.cu)) (by
      smooth_at [tr_cd]
      simpa only [zero_smul, add_zero] using h.det)
  refine ⟨?_, (fun y => act (g y) (u y) (0 - act (g y) (e y) (ζ y)) - d y • ζ y),
    (h.actA b ((Aligned.zero g n).sub (h.actA a c))).sub (c.smul cd), ?_⟩
  · simp only [zero_smul, add_zero]
    exact h.lv b c
  filter_upwards [h.reg, hd] with y hy dy
  have s := sharp_d (e := e y) hy (hasDerivAt_const (0 : ℝ) (ζ y))
  have z := mv_d (hasDerivAt_const (0 : ℝ) (mat (u y))) s
  rw [zero_mulVec, zero_add] at z
  exact (z.sub (dy.smul_const (ζ y))).congr_of_eventuallyEq
    ((line_reg hy (e y)).mono fun t ht => lorenz_formula ht _ _)

private theorem mix_eq {g : G} (hg : (mat g).det ≠ 0) (ξ η : X) (u v : G) :
    u ⬝ᵥ (mix g ξ η *ᵥ v) =
      (u ⬝ᵥ (dewitt g *ᵥ v)) * pair g ξ η -
      dvol g * pair g (lvec g u η) (lvec g v ξ) := by
  rw [mix, sum_einA, dewitt_symGauge hg, sub_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, mul_comm, ← mulVec_mulVec, smul_mulVec,
    ← mulVec_mulVec, dotProduct_smul, dot_mv u (lorenz g η)ᵀ, transpose_transpose]
  rfl

private theorem mix_d {g : G} (hg : (mat g).det ≠ 0) (e u v : G) (ξ η : X) :
    HasDerivAt (fun t : ℝ => (u ⬝ᵥ (dewitt (g + t • e) *ᵥ v)) * pair (g + t • e) ξ η -
      dvol (g + t • e) * pair (g + t • e) (lvec (g + t • e) u η) (lvec (g + t • e) v ξ))
      (u ⬝ᵥ (dMix g ξ η e *ᵥ v)) 0 := by
  have h := dot_d (hasDerivAt_const (0 : ℝ) u)
    ((mv v).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_mix hg ξ η e))
  rw [zero_dotProduct, zero_add] at h
  exact h.congr_of_eventuallyEq ((line_reg hg e).mono fun t ht => (mix_eq ht ξ η u v).symm)

private theorem Base.mix (h : Base g n x)
    (a : NullWave g n ξ e x) (b : NullWave g n η u x) (c : NullWave g n θ v x)
    (s : Aligned g n ζ x) (t : Aligned g n τ x) :
    Vanishes (fun y => u y ⬝ᵥ (dMix (g y) (ζ y) (τ y) (e y) *ᵥ v y)) x := by
  have f := Through.of_cd
    (W := fun z : ((G × G) × G × G) × ℝ =>
      z.1.2.1 ⬝ᵥ (dewitt (z.1.1.1 + z.2 • z.1.1.2) *ᵥ z.1.2.2))
    ((h.cg.prodMk a.cu).prodMk (b.cu.prodMk c.cu)) (by
      smooth_at [dewitt_cd]
      simpa only [zero_smul, add_zero] using h.det)
  have k := Through.of_cd
    (W := fun z : (G × G) × ℝ => dvol (z.1.1 + z.2 • z.1.2))
    (h.cg.prodMk a.cu) (by
      smooth_at [dvol_cd]
      simpa only [zero_smul, add_zero] using h.det)
  obtain ⟨_, _, vf, df⟩ := f.weight (h.pair_t a s.through t.through)
  obtain ⟨_, _, vk, dk⟩ := k.weight (h.pair_t a (h.lv_t a b t) (h.lv_t a c s))
  refine (vf.sub vk).congr ?_
  filter_upwards [df, dk, h.reg] with y h₁ h₂ hy
  exact (mix_d hy ..).unique (h₁.sub h₂)

private theorem Vanishes.half {f : E → ℝ} (hf : Vanishes f x) :
    Vanishes (fun y => f y / 2) x := by
  simp only [div_eq_inv_mul]
  exact hf.times _

private theorem Base.vertex (h : Base g n x)
    (a : NullWave g n ξ e x) (b : NullWave g n η u x) (c : NullWave g n θ v x)
    (s : Aligned g n ζ x) (t : Aligned g n τ x) :
    Vanishes (fun y => e y ⬝ᵥ act₂ (quadTop (g y))
      (Jets.plane (ζ y) (u y)) (Jets.plane (τ y) (v y))) x := by
  have h₁ := ((h.mix a b c s t).half.sub (h.mix b a c s t)).sub (h.mix b a c t t)
  have h₂ := ((h.mix a c b t s).half.sub (h.mix c a b t s)).sub (h.mix c a b s s)
  refine ((h₁.add h₂).times 2⁻¹).congr (h.reg.mono fun y hy => ?_)
  dsimp only
  rw [← quadTop_plane hy, inv_mul_cancel_left₀ two_ne_zero]

end
end Quad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {g u v e : E → G} {ξ η ζ : E → X}

/-- Double null cancellation, scaled version. -/
theorem quadTop_null_scaled (cg : ContDiffAt ℝ 1 g x) (hg : (mat (g x)).det ≠ 0)
    (a : NullWave g ξ ξ u x) (b : NullWave g ξ η v x) (c : NullWave g ξ ζ e x)
    {σ τ : E → ℝ} (hs : ContDiffAt ℝ 1 σ x) (ht : ContDiffAt ℝ 1 τ x) :
    Vanishes (fun y => e y ⬝ᵥ act₂ (quadTop (g y))
      (Jets.plane (σ y • ξ y) (u y)) (Jets.plane (τ y • η y) (v y))) x := by
  have h : Quad.Base g ξ x := ⟨cg, hg, a.cx, a.null⟩
  exact h.vertex c a b ((h.aligned a).smul hs) ((h.aligned b).smul ht)

/-- Double null cancellation. -/
theorem quadTop_null (cg : ContDiffAt ℝ 1 g x) (hg : (mat (g x)).det ≠ 0)
    (a : NullWave g ξ ξ u x) (b : NullWave g ξ η v x) (c : NullWave g ξ ζ e x) :
    Vanishes (fun y => e y ⬝ᵥ act₂ (quadTop (g y))
      (Jets.plane (ξ y) (u y)) (Jets.plane (η y) (v y))) x := by
  have h : Quad.Base g ξ x := ⟨cg, hg, a.cx, a.null⟩
  exact h.vertex c a b (h.aligned a) (h.aligned b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
