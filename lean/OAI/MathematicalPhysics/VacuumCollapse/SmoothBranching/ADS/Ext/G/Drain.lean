module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Compact covariant Bianchi residual

`resDiv z g h` is the compact divergence by which source errors are measured
in soft repair. Here `g` is compact metric; `h` is an Einstein source in
compact conventions (same as `WAction.B z g`). Its vanishing is WAction
balance. In dimension four and off the wall, the **physical** equivalent is
`z • divCov (phys z g) (phys z h)` (symmetric case).

Below see especially `(resDiv_linear z g).add` etc for linearity and
locality. Similar API to `EE.Spot.divCov_linear`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Cal WAction EE.Spot
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
  [Field F]
  [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E]
  (z : (ι → F) → F) (g : Tensor ι F E)
  {h : Tensor ι F E} {x : ι → F}

/-- Residual divergence. -/
def resDiv (h : Tensor ι F E) (x : ι → F) : ι → E :=
  divC z g h x - (4 : E) • (h x *ᵥ ((g x)⁻¹ *ᵥ dz E z x))

theorem resDiv_eq_zero_iff : resDiv z g h x = 0 ↔ BalanceC z g x h :=
  sub_eq_zero

variable [Streets F] [Spots F F] [Laws F E]

section

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem resDiv_linear : LocalLinear (resDiv z g) where
  add hh hk := by
    unfold resDiv divC
    rw [(divCov_linear g).add hh hk, EE.pair_add, Matrix.add_mulVec,
      add_smul, smul_add, smul_add, add_add_add_comm, add_sub_add_comm]
  smul a hh := by
    unfold resDiv divC
    rw [(divCov_linear g).smul a hh, EE.pair_smul, Matrix.smul_mulVec,
      smul_sub, smul_add, mul_smul, smul_comm _ a, smul_comm (4 : E)]
  congr hh e := by
    unfold resDiv
    rw [divC_congr hh e, hood_self e]

theorem resDiv_congr_metric {g'} (hg : niceM g x) (e : g =ᶠ[hood x] g') :
    resDiv z g h x = resDiv z g' h x := by
  unfold resDiv divC divCov christ
  rw [hood_self e, dm_congr hg e]

end

theorem divCov_prod {a : (ι → F) → E} (ha : nice a x) (hh : niceM h x) :
    divCov g (fun y => a y • h y) x = a x • divCov g h x +
      (h x)ᵀ *ᵥ (((g x)⁻¹)ᵀ *ᵥ fun i => D i a x) := by
  have d : dm (fun y => a y • h y) x =
      a x • dm h x + fun i => D i a x • h x :=
    funext fun i => (dm_smul ha hh i).trans (add_comm ..)
  unfold divCov
  rw [d]
  dsimp only
  have L := EE.divCov_linear (g x)⁻¹ (christ g x)
  rw [← add_zero (a x • h x), L.add, L.smul, add_right_inj]
  funext i
  simp only [EE.divCov, EE.nabla, Matrix.of_apply, Matrix.zero_apply, mul_zero,
    add_zero, Finset.sum_const_zero, sub_zero, Matrix.smul_apply, smul_eq_mul,
    Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [← mul_assoc, mul_comm]

theorem resDiv_smul {a : (ι → F) → E} (ha : nice a x) (hh : niceM h x) :
    resDiv z g (fun y => a y • h y) x =
      a x • resDiv z g h x +
      z x • ((h x)ᵀ *ᵥ (((g x)⁻¹)ᵀ *ᵥ fun i => D i a x)) := by
  unfold resDiv divC
  rw [divCov_prod g ha hh, EE.pair_smul, Matrix.smul_mulVec, smul_sub, smul_add,
    smul_add, mul_smul, smul_comm _ (a x), smul_comm (4 : E), add_right_comm,
    add_sub_right_comm]

theorem resDiv_smul_base {a : (ι → F) → F} (ha : nice a x) (hh : niceM h x) :
    resDiv z g (fun y => a y • h y) x =
      a x • resDiv z g h x + z x • ((h x)ᵀ *ᵥ (((g x)⁻¹)ᵀ *ᵥ dz E a x)) := by
  unfold dz
  simpa only [algebraMap_smul] using resDiv_smul z g (nice_map ha) hh

theorem resDiv_congr_z [LinearOrder F] [IsStrictOrderedRing F] [City F]
    {z'} (hz : nice z x) (e : z =ᶠ[hood x] z') :
    resDiv z g h x = resDiv z' g h x := by
  have t : dz E z x = dz E z' x :=
    funext (D_congr (nice_map hz) (e.fun_comp (algebraMap F E)))
  unfold resDiv divC
  rw [hood_self e, t]

variable {z g}

theorem nice_resDiv (hz : nice z x) (hg : niceM g x) (hd : (g x).det ≠ 0)
    (hh : niceM h x) : niceV (resDiv z g h) x := by
  have u := hg.inv hd
  have c (i j k) : nice (fun y => christ g y i j k) x :=
    (nice_const _).mul (nice_sum fun a => (u i a).mul
      (((nice_dm hg j k a).add (nice_dm hg k j a)).sub (nice_dm hg a j k)))
  have d : niceV (divCov g h) x :=
    fun i => nice_sum fun a => nice_sum fun b => (u a b).mul
      ((nice_dm hh a b i).sub (nice_sum fun j =>
        ((c j a b).mul (hh j i)).add ((c j a i).mul (hh b j))))
  have p : nice (fun y => EE.pair (g y)⁻¹ (h y)) x :=
    nice_sum fun i => nice_sum fun j => (u i j).mul (hh i j)
  have a : niceV (dz E z) x := nice_dz hz
  exact ((d.smul_base hz).add (a.smul p)).sub
    ((hh.mulVec (u.mulVec a)).smul (nice_const _))

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

/-- Vanishing in the interior implies vanishing everywhere, even without an
assumption that the interior is dense (e.g. no `dz ≠ 0` hypothesis needed). -/
theorem resDiv_zero_of_interior (hz : nice z x) (hg : IsMetricAt g x) (hh : niceM h x)
    (hint : ∀ᶠ y in hood x, z y ≠ 0 → resDiv z g h y = 0) : resDiv z g h x = 0 := by
  funext i
  by_contra hn
  have e : z =ᶠ[hood x] fun _ => 0 := by
    have n := (nice_resDiv hz hg.nice hg.det_ne hh i).eventually_ne hn
    filter_upwards [n, hint] with y hny hinty
    by_contra hz'
    exact hny (congrFun (hinty hz') i)
  have d : dz E (fun _ => 0) x = 0 := funext fun i => D_const i _
  apply hn
  rw [resDiv_congr_z z g hz e, resDiv, divC, d, zero_smul, smul_zero, add_zero,
    Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero, sub_zero]

variable [Laws F F] [Theory]
  (hd : Fintype.card ι = 4) (hz : nice z x) (hg : IsMetricAt g x)

include hd hz hg

theorem resDiv_B : resDiv z g (B z g) x = 0 := by
  apply resDiv_zero_of_interior hz hg (nice_B hz hg.nice hg.det_ne)
  filter_upwards [hz.eventually, hg.eventually] with y hy hy' hn
  exact (resDiv_eq_zero_iff ..).mpr (Theory.interior hd hy hy' hn).bianchiB.base

theorem resDiv_dB (hh : SymAt h x) (he : B z g =ᶠ[hood x] 0) :
    resDiv z g (dB z g h) x = 0 := by
  apply resDiv_zero_of_interior hz hg (nice_dB hz hg.nice hg.det_ne hh.nice)
  filter_upwards [hz.eventually, hg.eventually, hh.eventually, hood_hood he]
    with y hy hy' hh' he' hn
  exact (resDiv_eq_zero_iff ..).mpr ((Theory.interior hd hy hy' hn).bianchiB.first hh' he')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
