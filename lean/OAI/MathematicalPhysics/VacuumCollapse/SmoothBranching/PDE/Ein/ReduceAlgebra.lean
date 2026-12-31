module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Defs

/-!
# Einstein wave reduction: algebra

Calculation of the principal terms for the reduction identities (Ha2.1), and
auxiliary linearity lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

set_option autoImplicit false

open Matrix

local notation "Ix" => Fin 4
local notation "Vec" => V 4
local notation "M" => Mat 4 4

/-! ### Linearity -/

theorem linear_of_add_smul {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {f : X → Y}
    (h : ∀ (t : ℝ) (x y : X), f (x + t • y) = f x + t • f y) :
    IsLinearMap ℝ f := by
  have hadd (x y) : f (x + y) = f x + f y := by
    simpa only [one_smul] using h 1 x y
  refine ⟨hadd, fun t y => add_left_cancel (a := f 0) ?_⟩
  exact (hadd _ _).symm.trans (h t 0 y)

public theorem gamma_linear (g : M) : IsLinearMap ℝ (gamma g) := by
  refine linear_of_add_smul fun t x y => ?_
  ext a i j
  simp only [gamma, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    of_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

public theorem gaugePrincipal_linear (g : M) : IsLinearMap ℝ (gaugePrincipal g) := by
  refine linear_of_add_smul fun t x y => ?_
  funext i
  simp only [gaugePrincipal, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

public theorem symGrad_linear : IsLinearMap ℝ symGrad where
  map_add x y := by unfold symGrad; rw [← map_add]; rfl
  map_smul t x := by unfold symGrad; rw [← map_smul]; rfl

public theorem feed_linear (s : Settings) (g : M) : IsLinearMap ℝ (feed s g) := by
  refine linear_of_add_smul fun t x y => ?_
  simp only [feed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

section
variable (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M)
variable (t : ℝ) (c c' : Vec) (dc dc' : Ix → Vec) (f f' : M)

theorem dFeed_line :
    dFeed s ds g dg (c + t • c') (dc + t • dc') =
    dFeed s ds g dg c dc + t • dFeed s ds g dg c' dc' := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, dFeed, smul_eq_mul, (feed_linear _ _).map_add,
    (feed_linear _ _).map_smul, add_smul, mul_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  exact add_add_add_comm ..

theorem ricExpr_line :
    ricExpr s g (c + t • c') (dc + t • dc') (f + t • f') =
    ricExpr s g c dc f + t • ricExpr s g c' dc' f' := by
  unfold ricExpr
  rw [symGrad_linear.map_add, symGrad_linear.map_smul,
    (feed_linear _ _).map_add, (feed_linear _ _).map_smul,
    smul_add, smul_comm (1 / 2 : ℝ) t, add_sub_add_comm, add_sub_add_comm,
    ← smul_sub, ← smul_sub]

theorem Qfun_linear : IsLinearMap ℝ (Qfun s ds g dg) := by
  refine linear_of_add_smul fun t z z' => ?_
  simp only [Qfun, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [dFeed_line, smul_add (1 / 2 : ℝ), smul_comm (1 / 2 : ℝ) t,
    add_add_add_comm (dFeed s ds g dg _ _), ← smul_add,
    (gaugePrincipal_linear g).map_add, (gaugePrincipal_linear g).map_smul,
    ricExpr_line, add_mulVec, smul_mulVec,
    add_add_add_comm, ← smul_add, smul_add (2 : ℝ), smul_comm (2 : ℝ) t]
end

public theorem fderiv_linear {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [T2Space X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [T2Space Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] {f : X → Y}
    (h : IsLinearMap ℝ f) (x v : X) :
    fderiv ℝ f x v = f v := by
  let L : X →L[ℝ] Y := (h.mk' f).toContinuousLinearMap
  change fderiv ℝ L x v = L v
  rw [L.hasFDerivAt.fderiv]

public theorem Q_apply (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M)
    (z : SourceVars) :
    Q s ds g dg z = Qfun s ds g dg z :=
  fderiv_linear (Qfun_linear ..) 0 z

/-! ### Principal symbol identities -/

public theorem symGrad_apply (dc : Ix → Vec) (i j : Ix) :
    symGrad dc i j = (dc i j + dc j i) / 2 := by
  rw [symGrad, symmMat_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply,
    of_apply, of_apply, smul_eq_mul, mul_comm, div_eq_mul_inv]

theorem sum_congr_symm {u v : Ix → Ix → ℝ}
    (h : ∀ i j, u i j + u j i = v i j + v j i) :
    ∑ i, ∑ j, u i j = ∑ i, ∑ j, v i j := by
  have aux (z : Ix → Ix → ℝ) :
      2 * ∑ i, ∑ j, z i j = ∑ i, ∑ j, (z i j + z j i) := by
    simp only [Finset.sum_add_distrib, two_mul]
    exact congrArg _ Finset.sum_comm
  apply mul_left_cancel₀ (a := (2 : ℝ)) two_ne_zero
  rw [aux, aux]
  simp only [h]

public theorem gaugePrincipal_mulVec {g : M} (hsymm : g.IsSymm) (hdet : g.det ≠ 0)
    (dg : Ix → M) :
    gaugePrincipal g dg = g *ᵥ contractGamma g (gamma g dg) := by
  suffices contractGamma g (gamma g dg) = g⁻¹ *ᵥ gaugePrincipal g dg by
    rw [this, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  funext k
  simp only [contractGamma, gamma, of_apply, mulVec, dotProduct, gaugePrincipal, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => sum_congr_symm fun i j => ?_
  rw [hsymm.inv.apply i j]
  ring

/-- Taking trace-modified divergence of symmetric gradient leaves a wave symbol. -/
public theorem box_symbol {g : M} (hg : g.IsSymm)
    (d : Ix → Ix → Vec) (hswap : ∀ i j, d i j = d j i) :
    gaugePrincipal g (fun i => symGrad (d i)) =
      (1 / 2 : ℝ) • (∑ i, ∑ j, g⁻¹ i j • d i j) := by
  funext k
  simp only [gaugePrincipal, symGrad_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  refine sum_congr_symm fun i j => ?_
  rw [hg.inv.apply i j, hswap k i, hswap k j]
  ring

theorem gamma_trace {g : M} (hg : g.IsSymm) (dg : Ix → M)
    (hs : ∀ i, (dg i).IsSymm) (i : Ix) :
    ∑ a, gamma g dg a a i = ∑ a, ∑ b, g⁻¹ a b * dg i a b / 2 := by
  simp only [gamma, of_apply]
  refine sum_congr_symm fun a b => ?_
  rw [hg.inv.apply a b, (hs a).apply b i, (hs b).apply a i]
  ring

theorem ric_step (γ : Ix → M) (dγ Z : Ix → Ix → M) :
    connectionRic γ (dγ + Z) - connectionRic γ dγ =
      of fun i j => (∑ a, Z a a j i) - ∑ a, Z j a a i := by
  ext i j
  simp only [connectionRic, Matrix.sub_apply, of_apply, Pi.add_apply, Matrix.add_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_sub_add_right_eq_sub, add_sub_add_comm, add_sub_cancel_left]

/-- Ricci symbol: the gauge term plus a wave symbol. -/
public theorem ric_symbol {g : M} (hg : g.IsSymm)
    (γ : Ix → M) (dγ : Ix → Ix → M)
    (d : Ix → Ix → M) (hswap : ∀ i j, d i j = d j i) (hs : ∀ i j, (d i j).IsSymm) :
    connectionRic γ (dγ + fun i => gamma g (d i)) - connectionRic γ dγ =
      symGrad (fun i => gaugePrincipal g (d i)) -
        (1 / 2 : ℝ) • (∑ i, ∑ j, g⁻¹ i j • d i j) := by
  rw [ric_step]
  ext i j
  rw [of_apply, gamma_trace hg (d j) (hs j)]
  simp only [gamma, of_apply, Matrix.sub_apply, symGrad_apply, gaugePrincipal,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hswap a j, (hs j a).apply b i, hswap a i, (hs i a).apply b j,
    (hs a b).apply i j, hswap i j]
  ring

public theorem feed_symm (s : Settings) (g : M) (c : Vec) : (feed s g c).IsSymm := by
  unfold Matrix.IsSymm feed
  rw [transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (c k • feedCol _ _ k).IsSymm
  exact ((isSymm_symmMat _).add (isSymm_symmMat _)).smul _

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein
