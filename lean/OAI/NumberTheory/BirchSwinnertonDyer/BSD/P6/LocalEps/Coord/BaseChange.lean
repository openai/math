module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ET
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base

/-!
# Frames extend at the étale origin

Elementary cochain argument for finite extensions of coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]

open Module

namespace Coord
namespace Row

variable (c : Coord V)
variable (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]
variable [FiniteDimensional ℚ_[p] K]

@[reducible] def et0 := c.et (0 : K) (by simp)

@[reducible] def live0 := (et0 c K).liveTrio

local notation "A" => live0 c ℚ_[p]
local notation "B" => live0 c K

def push : Trio.Map (algebraMap ℚ_[p] K) A B :=
  c.etMap (Algebra.ofId ℚ_[p] K) (continuous_algebraMap _ _) _ _ (map_zero _)

variable {K} (f : K →ₗ[ℚ_[p]] ℚ_[p])

def project : et0 c K →+ et0 c ℚ_[p] where
  toFun x i := f (x i)
  map_zero' := funext fun _ => f.map_zero
  map_add' _ _ := funext fun _ => f.map_add _ _

omit [FiniteDimensional ℚ_[p] K] in
lemma project_rho (g x) :
    (et0 c ℚ_[p]).ρ g (project c f x) = project c f ((et0 c K).ρ g x) := by
  unfold et0
  rw [c.et_ρ, c.et_ρ, tw_zero, tw_zero, one_smul, one_smul]
  exact c.etAct_map f g x

def co (n : ℕ) : (et0 c K).Cochain n →+ (et0 c ℚ_[p]).Cochain n where
  toFun x := ⟨fun g => project c f (x g), continuous_pi fun i =>
    f.continuous_of_finiteDimensional.comp ((continuous_apply i).comp x.continuous)⟩
  map_zero' := ContinuousMap.ext fun _ => (project c f).map_zero
  map_add' _ _ := ContinuousMap.ext fun _ => (project c f).map_add _ _

lemma co_d (n) (x) :
    (et0 c ℚ_[p]).d n (co c f n x) = co c f (n+1) ((et0 c K).d n x) := by
  refine ContinuousMap.ext fun g => ?_
  change _ = project c f ((et0 c K).d n x g)
  rw [CRep.d_apply, CRep.d_apply, Simplex.δ, Simplex.δ, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_zsmul, ← project_rho]; rfl

def onZ (x : (B).Z) : (A).Z :=
  ⟨co c f 1 x.val, Subtype.ext (by
    have hx : (et0 c K).d 1 x.val = 0 := congrArg Subtype.val x.2
    change (et0 c ℚ_[p]).d 1 _ = 0
    rw [co_d, hx, map_zero])⟩

def onH (x : (B).H1) : (A).H1 :=
  (A).q1 (onZ c f ((B).q1_surjective x).choose)

lemma onH_q (x) : onH c f ((B).q1 x) = (A).q1 (onZ c f x) := by
  obtain ⟨z,hz⟩ := (B).q1_eq.mp ((B).q1_surjective ((B).q1 x)).choose_spec
  unfold onH
  apply (A).q1_eq.mpr
  exact ⟨co c f 0 z, (co_d c f 0 z).trans ((congrArg (co c f 1) hz).trans (map_sub ..))⟩

def row : (B).H1 →+ (A).H1 where
  toFun := onH c f
  map_zero' := by
    rw [← (B).q1.map_zero, onH_q, show onZ c f 0 = 0 from Subtype.ext (map_zero (co c f 1)), map_zero]
  map_add' x y := by
    obtain ⟨x,rfl⟩ := (B).q1_surjective x
    obtain ⟨y,rfl⟩ := (B).q1_surjective y
    rw [← map_add, onH_q, onH_q, onH_q, ← map_add]
    exact congrArg _ (Subtype.ext (map_add (co c f 1) x.val y.val))

lemma row_push (x : (A).H1) (z : K) :
    row c f (z • (push c K).h1 x) = f z • x := by
  obtain ⟨x,rfl⟩ := (A).q1_surjective x
  rw [(push c K).h1_q1, ← map_smul (B).q1, ← map_smul (A).q1]
  refine (onH_q ..).trans (congrArg _ (Subtype.ext (ContinuousMap.ext fun g => funext fun i => ?_)))
  change f (z * algebraMap _ K (x.val g i)) = f z * x.val g i
  rw [mul_comm z, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

variable {ι : Type} [Fintype ι]

lemma sum_row (d : Basis ι ℚ_[p] K) (x : (B).H1) :
    ∑ i, d i • (push c K).h1 (row c (d.coord i) x) = x := by
  obtain ⟨x,rfl⟩ := (B).q1_surjective x
  let y (i) := (push c K).z (onZ c (d.coord i) x)
  have e : ∑ i, d i • y i = x := by
    refine Subtype.ext (ContinuousMap.ext fun g => funext fun j => ?_)
    rw [Submodule.coe_sum, ContinuousMap.sum_apply, Finset.sum_apply]
    change ∑ i, d i * algebraMap _ K (d.repr (x.val g j) i) = _
    simpa only [Algebra.smul_def, mul_comm (algebraMap _ K _)] using d.sum_repr (x.val g j)
  refine Eq.trans ?_ (congrArg (B).q1 e)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show row c (d.coord i) ((B).q1 x) = _ from onH_q .., Trio.Map.h1_q1, map_smul]

variable (K)

lemma basis_push (b : Basis ι ℚ_[p] (A).H1) :
    ∃ d : Basis ι K (B).H1, ∀ i, d i = (push c K).h1 (b i) := by
  let y (i) := (push c K).h1 (b i)
  let t := Module.finBasis ℚ_[p] K
  have hi : LinearIndependent K y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    apply t.repr.injective
    rw [map_zero]
    ext j
    apply Fintype.linearIndependent_iff.mp b.linearIndependent (fun k => t.coord j (g k)) _ i
    have h := congrArg (row c (t.coord j)) hg
    rw [map_sum, map_zero] at h
    exact Eq.trans (Finset.sum_congr rfl fun _ _ => (row_push ..).symm) h
  have hs : ⊤ ≤ Submodule.span K (Set.range y) := by
    intro x _
    rw [← sum_row c t x]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    rw [← b.sum_repr (row c (t.coord i) x), map_sum]
    exact Submodule.sum_mem _ (fun j _ => by
      rw [LinearMap.map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  exact ⟨Basis.mk hi hs, Basis.mk_apply hi hs⟩

end Row

lemma et_frames (c : Coord V) (K : Base p) {ι : Type} [Fintype ι] (u : Basis ι ℚ_[p] V.H1) :
    ∃ x : Basis ι K (c.cube (1 : K) 0).H1,
      ∀ i, c.etEquiv 0 (by simp) (x i) = c.etLift K (u i) := by
  obtain ⟨d,hd⟩ := Row.basis_push c K (u.map c.etHere)
  refine ⟨d.map (c.etEquiv 0 (by simp)).symm, fun i => ?_⟩
  rw [Basis.map_apply, LinearEquiv.apply_symm_apply, hd, Basis.map_apply]
  rfl

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
