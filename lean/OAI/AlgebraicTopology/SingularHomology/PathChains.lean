import OAI.AlgebraicTopology.Excision
import OAI.AlgebraicTopology.GroupoidVanKampen.PathTransport

/-!
Regarding paths as singular chains computes zeroth homology for path-connected spaces and shows that
first homology vanishes on simply connected spaces.
-/

/-! ## Curves and augmentation -/

namespace OAI.AlgebraicTopology.SingularHomology.PathChains

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres LinearMap
open GroupoidVanKampen
open scoped unitInterval
universe u v w
variable {k : Type u} [CommRing k] {X : Type v} {Y : Type w} [TopologicalSpace X]
  [TopologicalSpace Y]
variable {x y z : X}

abbrev pointChain (x : X) : Chains k X 1 := basisChain (ContinuousMap.const _ x)

def curveChain (γ : Curve X) : Chains k X 2 :=
  basisChain (γ.comp (show C(Δ 2,
          I) from Analysis.FunctionSimplex.stdSimplexHomeomorphUnitInterval))

lemma exists_curve (x : Simplex X 2) :
    ∃ γ : Curve X, x = γ.comp Analysis.FunctionSimplex.stdSimplexHomeomorphUnitInterval := by
 let e : Δ 2 ≃ₜ I := Analysis.FunctionSimplex.stdSimplexHomeomorphUnitInterval; exact ⟨x.comp e.symm, ContinuousMap.ext fun y => congrArg x (e.symm_apply_apply y).symm⟩

lemma pushforward_curveChain (x : Curve X) (F : C(X, Y)) :
    (pushforward F (k := k)).f (curveChain x) = curveChain (F.comp x) := by
  rw [curveChain, curveChain, pushforward_basisChain]; rfl

lemma zeroSimplex_eq_const (w : Simplex X 1) : w = ContinuousMap.const _ (w (vertex 0)) :=
  ContinuousMap.ext fun y => congrArg w (Subsingleton.elim y _)

private abbrev curveSimplex (γ : Curve X) : Simplex X 2 :=
  γ.comp (show C(Δ 2, I) from Analysis.FunctionSimplex.stdSimplexHomeomorphUnitInterval)

lemma d_curveChain (x : Curve X) :
    (chain k X).d (curveChain x) = pointChain (x 1)-pointChain (x 0) := by
 have p : (curveSimplex x).comp (skip (0:Fin 2)) (vertex 0) = x 1 := by
   simp [curveSimplex, lift_vertex, skip, vertex]
   apply congrArg x
   apply Subtype.ext
   change (Pi.single (1 : Fin 2) 1 : Fin 2 → ℝ) 1 = 1
   simp
 have r : (curveSimplex x).comp (skip (1:Fin 2)) (vertex 0) = x 0 := by
   simp [curveSimplex, lift_vertex, skip, vertex]
   apply congrArg x
   apply Subtype.ext
   change (Pi.single (0 : Fin 2) 1 : Fin 2 → ℝ) 1 = 0
   simp
 change (chain k X).d (basisChain (curveSimplex x)) = _; rw [d_basisChain, Fin.sum_univ_two, zeroSimplex_eq_const ((curveSimplex x).comp (skip (0 : Fin 2))), p, zeroSimplex_eq_const ((curveSimplex x).comp (skip (1 : Fin 2))), r]; simp [pointChain, sub_eq_add_neg]

lemma const_isBoundary (x : X) : (chain k X).IsBoundary (curveChain (.const I x)) := by
 refine ⟨basisChain (show Simplex X 3 from ContinuousMap.const _ x), ?_⟩
 rw [d_basisChain, Fin.sum_univ_succ, Fin.sum_univ_two]; simp [curveChain]

local instance : ContractibleSpace I := (convex_Icc (𝕜:=ℝ) 0 1).contractibleSpace (by simp)

lemma split_isBoundary (x : Curve X) (t : I) :
    (chain k X).IsBoundary (curveChain (part x 0 t)+curveChain (part x t 1)-curveChain x) := by
 let a := ContinuousMap.id I
 have Z : (chain k I).IsBoundary (curveChain (part a 0 t)+curveChain (part a t 1)-curveChain a) :=
   Spheres.contractible_exactAt _ ((IsCycle.iff_d_eq_zero _).2 (by
   rw [map_sub, map_add, d_curveChain, d_curveChain, d_curveChain]; simp))
 have W := (pushforward x).map_boundary Z; rw [map_sub, map_add, pushforward_curveChain, pushforward_curveChain, pushforward_curveChain] at W; exact W

lemma square_isBoundary (H : ParamSquare X) :
    (chain k X).IsBoundary (curveChain (row H 0)+curveChain (col H 1) -(curveChain
          (col H 0)+curveChain (row H 1))) := by
 let a := ContinuousMap.id (I × I)
 have Z :
     (chain k (I × I)).IsBoundary (curveChain (row a 0)+curveChain
         (col a 1)-(curveChain (col a 0)+curveChain (row a 1))) :=
   Spheres.contractible_exactAt _ ((IsCycle.iff_d_eq_zero _).2 (by
    rw [map_sub, map_add, map_add, d_curveChain, d_curveChain, d_curveChain, d_curveChain]; simp only [row_apply, col_apply]; abel))
 have W := (pushforward H).map_boundary Z; rw [map_sub, map_add, map_add, pushforward_curveChain, pushforward_curveChain, pushforward_curveChain, pushforward_curveChain] at W; exact W

abbrev pathChain (p : Path x y) : Chains k X 2 := curveChain p.toContinuousMap

lemma boundary_of_homotopic {p q : Path x y} (h : Path.Homotopic p q) :
    (chain k X).IsBoundary (pathChain p-pathChain q) := by
 obtain ⟨H⟩ := h; let K : ParamSquare X := ⟨H, H.continuous⟩; let W := square_isBoundary K (k := k)
 rw [show row K 0 = p.toContinuousMap from ContinuousMap.ext H.map_zero_left,
     show row K 1 = q.toContinuousMap from ContinuousMap.ext H.map_one_left,
     show col K 1 = ContinuousMap.const _ y from ContinuousMap.ext (fun t => H.target t),
     show col K 0 = ContinuousMap.const _ x from ContinuousMap.ext (fun t => H.source t)] at W
 apply (show pathChain p-pathChain q = curveChain p.toContinuousMap+curveChain (.const I y)-(curveChain (.const I x)+curveChain q.toContinuousMap)-(curveChain (.const I y) (k := k)-curveChain (.const I x)) by change curveChain _-curveChain _ = _; abel).symm ▸ W.sub ((const_isBoundary y).sub (const_isBoundary x))

lemma trans_isBoundary (p : Path x y) (q : Path y z) :
    (chain k X).IsBoundary (pathChain p+pathChain q-pathChain (p.trans q)) := by
 have W := split_isBoundary (p.trans q).toContinuousMap halfI (k := k); rw [trans_left, trans_right] at W; exact W

lemma d_pathChain (p : Path x y) : (chain k X).d (pathChain p) = pointChain y-pointChain x := by
  simp [pathChain, d_curveChain]

lemma d_point (v : Simplex X 1) : (chain k X).d (basisChain v)= basisChain (default : Simplex X 0) := by rw [d_basisChain]; simp [Subsingleton.elim (v.comp _) (default : Simplex X 0)]
-- Compatibility of selected paths with basis.
variable (b : X)
variable [PathConnectedSpace X]

def basePath (x : X) := PathConnectedSpace.somePath b x

def pathLift : Chains k X 1 →ₗ[k] Chains k X 2 :=
  linearExtension fun x => pathChain (basePath b (x (vertex 0)))

lemma pathLift_pointChain (x : X) : pathLift b (pointChain x) = pathChain (basePath b x) (k := k) :=
  linearExtension_basisChain _ _

end

end OAI.AlgebraicTopology.SingularHomology.PathChains

/-! ## `H` in (ordinary) degrees `0,1` -/

namespace OAI.AlgebraicTopology.SingularHomology.PathChains

noncomputable section

open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap NatChainComplex
  NatChainComplex.Subcomplex Spheres LinearMap GroupoidVanKampen
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X]

section
variable (b : X) [PathConnectedSpace X]

private def pointSection (b : X) : Chains k X 0 →ₗ[k] Chains k X 1 :=
  linearExtension (fun _ => pointChain b)

private lemma d_pathLift (x : Chains k X 1) :
    (chain k X).d (pathLift b x) = x-pointSection b ((chain k X).d x) := by
 refine DFunLike.congr_fun (show (chain k X).d ∘ₗ pathLift b = LinearMap.id -
     pointSection b ∘ₗ (chain k X).d from ?_) x
 apply ext_basisChain; intro v; change (chain k X).d (pathLift b (basisChain v)) = basisChain v-_
 change (chain k X).d (pathLift b (basisChain v)) = basisChain v-pointSection b
   ((chain k X).d (basisChain v))
 rw [d_point, pointSection, linearExtension_basisChain];
 obtain ⟨a, ha⟩ : ∃ a, v = ContinuousMap.const _ a := ⟨_, zeroSimplex_eq_const v⟩; rw [ha]; exact (show (chain k X).d (pathLift b (pointChain a)) = pointChain a-pointChain b by rw [pathLift_pointChain, d_pathChain])

lemma reduced_zero_vanishes : (chain k X).ExactAt 1 := by
 let b := Classical.arbitrary X; intro x h; refine ⟨pathLift b x, ?_⟩; rw [d_pathLift, (IsCycle.iff_d_eq_zero _).mp h, map_zero, sub_zero]

private def augmentation : (ordinary k X).M 0 →ₗ[k] Chains k X 0 := (chain k X).d

def inducedAugmentation : homology k X 0 →ₗ[k] Chains k X 0 :=
 ((ordinary k X).boundary 0).liftQ (augmentation.comp ((ordinary k X).Z 0).subtype) fun x hx => by
   obtain ⟨y, e⟩ := (show (ordinary k X).IsBoundary x.1 from hx); change augmentation x.val = 0; rw [← e]; exact (chain k X).d_d y

lemma homology_zero_equiv : Nonempty (homology k X 0 ≃ₗ[k] k) := by
 let l : Chains k X 0 ≃ₗ[k] k := Finsupp.uniqueLinearEquiv k (α := Simplex X 0) k default
 refine ⟨(LinearEquiv.ofBijective inducedAugmentation ?_).trans l⟩
 constructor
 · intro x y h; obtain ⟨x, hx, rfl⟩ := eq_cl x; obtain ⟨y, hy, rfl⟩ := eq_cl y; apply (cl_eq ..).2
   exact reduced_zero_vanishes (show Chains k X 1 from x-y) ((IsCycle.iff_d_eq_zero _).mpr (by change augmentation (x-y) = 0; rw [map_sub]; exact sub_eq_zero.mpr h))
 intro y; obtain ⟨x, r⟩ := Spheres.nonempty_exactAt_zero y (IsCycle.degree_zero _); exact ⟨cl x (IsCycle.degree_zero (A := ordinary k X) x), r⟩

end
variable [SimplyConnectedSpace X]

lemma boundary_sub_pathLift (b : X) (x : Chains k X 2) :
    (chain k X).IsBoundary (x-pathLift b ((chain k X).d x)) := by
 refine AugmentedSemisimplicialSet.range_le_of_generators (f := .id-pathLift b ∘ₗ (chain k X).d)
   (L := LinearMap.range (chain k X).d) ?_ x
 intro a; change (chain k X).IsBoundary (basisChain a-pathLift b ((chain k X).d (basisChain a)))
 obtain ⟨c, rfl⟩ := exists_curve a
 change (chain k X).IsBoundary (curveChain c-pathLift b ((chain k X).d (curveChain c)))
 rw [d_curveChain, map_sub, pathLift_pointChain, pathLift_pointChain]; let P := asPath c; let A := basePath b (c 0)
 let W :=
   (trans_isBoundary A P (k := k)).add (boundary_of_homotopic (SimplyConnectedSpace.paths_homotopic
         (A.trans P) (basePath b (c 1))))
 rw [show curveChain c-(pathChain (basePath b (c 1))-pathChain (basePath b (c 0))) = pathChain A+pathChain P-pathChain (A.trans P)+(pathChain (A.trans P)- (pathChain (basePath b (c 1)) : Chains k X _)) by change pathChain P-(pathChain (basePath b (c 1))-pathChain A) = _; abel]; exact W

lemma first_vanishes : (chain k X).ExactAt 2 := by
 intro x h; have Q := boundary_sub_pathLift (Classical.arbitrary X) x; rwa [(IsCycle.iff_d_eq_zero _).mp h, map_zero, sub_zero] at Q

end

end OAI.AlgebraicTopology.SingularHomology.PathChains
