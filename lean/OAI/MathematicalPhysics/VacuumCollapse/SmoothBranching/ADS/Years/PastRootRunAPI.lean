module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastRootBlock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Analysis of the pair variables

Compare ADS Y setup. Contracts for the injection/extraction and
the weak identity relating Hessians. We use conormal fields as domain.
`SplitAPI` collects some facts not depending on any pair operators from
the action kit; `RunAPI` gives facts on injection/extraction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro RM Action

/-! ### Algebraic facts -/

theorem wavePart_extract [KitPt] (u) :
    wavePart (extractPair u) = injectV† u := by
  rw [extractPair, sumCol_ap, wavePart, sumLeft_sumPair]

theorem ellFlip_ap (x) : ellFlip x = sumPair (sumRight x) (sumLeft x) := by
  rw [ellFlip, sumCol_ap]

theorem ellFlip_ellFlip (x) : ellFlip (ellFlip x) = x := by
  rw [ellFlip_ap, ellFlip_ap, sumRight_sumPair, sumLeft_sumPair, sumPair_parts]

theorem rowFin_ellFlip : ellFlip.RowFin := by
  rw [ellFlip]
  exact rowFin_sumCol rowFin_sumRight rowFin_sumLeft

theorem dag_ellFlip : ellFlip† = ellFlip := by
  rw [ellFlip, sumCol, MatOp.dag_add, MatOp.dag_mul, MatOp.dag_mul,
    MatOp.dag_dag, MatOp.dag_dag, add_comm]

theorem ellFlip_cbar (x) : ellFlip (cbar x) = cbar (ellFlip x) := by
  rw [ellFlip_ap, ellFlip_ap, sumRight_cbar, sumLeft_cbar, cbar_sumPair]

namespace Aligned

variable [Period] {w : ℝ} {x y : RunField}

theorem zero : Aligned w 0 where
  cone := by rw [InCone, MatOp.ap_zero, MatOp.ap_zero]
  tt := by rw [IsTT, MatOp.ap_zero, MatOp.ap_zero]
  mirror := MatOp.ap_zero _
  real := map_zero _

theorem add (h : Aligned w x) (g : Aligned w y) : Aligned w (x+y) where
  cone := by rw [InCone, MatOp.ap_add, MatOp.ap_add, h.cone, g.cone]
  tt := by rw [IsTT, MatOp.ap_add, MatOp.ap_add, h.tt, g.tt]
  mirror := by rw [MatOp.ap_add, h.mirror, g.mirror]
  real := by rw [map_add, h.real, g.real]

theorem neg (h : Aligned w x) : Aligned w (-x) where
  cone := by rw [InCone, MatOp.ap_neg, MatOp.ap_neg, h.cone]
  tt := by rw [IsTT, MatOp.ap_neg, MatOp.ap_neg, h.tt]
  mirror := by rw [MatOp.ap_neg, h.mirror]
  real := by rw [map_neg, h.real]

theorem sub (h : Aligned w x) (g : Aligned w y) : Aligned w (x-y) :=
  sub_eq_add_neg x y ▸ h.add g.neg

theorem smul (h : Aligned w x) (a : ℝ) : Aligned w (a • x) where
  cone := by rw [InCone, MatOp.ap_smul, MatOp.ap_smul, h.cone]
  tt := by rw [IsTT, MatOp.ap_smul, MatOp.ap_smul, h.tt]
  mirror := by rw [MatOp.ap_smul, h.mirror]
  real := by rw [← Complex.coe_smul, map_smulₛₗ, h.real, Complex.conj_ofReal]

end Aligned

/-! ### Split -/

section
attribute [local instance] Swap.sum

class SplitAPI : Prop where
  smooth_sumLeft {I J : Type} [Fintype I] [Fintype J] [HPeriod] :
    Smooth .base 1 0 (sumLeft (I := I) (J := J))
  smooth_sumRight {I J : Type} [Fintype I] [Fintype J] [HPeriod] :
    Smooth .base 1 0 (sumRight (I := I) (J := J))
  cbra_parts {I J : Type} [Fintype I] [Fintype J] [Swap I] [Swap J]
    {x y : CField (I ⊕ J)} (hx : Fits 1 x) (hy : Fits 1 y) :
    cbra x y = cbra (sumLeft x) (sumLeft y) + cbra (sumRight x) (sumRight y)

  smooth_ellFlip [HPeriod] : Smooth .base 1 0 ellFlip

  sumLeft_Wide {I J : Type} [Fintype I] [Fintype J]
    [Request] [Design] [Moment] (i) (x : CField (I ⊕ J)) :
    sumLeft (Wide i x) = Wide i (sumLeft x)
  sumRight_Wide {I J : Type} [Fintype I] [Fintype J]
    [Request] [Design] [Moment] (i) (x : CField (I ⊕ J)) :
    sumRight (Wide i x) = Wide i (sumRight x)

  sumLeft_pane {I J : Type} [Fintype I] [Fintype J]
    [Period] (i) (x : CField (I ⊕ J)) :
    sumLeft (pane i x) = pane i (sumLeft x)
  sumRight_pane {I J : Type} [Fintype I] [Fintype J]
    [Period] (i) (x : CField (I ⊕ J)) :
    sumRight (pane i x) = pane i (sumRight x)

  sumLeft_film {I J : Type} [Fintype I] [Fintype J]
    [Period] (i) (x : CField (I ⊕ J)) :
    sumLeft (film i x) = film i (sumLeft x)
  sumRight_film {I J : Type} [Fintype I] [Fintype J]
    [Period] (i) (x : CField (I ⊕ J)) :
    sumRight (film i x) = film i (sumRight x)

class SplitDeepAPI [Request] [Design] [Scene] : Prop where
  deep_sumLeft {I J : Type} [Fintype I] [Fintype J] :
    Deep (sumLeft (I := I) (J := J))
  deep_sumRight {I J : Type} [Fintype I] [Fintype J] :
    Deep (sumRight (I := I) (J := J))
  deep_ellFlip : Deep ellFlip

export SplitDeepAPI (deep_sumLeft deep_sumRight deep_ellFlip)
export SplitAPI (smooth_sumLeft smooth_sumRight cbra_parts smooth_ellFlip sumLeft_Wide sumRight_Wide
  sumLeft_pane sumRight_pane sumLeft_film sumRight_film)

end

/-! ### Reflections and alignment -/

class AlignedAPI : Prop where
  reflectEll_ap (r x) :
    reflectEll r x =
      sumPair (reflectState r (sumLeft x)) (reflectState r (sumRight x))
  reflectRun_ap (r x) :
    reflectRun r x =
      sumPair (reflectWave r (wavePart x)) (reflectEll r (ellPart x))
  mono [Period] {w w' : ℝ} {x : RunField} (h : Aligned w x) (g : w ≤ w') :
    Aligned w' x
  aligned_film [Period] {w : ℝ} {x : RunField} (h : Aligned w x) (i) :
    Aligned (w + 0.000001) (film i x)
  aligned_pane [Period] {w : ℝ} {x : RunField} (h : Aligned w x) (i) :
    Aligned (w + 0.000001) (pane i x)
  aligned_Wide [Request] [Design] [Moment] {w : ℝ} {x : RunField}
    (h : Aligned w x) (i) :
    Aligned (w + 0.000001) (Wide i x)

export AlignedAPI (reflectEll_ap reflectRun_ap)

namespace Aligned
export AlignedAPI (mono aligned_film aligned_pane aligned_Wide)
end Aligned

/-! ### Pair operators -/

variable [Request] [Design] [Scene] [Kit]

/-- The estimates `Rough .base 1 order` use the *full*
rough calculus on the temporal lane.
They permit e.g. acting on conormal fields without further regularization.

`weak_extract` is the lifted Hessian identity. -/
class RunAPI : Prop where
  rough_ellLift : Rough .base 1 0 .T .T ellLift
  rough_injectPair : Rough .base 1 0.5 .T .T injectPair
  rough_extractPair : Rough .base 1 0 .T .T extractPair

  deep_ellLift : Deep ellLift
  deep_injectPair : Deep injectPair
  deep_extractPair : Deep extractPair

  ellLift_one : OMB .base (full 1) (full 1) ellLift 1
  ellLift_dag_one : OMB .base (full 1) (full 1) (ellLift†) 1

  inject_extract {u : Hy RawField} (hu : Conorm u) :
    Ev (injectPair (extractPair u) = u)
  weak_extract {u : Hy RawField} {t : Hy RunField} (hu : Conorm u) (ht : Conorm t) :
    Ev (cbra (wavePart t) (opPi (wavePart (extractPair u))) +
        cbra (ellPart t) (ellFlip (ellPart (extractPair u))) =
      cbra (injectPair t) (opK u))
  aligned_extract {u : Hy RawField} (hu : Conorm u)
    (hm : Ev (reflectState .wall u = u)) (hr : Ev (cbar u = u)) :
    Ev (Aligned 0.01 (extractPair u))

  inject_formula {t : Hy RunField} (ht : Conorm t) :
    Ev (injectPair t = injectU (wavePart t) + ellLift (ellPart t))
  inject_bar {t : Hy RunField} (ht : Conorm t) :
    Ev (injectPair (cbar t) = cbar (injectPair t))
  inject_reflect {t : Hy RunField} (ht : Conorm t) (r : Reflection) :
    Ev (injectPair (reflectRun r t) = reflectState r (injectPair t))
  inject_of_proj {t s : Hy RunField} (ht : Conorm t) (hs : Conorm s)
    (he : Ev (ellPart t = ellPart s))
    (hw : Ev (projectTT (coneCut 0.01 (wavePart t)) =
      projectTT (coneCut 0.01 (wavePart s)))) :
    Ev (injectPair t = injectPair s)

export RunAPI (rough_ellLift rough_injectPair rough_extractPair
  deep_ellLift deep_injectPair deep_extractPair
  ellLift_one ellLift_dag_one
  inject_extract weak_extract aligned_extract
  inject_formula inject_bar inject_reflect inject_of_proj)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
