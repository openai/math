module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More.HubSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MoreOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Sys
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.HubEstimate

/-!
# Strict size estimates on hub gauges, including unbounded arity

Ordinary estimates here. For scalar coefficients the formula via
specs gives the stronger scale-efficient estimates in terms of
frame rectangle widths directly.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open Log P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} {C : Context}
  {X : I → Ribbon} {v : I → Place ℚ} {k l : I → ℝ}

namespace Ctrl

theorem hub_unary (hx : Ctrl C u X)
    (he : ∀ i, (X i).leaves = ∅) (hu : ∀ i, (X i).axes C = {(X i).star.root})
    (mv : ExpLin u (fun i => (v i).sizeR)) (mk : ExpLin u k) (ml : ExpLin u l) :
    C.tame.GoodObj u (fun i => ((X i).hub C (v i) (k i) (l i)).raw) := by
  exact hx.hub_solo he hu mv mk ml

end Ctrl

section
variable {X : Ribbon}

theorem face_singleton_of_leaves (he : X.leaves = ∅) :
    (X.star.face : Set ℝ) ⊆ {X.star.root} := by
  intro i hi
  by_contra ne
  have : i ∈ X.leaves := X.mem_leaves.mpr ⟨hi,ne⟩
  simp [he] at this

theorem axes_crop_root (he : X.leaves = ∅) (C) :
    (X.crop C {X.star.root}).axes C = {X.star.root} := by
  rw [X.axes_crop _ (face_singleton_of_leaves he)]
  exact Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (X.root_live _))

end

theorem Ctrl.hub_good (hx : Ctrl C u X)
    (he : ∀ i, (X i).leaves = ∅)
    (mv : Moderate u (fun i => (v i).sizeR)) (mk : Moderate u k) (ml : Moderate u l) :
    C.tame.GoodObj u (fun i => ((X i).hub C (v i) (k i) (l i)).raw) := by
  let s i : Set ℝ := {(X i).star.root}
  refine Knot.Label.good (fun i => ((hx.valid i).more
    (face_singleton_of_leaves (he i)) |>.hub_split (he i) (v i) (k i) (l i)).label)
    ?_ (C.specs_good (hx.fringeRect s).fast)
  obtain ⟨w,hw,uw,vw,kw,lw⟩ :=
    ((boost_poly u).and ((boost_lin u).and (mv.boost.and (mk.boost.and ml.boost)))).exists
  exact (((hx.crop s).mono uw).hub_unary he (fun i => axes_crop_root (he i) C) vw kw lw).mono hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
