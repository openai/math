module

public import OAI.NumberTheory.Langlands.AG.Cup.API
public import OAI.NumberTheory.Langlands.AG.ECy.Push
import OAI.NumberTheory.Langlands.AG.Cup.Factor
import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Using intersection
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space GD

variable {k : Type} [Field k] [ChowBM k] [ChartChow k]
variable {O X Y : Space k} {G : GD O} {H : GD X} {I : GD Y} {f : X ⟶ O}
variable {d m n : ℤ}

namespace Values

/-- Focus first slot. -/
def first (v : Values O) (f : X ⟶ O) (ls : List H.lineR) (z : ECy X n) :
    H.lineR →ₗ[ℝ] ℝ where
  toFun x := v.app H f (x :: ls) z
  map_add' x y := v.add f ls x y z
  map_smul' r x := v.smul f ls r x z

variable (v : Values O) (f : X ⟶ O)

lemma first_apply (ls : List H.lineR) (z : ECy X n) (x : H.lineR) :
    v.first f ls z x = v.app H f (x :: ls) z := rfl

lemma move (ls ls' : List H.lineR) (x : H.lineR) (z : ECy X n) :
    v.app H f (ls ++ x :: ls') z = v.app H f (x :: (ls ++ ls')) z :=
  v.perm f List.perm_middle z

lemma swap (ls : List H.lineR) (x y : H.lineR) (z : ECy X n) :
    v.app H f (x :: y :: ls) z = v.app H f (y :: x :: ls) z :=
  v.perm f (.swap ..) z

lemma zero_mem {ls : List H.lineR} (h : 0 ∈ ls) (z : ECy X n) : v.app H f ls z = 0 := by
  obtain ⟨_,_,rfl⟩ := List.append_of_mem h
  rw [move, zero]

end Values

variable [Biv (Space k)]

namespace Covariant

omit [Biv (Space k)] in
lemma push_nil {v : Values O} (hv : Covariant G v)
    (hx : Stage G H f) (hxd : DimLE X n) {g : Y ⟶ X}
    (hy : Stage H I g) (hyd : DimLE Y n) (z : ECy Y n) :
    v.app H f [] (ECy.push g z) = v.app I (g ≫ f) [] z := by
  obtain ⟨F,hF⟩ := hy.cart
  exact hv.push hx hxd hy.charted hyd hy.proper F hF (by simp) z

/-- Restricting to a support doesn't change the intersection.
Combine with `Values.zero_mem` to show vanishing. -/
lemma support [ChartDimAPI k] [ECyAPI k]
    {v : Values O} (hv : Covariant G v)
    (hx : Stage G H f) (hxd : DimLE X n) (hy : Charted Y)
    {i : Y ⟶ X} (hi : ClosedImm i)
    (F : Map I H i) (hF : Cart F)
    {ls : List H.lineR} (hl : ∀ x ∈ ls, x ∈ port H)
    (z : ECy X n)
    (hz : ∀ x ∉ Set.range (ptMap i), HasDim x n → ECy.coeff x z = 0) :
    v.app H f ls z = v.app I (i ≫ f) (ls.map (linePull F)) (ECy.part i z) := by
  rw [← hv.push hx hxd hy (hy.dimLE_immersion hx.charted
    (ChartDimAPI.closed_immersion hi) hxd) (.of_closedImm hy hx.charted hi) F hF hl,
    ECy.push_part_of_support hx.charted hy hi hxd hz]

end Covariant

variable [ChartDimAPI k]

omit [ChowBM k] [ChartChow k] [Biv (Space k)] in
/-- Factor through thin image in base dimension. -/
lemma Stage.thin_image (ho : Charted O) (hx : Stage G H f) (hxd : DimLE X d) :
    ∃ (Y : Space k) (i : Y ⟶ O), Thin G d i ∧
      Set.range (ptMap i) = Set.range (ptMap f) ∧ ∃ a : X ⟶ Y, a ≫ i = f := by
  have hc := hx.proper.universallyClosed.isClosedMap.isClosed_range
  refine ⟨_,_, ?_, range_red _, hx.charted.reduced.exists_red_lift _ (Set.Subset.refl _)⟩
  exact ⟨ho.red hc.isLocallyClosed,
    (Slim.range hx.charted ho hxd f).dim_red ho hc, ho.red_closed hc,
    by rw [range_red]; exact hx.stable⟩

variable [Orientation k] {μ : Degree G d}

/-- Length-zero formula: just push cycle into thin space and weigh. -/
lemma Laws.nil {v : Values O} (hv : Laws μ v) (h : μ.Valid)
    (hx : Stage G H f) (hxd : DimLE X d)
    {i : Y ⟶ O} (hy : Thin G d i) (a : X ⟶ Y) (e : a ≫ i = f)
    (z : ECy X d) : v.app H f [] z = μ.mass i (ECy.push a z) := by
  have st := stage_restrict hy.charted h.charted h.fresh.toAiry hy.closed hy.stable
  rw [← hv.mass st hy.dim hy.closed,
    hv.toCovariant.push_nil st hy.dim (hx.of_factor st hy.closed.mono e) hxd, e]

end Cup
end OAI.NumberTheory.Langlands.AG
