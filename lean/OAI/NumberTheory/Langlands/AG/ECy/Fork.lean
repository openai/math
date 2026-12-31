module

public import OAI.NumberTheory.Langlands.AG.ECy.Clip
import OAI.NumberTheory.Langlands.AG.ECy.Push
import OAI.NumberTheory.Langlands.AG.SpaceRed

/-! # Clipping one branch -/

public section
namespace OAI.NumberTheory.Langlands.AG.ECy
open _root_.CategoryTheory Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
  [ChartDimAPI k] [ECyAPI k]
  {X Y Z : Space k} {n : ℤ}
  (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
  (hd : DimLE X n) (hyd : DimLE Y n) (hzd : DimLE Z n)
include hx hy hd hyd

private lemma vanishes_side {f : Y ⟶ X} (hf : PQPProper f)
    {x : X.Pt} (dx : HasDim x n) (off : x ∉ Set.range (ptMap f))
    (y : ECy Y n) :
    coeff x (push f y) = 0 := by
  obtain ⟨_,_,e⟩ := coeff_push hx hy hf hd hyd x dx ∅
    (fun t => iff_of_false (Finset.notMem_empty _) (fun h => off ⟨_,h⟩))
  rw [e,Finset.sum_empty]

include hz hzd

lemma clip_fork {f : Y ⟶ X} {g : Z ⟶ X} (hf : PQPProper f) (hg : PQPProper g)
    (side : IsOpen (ptMap f ⁻¹' (Set.range (ptMap g))ᶜ) ∧
      Dense (ptMap f ⁻¹' (Set.range (ptMap g))ᶜ))
    (y : ECy Y n) (z : ECy Z n) :
    clip (Set.range (ptMap g)) (push f y + push g z) = push g z := by
  apply ext_coeff hx hd
  intro x dx
  rw [coeff_clip hx hd _ _ _ dx,map_add]
  split
  next h =>
    rw [vanishes_side hx hy hd hyd hf dx,zero_add]
    rintro ⟨t,rfl⟩
    have dy := hy.lift_hasDim hx f hyd t dx
    have hr := hy.red side.1.isLocallyClosed
    have mem := hr.hits_dense hy (f := (Y.red _).ι)
      (by unfold DenseRange; rw [range_red]; exact side.2) hyd dy
    rw [range_red] at mem
    exact mem h
  next h => rw [vanishes_side hx hz hd hzd hg dx h]

end OAI.NumberTheory.Langlands.AG.ECy
