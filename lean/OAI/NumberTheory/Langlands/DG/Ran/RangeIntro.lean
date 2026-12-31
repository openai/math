module

public import OAI.NumberTheory.Langlands.DG.Range
public import OAI.NumberTheory.Langlands.DG.ExtEnh
public import OAI.NumberTheory.Langlands.DG.Cell.QFFLift
public import OAI.NumberTheory.Langlands.DG.Cell.QFFPost

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Ran

open DGCat CategoryTheory

variable {C : DGCat.{0}} {D : DGCat} {K : Shape} {p : ℤ → Prop}

/-- Desired properties of a given enhanced functor. -/
structure Good (F : Enh C D) : Prop where
  post {K : Shape} {p} (r : Horizon K p)
    {x y : Diag K C} (w : ∀ i j, F.FFIn (x.ob i) (y.ob j) p) :
    (F.post K).FFIn x y p
  lift {K : Shape} {p} (r : Horizon K p) (z : p 0)
    {X : K.Obj → C.Obj} (w : ∀ i j, F.FFIn (X i) (X j) p)
    (g : Diag K D) (e : ∀ i, F.ob (X i) ≅ g.ob i) :
    ∃ (x : Diag K C) (α : F.comp x ≅ g), x.ob = X ∧ ∀ i, atV α.hom i ≍ (e i).hom

theorem ff (T : Strict C D) (x y) :
    T.enh.FFIn x y p ↔ ∀ n, p n → Function.Bijective ((@T.map x y).homology n) := by
  apply forall₂_congr
  intro n hn
  change Function.Bijective (fun f : C.Ext x y n => T.enh.extMap f) ↔ _
  simp_rw [T.enh_extMap]
  rfl

/-- Rebase source along equality without adjusting RHS of HEq. -/
theorem rebase {x y z : Diag K D} (h : x = y) (α : y ≅ z) :
    ∃ β : x ≅ z, ∀ i, atV β.hom i ≍ atV α.hom i := by
  subst y
  exact ⟨α,fun _ => .rfl⟩

theorem strict (T : Strict C D) : Good T.enh where
  post r _ _ w := by
    rw [T.enh_post,ff]
    exact Cell.post_range T r (fun i j => (ff T _ _).mp (w i j))
  lift r z _ w g e := by
    obtain ⟨x,α,a,b⟩ := Cell.lift_range T g _ e r z (fun i j => (ff T _ _).mp (w i j))
    obtain ⟨β,h⟩ := rebase (T.enh_comp x) α
    exact ⟨x,β,a,fun i => (h i).trans (b i)⟩

end Ran
end OAI.NumberTheory.Langlands.DG
