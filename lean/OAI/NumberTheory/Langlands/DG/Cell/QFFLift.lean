module

public import OAI.NumberTheory.Langlands.DG.Cell.UnitLift
public import OAI.NumberTheory.Langlands.DG.Cell.PreSolve
public import OAI.NumberTheory.Langlands.DG.Pointwise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory

theorem comp_bijective {A B C : Ch} {f : Chain A B} {g : Chain B C} {n}
    (hg : Function.Bijective (g.homology n)) (hf : Function.Bijective (f.homology n)) :
    Function.Bijective ((g.comp f).homology n) := by
  have h : ⇑((g.comp f).homology n) = ⇑(g.homology n) ∘ ⇑(f.homology n) := by
    funext x
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ x
    rfl
  rw [h]
  exact hg.comp hf

variable {C : DGCat} {D : DGCat}

theorem lift_range (F : Strict C D) (g : Diag K D)
    (x : K.Obj → C.Obj) (e : ∀ i, F.obj (x i) ≅ g.ob i)
    {p} (r : Horizon K p) (hp : p 0)
    (h : ∀ i j n, p n → Function.Bijective ((@F.map (x i) (x j)).homology n)) :
    ∃ (f : Diag K C) (u : (F.post K).obj f ≅ g),
      f.ob = x ∧ ∀ i, atV u.hom i ≍ (e i).hom := by
  choose v hv using fun i => D.π_surjective (e i).inv
  have iso (i) : IsIso (D.π (v i)) := by rw [hv]; infer_instance
  obtain ⟨b,η,pt⟩ := lift_unit F x g v r hp (fun i j n hn =>
    comp_bijective (pre_quasi _ (iso i) _ n) (h i j n hn))
  have : IsIso η := isIso_of_atV _ fun i => (pt i).symm ▸ iso i

  refine ⟨b.out,(asIso η).symm,rfl, fun i => heq_of_eq ?_⟩
  change atV (inv η) i = (e i).hom
  apply (cancel_mono (atV η i)).mp
  rw [← atV_comp,IsIso.inv_hom_id,atV_id,pt,hv]
  exact (e i).hom_inv_id.symm

theorem qff_lift {F : Strict C D} (h : F.QFF) (g : Diag K D)
    (x : K.Obj → C.Obj) (e : ∀ i, F.obj (x i) ≅ g.ob i) :
    ∃ (f : Diag K C) (u : (F.post K).obj f ≅ g),
      f.ob = x ∧ ∀ i, atV u.hom i ≍ (e i).hom :=
  lift_range F g x e (.all _) trivial (fun _ _ _ _ => h _ _ _)

end Cell
end OAI.NumberTheory.Langlands.DG
