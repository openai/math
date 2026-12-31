module

public import OAI.NumberTheory.Langlands.BUP.Moor
public import OAI.NumberTheory.Langlands.DG.Graph.Dap

/-! Sparse sampling realizes coherent representatives. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory DG Filter

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}}
  [∀ i, Stable (C i)] (K : BUP U C)
  {G : Graph} {H : I → Graph}

/-- Representatives on vertices and edges of a sampled graph. -/
structure Inlet (d : ∀ i, G.Dap (H i))
    (x : ∀ i, (H i).Rep (C i).Obj) (X : G.Rep K.cat.Obj) where
  total : Graph.Dap.Total U.f d
  moor v : K.Moor (fun i => (d i).ok v)
    (fun i h => (x i).obj ((d i).obj v h)) (X.obj v)
  haul {v w} (e : G.edge v w) : (moor v).Haul (moor w) (X.map e)
  sees {v w} (e : G.edge v w) i h a b :
    (haul e).sees i a b = (x i).map ((d i).map e h a b)

variable {K}

/-- Existence directly from issue certificate. -/
theorem Issues.inlet {d : ∀ i, G.Dap (H i)} (t : Graph.Dap.Total U.f d)
    {x : ∀ i, (H i).Rep (C i).Obj} {X : G.Rep K.cat.Obj}
    (h : K.Issues (fun i => (d i).fill (x i)) X) :
    Nonempty (K.Inlet d x X) := by
  obtain ⟨z,h,⟨b⟩⟩ := h
  let a i := (h i).some
  refine ⟨⟨t,fun v => ⟨t.ok v, z.obj v,
    fun i l => Graph.Rep.isoAt (a i) v ≪≫ (d i).iso (x i) v l,
    Graph.Rep.isoAt b v⟩,
    fun {v w} e => ⟨z.map e, b.hom.naturality e⟩, ?_⟩⟩
  intro v w e i h l r
  unfold Moor.Haul.sees
  rw [Iso.inv_comp_eq]
  change (z.post (K.eval i).h).map e ≫ (a i).hom.app w ≫ ((d i).iso (x i) w r).hom =
    ((a i).hom.app v ≫ ((d i).iso (x i) v l).hom) ≫ _
  erw [← Category.assoc,(a i).hom.naturality, Category.assoc,
    (d i).nat (x i) e h l r, Category.assoc]

end OAI.NumberTheory.Langlands.BUP
