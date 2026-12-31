module

public import OAI.NumberTheory.Langlands.DG.Left.Rich
public import OAI.NumberTheory.Langlands.DG.Kan

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory Limits

namespace Arity

variable {I : Type} {D : DGCat} [Stable D] {n : I → ℤ} {X : I → D.Obj} {Y : D.Obj}

theorem GSums.value [HasCoproducts.{0} D.Obj] {j : ∀ i, D.Ext (X i) Y (n i)} (h : GSums j) :
    Nonempty (Y ≅ ∐ fun i => D.triCat.shift (X i) (-n i)) := by
  let s i := D.shift (X i) (-n i)
  obtain ⟨e,_⟩ := ((gsums_iff j s).mp h).iso (sigma_sums _)
  exact ⟨e ≪≫ Sigma.mapIso (fun i => (s i).tri_iso.some)⟩

theorem GProds.value [HasProducts.{0} D.Obj] {p : ∀ i, D.Ext Y (X i) (n i)} (h : GProds p) :
    Nonempty (Y ≅ ∏ᶜ fun i => D.triCat.shift (X i) (n i)) := by
  let s i := D.shift (X i) (n i)
  obtain ⟨e,_⟩ := ((gprods_iff p s).mp h).iso (pi_prods _)
  exact ⟨e ≪≫ Pi.mapIso (fun i => (s i).tri_iso.some)⟩

end Arity

namespace Left

theorem Rich.thickened {D : DGCat} [Stable D] [HasProducts.{0} D.Obj]
    [HasCoproducts.{0} D.Obj] (h : Rich D) : Thickened D where
  products := inferInstance
  coproducts := inferInstance
  diag_products _ := inferInstance
  diag_coproducts _ := inferInstance
  pullL r := (h.pull r).right
  pullR r := (h.pull r).left
  vertL i := (h.vertex i).right
  vertR i := (h.vertex i).left
  left_basis {C} i L a X j _ b :=
    ((h.projects (spans_basis b)).sums (h.vertex (K := C.bar) j).coreflect
      (L.obj X) X _ ((vert D (K := C.bar) i).reflects_unit a X)).value
  right_basis {C} j R a Y _ _ b :=
    (h.projects (spans_basis b) (R.obj Y) Y _
      ((vert D (K := C.bar) j).coreflects_counit a Y)).value

end Left

theorem kanLawProof : KanLaw where
  thicken C :=
    ⟨C.op ⇉ vec, inferInstance, C.J, (Left.rich_vec.diag C.op.bar).thickened, C.J_qff,
      C.J_gen.detect⟩

end OAI.NumberTheory.Langlands.DG
