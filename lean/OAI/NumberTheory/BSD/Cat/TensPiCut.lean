module

public import OAI.NumberTheory.BSD.Cat.TensPiBasic
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.CutPi

/-!
# Distributing boxes over biproducts
-/

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {X Y Z W : C.Obj}

private lemma range_sq_aux {l : X ≅ₒ Z} {r : Y ≅ₒ W} {t : X ⟶ₒ Y} {b : Z ⟶ₒ W}
    (h : Sq l.hom r.hom t b) :
    r.hom.map t.range = b.range := by
  rw [← Hom.range_comp, h.w, Hom.range_comp, Iso.range_hom, Hom.map_top]

private lemma range_prod_aux (f : X ⟶ₒ Y) (g : Z ⟶ₒ W) :
    (f.prodMap g).range = f.range.prod g.range := by
  ext ⟨y,w⟩
  rw [Hom.mem_range, Cut.mem_prod, Hom.mem_range, Hom.mem_range]
  exact ⟨fun ⟨(x,z),h⟩ => ⟨⟨x, congrArg Prod.fst h⟩, ⟨z, congrArg Prod.snd h⟩⟩,
    fun ⟨⟨x,h⟩,⟨z,k⟩⟩ => ⟨(x,z), Prod.ext h k⟩⟩

variable [C.Tensor] {ι : Type} [Finite ι] {A : ι → C.Obj}

@[simp] lemma map_piTens_tens (U : ∀ i, (A i).Cut) (V : X.Cut) :
    (piTens A X).hom.map (Cut.pi U ⊗ₛ V) = Cut.pi fun i => U i ⊗ₛ V := by
  simpa only [Hom.range_tens, Cut.piMap_range, Cut.range_incl] using
    range_sq_aux (piTens_sq (fun i => (U i).incl) V.incl)

@[simp] lemma map_tensPi_tens (U : X.Cut) (V : ∀ i, (A i).Cut) :
    (tensPi X A).hom.map (U ⊗ₛ Cut.pi V) = Cut.pi fun i => U ⊗ₛ V i := by
  simpa only [Hom.range_tens, Cut.piMap_range, Cut.range_incl] using
    range_sq_aux (tensPi_sq U.incl (fun i => (V i).incl))

@[simp] lemma map_piTens_top_tens (A : ι → C.Obj) (V : X.Cut) :
    (piTens A X).hom.map (⊤ ⊗ₛ V) = Cut.pi fun _ => ⊤ ⊗ₛ V := by
  rw [← Cut.pi_top, map_piTens_tens]

@[simp] lemma map_tensPi_tens_top (U : X.Cut) (A : ι → C.Obj) :
    (tensPi X A).hom.map (U ⊗ₛ ⊤) = Cut.pi fun _ => U ⊗ₛ ⊤ := by
  rw [← Cut.pi_top, map_tensPi_tens]

lemma map_piTens_symm_tens (U : ∀ i, (A i).Cut) (V : X.Cut) :
    (piTens A X).symm.hom.map (Cut.pi fun i => U i ⊗ₛ V) = Cut.pi U ⊗ₛ V := by
  rw [← map_piTens_tens, Iso.symm_hom_map]

lemma map_tensPi_symm_tens (U : X.Cut) (V : ∀ i, (A i).Cut) :
    (tensPi X A).symm.hom.map (Cut.pi fun i => U ⊗ₛ V i) = U ⊗ₛ Cut.pi V := by
  rw [← map_tensPi_tens, Iso.symm_hom_map]

variable (U : X.Cut) (V : Y.Cut) (W' : Z.Cut)

@[simp] lemma map_prodTens_tens :
    (prodTens X Y Z).hom.map (U.prod V ⊗ₛ W') = (U ⊗ₛ W').prod (V ⊗ₛ W') := by
  simpa only [Hom.range_tens, range_prod_aux, Cut.range_incl] using
    range_sq_aux (prodTens_sq U.incl V.incl W'.incl)

@[simp] lemma map_tensProd_tens :
    (tensProd X Y Z).hom.map (U ⊗ₛ V.prod W') = (U ⊗ₛ V).prod (U ⊗ₛ W') := by
  simpa only [Hom.range_tens, range_prod_aux, Cut.range_incl] using
    range_sq_aux (tensProd_sq U.incl V.incl W'.incl)

@[simp] lemma map_prodTens_top_tens (X Y : C.Obj) (W' : Z.Cut) :
    (prodTens X Y Z).hom.map (⊤ ⊗ₛ W') = (⊤ ⊗ₛ W').prod (⊤ ⊗ₛ W') := by
  rw [← Cut.prod_top_top, map_prodTens_tens]

@[simp] lemma map_tensProd_tens_top (U : X.Cut) (Y Z : C.Obj) :
    (tensProd X Y Z).hom.map (U ⊗ₛ ⊤) = (U ⊗ₛ ⊤).prod (U ⊗ₛ ⊤) := by
  rw [← Cut.prod_top_top, map_tensProd_tens]

lemma map_prodTens_symm_tens :
    (prodTens X Y Z).symm.hom.map ((U ⊗ₛ W').prod (V ⊗ₛ W')) = U.prod V ⊗ₛ W' := by
  rw [← map_prodTens_tens, Iso.symm_hom_map]

lemma map_tensProd_symm_tens :
    (tensProd X Y Z).symm.hom.map ((U ⊗ₛ V).prod (U ⊗ₛ W')) = U ⊗ₛ V.prod W' := by
  rw [← map_tensProd_tens, Iso.symm_hom_map]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
