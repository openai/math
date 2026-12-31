module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingLimit
import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-! # Limit over finitely generated subalgebras -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.FG

open CategoryTheory Limits NumberTheory.Langlands.AG

variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

abbrev Idx := {S : Subalgebra R A // S.FG}

instance : Nonempty (Idx R A) := ⟨⊥,Subalgebra.fg_bot⟩

instance : IsDirectedOrder (Idx R A) :=
  ⟨fun i j => ⟨⟨_,i.2.sup j.2⟩,le_sup_left (a := i.1),le_sup_right (b := j.1)⟩⟩

def diagram : Idx R A ⥤ CommAlgCat.{0} R where
  obj i := .of R i.1
  map f := CommAlgCat.ofHom (Subalgebra.inclusion (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

def cocone : Cocone (diagram R A) where
  pt := .of R A
  ι := { app i := CommAlgCat.ofHom i.1.val, naturality := fun _ _ _ => rfl }

private lemma mem (x : A) : ∃ i : Idx R A, x ∈ i.1 :=
  ⟨⟨_, (show (Algebra.adjoin R ({x} : Finset A)).FG from ⟨_,rfl⟩)⟩,
    Algebra.subset_adjoin (Finset.mem_singleton_self _)⟩

private lemma colimit : Nonempty (IsColimit (cocone R A)) := by
  let K (i : Idx R A) := i.1
  have hT : ⊤ ≤ iSup K := by
    intro x _
    obtain ⟨i,h⟩ := mem R A x
    exact le_iSup K i h
  have d : Directed (· ≤ ·) K := fun i j => exists_ge_ge i j
  let f (s : Cocone (diagram R A)) (i) : K i →ₐ[R] s.pt := (s.ι.app i).hom
  have w s i j (h : K i ≤ K j) : f s i = (f s j).comp (Subalgebra.inclusion h) :=
    (congrArg (·.hom) (s.w (homOfLE (show i ≤ j from h)))).symm
  let g (s : Cocone (diagram R A)) : (cocone R A).pt ⟶ s.pt := CommAlgCat.ofHom
    ((Subalgebra.iSupLift K d (f s) (w s) ⊤ hT).comp Subalgebra.topEquiv.symm.toAlgHom)
  have fac s i : (cocone R A).ι.app i ≫ g s = s.ι.app i := by
    ext x
    exact Subalgebra.iSupLift_inclusion K (dir := d) (hf := w s) (hT := hT) x le_top
  refine ⟨⟨g,fac,?_⟩⟩
  intro s m hm
  ext x
  obtain ⟨i,h⟩ := mem R A x
  exact DFunLike.congr_fun (congrArg (·.hom) ((hm i).trans (fac s i).symm)) ⟨x,h⟩

abbrev system := spec.system (diagram R A)

variable {R A}

abbrev proj (i : Idx R A) : spec A ⟶ (system R A).obj i :=
  sp i.1.val.toRingHom

abbrev b (i : Idx R A) : (system R A).obj i ⟶ spec R :=
  sp (algebraMap R i.1)

lemma comm {i j : Idx R A} (a : i ≤ j) :
    (system R A).map a ≫ b i = b j := by
  change sp (Subalgebra.inclusion (show i.1 ≤ j.1 from a)).toRingHom ≫ sp _ = sp _
  rw [← sp_comp]
  exact congrArg sp (RingHom.ext (Subalgebra.inclusion (show i.1 ≤ j.1 from a)).commutes)

lemma cone (i : Idx R A) : proj i ≫ b i = sp (algebraMap R A) := by
  change sp i.1.val.toRingHom ≫ sp (algebraMap R i.1) = _
  rw [← sp_comp]
  exact congrArg sp (RingHom.ext i.1.val.commutes)

variable (R A) in
lemma lim : (system R A).IsAffineLimit proj :=
  spec.limit (colimit R A).some

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.FG
