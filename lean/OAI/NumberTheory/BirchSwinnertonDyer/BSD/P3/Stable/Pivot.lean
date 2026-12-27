module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.GeometryTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Embedding.ClosedMap
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# The pivot cube of the tester
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars SharedCat _root_.CategoryTheory CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {J : Finset ι}
variable {C : Type u} [Category.{v} C]

variable [LinearOrder ι] {r : ι}

structure Pivot (J : Finset ι) (r : ι) : Prop where
  mem : r ∈ J
  least : ∀ i ∈ J, r ≤ i

namespace Pivot

abbrev testCell (J : Finset ι) := (simplex J).offset (-1)
variable (h : Pivot J r)

def face (h : Pivot J r) (s : Subsets (J.erase r)) : FaceIx J :=
  ⟨insert r s.val, Finset.insert_subset h.mem (s.property.trans (Finset.erase_subset ..)),
    Finset.insert_nonempty ..⟩

lemma face_mem (s) : r ∈ (h.face s).val := Finset.mem_insert_self ..

lemma first_face (s) : first (h.face s) = r :=
  le_antisymm (Finset.min'_le _ _ (h.face_mem _)) (h.least _ (first_in _))

private lemma not_mem (s : Subsets (J.erase r)) : r ∉ s.val :=
  fun e => Finset.notMem_erase _ _ (s.property e)

lemma mem_range (t : FaceIx J) : t ∈ Set.range h.face ↔ r ∈ t.val := by
  constructor
  · rintro ⟨_,rfl⟩; exact h.face_mem _
  · exact fun e => ⟨⟨_, Finset.erase_subset_erase _ t.property.1⟩,
      Subtype.ext (Finset.insert_erase e)⟩

lemma le_face {s t} : h.face s ≤ h.face t ↔ s ≤ t := by
  change insert r s.val ⊆ insert r t.val ↔ _
  constructor
  · intro le
    have := Finset.erase_subset_erase r le
    rwa [Finset.erase_insert (not_mem _), Finset.erase_insert (not_mem _)] at this
  · exact Finset.insert_subset_insert r


include h in
private lemma move (s : Subsets (J.erase r)) : Cube.moveSign {r} s.val = 1 := by
  refine Finset.prod_eq_one ?_
  intro i hi
  have le := h.least _ ((Finset.erase_subset ..) (s.property hi))
  simp [Finset.filter_singleton, le.not_gt]

def embedding (h : Pivot J r) : (cubeFr (J.erase r)).Embedding (testCell J) where
  e := { toFun := h.face
         inj' := fun _ _ e => le_antisymm (h.le_face.mp e.le) (h.le_face.mp e.ge)
         map_rel_iff' := h.le_face }
  deg s := by
    change (s.val.card:ℤ) = (insert r s.val).card + (-1)
    rw [Finset.card_insert_of_notMem (not_mem _)]
    omega
  inc s t := by
    have dj (s : Subsets (J.erase r)) : Disjoint s.val {r} := by simp [not_mem]
    change Cube.inc s.val t.val = Cube.inc (insert r s.val) (insert r t.val)
    simpa only [Finset.union_singleton,h.move,inv_one,Units.val_one,mul_one,one_mul]
      using (Cube.inc_union (dj s) (dj t)).symm

lemma upper : h.embedding.Upper :=
  h.embedding.upper (fun _ _ le hx => (h.mem_range _).mpr (le ((h.mem_range _).mp hx)))


section
open _root_.HomologicalComplex HomologicalComplex

variable [Abelian C]

private lemma epi_homology {A B : CochainComplex C ℤ} (f : A ⟶ B) (i : ℤ)
    (e : Epi (f.f i)) (z : IsZero (A.X (i+1))) :
    Epi (homologyMap f i) := by
  have := isIso_iCycles A i (i+1) (ComplexShape.next_eq' _ rfl) (z.eq_of_tgt _ _)
  have : Epi (B.iCycles i) := epi_of_epi_fac (cyclesMap_i f i)
  have := isIso_of_mono_of_epi (B.iCycles i)
  have : Epi (cyclesMap f i) := by
    rw [← IsIso.comp_inv_eq (B.iCycles i) |>.mpr (cyclesMap_i f i).symm]
    infer_instance
  exact epi_of_epi_fac (homologyπ_naturality f i)

/-- Inclusion of pivot cube is epic on top cohomology. -/
lemma epi_incl (X : FaceIx J ⥤ C) :
    Epi (homologyMap (h.embedding.incl X h.upper) ((J.erase r).card : ℤ)) := by
  apply epi_homology
  · apply epi_of_epi_fac (f := h.embedding.resTerm X _) (h := 𝟙 _)
    apply (testCell J).π_ext X
    intro s deg
    have e : s.val = J :=
      Finset.eq_of_subset_of_card_le s.property.1 (by
        change (s.val.card : ℤ) + -1 = _ at deg
        have := Finset.card_erase_add_one h.mem
        omega)
    obtain ⟨t,rfl⟩ := (h.mem_range s).mpr (e.symm ▸ h.mem)
    change _ ≫ _ = 𝟙 _ ≫ (testCell J).π X _ (h.embedding t)
    rw [Category.id_comp,Category.assoc]
    show _ ≫ _ ≫ (testCell J).π X _ (h.embedding t) = _
    rw [Cell.Embedding.incl_π,Cell.Embedding.resTerm_π]
  · rw [IsZero.iff_id_eq_zero]
    apply Cell.π_ext
    intro s deg
    change (s.val.card : ℤ) = _ at deg
    have := Finset.card_le_card s.property
    omega

end


variable {P : Pulse} (F : Tester P G J r)

lemma face_root (s) : (F.src.star (h.face s)).root = r := by
  rw [F.root,h.first_face]

lemma face_wind (s i g) : (F.src.star (h.face s)).wind i g = P.w := by
  rw [F.uniform,F.pivot _ (h.face_mem _)]


end Pivot

open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

lemma Pivot.capstone [Abelian C] {V : Type} [Finite V] {F : Coast p V C}
    {A : Sample p} (a : F.Cut A) (h : Pivot A.block r)
    (epi : Epi a.manifest.arrow) :
    let I := A.block.erase r
    let Y := h.embedding.pull (kernel a.manifest.arrow)
    ∃ f : ((cubeFr I).cochain Y).homology I.card ⟶ a.Q I.card, Epi f := by
  let c := (testCell A.block).cochainFunctor (C := C)
  have ses := (IsSES.kernel a.manifest.arrow).map c
  let m := mappingFiber.kernelMap _ _ ses.zero
  have : QuasiIso m := mappingFiber.quasiIso_kernelMap _ _ ses
  let n : ℤ := (A.block.erase r).card
  let f : _ ⟶ (c.obj (kernel a.manifest.arrow)).homology n :=
    homologyMap (h.embedding.incl (kernel a.manifest.arrow) h.upper) n
  have : Epi f := h.epi_incl _
  have : Epi (f ≫ homologyMap m n) := inferInstance
  exact ⟨_, this⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
