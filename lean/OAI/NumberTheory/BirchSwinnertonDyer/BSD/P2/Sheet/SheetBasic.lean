module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-! Elementary operations with sheets. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

open Limits

namespace Sheet

variable {I : Type*} [SemilatticeInf I] (S : Sheet I C) {i j k : I}

lemma size_cut [Length C] (h : i ≤ j) : size (S.cut h) = len (S.obj i) :=
  rk_of_mono (S.incl h)

lemma push_cut (h : i ≤ j) (g : j ≤ k) :
    (S.cut h).push (S.incl g) = S.cut (h.trans g) := by
  rw [cut_eq_image, ← Subobject.image_comp, incl_trans]; rfl

lemma pull_cut (h : i ≤ k) (g : j ≤ k) :
    (S.cut h).pull (S.incl g) = S.cut (inf_le_right : i ⊓ j ≤ j) := by
  apply Subobject.push_injective (S.incl g)
  rw [Subobject.push_pull, ← cut_eq_image, push_cut, inf_comm, meet]

lemma pull_cut_of_le (h : i ≤ j) (g : j ≤ k) :
    (S.cut (h.trans g)).pull (S.incl g) = S.cut h := by
  rw [pull_cut]
  exact S.cut_congr _ _ (inf_of_le_left h)

/-- View the cut clipped below the given top as a function of the index. -/
def clipCut (k i : I) : Subobject (S.obj k) := S.cut (inf_le_right : i ⊓ k ≤ k)

lemma clipCut_of_le (h : i ≤ k) : S.clipCut k i = S.cut h :=
  S.cut_congr _ _ (inf_of_le_left h)


@[simp] lemma clipCut_self (k : I) : S.clipCut k k = ⊤ :=
  (S.clipCut_of_le le_rfl).trans (S.cut_refl k)

lemma clipCut_inf (k i j : I) : S.clipCut k (i ⊓ j) = S.clipCut k i ⊓ S.clipCut k j := by
  rw [clipCut, clipCut, clipCut, meet]
  exact S.cut_congr _ _ (by rw [inf_inf_inf_comm, inf_idem])

lemma monotone_clipCut (k : I) : Monotone (S.clipCut k) :=
  Monotone.of_map_inf (S.clipCut_inf k)

lemma pull_clipCut (h : j ≤ k) (i : I) :
    (S.clipCut k i).pull (S.incl h) = S.clipCut j i := by
  rw [clipCut, pull_cut]
  exact S.cut_congr _ _ (by rw [inf_assoc, inf_of_le_right h])


lemma clipCut_finset_inf' {α : Type*} {s : Finset α} (k : I)
    (hs : s.Nonempty) (f : α → I) :
    S.clipCut k (s.inf' hs f) = s.inf (fun i => S.clipCut k (f i)) := by
  rw [← Finset.inf'_eq_inf hs]
  exact map_finset_inf' (InfHom.mk _ (S.clipCut_inf k)) hs f

section Map

variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [PreservesFiniteLimits F]

/-- Transport a sheet along a left exact functor. -/
@[instance_reducible]
def mapLeftExact : Sheet I D where
  obj i := F.obj (S.obj i)
  map f := F.map (S.map f)
  map_id _ := by simp
  map_comp _ _ := by simp
  mono f := inferInstanceAs (Mono (F.map (S.map f)))
  inf_cut {i j k} h g := by
    have hm (l) (h : l ≤ k) :
        imageSubobject (F.map (S.map (homOfLE h))) = (S.cut h).fmap F := by
      rw [cut_eq_mk, Subobject.fmap_mk]; rfl
    rw [hm, hm, hm, ← Subobject.fmap_inf, meet]

lemma mapLeftExact_obj (i : I) : (S.mapLeftExact F).obj i = F.obj (S.obj i) := rfl

lemma mapLeftExact_incl (h : i ≤ j) :
    (S.mapLeftExact F).incl h = F.map (S.incl h) := rfl

lemma mapLeftExact_cut (h : i ≤ j) :
    (S.mapLeftExact F).cut h = (S.cut h).fmap F := by
  rw [S.cut_eq_mk, Subobject.fmap_mk]; rfl

lemma mapLeftExact_clipCut (i j : I) :
    (S.mapLeftExact F).clipCut i j = (S.clipCut i j).fmap F :=
  S.mapLeftExact_cut F _

end Map


section Constructor

variable (obj : I → C) (m : ∀ {i j : I}, i ≤ j → (obj i ⟶ obj j))
variable (m_id : ∀ i, m (le_refl i) = 𝟙 _)
variable (m_comp : ∀ {i j k} (h : i ≤ j) (g : j ≤ k), m h ≫ m g = m (h.trans g))
variable (mono : ∀ {i j} (h : i ≤ j), Mono (m h))
variable (meet : ∀ {i j k} (h : i ≤ k) (g : j ≤ k),
  imageSubobject (m h) ⊓ imageSubobject (m g) =
    imageSubobject (m (inf_le_of_left_le h : i ⊓ j ≤ k)))

/-- Builder from inclusions. -/
@[instance_reducible] def ofIncl : Sheet I C where
  obj := obj
  map f := m (leOfHom f)
  map_id := m_id
  map_comp _ _ := (m_comp _ _).symm
  mono _ := mono _
  inf_cut := meet

lemma ofIncl_obj (i : I) : (ofIncl obj m m_id m_comp mono meet).obj i = obj i := rfl

lemma ofIncl_incl (h : i ≤ j) :
    (ofIncl obj m m_id m_comp mono meet).incl h = m h := rfl

lemma ofIncl_cut (h : i ≤ j) :
    (ofIncl obj m m_id m_comp mono meet).cut h = imageSubobject (m h) := rfl

end Constructor


section Naturality

variable {S} {T : Sheet I C}

@[reassoc] lemma incl_nat (f : S.toFunctor ⟶ T.toFunctor) (h : i ≤ j) :
    S.incl h ≫ f.app j = f.app i ≫ T.incl h :=
  f.naturality _

lemma push_cut_nat_le (f : S.toFunctor ⟶ T.toFunctor) (h : i ≤ j) :
    (S.cut h).push (f.app j) ≤ T.cut h := by
  rw [cut_eq_image, ← Subobject.image_comp, incl_nat]
  exact imageSubobject_comp_le _ _

lemma push_cut_nat (f : S.toFunctor ⟶ T.toFunctor) (h : i ≤ j) [Epi (f.app i)] :
    (S.cut h).push (f.app j) = T.cut h := by
  rw [cut_eq_image, ← Subobject.image_comp, incl_nat, Subobject.image_comp_epi]
  rfl

lemma push_cut_iso (e : S.toFunctor ≅ T.toFunctor) (h : i ≤ j) :
    (S.cut h).push (e.app j).hom = T.cut h :=
  push_cut_nat e.hom h

lemma pull_cut_iso (e : S.toFunctor ≅ T.toFunctor) (h : i ≤ j) :
    (T.cut h).pull (e.app j).hom = S.cut h := by
  rw [← push_cut_iso e, Subobject.pull_push_of_mono]

end Naturality

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
