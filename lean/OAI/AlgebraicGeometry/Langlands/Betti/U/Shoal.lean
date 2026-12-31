module

public import OAI.AlgebraicGeometry.Langlands.Betti.Port.Noetherian
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.MV
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent
public import OAI.NumberTheory.Langlands.AG.SpaceOpen
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-! The strict open diagram and its ports. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.U
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

open TopologicalSpace

variable {X Y : Spc} {U V W : Opens X.Pt}

abbrev part (U : Opens X.Pt) : Spc := (X.onSet U).space
abbrev inc (U : Opens X.Pt) : part U ⟶ X := (X.onSet U).ι

def sub (h : V ≤ U) : part V ⟶ part U :=
  (X.onSet V).restrict (X.onSet U) (𝟙 X) (fun v p => h (v p))

lemma sub_inc (h : V ≤ U) : sub h ≫ inc U = inc V := rfl
lemma sub_sub (h : V ≤ U) (k : W ≤ V) : sub k ≫ sub h = sub (k.trans h) := rfl
lemma sub_id (U : Opens X.Pt) : sub (le_refl U) = 𝟙 _ := rfl

lemma open_inc (U : Opens X.Pt) : OpenImm (inc U) := openImm_onSet U.isOpen
lemma open_sub (h : V ≤ U) : OpenImm (sub h) :=
  OpenImm.of_comp (g := inc U) (open_inc V)

lemma range_inc (U : Opens X.Pt) : Set.range (ptMap (inc U)) = U :=
  range_ptMap_onSet _

lemma mem_inc (x : (part U).Pt) : ptMap (inc U) x ∈ U :=
  Set.ext_iff.mp (range_inc U) _ |>.mp ⟨_,rfl⟩

lemma mem_sub (h : V ≤ U) (x : (part U).Pt) :
    x ∈ Set.range (ptMap (sub h)) ↔ ptMap (inc U) x ∈ V := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [← ptMap_comp]; exact mem_inc y
  · intro e
    obtain ⟨y,hy⟩ := Set.ext_iff.mp (range_inc V) _ |>.mpr e
    exact ⟨y,(open_inc U).injective (by rw [← ptMap_comp]; exact hy)⟩

lemma pb_inf (U V : Opens X.Pt) :
    IsPullback (sub inf_le_left) (sub inf_le_right)
      (sub (le_sup_left (a:=U) (b:=V))) (sub le_sup_right) := by
  have := (open_sub (inf_le_left (a:=U) (b:=V))).mono
  refine IsPullback.mk' rfl (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
  intro T a b e
  have E : a ≫ inc U = b ≫ inc V := congrArg (· ≫ inc _) e
  obtain ⟨l,t⟩ := (open_inc (U⊓V)).exists_lift (a ≫ inc U) (by
    rw [range_inc]; rintro _ ⟨x,rfl⟩
    exact ⟨by rw [ptMap_comp]; exact mem_inc _, by rw [E,ptMap_comp]; exact mem_inc _⟩)
  exact ⟨l,(cancel_mono (inc U)).mp t,(cancel_mono (inc V)).mp (t.trans E)⟩

lemma bin_sup (U V : Opens X.Pt) :
    zariski.Binary (sub (le_sup_left (a:=U) (b:=V))) (sub le_sup_right) := by
  refine ⟨zarChart (open_sub _),zarChart (open_sub _),
    (open_sub _).mono,(open_sub _).mono,fun p => ?_⟩
  have hit {W} (h : W ≤ U ⊔ V) (m : ptMap (inc _) p.loc ∈ W) : p.Hit (sub h) := by
    obtain ⟨x,e⟩ := (open_sub h).exists_lift p.x (by
      rintro _ ⟨t,rfl⟩
      rw [← p.loc_eq]
      exact (mem_sub _ _).mpr m)
    exact ⟨⟨p.probe,x⟩,congrArg (Site.Pt.mk p.probe) e⟩
  rcases mem_inc p.loc with h|h
  · exact Or.inl (hit _ h)
  · exact Or.inr (hit _ h)

def port (A : Coeff X) : Port X.Pt where
  obj U := A.val (inc U)
  res h := A.r _ (sub h)
  id U := A.r_id (inc U)
  comp h k := A.r_r _ (sub h) (sub k)

variable {A B : Coeff X}

def map (f : A.Hom B) : (port A).Hom (port B) where
  app U := f.app (inc U)
  nat h i x := (f.natural _ (sub h) i x).symm

lemma good (A : Coeff X) : (port (A.derived zariski)).Good where
  empty i := by
    let D := ((A.pull (inc ⊥)).discontinuous_derived zariski i).some
    refine ⟨fun _ _ => (D.bij (zariski.id _)).1 (funext fun p => ?_)⟩
    exact (show False from mem_inc p.loc).elim
  mv U V := (bin_sup U V).coeff (pb_inf U V) (A.pull (inc _))

end OAI.AlgebraicGeometry.Langlands.Betti.U
