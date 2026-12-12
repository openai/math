import OAI.CategoryTheory.DG.DGCat.Limits
import OAI.CategoryTheory.DG.RelativeCategory

/-!
Homogeneous morphism classes in cohomology serve as denominators for derived localization.
-/

/-! Denominators for `DG.DGCat` localization. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

/-- A homogeneous morphism in cohomology. -/
structure HomogeneousClass (A : DG.DGCat) where
  src : A.Obj
  tgt : A.Obj
  deg : Degree
  cls : (Morita.IndexedCategory.ofCategory A).cohomHom src tgt
  gr : Morita.Homogeneous deg cls

/-- Set of denominators in A. -/
abbrev Denominators (A : DG.DGCat) := Set (HomogeneousClass A)

variable {A B C : DG.DGCat}

/-- Apply a functor to a denominator. -/
abbrev HomogeneousClass.map (f : A ⟶ B) (s : HomogeneousClass A) : HomogeneousClass B where
  src := f.obj s.src
  tgt := f.obj s.tgt
  deg := s.deg
  cls := mapH (f.map ..) s.cls
  gr := (mapH _).preservesDegree s.gr

def Denominators.image (f : A ⟶ B) (S : Denominators A) : Denominators B :=
  HomogeneousClass.map f '' S

/-- Already invertible (in H). -/
def HomogeneousClass.Invertible (s : HomogeneousClass A) : Prop := Morita.IsInvertible s.cls

/-- Sends specified denominators to invertibles. -/
def InvertsClasses (S : Denominators A) (f : A ⟶ B) : Prop :=
  ∀ s ∈ S, (s.map f).Invertible

namespace HomogeneousClass

theorem ext {s t : HomogeneousClass A} (h : s.src = t.src) (k : s.tgt = t.tgt)
    (l : s.deg = t.deg) (m : HEq s.cls t.cls) : s = t := by
  rcases s with ⟨_, _, _, _, _⟩
  rcases t with ⟨_, _, _, _, _⟩
  cases h; cases k; cases l
  cases m; rfl

@[simp] theorem map_id (s : HomogeneousClass A) : s.map (𝟙 A) = s := by
  refine ext rfl rfl rfl ?_
  apply heq_of_eq
  change mapH (Cochain.id _) s.cls = _
  rw [mapH_id]
  rfl

@[simp] theorem map_comp (f : A ⟶ B) (g : B ⟶ C) (s : HomogeneousClass A) :
    s.map (f ≫ g) = (s.map f).map g := by
  refine ext rfl rfl rfl ?_
  apply heq_of_eq
  change mapH ((g.map ..).comp (f.map ..)) s.cls = _
  rw [mapH_comp]
  rfl

private abbrev graph (f : A ⟶ B) :=
  @Morita.toQuasiFunctor _ _ (Morita.IndexedCategory.ofCategory A)
    (Morita.IndexedCategory.ofCategory B) f

private theorem map_h (f : A ⟶ B) (s : HomogeneousClass A) :
    (s.map f).cls = (graph f).mapCohomology s.cls :=
  (@Morita.toQuasiFunctor_cohomology _ _ (Morita.IndexedCategory.ofCategory A)
      (Morita.IndexedCategory.ofCategory B) f s.src s.tgt s.cls).symm

theorem Invertible.map {s : HomogeneousClass A} (hs : s.Invertible) (f : A ⟶ B) :
    (s.map f).Invertible := by
  obtain ⟨t, ht, ht'⟩ := hs
  unfold Invertible
  rw [map_h]
  exact ⟨(graph f).mapCohomology t, by rw [← (graph f).mapCohomology_mul s.cls t, ht, Morita.QuasiFunctor.mapCohomology_one],
    by rw [← (graph f).mapCohomology_mul t s.cls, ht', Morita.QuasiFunctor.mapCohomology_one]⟩

theorem invertible_map_iff {f : A ⟶ B} (hf : ∀ i j, (f.map i j).QuasiIso) (s : HomogeneousClass A) :
    (s.map f).Invertible ↔ s.Invertible := by
  refine ⟨?_, fun h => h.map f⟩
  unfold Invertible
  rw [map_h]
  have h : (graph f).FullyFaithful := by
    intro i j
    have e : ⇑((graph f).mapCohomology (i := i) (i' := j)) = ⇑(mapH (f.map i j)) :=
      funext (@Morita.toQuasiFunctor_cohomology _ _ (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory B) f i j)
    rw [e]
    exact (quasi_iff_total _).mp (hf i j)
  rintro ⟨t, ht, ht'⟩
  obtain ⟨u, rfl⟩ := (h ..).2 t
  refine ⟨u, (h ..).1 ?_, (h ..).1 ?_⟩
  · rw [Morita.QuasiFunctor.mapCohomology_mul, ht, Morita.QuasiFunctor.mapCohomology_one]
  · rw [Morita.QuasiFunctor.mapCohomology_mul, ht', Morita.QuasiFunctor.mapCohomology_one]

end HomogeneousClass

variable {S T : Denominators A}

theorem InvertsClasses.mono {f : A ⟶ B} (hf : InvertsClasses S f) (hs : T ⊆ S) :
    InvertsClasses T f :=
  fun s h => hf s (hs h)

theorem InvertsClasses.post {f : A ⟶ B} (hf : InvertsClasses S f) (g : B ⟶ C) :
    InvertsClasses S (f ≫ g) := by
  intro s hs
  rw [HomogeneousClass.map_comp]
  exact (hf s hs).map g

theorem invertsClasses_cancel_right {g : B ⟶ C} (hg : ∀ i j, (g.map i j).QuasiIso)
    (f : A ⟶ B) : InvertsClasses S (f ≫ g) ↔ InvertsClasses S f := by
  simp only [InvertsClasses, HomogeneousClass.map_comp, HomogeneousClass.invertible_map_iff hg]

theorem invertsClasses_comp (f : A ⟶ B) (g : B ⟶ C) :
    InvertsClasses S (f ≫ g) ↔ InvertsClasses (S.image f) g := by
  simp only [InvertsClasses, HomogeneousClass.map_comp, Denominators.image, Set.forall_mem_image]

end

end OAI.CategoryTheory.DG

/-! Lifting specification for the cellular localization map. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

variable {A B C D : DG.DGCat}

structure LocalizingCell (S : Denominators A) (f : A ⟶ B) : Prop where
  inverts : InvertsClasses S f
  extend {X : DG.DGCat} (g : A ⟶ X) (hg : InvertsClasses S g) :
    ∃ h : B ⟶ X, f ≫ h = g
  liftSq {X Y : DG.DGCat} (g : A ⟶ X) (p : X ⟶ Y) (u : B ⟶ Y)
      (w : f ≫ u = g ≫ p) (hg : InvertsClasses S g)
      (hp : ∀ i j, Function.Surjective (p.map i j)) :
    ∃ h : B ⟶ X, f ≫ h = g ∧ h ≫ p = u

variable {S : Denominators A} {f : A ⟶ B}

open Limits

theorem LocalizingCell.push {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D}
    (hf : LocalizingCell S f) (sq : IsPushout f g h k) :
    LocalizingCell (S.image g) k where
  inverts := by
    rw [← invertsClasses_comp, ← sq.w]
    exact hf.inverts.post h
  extend j hj := by
    obtain ⟨a, ha⟩ := hf.extend (g ≫ j) ((invertsClasses_comp ..).mpr hj)
    exact ⟨sq.desc a j ha, sq.inr_desc ..⟩
  liftSq j p u w hj hp := by
    obtain ⟨a, ha, hp⟩ := hf.liftSq (g ≫ j) p (h ≫ u)
      (by rw [← assoc, sq.w, assoc, w, assoc])
      ((invertsClasses_comp ..).mpr hj) hp
    exact ⟨sq.desc a j ha, sq.inr_desc .., sq.hom_ext
      (by rw [sq.inl_desc_assoc, hp])
      (by rw [sq.inr_desc_assoc, w])⟩

theorem LocalizingCell.bijective (hf : LocalizingCell S f) : Function.Bijective f.obj := by
  let T := (Morita.IndexedCategory.ofCategory B).restrict f.obj
  let p : T.toCategory ⟶ B := (Morita.IndexedCategory.ofCategory B).inclusionFunctor f.obj
  let g : A ⟶ T.toCategory := ⟨fun i => i, f.map, @fun i j k => f.map_comp, f.map_unit⟩
  have eq : g ≫ p = f := rfl
  have hg : InvertsClasses S g := fun s hs => hf.inverts s hs
  obtain ⟨h, hl, hr⟩ := hf.liftSq g p (𝟙 _) (by rw [eq, comp_id]) hg (fun _ _ y => ⟨y, rfl⟩)
  exact ⟨Function.LeftInverse.injective (g := h.obj)
    (fun x => congrArg (fun i => i.obj x) hl),
    fun y => ⟨h.obj y, congrArg (fun i => i.obj y) hr⟩⟩

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

variable [Relative DG.DGCat] {A B C : DG.DGCat}

/-- Sends denominators to invertibles, defined on derived morphisms. -/
def InvertsDerived (S : Denominators A) (d : DerivedHom A B) : Prop :=
  ∃ (Z : DG.DGCat) (g : B ⟶ Z), WeakEq g ∧
    ∃ f : A ⟶ Z, d ≫ ho g = ho f ∧ InvertsClasses S f

/-- The universal property, testing on derived maps. -/
structure Localizes (S : Denominators A) (d : DerivedHom A B) : Prop where
  inverts : InvertsDerived S d
  epi : Epi d
  lifts {Z} {g : DerivedHom A Z} : InvertsDerived S g → ∃ h : DerivedHom B Z, d ≫ h = g

variable {S : Denominators A} {d : DerivedHom A B} {e : DerivedHom A C}

theorem InvertsClasses.ho {f : A ⟶ B} (hf : InvertsClasses S f) :
    InvertsDerived S (ho f) :=
  ⟨B, 𝟙 _, WeakEq.id _, f, by rw [ho_id, comp_id], hf⟩

namespace Localizes

def lift (hd : Localizes S d) (he : InvertsDerived S e) : DerivedHom B C :=
  (hd.lifts he).choose

@[reassoc] theorem fac (hd : Localizes S d) (he : InvertsDerived S e) :
    d ≫ hd.lift he = e :=
  (hd.lifts he).choose_spec

theorem hom_ext (hd : Localizes S d) {g h : DerivedHom B C} (heq : d ≫ g = d ≫ h) :
    g = h := by
  have := hd.epi
  exact (cancel_epi d).mp heq

theorem isIso_of_fac (hd : Localizes S d) (he : Localizes S e) {g : DerivedHom B C}
    (h : d ≫ g = e) : IsIso g :=
  ⟨he.lift hd.inverts,
    hd.hom_ext (by rw [← assoc, h, fac, comp_id]),
    he.hom_ext (by rw [← assoc, fac, h, comp_id])⟩

theorem of_iso {d : DerivedHom A B} [IsIso d] (hd : InvertsDerived S d) :
    Localizes S d where
  inverts := hd
  epi := inferInstance
  lifts {_ g} _ := ⟨inv d ≫ g, by simp⟩

end Localizes

end

end OAI.CategoryTheory.DG
