module

public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-! # More on Zariski equivalences -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k}

namespace ZarEquiv

lemma of_iso (f : X ⟶ Y) [h : IsIso f] : ZarEquiv f :=
  ⟨.of_mono f, fun _ x ↦ Subsp.localMem_of_mem _
    (((Space.isIso_iff_bijective f).mp h _).surjective x)⟩

lemma of_comp_zar {f : X ⟶ Y} {g : Y ⟶ Z} (hf : ZarSurj f)
    (h : ZarEquiv (f ≫ g)) : ZarEquiv g := by
  constructor
  · intro A x y e
    refine LocEq.of_local ((ZLocal.and (hf x) (hf y)).mono ?_)
    rintro _ φ ⟨⟨x',hx⟩,⟨y',hy⟩⟩
    rw [← hx, ← hy]
    exact LocEq.app (h.inj (by simp [hx,hy,e])) f
  · intro A z
    refine ZLocal.mono (h.surj z) ?_
    rintro _ _ ⟨x,hx⟩
    exact ⟨_, hx⟩

lemma of_comp_zar' {f : X ⟶ Y} {g : Y ⟶ Z} (hg : ZarInj g)
    (h : ZarEquiv (f ≫ g)) : ZarEquiv f := by
  refine ⟨fun _ _ _ e ↦ h.inj (congrArg g.app e), ?_⟩
  intro A y
  refine Subsp.LocalMem.of_local (ZLocal.mono (h.surj (g.app y)) ?_)
  rintro _ φ ⟨x,hx⟩
  exact (Subsp.localMem_of_mem (Subsp.range f) ⟨x,rfl⟩).of_locEq (hg (by rw [g.naturality]; exact hx))

lemma prod {X' Y' : Space k} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : ZarEquiv f) (hg : ZarEquiv g) :
    ZarEquiv (prod.map f g) := by
  constructor
  · rintro _ ⟨x,y⟩ ⟨x',y'⟩ e
    obtain ⟨h,h'⟩ := Prod.mk.inj e
    exact (ZLocal.and (hf.inj h) (hg.inj h')).mono fun _ hh ↦ Prod.ext hh.1 hh.2
  · rintro _ ⟨x,y⟩
    refine (ZLocal.and (hf.surj x) (hg.surj y)).mono ?_
    rintro _ _ ⟨⟨x',hx⟩,⟨y',hy⟩⟩
    exact ⟨(x',y'), Prod.ext hx hy⟩

lemma pi {ι : Type} [Finite ι] {F G : ι → Space k} {f : ∀ i, F i ⟶ G i}
    (h : ∀ i, ZarEquiv (f i)) :
    ZarEquiv (pi.map f) := by
  constructor
  · intro A x y e
    refine ZLocal.mono (P := fun φ => ∀ i, (F i).map φ (x i) = (F i).map φ (y i))
      ?_ fun _ hh => funext hh
    exact ZLocal.all (h := fun i => (h i).inj (congrFun e i))
  · intro A x
    refine ZLocal.mono (P := fun φ => ∀ i, (Subsp.range (f i)).mem ((G i).map φ (x i)))
      ?_ ?_
    · exact ZLocal.all (h := fun i => (h i).surj (x i))
    · intro B φ hh
      choose y hy using hh
      exact ⟨y, funext hy⟩

end ZarEquiv
end OAI.NumberTheory.Langlands.AG
