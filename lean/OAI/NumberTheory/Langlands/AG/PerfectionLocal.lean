module

public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.OnPerfect
public import OAI.NumberTheory.Langlands.AG.ZarEquiv

/-! # Locality, sheafification and perfect cores -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y : Space k} {f : X ⟶ Y}

/-- Functoriality of onCore. -/
def Space.Hom.onCore (f : X ⟶ Y) : X.onCore p ⟶ Y.onCore p where
  app := f.app
  naturality _ _ := f.naturality _ _

lemma ZarEquiv.onCore (h : ZarEquiv f) : ZarEquiv (f.onCore p) := by
  constructor
  · intro A x y e q
    exact Near.coreMap p (h.inj e _)
  · intro A x q
    exact Near.coreMap p (h.surj x _)

lemma ZarEquiv.perfectLocal (h : ZarEquiv f) [PerfectLocal p X] :
    PerfectLocal p Y :=
  ⟨ZarEquiv.of_comp_zar (h.onCore p).surj (by
    have sq : f.onCore p ≫ Y.coreProj p = X.coreProj p ≫ f :=
      Space.hom_ext fun _ x ↦ (f.naturality _ x).symm
    rw [sq]
    exact PerfectLocal.zarEquiv.comp h)⟩

instance (F : OnPerfect p k) : PerfectLocal p F.raw := by
  have : IsIso (F.raw.coreProj p) := by
    refine (Space.isIso_iff_bijective _).mpr fun A ↦ ?_
    change Function.Bijective (F.map (core.map p (core.proj p A)))
    rw [core.map_proj_self]
    exact (F.rawEquiv (core p A)).symm.bijective
  exact ⟨ZarEquiv.of_iso _⟩

instance [PerfectLocal p X] : PerfectLocal p X.sheafify :=
  X.zarEquiv_toSheafify.perfectLocal p

instance : PerfectLocal p (X.onCore p) :=
  let F : OnPerfect p k := ⟨fun A _ ↦ X A, X.map, X.map_id, X.map_comp⟩
  inferInstanceAs (PerfectLocal p F.raw)

instance coreMap_rootProj (A : CommAlgCat.{0} k) : IsIso (core.map p (rootProj p A)) := by
  have key (B : CommAlgCat.{0} k) [PerfectRing B p] :
      Function.Bijective (fun f : B ⟶ rootAlg p A ↦ f ≫ rootProj p A) :=
    IsPerfect.bijective (X := Spec B) A
  obtain ⟨g,hg⟩ := (key _).surjective (core.proj p A)
  change g ≫ rootProj p A = _ at hg
  refine ⟨core.lift p g, core.ext p ?_, core.ext p ?_⟩
  · apply (key _).injective
    simp [hg]
  · simp [hg]

instance : IsPerfect p (X.onCore p) := by
  constructor
  intro A
  change Function.Bijective (X.map (core.map p (rootProj p A)))
  refine Function.bijective_iff_has_inverse.mpr
    ⟨X.map (inv (core.map p (rootProj p A))), ?_, ?_⟩
  · intro x
    rw [← X.map_comp, IsIso.hom_inv_id, X.map_id]
  · intro x
    rw [← X.map_comp, IsIso.inv_hom_id, X.map_id]

lemma PerfectLocal.isPerfect [PerfectLocal p X] [Zariski X] : IsPerfect p X := by
  have h := PerfectLocal.zarEquiv (p := p) (X := X)
  have sq : (X.coreProj p).baseChange (rootTwist p) ≫ X.rootProjHom p =
      (X.onCore p).rootProjHom p ≫ X.coreProj p :=
    Space.hom_ext fun _ _ ↦ ((X.coreProj p).naturality _ _).symm
  have hf : ZarEquiv (X.rootProjHom p) :=
    ZarEquiv.of_comp_zar (h.baseChange _).surj (by
      rw [sq]
      exact (ZarEquiv.of_iso _).comp h)
  exact ⟨(Space.isIso_iff_bijective _).mp hf.isIso⟩

instance perfectLocal_prod [PerfectLocal p X] [PerfectLocal p Y] :
    PerfectLocal p (X ×ₛ Y) :=
  ⟨PerfectLocal.zarEquiv.prod PerfectLocal.zarEquiv⟩

instance perfectLocal_pi {ι : Type} [Finite ι] (F : ι → Space k)
    [∀ i, PerfectLocal p (F i)] : PerfectLocal p (pi F) :=
  ⟨ZarEquiv.pi (fun _ ↦ PerfectLocal.zarEquiv)⟩

instance perfectLocal_pb {Z : Space k} [PerfectLocal p X] [PerfectLocal p Y]
    [PerfectLocal p Z] (f : X ⟶ Z) (g : Y ⟶ Z) : PerfectLocal p (pb f g) :=
  (pb.isPullback f g).perfectLocal p

/-- Criterion: points locally arise from perfect rings, plus embedding
into some other such space. -/
lemma perfectLocal_mono (f : X ⟶ Y) [Mono f] [PerfectLocal p Y]
    (h : ZarSurj (X.coreProj p)) : PerfectLocal p X := by
  refine ⟨⟨?_, h⟩⟩
  intro A x y e
  have he := (PerfectLocal.zarEquiv (p := p) (X := Y)).inj
    (x := f.app x) (y := f.app y) (by
      erw [coreProj_app, coreProj_app] at e
      erw [coreProj_app, coreProj_app, ← f.naturality, ← f.naturality, e])
  refine ZLocal.mono he fun φ h ↦ app_injective f ?_
  change f.app (X.map _ x) = f.app (X.map _ y)
  erw [f.naturality, f.naturality]; exact h

lemma Subsp.perfectLocal [PerfectLocal p X] (s : Subsp X)
    (h : ∀ (A : CommAlgCat.{0} k) (x : X (core p A)),
      s.mem (X.map (core.proj p A) x) →
        ZLocal A fun φ ↦ s.mem (X.map (core.map p φ) x)) :
    PerfectLocal p s.space := by
  apply perfectLocal_mono p s.ι
  intro A x
  apply ZLocal.bind ((PerfectLocal.zarEquiv (p := p)).surj x.val)
  rintro B φ ⟨y,e⟩
  erw [coreProj_app] at e
  refine (h _ _ (e.symm ▸ s.map φ x.property)).mono fun ψ hy ↦ ?_
  refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
  change X.map (core.proj ..) (X.map (core.map p ψ) y) = X.map _ x.val
  erw [← map_comp, core.map_proj, map_comp, e, map_comp]

/-- To transport an equality over `A` back to cores it may be necessary
to localize `A`. -/
lemma PerfectLocal.back_eq [PerfectLocal p X] {A : CommAlgCat.{0} k}
    {x y : X (core p A)} (h : X.map (core.proj p A) x = X.map (core.proj p A) y) :
    ZLocal A fun φ ↦ X.map (core.map p φ) x = X.map (core.map p φ) y :=
  (PerfectLocal.zarEquiv (p := p)).inj h

end OAI.NumberTheory.Langlands.AG
