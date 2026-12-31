module

public import OAI.NumberTheory.Langlands.AG.Gr.Ac.Torsor
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! # Torsors from perfect points -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {G X Y : Space k} {f : X ⟶ Y}

set_option backward.isDefEq.respectTransparency.types false in
lemma zarSurj_perfect [PerfectLocal p Y]
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (y : Y A),
      ZLocal A fun φ ↦ ∃ x, f.app x = Y.map φ y) :
    ZarSurj f := by
  intro A y
  apply ZLocal.bind ((PerfectLocal.zarEquiv (p := p)).surj y)
  rintro B φ ⟨z,hz⟩
  rw [coreProj_app] at hz
  exact ((h (core p B) z).base (core.proj p B)).mono fun ψ h ↦ by
    rwa [map_comp, hz, ← map_comp] at h

lemma isTorsor_perfect [PerfectLocal p G] [PerfectLocal p X] [PerfectLocal p Y]
    [Zariski G] [Zariski X] [Zariski Y] [Gr G] (a : Gr.Ac G X)
    (hi : a.Invariant f) (hs : ZarSurj f)
    (hu : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x y : X A),
      f.app x = f.app y → ∃! g, a.act g x = y) :
    a.IsTorsor f := by
  let b : (G ×ₛ X) ⟶ pb f f :=
    { app := fun z ↦ ⟨⟨z.2, a.act z.1 z.2⟩, (hi _ _).symm⟩
      naturality := fun _ _ ↦ Subtype.ext (Prod.ext rfl (a.natural ..).symm) }
  have hb : PerfectEquiv p b := by
    intro A _
    constructor
    · rintro ⟨g,x⟩ ⟨h,y⟩ e
      obtain ⟨e,e'⟩ := Prod.mk.inj (congrArg Subtype.val e)
      change x = y at e
      subst y
      exact Prod.ext ((hu A x _ (hi h x).symm).unique e' rfl) rfl
    · rintro ⟨⟨x,y⟩,e⟩
      obtain ⟨g,hg⟩ := (hu A x y e).exists
      exact ⟨⟨g,x⟩,Subtype.ext (Prod.ext rfl hg)⟩
  refine ⟨hi, ?_, hs⟩
  intro A x y e
  have bij := (isIso_iff_bijective b).mp hb.isIso A
  obtain ⟨⟨g,z⟩,h⟩ := bij.surjective ⟨⟨x,y⟩,e⟩
  obtain ⟨hz,r⟩ := Prod.mk.inj (congrArg Subtype.val h)
  change z = x at hz
  change a.act g z = y at r
  subst z
  refine ⟨g,r,fun g' hg' ↦ ?_⟩
  have he : b.app (A := A) (g',x) = b.app (g,x) :=
    Subtype.ext (Prod.ext rfl (hg'.trans r.symm))
  exact congrArg Prod.fst (bij.injective he)

end OAI.NumberTheory.Langlands.AG
