module

public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict

/-! ## Giving a transformation by testing on perfect points of a cover -/

public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y Z : Space k}

private def join {H : GD Y} (a b : X ⟶ H.arr)
    (e : ∀ {A} (x : X A), H.tgt.app (a.app x) = H.src.app (b.app x)) :
    X ⟶ H.arr where
  app x := H.comp _ _ (e x)
  naturality _ _ := by simp

lemma transform_of_test {G : GD X} {H : GD Y} {J : GD Z} {c : Z ⟶ X} {f g : X ⟶ Y}
    [ZariskiSep Y] [Zariski H.arr] [PerfectLocal p X] [PerfectLocal p G.arr]
    (C : J.Map G c)
    (obj : ∀ {A} (x : X A), ∃ z, c.app z = x)
    (arr : ∀ {A} (a : G.arr A), ∃ d, C.arr.app d = a)
    (F : G.Map H f) (F' : G.Map H g)
    (t : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], Z A → H.arr A)
    (map : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (z : Z A),
      t (Z.map φ z) = H.arr.map φ (t z))
    (congr : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] {z w : Z A},
      c.app z = c.app w → t z = t w)
    (edge : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Z A),
      H.Edge (t z) (f.app (c.app z)) (g.app (c.app z)))
    (natural : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (d : J.arr A),
      H.comp (t (J.src.app d)) (F'.arr.app (C.arr.app d)) (by rw [(edge _).tgt,F'.src,C.src]) =
      H.comp (F.arr.app (C.arr.app d)) (t (J.tgt.app d)) (by rw [(edge _).src,F.tgt,C.tgt])) :
    ∃ D : Transform F F', ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Z A),
      D.obj.app (c.app z) = t z := by
  let b : X ⟶ H.arr := PerfectLocal.lift p (fun x => t (obj x).choose)
    (by intro _ _ _ _ _ _; rw [←map]
        exact congr (by rw [(obj _).choose_spec,c.naturality,(obj _).choose_spec]))
  have be {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Z A) : b.app (c.app z) = t z := by
    unfold b; rw [PerfectLocal.lift_app]
    exact congr (obj _).choose_spec

  have h {A} (x : X A) : H.Edge (b.app x) (f.app x) (g.app x) := by
    have hs : b ≫ H.src = f := PerfectLocal.hom_ext p fun _ _ y => by
      obtain ⟨z,rfl⟩ := obj y; rw [comp_app,be]; exact (edge z).src
    have ht : b ≫ H.tgt = g := PerfectLocal.hom_ext p fun _ _ y => by
      obtain ⟨z,rfl⟩ := obj y; rw [comp_app,be]; exact (edge z).tgt
    rw [←hs,←ht]; exact ⟨rfl,rfl⟩
  refine ⟨⟨b,h,?_⟩,be⟩
  have sq :
      join (G.src ≫ b) F'.arr (by intro _ _; rw [comp_app,(h _).tgt,F'.src]) =
      join F.arr (G.tgt ≫ b) (by intro _ _; rw [comp_app,(h _).src,F.tgt]) :=
    PerfectLocal.hom_ext p fun _ _ a => by
      obtain ⟨d,rfl⟩ := arr a
      simp only [join,comp_app,C.src,C.tgt,be]
      exact natural d
  exact fun _ a => congrArg (fun v => Hom.app v a) sq

end OAI.NumberTheory.Langlands.AG.GD
