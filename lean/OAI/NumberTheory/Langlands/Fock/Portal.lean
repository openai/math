module

public import OAI.CategoryTheory.Langlands.CatRat
public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.Quasi

/-! Pure generators of a stable category. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Fock
open DG _root_.CategoryTheory

variable {E : Ac.{0}} {A : DGCat.{0}}

structure Portal (j : E ⥤ A.Obj) : Prop where
  control (D : DGCat.{0}) [Stable D] : Control A D j
  lift {D : DGCat.{0}} [Stable D] (f : E ⥤ D.Obj) [f.Additive]
    (n : ∀ x y, D.NoNeg (f.obj x) (f.obj y)) :
    ∃ F : Enh A D, Nonempty (f ≅ j ⋙ F.h)

variable [QLinear E] [Stable A] [MoritaLaw]

theorem portal_of_pure (j : E ⥤ A.Obj) [j.Additive]
    (ff : ∀ x y, Function.Bijective (j.map (X := x) (Y := y)))
    (gen : A.Generates j.obj)
    (pure : ∀ x y n, n ≠ 0 → Subsingleton ((A.hom (j.obj x) (j.obj y)).H n)) :
    Portal j := by
  obtain ⟨i, hi⟩ := lin.enhance j (fun x y n h => pure x y n h.ne)
  subst j
  have q : i.QFF := by
    intro x y n
    by_cases hn : n = 0
    · subst n
      suffices Function.Bijective (i.h.map (X := x) (Y := y)) from this
      let x' : E := x
      let y' : E := y
      constructor
      · intro f g e
        obtain ⟨f,rfl⟩ := (lin.ι E).map_surjective (X:=x') (Y:=y') f
        obtain ⟨g,rfl⟩ := (lin.ι E).map_surjective (X:=x') (Y:=y') g
        rw [(ff x' y').injective (a₁ := f) (a₂ := g) e]
      · intro f
        obtain ⟨a,k⟩ := (ff x' y').surjective f
        exact ⟨(lin.ι E).map a,k⟩
    have s : Subsingleton (((lin E).hom x y).H n) := by
      refine (Ch.subsingleton_iff ..).mpr (fun p hp _ => ⟨0,Deg.zero ..,?_⟩)
      rw [map_zero]
      exact (not_ne_iff.mp (fun h => hn (hp.unique (lin.deg E p) h))).symm
    exact ⟨fun _ _ _ => s.elim .., fun _ => ⟨0,(pure x y n hn).elim ..⟩⟩
  have g : A.Generates i.ob := gen
  constructor
  · intro D _
    exact (lin.control ..).comp i (q.pre g D).1
  · intro D _ f _ n
    obtain ⟨G,h⟩ := lin.enhance f n
    obtain ⟨F,⟨e⟩⟩ := (q.pre g D).2.mem_essImage G
    change F.comp i ≅ G at e
    refine ⟨F, ?_⟩
    rw [← h, CategoryTheory.Functor.assoc, ← F.comp_h i]
    exact ⟨((CategoryTheory.Functor.whiskeringLeft _ _ _).obj _).mapIso (underlyingIso e.symm)⟩

end OAI.NumberTheory.Langlands.Fock
