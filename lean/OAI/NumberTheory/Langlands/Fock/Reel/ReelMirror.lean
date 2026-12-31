module

public import OAI.NumberTheory.Langlands.Fock.Desk
public import OAI.NumberTheory.Langlands.Fock.Hotel
public import OAI.NumberTheory.Langlands.Fock.Palette.MonitorLift

/-! Reels are determined by their effect on wires. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Reel

open DG Palette _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

variable {E : Ac.{0}} {S : TriCat.{0}} {x y : E}

def hand (A : Reel E S) (f : Mor x y) (X : S) := A.map f (𝟙 X)

theorem map_decomp (A : Reel E S) (f : Mor x y) {X Y} (g : X ⟶ Y) :
    A.map f g = A.hand f X ≫ (A.left y).map g := by
  change _ = A.map _ _ ≫ A.map _ _
  rw [← A.map_comp, Mor.seq_aid, Category.id_comp]

theorem strip_iso {A B : Reel E S}
    (e : ∀ x, A.left x ≅ B.left x)
    (nat : ∀ {x y} (f : Mor x y) X,
      Through ((e x).app X) ((e y).app X) (A.hand f X) (B.hand f X)) :
    Nonempty (BiAI A.strip B.strip) := by
  have all {x y} (f : Mor x y) {X Y} (g : X ⟶ Y) :
      Through ((e x).app X) ((e y).app Y) (A.map f g) (B.map f g) := by
    rw [map_decomp, map_decomp]
    exact (nat f X).comp ((e y).hom.naturality _)
  exact ⟨⟨fun x X => isoTrio ((e x).app (S.unpack X)), fun f g => (all f g.untri).eq⟩⟩

end

variable {V : Type} {wire : V → V → Type} {B : DGCat.{0}} [Stable B] {E : Ac.{0}}
    {b : Palette wire B} {t : b.Steps} {good : Enh B B → Prop}
    {A C : Reel E B.triCat}

abbrev leftAt (A : Reel E B.triCat) (x : E) : B.Obj ⥤ B.Obj := A.left x

/-- The reel admits a good presentation. -/
def Admits (A : Reel E B.triCat) (good : Enh B B → Prop) : Prop :=
  ∃ p : ∀ x, View good (A.leftAt x),
    ∀ {x y} (f : Mor x y), Raises (p x) (p y) (A.hand f)

theorem Admits.lifts (h : A.Admits good) : A.Lifts := by
  obtain ⟨p,k⟩ := h
  exact ⟨fun x => (p x).repr, fun x => (p x).iso, @k⟩

theorem Lifts.admits (h : A.Lifts)
    (g : ∀ x (F : Enh B B), (F.h ≅ A.leftAt x) → good F) :
    A.Admits good := by
  obtain ⟨F,e,k⟩ := h
  exact ⟨fun x => ⟨F x, g x _ (e x), e x⟩, fun f => k f⟩

/-- Compare on wires and lift the comparison. -/
theorem Admits.iso (d : Tested t good) (h : A.Admits good) (k : C.Admits good)
    (e : ∀ x i, A x (b.obj i) ≅ C x (b.obj i))
    (nat : ∀ {x y i j} (f : Mor x y) (a : wire i j),
      Through (e x i) (e y j) (A.map f (b.arr a)) (C.map f (b.arr a))) :
    Nonempty (BiAI A.strip C.strip) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  choose u l g using fun x => d.raise_iso (p x) (q x) (e x)
    (fun a => nat (aid x) (t.wireOf a))
  refine strip_iso u ?_
  intro x y f X
  refine Raises.ext d ((h f).comp (l y)) ((l x).comp (k f)) (fun i => ?_) X
  rw [g, g]
  have z := nat f (t.loop i)
  rw [t.arr_loop] at z
  exact z

variable {L : Type} {tick : L → L → Type} {w : Wallpaper E wire tick} {m : BiAF E E E}

/-- Reel realizes the move on wires. -/
def Carries (A : Reel E B.triCat) (b : Palette wire B) (f : w.Move m) : Prop :=
  ∃ e : ∀ x i, A x (b.obj i) ≅ b.obj (f.dest x i),
    ∀ ⦃x y i j⦄ (g : Mor x y) (a : wire i j),
      Through (e x i) (e y j) (A.map g (b.arr a)) (b.arr (f.send g a))

theorem Carries.iso (d : Tested t good) (h : A.Admits good) (k : C.Admits good)
    {f : w.Move m} (p : A.Carries b f) (q : C.Carries b f) :
    Nonempty (BiAI A.strip C.strip) := by
  obtain ⟨e,p⟩ := p
  obtain ⟨v,q⟩ := q
  exact Admits.iso d h k (fun x i => e x i ≪≫ (v x i).symm)
    (fun g a => (p g a).trans (q g a).symm)

end OAI.NumberTheory.Langlands.Fock.Reel
