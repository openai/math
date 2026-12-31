module

public import OAI.NumberTheory.Langlands.Fock.Reel.ReelMirror
public import OAI.NumberTheory.Langlands.Fock.LitLobby
public import OAI.NumberTheory.Langlands.Fock.Palette.Tint.TintIso
import OAI.NumberTheory.Langlands.SliceLift

/-! Reel of a strand. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Strand

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {A B : DGCat.{0}} [Stable A] [Stable B]
    {E : Ac.{0}} {i : AF E A.triCat.ac}
    {R : DG.Shape} {π : Enh B (R ⤇ A)} (s : Strand π)

section

variable (i)

theorem hand_eq {x y : E} (g : Mor x y) (Y) :
    (s.reel i).hand g Y = (s.act.right Y).h.map ((enter i).map g.cat) :=
  s.act.map_right ..

theorem left_eq (x) {Y Z} (a : Y ⟶ Z) :
    ((s.reel i).leftAt x).map a = (s.act.left ((enter i).obj x)).h.map a := by
  change s.act.map ((enter i).map (𝟙 x)) a = _
  rw [(enter i).map_id, Bia.map_left]

def reelIso (x) : (s.act.left ((enter i).obj x)).h ≅ (s.reel i).leftAt x :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun a => by
    rw [left_eq]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end

theorem admits {good : Enh B B → Prop} (h : ∀ x, good (s.act.left ((enter i).obj x))) :
    (s.reel i).Admits good := by
  refine ⟨fun x => ⟨_,h x,reelIso i s x⟩, fun {x y} g =>
    ⟨s.act.table.h.map ((enter i).map g.cat), fun Y => ?_⟩⟩
  rw [hand_eq, Bia.table_map]
  exact Through.refl _

variable {V : Type} {wire : V → V → Type} {b : Palette wire B}
    {X : Type} {tick : X → X → Type} {w : Wallpaper E wire tick}
    {m} {f : w.Move m}

theorem carries (k : Mirror b π) (h : ∀ x, k.gentle (s.act.left ((enter i).obj x)))
    {q : (b.push π).Tint (enter i) f (s.prod.shade R)}
    (l : q.Lifts s.cell) :
    (s.reel i).Carries b f := by
  obtain ⟨e,nat⟩ := Palette.Tint.Lifts.wires q l
    (fun x => k.faithful (h x) k.gentle_id)
  exact ⟨e,@nat⟩

end OAI.NumberTheory.Langlands.Fock.Strand
