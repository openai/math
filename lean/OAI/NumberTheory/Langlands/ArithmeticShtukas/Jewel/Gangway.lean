module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Hitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Over
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Reeve

/-! # The wax-slide criterion -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}

abbrev Pilot.Hitched (c : Pilot m)
    {X Y : L.Wire} (a : c.seat X ≅ c.seat Y) : Prop :=
  Hitch c.live.run X Y a

theorem Storm.hitch
    {c : Pilot m} (tc : Tow c) {u}
    (hu : IsCharge (C := (L.pier m).C.triCat) u)
    {X Y : L.Wire} {a : c.seat X ≅ c.seat Y} (h : c.Hitched a) (q : Sirocco) (P : K)
    {Z : (L.pier m).C.Obj} (t : c.seat Y ⟶ Z) :
    Storm q P c u (a.hom ≫ t) ↔ Storm q P c u t := by
  refine Hitch.transfer (Z := Z)
    (R := c.live.run) (fun _ t => Storm q P c u t) ?_ h t
  exact fun _ _ g hg t => Storm.link tc hu g hg t

variable {m' : L.Officers}
  (c : Pilot m) (d : Pilot m')
  (F : (L.pier m).C.Obj ⥤ (L.pier m').C.Obj)
  {B B' : L.Wire} {Z : (L.pier m).C.Obj} {Z' : (L.pier m').C.Obj}

/-- Reel off two chamber hitches and span by one gate. -/
def Slide (t : c.seat B ⟶ Z) (t' : d.seat B' ⟶ Z') : Prop :=
  ∃ X : L.Wire, ∃ (a : c.seat X ≅ c.seat B) (b : d.seat X ≅ d.seat B'),
    c.Hitched a ∧ d.Hitched b ∧ Spans c d F (a.hom ≫ t) (b.hom ≫ t')

variable {c d F} {t : c.seat B ⟶ Z} {t' : d.seat B' ⟶ Z'}

theorem Slide.storm {u : (L.pier m).Rate} {v : (L.pier m').Rate}
    (h : Slide c d F t t') (tc : Tow c) (td : Tow d)
    (p : Pass (L.pier m).price u (L.pier m').price v F)
    (hu : IsCharge (C := (L.pier m).C.triCat) u)
    (hv : IsCharge (C := (L.pier m').C.triCat) v)
    (q : Sirocco) (P : K) :
    Storm q P c u t ↔ Storm q P d v t' := by
  obtain ⟨_, _, _, ha, hb, s⟩ := h
  rw [← Storm.hitch tc hu ha, ← Storm.hitch td hv hb]
  exact s.storm tc td p hv q P

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
