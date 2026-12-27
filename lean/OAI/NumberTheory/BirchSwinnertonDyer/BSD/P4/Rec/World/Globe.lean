module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Expansion


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec.World
open Rope P3.Paired SharedCat

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
  {P : Config} {s : Script P} {U V : World s C}

structure Map (U V : World s C) where
  sys : U.sys ⟶ V.sys
  pair : U.X ⟶ V.X
  inter : U.line.Inter V.line sys pair.f

namespace Map
variable (m : Map U V)

abbrev cx : U.cx ⟶ V.cx := Pair.complexMap' U.x V.x m.pair

abbrev cube : U.F.complex ⟶ V.F.complex :=
  (SharedCat.cube ℕ).cochainMap (U.F.morph V.F m.sys.slice)

abbrev cell (k n i) : U.cell k n i ⟶ V.cell k n i := m.sys.app _

@[reassoc]
lemma q : U.q ≫ m.cx = m.cube ≫ V.q :=
  U.pred.naturality V.pred _ m.inter

@[reassoc]
lemma read (n i) : U.read n i ≫ m.cx.f n = m.cell 1 n i ≫ V.read n i :=
  m.inter.read ..

@[reassoc]
lemma spot (k n i) :
    s.spot U.line U.x k n i ≫ m.cell k n i =
      m.cx.f n ≫ s.spot V.line V.x k n i :=
  m.inter.spot ..

@[reassoc]
lemma eye (k n i) :
    U.eye k n i ≫ m.cell k n i =
      m.cube.f n ≫ V.eye k n i := by
  unfold World.eye Expansion.select Expansion.probe
  rw [assoc, cube, Cell.cochainMap_π_assoc, U.F.morph_eval]; rfl

@[reassoc]
lemma zone (k n i) :
    U.zone k n i ≫ m.cell k n i = m.cell k n i ≫ V.zone k n i :=
  m.sys.zone ..

variable {A B : C} {k : ℕ} {n : ℤ}

/-- Naturality of delayed evaluation given just the square **on
formal faces**. No need to exhibit an entrywise identity (in
particular no need to choose stencil witnesses naturally). -/
lemma delayed (u : Stencil U.sys k n A) (v : Stencil V.sys k n B)
    (b : A ⟶ B) (h : u.face U.F ≫ b = m.cube.f n ≫ v.face V.F) :
    u.delayed s U.line U.x ≫ b = m.cx.f n ≫ v.delayed s V.line V.x := by
  let w : Stencil U.sys k n B :=
    ⟨fun i => u.entry i ≫ b - m.cell k n i ≫ v.entry i⟩
  have hm : w.face U.F = 0 := by
    rw [U.face]
    rw [U.face,V.face] at h
    simp only [w,comp_sub,m.zone_assoc,Finset.sum_sub_distrib,sub_eq_zero]
    simpa only [sum_comp,comp_sum,assoc,m.eye_assoc] using h
  have hm' := U.pred.back w 0 (by rw [hm, comp_zero])
  rw [comp_zero,Stencil.delayed] at hm'
  simp only [w,comp_sub,m.spot_assoc,Finset.sum_sub_distrib,sub_eq_zero] at hm'
  simpa only [Stencil.delayed,sum_comp,comp_sum,assoc] using hm'

end Map
end BSD.P4.Rec.World

end OAI.NumberTheory.BirchSwinnertonDyer
