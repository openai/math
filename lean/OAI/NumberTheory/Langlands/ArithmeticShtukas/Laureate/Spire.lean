module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Choir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Turn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Climb
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Building upgrades
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Carousel

variable {T : SealBase} {o p : Seal T} {m : Seal.Mode}

lemma Choir.source {A B : DGCat.{0}} [Stable A] [Stable B] {J : Type}
    {q : J → Price A.triCat} {r : J → Price B.triCat}
    (c : Choir r) (h : Rich .full q) {F : Enh A B} (f : Speed q r 1 F) :
    Choir q where
  complete i := full_complete (h i)
  close i j := by
    obtain ⟨k,t⟩ := c.close i j
    exact ⟨k,(Pace.one.mp (f i)).close (Pace.one.mp (f j)) t⟩

lemma seal_track (c : Choir T.price) (s : p.Spec m)
    (b : Bright p.price p.gen.ob) (g : ∃ G : Graph, T.K = G.shape) :
    Track p m where
  spec := s
  regular i := (s.display i).regular (c.complete i).regular
  graph := g
  narrow x y ε h := by obtain ⟨i,t,u,v⟩ := b x y ε h; exact ⟨i,t,u.1,v.2⟩


lemma spire [SealLaw] [TurnLaw] (inh : Nonempty T.I)
    (c : Choir T.price) (s : o.Spec .direct)
    (b : Bright o.price o.gen.ob) (g : ∃ G : Graph, T.K = G.shape) :
    ∃ p : Seal T, ∃ d : Enh o.S p.S, Upgrade o p d ∧ Choir p.price ∧
      Nonempty (o.test ≅ p.test.comp d) := by
  obtain ⟨p,t⟩ := SealLaw.exists_spec T .full c.rich
  have cp := c.source t.complete (Speed.one.mpr t.display)
  obtain ⟨f,a,e,x⟩ := shade_lift s inh cp.rich c.rich
    (fun i => show_mk (t.display i)) (fun i => show_mk (s.display i))
    (shade t.agreement) (shade s.agreement)
  have sp : Speed o.price p.price 1 f.rep := fun i => Pace.of_rep_shows (x i)
  have br : Bright p.price p.gen.ob := (b.map sp).iso (fun i => ((vert _ i).enh.h.mapIso a.some))
  refine ⟨p,f.rep,upgrade (seal_track c t br g) s (Speed.one.mp sp) a inh cp.close,cp,?_⟩
  exact DMap.mk_eq.mp (by rw [DMap.mk_comp,DMap.mk_rep,e])

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
