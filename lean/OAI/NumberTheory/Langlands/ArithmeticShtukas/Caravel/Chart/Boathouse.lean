module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Sounding
public import OAI.NumberTheory.Langlands.Cutter

/-! # Bring the crew aboard the cutter -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Double Confluence Filter Bench
open scoped Ac

variable {x : Plan s} {d : Duration} {z : Chart x} {a : x.Flag}

open Reservoir PIT

namespace Chart

section
variable (z : Chart x) (d : Duration)

abbrev cutterBoat : (s.D.river x.Y).Boat where
  grades := ((x.port d).machine z.m).R

abbrev boatHedge : Hedge (z.cutterBoat d).M :=
  ((x.port d).stage x.y).hedge z.m z.p.F

abbrev Oar := (z.boatHedge d).Oar

abbrev beacon : ((z.boatHedge d).grove.seeds z.p.F.plainHead.eff).Rep (z.port d).C.triCat :=
  ((x.port d).scene x.y z.p.F z.m).gen z.p.c

end

namespace Live
variable (l : z.Live a)

abbrev trimmed (d) : a.skiff.Trim (z.boatHedge d) := l.port d

variable (o : z.Oar d)

abbrev line (X Y) (f : s.D.W.Mat X Y) : l.island d X ⟶ l.island d Y :=
  floodLine s.D (l.trimmed d) o (z.beacon d) X Y f

abbrev Squall (X V) {Z W}
    (t : l.island d X ⟶ Z) (u : l.island d (X ⊗ₒ V) ⟶ W) :=
  Reservoir.Squall s.D (l.trimmed d) o (z.beacon d) X V t u

end Live

def Moored (o : z.Oar d) (r : s.D.S.Region) : Prop :=
  ∀ i, s.D.S.Agree r (o.m i) 1

theorem moored (z : Chart x) (d) {r} (le : Basin x r)
    (gap : s.D.S.Bank (berth s x.seed \ r)) :
    ∃ o : z.Oar d, z.Moored o r := by
  obtain ⟨m, into, agr⟩ := oar_move le gap
  exact ⟨⟨(x.port d).portOpen .., fun _ => m, .of_forall (fun _ => into)⟩, fun _ => agr⟩

namespace Live
variable (l : z.Live a) (o : z.Oar d) {r} (le : Basin x r)

theorem line_eq (m : z.Moored o r) (X Y) (f : s.D.W.Mat X Y)
    (h : s.D.R.stored.Supports r f) :
    l.line o X Y f = l.cross d (fun _ => f) (const_safe le _ h) := by
  have map (g g' : Bay x X Y) (e : g = g') (hg hg') :
      l.cross d g hg = l.cross d g' hg' := by cases e; rfl
  let g := s.D.fleet x.y X Y (fun _ => f)
  exact map (o.move g) _ (funext fun i => h.fix (m i)) (o.secure g) _

/-- A frame with line and squall data poses the required Sounding. -/
def sounding (m : z.Moored o r)
    (F : Frame s.D d.val (z.port d).C.triCat)
    (seat : ∀ X, F.obj X ≅ l.island d X)
    (mirror : ∀ X Y (f : s.D.W.Mat X Y),
      F.act f ≫ (seat Y).hom = (seat X).hom ≫ l.line o X Y f)
    (fresh : ∀ X V {Z} (g : l.island d X ⟶ Z),
      l.Squall o X V g
        ((seat (X ⊗ₒ V)).inv ≫ F.boost V ((seat X).hom ≫ g))) :
    Sounding l d le where
  frame := F
  seat := seat
  step f h := by rw [mirror, l.line_eq o le m _ _ f h]
  current X V Z t := by
    classical
    obtain ⟨u, tiny, h⟩ := fresh X V t
    let q i := if s.D.S.Tiny (u i) then u i else ⊥
    refine ⟨q, fun i => ?_, ?_⟩
    · unfold q; split
      · assumption
      · exact s.D.S.tiny_bot
    intro w hw
    have safe : ∀ᶠ i in x.y.f,
        s.D.R.stored.Supports (berth s x.seed \ u i) (w i).u.hom := by
      filter_upwards [tiny] with i hi
      have h' : (w i).Held (r \ u i) := by
        simpa only [q, ite_eq_left hi] using hw i
      exact h'.mono (sdiff_le_sdiff le le_rfl)
    obtain ⟨e, eq⟩ := h (fun i => (w i).u.hom)
      (.of_forall fun i => (w i).u.hom_isIso) safe
    refine ⟨e, ?_⟩
    rw [← cancel_epi (seat (X ⊗ₒ V)).inv, ← Category.assoc, Iso.inv_hom_id_assoc]
    exact eq

end Live
end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
