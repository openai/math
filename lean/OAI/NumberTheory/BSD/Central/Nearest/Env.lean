module

public import OAI.NumberTheory.BSD.Central.Deck.Env
public import OAI.NumberTheory.BSD.Central.Deck.PlotStory
public import OAI.NumberTheory.BSD.Central.Nearest.Def
import OAI.NumberTheory.BSD.Central.Nearest.Bundle
import OAI.NumberTheory.BSD.Central.Nearest.Ultra

/-!
# Defect in the environment

`view` goes from a *rank* ultrapower of neutrals into the generic
stage of an arithmetic ultrapower. The resulting defect is cylindrical.
Moreover on cuts represented by componentwise lifts from the original
generic stage (through two strong extensions), it coincides with
defect against only the clear cuts coming from the flashback.
-/

public section
namespace OAI.NumberTheory.BSD.Deck

theorem Env.cylindrical_view {G : PhaseGroup} {D : Deck G} {I : Type} (s : D.Env I) :
    s.view.Cylindrical :=
  s.monoidal_sqn.cylindrical s.ultra_PN s.tr.ultra (fun _ => D.A.cylindrical_nG)

section
variable {G : PhaseGroup} {D P : Deck G} {I : Type}
  {p : Plot D P} {s : P.Shop I}
  {X : I → D.A.N.Obj} {Y : I → p.B.A.N.Obj} {Z : I → P.A.N.Obj}
  {x : s.M.Obj} {z : s.N.Obj} {w : s.B.G.Obj}

theorem Shop.Flashback.defect_comp
    (h : s.Flashback p.story)
    {a : h.PM.Link X x} {b : s.PN.Link Z z}
    {c : s.tr.G.Link (fun i => P.A.nG.obj (Z i)) w}
    {m : s.old.Link x z} {n : s.view.Link z w}
    (l : ∀ i, p.e.F.N.Link (X i) (Y i))
    (k : ∀ i, p.z.F.N.Link (Y i) (Z i))
    (hm : h.sqm.Compat (fun i => (k i).comp (l i)) m a b)
    (hn : s.sqn.Compat (fun i => P.A.nG.root (Z i)) n b c)
    {V : ∀ i, (P.A.nG.obj (Z i)).Cut} {v : w.Cut}
    (hc : c.relCut V v)
    (hv : ∀ i, V i ∈ Set.range (fun U => (p.z.F.nbLink (k i)).fiber.cut
      ((p.e.F.nbLink (l i)).fiber.cut U))) :
    (n.comp m).defect v = n.defect v := by
  apply hn.defect_comp hm s.ultra_PN h.ultra_PM s.tr.limit hc
  intro i
  obtain ⟨Ui, hi⟩ := hv i
  rw [← hi]
  exact AC.Map.defect_comp_nG₂ ..
end

end OAI.NumberTheory.BSD.Deck
