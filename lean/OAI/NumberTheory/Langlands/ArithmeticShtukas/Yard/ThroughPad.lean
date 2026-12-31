module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Ribbon.Haft
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Batik
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Pad.Skid

/-!
# Sailing squares through pads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac

open Coat Cloud Vista

def square (b : Bench) {X Y S T : b.N} (p : Pad X Y) (r : Pad S T)
    {H} (e : b.Eye H) (f : b.Arr X S) (g : b.Arr Y T) : Prop :=
  (e.map (b.F.map p.pad ≫ₐ f ≫ₐ b.F.map r.pad) =
    e.map (b.F.map p.pad ≫ₐ f)) ∧
  (e.map (b.F.map p.pad ≫ₐ f ≫ₐ b.F.map r.read) =
    e.map (b.F.map p.pad ≫ₐ b.F.map p.read ≫ₐ g))

lemma square_iff {b : Bench} {X Y S T : b.N} {p : Pad X Y} {r : Pad S T} {H} {e : b.Eye H}
    {s : Sq (e.eval X) (e.eval Y)} {t : Sq (e.eval S) (e.eval T)}
    (hs : (p.map e.eval).Fits s) (ht : (r.map e.eval).Fits t)
    {f : b.Arr X S} {g : b.Arr Y T} :
    s.Square t (e.map f) (e.map g) ↔ square b p r e f g := by
  rw [hs.square ht]
  unfold square
  simp only [e.map_seq]
  rfl

variable [Wires.ExtensionKit.{0,0}]

namespace Passage.Ribbon.Holds

variable {q : Passage}
variable {X Y S T : q.N} {X' Y' S' T' : q.N'}
variable {a : q.Ribbon X X'} {b : q.Ribbon Y Y'} {c : q.Ribbon S S'} {d : q.Ribbon T T'}
variable {p : Pad X Y} {p' : Pad X' Y'} {r : Pad S T} {r' : Pad S' T'}
variable {w : Height}


lemma sends (u : a.Holds b p p') (v : c.Holds d r r')
    {f f' g g'} (h : a.Sews c f f') (k : b.Sews d g g')
    (s : square _ p r (q.eye w) f g) :
    square _ p' r' (q.eye' w) f' g' :=
  let pad := u.pad.active
  ⟨(pad.seq (h.seq v.pad.active)).wash_eq w (pad.seq h) s.1,
   (pad.seq (h.seq v.read.active)).wash_eq w (pad.seq (u.read.active.seq k)) s.2⟩

lemma sail (u : a.Holds b p p')
    {s : Sq _ _} {s' : Sq _ _}
    (hs : (p.map (q.eye w).eval).Fits s) (hs' : (p'.map (q.eye' w).eval).Fits s')
    (y) :
    a.dye w (s.pull y) = s'.pull (b.dye w y) := by
  rw [hs.pull,hs'.pull,Pad.lift,Pad.lift,dye_inf]
  exact congrArg₂ _ (u.pad.active.range w) (u.read.active.pull w y)

end Passage.Ribbon.Holds
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
