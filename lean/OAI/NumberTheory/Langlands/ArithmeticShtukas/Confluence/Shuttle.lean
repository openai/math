module

public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! A slot unitizer (through isomorphism with unit). -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence


open scoped Ac

variable (D : Cloud)

structure Shuttle (S : D.N) where
  u : IsoA (D.W.wire S) (D.W.wire (tUnit D.N))

namespace Shuttle

variable {D} {S : D.N} (w : Shuttle D S)

def atX (X : D.N) : IsoA (D.W.wire (X ⊗ₒ S)) (D.W.wire X) :=
  (D.R.active.wlIso X w.u).trans (D.W.wire.iso (tRUnit X))

variable {X Y Z : D.N}

def carry (f : D.W.Mat (X ⊗ₒ S) (Y ⊗ₒ S)) : D.W.Mat X Y :=
  (w.atX X).inv ≫ₐ f ≫ₐ (w.atX Y).hom

theorem carry_seq (f : D.W.Mat (X ⊗ₒ S) (Y ⊗ₒ S)) (g : D.W.Mat (Y ⊗ₒ S) (Z ⊗ₒ S)) :
    w.carry (f ≫ₐ g) = w.carry f ≫ₐ w.carry g := by
  simp only [carry, Mor.seq_assoc]
  rw [← Mor.seq_assoc (w.atX Y).hom, IsoA.hom_inv]
  simp

def Held (r : D.S.Region) : Prop := D.R.stored.Supports r w.u.hom

variable {w} {r : D.S.Region}

theorem Held.mono (h : w.Held r) {q} (l : r ≤ q) : w.Held q :=
  Stored.Supports.mono h l

theorem Held.atX (h : w.Held r) (X : D.N) :
    D.R.stored.Supports r (w.atX X).hom :=
  (Stored.Supports.wl h X).seq (D.R.stored.supports_passive _ _)

theorem Held.carry (h : w.Held r) {f : D.W.Mat (X ⊗ₒ S) (Y ⊗ₒ S)}
    (hf : D.R.stored.Supports r f) :
    D.R.stored.Supports r (w.carry f) :=
  (h.atX X).inv.seq (hf.seq (h.atX Y))

end Shuttle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
