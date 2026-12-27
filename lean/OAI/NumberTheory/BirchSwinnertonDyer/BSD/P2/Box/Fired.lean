module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Binary

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P2.Box

variable {P I : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ]
  {r : P} {C : Type*} [Category* C] [Preadditive C]
  (V : Box I r ⥤ C) [Binary V]

variable {D E F : Box I r} {i : I}

/-- Project to left and include back. -/
def Split.fire (h : Split i D E F) : End (V.obj D) :=
  h.proj V ≫ inc V h.left

/-- One step along axis i (or skipping this axis). -/
def Fired (i : I) (f : End (V.obj D)) : Prop :=
  f = 𝟙 _ ∨ ∃ E F, ∃ (h : Split i D E F), f = h.fire V

lemma Fired.skip (D : Box I r) (i : I) : Fired V i (D:=D) 1 := Or.inl rfl

lemma Split.fired (h : Split i D E F) : Fired V i (h.fire V) :=
  Or.inr ⟨_,_,h,rfl⟩

end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
