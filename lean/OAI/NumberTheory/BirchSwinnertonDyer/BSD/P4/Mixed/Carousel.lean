module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Rod
import OAI.NumberTheory.BirchSwinnertonDyer.Total
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI

/-!
# A cyclic presentation of the sequence
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Mixed

/-- A retract. -/
structure Pocket (A X : Coeff) where
  ins : A ⟶ X
  out : X ⟶ A
  pair : ins ≫ out = 𝟙 _

/-- Compatible retractions. -/
structure Pocket.Step {A B X Y} (l : Pocket A X) (r : Pocket B Y)
    (f : A ⟶ B) (g : X ⟶ Y) : Prop where
  ins : l.ins ≫ g = f ≫ r.ins
  out : g ≫ r.out = l.out ≫ f

def Pocket.e {A X} (l : Pocket A X) : X ⟶ X := l.out ≫ l.ins

/-- The cyclic triple realized as a retract of the total sequence.
Used to make a commuting seed (total) and go from exactness of that one
square-zero operator to short exactness of the sequence. -/
structure Carousel {A B C : Coeff}
    (i : A ⟶ B) (p : B ⟶ C) (D : Coeff) where
  d : D ⟶ D
  sq : d ≫ d = 0
  contract : ∃ h, d.matrix * h + h * d.matrix = 1
  a : Pocket A D
  b : Pocket B D
  c : Pocket C D
  ha : a.Step b i d
  hb : b.Step c p d
  hc : c.Step a 0 d
  all : a.e + b.e + c.e = 𝟙 _

end BSD.P4.Mixed
end

noncomputable section
open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Mixed

open Coeff Total

private def totalCarousel {a b c : UW} (s : Rod a b c) :
    Carousel s.i s.p (total a.coeff b.coeff c.coeff) where
  d := delta s.i s.p
  sq := delta_sq s.zero
  contract := ⟨_, s.split.some.contractDelta_spec⟩
  a := ⟨_,_, in0_out0 ..⟩
  b := ⟨_,_, in1_out1 ..⟩
  c := ⟨_,_, in2_out2 ..⟩
  ha := ⟨in0_delta ..,delta_out1 ..⟩
  hb := ⟨in1_delta ..,delta_out2 ..⟩
  hc := ⟨(in2_delta ..).trans (by simp), (delta_out0 ..).trans (by simp)⟩
  all := by
    apply sum_hom_ext
    · simp [Pocket.e, in0, out0, in1, in2]
    apply sum_hom_ext <;> simp [Pocket.e, in0, out0, in1, in2, out1, out2]

public lemma Rod.Serial.carousel {A B C : Letter} {s : Stem A B C} (h : s.Serial) :
    ∃ D : Letter, Nonempty (Carousel s.i s.p D.coeff) := by
  cases A; cases B; cases C
  rename_i A a B b C c
  obtain ⟨rfl,rfl⟩ : a = b ∧ b = c := h
  refine ⟨⟨A.sum (B.sum C), a⟩, ?_⟩
  cases a
  · exact ⟨totalCarousel s⟩
  · change Nonempty (Carousel _ _ (total A.obj B.obj C.obj).dual)
    rw [total, dual_sum, dual_sum]
    exact ⟨totalCarousel s⟩

end BSD.P4.Mixed

end
end OAI.NumberTheory.BirchSwinnertonDyer
