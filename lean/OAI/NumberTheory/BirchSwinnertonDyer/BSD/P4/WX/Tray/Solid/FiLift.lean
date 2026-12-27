module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.FiTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FiSections

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat

namespace Tray.Solid

variable {C : Context} {W : WX C} {x y : W.Tray} {p : Nat.Primes}
variable {hx : x.Solid} {hy : y.Solid}

lemma Consistent.lift {g : Tip x y p} (h : hx.Consistent hy g) :
    ∃ f, hx.TraceFi hy f g := by
  exact sqr_lift_nat hx hy g h

variable (hx hy)

lemma testFi_sat_ext {d : W.T} {f f' : Sat (x.slotFi p) (y.slotFi p) d}
    (h : ∀ i n, ∃ (e : STw p W.I)
      (g : Sat (x.probeSlot (probe% W p i n)) (y.probeSlot (probe% W p i n)) e),
      (hx.testFi p i n).Rel (hy.testFi p i n) f g ∧
      (hx.testFi p i n).Rel (hy.testFi p i n) f' g) :
    f = f' := by
  exact by
    choose e g hf hg using h
    exact sqr_ext hx hy g hf hg

end Tray.Solid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
