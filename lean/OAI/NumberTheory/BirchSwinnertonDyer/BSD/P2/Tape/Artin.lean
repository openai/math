module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pairing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Cardinal

/-!
# An Artin multiplicity as a torsion length
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
open H P1 Common

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good]

theorem artin {F : Level} (r : Irr F.G) {s : ℂ} {m : ℕ} (hm : 0 < m)
    (hzero : (Lambda r.artin).ord s = m) :
    ∃ (p : Seam) (h : T.Pitched p.toProfile), p.AtLevel F ∧ p.energy = m ∧
      ∀ D : Beat, 0 < D.a →
        Torsion (h.rhythm.J p.mu D) ∧ deg (h.rhythm.J p.mu D) = m := by
  obtain ⟨y, rfl, rfl⟩ := (zeros_irr r s m hm).mp hzero
  obtain ⟨p,hp,hF,-,-,e⟩ := Seam.exists_cardinal_normalized F r y 0 true
  have h := T.pitched_smooth hp
  exact ⟨p,h,hF,e,fun D ha => ⟨h.torsion _,(h.length D ha).trans e⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
