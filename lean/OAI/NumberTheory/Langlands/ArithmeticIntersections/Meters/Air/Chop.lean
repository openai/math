module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirShell

/-!
# Row tests with zero target are unnecessary
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Air
open Measurements Digit

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]
variable {Z : Type} {r : Range}

theorem chop (xs : List (Note p D Z r)) (z) :
    lattice xs z = lattice (xs.filter (0 < ·.k)) z := by
  have hr : rows (packet xs z).rows = rows (packet (xs.filter (0 < ·.k)) z).rows := by
    funext u
    ext x
    simp only [mem_rows_iff, packet, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨h,g⟩
      exact ⟨h, fun a ⟨i,⟨hx,_⟩,eq⟩ => g a ⟨i,hx,eq⟩⟩
    · rintro ⟨h,g⟩
      refine ⟨h,?_⟩
      rintro a ⟨i,hx,rfl⟩
      by_cases l : 0 < i.k
      · exact g _ ⟨_,⟨hx,l⟩,rfl⟩
      have : Subsingleton (Loc p (DA p (ZMod (p ^ (i.atPoint z).k)))) := by
        rw [show (i.atPoint z).k = 0 from Nat.eq_zero_of_not_pos l, pow_zero]
        unfold Loc DA; infer_instance
      rw [Subsingleton.elim (locMap _ x) 0]
      exact Submodule.zero_mem _
  unfold lattice DigitPacket.lattice
  rw [hr]
  rfl

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
