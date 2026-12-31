module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Land
import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Loads

/-! Live contexts floating on flight boxes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Cube Filter Cuisine Supply
open scoped Ac Topology

variable {I : Type} {M : Machine I} {n : ℕ}
variable {s : Station I} {φ : Flight M n} {x y : Qty} {t : Stamp M}

theorem raft
    (stock : WellStocked s.U s.K s.F) (valid : φ.Valid s y)
    (all : (φ.launch y (0:ℚ)).all =ᶠ[s.U.f] φ.all)
    (h : t.Final s) (white : s.F.White x) {c : ℝ} (pos : 0 ≤ c) :
    ∃ l : Context M ℚ, Wage.Placed s φ t.mark x c l.sheet.box ∧
      l.OK s ∧ l.Use s (φ.launch y (0:ℚ)).all ∧ l.sheet.tag.width = x ∧
      ∀ v : Vtx n, Swell M s (x + level v • y) (l.sheet.box.mul (φ.load v))
        (fun _ => x + level v • y) t.mark c := by
  have u := valid.setup.usage
  have be := h.2 _ u.toAllowed u.spare
  obtain ⟨l,rfl,o,q,rfl,-,use⟩ :=
    land stock .univ h.1 u.spare.roleSpare be white.supports (0 : ℚ) pos
  have marked := o.marked.resetYaw ()
  rw [q] at marked
  have wet : Swell M s x l.sheet.box (fun _ => x) l.stamp.mark (rank M s.U l.pre.box) :=
    ⟨marked,white,o.hasMass⟩
  have d := harbor o use
  refine ⟨l,⟨⟨_,wet⟩,d,be⟩,o,⟨?_,?_⟩,by rw [q]; rfl, valid.floats wet d be⟩
  · filter_upwards [use.1,all] with i p eq
    rwa [eq]
  · filter_upwards [use.2,all] with i p eq
    rwa [eq]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
