module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Generator
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
Noetherian primary boxes have bounded exponent and finite stalks.
Also detection lemma into finite constant coefficients.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

set_option autoImplicit false

public section

namespace BSD.Moon

open Modular.Auto

variable {p : Nat.Primes}

/-- Cyclic coefficients suffice for detection on groups killed by
a fixed prime power. -/
theorem detect_cyclic {A : Type} [AddCommGroup A] {n : ℕ}
    (h : ∀ x : A, Killed p n x) {x : A} (ne : x ≠ 0) :
    ∃ u : A →+ ZMod (p.val ^ n), u x ≠ 0 := by
  obtain ⟨u,e⟩ := PMod.detect (h x).tors ne
  choose k hk using fun a => ((h a).map u).multiple
  have r (i j : ℕ) : (i : ZMod (p.val ^ n)) = j ↔
      i • (PMod.gen n : PMod p) = j • PMod.gen n := by
    rw [nsmul_eq_nsmul_iff_modEq,PMod.addOrderOf_gen,ZMod.natCast_eq_natCast_iff]
  refine ⟨.mk' (fun a => k a) ?_, ?_⟩
  · intro a b
    rw [← Nat.cast_add, r, add_smul, ← hk, ← hk, ← hk, map_add]
  · change (k x : ZMod (p.val^n)) ≠ 0
    rwa [Ne, ← Nat.cast_zero, r, zero_smul, ← hk]

namespace Box.Noeth

variable {X : Land} {A : Box X}

theorem killed (a : Noeth A) (h : RawPrimary p A) :
    ∃ n : ℕ, 0 < n ∧ ∀ x (t : A.stalk x), Killed p n t := by
  have c (n : ℕ) : (p.val ^ n • rid A).Closed 0 :=
    ⟨by rw [Plate.DG.Deg,map_nsmul,(closed_rid A).deg.eq],
     by rw [Plate.DG.Cycle,map_nsmul,(closed_rid A).cyc.eq,smul_zero]⟩
  obtain ⟨n,m⟩ := a.holds (fun n => (c n).ker)
    (Monotone.directed_le fun _ _ e _ _ k => Killed.mono k e)
  refine ⟨n+1,Nat.zero_lt_succ _,fun x t => ?_⟩
  obtain ⟨i,k⟩ := h x t
  exact Killed.mono (m i x k) (Nat.le_succ _)

theorem finite (a : Noeth A) (h : RawPrimary p A) (x : X.Pt) : Finite (A.stalk x) := by
  have := Module.Finite.iff_addGroup_fg.mp (a.fg x)
  apply _root_.AddCommGroup.finite_of_fg_isAddTorsion
  intro t
  obtain ⟨n,e⟩ := (h x t).order
  rw [← addOrderOf_pos_iff, e]
  exact pow_pos p.prop.pos _

end Box.Noeth
end BSD.Moon

end
end OAI.NumberTheory.BirchSwinnertonDyer
