module

public import OAI.Geometry.Langlands.EF.Glue.Align
import OAI.Geometry.Langlands.EF.BV.Arithmetic

/-!
# Combining exponent slots
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

theorem combine (s : Scale) (hb : 2*s.e^2 < 2^(s.h^2-1)) (hw : 1 ≤ s.h^2) :
    Nonempty (Combine s) ∧ ∃ z : s.Cost, s.exp z = 0 := by
  let b : ℕ := 2^(s.h^2-1)
  let z : s.Cost := BitVec.ofNat _ b
  have e (x : s.Cost) : s.exp x = x.toNat - (b : ℤ) := by
    simp only [Scale.exp, b, Nat.cast_pow, Nat.cast_ofNat]
  have w : (2 : ℕ)^(s.h^2) = b * 2 := by
    conv => lhs; rw [← Nat.sub_add_cancel hw, pow_succ]
  change 2*s.e^2 < b at hb
  have zz : z.toNat = b := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨fun x => x.1 + x.2 + z, ?_, ?_⟩, z, by rw [e, zz, sub_self]⟩
  · tvolume
    omega
  · intro j k
    rw [e, e, e]
    intro hj hk
    dsimp only
    rw [BitVec.toNat_add, BitVec.toNat_add, zz, Nat.mod_add_mod,
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

end OAI.Geometry.Langlands.EF.Glue
