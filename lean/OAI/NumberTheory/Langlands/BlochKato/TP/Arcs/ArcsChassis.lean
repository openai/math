module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Arcs.ArcsSlope
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chassis
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The Tate test carries actual roots of unity
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Arcs

open ArithmeticGeometry.Langlands

open _root_.Matrix

theorem tate {p : ℕ} [Fact p.Prime] {J : Type} (s : Arcs p Unit J)
    (h : s.ρ = chassis p) {n a} (ha : s.Hands n a) :
    a.Tate p n where
  card := by rw [card_coeff]; simp
  root := by
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgClosure ℚ) (p ^ n)
    let f (x : ZMod (p^n)) := ζ ^ x.val
    have fn (m : ℕ) : f m = ζ ^ m := by
      dsimp [f]
      rw [ZMod.val_natCast]
      conv_rhs => rw [← Nat.mod_add_div m (p^n), pow_add, pow_mul,
        hζ.pow_eq_one, one_pow, mul_one]
    refine ⟨fun x => f (x ()), fun x y h => ?_, ?_, fun x y => ?_, fun g x => ?_⟩
    · funext ⟨⟩
      exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)
    · exact show f 0 = 1 by simp [f]
    · change f (x () + y ()) = _
      conv_lhs =>
        rw [← ZMod.natCast_zmod_val (x ()), ← ZMod.natCast_zmod_val (y ()), ← Nat.cast_add]
      rw [fn, pow_add]
    · let c := (cyclo ℚ p g).val.toZModPow n
      have ht : a g x () = c * x () := by
        rw [ha, h, chassis_apply]
        simp [c, mulVec, dotProduct]
      dsimp only
      rw [ht]
      conv_lhs =>
        rw [← ZMod.natCast_zmod_val c, ← ZMod.natCast_zmod_val (x ()), ← Nat.cast_mul]
      rw [fn, pow_mul]
      change (ζ ^ ((cyclo ℚ p g).val.toZModPow n).val) ^ _ = g (ζ ^ (x ()).val)
      rw [map_pow, cyclo_spec p g ζ hζ.pow_eq_one]

end OAI.NumberTheory.Langlands.BlochKato.TP.Arcs
