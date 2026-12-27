module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Parade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Order
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Spots
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Tilt

/-!
# An infinite sequence of elliptic examples
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
open BSD.Common Set Filter
open scoped Topology

theorem parades (rk : ∀ E : EC ℚ, E.analyticRank = E.spec.rank) : Parades := by
  intro E B j hj
  let M : ℕ+ := ⟨8 * (E.conductor * B.factorial),
    Nat.mul_pos (by decide) (Nat.mul_pos E.conductor_pos B.factorial_pos)⟩
  have he : 8 ∣ M.val := dvd_mul_right ..
  have hl : E.conductor ∣ M.val := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have hb : B.factorial ∣ M.val := dvd_mul_of_dvd_right (dvd_mul_left ..) _
  let f := (E.prescribed M M.pos he hl j (by omega)).natEmbedding _
  let d (i : ℕ) := (f i).val
  have di : Function.Injective d := Subtype.val_injective.comp f.injective
  have hd i := (f i).prop
  choose F t using fun i => (hd i).2.2.2.2.1
  have nt i := (hd i).2.2.2.2.2 _ (t i)
  have sf i := (hd i).2.1
  have sign i := (hd i).2.2.2.1
  have ab : Function.Injective fun i => (d i).natAbs := by
    intro i k h
    apply di
    change (d i).natAbs = _ at h
    rw [← Int.sign_mul_abs (d i), ← Int.sign_mul_abs (d k),
      sign i, sign k, ← Int.natCast_natAbs, ← Int.natCast_natAbs, h]
  have r (i) : (read (F i)).A.rank = j := by
    have h := (nt i).1
    rw [(F i).analyticOrderAt_one, rk] at h
    rw [read_A]
    exact Nat.cast_injective h
  refine ⟨F, fun i => spots (t i) (sf i) he (hd i).2.2.1 B hb, r, ?_, ?_⟩
  · intro i k h
    change (F i).conductor = (F k).conductor at h
    rw [(nt i).2.1,(nt k).2.1] at h
    exact ab (Nat.pow_left_injective (by decide : 2 ≠ 0)
      (mul_left_cancel₀ E.conductor_pos.ne' h))
  · rintro rfl i k ne
    exact tilt (t i) (sf i) (r i) (t k) (sf k) (r k)
      ((sign i).trans (sign k).symm) (ab.ne ne)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
