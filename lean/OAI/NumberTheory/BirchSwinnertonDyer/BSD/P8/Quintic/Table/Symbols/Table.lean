module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table.Data
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table.System.Check


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table

namespace Symbols

variable {M : ℚ → ℂ} (h : Symbols M)

include h

theorem path_value (a : ℤ) (c d : ℕ) (hd : d < c) (he : a*d ≡ 1 [ZMOD c]) :
    M (a/c) = path c d * M (1/8) := by
  obtain ⟨b,hb⟩ := he.symm.dvd
  obtain ⟨_,_,cert⟩ := System.exists_certificate
  exact cert.path_value h a b c d hd (by rw [mul_comm b]; omega)

theorem three_eighth : M (3/8) = M (1/8) := by
  simpa [show path 8 3 = 1 by decide +kernel] using path_value h 3 8 3 (by decide) (by decide)

theorem integral (x : ℚ) : ∃ a : ℤ, M x = a * M (1/8) := by
  have : NeZero x.den := ⟨x.den_pos.ne'⟩
  let a : ZMod x.den := x.num
  have ha : IsUnit a := by
    have hr := (ZMod.isUnit_iff_coprime ..).mpr x.reduced
    rw [← Int.cast_natCast] at hr
    rcases Int.natAbs_eq x.num with hp | hn
    · rwa [← hp] at hr
    · unfold a
      rw [hn, Int.cast_neg]
      exact hr.neg
  let d := (ha.unit⁻¹.val)
  have he : x.num*d.val ≡ 1 [ZMOD x.den] :=
    (ZMod.intCast_eq_intCast_iff ..).mp (by push_cast; rw [ZMod.natCast_zmod_val]; exact ha.unit.mul_inv)
  exact ⟨_, Rat.num_div_den x ▸ path_value h _ _ _ (ZMod.val_lt _) he⟩

private def back (a : ℤ) := (a^19 % 44).toNat

private def good (a : ℤ) := decide (back a < 44 ∧ a * back a ≡ 1 [ZMOD 44])

omit h in
private lemma small : ∀ r : Fin 5,
    good (11+4*2^r.val) = true ∧ good (11-4*2^r.val) = true ∧
    path 44 (back (11+4*2^r.val)) + path 44 (back (11-4*2^r.val)) = 2 * weight r := by
  decide +kernel

theorem table (r : Fin 5) :
    M (1/4+2^r.val/11) + M (1/4-2^r.val/11) =
      weight r * (M (1/8) + M (3/8)) := by
  obtain ⟨hp,hm,eq⟩ := small r
  simp only [good, decide_eq_true_eq] at hp hm
  have p := path_value h _ _ _ hp.1 hp.2
  have m := path_value h _ _ _ hm.1 hm.2
  push_cast at p m
  rw [show (1/4+2^r.val/11:ℚ) = (11+4*2^r.val)/44 by ring,
    show (1/4-2^r.val/11:ℚ) = (11-4*2^r.val)/44 by ring,
    p, m, ← add_mul, ← Int.cast_add, eq, three_eighth h]
  push_cast
  ring

end Symbols
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Table
