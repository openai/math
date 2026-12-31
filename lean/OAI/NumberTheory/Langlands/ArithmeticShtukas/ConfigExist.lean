module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology
import OAI.NumberTheory.Langlands.LFieldNormal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsExist

/-! We can pick fixed parameters simultaneously. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {F : Type} [Field F] [NumberField F]

private theorem disc_ok (p : ℕ) (h : (NumberField.discr F).natAbs < p) :
    ¬ (p : ℤ) ∣ NumberField.discr F := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact fun h' => h.not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero _)) h')

private theorem exclusions (E : GField) (b : ℕ) (hb : 0 < b) :
    ∃ S₀ : Finset Nat.Primes, ∀ p ∉ S₀, PrimeOK F E b p := by
  let m := 5 + b + (NumberField.discr F).natAbs + (NumberField.discr E).natAbs
  refine ⟨(Finset.Iic m).subtype Nat.Prime, fun p hp => ?_⟩
  have h : m < p.val := Nat.lt_of_not_ge fun hp' =>
    hp (Finset.mem_subtype.mpr (Finset.mem_Iic.mpr hp'))
  exact ⟨by omega, fun h' => by have := Nat.le_of_dvd hb h'; omega,
    disc_ok _ (by omega), disc_ok _ (by omega)⟩

/-- Parameters exist with any prescribed splitter. -/
theorem exists_config_of_split (ι : ClosureHom ℚ F)
    (E : GField) (h : LField.of ι ≤ E.toLField)
    (n b : ℕ) (hn : 2 ≤ n) (hb : 0 < b) :
    ∃ d : Config.Data ι n b, d.E = E := by
  obtain ⟨S₀, hS⟩ := exclusions (F := F) E b hb
  have : NeZero n := ⟨by omega⟩
  obtain ⟨L₀, hL⟩ := listsExist n (F →ₐ[ℚ] E)
  have he : Even (L₀ + L₀) := ⟨_, rfl⟩
  obtain ⟨d, rfl'⟩ := hL (L₀ + L₀) (by omega) (he.mul_left n)
  obtain ⟨t, hshort, hrat⟩ := d.exists_short d.clock
  exact ⟨⟨hn, hb, E, LField.map h, LField.map_comp h, d, by rw [rfl']; exact he, S₀, hS _, t,
    hshort, hrat⟩, rfl⟩

theorem configsExist : ConfigsExist := by
  intro F _ _ ι n b hn hb
  obtain ⟨d, _⟩ :=
    exists_config_of_split ι _ (LField.le_normal _) n b hn hb
  exact ⟨d⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas
