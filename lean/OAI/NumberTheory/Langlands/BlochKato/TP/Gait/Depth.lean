module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.APIDay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Time

/-!
# Accessing deep pages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio Filter

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

lemma isDeep.of_le {k m : ℕ → ℕ} (h : isDeep k) (le : k ≤ᶠ[uf.f] m) : isDeep m :=
  (Eventually.and h le).mono fun _ hh =>
    hh.1.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (dy_mono hh.2)) 10)

lemma exists_deep : ∃ k, swift k ∧ isDeep k := by
  obtain ⟨k, hk, big⟩ := exists_swift_ge 60
  refine ⟨k, hk, ?_⟩
  filter_upwards [big, uf_le (eventually_ge_atTop 2)] with n bn hn
  have le : reachN n ≤ n^60 := by
    rw [reachN, show 60 = 2*30 by decide, pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have lt := le.trans (bn.trans (le_self_pow₀ (dy_pos _) (by decide : (10:ℕ) ≠ 0)))
  rw [days]
  exact_mod_cast lt

variable {K : Type} [Group K] [TopologicalSpace K]

lemma Label.Valid.exists_drive_deep {l : Label K} (h : l.Valid) :
    ∃ k, Drive (fun _ => l) k ∧ isDeep k ∧ isDeep (following (fun _ => l) k) := by
  obtain ⟨m, hm, deep⟩ := exists_deep
  have s : swift (fun n => m n + 1) := by
    obtain ⟨d,b⟩ := swift_iff.mp hm
    refine swift_iff.mpr ⟨d+1, ?_⟩
    filter_upwards [b, uf_le (eventually_ge_atTop 2)] with n b g
    rw [dy, pow_succ, pow_succ]
    exact Nat.mul_le_mul b g
  obtain ⟨k,hk,a⟩ := h.exists_drive_ge s
  refine ⟨k,hk,deep.of_le (a.mono fun _ b => le_of_lt b), deep.of_le (a.mono ?_)⟩
  intro n (b : m n + 1 ≤ k n)
  show m n ≤ k n + l.lag - 1
  omega

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
