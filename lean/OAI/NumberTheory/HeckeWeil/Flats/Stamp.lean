module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Grid
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Clock
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Invoice
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Counter
public import OAI.NumberTheory.HeckeWeil.T.Exact.Laws

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Schanuel TensorPrice
open scoped Classical

theorem Engine.sound (E : Engine) {B : ℕ} (hb : E.toJob.fuel ^ 100 ≤ B)
    (hr : E.T.reserve ≤ E.M.minimum E.r + (E.M.ε : ℝ) * E.r.mass + B) :
    Sound E.M E.r E.N E.L E.H B E.form := by
  have cheap : E.X * E.Y ^ 40 ≤ hardware E.w E.b B :=
    E.cost_hw.trans (by unfold hardware; gcongr)
  exact {
    total := E.total
    balance := E.balance
    locality := fun s k _ => E.digit_local s k
    widths := fun _ hk => hk.2.1
    mark := fun _ hk => hk.2.2.1
    price := fun k hk z hz => hk.2.2.2.trans (by
      rw [add_right_comm (z + _)]
      exact add_le_add (hr.trans (add_le_add (add_le_add (E.M.minimum_le hz) le_rfl)
        le_rfl)) le_rfl)
    test := E.valid_wire.le cheap
    gate := fun s => (E.sign_wire s).le cheap
  }

instance : API where
  stamps M := by
    let := Laws.hwAssembled
    obtain ⟨N, pos, h⟩ := all_ships M
    refine ⟨N, pos, ?_⟩
    intro D _ L H hL _
    obtain ⟨s, g⟩ := h D L H hL
    let J : Job := ⟨M, D, N, pos, L, H, s⟩
    let B := max s (J.fuel ^ 100)
    have bs : s ≤ B := le_max_left ..
    refine ⟨B, by oom [Job.fuel_large], ?_⟩
    intro r w b wide big
    obtain ⟨T, runs, e⟩ := g r
    let E : Engine := ⟨J, r, w, b, wide, (Nat.mul_le_mul_right _ bs).trans big, T, runs⟩
    exact ⟨E.form, E.sound (le_max_right ..)
      (e.trans (add_le_add le_rfl (Nat.cast_le.mpr bs)))⟩

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
