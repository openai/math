module

public import OAI.NumberTheory.Langlands.Spigot
public import OAI.NumberTheory.Langlands.Stored.Active

/-!
# Spinning multipliers in storage

An active arrow spins (in a specified region) when it comes from a rotor,
closing its carrier onto the unit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N C : Ac} [Tensor N] {F : AF N C} {Y : N} {S : Store}

/-- Close the carrier of a passive multiplier. -/
def Spigot.close (v : Spigot Y) (A : Active F)
    (e : IsoA (F (tUnit N)) (F v.carrier)) : Mor (F (tUnit N)) (F Y) :=
  e.hom ≫ₐ F.map v.val ≫ₐ A.wl Y e.inv ≫ₐ F.map (tRUnit Y).hom

namespace Stored

variable {A : Active F} (D : Stored S A) (r : N → ℝ) (t : S.Region)

/-- Spinning column on the specified region. -/
def Spins (y : Mor (F (tUnit N)) (F Y)) : Prop :=
  ∃ v : Spigot Y, ∃ e, v.Rotor r ∧ y = v.close A e ∧ D.Supports t e.hom

theorem supports_close (v : Spigot Y) {e : IsoA (F (tUnit N)) (F v.carrier)}
    (he : D.Supports t e.hom) : D.Supports t (v.close A e) :=
  he.seq ((D.supports_passive ..).seq ((he.inv.wl Y).seq (D.supports_passive ..)))

variable {D r t} {y : Mor (F (tUnit N)) (F Y)}

theorem Spins.supports (h : D.Spins r t y) : D.Supports t y := by
  obtain ⟨v, e, _, rfl, he⟩ := h
  exact D.supports_close _ _ he

theorem Spins.mono (h : D.Spins r t y) {t' : S.Region} (ht : t ≤ t') : D.Spins r t' y := by
  obtain ⟨v, e, hr, rfl, he⟩ := h
  exact ⟨v, e, hr, rfl, he.mono ht⟩

theorem Spins.move (h : D.Spins r t y) (m : S.Move) : D.Spins r (S.act m t) (D.move m y) := by
  obtain ⟨v, e, hr, rfl, he⟩ := h
  refine ⟨v, D.moveIso m e, hr, ?_, he.move m⟩
  simp only [Spigot.close, moveIso_hom, moveIso_inv, move_seq, move_passive, move_wl]

variable (D)

theorem exists_spins (h : Spigot.Supply r)
    (hi : ∀ X, r X = 1 → Nonempty (IsoA (F (tUnit N)) (F X))) (hb : S.Bank t)
    (Y : N) : ∃ y : Mor (F (tUnit N)) (F Y), D.Spins r t y := by
  obtain ⟨v, hr⟩ := h Y
  obtain ⟨e, he⟩ := D.exists_iso hb (hi _ hr.rank).some
  exact ⟨_, v, e, hr, rfl, he⟩

end Stored
end OAI.NumberTheory.Langlands
