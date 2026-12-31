module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Rig
import OAI.NumberTheory.Langlands.Cyc.CycloBase

/-!
# Rigged contact along lags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Tori FieldSetup Scope

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {p : Nat.Primes} {l : g.setup.Scope p} {J I : Type}

namespace Dawnfold

lemma contact (r : l.Rigging J I) (M : g.setup.Maple J) (i : I) (side : Bool)
    (n : J → ℤ) (k : g.d.Leg → ℤ)
    (hk : ∀ a, k a = r.k i a + ((M.packet a).map n).getD 0) :
    r.Contact M i side (fun j => Cyc.base p (n j)) (g.tags p k) := by
  intro a

  change Associated
    ((Witt.frob ^ k a) (Coil.beta p).α)
    ((Witt.frob ^ r.k i a)
      (((M.packet a).map fun j => Cyc.B (Cyc.base p (n j))).getD (Coil.beta p).α))
  rw [hk]
  cases M.packet a with
  | none =>
    simp only [Option.map_none, Option.getD_none, add_zero]
    exact Associated.refl _
  | some j =>
    simp only [Option.map_some, Option.getD_some]
    rw [zpow_add]
    exact (Cyc.B_base_assoc p (n j)).symm.map (Witt.frob ^ r.k i a)

end Dawnfold

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N}

lemma Excursion.contact (e : Excursion g K s I) (l : g.setup.Scope e.d.p) (x)
    (i : I) (side) (k : s.Packet → ℤ) :
    (e.rig l x).Contact (g.stageMaple s) i side (fun j => Cyc.base e.d.p (k j - e.n j))
      (g.tags e.d.p (g.d.highFold (k ∘ s.pack)).turn) := by
  apply Dawnfold.contact
  rintro (a|a)
  · change (0 : ℤ) = 0 + 0
    rw [add_zero]
  · change k (s.pack a) = e.n (s.pack a) + (k (s.pack a) - e.n (s.pack a))
    rw [add_sub_cancel]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
