module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gibraltar

/-!
# Relative inflation-restriction
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open Function

variable {F K L : Type} [Field F] [Field K] [Field L]
    (G : GS F) [G.LocallyFiniteType] (D : Slice)
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [CharZero L]

local notation "ι" => algebraMap K L
local notation "n" => Module.finrank K L

section
variable {a : F →+* K} {b : F →+* L} (h : (algebraMap K L).comp a = b)

private lemma pass {p : Nat.Primes} (hD : D ≤ .pri p) (hn : NoP (G.pt b) p) :
    Injective (G.feed D ι h) ∧
    ∀ x, (∃ y, G.feed D ι h y = x) ↔
      ∀ g : Gal(L/K), G.feed D g.toAlgHom.toRingHom (show _ = b from by
        subst b; exact RingHom.ext fun _ => g.commutes _) x = x := by
  subst b
  obtain ⟨inj,ran⟩ := (G.bc a).bcSlice_pass D (L := L) hD hn
  refine ⟨inj,fun x => (ran x).trans (forall_congr' fun g => ?_)⟩
  rw [deck, G.feed_bc]
  rfl

private lemma tight (hs : Surjective (G.map ι h)) (hn : ∀ x : G.pt b, n • x = 0 → x = 0) :
    Injective (G.feed D ι h) := by
  subst b
  exact (G.bc a).bcSlice_stable D (L := L) hs hn

end

variable [Algebra F K] [Algebra F L] [IsScalarTower F K L]

local notation "i" => IsScalarTower.toAlgHom F K L

public lemma deck_pass {p : Nat.Primes} (hD : D ≤ .pri p) (hn : NoP (G.pts L) p) :
    Injective (G.deck D i) ∧
    ∀ x, (∃ y, G.deck D i y = x) ↔
      ∀ g : Gal(L/K), G.deck D (g.restrictScalars F).toAlgHom x = x :=
  pass G D ((IsScalarTower.algebraMap_eq F K L).symm) hD hn

public lemma deck_stable (hs : Surjective (G.extend K L))
    (hn : ∀ x : G.pts L, n • x = 0 → x = 0) :
    Injective (G.deck D i) :=
  tight G D ((IsScalarTower.algebraMap_eq F K L).symm) hs hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
