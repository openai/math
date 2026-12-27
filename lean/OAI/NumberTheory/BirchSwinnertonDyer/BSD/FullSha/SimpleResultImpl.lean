module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Closing.Obstruction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cofinal

/-!
# Combining seed and obstruction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open Filter

open P2 H

theorem simple_result_impl (X : Surface) :
    ∀ᶠ ℓ : Nat.Primes in cofinite, ∃ n : ℕ, ¬ ∃ x : X.A.Sha, addOrderOf x = ℓ.val ^ n := by
  -- Choose arithmetic universe, tape, deck, matrix world as generally
  -- provided with the construction for 02; line pencil suffices.
  obtain ⟨A,_,provider,_,T,_,_,_,_⟩ :=
    tape_reference default (fun _ : Unit => Pencil.line)
      (fun _ => Pencil.line_isGeom.fit) (fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨deck⟩ := provider.deck
  obtain ⟨S₀,h⟩ := Closing.obstruction T deck provider.world X
  obtain ⟨S,hS,ha,h'⟩ := Seed.exists_raw X S₀
  have co : ∀ᶠ ℓ in cofinite, ℓ ∉ S := by
    change (S : Set Nat.Primes)ᶜ ∈ cofinite
    simpa only [mem_cofinite, compl_compl] using S.finite_toSet
  filter_upwards [co] with ℓ hℓ
  obtain ⟨C,E,feasible⟩ := h' ℓ hℓ
  obtain ⟨k,blocked⟩ := (h S hS ha ℓ hℓ C E).exists
  obtain ⟨s,neg,pos,p,hp,lo,hi⟩ :=
    (blocked.and ((feasible k).and (k.eventually_prime (insert ℓ S)))).exists
  rw [Finset.mem_insert, not_or] at hp
  have par : Seed.Params X S s p ℓ :=
    ⟨ha, hp.2, hℓ, hp.1, lo, by linarith [s.one_lt_P]⟩
  refine ⟨s.pow 102, fun hit => ?_⟩
  obtain ⟨seed⟩ := pos p par hit
  exact (neg p par).false seed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
