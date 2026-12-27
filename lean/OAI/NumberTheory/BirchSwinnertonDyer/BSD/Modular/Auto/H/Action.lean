module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.LocalMatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Results

/-!
# The Galois action on symbols

Via the Kummer dictionary; see Geo.Absolute.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H

variable {p : Nat.Primes} {t : Packet p}

noncomputable def gal (t : Packet p) : Gℚ →* Module.End ℤ_[p] (H t) := by
  exact Geo.Absolute.action t

noncomputable instance : DistribMulAction Gℚ (H t) where
  smul g x := gal t g x
  one_smul x := by change gal t 1 x = _; rw [map_one]; rfl
  mul_smul g h x := by change gal t (g*h) x = _; rw [map_mul]; rfl
  smul_zero g := map_zero (gal t g)
  smul_add g := map_add (gal t g)

theorem gal_apply (g : Gℚ) (x : H t) : gal t g x = g • x := rfl

theorem gal_lc (x : H t) : IsLocallyConstant (fun g : Gℚ => g • x) := by
  exact Geo.Absolute.lc x

theorem gal_translate (g : Gℚ) (h : G) (x : H t) : g • h • x = h • g • x := by
  exact Geo.Absolute.translate g h x

instance : SMulCommClass Gℚ G (H t) := ⟨gal_translate⟩

instance : SMulCommClass Gℚ ℤ_[p] (H t) := ⟨fun g r x => map_smul (gal t g) r x⟩

instance : SMulCommClass G Gℚ (H t) := .symm ..

instance : SMulCommClass ℤ_[p] Gℚ (H t) := .symm ..


/-- Eichler–Shimura relation at a good prime. -/
theorem es {q : Nat.Primes} (h : q ≠ p) {x : H t} (hx : FixedAt q ⊤ x) :
    Frob q • x + q.val • (Frob q)⁻¹ • x = hecke q x := by
  exact Geo.Absolute.es Geo.Stage.good h hx

/-- Unramifiedness at a good prime. -/
theorem unram {q : Nat.Primes} (h : q ≠ p) {x : H t} (hx : FixedAt q ⊤ x)
    {i : Gq q} (hi : i ∈ Iq q) : loc q i • x = x := by
  exact Geo.Absolute.unram Geo.Stage.good h hx hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H
