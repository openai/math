module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!

# Increasing pole filtration on DR

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
open CategoryTheory Common Hodge Module

variable (V : Primary) (p : Nat.Primes)

/-- Pole filtration. -/
abbrev flag (j : ℕ) : Submodule ℚ_[p] (V.dR p) :=
  DR.fil (base p) (V.obj.localRep p).V (-j)

/-- Covector vanishes through this grade. -/
def Silent (j : ℕ) (u : Dual ℚ_[p] (V.dR p)) : Prop :=
  ∀ v ∈ V.flag p j, u v = 0

lemma flag_zero : V.flag p 0 = V.fil p := rfl

lemma flag_mono : Monotone (V.flag p) :=
  fun _ _ le => DR.fil_anti _ _ (by omega)

lemma flag_top {j : ℕ} {a b : ℤ} (h : V.obj.DRWeights a b) (hj : b ≤ j) :
    V.flag p j = ⊤ :=
  top_unique (((MatRep.drWeights_iff ..).mp (h.localRep p)).2.1.ge.trans
    (DR.fil_anti _ _ (by omega)))

lemma flag_bot {j : ℕ} {a b : ℤ} (h : V.obj.DRWeights a b) (hj : (j : ℤ) < a) :
    V.flag p j = ⊥ :=
  bot_unique ((DR.fil_anti _ _ (by omega)).trans
    ((MatRep.drWeights_iff ..).mp (h.localRep p)).2.2.le)

lemma flag_height {j : ℕ} (h : V.height ≤ j) : V.flag p j = ⊤ :=
  V.flag_top p V.height_spec (by omega)

variable {V p} {U : Primary} {j : ℕ} {u : Dual ℚ_[p] (V.dR p)}

lemma map_mem_flag (f : U ⟶ V) {x} (hx : x ∈ U.flag p j) :
    dRMap p f x ∈ V.flag p j := DR.map_mem_fil _ _ hx

lemma Silent.comp (h : V.Silent p j u) (f : U ⟶ V) :
    U.Silent p j ((dRMap p f).dualMap u) :=
  fun _ hx => h _ (map_mem_flag f hx)

lemma Silent.down (h : V.Silent p j u) {k : ℕ} (l : k ≤ j) : V.Silent p k u :=
  fun _ hx => h _ (V.flag_mono p l hx)

lemma Silent.eq_zero (h : V.Silent p j u) (l : V.height ≤ j) : u = 0 :=
  LinearMap.ext fun x => h x ((V.flag_height p l).symm ▸ trivial)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
