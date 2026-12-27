module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Air

/-! # Eligibility: splitting over Qp power-scalars

This is extra structure for the potential-crystalline step of the
devissage argument, relevant because of purity and the dimension
specific to our application. In particular it is *not* a hypothesis
on the final LocalEps theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}

variable (V : CRep ℚ_[p] (Gp p)) [Module.Finite ℚ_[p] V]

/-- A stable factor in potential crystalline periods on which a power
of linear Frobenius is a Qp scalar. -/
structure Leaf (m : ℕ) where
  D : Submodule (Snow p) (Air p V)
  gal_mem (g : Gp p) : Set.MapsTo (Air.gal p V g) D D
  phi_mem : Set.MapsTo (Air.phi p V) D D
  wind_mem : Set.MapsTo (Air.weil p V (WeilP.frob p)) D D
  a : ℚ_[p]
  ne : a ≠ 0
  scalar (x : Air p V) (hx : x ∈ D) : (Air.weil p V (WeilP.frob p) ^ m) x = a • x

structure Fan (m : ℕ) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  l : ι → Leaf V m
  decmp : DirectSum.IsInternal (fun i => (l i).D)

attribute [instance] Fan.fin Fan.dec

structure Eligible : Prop where
  full : IsPCris p V
  split : ∃ m : ℕ, 0 < m ∧ Nonempty (Fan V m)


variable {V} {m : ℕ}

def Leaf.pow (L : Leaf V m) (k : ℕ) : Leaf V (m*k) where
  D := L.D
  gal_mem := L.gal_mem
  phi_mem := L.phi_mem
  wind_mem := L.wind_mem
  a := L.a ^ k
  ne := pow_ne_zero _ L.ne
  scalar x hx := by
    rw [pow_mul]
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul, End.one_apply]
    | succ k ih =>
      rw [pow_succ', End.mul_apply, ih,
        ← IsScalarTower.algebraMap_smul (Snow p), map_smul,
        L.scalar x hx, IsScalarTower.algebraMap_smul, ← mul_smul, pow_succ]

def Fan.pow (P : Fan V m) (k : ℕ) : Fan V (m*k) where
  ι := P.ι
  l i := (P.l i).pow k
  decmp := P.decmp

lemma Eligible.eventually_fan (h : Eligible V) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Fan V n.factorial) := by
  obtain ⟨d, hd, ⟨P⟩⟩ := h.split
  filter_upwards [eventually_ge_atTop d] with n hn
  obtain ⟨k,e⟩ := Nat.dvd_factorial hd hn
  rw [e]
  exact ⟨P.pow k⟩

lemma Eligible.of_scalar
    (hfull : IsPCris p V)
    (hm : 0 < m) (a : ℚ_[p]) (ha : a ≠ 0)
    (h : ∀ x : Air p V, (Air.weil p V (WeilP.frob p) ^ m) x = a • x) :
    Eligible V := by
  let L : Leaf V m := {
    D := ⊤
    gal_mem := fun _ _ _ => trivial
    phi_mem := fun _ _ => trivial
    wind_mem := fun _ _ => trivial
    a := a
    ne := ha
    scalar := fun x _ => h x
  }
  refine ⟨hfull, m, hm, ⟨{ ι := Unit, l := fun _ => L, decmp := ?_ }⟩⟩
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact iSupIndep_subsingleton _
  · rw [iSup_const]

/-- Restriction of the potential-crystalline Weil character. -/
def smoke (V : CRep ℚ_[p] (Gp p)) [Module.Finite ℚ_[p] V]
    (τ : localInertia ℚ_[p]) : Snow p :=
  LinearMap.trace _ _ (Air.weil p V (WeilP.inertia p τ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
