module
public import OAI.NumberTheory.BSD.C03.Place.Defs
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.BSD

@[ext]
structure PlaceEnv (A : AC) [A.Tensor] (pr : Set Nat.Primes) where
  place : pr → A.Place
  wt_one (p : pr) : (place p).n = 1
  coprime {p q} (h : p ≠ q) : (place p).coprime (place q)
  cofinite : pr ∈ Filter.cofinite

namespace PlaceEnv

attribute [simp] wt_one

variable {A : AC} [A.Tensor] {pr pr' : Set Nat.Primes} (V : PlaceEnv A pr)

@[implicit_reducible] def restrict (h : pr' ⊆ pr) (h' : pr' ∈ Filter.cofinite) :
    PlaceEnv A pr' where
  place p := V.place (Set.inclusion h p)
  wt_one _ := V.wt_one _
  coprime hpq := V.coprime ((Set.inclusion_injective h).ne hpq)
  cofinite := h'

include V

theorem infinite : pr.Infinite :=
  frequently_cofinite_mem_iff_infinite.mp (Eventually.frequently V.cofinite)

theorem exists_prime : Nonempty pr := V.infinite.nonempty.to_subtype

theorem exists_ne (p : pr) : ∃ q, q ≠ p :=
  letI := V.infinite.to_subtype
  _root_.exists_ne p

end PlaceEnv
end OAI.NumberTheory.BSD
