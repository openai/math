module

public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.Jordan.NullityOp
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.Jordan.Map

/-!
# Nullity transport for representation isomorphisms and scalar extension
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open Jordan

variable {k l : Type} [Field k] [Field l] {G : Type*} [Group G]
  {X Y : FRep k G}

lemma Iso.nullity (h : X.Iso Y) (g : G) (x : k) (b : ℕ) :
    nullity (X.ρ g) x b = nullity (Y.ρ g) x b := by
  obtain ⟨f⟩ := h
  exact nullity_congr f.toLinearEquiv (f.isIntertwining _ _ g) x b

lemma nullity_pi {I : Type} [Fintype I] (Z : I → FRep k G) (g : G) (x : k) (b : ℕ) :
    nullity ((pi Z).ρ g) x b = ∑ i, nullity ((Z i).ρ g) x b :=
  nullity_piMap (fun i => (Z i).ρ g) x b

lemma nullity_map (X : FRep k G) (σ : k →+* l) (g : G) (x : k) (b : ℕ) :
    nullity ((X.map σ).ρ g) (σ x) b = nullity (X.ρ g) x b :=
  nullity_of_isBC (X.isBC_toMap σ) (X.ρ_toMap σ g) x b

lemma sameJordan_of_model {ι : AlgClosure ℚ →+* k} {ι' : AlgClosure ℚ →+* l}
    {Z : FRep l G} {M : FRep (AlgClosure ℚ) G}
    (hx : (M.map ι).Iso X) (hz : (M.map ι').Iso Z) (g : G) :
    SameJordan ι ι' (X.ρ g) (Z.ρ g) where
  roots := ⟨M.roots g, (M.roots_map ι g).symm.trans (congrFun hx.roots g),
    (M.roots_map ι' g).symm.trans (congrFun hz.roots g)⟩
  nullity x b := by rw [← hx.nullity, ← hz.nullity, nullity_map, nullity_map]

end OAI.NumberTheory.Langlands.FRep
