module

public import OAI.NumberTheory.Langlands.AG.Lyn
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Killed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Invertible

/-!
# Marker cycle ribbon (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Function

/-- Uniformly torsion at a single prime. -/
def Ribbon.Torsion {S : Site} {X : Spc} (A : Sh S X) (ℓ : ℕ) : Prop :=
  ∃ n : ℕ, A.Killed (ℓ^n)

/-- Marker term for exact cone. An exact functor carrying, on prime-power
torsion, a natural map to degree-two cocycles (actual cochains), compatible
with pullback under any automorphism over the base. -/
structure Ribbon (ℓ : ℕ) {U P X : Spc} (j : U ⟶ X) (f : P ⟶ X) where
  V : Sh etale X → Ab
  map {A B : Sh etale X} : A.Hom B →+ (V A →+ V B)
  map_id (A : Sh etale X) : map A.id = AddMonoidHom.id _
  map_comp {A B C : Sh etale X} (g : B.Hom C) (h : A.Hom B) :
    map (g.comp h) = (map g).comp (map h)
  map_exact {A B C : Sh etale X} {a : A.Hom B} {b : B.Hom C} :
    Sh.Exact a b → Function.Exact (map a) (map b)
  map_surj {A B : Sh etale X} {a : A.Hom B} : a.Surjective → Surjective (map a)
  map_inj {A B : Sh etale X} {a : A.Hom B} : a.Injective → Injective (map a)
  finite {A : Sh etale X} : (∀ p, Finite (A.pt p)) → Finite (V A)
  cycle (A : Sh etale X) : Ribbon.Torsion A ℓ → (V A →+ (A.pull f).R.cycles 2)
  op {g : P ⟶ P} (hg : g ≫ f = f) (A : Sh etale X) : Ribbon.Torsion A ℓ → (V A →+ V A)
  cycle_nat {A B : Sh etale X} (a : A.Hom B) (hA hB x) :
    cycle B hB (map a x) = (a.pull f).R.cycles 2 (cycle A hA x)
  op_nat {g : P ⟶ P} (hg : g ≫ f = f) {A B : Sh etale X} (a : A.Hom B) (hA hB x) :
    op hg B hB (map a x) = map a (op hg A hA x)
  cycle_op {g : P ⟶ P} (hg : g ≫ f = f) (A hA x) :
    cycle A hA (op hg A hA x) =
      ((A.move hg).R.comp ((A.pull f).pullR g)).cycles 2 (cycle A hA x)
  onto (A : Sh etale X) (hA) (lisse : (A.pull j).FinLisse) :
    Surjective (((A.pull f).R.π 2).comp (cycle A hA))

class RibbonTheorem : Prop where
  get {ℓ : ℕ} [Fact ℓ.Prime]
    {k Ω : Type} [Field k] [Finite k] [Field Ω] [IsAlgClosed Ω]
    (inv : InvertibleOn (spec k) ℓ)
    {U : Spc} {j : U ⟶ Lyn (spec k)} (hj : OpenImm j) (hu : Nonempty U.Pt)
    {P : Spc} {f : P ⟶ _} {π : P ⟶ spec Ω} {u : spec Ω ⟶ spec k}
    (sq : IsPullback f π (Lyn.π _) u) :
    Nonempty (Ribbon ℓ j f)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
