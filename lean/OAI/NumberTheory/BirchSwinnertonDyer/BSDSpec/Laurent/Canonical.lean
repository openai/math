module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Merlin

/-!
# Rigidity of the specification of scalar sections

* For fixed wiring rig and world, two chronicles satisfying
  the rules have a unique comparing iso. This includes *all*
  operations on their specified domains (so e.g. `act` restricted
  to labels).
* For represented spells, this induces a unique iso respecting
  the representation. And this iso intertwines all spell
  operations (again on their specified domains).

Thus, in particular, given any two Merlins, their spells are
isomorphic with all operations on their specified domains.
Here canonicity is **relative** to the representations; we don't
claim rigidity of spells on their own.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent

open CategoryTheory SAC
set_option autoImplicit false

namespace Chronicle

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}
    {R : Rig P w I} {W : World S}
    (A B : Chronicle R W)

abbrev Maps :=
  ∀ m d a U, A.V m d a U ⟶ B.V m d a U

variable {A B}

structure Compares (f : Maps A B) : Prop where
  iso (m d a U) : IsIso (f m d a U)
  move {m n d e a b} (g : m ≤ n) (h : d ≤ e) (l : a ≤ b) (U) :
    f m d a U ≫ B.move g h l U = A.move g h l U ≫ f n e b U
  map (m d a U V g) :
    f m d a U ≫ B.map m d a U V g = A.map m d a U V g ≫ f m d a V
  act (m d a U V g) : m.Label a.val.face g →
    f m d a.val U ≫ B.act m d a U V g = A.act m d a U V g ≫ f m d a.val V
  tap (m d a U) : A.tap m d a U ≫ f m d a U = B.tap m d a U
  depth (v d a U k) : pre (f (.laur v) d a U) (B.depth v d a U k) = A.depth v d a U k

end Chronicle

namespace Spell

variable {P : Plaza} {I : Finset ℝ} {S : Finset Nat.Primes}
    {W : World S} {T : Ab ⥤ P.Δ}
    (H K : Spell P W I T)

abbrev Maps :=
  ∀ m a U, H.V m a U ⟶ K.V m a U

variable {H K}

structure Compares (f : Maps H K) : Prop where
  iso (m a U) : IsIso (f m a U)
  move {m n} {a : Windmill m I} {b : Windmill n I}
      (g : m ≤ n) (l : a.val ≤ b.val) (U) :
    f m a U ≫ K.move g l U = H.move g l U ≫ f n b U
  act (m a U V g) : m.Label a.val.face g →
    f m a U ≫ K.act m a U V g = H.act m a U V g ≫ f m a V
  tap (m a U) : H.tap m a U ≫ f m a U = K.tap m a U

end Spell

namespace Chronicle

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}
    {R : Rig P w I} {W : World S}
    {A B : Chronicle R W}
    {d : Chart w I} {H K : Spell P W I (R.W d)}

def Induces (f : Maps A B) (h : A.Represents d H) (k : B.Represents d K)
    (g : Spell.Maps H K) : Prop :=
  ∀ m a U, (h.span m a U).induces (k.span m a U)
    (P.inside.map (f m d a.val U)) (g m a U)

end Chronicle

open Chronicle

/-- Rigidity assertion for Merlin. -/
def Canonical : Prop :=
  ∀ {P w I S} {R : Rig P w I} {W : World S}
    (A B : Chronicle R W), A.Rules → B.Rules →
    (∃! f : Maps A B, Compares f) ∧
    ∀ f : Maps A B, Compares f →
      ∀ d H K, ∀ (h : A.Represents d H) (k : B.Represents d K),
        (∃! g, Induces f h k g) ∧
        (∀ g, Induces f h k g → Spell.Compares g)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent
