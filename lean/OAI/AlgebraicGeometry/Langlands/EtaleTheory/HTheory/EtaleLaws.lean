module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Excision
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-!
# Étale inputs to diagonal duality

Conditions on `HTheory` that will suffice for Lefschetz trace and, with a
period morphism, comparison. We will instantiate them for rational ℓ-adic
cohomology over algebraically closed fields.

* `basic`: point, disjoint unions, connected H⁰, Künneth.
* `support`: Multiplication by the first Chern class of a line mapping to
  the unit factors through restriction to its vanishing locus.
* `mv`: Mayer-Vietoris for abstract blowup square, when the pull
  to exceptional is surjective from blowup and injective from center.
* `lyn`: Cohomology of P¹.
* `leray`: Fiber criterion for a power basis (Leray-Hirsch).
* `top`: Injectivity of generically finite étale pull on top cohomology,
  for proper integral schemes.

Only `support`, `pull_c` and `top` are needed outside the smooth case
(except possibly in the fiber hypothesis of `leray`).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K R : Type} [Field K] [Field R]

structure IntegralProper (X : Over (spec K)) (d : ℕ) : Prop where
  proper : Proper X.hom
  reduced : Reduced X.left
  irreducible : IrreducibleSpace X.left.Pt
  dim_eq : dim X.left = d

/-- Finite étale surjective over a nonempty open. -/
def GenericCover {X Y : Space ℤ} (f : X ⟶ Y) : Prop :=
  ∃ (U V : Space ℤ) (i : U ⟶ X) (p : U ⟶ V) (j : V ⟶ Y),
    OpenImm j ∧ Nonempty V.Pt ∧ IsPullback i p f j ∧
      FiniteMap p ∧ Etale p ∧ Function.Surjective (ptMap p)

variable (T : HTheory K R)

structure EtaleLaws : Prop where
  basic : T.Basic
  pull_c {X Y : Over (spec K)} (hX : Proper X.hom) (hY : Proper Y.hom)
    (f : X ⟶ Y) (l : Pic Y.left) :
    T.pull f 2 (T.c Y l) = T.c X (Pic.pull f.left l)
  support {X E : Over (spec K)} (hX : Proper X.hom) (hE : Proper E.hom)
    {j : E ⟶ X} {s : Stamp X.left} (defn : s.ideal.Defines j.left) :
    T.Kills j s
  mv {B E Z Y : Over (spec K)} (hB : SP B) (hE : SP E) (hZ : SP Z) (hY : SP Y)
    {π : B ⟶ Y} {i : Z ⟶ Y} {j : E ⟶ B} {p : E ⟶ Z}
    (sq : IsPullback j.left p.left π.left i.left)
    (hp : Proper π.left) (hi : ClosedImm i.left)
    (iso : IsoOver π.left (Set.range (ptMap i.left))ᶜ)
    (surj : ∀ n, Function.Surjective (T.pull j n))
    (inj : ∀ n, Function.Injective (T.pull p n)) :
    T.Descent π j p
  lyn : GAlg.PowerBasis (T.pull (toBase (proj K 2))) 2 (T.c _ (projO K 2))
  leray {X Y : Over (spec K)} (hX : SP X) (hY : SP Y)
    {f : X ⟶ Y} (hp : Proper f.left) {d : ℕ} {t : T.H X 2}
    (fiber : ∀ {W} (a : W ⟶ X) (y : basePt K ⟶ Y),
      IsPullback a.left W.hom f.left y.left →
      GAlg.PowerBasis (T.pull (toBase W)) d (T.pull a 2 t)) :
    GAlg.PowerBasis (T.pull f) d t
  top {X Y : Over (spec K)} {d : ℕ} (hX : IntegralProper X d) (hY : IntegralProper Y d)
    {f : X ⟶ Y} (hp : Proper f.left) (hf : GenericCover f.left) :
    Function.Injective (T.pull f (2*d))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
