module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant

/-!
# Finite extraction of the paired complex from short stars

These are additional ties:

* Lanes systematically extracted as summands from short stars.
* Finite formulas for a chain-level comparison (universal in realizations).
* For the matrices of the paired complex: they really are formed out of
  restrictions in the short star system (together with constant matrices),
  with positive total time in each term of a perturbation. Together with
  the kinetic condition, this ties every term to exponential weightings.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSDSpec.Ports
open Laurent


variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ} {D : Dock B}

/-- The time change (old root minus new root) has a lower bound
on times with positive width of the relevant spoke. -/
def Advance (x y : Test) (d : ℝ) : Prop :=
  if x.root = y.root then d ≤ 0
  else ∀ t, 0 < y.wind x.root t → d ≤ t

/-- A finite sum of composites of star restrictions and constant
matrices. Each term has total time bounded below by the given amount,
by adding a lower bound for each restriction. -/
inductive Written (Y : Test ⥤ D.Obj) : ℝ → ∀ {X Z : D.Obj}, (X ⟶ Z) → Prop
  | zero (d) (X Z) : Written Y d (0 : X ⟶ Z)
  | add {d X Z} {f g : X ⟶ Z} : Written Y d f → Written Y d g → Written Y d (f + g)
  | static {X Z} {f : X ⟶ Z} : D.Constant f → Written Y 0 f
  | restrict {x y d} (i : x ⟶ y) : Advance x y d → Written Y d (Y.map i)
  | comp {d e X Z T} {f : X ⟶ Z} {g : Z ⟶ T} :
      Written Y d f → Written Y e g → Written Y (d + e) (f ≫ g)
  | mono {d e X Z} {f : X ⟶ Z} : Written Y d f → e ≤ d → Written Y e f

namespace Plant

variable {M : Menu} {S : Finset Nat.Primes} (A : Plant M S D)

/-- A finite list of tests on the first n vertices. -/
structure Strip (n : ℤ) where
  I : Type
  [finite : Fintype I]
  test : I → Test
  face (i) : (test i).face = Finset.range n.toNat

attribute [instance] Strip.finite

/-- Splitting out the n-th lane. -/
structure Pull (n : ℤ) extends Strip n where
  pick (X) (i) : (A.system.obj X).obj (test i) ⟶ (A.ambient X).R n
  send (X) (i) : (A.ambient X).R n ⟶ (A.system.obj X).obj (test i)
  constant (X i) : D.Constant (pick X i) ∧ D.Constant (send X i)
  split (X) : ∑ i, send X i ≫ pick X i = 𝟙 _
  natural (X Y f i) :
    pick X i ≫ A.lane X Y f n = (A.star X Y f).app _ ≫ pick Y i ∧
    send X i ≫ (A.star X Y f).app _ = A.lane X Y f n ≫ send Y i

/-- Rule for mapping into the paired complex in degree n+1. -/
structure Read (n : ℤ) extends Strip (n+1) where
  echo (X) (i) : (A.system.obj X).obj (test i) ⟶ (A.ambient X).R n
  head (X) (i) : (A.system.obj X).obj (test i) ⟶ (A.ambient X).R (n+1)
  words (X i) :
    Written (A.system.obj X) (-1) (echo X i) ∧ Written (A.system.obj X) (-1) (head X i)
  natural (X Y f i) :
    echo X i ≫ A.lane X Y f n = (A.star X Y f).app _ ≫ echo Y i ∧
    head X i ≫ A.lane X Y f (n+1) = (A.star X Y f).app _ ≫ head Y i

/-- Finite extraction from stars. -/
structure Extraction : Prop where
  pulls (n) : Nonempty (A.Pull n)
  perturbations (X n) :
    let Y := A.system.obj X
    let Q := A.ambient X
    Written Y 5 (Q.a n) ∧ Written Y 5 (Q.b n) ∧ Written Y 5 (Q.c n) ∧
      Written Y 5 (Q.p n - 𝟙 _)
  comparison : ∃ r : ∀ n, A.Read n,
    ∀ X (C : Type 1) [LargeCategory C] [Abelian C] [HasLimits C]
      (H : D.Obj ⥤ C) [H.Additive],
      ∃ (c : Cube (A.system.obj X) H) (q : (A.ambient X).Reading H)
        (p : c.chain ⟶ q.chain),
        QuasiIso p ∧ ∀ n,
          p.f (n+1) ≫ (q.chart n).hom =
            ∑ i, c.π (n+1) _ ≫ c.proj ((r n).test i) ((r n).face i).ge ≫
              biprod.lift (H.map ((r n).echo X i)) (H.map ((r n).head X i))

end Plant

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
