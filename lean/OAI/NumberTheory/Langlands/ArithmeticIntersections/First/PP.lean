module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ordinary
public import OAI.NumberTheory.Langlands.EN.Em.EmitterDefs

/-!
# PP-exactness specification for the ordinary digit model

In addition to the metric laws incl. products and isos. In other words:
the exact functor stated in the language of positive primitive calculus.
A graph between subquotients is simply a predicate on the product;
PP uses direct products, integral label automorphisms (e.g. shears),
lattice operations and coordinate projection. This language includes the
tests for functionality and totality, composition, image, inverse image,
etc. Monotonicity would not by itself suffice: we require sums,
intersections and projections computed **in the ambient predicate space**.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Digit EN

variable {o : OrdFrame} {p : Nat.Primes} {G : Geo o.kit}
  (M : Meters.OrdinaryModel o p G)

structure ShowsLattice (D : o.replica) : Prop where
  predicate {U} : (o.digit p D).valid U →
    ∃ z : Em G D.obj, z.state = M.read D U
  bounds {U} : (o.digit p D).valid U →
    ∀ a b, (Caps D.obj (M.read D U) a b ↔ a ≤ b ∧ (o.digit p D).Window a b U)
  compare {U V} : (o.digit p D).valid U → (o.digit p D).valid V →
    (Emits D.obj (M.read D U) (M.read D V) ↔ (o.digit p D).gap U V = 0)
  join {U V} : (o.digit p D).valid U → (o.digit p D).valid V → ∀ z : Em G D.obj,
    (Emits D.obj (M.read D (U ⊔ V)) z.state ↔
      Emits D.obj (M.read D U) z.state ∧ Emits D.obj (M.read D V) z.state)
  meet {U V} : (o.digit p D).valid U → (o.digit p D).valid V → ∀ z : Em G D.obj,
    (Emits D.obj z.state (M.read D (U ⊓ V)) ↔
      Emits D.obj z.state (M.read D U) ∧ Emits D.obj z.state (M.read D V))
  rounded {U} : (o.digit p D).valid U → ∀ t,
    M.read D (o.digitScale.rounded t U) = warm (M.read D U) t

structure ShowsGrades (D E : o.replica) : Prop where
  left {U} : (o.digit p (D.prod E)).valid U → ∀ z : Em G D.obj,
    (Emits D.obj z.state (M.read D (fun n => left (U n))) ↔
      Emit (D.obj.prod E.obj) (ALab.Hom.pair (.id D.obj) 0).toMap z.state (M.read (D.prod E) U))
  right {U} : (o.digit p (D.prod E)).valid U → ∀ z : Em G E.obj,
    (Emits E.obj (M.read E (fun n => right (U n))) z.state ↔
      Emit E.obj (ALab.Hom.snd D.obj E.obj).toMap (M.read (D.prod E) U) z.state)

structure ShowsPP : Prop where
  lattice (D : o.replica) [∀ i, PPower p (D.seq i)] : ShowsLattice M D
  grades (D E : o.replica) [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] :
    ShowsGrades M D E

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
