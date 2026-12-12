import OAI.CategoryTheory.BigradedDG.Morita.BimoduleOperations
import OAI.Geometry.Skein.WeightedTangle.Substitution

/-!
An interpretation assigns objects and graded arrows to closed terms. Actions of contexts and
transport along term paths are compatible with maps of interpretations.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels}

structure Interpretation (X : Labels) where
  category {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M) : Morita.BundledCategory
  eval {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm X True s) : category s

variable {s : WeightedTangle.Site M}

namespace Interpretation
variable (C : Interpretation X)

abbrev complex (x y : ClosedTerm X True s) :=
  (C.category s).homComplex (C.eval x) (C.eval y)

abbrev homology (x y : ClosedTerm X True s) :=
  (C.category s).cohomology (C.eval x) (C.eval y)

abbrev iso (x y : ClosedTerm X True s) :=
  (C.category s).Iso (C.eval x) (C.eval y)

/-- Identity at a term. -/
abbrev one (x : ClosedTerm X True s) : C.homology x x :=
  (C.category s).one (C.eval x)

end Interpretation

structure Arrow (C : Interpretation X) (s : WeightedTangle.Site M) where
  src : ClosedTerm X True s
  tgt : ClosedTerm X True s
  val : C.homology src tgt

variable {C : Interpretation X} {x y z : ClosedTerm X True s}

/-- Bundle an arrow with its term endpoints. -/
abbrev Interpretation.arrow (C : Interpretation X) (x y : ClosedTerm X True s)
    (u : C.homology x y) :
    Arrow C s :=
  ⟨x, y, u⟩

namespace Interpretation

lemma arrow_injective (x y : ClosedTerm X True s) :
    Injective (C.arrow x y) := by intro _ _ h; cases h; rfl

abbrev idArrow (C : Interpretation X) (x : ClosedTerm X True s) : Arrow C s :=
  C.arrow x x (C.one x)

open scoped Classical in
private def eqHomOrZero (C : Interpretation X) (x y : ClosedTerm X True s) : C.homology x y :=
  if e : x = y then e ▸ C.one x else 0

lemma eqHomOrZero_diag (x : ClosedTerm X True s) : C.eqHomOrZero x x = C.one x :=
  dite_eq_left rfl

lemma eqHomOrZero_gr (x y : ClosedTerm X True s) : Morita.Homogeneous 0 (C.eqHomOrZero x y) := by
  by_cases h : x = y
  · subst y
    rw [eqHomOrZero_diag]
    exact Morita.IndexedCategory.one_degree ..
  rw [eqHomOrZero, dite_eq_right h]
  exact Morita.Homogeneous.zero

end Interpretation

namespace Arrow

abbrev grade (u : Arrow C s) (d : Degree) := Morita.Homogeneous d u.val

instance : Mul (Arrow C s) :=
  ⟨fun u v => C.arrow v.src u.tgt (u.val ⋄ C.eqHomOrZero v.tgt u.src ⋄ v.val)⟩

lemma mul_assoc' (u v w : Arrow C s) : u * v * w = u * (v * w) :=
  congrArg (C.arrow w.src u.tgt) <| by
    change (u.val ⋄ _ ⋄ _) ⋄ _ ⋄ _ = _ ⋄ _ ⋄ _ ⋄ _ ⋄ _
    rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc]
    rfl

instance : Semigroup (Arrow C s) :=
  ⟨mul_assoc'⟩

instance : SMul ℂ (Arrow C s) :=
  ⟨fun c u => C.arrow _ _ (c • u.val)⟩

lemma grade_mul {u v : Arrow C s} {d e} (h : u.grade d) (k : v.grade e) :
    (u * v).grade (d + e) :=
  zero_add e ▸ Morita.Homogeneous.mul h (Morita.Homogeneous.mul (Interpretation.eqHomOrZero_gr ..)
      k)

lemma grade_smul {u : Arrow C s} {d} (c : ℂ) (h : u.grade d) :
    (c • u).grade d :=
  Morita.Homogeneous.smul _ h

end Arrow

namespace Interpretation

lemma arrow_mul (u : C.homology y z) (v : C.homology x y) :
    C.arrow x z (u ⋄ v) = C.arrow y z u * C.arrow x y v :=
  congrArg (C.arrow x z) <| by
    change _ = u ⋄ C.eqHomOrZero y y ⋄ v
    rw [eqHomOrZero_diag]
    exact congrArg (Morita.IndexedCategory.mul _ u) (Morita.id_cohomComp _).symm

lemma idArrow_mul (u : Arrow C s) :
    C.idArrow u.tgt * u = u :=
  (arrow_mul _ _).symm.trans <| congrArg (C.arrow _ _) (Morita.id_cohomComp _)

lemma mul_idArrow (u : Arrow C s) :
    u * C.idArrow u.src = u :=
  (arrow_mul _ _).symm.trans <| congrArg (C.arrow _ _) (Morita.cohomComp_id _)

end Interpretation

structure ContextAction (C : Interpretation X) where
  act {M N : Manifold.Collars.CollaredPiece 2} {t : WeightedTangle.Site N} {s : WeightedTangle.Site M}
      (A : Context X True t s) {x y : ClosedTerm X True t} :
    Morita.CohomologyMap (C.complex x y) (C.complex (A.fill x) (A.fill y))

variable {t : WeightedTangle.Site N}

/-- Whisker, retaining terms. -/
def ContextAction.applyContext (w : ContextAction C) (A : Context X True t s) (u : Arrow C t) :
    Arrow C s :=
  C.arrow _ _ (w.act (x := u.src) (y := u.tgt) A u.val)

structure FunctorialAction (C : Interpretation X) extends ContextAction C where
  applyContext_idArrow {M N : Manifold.Collars.CollaredPiece 2} {t : WeightedTangle.Site N} {s : WeightedTangle.Site M} (A : Context X True t s) (x) :
    toContextAction.applyContext A (C.idArrow x) = C.idArrow (A.fill x)
  applyContext_mul {M N : Manifold.Collars.CollaredPiece 2} {t : WeightedTangle.Site N} {s : WeightedTangle.Site M} (A : Context X True t s)
      (u v : Arrow C t) (eq : u.src = v.tgt) :
    toContextAction.applyContext A (u * v) = toContextAction.applyContext A u * toContextAction.applyContext A v
  applyContext_id {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s) :
    toContextAction.applyContext (Context.id X s) u = u
  applyContext_pre {M N R : Manifold.Collars.CollaredPiece 2} {t : WeightedTangle.Site N} {s : WeightedTangle.Site M} {v : WeightedTangle.Site R}
      (A : Context X True t s) (B : Context X True v t) (u : Arrow C v) :
    toContextAction.applyContext (A.pre B) u = toContextAction.applyContext A (toContextAction.applyContext B u)

  swap {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
      {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M} (A : Term X True t s)
      (x y : ∀ i, ClosedTerm X True (t i)) {i j : I} (ne : i ≠ j)
      (rest : ∀ k, k ≠ i → k ≠ j → x k = y k)
      (u : Arrow C (t i)) (v : Arrow C (t j))
      (sx : u.src = x i) (sy : u.tgt = y i) (tx : v.src = x j) (ty : v.tgt = y j)
      {d e} (gu : u.grade d) (gv : v.grade e) :
    toContextAction.applyContext (A.partialSubstitution y i) u * toContextAction.applyContext (A.partialSubstitution x j) v =
      koszulSign d e • (toContextAction.applyContext (A.partialSubstitution y j) v * toContextAction.applyContext (A.partialSubstitution x i) u)

lemma FunctorialAction.act_one (W : FunctorialAction C) (A : Context X True t s) (x) :
    W.act A (C.one x) = C.one (A.fill x) :=
  C.arrow_injective _ _ (W.applyContext_idArrow A x)

lemma FunctorialAction.act_mul (W : FunctorialAction C) (A : Context X True t s)
    {x y z : ClosedTerm X True t} (u : C.homology y z) (v : C.homology x y) :
    W.act A (u ⋄ v) = W.act A u ⋄ W.act A v := by
  apply C.arrow_injective (A.fill x) (A.fill z)
  rw [Interpretation.arrow_mul]
  change W.applyContext _ (C.arrow _ _ (u ⋄ v)) = W.applyContext _ (C.arrow _ _ u) *
    W.applyContext _ (C.arrow _ _ v)
  rw [Interpretation.arrow_mul, W.applyContext_mul]
  rfl

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels}

variable {C : Interpretation X} {W : FunctorialAction C} {g : Prop}

structure TermPath (X : Labels) (g : Prop) (t : P → ∀ i, WeightedTangle.Site (L i))
    (s : P → WeightedTangle.Site M)
    (p q : P) where
  atP (r : P) : Term X g (t r) (s r)
  plot : TermPlot atP
  start : DisjointWeights (atP p).profile
  finish : DisjointWeights (atP q).profile

abbrev ClosedPath (X : Labels) (g : Prop) (s : P → WeightedTangle.Site M) :=
  TermPath X g (fun _ => noSites) s

abbrev MovingContext (X : Labels) (g : Prop) (t : P → WeightedTangle.Site N)
    (s : P → WeightedTangle.Site M) :=
  TermPath X g (fun r (_ : Unit) => t r) s

variable {t : P → ∀ i, WeightedTangle.Site (L i)} {s : P → WeightedTangle.Site M} {p q r : P}

namespace TermPath

variable (a : TermPath X g t s p q)

def lo : Term X True (t p) (s p) :=
  (a.atP p).valid a.start

def hi : Term X True (t q) (s q) :=
  (a.atP q).valid a.finish

def symm : TermPath X g t s q p :=
  ⟨_, a.plot, a.finish, a.start⟩

def atStart : TermPath X g t s p p :=
  ⟨_, a.plot, a.start, a.start⟩

def front (r : P) (h : DisjointWeights (a.atP r).profile) : TermPath X g t s p r :=
  ⟨_, a.plot, a.start, h⟩

def back (r : P) (h : DisjointWeights (a.atP r).profile) : TermPath X g t s r q :=
  ⟨_, a.plot, h, a.finish⟩

lemma ext {a b : TermPath X g t s p q} (h : a.atP = b.atP) : a = b := by
  cases a; cases b; cases h; rfl

def loosen (a : TermPath X True t s p q) : TermPath X g t s p q :=
  ⟨_, a.plot.wrap (fun i _ => (a.atP i).disjointWeights), a.start, a.finish⟩

def reg (p q) {x : ∀ i, Term X True (t i) (s i)} (h : TermPlot x) :
    TermPath X g t s p q :=
  loosen ⟨x, h, (x p).disjointWeights, (x q).disjointWeights⟩

def const {v : ∀ i, WeightedTangle.Site (L i)} {u : WeightedTangle.Site M} (p q : P)
    (x : Term X True v u) :
    TermPath X g (fun _ => v) (fun _ => u) p q :=
  reg p q (.const x)

open _root_.CategoryTheory in
def pull (j : Q ⟶ P) {l r : Q} (a : TermPath X g t s (j l) (j r)) :
    TermPath X g (fun i => t (j i)) (fun i => s (j i)) l r :=
  ⟨_, a.plot.reindex j, a.start, a.finish⟩

end TermPath

def MovingContext.fill {t : P → WeightedTangle.Site N} (m : MovingContext X g t s p q)
    (x : ClosedPath X g t p q) :
    ClosedPath X g s p q :=
  ⟨_, m.plot.fill x.plot, Context.fill_disjointWeights _ _ m.start x.start,
    Context.fill_disjointWeights _ _ m.finish x.finish⟩

open _root_.CategoryTheory in
/-- Parallel transport on arrows along tracks. -/
structure Transport (W : FunctorialAction C) (g : Prop) where
  move {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
      (x y : ClosedPath X g s p q) :
    Morita.CohomologyMap (C.complex x.lo y.lo) (C.complex x.hi y.hi)
  move_one {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
      (x : ClosedPath X g s p q) : move x x (C.one _) = C.one _
  move_mul {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
      (x y z : ClosedPath X g s p q) (u : C.homology y.lo z.lo) (v : C.homology x.lo y.lo) :
    move x z (u ⋄ v) = move y z u ⋄ move x y v
  move_act {M N : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {t : P → WeightedTangle.Site N}
      {p q : P} (m : MovingContext X g t s p q) (x y : ClosedPath X g t p q)
      (u : C.homology x.lo y.lo) :
    move (m.fill x) (m.fill y) (W.act (x := x.lo) (y := y.lo) m.lo u) = W.act (x := x.hi) (y := y.hi) m.hi (move x y u)
  move_self {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p : P}
      (x y : ClosedPath X g s p p) (u : C.homology x.lo y.lo) :
    move x y u = u
  move_split {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
      (x y : ClosedPath X g s p q) (r : P)
      (a : DisjointWeights (x.atP r).profile) (b : DisjointWeights (y.atP r).profile) (u) :
    move (x.back r a) (y.back r b) (move (x.front r a) (y.front r b) u) =
      move x y u
  move_pull {M : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {s : P → WeightedTangle.Site M}
      (j : Q ⟶ P) {l r : Q} (x y : ClosedPath X g s (j l) (j r)) (u) :
    move (x.pull j) (y.pull j) u = move x y u

namespace Transport

/-- Restrict to regular tracks. -/
def regular (D : Transport W g) : Transport W True where
  move x y := D.move x.loosen y.loosen
  move_one x := D.move_one x.loosen
  move_mul x y z := D.move_mul x.loosen y.loosen z.loosen
  move_act m x y := D.move_act m.loosen x.loosen y.loosen
  move_self x y := D.move_self x.loosen y.loosen
  move_split x y := D.move_split x.loosen y.loosen
  move_pull j _ _ x y := D.move_pull j x.loosen y.loosen

variable (D : Transport W g) (x y : ClosedPath X g s p q)

lemma move_cancel (u) :
    D.move x.symm y.symm (D.move x y u) = u :=
  (D.move_split x.atStart y.atStart q x.finish y.finish u).trans (D.move_self x.atStart y.atStart u)

lemma move_bijective : Bijective (D.move x y) :=
  ⟨LeftInverse.injective (D.move_cancel x y),
    fun u => ⟨_, D.move_cancel x.symm y.symm u⟩⟩

lemma move_const {t : WeightedTangle.Site M} (p q : P) (x y : ClosedTerm X True t) (u) :
    D.move (TermPath.const p q x) (TermPath.const p q y) u = u :=
  (D.move_pull (Topology.Prism.const P p) (l := p) (r := q) (TermPath.const p p x)
      (TermPath.const p p y) u).trans
    (D.move_self (TermPath.const p p x) (TermPath.const p p y) u)

variable {t : WeightedTangle.Site M} (a b : ClosedPath X g (fun _ => t) p q)

def transportArrow : C.homology a.lo a.hi :=
  D.move (TermPath.const p q a.lo) a (C.one a.lo)

lemma transportArrow_grade : Morita.Homogeneous 0 (D.transportArrow a) :=
  (D.move (TermPath.const p q a.lo) a).map_degree (Morita.IndexedCategory.one_degree ..)

lemma transportArrow_const (p q : P) (x : ClosedTerm X True t) :
    D.transportArrow (TermPath.const p q x) = C.one x :=
  D.move_const p q x x _

lemma transportArrow_self (a : ClosedPath X g (fun _ => t) p p) :
    D.transportArrow a = C.one a.lo :=
  D.move_self (TermPath.const p p a.lo) a _

lemma transportArrow_after (x : ClosedTerm X True t) (u : C.homology x a.lo) :
    D.move (TermPath.const p q x) a u = D.transportArrow a ⋄ u := by
  have e := D.move_mul (TermPath.const p q x) (TermPath.const p q a.lo) a (C.one a.lo) u
  rw [D.move_const] at e
  erw [Interpretation.one, Morita.id_cohomComp] at e
  exact e

lemma transportArrow_any (u : C.homology a.lo b.lo) :
    D.transportArrow b ⋄ u = D.move a b u ⋄ D.transportArrow a := by
  have e := D.move_mul (TermPath.const p q a.lo) a b u (C.one a.lo)
  erw [Interpretation.one, Morita.cohomComp_id] at e
  rw [D.transportArrow_after] at e
  exact e

lemma transportArrow_split (r : P) (m : DisjointWeights (a.atP r).profile) :
    D.transportArrow a = D.transportArrow (a.back r m) ⋄ D.transportArrow (a.front r m) :=
  (D.move_split (TermPath.const p q a.lo) a r a.start m (C.one a.lo)).symm.trans
    (D.transportArrow_after (a.back r m) a.lo _)

lemma transportArrow_cancel :
    D.transportArrow a.symm ⋄ D.transportArrow a = C.one a.lo :=
  (D.transportArrow_split a.atStart q a.finish).symm.trans (D.transportArrow_self _)

lemma transportArrow_inverts : Morita.AreInverses (D.transportArrow a) (D.transportArrow a.symm) :=
  ⟨D.transportArrow_cancel a.symm, D.transportArrow_cancel a⟩

open _root_.CategoryTheory in
lemma transportArrow_pull (j : Q ⟶ P) {l r : Q}
    (a : ClosedPath X g (fun _ => t) (j l) (j r)) :
    D.transportArrow (a.pull j) = D.transportArrow a :=
  D.move_pull j (TermPath.const (j l) (j r) a.lo) a _

end Transport

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Function OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels}

variable {C : Interpretation X} {W : FunctorialAction C} {g : Prop}

structure TermMap (X Y : Labels) (g : Prop) where
  chamber : Manifold.Collars.CollaredPiece 2 → Manifold.Collars.CollaredPiece 2
  site {M : Manifold.Collars.CollaredPiece 2} : WeightedTangle.Site M → WeightedTangle.Site (chamber M)
  closedTerm {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} : ClosedTerm X g s → ClosedTerm Y g (site s)
  disjointWeights {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm X g s) :
    DisjointWeights x.profile → DisjointWeights (closedTerm x).profile
  plot {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Site M} {x : ∀ p, ClosedTerm X g (s p)} :
    TermPlot x → TermPlot (fun p => closedTerm (x p))
  context {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N} :
    Context X True t s → Context Y True (site t) (site s)

variable {Y Z : Labels} {s : WeightedTangle.Site M}

namespace TermMap
variable (F : TermMap X Y g)

def mapRegular (x : ClosedTerm X True s) : ClosedTerm Y True (F.site s) :=
  (F.closedTerm (x.changeConstraint fun _ => x.disjointWeights)).valid
    (F.disjointWeights _ x.disjointWeights)

def closedPath {s : P → WeightedTangle.Site M} {p q : P} (x : ClosedPath X g s p q) :
    ClosedPath Y g (fun i => F.site (s i)) p q :=
  ⟨_, F.plot x.plot, F.disjointWeights _ x.start, F.disjointWeights _ x.finish⟩

def regular : TermMap X Y True where
  chamber := F.chamber
  site := F.site
  closedTerm := F.mapRegular
  disjointWeights x _ := (F.mapRegular x).disjointWeights
  plot h := (F.plot (h.wrap _)).valid _
  context := F.context

def compose (G : TermMap Y Z g) : TermMap X Z g where
  chamber M := G.chamber (F.chamber M)
  site s := G.site (F.site s)
  closedTerm x := G.closedTerm (F.closedTerm x)
  disjointWeights x h := G.disjointWeights _ (F.disjointWeights x h)
  plot h := G.plot (F.plot h)
  context A := G.context (F.context A)

def id (X : Labels) (g : Prop) : TermMap X X g where
  chamber M := M
  site s := s
  closedTerm x := x
  disjointWeights _ := _root_.id
  plot := _root_.id
  context A := A

end TermMap

variable {E : Interpretation Y} {V : FunctorialAction E}

structure InterpretationMap (C : Interpretation X) (E : Interpretation Y) (F : TermMap X Y g) where
  map {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm X True s} :
    Morita.CohomologyMap (C.complex x y) (E.complex (F.mapRegular x) (F.mapRegular y))
  map_one {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm X True s) :
    map (C.one x) = E.one _
  map_mul {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y z : ClosedTerm X True s}
      (u : C.homology y z) (v : C.homology x y) :
    map (u ⋄ v) = map u ⋄ map v

variable {F : TermMap X Y g}

def InterpretationMap.mapArrow (R : InterpretationMap C E F) (u : Arrow C s) : Arrow E (F.site s) :=
  E.arrow _ _ (R.map u.val)

def PreservesAction (R : InterpretationMap C E F) (W : FunctorialAction C)
    (V : FunctorialAction E) :
    Prop :=
  ∀ {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N}
    (A : Context X True t s)
    (u : Arrow C t), R.mapArrow (W.applyContext A u) = V.applyContext (F.context A) (R.mapArrow u)

def PreservesTransport (R : InterpretationMap C E F) (D : Transport W g) (D' : Transport V g) :
    Prop :=
  ∀ {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Site M}
    {p q : P}
    (x y : ClosedPath X g s p q) (u : C.homology x.lo y.lo),
    R.map (D.move x y u) =
      D'.move (F.closedPath x) (F.closedPath y) (R.map (x := x.lo) (y := y.lo) u)

/-- Map of trail algebras. -/
structure TransportMap (D : Transport W g) (D' : Transport V g) (F : TermMap X Y g)
    extends InterpretationMap C E F where
  action : PreservesAction toInterpretationMap W V
  closedPath : PreservesTransport toInterpretationMap D D'

namespace TransportMap
variable {p q : P}
variable {D : Transport W g} {D' : Transport V g}

def id (D : Transport W g) : TransportMap D D (.id X g) where
  map := .id _
  map_one _ := rfl
  map_mul _ _ := rfl
  action _ _ := rfl
  closedPath _ _ _ := rfl

lemma transportArrow (R : TransportMap D D' F) (a : ClosedPath X g (fun _ : P => s) p q) :
    R.map (x := a.lo) (y := a.hi) (D.transportArrow a) = D'.transportArrow (F.closedPath a) :=
  (R.closedPath (TermPath.const p q a.lo) a _).trans
    (congrArg (D'.move _ _) (R.map_one a.lo))

lemma mapRegular_fill (R : TransportMap D D' F) {t : WeightedTangle.Site N}
    (A : Context X True t s) (x : ClosedTerm X True t) :
    F.mapRegular (A.fill x) = (F.context A).fill (F.mapRegular x) :=
  congrArg Arrow.src (R.action A (C.idArrow x))

end TransportMap

end

end OAI.Geometry.Skein.WeightedTangle
