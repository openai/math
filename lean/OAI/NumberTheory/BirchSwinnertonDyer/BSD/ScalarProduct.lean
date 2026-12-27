module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Here
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel

/-!
# The product in a scalar system

Operations and coherence for the external product. We use the
Kronecker products at forks of support sets; an operation can target
any twist lying above the canonical boxplus target.

This file does not impose isomorphism or family axioms yet.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log
variable {A R : Type*} [Ring R]

/-- Two disjoint supports mapping into a common support. -/
structure Forked (s t z : Set A) : Prop where
  left : s ⊆ z
  right : t ⊆ z
  disjoint : Disjoint s t

variable {s t z : Set A}

lemma Forked.symm (x : Forked s t z) : Forked t s z :=
  ⟨x.right, x.left, x.disjoint.symm⟩

lemma Forked.union (h : Disjoint s t) : Forked s t (s ∪ t) :=
  ⟨Set.subset_union_left, Set.subset_union_right, h⟩

variable (M : Support A R)

abbrev Support.one (s : Set A) : RawOver (M s) := Proj.one _

theorem Support.kron (x : Forked s t z) : Kronecker
    (RawOver.ctrl (M s)) (RawOver.ctrl (M t)) (RawOver.ctrl (M z)) :=
  RawOver.kronecker (M.mono x.left) (M.mono x.right) (M.commute x.disjoint)

theorem Support.enlarge (e : s ⊆ t) :
    Reindex (RawOver.ctrl (M s)) (fun i => i) (RawOver.ctrl (M t)) :=
  RawOver.enlargeReindex (M.mono e)

end BSD.Log

namespace BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι} {Ω : ι → Set A}

variable {D E F : Twist A P S} {s t z : Set A}

omit [PartialOrder P] in
lemma Layout.On.disjoint (d : G.On s D) (e : G.On t E) (x : Forked s t z) :
    Disjoint (D.live r) (E.live r) :=
  x.disjoint.mono d.span e.span

omit [PartialOrder P] in
lemma Layout.On.boxplus (d : G.On s D) (e : G.On t E) (x : Forked s t z) :
    G.On z (D.boxplus r E) :=
  ⟨G.good_boxplus d.good e.good (d.disjoint e x),
    (Twist.live_boxplus_subset ..).trans
      (Set.union_subset (d.span.trans x.left) (e.span.trans x.right))⟩

omit [PartialOrder P] in
lemma Layout.Fits.fork {s t z : ι → Set A} {D E} (d : G.Fits b s D) (e : G.Fits b t E)
    (x : ∀ i, Forked (s i) (t i) (z i)) :
    G.Fits b z (fun i => (D i).boxplus r (E i)) :=
  (d.boxplus e (fun i => (x i).disjoint)).enlarge (fun i => Set.union_subset (x i).left (x i).right)

/-- The raw source of a multiplication, formed by forgetting support
on the Kronecker product. -/
@[instance_reducible]
def ScalarCore.source (W : ScalarCore G L M) (hD : G.Good D) (hE : G.Good E)
    (hd : Disjoint (D.live r) (E.live r)) : Raw R :=
  ((M.kron (.union hd)).obj (W.here (G.on_self hD)) (W.here (G.on_self hE))).raw

variable (G L M) in
/-- Diagram plus raw multiplication and unit operations. -/
structure ScalarOps extends ScalarCore G L M where
  rawMul : ∀ {D E} (hD : G.Good D) (hE : G.Good E)
    (hd : Disjoint (D.live r) (E.live r)) {F} (hF : G.Good F), D.boxplus r E ≤ F →
    (toScalarCore.source hD hE hd ⟶ raw hF)
  rawUnit : ∀ {D} (hD : G.Good D), Twist.base r ≤ D → (standard R 1 ⟶ raw hD)
  rawMul_over : ∀ {s t z} (x : Forked s t z) {D E F}
    (d : G.On s D) (e : G.On t E) (f : G.On z F) (h : D.boxplus r E ≤ F),
    (rawMul d.good e.good (d.disjoint e x) f.good h).over (M z)
  rawUnit_over : ∀ {s D} (d : G.On s D) (h : Twist.base r ≤ D),
    (rawUnit d.good h).over (M s)

namespace ScalarOps

variable (W : ScalarOps G L M)

def hereMul (x : Forked s t z) (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (h : D.boxplus r E ≤ F) :
    (M.kron x).obj (W.here d) (W.here e) ⟶ W.here f :=
  RawOver.liftHom (W.rawMul _ _ _ _ h) (W.rawMul_over x d e f h)

def hereUnit (d : G.On s D) (h : Twist.base r ≤ D) :
    M.one s ⟶ W.here d :=
  RawOver.liftHom (W.rawUnit _ h) (W.rawUnit_over d h)

lemma raw_hereMul (x : Forked s t z) (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (h : D.boxplus r E ≤ F) :
    (W.hereMul x d e f h).raw = W.rawMul d.good e.good (d.disjoint e x) f.good h := rfl

lemma raw_hereUnit (d : G.On s D) (h : Twist.base r ≤ D) :
    (W.hereUnit d h).raw = W.rawUnit d.good h := rfl

/-- Naturality and coherence. For example associativity compares two
trees with the same leaves and root but possibly increased output
twists at intermediate nodes. -/
structure Laws : Prop where
  mul_nat : ∀ {s t z} (x : Forked s t z) {D E F D' E' F'}
    (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (d' : G.On s D') (e' : G.On t E') (f' : G.On z F')
    (h : D.boxplus r E ≤ F) (h' : D'.boxplus r E' ≤ F')
    (i : D ≤ D') (j : E ≤ E') (k : F ≤ F'),
    (M.kron x).map (W.hereMap d d' i) (W.hereMap e e' j) ≫ W.hereMul x d' e' f' h' =
      W.hereMul x d e f h ≫ W.hereMap f f' k
  unit_nat : ∀ {s D D'} (d : G.On s D) (d' : G.On s D')
    (h : Twist.base r ≤ D) (i : D ≤ D'),
    W.hereUnit d h ≫ W.hereMap d d' i = W.hereUnit d' (h.trans i)
  comm : ∀ {s t z} (x : Forked s t z) {D E F}
    (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (h : D.boxplus r E ≤ F) (k : E.boxplus r D ≤ F),
    ((M.kron x).braid (M.kron x.symm) _ _).hom ≫ W.hereMul x.symm e d f k =
      W.hereMul x d e f h
  left : ∀ {s t z} (x : Forked s t z) {D E F}
    (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (h : D.boxplus r E ≤ F) (i : Twist.base r ≤ D) (j : E ≤ F),
    (M.kron x).map (W.hereUnit d i) (𝟙 _) ≫ W.hereMul x d e f h =
      ((M.kron x).lunit (M.enlarge x.right) _).hom ≫ W.hereMap (e.enlarge x.right) f j
  right : ∀ {s t z} (x : Forked s t z) {D E F}
    (d : G.On s D) (e : G.On t E) (f : G.On z F)
    (h : D.boxplus r E ≤ F) (i : Twist.base r ≤ E) (j : D ≤ F),
    (M.kron x).map (𝟙 _) (W.hereUnit e i) ≫ W.hereMul x d e f h =
      ((M.kron x).runit (M.enlarge x.left) _).hom ≫ W.hereMap (d.enlarge x.left) f j
  assoc : ∀ {s t u st tu z} (x : Forked s t st) (y : Forked st u z)
    (x' : Forked t u tu) (y' : Forked s tu z)
    {D E F B C Z} (d : G.On s D) (e : G.On t E) (f : G.On u F)
    (b : G.On st B) (c : G.On tu C) (g : G.On z Z)
    (h : D.boxplus r E ≤ B) (k : B.boxplus r F ≤ Z)
    (h' : E.boxplus r F ≤ C) (k' : D.boxplus r C ≤ Z),
    (M.kron y).map (W.hereMul x d e b h) (𝟙 _) ≫ W.hereMul y b f g k =
      ((M.kron x).assoc (M.kron y) (M.kron x') (M.kron y') _ _ _).hom ≫
        (M.kron y').map (𝟙 _) (W.hereMul x' e f c h') ≫ W.hereMul y' d c g k'

attribute [reassoc] Laws.mul_nat Laws.unit_nat Laws.comm Laws.left Laws.right Laws.assoc

@[instance_reducible]
def restrict (h : H ≤ G) : ScalarOps H L M where
  toScalarCore := W.toScalarCore.restrict h
  rawMul hD hE hd _ hF := W.rawMul (h.good hD) (h.good hE) hd (h.good hF)
  rawUnit hD := W.rawUnit (h.good hD)
  rawMul_over x _ _ _ d e f := W.rawMul_over x (d.inc h) (e.inc h) (f.inc h)
  rawUnit_over d := W.rawUnit_over (d.inc h)

lemma Laws.restrict {W : ScalarOps G L M} (l : W.Laws) (h : H ≤ G) : (W.restrict h).Laws where
  mul_nat x _ _ _ _ _ _ d e f d' e' f' :=
    l.mul_nat x (d.inc h) (e.inc h) (f.inc h) (d'.inc h) (e'.inc h) (f'.inc h)
  unit_nat d d' := l.unit_nat (d.inc h) (d'.inc h)
  comm x _ _ _ d e f := l.comm x (d.inc h) (e.inc h) (f.inc h)
  left x _ _ _ d e f := l.left x (d.inc h) (e.inc h) (f.inc h)
  right x _ _ _ d e f := l.right x (d.inc h) (e.inc h) (f.inc h)
  assoc x y x' y' _ _ _ _ _ _ d e f b c g :=
    l.assoc x y x' y' (d.inc h) (e.inc h) (f.inc h) (b.inc h) (c.inc h) (g.inc h)

end ScalarOps
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
