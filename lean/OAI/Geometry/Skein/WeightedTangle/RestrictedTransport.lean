import OAI.Geometry.Skein.WeightedTangle.Interpretation

/-!
Restricting term paths by finiteness of their weight fibers gives a restricted notion of transport.
Placement maps preserve substitution and compose.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {X Y Z : Labels} {g d e f : Prop} {s : WeightedTangle.Site M}
  {t : ∀ i, WeightedTangle.Site (L i)} {a : WeightedTangle.Site N} {C : Interpretation X}
    {E : Interpretation Y}

def FiniteNonzeroFibers (w : Profile M) : Prop :=
  ∀ c, c ≠ 0 → (_root_.Function.support (w c)).Finite

lemma FiniteNonzeroFibers.zero : FiniteNonzeroFibers (0 : Profile M) :=
  fun _ _ => by
    change (_root_.Function.support (0 : FrameField M)).Finite
    rw [support_zero]
    exact finite_empty

lemma FiniteNonzeroFibers.paste {x : Term X g t s} {w : ∀ i, Profile (L i)} :
    FiniteNonzeroFibers (x.paste w) ↔ FiniteNonzeroFibers x.profile ∧ ∀ i,
      FiniteNonzeroFibers (w i) := by
  refine ⟨fun h => ⟨fun c n => (h c n).subset ?_, fun i c n =>
    ((h c n).preimage (x.placements i).inj.injOn).subset ?_⟩,
    fun ⟨h, k⟩ c n => ?_⟩
  · intro y hy
    rcases x.orOuter y with r|⟨i,p,rfl⟩
    · exact ne_of_eq_of_ne (x.pasted_out w c r) hy
    · exact (hy (x.erase ..)).elim
  · intro z hz
    exact (x.pasted_supp ..).mpr hz
  · have := x.finite
    refine ((h c n).union (finite_iUnion fun i => (k i c n).image (x.placements i).f)).subset ?_
    intro y hy
    rcases x.orOuter y with r|⟨i,p,rfl⟩
    · exact Or.inl (ne_of_eq_of_ne (x.pasted_out w c r).symm hy)
    · exact Or.inr (mem_iUnion.mpr ⟨i, p, (x.pasted_supp ..).mp hy, rfl⟩)

def Term.HasFiniteFibers (d : Prop) (x : Term X g t s) := d → FiniteNonzeroFibers x.profile

namespace Term
variable {x : Term X g t s}

lemma hasFiniteFibers_false (x : Term X g t s) : x.HasFiniteFibers False := False.elim

variable {J : I → Type} {K : Type} {R : K → Manifold.Collars.CollaredPiece 2}
  {r : ∀ i, J i → K} {hr : InputPartition r} {u : ∀ k, WeightedTangle.Site (R k)}
  {y : ∀ i, Term X g (fun j => u (r i j)) (t i)}

lemma hasFiniteFibers_splice :
    (x.splice u hr y).HasFiniteFibers d ↔ x.HasFiniteFibers d ∧ ∀ i, (y i).HasFiniteFibers d :=
  ⟨fun h => ⟨fun m => (FiniteNonzeroFibers.paste.mp (h m)).1,
     fun i m => (FiniteNonzeroFibers.paste.mp (h m)).2 i⟩,
   fun h m => FiniteNonzeroFibers.paste.mpr ⟨h.1 m, fun i => h.2 i m⟩⟩

lemma HasFiniteFibers.splice (h : x.HasFiniteFibers d) (k : ∀ i, (y i).HasFiniteFibers d) :
    (x.splice u hr y).HasFiniteFibers d := hasFiniteFibers_splice.mpr ⟨h, k⟩

variable {z : ∀ i, ClosedTerm X g (t i)}

lemma hasFiniteFibers_plug :
    (x.plug z).HasFiniteFibers d ↔ x.HasFiniteFibers d ∧ ∀ i, (z i).HasFiniteFibers d :=
  hasFiniteFibers_splice

lemma HasFiniteFibers.plug (h : x.HasFiniteFibers d) (k : ∀ i, (z i).HasFiniteFibers d) :
    (x.plug z).HasFiniteFibers d := hasFiniteFibers_plug.mpr ⟨h, k⟩

variable {R : Manifold.Collars.CollaredPiece 2}

variable {A : Context X g a s} {b : WeightedTangle.Site R} {B : Context X g b a}
variable {p : ClosedTerm X g a}

lemma hasFiniteFibers_fill :
    (A.fill p).HasFiniteFibers d ↔ A.HasFiniteFibers d ∧ p.HasFiniteFibers d :=
  hasFiniteFibers_plug.trans (and_congr_right (fun _ => forall_const _))

lemma HasFiniteFibers.fill (h : A.HasFiniteFibers d) (k : p.HasFiniteFibers d) :
    (A.fill p).HasFiniteFibers d :=
  hasFiniteFibers_fill.mpr ⟨h, k⟩

lemma HasFiniteFibers.pre (h : A.HasFiniteFibers d) (k : B.HasFiniteFibers d) :
    (A.pre B).HasFiniteFibers d :=
  h.splice fun _ => k

lemma HasFiniteFibers.partialSubstitution (h : x.HasFiniteFibers d)
    (k : ∀ i, (z i).HasFiniteFibers d) (i : I) :
    (x.partialSubstitution z i).HasFiniteFibers d :=
  (hasFiniteFibers_fill.mp (x.fill_partialSubstitution z i ▸ h.plug k)).1

lemma HasFiniteFibers.id : (Context.id X (g := g) s).HasFiniteFibers d :=
  fun _ => FiniteNonzeroFibers.zero

lemma HasFiniteFibers.atom (x : X s) :
    (ClosedTerm.atom X (g := g) x).HasFiniteFibers d := fun _ => FiniteNonzeroFibers.zero

end Term

def Arrow.HasFiniteFibers (d : Prop) (u : Arrow C s) :=
  u.src.HasFiniteFibers d ∧ u.tgt.HasFiniteFibers d

lemma Arrow.hasFiniteFibers_false (u : Arrow C s) : u.HasFiniteFibers False :=
  ⟨u.src.hasFiniteFibers_false, u.tgt.hasFiniteFibers_false⟩

variable {t : P → ∀ i, WeightedTangle.Site (L i)} {s : P → WeightedTangle.Site M}
  {a : P → WeightedTangle.Site N} {p q : P}

def TermPath.HasFiniteFibers (d : Prop) (x : TermPath X g t s p q) :=
  ∀ i, (x.atP i).HasFiniteFibers d

namespace TermPath

lemma hasFiniteFibers_false (x : TermPath X g t s p q) :
    x.HasFiniteFibers False := fun _ => False.elim

lemma HasFiniteFibers.lo {x : TermPath X g t s p q} (h : x.HasFiniteFibers d) :
    x.lo.HasFiniteFibers d := h p

lemma HasFiniteFibers.hi {x : TermPath X g t s p q} (h : x.HasFiniteFibers d) :
    x.hi.HasFiniteFibers d := h q

end TermPath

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

variable {X Y Z : Labels} {g d e f : Prop} {s : WeightedTangle.Site M}
  {t : ∀ i, WeightedTangle.Site (L i)} {a : WeightedTangle.Site N} {C : Interpretation X}
    {E : Interpretation Y}

open _root_.CategoryTheory in

structure RestrictedTransport (C : Interpretation X) (d : Prop) extends ContextAction C where
  applyContext_idArrow {M N : Manifold.Collars.CollaredPiece 2} {t : WeightedTangle.Site N} {s : WeightedTangle.Site M} (A : Context X True t s) (x : ClosedTerm X True t) :
    A.HasFiniteFibers d → x.HasFiniteFibers d →
    toContextAction.applyContext A (C.idArrow x) = C.idArrow (A.fill x)
  applyContext_mul {M N : Manifold.Collars.CollaredPiece 2} {t : WeightedTangle.Site N} {s : WeightedTangle.Site M} (A : Context X True t s)
      (u v : Arrow C t) (eq : u.src = v.tgt) :
    A.HasFiniteFibers d → u.HasFiniteFibers d → v.HasFiniteFibers d →
    toContextAction.applyContext A (u * v) = toContextAction.applyContext A u * toContextAction.applyContext A v
  applyContext_id {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s) :
    u.HasFiniteFibers d →
    toContextAction.applyContext (Context.id X s) u = u
  applyContext_pre {M N R : Manifold.Collars.CollaredPiece 2} {t : WeightedTangle.Site N} {s : WeightedTangle.Site M} {v : WeightedTangle.Site R}
      (A : Context X True t s) (B : Context X True v t) (u : Arrow C v) :
    A.HasFiniteFibers d → B.HasFiniteFibers d → u.HasFiniteFibers d →
    toContextAction.applyContext (A.pre B) u = toContextAction.applyContext A (toContextAction.applyContext B u)

  swap {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
      {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M} (A : Term X True t s)
      (x y : ∀ i, ClosedTerm X True (t i)) {i j : I} (ne : i ≠ j)
      (rest : ∀ k, k ≠ i → k ≠ j → x k = y k)
      (u : Arrow C (t i)) (v : Arrow C (t j))
      (sx : u.src = x i) (sy : u.tgt = y i) (tx : v.src = x j) (ty : v.tgt = y j)
      {b e} (gu : u.grade b) (gv : v.grade e) :
    A.HasFiniteFibers d → (∀ i, (x i).HasFiniteFibers d) → (∀ i, (y i).HasFiniteFibers d) →
    toContextAction.applyContext (A.partialSubstitution y i) u * toContextAction.applyContext (A.partialSubstitution x j) v =
      CategoryTheory.BigradedDG.koszulSign b e • (toContextAction.applyContext (A.partialSubstitution y j) v * toContextAction.applyContext (A.partialSubstitution x i) u)
  move {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
      (x y : ClosedPath X True s p q) :
    CategoryTheory.BigradedDG.Morita.CohomologyMap (C.complex x.lo y.lo) (C.complex x.hi y.hi)
  move_one {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
      (x : ClosedPath X True s p q) :
    x.HasFiniteFibers d →
    move x x (C.one _) = C.one _
  move_mul {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
      (x y z : ClosedPath X True s p q) (u : C.homology y.lo z.lo) (v : C.homology x.lo y.lo) :
    x.HasFiniteFibers d → y.HasFiniteFibers d → z.HasFiniteFibers d →
    move x z (u ⋄ v) = move y z u ⋄ move x y v
  move_act {M N : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {t : P → WeightedTangle.Site N}
      {p q : P} (m : MovingContext X True t s p q) (x y : ClosedPath X True t p q)
      (u : C.homology x.lo y.lo) :
    m.HasFiniteFibers d → x.HasFiniteFibers d → y.HasFiniteFibers d →
    move (m.fill x) (m.fill y) (act (x := x.lo) (y := y.lo) m.lo u) = act (x := x.hi) (y := y.hi) m.hi (move x y u)
  move_self {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p : P}
      (x y : ClosedPath X True s p p) (u : C.homology x.lo y.lo) :
    x.HasFiniteFibers d → y.HasFiniteFibers d →
    move x y u = u
  move_split {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
      (x y : ClosedPath X True s p q) (r : P)
      (a : DisjointWeights (x.atP r).profile) (b : DisjointWeights (y.atP r).profile) (u) :
    x.HasFiniteFibers d → y.HasFiniteFibers d →
    move (x.back r a) (y.back r b) (move (x.front r a) (y.front r b) u) =
      move x y u
  move_pull {M : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {s : P → WeightedTangle.Site M}
      (j : Q ⟶ P) {l r : Q} (x y : ClosedPath X True s (j l) (j r)) (u) :
    x.HasFiniteFibers d → y.HasFiniteFibers d →
    move (x.pull j) (y.pull j) u = move x y u

def RestrictedTransport.functorialAction (D : RestrictedTransport C False) :
    FunctorialAction C where
  toContextAction := D.toContextAction
  applyContext_idArrow A x := D.applyContext_idArrow A x A.hasFiniteFibers_false x.hasFiniteFibers_false
  applyContext_mul A u v e := D.applyContext_mul A u v e A.hasFiniteFibers_false u.hasFiniteFibers_false v.hasFiniteFibers_false
  applyContext_id u := D.applyContext_id u u.hasFiniteFibers_false
  applyContext_pre A B u := D.applyContext_pre A B u A.hasFiniteFibers_false B.hasFiniteFibers_false u.hasFiniteFibers_false
  swap A x y _ _ ne rest u v sx sy tx ty _ _ gu gv :=
    D.swap A x y ne rest u v sx sy tx ty gu gv A.hasFiniteFibers_false
      (fun i => (x i).hasFiniteFibers_false) (fun i => (y i).hasFiniteFibers_false)

def RestrictedTransport.transport (D : RestrictedTransport C False) :
    Transport D.functorialAction True where
  move := D.move
  move_one x := D.move_one x x.hasFiniteFibers_false
  move_mul x y z u v := D.move_mul x y z u v x.hasFiniteFibers_false y.hasFiniteFibers_false z.hasFiniteFibers_false
  move_act m x y u := D.move_act m x y u m.hasFiniteFibers_false x.hasFiniteFibers_false y.hasFiniteFibers_false
  move_self x y u := D.move_self x y u x.hasFiniteFibers_false y.hasFiniteFibers_false
  move_split x y r a b u := D.move_split x y r a b u x.hasFiniteFibers_false y.hasFiniteFibers_false
  move_pull j _ _ x y u := D.move_pull j x y u x.hasFiniteFibers_false y.hasFiniteFibers_false

def Transport.restrictedTransport {W : FunctorialAction C} (D : Transport W True) (d : Prop) :
    RestrictedTransport C d where
  toContextAction := W.toContextAction
  applyContext_idArrow _ _ _ _ := W.applyContext_idArrow ..
  applyContext_mul _ _ _ e _ _ _ := W.applyContext_mul _ _ _ e
  applyContext_id _ _ := W.applyContext_id ..
  applyContext_pre _ _ _ _ _ _ := W.applyContext_pre ..
  swap A x y _ _ ne rest u v sx sy tx ty _ _ gu gv _ _ _ :=
    W.swap A x y ne rest u v sx sy tx ty gu gv
  move := D.move
  move_one _ _ := D.move_one ..
  move_mul _ _ _ _ _ _ _ _ := D.move_mul ..
  move_act _ _ _ _ _ _ _ := D.move_act ..
  move_self _ _ _ _ _ := D.move_self ..
  move_split _ _ _ _ _ _ _ _ := D.move_split ..
  move_pull _ _ _ _ _ _ _ _ := D.move_pull ..

structure RestrictedHomMap (C : Interpretation X) (E : Interpretation Y) (F : TermMap X Y True)
    (d : Prop) where
  map {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm X True s} :
    CategoryTheory.BigradedDG.Morita.CohomologyMap (C.complex x y) (E.complex (F.mapRegular x) (F.mapRegular y))
  map_one {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm X True s) :
    x.HasFiniteFibers d → map (C.one x) = E.one _
  map_mul {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y z : ClosedTerm X True s}
      (u : C.homology y z) (v : C.homology x y) :
    x.HasFiniteFibers d → y.HasFiniteFibers d → z.HasFiniteFibers d →
    map (u ⋄ v) = map u ⋄ map v

variable {F : TermMap X Y True}

def RestrictedHomMap.mapArrow (R : RestrictedHomMap C E F d) (u : Arrow C s) :
    Arrow E (F.site s) :=
  E.arrow _ _ (R.map u.val)

def InterpretationMap.restrictedHomMap (R : InterpretationMap C E F) (d : Prop) :
    RestrictedHomMap C E F d where
  map := R.map
  map_one x _ := R.map_one x
  map_mul u v _ _ _ := R.map_mul u v

def RestrictedHomMap.interpretationMap (R : RestrictedHomMap C E F False) :
    InterpretationMap C E F where
  map := R.map
  map_one x := R.map_one x x.hasFiniteFibers_false
  map_mul := fun {_ _ x y z} u v => R.map_mul u v x.hasFiniteFibers_false y.hasFiniteFibers_false z.hasFiniteFibers_false

structure PreservesRestrictedTransport (R : RestrictedHomMap C E F d) (D : RestrictedTransport C d)
    (V : RestrictedTransport E e) :
    Prop where
  preservesFiniteness {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x : ClosedTerm X True s} :
    x.HasFiniteFibers d → (F.mapRegular x).HasFiniteFibers e
  context {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N} {A : Context X True t s} :
    A.HasFiniteFibers d → (F.context A).HasFiniteFibers e
  action {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N} (A : Context X True t s) (u : Arrow C t) :
    A.HasFiniteFibers d → u.HasFiniteFibers d →
    R.mapArrow (D.applyContext A u) = V.applyContext (F.context A) (R.mapArrow u)
  closedPath {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → WeightedTangle.Site M} {p q : P}
      (x y : ClosedPath X True s p q) (u : C.homology x.lo y.lo) :
    x.HasFiniteFibers d → y.HasFiniteFibers d →
    R.map (D.move x y u) =
      V.move (F.closedPath x) (F.closedPath y) (R.map (x := x.lo) (y := y.lo) u)

structure RestrictedMap (D : RestrictedTransport C d) (V : RestrictedTransport E e)
    (F : TermMap X Y True)
    extends RestrictedHomMap C E F d where
  sets : PreservesRestrictedTransport toRestrictedHomMap D V

def RestrictedMap.transportMap {D : RestrictedTransport C False} {V : RestrictedTransport E False}
    (R : RestrictedMap D V F) : TransportMap D.transport V.transport F where
  toInterpretationMap := R.interpretationMap
  action A u := R.sets.action A u A.hasFiniteFibers_false u.hasFiniteFibers_false
  closedPath x y v := R.sets.closedPath x y v x.hasFiniteFibers_false y.hasFiniteFibers_false

def TransportMap.restrictedMap {W : FunctorialAction C} {V : FunctorialAction E}
    {D : Transport W True} {D' : Transport V True}
    (R : TransportMap D D' F) (d : Prop) :
    RestrictedMap (D.restrictedTransport d) (D'.restrictedTransport False) F where
  toRestrictedHomMap := R.restrictedHomMap d
  sets := {
    preservesFiniteness _ := False.elim
    context _ := False.elim
    action A u _ _ := R.action A u
    closedPath x y v _ _ := R.closedPath x y v
  }

def RestrictedHomMap.id (C : Interpretation X) (d : Prop) :
    RestrictedHomMap C C (.id X True) d where
  map := .id _
  map_one _ _ := rfl
  map_mul _ _ _ _ _ := rfl

abbrev RestrictedTransport.Extends (D : RestrictedTransport C True)
    (W : RestrictedTransport C False) :
    Prop :=
  PreservesRestrictedTransport (.id C True) D W

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {X Y Z : Labels} {g d e f : Prop} {s : WeightedTangle.Site M}
  {t : ∀ i, WeightedTangle.Site (L i)} {a : WeightedTangle.Site N} {C : Interpretation X}
    {E : Interpretation Y}

structure PlacementMap (F : TermMap X Y True) where
  placement {N M : Manifold.Collars.CollaredPiece 2} : WeightedTangle.Placement N M → WeightedTangle.Placement (F.chamber N) (F.chamber M)
  refl (M : Manifold.Collars.CollaredPiece 2) : placement (Manifold.Collars.OrientedEmbedding.refl M.inside) = Manifold.Collars.OrientedEmbedding.refl _
  comp {M N R : Manifold.Collars.CollaredPiece 2} (f : WeightedTangle.Placement M N) (g : WeightedTangle.Placement N R) :
    placement (f.comp g) = (placement f).comp (placement g)
  term {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} :
    Term X True t s → Term Y True (fun i => F.site (t i)) (F.site s)
  plot {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {P : Topology.Prism}
    {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X True (t p) (s p)} :
    TermPlot x → TermPlot (fun p => term (x p))
  slot {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (x : Term X True t s) (i) :
    (term x).placements i = placement (x.placements i)
  plug {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (x : Term X True t s) (y : ∀ i, ClosedTerm X True (t i)) :
    F.mapRegular (x.plug y) = (term x).plug (fun i => F.mapRegular (y i))
  context {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {a : WeightedTangle.Site N}
    (A : Context X True a s) : term A = F.context A

variable {F : TermMap X Y True}

def ClosedTerm.movingContext (X : Labels) (s : WeightedTangle.Site M) : ClosedTerm X True s :=
  ClosedTerm.of X s.exists_regularTangle.some

namespace PlacementMap

structure HoldsHasFiniteFibers (p : PlacementMap F) (d e : Prop) : Prop where
  preservesFiniteness {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x : ClosedTerm X True s} :
    x.HasFiniteFibers d → (F.mapRegular x).HasFiniteFibers e
  term {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X True t s} :
    x.HasFiniteFibers d → (p.term x).HasFiniteFibers e

lemma HoldsHasFiniteFibers.context {p : PlacementMap F} (h : p.HoldsHasFiniteFibers d e)
    {A : Context X True a s} (k : A.HasFiniteFibers d) :
    (F.context A).HasFiniteFibers e :=
  p.context A ▸ h.term k

variable (p : PlacementMap F)

include p in
lemma fill (A : Context X True a s) (x : ClosedTerm X True a) :
    F.mapRegular (A.fill x) = (F.context A).fill (F.mapRegular x) :=
  (p.plug A (fun _ => x)).trans (congrArg (fun B => Context.fill B _) (p.context A))

lemma partialSubstitution (x : Term X True t s) (y : ∀ i, ClosedTerm X True (t i)) (i : I) :
    F.context (x.partialSubstitution y i) = (p.term x).partialSubstitution
      (fun j => F.mapRegular (y j)) i := by
  refine (p.term x).test_partialSubstitution (fun j => F.mapRegular (y j)) i _ ?_ ?_
  · rw [← p.context, p.slot, p.slot, x.partialSubstitution_placements]
  · rw [← p.fill, x.fill_partialSubstitution, p.plug]

include p in
lemma context_id (s : WeightedTangle.Site M) :
    F.context (Context.id X s) = Context.id Y (F.site s) := by
  refine Context.test (F.mapRegular (.movingContext X s)) (F.mapRegular (.movingContext X s)) ?_ ?_
  · rw [← p.context, p.slot, Context.id_e, Context.id_e, p.refl]
  · rw [← p.fill, Context.fill_id, Context.fill_id]

include p in
lemma pre {R : Manifold.Collars.CollaredPiece 2} {c : WeightedTangle.Site R}
    (A : Context X True a s) (B : Context X True c a) :
    F.context (A.pre B) = (F.context A).pre (F.context B) := by
  refine Context.test (F.mapRegular (.movingContext X c)) (F.mapRegular (.movingContext X c)) ?_ ?_
  · rw [← p.context, ← p.context A, ← p.context B, p.slot, Context.pre_e,
      Context.pre_e, p.slot, p.slot, p.comp]
  · rw [Context.fill_pre, ← p.fill, ← p.fill, ← p.fill, Context.fill_pre]

def movingContext {s : P → WeightedTangle.Site M} {a : P → WeightedTangle.Site N} {v w : P}
    (m : MovingContext X True a s v w) :
    MovingContext Y True (fun i => F.site (a i)) (fun i => F.site (s i)) v w :=
  TermPath.reg (x := fun i => F.context (m.atP i)) v w (by
    simp_rw [← p.context]; exact p.plot m.plot)

lemma movingContext_fill {s : P → WeightedTangle.Site M} {a : P → WeightedTangle.Site N} {v w : P}
    (m : MovingContext X True a s v w) (x : ClosedPath X True a v w) :
    F.closedPath (m.fill x) = (p.movingContext m).fill (F.closedPath x) :=
  TermPath.ext (funext fun i => p.fill (m.atP i) (x.atP i))

variable {J : I → Type} {K : Type} {R : K → Manifold.Collars.CollaredPiece 2}
  {r : ∀ i, J i → K}

lemma splice (x : Term X True t s) (u : ∀ k, WeightedTangle.Site (R k)) (h : InputPartition r)
    (y : ∀ i, Term X True (fun j => u (r i j)) (t i)) :
    p.term (x.splice u h y) =
      (p.term x).splice (fun k => F.site (u k)) h (fun i => p.term (y i)) := by
  let z := fun k => ClosedTerm.movingContext X (u k)
  apply Term.plug_ext (fun k => F.mapRegular (z k)) (fun k => F.mapRegular (z k))
  · intro k
    obtain ⟨⟨i, j⟩, rfl⟩ := h.2 k
    rw [p.slot, Term.splice_placements, p.comp, Term.splice_placements, p.slot, p.slot]
  rw [← p.plug, Term.plug_splice, Term.plug_splice, p.plug]
  exact congrArg (p.term x).plug (funext fun i => p.plug ..)

def id (X : Labels) : PlacementMap (.id X True) where
  placement e := e
  refl _ := rfl
  comp _ _ := rfl
  term x := x
  plot := _root_.id
  slot _ _ := rfl
  plug _ _ := rfl
  context _ := rfl

def compose {G : TermMap Y Z True} (q : PlacementMap G) : PlacementMap (F.compose G) where
  placement e := q.placement (p.placement e)
  refl M := (congrArg q.placement (p.refl M)).trans (q.refl _)
  comp e g := (congrArg q.placement (p.comp e g)).trans (q.comp ..)
  term x := q.term (p.term x)
  plot h := q.plot (p.plot h)
  slot x i := (q.slot ..).trans (congrArg q.placement (p.slot x i))
  plug x y := (congrArg G.mapRegular (p.plug x y)).trans (q.plug ..)
  context A := (congrArg q.term (p.context A)).trans (q.context _)

end PlacementMap

end

end OAI.Geometry.Skein.WeightedTangle
