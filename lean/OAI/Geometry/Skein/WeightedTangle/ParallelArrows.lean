import OAI.Geometry.Skein.WeightedTangle.Interpretation

/-!
Transport of arrows along pairs of paths preserves composition, identities and commuting squares.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Function
open FramedFamily PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X Y : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2} {s : Site M} {t : Site N}
  {C : Interpretation X} {W : FunctorialAction C}

namespace Arrow
section
variable (u v : Arrow C s) (k l : ℂ)

lemma src_mul : (u * v).src = v.src := rfl

lemma tgt_mul : (u * v).tgt = u.tgt := rfl

lemma one_action : (1 : ℂ) • u = u := congrArg (C.arrow u.src u.tgt) (one_smul ℂ _)

lemma action_mul : (k*l) • u = k • l • u := congrArg (C.arrow _ _) (mul_smul k l u.val)

lemma smul_left : (k • u) * v = k • (u * v) := by
  refine congrArg (C.arrow v.src u.tgt) ?_
  change (k • u.val) ⋄ _ = k • (u.val ⋄ _)
  rw [map_smul, LinearMap.smul_apply]
  rfl

lemma smul_right : u * (k • v) = k • (u * v) := by
  refine congrArg (C.arrow v.src u.tgt) ?_
  change _ ⋄ _ ⋄ (k • v.val) = k • (_ ⋄ _ ⋄ v.val)
  rw [map_smul, map_smul]
  rfl

end

def Route (u : Arrow C s) (x y : ClosedTerm X True s) :=
  u.src = x ∧ u.tgt = y

variable {u v : Arrow C s} {x y z : ClosedTerm X True s}

lemma route (u : Arrow C s) : u.Route u.src u.tgt := ⟨rfl, rfl⟩

lemma Route.join (hu : u.Route y z) (hv : v.Route x y) : u.src = v.tgt :=
  hu.1.trans hv.2.symm

lemma Route.mul (hu : u.Route y z) (hv : v.Route x y) : (u * v).Route x z :=
  ⟨hv.1, hu.2⟩

lemma Route.smul (hu : u.Route x y) (k : ℂ) : (k • u).Route x y := hu

lemma Route.write (hu : u.Route x y) : ∃ f : C.homology x y, C.arrow x y f = u := by
  obtain ⟨rfl, rfl⟩ := hu; exact ⟨_, rfl⟩

lemma Route.before (hu : u.Route x y) : u * C.idArrow x = u := by
  rw [← hu.1, Interpretation.mul_idArrow]

lemma Route.after (hu : u.Route x y) : C.idArrow y * u = u := by
  rw [← hu.2, Interpretation.idArrow_mul]

end Arrow

namespace Interpretation

lemma route_arrow (C : Interpretation X) (x y : ClosedTerm X True s) (f : C.homology x y) :
    (C.arrow x y f).Route x y := (C.arrow _ _ _).route

lemma route_idArrow (C : Interpretation X) (x : ClosedTerm X True s) :
    (C.idArrow x).Route x x := C.route_arrow ..

lemma tgt_idArrow (C : Interpretation X) (x : ClosedTerm X True s) : (C.idArrow x).tgt = x := rfl

lemma grade_idArrow (C : Interpretation X) (x : ClosedTerm X True s) : (C.idArrow x).grade 0 :=
  Morita.IndexedCategory.one_degree ..

lemma arrow_smul {x y : ClosedTerm X True s} (f : C.homology x y) (k : ℂ) :
    C.arrow x y (k • f) = k • C.arrow x y f := rfl

end Interpretation

namespace ContextAction

variable (w : ContextAction C) (A : Context X True t s)

lemma src_applyContext (u : Arrow C t) : (w.applyContext A u).src = A.fill u.src := rfl

lemma tgt_applyContext (u : Arrow C t) : (w.applyContext A u).tgt = A.fill u.tgt := rfl

lemma grade_applyContext {u : Arrow C t} {d} (h : u.grade d) : (w.applyContext A u).grade d :=
  (w.act (x := u.src) (y := u.tgt) A).map_degree h

lemma applyContext_smul (k : ℂ) (u : Arrow C t) :
    w.applyContext A (k • u) = k • w.applyContext A u :=
  congrArg (C.arrow _ _) (map_smul (w.act (x := u.src) (y := u.tgt) A).toLinearMap _ _)

end ContextAction

lemma Arrow.Route.applyContext {u : Arrow C t} {x y} (h : u.Route x y)
    (w : ContextAction C) (A : Context X True t s) :
    (w.applyContext A u).Route (A.fill x) (A.fill y) :=
  ⟨congrArg A.fill h.1, congrArg A.fill h.2⟩

variable {E : Interpretation Y} {V : FunctorialAction E} {F : TermMap X Y g}

namespace InterpretationMap
variable (R : InterpretationMap C E F)

lemma src_mapArrow (u : Arrow C s) : (R.mapArrow u).src = F.mapRegular u.src := rfl

lemma tgt_mapArrow (u : Arrow C s) : (R.mapArrow u).tgt = F.mapRegular u.tgt := rfl

lemma grade_mapArrow {u : Arrow C s} {d} (h : u.grade d) : (R.mapArrow u).grade d :=
  (R.map (x := u.src) (y := u.tgt)).map_degree h

lemma mapArrow_idArrow (x : ClosedTerm X True s) :
    R.mapArrow (C.idArrow x) = E.idArrow (F.mapRegular x) :=
  congrArg (E.arrow _ _) (R.map_one x)

lemma mapArrow_smul (k : ℂ) (u : Arrow C s) : R.mapArrow (k • u) = k • R.mapArrow u :=
  congrArg (E.arrow _ _) (map_smul (R.map (x := u.src) (y := u.tgt)).toLinearMap _ _)

lemma mapArrow_arrow (x y : ClosedTerm X True s) (f : C.homology x y) :
    R.mapArrow (C.arrow x y f) = E.arrow _ _ (R.map (x := x) (y := y) f) := rfl

lemma mapArrow_mul (u v : Arrow C s) (eq : u.src = v.tgt) :
    R.mapArrow (u * v) = R.mapArrow u * R.mapArrow v := by

  rcases u with ⟨y, z, h⟩
  rcases v with ⟨x, _, k⟩
  cases eq
  change R.mapArrow (C.arrow y z h * C.arrow x y k) =
    R.mapArrow (C.arrow y z h) * R.mapArrow (C.arrow x y k)
  rw [← Interpretation.arrow_mul, mapArrow_arrow, mapArrow_arrow, mapArrow_arrow, R.map_mul,
      Interpretation.arrow_mul]

end InterpretationMap

lemma Arrow.Route.mapArrow {u : Arrow C s} {x y} (h : u.Route x y)
    (R : InterpretationMap C E F) :
    (R.mapArrow u).Route (F.mapRegular x) (F.mapRegular y) :=
  ⟨congrArg F.mapRegular h.1, congrArg F.mapRegular h.2⟩

namespace Transport

variable {s : P → Site M} {t : P → Site N} {p q : P}

def Parallel (D : Transport W g) (x y : ClosedPath X g s p q)
    (u : Arrow C (s p)) (v : Arrow C (s q)) :=
  ∃ f : C.homology x.lo y.lo, C.arrow x.lo y.lo f = u ∧
    C.arrow x.hi y.hi (D.move x y f) = v

lemma parallel (D : Transport W g) (x y : ClosedPath X g s p q)
    (f : C.homology x.lo y.lo) :
    D.Parallel x y (C.arrow x.lo y.lo f) (C.arrow x.hi y.hi (D.move x y f)) :=
  ⟨_, rfl, rfl⟩

namespace Parallel

variable {D : Transport W g} {x y z : ClosedPath X g s p q}
    {u : Arrow C (s p)} {v : Arrow C (s q)}

lemma finish (h : D.Parallel x y u v) : v.Route x.hi y.hi := by
  obtain ⟨_, _, rfl⟩ := h; exact C.route_arrow ..

lemma unique (h : D.Parallel x y u v) {w} (k : D.Parallel x y u w) : v = w := by
  obtain ⟨_, rfl, rfl⟩ := h; obtain ⟨_, e, rfl⟩ := k
  rw [C.arrow_injective _ _ e]

lemma exists_of_route (D : Transport W g) (x y : ClosedPath X g s p q)
    (h : u.Route x.lo y.lo) : ∃ v, D.Parallel x y u v := by
  obtain ⟨_, rfl⟩ := h.write; exact ⟨_, D.parallel ..⟩

lemma eq_move {f : C.homology x.lo y.lo} {k : C.homology x.hi y.hi}
    (h : D.Parallel x y (C.arrow x.lo y.lo f) (C.arrow x.hi y.hi k)) :
    k = D.move x y f :=
  C.arrow_injective _ _ (h.unique (D.parallel ..))

lemma point (D : Transport W g) (x : ClosedPath X g s p q) :
    D.Parallel x x (C.idArrow x.lo) (C.idArrow x.hi) :=
  ⟨_, rfl, congrArg (C.arrow _ _) (D.move_one _)⟩

lemma smul (h : D.Parallel x y u v) (c : ℂ) :
    D.Parallel x y (c • u) (c • v) := by
  obtain ⟨f, rfl, rfl⟩ := h
  exact ⟨c • f, rfl, congrArg (C.arrow _ _) (map_smul (D.move x y).toLinearMap _ _)⟩

lemma mul (h : D.Parallel y z u v) {u' v'} (k : D.Parallel x y u' v') :
    D.Parallel x z (u * u') (v * v') := by
  obtain ⟨_, rfl, rfl⟩ := h; obtain ⟨_, rfl, rfl⟩ := k
  refine ⟨_, Interpretation.arrow_mul .., ?_⟩
  rw [D.move_mul, Interpretation.arrow_mul]

lemma apply (h : D.Parallel x y u v) (m : MovingContext X g s t p q) :
    D.Parallel (m.fill x) (m.fill y) (W.applyContext m.lo u) (W.applyContext m.hi v) := by
  obtain ⟨f, rfl, rfl⟩ := h
  exact ⟨W.act (x := x.lo) (y := y.lo) m.lo f, rfl,
    congrArg (C.arrow _ _) (D.move_act m x y f)⟩

lemma const (D : Transport W g) {s : Site M} (p q : P) (u : Arrow C s) :
    D.Parallel (TermPath.const p q u.src) (TermPath.const p q u.tgt) u u :=
  ⟨_, rfl, congrArg (C.arrow u.src u.tgt) (D.move_const p q u.src u.tgt u.val)⟩

open _root_.CategoryTheory in
lemma pull_iff (D : Transport W g) (j : Q ⟶ P) {l r : Q}
    (x y : ClosedPath X g s (j l) (j r)) (u : Arrow C (s (j l))) (v : Arrow C (s (j r))) :
    D.Parallel (x.pull j) (y.pull j) u v ↔ D.Parallel x y u v := by
  unfold Parallel
  simp only [D.move_pull]
  rfl

lemma split (D : Transport W g) (x y : ClosedPath X g s p q) (r : P)
    (a : DisjointWeights (x.atP r).profile) (b : DisjointWeights (y.atP r).profile) :
    D.Parallel x y u v ↔
      ∃ e : Arrow C (s r), D.Parallel (x.front r a) (y.front r b) u e ∧
        D.Parallel (x.back r a) (y.back r b) e v := by
  constructor
  · rintro ⟨_, rfl, rfl⟩
    exact ⟨_, D.parallel .., _, rfl, congrArg (C.arrow _ _) (D.move_split x y r a b _)⟩
  · rintro ⟨_, ⟨f, rfl, rfl⟩, k⟩
    exact ⟨_, rfl, (k.unique ⟨_, rfl, congrArg (C.arrow _ _) (D.move_split x y r a b f)⟩).symm⟩

lemma «over» {D' : Transport V g} (h : D.Parallel x y u v) (R : TransportMap D D' F) :
    D'.Parallel (F.closedPath x) (F.closedPath y) (R.mapArrow u) (R.mapArrow v) := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact ⟨_, rfl, congrArg (E.arrow _ _) (R.closedPath x y _).symm⟩

end Parallel

end Transport

namespace Transport

variable {p q : P}
variable (D : Transport W g) (x y : ClosedPath X g (fun _ => s) p q)

def transportId : Arrow C s := C.arrow x.lo x.hi (D.transportArrow x)

lemma src_transportId : (D.transportId x).src = x.lo := rfl

lemma tgt_transportId : (D.transportId x).tgt = x.hi := rfl

lemma grade_transportId : (D.transportId x).grade 0 := D.transportArrow_grade x

lemma route_transportId : (D.transportId x).Route x.lo x.hi := (D.transportId x).route

lemma transportId_const (p q : P) (x : ClosedTerm X True s) :
    D.transportId (TermPath.const p q x) = C.idArrow x :=
  congrArg (C.arrow _ _) (D.transportArrow_const ..)

lemma transportId_self (x : ClosedPath X g (fun _ => s) p p) :
    D.transportId x = C.idArrow x.lo :=
  congrArg (C.arrow _ _) (D.transportArrow_self ..)

lemma transportId_split (r : P) (a : DisjointWeights (x.atP r).profile) :
    D.transportId x = D.transportId (x.back r a) * D.transportId (x.front r a) :=
  (congrArg (C.arrow _ _) (D.transportArrow_split x r a)).trans (Interpretation.arrow_mul ..)

lemma transportId_cancel :
    D.transportId x.symm * D.transportId x = C.idArrow x.lo :=
  (D.transportId_split x.atStart q x.finish).symm.trans (D.transportId_self _)

lemma transportId_cancel' :
    D.transportId x * D.transportId x.symm = C.idArrow x.hi :=
  D.transportId_cancel x.symm

lemma transportId_parallel :
    D.Parallel (TermPath.const p q x.lo) x (C.idArrow x.lo) (D.transportId x) :=
  D.parallel (TermPath.const p q x.lo) x (C.one _)

lemma transportId_fill (m : Context X True s t) :
    D.transportId (MovingContext.fill (TermPath.const p q m) x) = W.applyContext m
      (D.transportId x) := by

  have h := (D.transportId_parallel x).apply (TermPath.const p q m)
  rw [W.applyContext_idArrow] at h
  exact (D.transportId_parallel _).unique h

lemma Parallel.balance {D : Transport W g} {x y : ClosedPath X g (fun _ => s) p q}
    {u v} (h : D.Parallel x y u v) :
    D.transportId y * u = v * D.transportId x := by
  obtain ⟨_, rfl, rfl⟩ := h
  rw [transportId, transportId, ← Interpretation.arrow_mul, ← Interpretation.arrow_mul,
      D.transportArrow_any]

lemma transportId_movingContext (m : MovingContext X g (fun _ => s) (fun _ => t) p q)
    (u : Arrow C s) :
    D.transportId (m.fill (TermPath.const p q u.tgt)) * W.applyContext m.lo u =
      W.applyContext m.hi u * D.transportId (m.fill (TermPath.const p q u.src)) :=
  ((Parallel.const D p q u).apply m).balance

open _root_.CategoryTheory in
lemma transportId_pull (j : Q ⟶ P) {l r : Q} (x : ClosedPath X g (fun _ => s) (j l) (j r)) :
    D.transportId (x.pull j) = D.transportId x :=
  congrArg (C.arrow _ _) (D.transportArrow_pull ..)

end Transport

lemma TransportMap.mapArrow_transportId {D : Transport W g} {D' : Transport V g}
    (R : TransportMap D D' F)
    {p q : P} (x : ClosedPath X g (fun _ => s) p q) :
    R.mapArrow (D.transportId x) = D'.transportId (F.closedPath x) :=
  congrArg (E.arrow _ _) (R.transportArrow ..)

namespace Transport

open _root_.CategoryTheory

variable {s : P → Site M} {a b : P} {l r : Q}

lemma parallel_square (D : Transport W g)
    (low high : ClosedPath X g s a b)
    (left : ClosedPath X g (fun _ => s a) l r)
    (right : ClosedPath X g (fun _ => s b) l r)
    {f : (z : P.prod Q) → ClosedTerm X g (s (Topology.Prism.left z))}
    (pp : TermPlot f)
    (lo : ∀ p, f (Topology.Prism.pair p l) = low.atP p)
    (hi : ∀ p, f (Topology.Prism.pair p r) = high.atP p)
    (hl : ∀ q, f (Topology.Prism.pair a q) = left.atP q)
    (hr : ∀ q, f (Topology.Prism.pair b q) = right.atP q) :
    D.Parallel low high (D.transportId left) (D.transportId right) := by
  let y :
      ClosedPath X g (fun z => s (Topology.Prism.left z)) (Topology.Prism.pair a l)
        (Topology.Prism.pair b r) :=
    ⟨f, pp, (lo a).symm ▸ low.start, (hi b).symm ▸ high.finish⟩
  let x :
      ClosedPath X g (fun z => s (Topology.Prism.left z)) (Topology.Prism.pair a l)
        (Topology.Prism.pair b r) :=
    low.pull (t := fun _ => noSites) (s := s) (Topology.Prism.fst P Q)
      (l := Topology.Prism.pair a l) (r := Topology.Prism.pair b r)

  have same {u : Site M} {k h : ClosedTerm X g u} {d e}
      (p : k = h) : k.valid d = h.valid e := by cases p; rfl
  have la : low.lo = left.lo := same ((lo a).symm.trans (hl l))
  have rb : low.hi = right.lo := same ((lo b).symm.trans (hr l))
  have bl : DisjointWeights (y.atP (Topology.Prism.pair b l)).profile :=
    (show y.atP (Topology.Prism.pair b l) = low.atP b from lo b).symm ▸ low.finish
  have path : D.Parallel x y (C.idArrow low.lo) (D.transportId right) := by
    refine (Parallel.split D x y (Topology.Prism.pair b l) low.finish bl).mpr
      ⟨C.idArrow low.hi, ?_, ?_⟩
    · apply (Parallel.pull_iff D (Topology.Prism.onLeft P l) (l := a) (r := b) ..).mp
      have e : ((y.front (Topology.Prism.pair b l) bl).pull (Topology.Prism.onLeft P l) :
          ClosedPath X g s a b) = low := TermPath.ext (funext lo)
      erw [e]
      exact Parallel.point D low
    · apply (Parallel.pull_iff D (Topology.Prism.onRight b Q) (l := l) (r := r) ..).mp
      have e : ((y.back (Topology.Prism.pair b l) bl).pull (Topology.Prism.onRight b Q) :
          ClosedPath X g (fun _ => s b) l r) = right := TermPath.ext (funext hr)
      erw [e]
      change D.Parallel (TermPath.const l r low.hi) _ _ _
      rw [rb]
      exact D.transportId_parallel right

  have ar : DisjointWeights (y.atP (Topology.Prism.pair a r)).profile :=
    (show y.atP (Topology.Prism.pair a r) = high.atP a from hi a).symm ▸ high.start
  obtain ⟨v, L, H⟩ := (Parallel.split D x y (Topology.Prism.pair a r) low.start ar).mp path
  have L' := (Parallel.pull_iff D (Topology.Prism.onRight a Q) (l := l) (r := r) ..).mpr L
  have e : ((y.front (Topology.Prism.pair a r) ar).pull (Topology.Prism.onRight a Q) :
      ClosedPath X g (fun _ => s a) l r) = left := TermPath.ext (funext hl)
  erw [e] at L'
  change D.Parallel (TermPath.const l r low.lo) left (C.idArrow low.lo) v at L'
  rw [la] at L'
  have H' := (Parallel.pull_iff D (Topology.Prism.onLeft P r) (l := a) (r := b) ..).mpr H
  have e : ((y.back (Topology.Prism.pair a r) ar).pull (Topology.Prism.onLeft P r) :
      ClosedPath X g s a b) = high := TermPath.ext (funext hi)
  erw [e] at H'
  rw [← L'.unique (D.transportId_parallel left)]
  exact H'

end Transport

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X Y : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N}
    {k : WeightedTangle.Site R}
  {p q : P} {C : Interpretation X} {W : FunctorialAction C}

section

variable {s : P → WeightedTangle.Site M} {t : P → WeightedTangle.Site N}
  {k : P → WeightedTangle.Site R}

def MovingContext.pre (m : MovingContext X g t s p q) (n : MovingContext X g k t p q) :
    MovingContext X g k s p q :=
  ⟨_, m.plot.pre n.plot, (Context.pre m.lo n.lo).disjointWeights,
      (Context.pre m.hi n.hi).disjointWeights⟩

lemma MovingContext.fill_pre (m : MovingContext X g t s p q) (n : MovingContext X g k t p q)
    (x : ClosedPath X g k p q) :
    (m.pre n).fill x = m.fill (n.fill x) :=
  TermPath.ext (funext fun i => Context.fill_pre (m.atP i) (n.atP i) (x.atP i))

end

namespace Transport

variable (D : Transport W g) (m : MovingContext X g (fun _ => t) (fun _ => s) p q)
    (u v : Arrow C t)

def carry : Arrow C s :=
  D.transportId (m.fill (TermPath.const p q u.tgt)) * W.applyContext m.lo u

lemma carry_eq :
    D.carry m u = D.transportId (m.fill (TermPath.const p q u.tgt)) * W.applyContext m.lo u := rfl

lemma carry_eq' :
    D.carry m u = W.applyContext m.hi u * D.transportId (m.fill (TermPath.const p q u.src)) :=
  D.transportId_movingContext m u

lemma grade_carry {u : Arrow C t} {d} (h : u.grade d) : (D.carry m u).grade d :=
  zero_add d ▸ Arrow.grade_mul (D.grade_transportId _) (W.grade_applyContext m.lo h)

lemma carry_transportId (x : ClosedPath X g (fun _ => t) p q) :
    D.carry m (D.transportId x) = D.transportId (m.fill x) := by
  have h := ((D.transportId_parallel x).apply m).balance
  rw [W.applyContext_idArrow] at h
  rw [D.carry_eq', D.src_transportId, ← h]
  exact Interpretation.mul_idArrow _

lemma carry_const (p q : P) (A : Context X True t s) :
    D.carry (TermPath.const p q A) u = W.applyContext A u := by
  change D.transportId (TermPath.const p q (A.fill u.tgt)) * W.applyContext A u = _
  rw [D.transportId_const]
  exact Interpretation.idArrow_mul _

lemma carry_mul (e : u.src = v.tgt) :
    D.carry m (u * v) = D.carry m u * W.applyContext m.lo v := by
  rw [carry_eq, W.applyContext_mul _ _ _ e, ← mul_assoc]
  rfl

lemma carry_mul' (e : u.src = v.tgt) :
    D.carry m (u * v) = W.applyContext m.hi u * D.carry m v := by
  rw [carry_eq', W.applyContext_mul _ _ _ e, mul_assoc, carry_eq' D m v]
  rfl

lemma carry_pre (n : MovingContext X g (fun _ => k) (fun _ => t) p q) (w : Arrow C k) :
    D.carry (m.pre n) w = D.carry m (D.carry n w) := by
  rw [D.carry_eq _ w, D.carry_eq n w, D.carry_mul _ _ _ rfl, D.carry_transportId,
    MovingContext.fill_pre, ← W.applyContext_pre]
  rfl

open _root_.CategoryTheory in
lemma carry_pull (j : Q ⟶ P) {l r : Q}
    (m : MovingContext X g (fun _ => t) (fun _ => s) (j l) (j r)) :
    D.carry (m.pull j) u = D.carry m u := by
  rw [carry_eq, carry_eq, ← D.transportId_pull j (l := l) (r := r)]
  rfl

lemma carry_split (e : u.src = v.tgt) (r : P) (a : DisjointWeights (m.atP r).profile) :
    D.carry m (u * v) = D.carry (m.back r a) u * D.carry (m.front r a) v := by
  let x := TermPath.const (g := g) p q v.tgt
  have hm : DisjointWeights ((m.fill x).atP r).profile :=
    Context.fill_disjointWeights _ _ a v.tgt.disjointWeights
  rw [D.carry_mul' m u v e, D.carry_eq m v, D.transportId_split _ r hm, D.carry_eq' _ u, e,
    mul_assoc, mul_assoc]
  rfl

end Transport

lemma Arrow.Route.carry {u : Arrow C t} {x y} (h : u.Route x y)
    (D : Transport W g) (m : MovingContext X g (fun _ => t) (fun _ => s) p q) :
    (D.carry m u).Route (Context.fill m.lo x) (Context.fill m.hi y) :=
  ⟨congrArg (Context.fill m.lo) h.1, congrArg (Context.fill m.hi) h.2⟩

lemma TransportMap.mapArrow_carry {E : Interpretation Y} {V : FunctorialAction E}
    {F : TermMap X Y g}
    {D : Transport W g} {D' : Transport V g}
    (T : TransportMap D D' F) (m : MovingContext X g (fun _ => t) (fun _ => s) p q)
    (m' : MovingContext Y g (fun _ => F.site t) (fun _ => F.site s) p q)
    (u : Arrow C t)
    (lo : F.context m.lo = m'.lo)
    (fill : F.closedPath (m.fill (TermPath.const p q u.tgt)) =
      m'.fill (TermPath.const p q (F.mapRegular u.tgt))) :
    T.mapArrow (D.carry m u) = D'.carry m' (T.mapArrow u) := by
  rw [D.carry_eq, D'.carry_eq, T.mapArrow_mul _ _ rfl, T.action, T.mapArrow_transportId, lo, fill]
  rfl

namespace Transport

variable (D : Transport W g)

open _root_.CategoryTheory in

/-- If two carried arms lie over a joint prism, reduce to the diagonal. -/
lemma carry_span {L R : Topology.Prism}
    {l₀ l₁ : L} {r₀ r₁ : R}
    (left : MovingContext X g (fun _ => t) (fun _ => s) l₀ l₁)
    (right : MovingContext X g (fun _ => t) (fun _ => s) r₀ r₁)
    (j : L ⟶ P) (k : R ⟶ P)
    (m : MovingContext X g (fun _ => t) (fun _ => s) (j l₀) (k r₁))
    (glue : j l₁ = k r₀)
    (hl : ∀ l, m.atP (j l) = left.atP l)
    (hr : ∀ r, m.atP (k r) = right.atP r)
    (u v : Arrow C t) (e : v.src = u.tgt) :
    D.carry m (v * u) = D.carry right v * D.carry left u := by
  have a : DisjointWeights (m.atP (j l₁)).profile := by rw [hl]; exact left.finish
  have b : DisjointWeights (m.atP (k r₀)).profile := by rwa [← glue]
  have l : left = (m.front _ a).pull j := TermPath.ext (funext fun x => (hl x).symm)
  have r : right = (m.back _ b).pull k := TermPath.ext (funext fun x => (hr x).symm)
  rw [D.carry_split m v u e _ a, l, r, D.carry_pull, D.carry_pull]
  have eq {x y : P} {a' : DisjointWeights (m.atP x).profile}
      {b' : DisjointWeights (m.atP y).profile} (h : x = y) :
      D.carry (m.back x a') v = D.carry (m.back y b') v := by cases h; rfl
  rw [eq (b' := b) glue]

lemma carry_square {a b : P} {l r : Q}
    (low high : MovingContext X g (fun _ => t) (fun _ => s) a b)
    (left right : MovingContext X g (fun _ => t) (fun _ => s) l r)
    {f : (z : P.prod Q) → Context X g t s}
    (pp : TermPlot f)
    (lo : ∀ p, f (Topology.Prism.pair p l) = low.atP p)
    (hi : ∀ p, f (Topology.Prism.pair p r) = high.atP p)
    (hl : ∀ q, f (Topology.Prism.pair a q) = left.atP q)
    (hr : ∀ q, f (Topology.Prism.pair b q) = right.atP q)
    (u v x y : Arrow C t)
    (e : y.src = u.tgt) (e' : v.src = x.tgt)
    (h : y * u = v * x) :
    D.carry right y * D.carry low u = D.carry high v * D.carry left x := by
  let m :
      MovingContext X g (fun _ => t) (fun _ => s) (Topology.Prism.pair a l)
        (Topology.Prism.pair b r) :=
    ⟨f, pp, by rw [lo]; exact low.start, by rw [hi]; exact high.finish⟩
  exact (D.carry_span low right (Topology.Prism.onLeft P l) (Topology.Prism.onRight b Q)
    m rfl lo hr _ _ e).symm.trans <|
    (congrArg (D.carry m) h).trans <|
      D.carry_span left high (Topology.Prism.onRight a Q) (Topology.Prism.onLeft P r)
        m rfl hl hi _ _ e'

end Transport

end

end OAI.Geometry.Skein.WeightedTangle
