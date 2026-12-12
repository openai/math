import Mathlib.Data.List.Basic

/-!
Classes of diagrams with signed boundary lists carry stacking and juxtaposition. Cups and caps
descend to dual pairs.
-/

namespace OAI.Geometry.Skein.PlanarQuotient

noncomputable section

universe u

structure BoundarySystem where
  Boundary : Type
  Juxtaposition : Type
  signs : Boundary → List Bool
  onto : Function.Surjective signs
  cat : Juxtaposition → Boundary → Boundary → Boundary
  rows (e p q) : signs (cat e p q) = signs p ++ signs q
  any : Juxtaposition

structure DiagramOperations extends BoundarySystem where
  Diagram : Boundary → Boundary → Type u
  Rel : ∀ {p q}, Diagram p q → Diagram p q → Prop
  Elementary : ∀ {p q}, Diagram p q → Prop
  identityOfEq : ∀ {p q}, signs p = signs q → Diagram p q
  stack : ∀ {p q r}, Diagram p q → Diagram q r → Diagram p r
  beside : ∀ (e) {p q r s}, Diagram p q → Diagram r s → Diagram (cat e p r) (cat e q s)

namespace DiagramOperations
variable (R : DiagramOperations) {p q p' q' : R.Boundary}

def atFeet (a : R.Diagram p q) (f : R.signs p = R.signs p') (g : R.signs q = R.signs q') :
    R.Diagram p' q' :=
  R.stack (R.identityOfEq f.symm) (R.stack a (R.identityOfEq g))

def Compares (a : R.Diagram p q) (b : R.Diagram p' q') : Prop :=
  ∃ (i j : R.Boundary) (f : R.signs p = R.signs i) (g : R.signs q = R.signs j)
    (f' : R.signs p' = R.signs i) (g' : R.signs q' = R.signs j),
    R.Rel (R.atFeet a f g) (R.atFeet b f' g')

end DiagramOperations

structure DiagramSystem extends DiagramOperations where
  equiv (p q) : Equivalence (Rel (p := p) (q := q))
  elementary_identityOfEq {p q} (f : signs p = signs q) : Elementary (identityOfEq f)
  elementary_stack {p q r} {a : Diagram p q} {b : Diagram q r} : Elementary a → Elementary b → Elementary (stack a b)
  elementary_beside (e) {p q r s} {a : Diagram p q} {b : Diagram r s} : Elementary a → Elementary b → Elementary (beside e a b)
  rel_stack {p q r} {a a' : Diagram p q} {b b' : Diagram q r} :
    Rel a a' → Rel b b' → Rel (stack a b) (stack a' b')
  rel_beside (e) {p q r s} {a a' : Diagram p q} {b b' : Diagram r s} :
    Rel a a' → Rel b b' → Rel (beside e a b) (beside e a' b')
  stack_identityOfEq {p q r} (f : signs p = signs q) (g : signs q = signs r) :
    Rel (stack (identityOfEq f) (identityOfEq g)) (identityOfEq (f.trans g))
  identityOfEq_stack {p q} (a : Diagram p q) : Rel (stack (identityOfEq (p := p) rfl) a) a
  stack_identityOfEq_end {p q} (a : Diagram p q) : Rel (stack a (identityOfEq (p := q) (q := q) rfl)) a
  stack_assoc {p q r s} (a : Diagram p q) (b : Diagram q r) (c : Diagram r s) :
    Rel (stack (stack a b) c) (stack a (stack b c))
  beside_identityOfEq (e) {p q r s} (f : signs p = signs q) (g : signs r = signs s) :
    Rel (beside e (identityOfEq f) (identityOfEq g)) (identityOfEq (by rw [rows, rows, f, g]))
  interchange (e) {p q r i j k} (a : Diagram p q) (b : Diagram i j)
      (c : Diagram q r) (d : Diagram j k) : Elementary b ∨ Elementary c →
    Rel (stack (beside e a b) (beside e c d)) (beside e (stack a c) (stack b d))
  beside_juxtaposition (e e') {p q r s} (a : Diagram p q) (b : Diagram r s) :
    toDiagramOperations.Compares (beside e a b) (beside e' a b)
  beside_left {p q} (a : Diagram p q) :
    ∃ (i : Boundary) (e : Juxtaposition), signs i = [] ∧
      toDiagramOperations.Compares (beside e (identityOfEq (p := i) (q := i) rfl) a) a
  beside_right {p q} (a : Diagram p q) :
    ∃ (i : Boundary) (e : Juxtaposition), signs i = [] ∧
      toDiagramOperations.Compares (beside e a (identityOfEq (p := i) (q := i) rfl)) a
  beside_assoc {p q r s i j} (a : Diagram p q) (b : Diagram r s) (c : Diagram i j) :
    ∃ e f g h, toDiagramOperations.Compares (beside e (beside f a b) c) (beside g a (beside h b c))

namespace DiagramSystem
variable (R : DiagramSystem) {p q r s p' q' r' s' : R.Boundary}

lemma self (a : R.Diagram p q) : R.Rel a a := (R.equiv ..).refl _

lemma symm {a b : R.Diagram p q} : R.Rel a b → R.Rel b a := (R.equiv ..).symm

lemma tr {a b c : R.Diagram p q} : R.Rel a b → R.Rel b c → R.Rel a c := (R.equiv ..).trans

lemma transport {a b : R.Diagram p q} (h : R.Rel a b) (f : R.signs p = R.signs p')
    (g : R.signs q = R.signs q') :
    R.Rel (R.atFeet a f g) (R.atFeet b f g) :=
  R.rel_stack (R.self _) (R.rel_stack h (R.self _))

lemma transport_cat (a : R.Diagram p q) (f : R.signs p = R.signs r) (g : R.signs q = R.signs s)
    (f' : R.signs r = R.signs p') (g' : R.signs s = R.signs q') :
    R.Rel (R.atFeet (R.atFeet a f g) f' g') (R.atFeet a (f.trans f') (g.trans g')) := by
  unfold DiagramOperations.atFeet
  apply R.tr (R.rel_stack (R.self _) (R.stack_assoc ..))
  apply R.tr (R.symm (R.stack_assoc ..))
  exact R.rel_stack (R.stack_identityOfEq ..) <| R.tr (R.stack_assoc ..) (R.rel_stack (R.self _) (R.stack_identityOfEq ..))

lemma transport_id (a : R.Diagram p q) :
    R.Rel (R.atFeet a rfl rfl) a :=
  R.tr (R.identityOfEq_stack _) (R.stack_identityOfEq_end a)

structure BasedDiagram where
  one : R.Boundary
  two : R.Boundary
  a : R.Diagram one two

lemma source_eq {a : R.Diagram p q} {b : R.Diagram p' q'} :
    R.Compares a b → R.signs p = R.signs p'
  | ⟨_,_,f,_,f',_,_⟩ => f.trans f'.symm

lemma target_eq {a : R.Diagram p q} {b : R.Diagram p' q'} :
    R.Compares a b → R.signs q = R.signs q'
  | ⟨_,_,_,g,_,g',_⟩ => g.trans g'.symm

lemma compare {a : R.Diagram p q} {b : R.Diagram p' q'} (h : R.Compares a b)
    (f : R.signs p = R.signs r) (g : R.signs q = R.signs s)
    (f' : R.signs p' = R.signs r) (g' : R.signs q' = R.signs s) :
    R.Rel (R.atFeet a f g) (R.atFeet b f' g') := by
  obtain ⟨_, _, f₀, g₀, _, _, h⟩ := h
  exact R.tr (R.symm (R.transport_cat ..)) <| R.tr
    (R.transport h (f₀.symm.trans f) (g₀.symm.trans g)) (R.transport_cat ..)

def setoid : Setoid R.BasedDiagram where
  r a b := R.Compares a.a b.a
  iseqv := {
    refl _ := ⟨_, _, rfl, rfl, rfl, rfl, R.self _⟩
    symm := by
      rintro a b ⟨_, _, _, _, _, _, h⟩
      exact ⟨_, _, _, _, _, _, R.symm h⟩
    trans := fun h g => ⟨_, _, R.source_eq h, R.target_eq h, (R.source_eq g).symm, (R.target_eq g).symm,
      R.tr (R.compare h _ _ rfl rfl) (R.compare g ..)⟩
  }

def Class := Quotient R.setoid

def mkClass (a : R.Diagram p q) : R.Class := Quotient.mk _ ⟨p, q, a⟩

def Class.source {R : DiagramSystem} : R.Class → List Bool :=
  Quotient.lift (fun a => R.signs a.one) fun _ _ => R.source_eq

def Class.target {R : DiagramSystem} : R.Class → List Bool :=
  Quotient.lift (fun a => R.signs a.two) fun _ _ => R.target_eq

@[simp] lemma source_mkClass (a : R.Diagram p q) : (R.mkClass a).source = R.signs p := rfl

@[simp] lemma target_mkClass (a : R.Diagram p q) : (R.mkClass a).target = R.signs q := rfl

lemma realize (u : R.Class) : ∃ (p q : R.Boundary) (a : R.Diagram p q), R.mkClass a = u := by
  obtain ⟨⟨p, q, a⟩, rfl⟩ := Quotient.exists_rep u
  exact ⟨p, q, a, rfl⟩

lemma sound {a : R.Diagram p q} {b : R.Diagram p' q'} (h : R.Compares a b) :
    R.mkClass a = R.mkClass b := Quotient.sound h

lemma mkClass_eq {a b : R.Diagram p q} :
    R.mkClass a = R.mkClass b ↔ R.Rel a b := by
  constructor
  · intro h
    exact R.tr (R.symm (R.transport_id _)) <| R.tr
      (R.compare (show R.Compares a b from Quotient.exact h) rfl rfl rfl rfl)
      (R.transport_id b)
  · intro h
    exact R.sound ⟨_, _, rfl, rfl, rfl, rfl, R.transport h ..⟩

@[simp] lemma mkClass_transport (a : R.Diagram p q) (f : R.signs p = R.signs p')
    (g : R.signs q = R.signs q') :
    R.mkClass (R.atFeet a f g) = R.mkClass a :=
  R.sound ⟨_, _, rfl, rfl, f, g, R.transport_id _⟩

lemma reread (u : R.Class) (f : u.source = R.signs p) (g : u.target = R.signs q) :
    ∃ a : R.Diagram p q, R.mkClass a = u := by
  obtain ⟨_, _, a, rfl⟩ := R.realize u
  exact ⟨_, R.mkClass_transport a f g⟩

lemma chain {u v : R.Class} (h : u.target = v.source) :
    ∃ (p q r : R.Boundary) (a : R.Diagram p q) (b : R.Diagram q r),
      R.mkClass a = u ∧ R.mkClass b = v := by
  obtain ⟨p, q, a, rfl⟩ := R.realize u
  obtain ⟨r, hr⟩ := R.onto v.target
  obtain ⟨b, hb⟩ := R.reread v h.symm hr.symm
  exact ⟨_, _, _, a, b, rfl, hb⟩

def id (w : List Bool) : R.Class :=
  let p := (R.onto w).choose
  R.mkClass (R.identityOfEq (p := p) (q := p) rfl)

@[simp] lemma source_id (w : List Bool) : (R.id w).source = w := (R.onto w).choose_spec

@[simp] lemma target_id (w : List Bool) : (R.id w).target = w := (R.onto w).choose_spec

@[simp] lemma mkClass_identityOfEq (f : R.signs p = R.signs q) :
    R.mkClass (R.identityOfEq f) = R.id (R.signs p) := by
  unfold id
  have g := (R.onto (R.signs p)).choose_spec.symm
  rw [← R.mkClass_transport (R.identityOfEq f) g (f.symm.trans g)]
  exact R.mkClass_eq.mpr (R.tr (R.rel_stack (R.self _) (R.stack_identityOfEq ..))
      (R.stack_identityOfEq ..))

lemma transport_stack (a : R.Diagram p q) (b : R.Diagram q r)
    (f : R.signs p = R.signs p') (g : R.signs q = R.signs q') (h : R.signs r = R.signs r') :
    R.Rel (R.stack (R.atFeet a f g) (R.atFeet b g h)) (R.atFeet (R.stack a b) f h) := by
  unfold DiagramOperations.atFeet
  apply R.tr (R.stack_assoc ..)
  apply R.rel_stack (R.self _)
  apply R.tr (R.stack_assoc ..)
  apply R.tr _ (R.symm (R.stack_assoc ..))
  apply R.rel_stack (R.self _)
  exact R.tr (R.symm (R.stack_assoc ..)) <| R.tr
    (R.rel_stack (R.stack_identityOfEq ..) (R.self _)) (R.identityOfEq_stack _)

lemma transport_beside (e) (a : R.Diagram p q) (b : R.Diagram r s)
    (f : R.signs p = R.signs p') (g : R.signs q = R.signs q')
    (h : R.signs r = R.signs r') (k : R.signs s = R.signs s') :
    R.Rel (R.beside e (R.atFeet a f g) (R.atFeet b h k)) (R.atFeet (R.beside e a b)
      (by rw [R.rows, R.rows, f, h]) (by rw [R.rows, R.rows, g, k])) := by
  unfold DiagramOperations.atFeet
  apply R.tr (R.symm (R.interchange _ _ _ _ _ (.inl (R.elementary_identityOfEq _))))
  apply R.rel_stack (R.beside_identityOfEq ..)
  exact R.tr (R.symm (R.interchange _ _ _ _ _ (.inr (R.elementary_identityOfEq _)))) <|
    R.rel_stack (R.self _) (R.beside_identityOfEq ..)

lemma induce_stack (u v : R.Class) : ∃ z : R.Class,
    (∀ {p q r} (a : R.Diagram p q) (b : R.Diagram q r),
      R.mkClass a = u → R.mkClass b = v → R.mkClass (R.stack a b) = z) ∧
    (u.target ≠ v.source → z = u) := by
  by_cases h : u.target = v.source
  · obtain ⟨p, q, r, a, b, rfl, rfl⟩ := R.chain h
    refine ⟨R.mkClass (R.stack a b), ?_, fun k => (k h).elim⟩
    intro p' q' r' c d hc hd
    have f := congrArg Class.source hc
    have g := congrArg Class.target hc
    have h := congrArg Class.target hd
    rw [← R.mkClass_transport (R.stack c d) f h]
    exact R.mkClass_eq.mpr <| R.tr (R.symm (R.transport_stack c d f g h)) <|
      R.rel_stack (R.mkClass_eq.mp ((R.mkClass_transport ..).trans hc))
        (R.mkClass_eq.mp ((R.mkClass_transport ..).trans hd))
  · refine ⟨u, ?_, fun _ => rfl⟩
    rintro _ _ _ _ _ rfl rfl
    exact (h rfl).elim

def Class.comp {R : DiagramSystem} (u v : R.Class) := (R.induce_stack u v).choose

lemma comp_miss {u v : R.Class} : u.target ≠ v.source → u.comp v = u :=
  (R.induce_stack _ _).choose_spec.2

@[simp] lemma mkClass_stack (a : R.Diagram p q) (b : R.Diagram q r) :
    R.mkClass (R.stack a b) = (R.mkClass a).comp (R.mkClass b) :=
  (R.induce_stack _ _).choose_spec.1 _ _ rfl rfl

lemma induce_beside (u v : R.Class) : ∃ z : R.Class,
    ∀ (e) {p q r s} (a : R.Diagram p q) (b : R.Diagram r s),
      R.mkClass a = u → R.mkClass b = v → R.mkClass (R.beside e a b) = z := by
  obtain ⟨p, q, a, rfl⟩ := R.realize u
  obtain ⟨r, s, b, rfl⟩ := R.realize v
  refine ⟨R.mkClass (R.beside R.any a b), ?_⟩
  intro e p' q' r' s' c d hc hd
  have f := congrArg Class.source hc
  have g := congrArg Class.target hc
  have h := congrArg Class.source hd
  have k := congrArg Class.target hd
  trans R.mkClass (R.beside e a b)
  · have t := R.mkClass_eq.mpr (R.transport_beside e c d f g h k)
    rw [mkClass_transport] at t
    rw [← t]
    exact R.mkClass_eq.mpr <| R.rel_beside _
      (R.mkClass_eq.mp ((R.mkClass_transport ..).trans hc))
      (R.mkClass_eq.mp ((R.mkClass_transport ..).trans hd))
  · exact R.sound (R.beside_juxtaposition ..)

def Class.tensor {R : DiagramSystem} (u v : R.Class) := (R.induce_beside u v).choose

@[simp] lemma mkClass_beside (e) (a : R.Diagram p q) (b : R.Diagram r s) :
    R.mkClass (R.beside e a b) = (R.mkClass a).tensor (R.mkClass b) :=
  (R.induce_beside _ _).choose_spec _ _ _ rfl rfl

/-- Harmless interchange corner. -/
def Class.HasElementaryRep {R : DiagramSystem} (u : R.Class) : Prop :=
  ∃ p q, ∃ a : R.Diagram p q, R.Elementary a ∧ R.mkClass a = u

lemma hasElementaryRep {a : R.Diagram p q} (h : R.Elementary a) : (R.mkClass a).HasElementaryRep :=
  ⟨_, _, a, h, rfl⟩

lemma chain' {u v : R.Class} (h : u.target = v.source) :
    ∃ (p q r : R.Boundary) (a : R.Diagram p q) (b : R.Diagram q r),
      R.mkClass a = u ∧ R.mkClass b = v ∧ (u.HasElementaryRep → R.Elementary a) ∧
        (v.HasElementaryRep → R.Elementary b) := by
  have get (w : R.Class) :
      ∃ p q, ∃ a : R.Diagram p q, R.mkClass a = w ∧ (w.HasElementaryRep → R.Elementary a) := by
    by_cases g : w.HasElementaryRep
    · obtain ⟨_, _, a, ha, rfl⟩ := g
      exact ⟨_, _, a, rfl, fun _ => ha⟩
    · obtain ⟨_, _, a, rfl⟩ := R.realize w
      exact ⟨_, _, a, rfl, fun k => (g k).elim⟩
  obtain ⟨p, q, a, rfl, ha⟩ := get u
  obtain ⟨_, r, b, rfl, hb⟩ := get v
  exact ⟨p, q, r, a, R.atFeet b h.symm rfl, rfl, R.mkClass_transport .., ha,
    fun k => R.elementary_stack (R.elementary_identityOfEq _) (R.elementary_stack (hb k) (R.elementary_identityOfEq _))⟩

@[simp] lemma hasElementaryRep_id (w : List Bool) : (R.id w).HasElementaryRep :=
  R.hasElementaryRep (R.elementary_identityOfEq _)

@[simp] lemma hasElementaryRep_tensor {u v : R.Class} (a : u.HasElementaryRep)
    (b : v.HasElementaryRep) :
    (u.tensor v).HasElementaryRep := by
  obtain ⟨_, _, _, x, rfl⟩ := a
  obtain ⟨_, _, _, y, rfl⟩ := b
  rw [← R.mkClass_beside R.any]
  exact R.hasElementaryRep (R.elementary_beside _ x y)

@[simp] lemma source_comp (u v : R.Class) : (u.comp v).source = u.source := by
  by_cases h : u.target = v.source
  · obtain ⟨_, _, _, _, _, rfl, rfl⟩ := R.chain h
    rw [← mkClass_stack]
    rfl
  · rw [R.comp_miss h]

@[simp] lemma target_comp (u v : R.Class) (h : u.target = v.source) :
    (u.comp v).target = v.target := by
  obtain ⟨_, _, _, _, _, rfl, rfl⟩ := R.chain h
  rw [← mkClass_stack]
  rfl

@[simp] lemma source_tensor (u v : R.Class) : (u.tensor v).source = u.source ++ v.source := by
  obtain ⟨_, _, _, rfl⟩ := R.realize u
  obtain ⟨_, _, _, rfl⟩ := R.realize v
  rw [← R.mkClass_beside R.any]
  exact R.rows ..

@[simp] lemma target_tensor (u v : R.Class) : (u.tensor v).target = u.target ++ v.target := by
  obtain ⟨_, _, _, rfl⟩ := R.realize u
  obtain ⟨_, _, _, rfl⟩ := R.realize v
  rw [← R.mkClass_beside R.any]
  exact R.rows ..

lemma comp_assoc (u v w : R.Class) (h : u.target = v.source) :
    (u.comp v).comp w = u.comp (v.comp w) := by
  by_cases i : v.target = w.source
  · obtain ⟨_, _, _, a, b, rfl, rfl⟩ := R.chain h
    obtain ⟨_, g⟩ := R.onto w.target
    obtain ⟨c, rfl⟩ := R.reread w i.symm g.symm
    simpa only [mkClass_stack] using R.mkClass_eq.mpr (R.stack_assoc a b c)
  · rw [R.comp_miss i, R.comp_miss ((R.target_comp _ _ h).trans_ne i)]

lemma tensor_assoc (u v w : R.Class) : (u.tensor v).tensor w = u.tensor (v.tensor w) := by
  obtain ⟨_, _, a, rfl⟩ := R.realize u
  obtain ⟨_, _, b, rfl⟩ := R.realize v
  obtain ⟨_, _, c, rfl⟩ := R.realize w
  obtain ⟨_, _, _, _, h⟩ := R.beside_assoc a b c
  simpa only [mkClass_beside] using R.sound h

lemma cross (u v w z : R.Class) (h : u.target = w.source) (k : v.target = z.source)
    (m : v.HasElementaryRep ∨ w.HasElementaryRep) :
    (u.tensor v).comp (w.tensor z) = (u.comp w).tensor (v.comp z) := by
  obtain ⟨_, _, _, a, c, rfl, rfl, _, hc⟩ := R.chain' h
  obtain ⟨_, _, _, b, d, rfl, rfl, hb, _⟩ := R.chain' k
  simpa only [mkClass_stack, mkClass_beside] using
    R.mkClass_eq.mpr (R.interchange R.any a b c d (m.imp hb hc))

@[simp] lemma id_comp (w) (u : R.Class) (h : w = u.source) :
    (R.id w).comp u = u := by
  subst w
  obtain ⟨_, _, a, rfl⟩ := R.realize u
  simpa only [mkClass_stack, mkClass_identityOfEq, source_mkClass] using R.mkClass_eq.mpr
    (R.identityOfEq_stack a)

@[simp] lemma comp_id (u : R.Class) (w) : u.comp (R.id w) = u := by
  by_cases h : u.target = w
  · subst w
    obtain ⟨_, _, a, rfl⟩ := R.realize u
    simpa only [mkClass_stack, mkClass_identityOfEq, target_mkClass] using R.mkClass_eq.mpr
      (R.stack_identityOfEq_end a)
  · apply R.comp_miss
    simpa

@[simp] lemma nil_tensor (u : R.Class) : (R.id []).tensor u = u := by
  obtain ⟨_, _, a, rfl⟩ := R.realize u
  obtain ⟨_, _, g, h⟩ := R.beside_left a
  simpa only [mkClass_beside, mkClass_identityOfEq, g] using R.sound h

@[simp] lemma tensor_nil (u : R.Class) : u.tensor (R.id []) = u := by
  obtain ⟨_, _, a, rfl⟩ := R.realize u
  obtain ⟨_, _, g, h⟩ := R.beside_right a
  simpa only [mkClass_beside, mkClass_identityOfEq, g] using R.sound h

@[simp] lemma tensor_id (w v) :
    (R.id w).tensor (R.id v) = R.id (w ++ v) := by
  obtain ⟨p, rfl⟩ := R.onto w
  obtain ⟨r, rfl⟩ := R.onto v
  simpa only [mkClass_beside, mkClass_identityOfEq, R.rows] using
    R.mkClass_eq.mpr (R.beside_identityOfEq R.any (p := p) (q := p) (r := r) (s := r) rfl rfl)

end DiagramSystem

end

end OAI.Geometry.Skein.PlanarQuotient

namespace OAI.Geometry.Skein.PlanarQuotient

noncomputable section

namespace DiagramSystem

local infixr:68 " ⋋ " => Class.comp
local infixr:70 " ⋓ " => Class.tensor

structure DualPair (R : DiagramSystem) (b : Bool) where
  cup : R.Class
  cap : R.Class
  source_cup : cup.source = []
  target_cup : cup.target = [!b, b]
  source_cap : cap.source = [b, !b]
  target_cap : cap.target = []
  hasElementaryRep_cup : cup.HasElementaryRep
  hasElementaryRep_cap : cap.HasElementaryRep
  right_triangle : R.id [b] ⋓ cup ⋋ cap ⋓ R.id [b] = R.id [b]
  left_triangle : cup ⋓ R.id [!b] ⋋ R.id [!b] ⋓ cap = R.id [!b]

attribute [simp] DualPair.source_cup DualPair.target_cup DualPair.source_cap DualPair.target_cap
attribute [simp] DualPair.hasElementaryRep_cup DualPair.hasElementaryRep_cap DualPair.right_triangle
  DualPair.left_triangle

namespace DualPair
variable {R : DiagramSystem} {b : Bool} (c : R.DualPair b)

def bend (w : List Bool) (x : R.Class) :=
  c.cup ⋓ R.id w ⋋ R.id [!b] ⋓ x

def unbend (e : List Bool) (y : R.Class) :=
  R.id [b] ⋓ y ⋋ c.cap ⋓ R.id e

theorem id_tensor_comp (R : DiagramSystem) (w) (x y : R.Class) (h : x.target = y.source) :
    R.id w ⋓ (x ⋋ y) = R.id w ⋓ x ⋋ R.id w ⋓ y := by
  rw [R.cross _ _ _ _ (by simp) h (by simp), R.comp_id]

variable (w e : List Bool)

theorem unbend_bend (x : R.Class) (hw : x.source = b :: w) (he : x.target = e) :
    c.unbend e (c.bend w x) = x := by
  have slide : (R.id [b] ⋓ R.id [!b]) ⋓ x ⋋ c.cap ⋓ R.id e =
      c.cap ⋓ (R.id [b] ⋓ R.id w) ⋋ x := by
    trans c.cap ⋓ x
    · rw [R.cross _ _ _ _ (by simp) (by simp [he]) (by simp)]
      simp
    · conv => rhs; rhs; rw [← R.nil_tensor x]
      rw [R.cross _ _ _ _ (by simp) (by simp [hw]) (by simp)]
      simp [hw]
  unfold unbend bend
  rw [id_tensor_comp _ _ _ _ (by simp [hw])]
  rw [R.comp_assoc _ _ _ (by simp [hw]), ← R.tensor_assoc _ _ x, slide]
  rw [← R.comp_assoc _ _ _ (by simp), ← R.tensor_assoc, ← R.tensor_assoc]
  rw [R.cross _ _ _ _ (by simp) (by simp) (by simp)]
  simp [hw]

theorem bend_unbend (y : R.Class) (hw : y.source = w) (he : y.target = (!b) :: e) :
    c.bend w (c.unbend e y) = y := by
  have slide : c.cup ⋓ R.id w ⋋ (R.id [!b] ⋓ R.id [b]) ⋓ y =
      y ⋋ c.cup ⋓ (R.id [!b] ⋓ R.id e) := by
    trans c.cup ⋓ y
    · rw [R.cross _ _ _ _ (by simp) (by simp [hw]) (by simp)]
      simp [hw]
    · conv => rhs; lhs; rw [← R.nil_tensor y]
      rw [R.cross _ _ _ _ (by simp) (by simp [he]) (by simp)]
      simp
  unfold unbend bend
  rw [id_tensor_comp _ _ _ _ (by simp [he])]
  rw [← R.comp_assoc _ _ _ (by simp [hw]), ← R.tensor_assoc _ _ y, slide]
  rw [R.comp_assoc _ _ _ (by simp [he]), ← R.tensor_assoc, ← R.tensor_assoc]
  rw [R.cross _ _ _ _ (by simp) (by simp) (by simp)]
  simp

end DualPair

structure Comparison (R S : DiagramSystem) where
  imageClass : ∀ {p q}, R.Diagram p q → S.Class
  source {p q} (a : R.Diagram p q) : (imageClass a).source = R.signs p
  target {p q} (a : R.Diagram p q) : (imageClass a).target = R.signs q
  hasElementaryRep {p q} {a : R.Diagram p q} : R.Elementary a → (imageClass a).HasElementaryRep
  rel {p q} {a b : R.Diagram p q} : R.Rel a b → imageClass a = imageClass b
  identityOfEq {p q} (h : R.signs p = R.signs q) : imageClass (R.identityOfEq h) = S.id (R.signs p)
  stack {p q r} (a : R.Diagram p q) (b : R.Diagram q r) :
    imageClass (R.stack a b) = imageClass a ⋋ imageClass b
  beside {p q r s} (a : R.Diagram p q) (b : R.Diagram r s) :
    ∃ e, imageClass (R.beside e a b) = imageClass a ⋓ imageClass b

namespace Comparison
variable {R S : DiagramSystem} (F : Comparison R S)

theorem transport {p q p' q'} (a : R.Diagram p q) (f : R.signs p = R.signs p')
    (g : R.signs q = R.signs q') : F.imageClass (R.atFeet a f g) = F.imageClass a := by
  simp [DiagramOperations.atFeet, F.stack, F.identityOfEq, F.source, f]

def map : R.Class → S.Class :=
  Quotient.lift (fun a => F.imageClass a.a) (by
    rintro _ _ ⟨_, _, _, _, _, _, he⟩
    simpa only [F.transport] using F.rel he)

@[simp] lemma map_mkClass {p q} (a : R.Diagram p q) : F.map (R.mkClass a) = F.imageClass a := rfl

@[simp] lemma source_map (u : R.Class) : (F.map u).source = u.source := by
  obtain ⟨_, _, a, rfl⟩ := R.realize u
  exact F.source a

@[simp] lemma target_map (u : R.Class) : (F.map u).target = u.target := by
  obtain ⟨_, _, a, rfl⟩ := R.realize u
  exact F.target a

@[simp] lemma hasElementaryRep_map (u : R.Class) (h : u.HasElementaryRep) :
    (F.map u).HasElementaryRep := by
  obtain ⟨_, _, _, ha, rfl⟩ := h
  exact F.hasElementaryRep ha

@[simp] lemma map_id (w : List Bool) : F.map (R.id w) = S.id w := by
  obtain ⟨p, rfl⟩ := R.onto w
  rw [← R.mkClass_identityOfEq (p := p) (q := p) rfl, map_mkClass, F.identityOfEq]

@[simp] lemma map_comp (u v : R.Class) : F.map (u ⋋ v) = F.map u ⋋ F.map v := by
  by_cases h : u.target = v.source
  · obtain ⟨_, _, _, a, b, rfl, rfl⟩ := R.chain h
    rw [← R.mkClass_stack]
    exact F.stack a b
  · rw [R.comp_miss h, S.comp_miss (by simpa using h)]

@[simp] lemma map_tensor (u v : R.Class) : F.map (u ⋓ v) = F.map u ⋓ F.map v := by
  obtain ⟨_, _, a, rfl⟩ := R.realize u
  obtain ⟨_, _, b, rfl⟩ := R.realize v
  obtain ⟨e, h⟩ := F.beside a b
  rw [← R.mkClass_beside e]
  exact h

def dualPair {b : Bool} (c : R.DualPair b) : S.DualPair b where
  cup := F.map c.cup
  cap := F.map c.cap
  source_cup := by simp
  target_cup := by simp
  source_cap := by simp
  target_cap := by simp
  hasElementaryRep_cup := by simp
  hasElementaryRep_cap := by simp
  left_triangle := by simpa only [map_id,map_tensor,map_comp] using congrArg F.map c.left_triangle
  right_triangle := by simpa only [map_id,map_tensor,map_comp] using congrArg F.map c.right_triangle

end Comparison
end DiagramSystem

end

end OAI.Geometry.Skein.PlanarQuotient
