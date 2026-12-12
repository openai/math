import OAI.CategoryTheory.DG.CoherentSections.Gluing

/-!
A section system transports entries along arrows and assembles morphisms from slot data. Maps of
systems allow a choice of variance.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe w w' w'' v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections
open BarGluing

section Hearing

variable {A : DG.DGCat} {X : Cochain}

def InducedByHomology (f : GrassmannH X → BundledGrassmannHom A) : Prop :=
  ∃ (x y : A.Obj) (k : Morita.CohomologyMap X (A.homComplex x y)),
    ∀ v, f v = BundledGrassmannHom.put (GrassmannH.map k v)

/-- A constant, degree-zero family. -/
def ConstantDegreeZero {S : Type u} (f : S → BundledGrassmannHom A) : Prop :=
  ∃ m : BundledGrassmannHom A, m.Homogeneous 0 ∧ ∀ s, f s = m

end Hearing

structure SectionSystem (J : Type u) [Category.{v} J] [HasProjections J] where
  dgFiber : J → DG.DGCat
  activeMap {x y : J} {f : x ⟶ y} (h : Active f) : dgFiber x ⟶ dgFiber y
  activeMap_id (x : J) : activeMap (Active.id x) = 𝟙 _
  activeMap_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
    (h : Active f) (k : Active g) :
    activeMap (h.comp k) = activeMap h ≫ activeMap k

  LiftedObject (x : J) : Type w
  objectVal {x : J} : LiftedObject x → (dgFiber x).Obj
  push {x y : J} (e : LiftedObject x) (f : x ⟶ y) : LiftedObject y
  push_id {x : J} (e : LiftedObject x) : push e (𝟙 x) = e
  push_comp {x y z : J} (e : LiftedObject x) (f : x ⟶ y) (g : y ⟶ z) :
    push e (f ≫ g) = push (push e f) g
  push_objectVal {x y : J} (e : LiftedObject x) {f : x ⟶ y} (h : Active f) :
    objectVal (push e f) = (activeMap h).obj (objectVal e)

  LiftedArrow (x : J) : Type w
  src {x : J} : LiftedArrow x → LiftedObject x
  dst {x : J} : LiftedArrow x → LiftedObject x
  arrowVal {x : J} : LiftedArrow x → BundledGrassmannHom (dgFiber x)
  arrowVal_src {x : J} (s : LiftedArrow x) : (arrowVal s).src = objectVal (src s)
  arrowVal_dst {x : J} (s : LiftedArrow x) : (arrowVal s).dst = objectVal (dst s)

  send {x y : J} (s : LiftedArrow x) (f : x ⟶ y) : LiftedArrow y
  send_src {x y : J} (s : LiftedArrow x) (f : x ⟶ y) : src (send s f) = push (src s) f
  send_dst {x y : J} (s : LiftedArrow x) (f : x ⟶ y) : dst (send s f) = push (dst s) f
  send_id {x : J} (s : LiftedArrow x) : send s (𝟙 x) = s
  send_comp {x y z : J} (s : LiftedArrow x) (f : x ⟶ y) (g : y ⟶ z) :
    send s (f ≫ g) = send (send s f) g

  send_arrowVal {x y : J} (s : LiftedArrow x) {f : x ⟶ y} (h : Active f) :
    arrowVal (send s f) = (arrowVal s).map (activeMap h)
  blank {x : J} (s : LiftedArrow x) (e : IsEmpty (Slot x)) :
    arrowVal s = .one (objectVal (src s))
  refl_exists {x : J} (e : LiftedObject x) :
    ∃ s : LiftedArrow x, src s = e ∧ dst s = e ∧
      ∀ {y : J} (f : x ⟶ y), arrowVal (send s f) = .one (objectVal (push e f))
  compose_exists {x : J} (s t : LiftedArrow x) (h : dst s = src t) :
    ∃ u : LiftedArrow x, src u = src s ∧ dst u = dst t ∧
      ∀ {y : J} (f : x ⟶ y), arrowVal (send u f) = (arrowVal (send s f)).compTotal (arrowVal (send t f))

  liftObjects {x : J} (L : ∀ p : UnaryProjection x, (dgFiber p.obj).Obj) :
    ∃ e : LiftedObject x, ∀ p : UnaryProjection x, objectVal (push e p.map) = L p
  liftArrows {x : J} (e e' : LiftedObject x) (L : ∀ p : UnaryProjection x, BundledGrassmannHom (dgFiber p.obj))
    (hs : ∀ p, (L p).src = objectVal (push e p.map))
    (hd : ∀ p, (L p).dst = objectVal (push e' p.map)) :
    ∃ s : LiftedArrow x, src s = e ∧ dst s = e' ∧ ∀ p, arrowVal (send s p.map) = L p
  liftedArrow_ext {x : J} (s t : LiftedArrow x) (hs : src s = src t) (hd : dst s = dst t)
    (he : ∀ p : UnaryProjection x, arrowVal (send s p.map) = arrowVal (send t p.map)) :
    s = t

  homogeneous {x : J} (s : LiftedArrow x)
    (h : ∀ p : UnaryProjection x, (arrowVal (send s p.map)).Homogeneous 0) : (arrowVal s).Homogeneous 0
  inducedByHomology {x : J} (e e' : LiftedObject x) {X : Cochain} (s : GrassmannH X → LiftedArrow x)
    (hs : ∀ v, src (s v) = e) (hd : ∀ v, dst (s v) = e')
    (p : UnaryProjection x)
    (ha : InducedByHomology (fun v => arrowVal (send (s v) p.map)))
    (hi : ∀ q : UnaryProjection x, q ≠ p → ConstantDegreeZero (fun v => arrowVal (send (s v) q.map))) :
    InducedByHomology (fun v => arrowVal (s v))

section DGVariance

def variance : Bool → DG.DGCat ⥤ DG.DGCat
  | false => 𝟭 DG.DGCat
  | true => DGCat.opp

instance varianceBraided : ∀ r, (variance r).Braided
  | false => inferInstanceAs (𝟭 DG.DGCat).Braided
  | true => inferInstanceAs DGCat.opp.Braided

def orientObj (r : Bool) {A : DG.DGCat} :
    ((variance r).obj A).Obj → A.Obj :=
  match r with
  | false => id
  | true => id

def orientArrow (r : Bool) {A : DG.DGCat} :
    BundledGrassmannHom ((variance r).obj A) → BundledGrassmannHom A :=
  match r with
  | false => id
  | true => fun u => ⟨u.dst,u.src,u.val⟩

def chooseDirection {S : Sort u} (r : Bool) (x y : S) : S :=
  match r with
  | false => x
  | true => y

end DGVariance

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]

structure SystemMap (r : Bool) (T : J ⥤ K)
    (L : SectionSystem.{w} J) (R : SectionSystem.{w'} K) where
  preservesSlots : PreservesSlots T
  app (x : J) : L.dgFiber x ⟶ (variance r).obj (R.dgFiber (T.obj x))
  natural {x y : J} {f : x ⟶ y} (h : Active f) :
    L.activeMap h ≫ app y = app x ≫ (variance r).map (R.activeMap (preservesSlots.active h))

  castLiftedObject {x : J} : L.LiftedObject x → R.LiftedObject (T.obj x)
  cast_push {x y : J} (e : L.LiftedObject x) (f : x ⟶ y) :
    castLiftedObject (L.push e f) = R.push (castLiftedObject e) (T.map f)
  cast_objectVal {x : J} (e : L.LiftedObject x) :
    R.objectVal (castLiftedObject e) = orientObj r ((app x).obj (L.objectVal e))

  castLiftedArrow {x : J} : L.LiftedArrow x → R.LiftedArrow (T.obj x)
  cast_src {x : J} (s : L.LiftedArrow x) :
    R.src (castLiftedArrow s) = castLiftedObject (chooseDirection r (L.src s) (L.dst s))
  cast_dst {x : J} (s : L.LiftedArrow x) :
    R.dst (castLiftedArrow s) = castLiftedObject (chooseDirection r (L.dst s) (L.src s))
  cast_send {x y : J} (s : L.LiftedArrow x) (f : x ⟶ y) :
    castLiftedArrow (L.send s f) = R.send (castLiftedArrow s) (T.map f)
  cast_arrowVal {x : J} (s : L.LiftedArrow x) :
    R.arrowVal (castLiftedArrow s) = orientArrow r ((L.arrowVal s).map (app x))

end CoherentSections

end

end OAI.CategoryTheory.DG

/-! ## Cable composition -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe w w' w'' v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections
open BarGluing

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {I : Type u''} [Category.{v''} I] [HasProjections I]
  {T : J ⥤ K} {U : K ⥤ I}

namespace UnaryProjection

variable {x : J}

def over (h : PreservesSlots T) (p : UnaryProjection x) : UnaryProjection (T.obj x) where
  obj := T.obj p.obj
  map := T.map p.map
  good := h.projects p.good
  size := (h.arity_obj _).trans p.size

theorem over_bijective (h : PreservesSlots T) (x : J) :
    Function.Bijective (over h (x := x)) := by
  have sq (s : Slot x) : over h (atSlot s) = atSlot (h.equivalence x s) := by
    apply ext
    apply ProjectionFrom.ext
    ext u
    obtain ⟨t, rfl⟩ := (h.equivalence x).surjective u
    change _ ∈ live (T.map _) ↔ _
    rw [h.mem_live_map]

    simp only [atSlot, ProjectionFrom.live_get, Set.mem_singleton_iff,
      (h.equivalence x).injective.eq_iff]
  constructor
  · intro p q e
    obtain ⟨s, rfl⟩ := (at_bijective x).surjective p
    obtain ⟨t, rfl⟩ := (at_bijective x).surjective q
    rw [sq, sq] at e

    rw [(h.equivalence x).injective ((at_bijective _).injective e)]
  · intro q
    obtain ⟨t, rfl⟩ := (at_bijective _).surjective q
    obtain ⟨s, rfl⟩ := (h.equivalence x).surjective t
    exact ⟨_, sq s⟩

end UnaryProjection

section DGVariance

variable (r s : Bool) {A B C : DG.DGCat}

def composeVariance (x : DG.DGCat) :
    (variance r).obj ((variance s).obj x) ⟶ (variance (r ^^ s)).obj x :=
  match r, s with
  | false, false => 𝟙 x
  | true, false => 𝟙 (DGCat.opp.obj x)
  | false, true => 𝟙 (DGCat.opp.obj x)
  | true, true => DGCat.oppSquare.inv.app x

@[reassoc] theorem composeVariance_natural (f : A ⟶ B) :
    (variance r).map ((variance s).map f) ≫ composeVariance r s B =
      composeVariance r s A ≫ (variance (r ^^ s)).map f := by
  cases r <;> cases s <;> rfl

theorem orientObj_composeVariance (x : ((variance r).obj ((variance s).obj A)).Obj) :
    orientObj (r ^^ s) ((composeVariance r s A).obj x) =
      orientObj s (orientObj r x) := by cases r <;> cases s <;> rfl

theorem orientObj_map (f : A ⟶ B) (x : ((variance r).obj A).Obj) :
    orientObj r (((variance r).map f).obj x) = f.obj (orientObj r x) := by
  cases r <;> rfl

theorem orientArrow_map (f : A ⟶ B) (u : BundledGrassmannHom ((variance r).obj A)) :
    orientArrow r (u.map ((variance r).map f)) = (orientArrow r u).map f := by
  cases r <;> rfl

theorem orientArrow_composeVariance (u : BundledGrassmannHom ((variance r).obj
        ((variance s).obj A))) :
    orientArrow (r ^^ s) (u.map (composeVariance r s A)) = orientArrow s (orientArrow r u) := by
  cases r <;> cases s
  · exact u.map_id
  · exact congrArg (orientArrow true) u.map_id
  · exact congrArg (orientArrow true) u.map_id
  · exact congrArg (fun v => orientArrow true (orientArrow true v)) u.map_id

def compVariance
    (a : A ⟶ (variance r).obj B) (b : B ⟶ (variance s).obj C) :
    A ⟶ (variance (r ^^ s)).obj C :=
  a ≫ (variance r).map b ≫ composeVariance r s C

theorem orientObj_compVariance
    (a : A ⟶ (variance r).obj B) (b : B ⟶ (variance s).obj C) (x : A.Obj) :
    orientObj (r ^^ s) ((compVariance r s a b).obj x) =
      orientObj s (b.obj (orientObj r (a.obj x))) := by
  rw [← orientObj_map, ← orientObj_composeVariance]; rfl

theorem orientArrow_compVariance
    (a : A ⟶ (variance r).obj B) (b : B ⟶ (variance s).obj C) (u : BundledGrassmannHom A) :
    orientArrow (r ^^ s) (u.map (compVariance r s a b)) =
      orientArrow s ((orientArrow r (u.map a)).map b) := by
  rw [compVariance, BundledGrassmannHom.map_comp, BundledGrassmannHom.map_comp,
      orientArrow_composeVariance, orientArrow_map]

end DGVariance

namespace SystemMap

variable {L : SectionSystem.{w} J} {M : SectionSystem.{w'} K} {N : SectionSystem.{w''} I}
  {r s : Bool}

theorem cast_leg (f : SystemMap r T L M)
    {x y : J} (u : L.LiftedArrow x) (k : x ⟶ y) :
    M.arrowVal (M.send (f.castLiftedArrow u) (T.map k)) =
      orientArrow r ((L.arrowVal (L.send u k)).map (f.app y)) := by
  rw [← cast_send, cast_arrowVal]

@[ext (iff := false)]
theorem ext {f g : SystemMap r T L M}
    (a : ∀ x, f.app x = g.app x)
    (b : ∀ {x} (e : L.LiftedObject x), f.castLiftedObject e = g.castLiftedObject e) : f = g := by
  have c : @SystemMap.castLiftedArrow _ _ _ _ _ _ _ _ _ _ f =
      @SystemMap.castLiftedArrow _ _ _ _ _ _ _ _ _ _ g := by
    funext x u
    apply M.liftedArrow_ext
    · rw [cast_src, cast_src, b]
    · rw [cast_dst, cast_dst, b]
    · intro p
      obtain ⟨q, rfl⟩ := (UnaryProjection.over_bijective f.preservesSlots x).surjective p
      change M.arrowVal (M.send _ (T.map q.map)) = M.arrowVal (M.send _ (T.map q.map))
      rw [cast_leg, cast_leg, a]
  have e := funext a
  have e' : @SystemMap.castLiftedObject _ _ _ _ _ _ _ _ _ _ f =
      @SystemMap.castLiftedObject _ _ _ _ _ _ _ _ _ _ g :=
    funext fun _ => funext fun _ => b _
  cases f; cases g; cases e; cases e'; cases c; rfl

@[simps] def refl (L : SectionSystem.{w} J) : SystemMap false (𝟭 J) L L where
  preservesSlots := PreservesSlots.id _
  app x := 𝟙 (L.dgFiber x)
  natural _ := rfl
  castLiftedObject e := e
  cast_push _ _ := rfl
  cast_objectVal _ := rfl
  castLiftedArrow u := u
  cast_src _ := rfl
  cast_dst _ := rfl
  cast_send _ _ := rfl
  cast_arrowVal _ := (BundledGrassmannHom.map_id _).symm

@[simps] def comp (f : SystemMap r T L M) (g : SystemMap s U M N) :
    SystemMap (r ^^ s) (T ⋙ U) L N where
  preservesSlots := f.preservesSlots.comp g.preservesSlots
  app x := compVariance r s (f.app x) (g.app _)
  natural h := by
    unfold compVariance
    rw [← assoc, f.natural, assoc, ← assoc ((variance r).map _),
      ← (variance r).map_comp, g.natural, (variance r).map_comp]
    simp only [assoc]
    rw [← composeVariance_natural]
  castLiftedObject e := g.castLiftedObject (f.castLiftedObject e)
  cast_push _ _ := by rw [cast_push,cast_push]; rfl
  cast_objectVal _ := by rw [cast_objectVal,cast_objectVal,orientObj_compVariance]
  castLiftedArrow u := g.castLiftedArrow (f.castLiftedArrow u)
  cast_src _ := by
    rw [cast_src, cast_src, cast_dst]
    cases r <;> cases s <;> rfl
  cast_dst _ := by
    rw [cast_dst, cast_dst, cast_src]
    cases r <;> cases s <;> rfl
  cast_send _ _ := by rw [cast_send,cast_send]; rfl
  cast_arrowVal _ := by rw [cast_arrowVal,cast_arrowVal,orientArrow_compVariance]

end SystemMap

end CoherentSections

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe w w' w'' v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections
open BarGluing

open MonoidalCategory
variable (r s : Bool) {A B : DG.DGCat}

section
variable {u v : BundledGrassmannHom A}

lemma InversePair.unique {w : BundledGrassmannHom A} (p : InversePair u v) (q : InversePair u w) :
    v = w :=
  p.invertible.solve_left _ _ p.at_dst q.at_dst (p.left_inv.trans q.left_inv.symm)

open Classical in
def inverseOrSelf (u : BundledGrassmannHom A) : BundledGrassmannHom A :=
  if h : Invertible u then h.choose else u

lemma Invertible.partner (h : Invertible u) : InversePair u (inverseOrSelf u) := by
  rw [inverseOrSelf, dite_eq_left h]
  exact h.choose_spec

lemma Invertible.of_inverseOrSelf (h : Invertible u) : Invertible (inverseOrSelf u) :=
  h.partner.flip.invertible

lemma InversePair.inverseOrSelf_eq (p : InversePair u v) : inverseOrSelf u = v :=
  p.invertible.partner.unique p

lemma inverseOrSelf_inverseOrSelf (h : Invertible u) : inverseOrSelf (inverseOrSelf u) = u :=
  h.partner.flip.inverseOrSelf_eq

lemma inverseOrSelf_one (x : A.Obj) : inverseOrSelf (.one x) = .one x :=
  (inversePair_one _).inverseOrSelf_eq

lemma inverseOrSelf_pushforward (h : Invertible u) (f : A ⟶ B) :
    inverseOrSelf (u.map f) = (inverseOrSelf u).map f :=
  (h.partner.pushforward _).inverseOrSelf_eq

lemma inverseOrSelf_compose (h : Invertible u) (k : Invertible v) (e : u.dst = v.src) :
    inverseOrSelf (u.compTotal v) = (inverseOrSelf v).compTotal (inverseOrSelf u) :=
  (h.partner.compose k.partner e).inverseOrSelf_eq

end

lemma orientArrow_one (x : ((variance r).obj A).Obj) :
    orientArrow r (.one x) = .one (orientObj r x) := by cases r <;> rfl

lemma orientArrow_src (u : BundledGrassmannHom ((variance r).obj A)) :
    (orientArrow r u).src = orientObj r (chooseDirection r u.src u.dst) := by cases r <;> rfl

lemma orientArrow_dst (u : BundledGrassmannHom ((variance r).obj A)) :
    (orientArrow r u).dst = orientObj r (chooseDirection r u.dst u.src) := by cases r <;> rfl

lemma orientArrow_homogeneous {u : BundledGrassmannHom ((variance r).obj A)} {d : Degree}
    (h : u.Homogeneous d) :
    (orientArrow r u).Homogeneous d := by cases r <;> exact h

lemma orientArrow_compose_true {u v : BundledGrassmannHom ((variance true).obj A)}
    (e : u.dst = v.src) :
    orientArrow true (u.compTotal v) = (orientArrow true v).compTotal (orientArrow true u) := by
  refine BundledGrassmannHom.pair_cases u v e ?_
  intro x y z i j
  rw [BundledGrassmannHom.put_compTotal]
  refine Eq.trans ?_ (BundledGrassmannHom.put_compTotal ..).symm
  apply congrArg BundledGrassmannHom.put
  exact GrassmannH.op_mul (A := Morita.IndexedCategory.ofCategory A) i j

lemma orientArrow_compose {u v : BundledGrassmannHom ((variance r).obj A)} (e : u.dst = v.src) :
    orientArrow r (u.compTotal v) =
      (orientArrow r (chooseDirection r u v)).compTotal (orientArrow r
          (chooseDirection r v u)) := by
  cases r
  · rfl
  · exact orientArrow_compose_true e

lemma InversePair.orientArrow {u v : BundledGrassmannHom ((variance r).obj A)}
    (p : InversePair u v) :
    InversePair (orientArrow r u) (orientArrow r v) := by
  cases r
  · exact p
  refine ⟨orientArrow_homogeneous _ p.homogeneous, orientArrow_homogeneous _ p.homogeneous',
      p.at_src.symm, p.at_dst.symm, ?_, ?_⟩
  · rw [← orientArrow_compose_true p.at_src, p.right_inv, orientArrow_one, ← p.at_dst]
    rfl
  · rw [← orientArrow_compose_true p.at_dst, p.left_inv, orientArrow_one, ← p.at_src]
    rfl

lemma inverseOrSelf_orientArrow {u : BundledGrassmannHom ((variance r).obj A)} (b : Invertible u) :
    inverseOrSelf (orientArrow r u) = orientArrow r (inverseOrSelf u) :=
  (b.partner.orientArrow r).inverseOrSelf_eq

lemma Invertible.orientArrow {u : BundledGrassmannHom ((variance r).obj A)} (b : Invertible u) :
    Invertible (orientArrow r u) :=
  (b.partner.orientArrow r).invertible

lemma orientArrow_tensorArrow (u : BundledGrassmannHom ((variance r).obj A))
    (v : BundledGrassmannHom ((variance r).obj B)) :
    orientArrow r (tensorArrow (variance r) u v) = (orientArrow r u).pair (orientArrow r v) := by
  cases r
  · exact (u.pair v).map_id
  · exact (BundledGrassmannHom.map_id ((orientArrow true u).pair (orientArrow true v)))

def orientIso (u : BundledGrassmannHom ((variance r).obj A)) :=
  orientArrow r (chooseDirection r u (inverseOrSelf u))

lemma Invertible.orient {u : BundledGrassmannHom ((variance r).obj A)} (b : Invertible u) :
    Invertible (orientIso r u) := by
  cases r
  · exact b
  · exact b.of_inverseOrSelf.orientArrow true

lemma orientIso_one (x : ((variance r).obj A).Obj) :
    orientIso r (.one x) = .one (orientObj r x) := by
  unfold orientIso
  rw [inverseOrSelf_one]
  cases r <;> exact orientArrow_one _ x

lemma orientIso_src {u : BundledGrassmannHom ((variance r).obj A)} (b : Invertible u) :
    (orientIso r u).src = orientObj r u.src := by
  cases r
  · rfl
  · exact b.partner.at_src

lemma orientIso_dst {u : BundledGrassmannHom ((variance r).obj A)} (b : Invertible u) :
    (orientIso r u).dst = orientObj r u.dst := by
  cases r
  · rfl
  · exact b.partner.at_dst.symm

lemma orientIso_map {u : BundledGrassmannHom ((variance r).obj A)} (b : Invertible u) (f : A ⟶ B) :
    orientIso r (u.map ((variance r).map f)) = (orientIso r u).map f := by
  unfold orientIso
  rw [inverseOrSelf_pushforward b]
  cases r <;> rfl

lemma orientIso_compose {u v : BundledGrassmannHom ((variance r).obj A)} (b : Invertible u)
    (c : Invertible v)
    (e : u.dst = v.src) :
    orientIso r (u.compTotal v) = (orientIso r u).compTotal (orientIso r v) := by
  unfold orientIso
  rw [inverseOrSelf_compose b c e]
  cases r
  · rfl
  · exact orientArrow_compose_true (c.partner.at_src.trans (e.symm.trans b.partner.at_dst))

lemma orientIso_tensorArrow {u : BundledGrassmannHom ((variance r).obj A)}
    {v : BundledGrassmannHom ((variance r).obj B)}
    (b : Invertible u) (c : Invertible v) :
    orientIso r (tensorArrow (variance r) u v) = (orientIso r u).pair (orientIso r v) := by
  cases r
  · exact orientArrow_tensorArrow false u v
  · have h :
        InversePair (tensorArrow (variance true) u v) (tensorArrow (variance true) (inverseOrSelf u)
            (inverseOrSelf v)) :=
      (b.partner.pair c.partner).pushforward _
    unfold orientIso
    rw [h.inverseOrSelf_eq]
    exact orientArrow_tensorArrow true _ _

lemma orientIso_composeVariance {u : BundledGrassmannHom ((variance r).obj ((variance s).obj A))}
    (b : Invertible u) :
    orientIso (r ^^ s) (u.map (composeVariance r s A)) = orientIso s (orientIso r u) := by
  unfold orientIso
  rw [inverseOrSelf_pushforward b]
  cases r <;> cases s
  · exact u.map_id
  · exact orientArrow_composeVariance _ _ (inverseOrSelf u)
  · exact orientArrow_composeVariance _ _ (inverseOrSelf u)
  · change orientArrow (true ^^ true) (u.map _) = orientArrow true
      (inverseOrSelf (orientArrow true (inverseOrSelf u)))
    rw [orientArrow_composeVariance, inverseOrSelf_orientArrow _ b.of_inverseOrSelf,
        inverseOrSelf_inverseOrSelf b]

theorem orientIso_compVariance {C : DG.DGCat}
    (a : A ⟶ (variance r).obj B) (b : B ⟶ (variance s).obj C) {u : BundledGrassmannHom A}
    (hu : Invertible u) :
    orientIso (r ^^ s) (u.map (compVariance r s a b)) =
      orientIso s ((orientIso r (u.map a)).map b) := by
  rw [compVariance, BundledGrassmannHom.map_comp, BundledGrassmannHom.map_comp,
    orientIso_composeVariance _ _ ((hu.pushforward _).pushforward _), orientIso_map _ (hu.pushforward _)]

namespace CommSquare

lemma reverseHorizontal {u v m n : BundledGrassmannHom A} (g : CommSquare u v m n)
    (b : Invertible u) (c : Invertible v) :
    CommSquare (inverseOrSelf u) (inverseOrSelf v) n m := by
  have p := b.partner
  have q := c.partner
  refine ⟨g.topRight.trans p.at_dst, g.bottomRight.trans q.at_dst, g.topLeft.trans p.at_src.symm,
    g.bottomLeft.trans q.at_src.symm, ?_⟩
  refine b.solve_left _ _ g.topRight.symm p.at_dst ?_
  rw [p.cancel _ (p.at_src.trans g.topLeft.symm),
    ← BundledGrassmannHom.assoc g.topRight.symm (g.bottomRight.trans q.at_dst), ← g.w, q.cancel' _ g.bottomLeft]

lemma opposite {u v m n : BundledGrassmannHom ((variance true).obj A)} (g : CommSquare u v m n) :
    CommSquare (orientArrow true v) (orientArrow true u) (orientArrow true n)
      (orientArrow true m) := by
  refine ⟨g.bottomRight, g.topRight, g.bottomLeft, g.topLeft, ?_⟩
  rw [← orientArrow_compose_true g.topRight.symm, ← g.w, orientArrow_compose_true g.bottomLeft]

lemma orient {u v m n : BundledGrassmannHom ((variance r).obj A)}
    (g : CommSquare u v m n) (b : Invertible u) (c : Invertible v) :
    CommSquare (orientIso r (chooseDirection r u v)) (orientIso r (chooseDirection r v u))
      (orientArrow r m) (orientArrow r n) := by
  cases r
  · exact g
  · exact (g.reverseHorizontal b c).opposite

end CommSquare

end CoherentSections

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe w w' w'' v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

namespace CoherentSections
open BarGluing

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]
  {I : Type u''} [Category.{v''} I] [HasProjections I]
  {T : J ⥤ K} {U : K ⥤ I}

namespace SectionSystem

variable {D : Type u'} (L : SectionSystem.{w} J) {x : J}

private theorem along {i : D → UnaryProjection x} (h : Function.Bijective i)
    {M : UnaryProjection x → Type u''} (m : ∀ d, M (i d)) :
    ∃ f : ∀ q, M q, ∀ d, f (i d) = m d := by
  suffices ∀ q, ∃ y : M q, ∀ d, i d = q → HEq y (m d) by
    choose f hf using this
    exact ⟨f, fun d => eq_of_heq (hf (i d) d rfl)⟩
  intro q
  obtain ⟨d, rfl⟩ := h.surjective q
  exact ⟨m d, fun d' e => by rw [h.injective e]⟩

theorem liftObjects_along (i : D → UnaryProjection x) (h : Function.Bijective i)
    (m : ∀ d, (L.dgFiber (i d).obj).Obj) :
    ∃ e : L.LiftedObject x, ∀ d, L.objectVal (L.push e (i d).map) = m d := by
  obtain ⟨f, hf⟩ := along h (M := fun q => (L.dgFiber q.obj).Obj) m
  obtain ⟨e, he⟩ := L.liftObjects f
  exact ⟨e, fun d => (he _).trans (hf d)⟩

theorem liftArrows_along (i : D → UnaryProjection x) (h : Function.Bijective i)
    (e e' : L.LiftedObject x)
    (m : ∀ d, BundledGrassmannHom (L.dgFiber (i d).obj))
    (hs : ∀ d, (m d).src = L.objectVal (L.push e (i d).map))
    (hd : ∀ d, (m d).dst = L.objectVal (L.push e' (i d).map)) :
    ∃ s : L.LiftedArrow x, L.src s = e ∧ L.dst s = e' ∧
      ∀ d, L.arrowVal (L.send s (i d).map) = m d := by
  obtain ⟨f, hf⟩ := along h (M := fun q => BundledGrassmannHom (L.dgFiber q.obj)) m
  obtain ⟨s, a, b, k⟩ := L.liftArrows e e' f
    (fun q => by obtain ⟨d, rfl⟩ := h.surjective q; rw [hf, hs])
    (fun q => by obtain ⟨d, rfl⟩ := h.surjective q; rw [hf, hd])
  exact ⟨s, a, b, fun d => (k _).trans (hf d)⟩

end SectionSystem

end CoherentSections

end

end OAI.CategoryTheory.DG
