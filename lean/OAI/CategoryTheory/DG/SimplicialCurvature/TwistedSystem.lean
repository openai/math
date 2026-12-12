import OAI.CategoryTheory.DG.CoherentSections.Transport
import OAI.CategoryTheory.DG.SimplicialCurvature.Basic

/-!
A twisted system relates sections of the underlying and twisted diagrams by reduction, compatibly
with units and cuts.
-/

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved
open BarGluing CoherentSections
set_option genInjectivity false

universe w w' v v' u u'
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K]

section Indexed

open OAI.Algebra.BigradedComplex BigradedDG

variable (seat : J → DG.DGCat)
    (play : ∀ {x y : J} {f : x ⟶ y}, Active f → (seat x ⟶ seat y))

structure SectionSystemOn where
  activeMap_id (x : J) : play (Active.id x) = 𝟙 _
  activeMap_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
    (h : Active f) (k : Active g) :
    play (h.comp k) = play h ≫ play k

  LiftedObject (x : J) : Type w
  objectVal {x : J} : LiftedObject x → (seat x).Obj
  push {x y : J} (e : LiftedObject x) (f : x ⟶ y) : LiftedObject y
  push_id {x : J} (e : LiftedObject x) : push e (𝟙 x) = e
  push_comp {x y z : J} (e : LiftedObject x) (f : x ⟶ y) (g : y ⟶ z) :
    push e (f ≫ g) = push (push e f) g
  push_objectVal {x y : J} (e : LiftedObject x) {f : x ⟶ y} (h : Active f) :
    objectVal (push e f) = (play h).obj (objectVal e)

  LiftedArrow (x : J) : Type w
  src {x : J} : LiftedArrow x → LiftedObject x
  dst {x : J} : LiftedArrow x → LiftedObject x
  arrowVal {x : J} : LiftedArrow x → BundledGrassmannHom (seat x)
  arrowVal_src {x : J} (s : LiftedArrow x) : (arrowVal s).src = objectVal (src s)
  arrowVal_dst {x : J} (s : LiftedArrow x) : (arrowVal s).dst = objectVal (dst s)

  send {x y : J} (s : LiftedArrow x) (f : x ⟶ y) : LiftedArrow y
  send_src {x y : J} (s : LiftedArrow x) (f : x ⟶ y) : src (send s f) = push (src s) f
  send_dst {x y : J} (s : LiftedArrow x) (f : x ⟶ y) : dst (send s f) = push (dst s) f
  send_id {x : J} (s : LiftedArrow x) : send s (𝟙 x) = s
  send_comp {x y z : J} (s : LiftedArrow x) (f : x ⟶ y) (g : y ⟶ z) :
    send s (f ≫ g) = send (send s f) g

  send_arrowVal {x y : J} (s : LiftedArrow x) {f : x ⟶ y} (h : Active f) :
    arrowVal (send s f) = (arrowVal s).map (play h)
  blank {x : J} (s : LiftedArrow x) (e : IsEmpty (Slot x)) :
    arrowVal s = .one (objectVal (src s))
  refl_exists {x : J} (e : LiftedObject x) :
    ∃ s : LiftedArrow x, src s = e ∧ dst s = e ∧
      ∀ {y : J} (f : x ⟶ y), arrowVal (send s f) = .one (objectVal (push e f))
  link_exists {x : J} (s t : LiftedArrow x) (h : dst s = src t) :
    ∃ u : LiftedArrow x, src u = src s ∧ dst u = dst t ∧
      ∀ {y : J} (f : x ⟶ y), arrowVal (send u f) = (arrowVal (send s f)).compTotal (arrowVal (send t f))

  liftObjects {x : J} (L : ∀ p : UnaryProjection x, (seat p.obj).Obj) :
    ∃ e : LiftedObject x, ∀ p : UnaryProjection x, objectVal (push e p.map) = L p
  liftArrows {x : J} (e e' : LiftedObject x) (L : ∀ p : UnaryProjection x, BundledGrassmannHom (seat p.obj))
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

variable {seat play}

abbrev SectionSystemOn.sectionSystem (x : SectionSystemOn.{w} seat play) : SectionSystem J :=
  { x with dgFiber := seat, activeMap := play, compose_exists := x.link_exists }

abbrev SectionSystemOn.pack (x : SectionSystem.{w} J) : SectionSystemOn x.dgFiber x.activeMap :=
  { x with link_exists := x.compose_exists }

variable (r : Bool) (T : J ⥤ K) (L : SectionSystem.{w} J) (R : SectionSystem.{w'} K)
  (app : ∀ x, L.dgFiber x ⟶ (variance r).obj (R.dgFiber (T.obj x)))

structure SystemMapOn where
  preservesSlots : PreservesSlots T
  natural {x y : J} {f : x ⟶ y} (h : Active f) :
    L.activeMap h ≫ app y = app x ≫ (variance r).map (R.activeMap (preservesSlots.active h))

  castEntry {x : J} : L.LiftedObject x → R.LiftedObject (T.obj x)
  cast_push {x y : J} (e : L.LiftedObject x) (f : x ⟶ y) :
    castEntry (L.push e f) = R.push (castEntry e) (T.map f)
  cast_objectVal {x : J} (e : L.LiftedObject x) :
    R.objectVal (castEntry e) = orientObj r ((app x).obj (L.objectVal e))

  castLiftedArrow {x : J} : L.LiftedArrow x → R.LiftedArrow (T.obj x)
  cast_src {x : J} (s : L.LiftedArrow x) :
    R.src (castLiftedArrow s) = castEntry (chooseDirection r (L.src s) (L.dst s))
  cast_dst {x : J} (s : L.LiftedArrow x) :
    R.dst (castLiftedArrow s) = castEntry (chooseDirection r (L.dst s) (L.src s))
  cast_send {x y : J} (s : L.LiftedArrow x) (f : x ⟶ y) :
    castLiftedArrow (L.send s f) = R.send (castLiftedArrow s) (T.map f)
  cast_arrowVal {x : J} (s : L.LiftedArrow x) :
    R.arrowVal (castLiftedArrow s) = orientArrow r ((L.arrowVal s).map (app x))

variable {r T L R app}

abbrev SystemMapOn.systemMap (x : SystemMapOn r T L R app) : SystemMap r T L R :=
  { x with app, castLiftedObject := x.castEntry }

abbrev SystemMapOn.pack (x : SystemMap r T L R) : SystemMapOn r T L R x.app :=
  { x with castEntry := x.castLiftedObject }

def SystemMapOn.atApp (x : SystemMap r T L R) (h : ∀ t, x.app t = app t) :
    SystemMapOn r T L R app :=
  funext h ▸ .pack x

lemma SystemMapOn.systemMap_atApp (x : SystemMap r T L R) (h : ∀ t, x.app t = app t) :
    (SystemMapOn.atApp x h).systemMap = x := by
  obtain rfl := funext h
  rfl

end Indexed

structure TwistedSystem (L : SectionSystem.{w} J) where
  curvedFiber : J → WithPotential
  activeMap {x y : J} {f : x ⟶ y} (h : Active f) : curvedFiber x ⟶ curvedFiber y
  baseOn : SectionSystemOn.{w} (fun x => (curvedFiber x).cat) (fun h => (activeMap h).hom)
  twistOn : SectionSystemOn.{w} (fun x => twist.obj (curvedFiber x)) (fun h => twist.map (activeMap h))
  reductionOn : SystemMapOn false (𝟭 J) twistOn.sectionSystem baseOn.sectionSystem (fun x => WithPotential.specialize.app (curvedFiber x))
  lift : SystemMap false (𝟭 J) L baseOn.sectionSystem

def monomial {P : WithPotential} (n : ℤ) (h : n ≤ 0) (x : (twist.obj P).Obj) :
    BundledGrassmannHom (twist.obj P) := .plain (parameterClass x n (fun _ => h))

variable {L : SectionSystem.{w} J} {M : SectionSystem.{w'} K}

namespace TwistedSystem
variable (X : TwistedSystem L)

abbrev baseSystem : SectionSystem J := X.baseOn.sectionSystem

abbrev twistSystem : SectionSystem J := X.twistOn.sectionSystem

abbrev reduction : SystemMap false (𝟭 J) X.twistSystem X.baseSystem := X.reductionOn.systemMap

abbrev entry (x : J) : L.dgFiber x ⟶ (X.curvedFiber x).cat := X.lift.app x

structure Compatible : Prop where
  dk (x : J) : DGCat.DKEquivalence (X.entry x)
  blank {x : J} (h : IsEmpty (Slot x)) (e : X.twistSystem.LiftedObject x) :
    (TwistedObject.cochain (X.twistSystem.objectVal e)).val = 0
  monomial_of_unary {x : J} (s : X.twistSystem.LiftedArrow x) (end_ : X.twistSystem.src s = X.twistSystem.dst s)
    (p : UnaryProjection x) (n : ℤ) (h : n ≤ 0)
    (hp : X.twistSystem.arrowVal (X.twistSystem.send s p.map) =
      monomial n h (X.twistSystem.objectVal (X.twistSystem.push (X.twistSystem.src s) p.map)))
    (hq : ∀ q : UnaryProjection x, q ≠ p →
      X.twistSystem.arrowVal (X.twistSystem.send s q.map) =
        .one (X.twistSystem.objectVal (X.twistSystem.push (X.twistSystem.src s) q.map))) :
    X.twistSystem.arrowVal s = monomial n h (X.twistSystem.objectVal (X.twistSystem.src s))

end TwistedSystem

structure SectionSplit (L : SectionSystem.{w} J)
    {x a b : J} (p : x ⟶ a) (q : x ⟶ b) {A : DG.DGCat}
    (f : L.dgFiber x ⟶ A) (g : L.dgFiber a ⊗ L.dgFiber b ⟶ A) where
  splitIso : L.LiftedObject x → BundledGrassmannHom A
  invertible (e : L.LiftedObject x) : Invertible (splitIso e)
  src (e : L.LiftedObject x) : (splitIso e).src = f.obj (L.objectVal e)
  dst (e : L.LiftedObject x) : (splitIso e).dst = g.obj (L.objectVal (L.push e p), L.objectVal (L.push e q))
  square (s : L.LiftedArrow x) :
    ((L.arrowVal s).map f).compTotal (splitIso (L.dst s)) =
      (splitIso (L.src s)).compTotal
        (((L.arrowVal (L.send s p)).pair (L.arrowVal (L.send s q))).map g)

structure TwistedSystem.Split (X : TwistedSystem L) {x a b : J} (p : x ⟶ a) (q : x ⟶ b) where
  δ : X.curvedFiber x ⟶ X.curvedFiber a ⊗ X.curvedFiber b
  dk : DGCat.DKEquivalence δ.hom
  baseSplit : SectionSplit X.baseSystem p q δ.hom (𝟙 _)
  twistSplit : SectionSplit X.twistSystem p q (twist.map δ) (WithPotential.tensorMap false _ _)
  reduction (e : X.twistSystem.LiftedObject x) :
    baseSplit.splitIso (X.reduction.castLiftedObject e) = (twistSplit.splitIso e).map (WithPotential.specialize.app _)

structure TwistedSystem.Map (r : Bool) (T : J ⥤ K) {H : WithPotential ⥤ WithPotential}
    (R : TwistComparison (variance r) H)
    (X : TwistedSystem L) (Y : TwistedSystem M) where
  sourceMap : SystemMap r T L M
  app (x : J) : X.curvedFiber x ⟶ H.obj (Y.curvedFiber (T.obj x))
  baseOn : SystemMapOn r T X.baseSystem Y.baseSystem (fun x => (app x).hom ≫ R.base.app _)
  twistOn : SystemMapOn r T X.twistSystem Y.twistSystem (fun x => twist.map (app x) ≫ R.twisted.app _)
  lift_square : X.lift.comp baseOn.systemMap ≍ sourceMap.comp Y.lift
  reduction_square : X.reduction.comp baseOn.systemMap ≍ twistOn.systemMap.comp Y.reduction

namespace TwistedSystem.Map

variable {r : Bool} {T : J ⥤ K} {H : WithPotential ⥤ WithPotential}
  {R : TwistComparison (variance r) H}
  {X : TwistedSystem L} {Y : TwistedSystem M} (f : Map r T R X Y)

abbrev baseMap : SystemMap r T X.baseSystem Y.baseSystem := f.baseOn.systemMap

abbrev twistMap : SystemMap r T X.twistSystem Y.twistSystem := f.twistOn.systemMap

end TwistedSystem.Map

end

end OAI.CategoryTheory.DG.SimplicialCurvature

/-! Their degree has even parity, so one can use plain (unsigned) marks. -/

namespace OAI.CategoryTheory.DG.SimplicialCurvature

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved
open BarGluing CoherentSections
set_option genInjectivity false

universe w v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

open OAI.Algebra.BigradedComplex BigradedDG

section
variable {A B : DG.DGCat} {x y z : A.Obj} {g h : Degree}

private lemma parity_even {a : BarGluing.DGHom A x y} (m : Morita.Homogeneous g a)
    (q : sign ℂ g = 1) :
    (A.homComplex x y).coh.parity a = Grassmann.paritySign ∅ • a :=
  Grassmann.matchesParity m (by rw [Grassmann.paritySign_empty, q])

lemma link_even {a : BarGluing.DGHom A x y} {b : BarGluing.DGHom A y z}
    (m : Morita.Homogeneous g a) (n : Morita.Homogeneous h b) (q : sign ℂ g = 1)
      (s : sign ℂ h = 1) :
    (BundledGrassmannHom.plain a).compTotal (.plain b) = .plain (b ⋄ a) :=
  (BundledGrassmannHom.put_compTotal ..).trans (congrArg BundledGrassmannHom.put
    (GrassmannH.post_monomial_empty _ (parity_even n s) (parity_even m q)))

lemma coeff_even {a : BarGluing.DGHom A x y}
    (m : Morita.Homogeneous g a) (q : sign ℂ g = 1) :
    (BundledGrassmannHom.plain a).coeff rfl rfl = a :=
  Grassmann.coeff_same (parity_even m q)

lemma pair_even {s t : B.Obj} {a : BarGluing.DGHom A x y} {b : BarGluing.DGHom B s t}
    (m : Morita.Homogeneous g a) (n : Morita.Homogeneous h b) (q : sign ℂ g = 1)
      (p : sign ℂ h = 1) :
    (BundledGrassmannHom.plain a).pair (.plain b) = .plain
      ((seriesTensor (i := x) (s := s) (j := y) (t := t)).H.e a b) := by
  apply congrArg BundledGrassmannHom.put
  have e := GrassmannH.pair_monomial (parity_even m q) (parity_even n p)
  simp at e
  exact e

end

lemma sign_monomialDegree (n : ℤ) :
    sign ℂ (-Algebra.LaurentSeriesAtInfinity.degreeShift n) = 1 := by
  change (-1 : ℂ)^(-(2*n)) = 1
  rw [zpow_neg, zpow_mul]
  norm_num

section
variable {P Q : WithPotential} (n : ℤ) (hn : n ≤ 0) (x : (twist.obj P).Obj)

lemma monomial_zero : monomial (P := P) 0 le_rfl x = .one x :=
  rfl

lemma map_monomial (f : P ⟶ Q) :
    (monomial n hn x).map (twist.map f) = monomial n hn ((twist.map f).obj x) :=
  (BundledGrassmannHom.map_plain _ _ rfl rfl).trans (congrArg BundledGrassmannHom.plain
      (WithPotential.Tw_parameterClass ..))

lemma monomial_coeff :
    (monomial n hn x).coeff rfl rfl = parameterClass x n (fun _ => hn) :=
  coeff_even (parameterClass_gr ..) (sign_monomialDegree _)

lemma monomial_comm (u : BundledGrassmannHom (twist.obj P)) (m : u.Homogeneous 0) :
    (monomial n hn u.src).compTotal u = u.compTotal (monomial n hn u.dst) := by
  rw [← m.plain rfl rfl]
  have gs :
      Morita.Homogeneous (-Algebra.LaurentSeriesAtInfinity.degreeShift n)
        (parameterClass (l := false) (P := P.P) u.src n (fun _ => hn)) :=
    parameterClass_gr ..
  have gd :
      Morita.Homogeneous (-Algebra.LaurentSeriesAtInfinity.degreeShift n)
        (parameterClass (l := false) (P := P.P) u.dst n (fun _ => hn)) :=
    parameterClass_gr ..
  have hg : sign ℂ 0 = 1 := by simp [sign]
  refine (link_even (A := twist.obj P) gs (m.coeff rfl rfl) (sign_monomialDegree _) hg).trans
    (Eq.trans ?_ (link_even (A := twist.obj P) (m.coeff rfl rfl) gd hg (sign_monomialDegree _)).symm)
  exact congrArg BundledGrassmannHom.plain (parameterClass_comm ..).symm

lemma monomial_pair (m : ℤ) (hm : m ≤ 0) (y : (twist.obj Q).Obj) :
    ((monomial n hn x).pair (monomial m hm y)).map (WithPotential.tensorMap false P Q) =
      monomial (n+m) (add_nonpos hn hm) ((WithPotential.tensorMap false P Q).obj (x, y)) := by
  unfold monomial
  rw [pair_even (A := twist.obj P) (B := twist.obj Q)
    (parameterClass_gr x (l := false) (fun _ => hn)) (parameterClass_gr y (l := false) (fun _ => hm))
    (sign_monomialDegree _) (sign_monomialDegree _)]
  exact (BundledGrassmannHom.map_plain _ _ rfl rfl).trans (congrArg BundledGrassmannHom.plain
      (WithPotential.tensorMap_parameterClass ..))

end

universe v' u'
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
variable {Ω : C ⥤ WithPotential} [Ω.LaxBraided]
  {x y a b : J} {p : y ⟶ a} {q : y ⟶ b}

lemma monomial_tensorArrow (n m : ℤ) (hn : n ≤ 0) (hm : m ≤ 0)
    {A B : C} (x : (twist.obj (Ω.obj A)).Obj) (y : (twist.obj (Ω.obj B)).Obj) :
    tensorArrow (Ω ⋙ twist) (monomial n hn x) (monomial m hm y) =
      monomial (P := Ω.obj (A ⊗ B)) (n+m) (add_nonpos hn hm) (CoherentSections.tensorObj
          (Ω ⋙ twist) x y) := by
  change ((monomial n hn x).pair (monomial m hm y)).map
    (WithPotential.tensorMap false (Ω.obj A) (Ω.obj B) ≫
      twist.map (Functor.LaxMonoidal.μ Ω A B)) = _
  rw [BundledGrassmannHom.map_comp, monomial_pair, map_monomial]
  rfl

open Classical in
private def slotExponent (n : ℤ) (s : Slot x) (f : x ⟶ y) : ℤ :=
  if s ∈ live f then n else 0

private lemma slotExponent_nonpos {n : ℤ} (h : n ≤ 0) (s : Slot x) (f : x ⟶ y) :
    slotExponent n s f ≤ 0 := by
  unfold slotExponent
  split
  · exact h
  · exact le_rfl

lemma monomial_congr {P : WithPotential} {n m : ℤ} {h : n ≤ 0} {k : m ≤ 0}
    {x y : (twist.obj P).Obj} (e : n = m) (f : x = y) :
    monomial n h x = monomial m k y := by cases e; cases f; rfl

private lemma slotExponent_add (n : ℤ) (s : Slot x) (f : x ⟶ y) (d : Cuts p q) :
    slotExponent n s (f ≫ p) + slotExponent n s (f ≫ q) = slotExponent n s f := by
  unfold slotExponent
  by_cases l : s ∈ live f
  · rw [ite_eq_left l]
    obtain ⟨t, ht⟩ := l
    have eq : s ∈ live (f ≫ q) ↔ s ∉ live (f ≫ p) := by
      rw [mem_live_comp ht, d.compl, Set.mem_compl_iff, mem_live_comp ht]
    split_ifs <;> first | exact zero_add n | exact add_zero n | exfalso; tauto
  · rw [ite_eq_right l, ite_eq_right (fun h => l (live_comp_le _ _ h)),
      ite_eq_right (fun h => l (live_comp_le _ _ h)), add_zero]

variable {G : SplitDiagram J C}

private def monomialEnd (n : ℤ) (h : n ≤ 0) (s : Slot x)
    (T : Section G (Ω ⋙ twist) x) : CoherentSections.Hom T T where
  component f := monomial _ (slotExponent_nonpos h s f) (T.val f)
  src _ := rfl
  dst _ := rfl
  natural f k := by
    refine Eq.trans ?_ (map_monomial _ _ _ (Ω.map (G.map k))).symm
    exact monomial_congr (by unfold slotExponent; rw [k.live_comp]) (T.map_active f k)
  blank f e := by
    have m : s ∉ live f := fun ⟨t, _⟩ => e.false t
    exact (monomial_congr (ite_eq_right m) rfl).trans (monomial_zero _)
  square f d := by
    erw [map_monomial, monomial_tensorArrow]
    obtain ⟨_, b⟩ := T.invertible f d
    refine Eq.trans ?_ ((monomial_comm _ (slotExponent_nonpos h s f) _ b.homogeneous).trans ?_)
    · rw [T.src]
      rfl
    · exact congrArg _ (monomial_congr (slotExponent_add n s f d).symm (T.dst f d))

lemma sectionHom_monomial (c : TensorSegal G (Ω ⋙ twist))
    {T U : Section G (Ω ⋙ twist) x}
    (S : CoherentSections.Hom T U) (e : T = U)
    (P : UnaryProjection x) (n : ℤ) (h : n ≤ 0)
    (hp : (S.push P.map).head = monomial n h (T.push P.map).head)
    (hq : ∀ Q : UnaryProjection x, Q ≠ P →
      (S.push Q.map).head = .one (T.push Q.map).head) :
    S.head = monomial n h T.head := by
  subst U
  simp only [Section.head, Hom.head, Hom.push_component, Section.push_val, comp_id] at hp hq
  obtain ⟨s, rfl⟩ := (UnaryProjection.at_bijective x).surjective P
  have l (t : Slot x) : live (UnaryProjection.atSlot t).map = {t} :=
    ProjectionFrom.live_get _ _
  have d : S = monomialEnd n h s T := by
    refine Hom.ext_singles c _ _ fun Q => ?_
    obtain ⟨t, rfl⟩ := (UnaryProjection.at_bijective x).surjective Q
    by_cases g : t = s
    · cases g
      rw [hp]
      apply monomial_congr _ rfl
      unfold slotExponent
      rw [l, ite_eq_left (Set.mem_singleton _)]
    · rw [hq _ ((UnaryProjection.at_bijective x).injective.ne g)]
      refine (monomial_zero _).symm.trans (monomial_congr ?_ rfl)
      unfold slotExponent
      rw [l, ite_eq_right (mt Set.mem_singleton_iff.mp (Ne.symm g))]
  rw [d]
  exact monomial_congr (by unfold slotExponent; rw [live_id, ite_eq_left (Set.mem_univ _)]) rfl

lemma map_weight_zero {P Q : WithPotential} (f : P ⟶ Q) {x : (twist.obj P).Obj}
    (h : (TwistedObject.cochain x).val = 0) :
    (TwistedObject.cochain ((twist.map f).obj x)).val = 0 := by
  change mapSeries f.hom (TwistedObject.cochain x).val = 0
  rw [h, map_zero]

lemma section_nil (T : Section G (Ω ⋙ twist) x) (z : IsEmpty (Slot x)) :
    (TwistedObject.cochain T.head).val = 0 := by
  let u := (Ω ⋙ twist).mapIso (G.unit z)
  have k : T.head = u.inv.obj (unitObj (Ω ⋙ twist)) := by
    rw [← T.blank (𝟙 x) z]
    change _ = (u.hom ≫ u.inv).obj _
    rw [u.hom_inv_id]
    rfl
  rw [k]
  exact map_weight_zero (Ω.map (G.unit z).inv)
    (map_weight_zero (Functor.LaxMonoidal.ε Ω) (x := unitObj twist) rfl)

lemma weight_zero {P : WithPotential} {x : (twist.obj P).Obj} (h : (TwistedObject.cochain x).val =
      0)
    (q : P.P.IsZero) :
    x = Potential.bare q (TwistedObject.obj x) := by
  rcases x with ⟨x, ⟨a, _, _⟩, _⟩
  change a = 0 at h
  subst a
  rfl

end

end OAI.CategoryTheory.DG.SimplicialCurvature

namespace OAI.CategoryTheory.DG.SimplicialCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Category MonoidalCategory
open BigradedDG.Curved
open BarGluing CoherentSections
set_option genInjectivity false

universe w v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

attribute [local instance] DGCat.relativeDK

variable {G : SplitDiagram J DG.DGCat}

abbrev SegalCondition (G : SplitDiagram J DG.DGCat) : Prop :=
  G.Segal

lemma sections_tensorSegal (g : SegalCondition G) : TensorSegal G (𝟭 DG.DGCat) where
  split d := g d
  split_right d X := WeakEq.whiskerRight (g d) X

def sections (g : SegalCondition G) : SectionSystem.{max u v} J :=
  { (sections_tensorSegal g).sectionSystem with dgFiber := G.obj, activeMap := G.map }

variable {x a b : J} {p : x ⟶ a} {q : x ⟶ b}

section
universe v' u'
variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : SplitDiagram J C} {Φ : C ⥤ DG.DGCat} [Φ.LaxBraided]

open Functor.LaxMonoidal (μ ε)

def initialSectionSplit (c : TensorSegal H Φ) (d : Cuts p q) :
    SectionSplit c.sectionSystem p q (Φ.map (H.split d)) (μ Φ _ _) where
  splitIso e := Section.splitIso e (𝟙 x) d
  invertible e := Section.invertible e (𝟙 x) d
  src e := Section.src e (𝟙 x) d
  dst e := by
    change _ = CoherentSections.tensorObj Φ (Section.push e p).head (Section.push e q).head
    rw [Section.dst, id_comp, id_comp, Section.head_push, Section.head_push]
  square s := by
    change _ = (Section.splitIso (Arrow.src s) (𝟙 x) d).compTotal
      (tensorArrow Φ (Arrow.push s p).head (Arrow.push s q).head)
    rw [Arrow.head_push, Arrow.head_push]
    have k := (Arrow.hom s).square (𝟙 x) d
    simp only [id_comp] at k
    exact k

end

def sectionSplit (g : SegalCondition G) (d : Cuts p q) :
    SectionSplit (sections g) p q (G.split d) (𝟙 (G.obj a ⊗ G.obj b)) :=
  initialSectionSplit (sections_tensorSegal g) d

section GasArrows

universe v' u'
variable {K : Type u'} [Category.{v'} K] [HasProjections K]
  {G' : SplitDiagram K DG.DGCat} {g : SegalCondition G} {g' : SegalCondition G'}
  {r : Bool} {T : J ⥤ K}

def tensorComponent (c : SystemMap r T (sections g) (sections g')) (a b : J) :
    G.obj a ⊗ G.obj b ⟶ (variance r).obj (G'.obj (T.obj a) ⊗ G'.obj (T.obj b)) :=
  (c.app a ⊗ₘ c.app b) ≫ Functor.LaxMonoidal.μ (variance r) _ _

def PreservesSplitting (c : SystemMap r T (sections g) (sections g')) : Prop :=
  ∀ {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) (e : (sections g).LiftedObject x),
   let m := orientArrow r (((sectionSplit g d).splitIso e).map (tensorComponent c a b))
   let n := (sectionSplit g' (c.preservesSlots.cuts d)).splitIso (c.castLiftedObject e)
   if r then InversePair m n else n = m

end GasArrows

def SectionSplit.post {L : SectionSystem.{w} J}
    {A : DG.DGCat} {u : L.dgFiber x ⟶ A} {v : L.dgFiber a ⊗ L.dgFiber b ⟶ A}
    (p₀ : SectionSplit L p q u v)
    {B : DG.DGCat} (w : A ⟶ B)
    {u' : L.dgFiber x ⟶ B} {v' : L.dgFiber a ⊗ L.dgFiber b ⟶ B}
    (hu : u ≫ w = u') (hv : v ≫ w = v') :
    SectionSplit L p q u' v' where
  splitIso e := (p₀.splitIso e).map w
  invertible e := (p₀.invertible e).pushforward w
  src e := by rw [BundledGrassmannHom.map_src,p₀.src,← hu]; rfl
  dst e := by rw [BundledGrassmannHom.map_dst,p₀.dst,← hv]; rfl
  square s := by
    rw [← hu, ← hv, BundledGrassmannHom.map_comp, BundledGrassmannHom.map_comp,
      ← BundledGrassmannHom.map_compTotal, p₀.square, BundledGrassmannHom.map_compTotal]
    · rw [p₀.dst, BundledGrassmannHom.map_src, BundledGrassmannHom.pair_src, L.arrowVal_src,
          L.send_src, L.arrowVal_src, L.send_src]
    · rw [BundledGrassmannHom.map_dst, L.arrowVal_dst, p₀.src]

end

end OAI.CategoryTheory.DG.SimplicialCurvature
