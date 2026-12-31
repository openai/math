module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cones.Jury.Pin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Token
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimStrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UltraConeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Reduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.TokenExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Collisions of token families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace Cones

open CategoryTheory.Langlands

open Filter Token Aud

section
variable {T S : Arith} (m : Map T S) (d : Side)

private theorem faith : (d.functor m).toAF.Faithful := by
  cases d
  · exact m.faithfulC
  · exact m.faithfulG

section
variable {d} {X X' Y Y' : d.cat T} {a : Mor X Y} {b : Mor X' Y'}

private theorem arr_iff :
    Token.arr d a = Token.arr d b ↔
      X = X' ∧ Y = Y' ∧ HEq a b := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl,.refl _⟩
  · rintro ⟨rfl,rfl,h⟩; exact congrArg _ (eq_of_heq h)

private theorem arr_cancel : X = X' → Y = Y' →
    m.token (.arr d a) = m.token (.arr d b) →
    Token.arr d a = Token.arr d b := by
  rintro rfl rfl h
  rw [Map.token, Map.token, arr_iff] at h
  have he := eq_of_heq h.2.2
  exact congrArg _ (faith m d he)
end

section
variable {d} {X X' Y Y' Z Z' : d.cat T} {a : IsoA (X ⊗ₒ Y) Z} {b : IsoA (X' ⊗ₒ Y') Z'}

private theorem mul_iff :
    Token.mul d a = Token.mul d b ↔
      X = X' ∧ Y = Y' ∧ Z = Z' ∧ HEq a.hom b.hom := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl,rfl,.refl _⟩
  · rintro ⟨rfl,rfl,rfl,h⟩; exact congrArg _ (IsoA.ext (eq_of_heq h))

private theorem mul_cancel : X = X' → Y = Y' → Z = Z' →
    m.token (.mul d a) = m.token (.mul d b) →
    Token.mul d a = Token.mul d b := by
  rintro rfl rfl rfl h
  rw [Map.token, Map.token, mul_iff] at h
  have he := eq_of_heq h.2.2.2
  exact congrArg _ (IsoA.ext (faith m d (((d.functor m).mul X Y).hom_isIso.cancel_left.mp he)))
end

section
variable {d} {X X' : d.cat T} {a : IsoA (tUnit _) X} {b : IsoA (tUnit _) X'}

private theorem unit_iff :
    Token.unit d a = Token.unit d b ↔
      X = X' ∧ HEq a.hom b.hom := by
  constructor
  · intro h; cases h; exact ⟨rfl,.refl _⟩
  · rintro ⟨rfl,h⟩; exact congrArg _ (IsoA.ext (eq_of_heq h))

private theorem unit_cancel : X = X' →
    m.token (.unit d a) = m.token (.unit d b) →
    Token.unit d a = Token.unit d b := by
  rintro rfl h
  rw [Map.token, Map.token, unit_iff] at h
  have he := eq_of_heq h.2
  exact congrArg _ (IsoA.ext (faith m d (((d.functor m).unit).hom_isIso.cancel_left.mp he)))
end

section
variable {d} {X X' : T.C} {P P' : T.G} {a : IsoA (T.η X) P} {b : IsoA (T.η X') P'}

private theorem fiber_iff :
    Token.fiber a = Token.fiber b ↔
      X = X' ∧ P = P' ∧ HEq a.hom b.hom := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl,.refl _⟩
  · rintro ⟨rfl,rfl,h⟩; exact congrArg _ (IsoA.ext (eq_of_heq h))

private theorem fiber_cancel : X = X' → P = P' →
    m.token (.fiber a) = m.token (.fiber b) →
    Token.fiber a = Token.fiber b := by
  rintro rfl rfl h
  rw [Map.token, Map.token, fiber_iff] at h
  have he := eq_of_heq h.2.2
  exact congrArg _ (IsoA.ext (m.faithfulG ((m.fiber.app X).hom_isIso.cancel_left.mp he)))
end

end

variable [Serre.Available.{0}] {L : Arith} {l : ALim U R (Map.id L)}
  {a : ∀ i, Deck (R i)}
  (j : Jury l) (r s : Trial U a)
  {N : Arith} {m : Map N L} (e : DeckLift m)

def ballot : Map r.T N :=
  (e.lift r.deck (j.vote r) (j.strong r)).choose

theorem ballot_strong : (ballot j r e).Strong :=
  (e.lift r.deck (j.vote r) (j.strong r)).choose_spec.1

theorem ballot_deck : (ballot j r e).Decked r.deck e.deck :=
  (e.lift r.deck (j.vote r) (j.strong r)).choose_spec.2.1

theorem ballot_seq : (ballot j r e).seq m = j.vote r :=
  (e.lift r.deck (j.vote r) (j.strong r)).choose_spec.2.2.1

theorem ballot_g (P : r.T.G) :
    (ballot j r e).g P = e.pick ((j.vote r).send ⟨_,r.deck P⟩) :=
  (e.lift r.deck (j.vote r) (j.strong r)).choose_spec.2.2.2 P

private theorem strip {x : r.T.Token} {y : s.T.Token}
    (h : (j.vote r).token x = (j.vote s).token y) :
    m.token ((ballot j r e).token x) = m.token ((ballot j s e).token y) := by
  rw [← Map.token_seq, ← Map.token_seq, ballot_seq, ballot_seq]
  exact h

private theorem obj_eq (d : Side) {X : d.cat r.T} {Y : d.cat s.T}
    (h : ∀ᶠ i in U.f, ∃ h k, (d.functor (r.m i h)) X = (d.functor (s.m i k)) Y) :
    (d.functor (j.vote r)) X = (d.functor (j.vote s)) Y ∧
      (d.functor (ballot j r e)) X = (d.functor (ballot j s e)) Y := by
  cases d
  · have w := congrArg Seat.out (j.x_eq r s h)
    refine ⟨w,e.inj ?_⟩
    change ((ballot j r e).seq m).c X = ((ballot j s e).seq m).c Y
    rw [ballot_seq,ballot_seq]
    exact w
  · refine ⟨congrArg Seat.out (j.y_eq r s h),?_⟩
    change (ballot j r e).g X = (ballot j s e).g Y
    rw [ballot_g,ballot_g,j.rigid r s h]

omit [Serre.Available] in
private theorem transport {B : I → Ac} {D : Ac} [∀ i, Tensor (B i)] [Tensor D]
    {n : Aud U.f B D} {x y u v : n.Seat} {p q : I → Prop}
    {X Y : ∀ i, p i → B i} {X' Y' : ∀ i, q i → B i}
    {a : ∀ i h, Mor (X i h) (Y i h)} {b : ∀ i h, Mor (X' i h) (Y' i h)} {f g}
    (ha : x.Holds y p a f) (hb : u.Holds v q b g)
    (e : x = u) (k : y = v)
    (h : ∀ᶠ i in U.f, ∃ h k, HEq (a i h) (b i k)) :
    HEq f g := by
  cases e
  cases k
  exact heq_of_eq (ha.unique hb h)

/-- Predicate on the paired trials. -/
private def ae (r s : Trial U a) (P : ∀ i, r.p i → s.p i → Prop) : Prop :=
  ∀ᶠ i in U.f, ∃ h k, P i h k

omit [Serre.Available] in
private theorem split {P Q : ∀ i, r.p i → s.p i → Prop}
    (h : ae r s (fun i u v => P i u v ∧ Q i u v)) : ae r s P ∧ ae r s Q := by
  constructor
  · filter_upwards [h] with i e
    obtain ⟨u,v,p,_⟩ := e
    exact ⟨_,_,p⟩
  · filter_upwards [h] with i e
    obtain ⟨u,v,_,q⟩ := e
    exact ⟨_,_,q⟩

private theorem arr_collide (d : Side) {X Y : d.cat r.T} {X' Y' : d.cat s.T}
    {f : Mor X Y} {g : Mor X' Y'}
    (h : ae r s (fun i h k => (r.m i h).token (.arr d f) = (s.m i k).token (.arr d g))) :
    (ballot j r e).token (.arr d f) = (ballot j s e).token (.arr d g) := by
  simp only [Map.token, arr_iff] at h
  obtain ⟨hX,h⟩ := split r s h
  obtain ⟨wX,vX⟩ := obj_eq j r s e d hX
  obtain ⟨hY,h⟩ := split r s h
  obtain ⟨wY,vY⟩ := obj_eq j r s e d hY
  refine arr_cancel m vX vY (strip j r s e (x := .arr d f) (y := .arr d g) ?_)
  rw [Map.token, Map.token, arr_iff]
  refine ⟨wX,wY,?_⟩
  cases d
  · exact transport
      ((j.cPencil r).arrow f)
      ((j.cPencil s).arrow g)
      (j.x_eq r s hX) (j.x_eq r s hY) h
  · exact transport
      ((j.gPencil r).arrow f)
      ((j.gPencil s).arrow g)
      (j.y_eq r s hX) (j.y_eq r s hY) h

private theorem mul_collide (d : Side) {X Y Z : d.cat r.T} {X' Y' Z' : d.cat s.T}
    {f : IsoA (X ⊗ₒ Y) Z} {g : IsoA (X' ⊗ₒ Y') Z'}
    (h : ae r s (fun i h k => (r.m i h).token (.mul d f) = (s.m i k).token (.mul d g))) :
    (ballot j r e).token (.mul d f) = (ballot j s e).token (.mul d g) := by
  simp only [Map.token, mul_iff] at h
  obtain ⟨hX,h⟩ := split r s h
  obtain ⟨wX,vX⟩ := obj_eq j r s e d hX
  obtain ⟨hY,h⟩ := split r s h
  obtain ⟨wY,vY⟩ := obj_eq j r s e d hY
  obtain ⟨hZ,h⟩ := split r s h
  obtain ⟨wZ,vZ⟩ := obj_eq j r s e d hZ
  refine mul_cancel m vX vY vZ (strip j r s e (x := .mul d f) (y := .mul d g) ?_)
  rw [Map.token, Map.token, mul_iff]
  refine ⟨wX,wY,wZ,?_⟩
  cases d
  · exact transport
      (((j.cPencil r).tensorator X Y).seq ((j.cPencil r).arrow f.hom))
      (((j.cPencil s).tensorator X' Y').seq ((j.cPencil s).arrow g.hom))
      (congr(Seat.tensor $(j.x_eq r s hX) $(j.x_eq r s hY))) (j.x_eq r s hZ) h
  · exact transport
      (((j.gPencil r).tensorator X Y).seq ((j.gPencil r).arrow f.hom))
      (((j.gPencil s).tensorator X' Y').seq ((j.gPencil s).arrow g.hom))
      (congr(Seat.tensor $(j.y_eq r s hX) $(j.y_eq r s hY))) (j.y_eq r s hZ) h

private theorem unit_collide (d : Side) {X : d.cat r.T} {X' : d.cat s.T}
    {f : IsoA (tUnit _) X} {g : IsoA (tUnit _) X'}
    (h : ae r s (fun i h k => (r.m i h).token (.unit d f) = (s.m i k).token (.unit d g))) :
    (ballot j r e).token (.unit d f) = (ballot j s e).token (.unit d g) := by
  simp only [Map.token, unit_iff] at h
  obtain ⟨hX,h⟩ := split r s h
  obtain ⟨wX,vX⟩ := obj_eq j r s e d hX
  refine unit_cancel m vX (strip j r s e (x := .unit d f) (y := .unit d g) ?_)
  rw [Map.token, Map.token, unit_iff]
  refine ⟨wX,?_⟩
  cases d
  · exact transport
      ((j.cPencil r).unitor.seq ((j.cPencil r).arrow f.hom))
      ((j.cPencil s).unitor.seq ((j.cPencil s).arrow g.hom))
      rfl (j.x_eq r s hX) h
  · exact transport
      ((j.gPencil r).unitor.seq ((j.gPencil r).arrow f.hom))
      ((j.gPencil s).unitor.seq ((j.gPencil s).arrow g.hom))
      rfl (j.y_eq r s hX) h

private theorem fiber_collide {X : r.T.C} {X' : s.T.C} {P : r.T.G} {P' : s.T.G}
    {f : IsoA (r.T.η X) P} {g : IsoA (s.T.η X') P'}
    (h : ae r s (fun i h k => (r.m i h).token (.fiber f) = (s.m i k).token (.fiber g))) :
    (ballot j r e).token (.fiber f) = (ballot j s e).token (.fiber g) := by
  simp only [Map.token, fiber_iff] at h
  obtain ⟨hX,h⟩ := split r s h
  obtain ⟨wX,vX⟩ := obj_eq j r s e .c hX
  obtain ⟨hP,h⟩ := split r s h
  obtain ⟨wP,vP⟩ := obj_eq j r s e .g hP
  refine fiber_cancel m vX vP (strip j r s e (x := .fiber f) (y := .fiber g) ?_)
  rw [Map.token, Map.token, fiber_iff]
  refine ⟨wX,wP,?_⟩
  exact transport
    ((j.fiber r X).seq ((j.gPencil r).arrow f.hom))
    ((j.fiber s X').seq ((j.gPencil s).arrow g.hom))
    (congrArg _ (j.x_eq r s hX)) (j.y_eq r s hP) h


theorem collide {x : r.T.Token} {y : s.T.Token}
    (h : ∀ᶠ i in U.f, ∃ h k, (r.m i h).token x = (s.m i k).token y) :
    (ballot j r e).token x = (ballot j s e).token y := by
  obtain ⟨i,c,d,g⟩ := h.exists
  cases x <;> cases y <;> rw [Map.token, Map.token] at g <;> try contradiction
  case obj.obj z X w Y =>
    cases (Token.obj.inj g).1
    have hh : ∀ᶠ i in U.f, ∃ h k, (z.functor (r.m i h)) X = (z.functor (s.m i k)) Y := by
      filter_upwards [h] with i e
      obtain ⟨_,_,k⟩ := e
      exact ⟨_,_,eq_of_heq (Token.obj.inj k).2⟩
    exact congrArg (Token.obj z) (obj_eq j r s e z hh).2
  case arr.arr =>
    cases (Token.arr.inj g).1; exact arr_collide j r s e _ h
  case mul.mul =>
    cases (Token.mul.inj g).1; exact mul_collide j r s e _ h
  case unit.unit =>
    cases (Token.unit.inj g).1; exact unit_collide j r s e _ h
  case fiber.fiber => exact fiber_collide j r s e h

private def wins (x : ∀ i, (R i).Token) (z : N.Token) : Prop :=
  ∃ (r : Trial U a) (t : r.T.Token),
    (∀ᶠ i in U.f, ∀ h, (r.m i h).token t = x i) ∧ (ballot j r e).token t = z

private theorem counting (a : ∀ i, Deck (R i)) :
    ∃ f : (∀ i, (R i).Token) → N.Token,
      (∀ x y, (∀ᶠ i in U.f, x i = y i) → f x = f y) ∧
      ∀ (r : Trial U a) t x, (∀ᶠ i in U.f, ∀ h, (r.m i h).token t = x i) →
        (ballot j r e).token t = f x := by
  classical
  have : Nonempty N.Token := ⟨.obj .c 0⟩
  refine ⟨fun x => Classical.epsilon (wins (a := a) j e x), ?_, ?_⟩
  · intro x y h
    refine congrArg _ (funext fun z => propext ?_)
    unfold wins
    refine exists_congr fun r => exists_congr fun t => and_congr (eventually_congr ?_) .rfl
    filter_upwards [h] with i hi
    rw [hi]
  · intro r t x h
    have hw : ∃ z, wins (a := a) j e x z := ⟨_,r,t,h,rfl⟩
    obtain ⟨s,u,k,he⟩ := Classical.epsilon_spec hw
    refine Eq.trans (collide j r s e ?_) he
    filter_upwards [r.large,s.large,h,k] with i p q hi ki
    exact ⟨p,q,(hi p).trans (ki q).symm⟩

end Cones

open Cones

theorem cones [Serre.Available.{0}] [TrimStrict] [TrimFactorAPI] [ReflectionAPI]
    [LimitsAPI] [GoodModelAPI] : UltraConeAPI where
  cone {I} u ci R _ _ a := by
    let U : UFrame I := ⟨u⟩
    have : U.CI := ⟨ci⟩
    obtain ⟨L,l,compat,compl,-⟩ := LimitsAPI.wide U R
    obtain ⟨S,s,bij,equiv,strong,reg,dense,trim,-⟩ := TrimStrict.trim L
    have := ReflectionAPI.compatible strong
    have := s.reflect_complete equiv
    have : Full S := { }
    obtain ⟨N,full,trim,m,⟨e⟩⟩ := s.exists_lift strong equiv bij
    obtain ⟨model⟩ := GoodModelAPI.model l.pass
    obtain ⟨q⟩ := model.aud_square
    let j : Jury l := ⟨model,q⟩
    obtain ⟨f,c,w⟩ := counting j e a
    refine ⟨N,full,trim,e.deck,f,c,?_⟩
    intro T _ _ deck p large b bs bc
    let r : Trial U a := ⟨T,inferInstance,inferInstance,deck,p,large,b,bs,bc⟩
    exact ⟨_,ballot_strong j r e,ballot_deck j r e,w r⟩
  returns := Deck.returns

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
