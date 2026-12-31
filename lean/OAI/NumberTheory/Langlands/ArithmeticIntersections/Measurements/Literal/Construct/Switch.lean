module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bundle.Slots

/-!
# Realizing row switches

An arbitrary matched routing among ordinary-coordinate slots, with
arbitrary row functions on matched pairs, can be obtained from tensor,
composition, exchange and single-time routing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

variable {s : Scale}

scoped infixr:82 " ⋈ " => Slots.pair
export Bundle (ofSlots)

@[elab_as_elim]
theorem slots_induction {P : Slots s → Prop} (one : P .one)
    (leaf : ∀ x t, P (.leaf x t))
    (pair : ∀ X Y, P X → P Y → P (X ⋈ Y)) (X : Slots s) : P X := by
  obtain ⟨⟨u,w⟩,t⟩ := X
  change Shape.pos u → ℝ at t
  induction u with
  | one =>
    convert one
  | leaf => exact leaf (w ()) (t ())
  | pair a b ih jh =>
    have h := pair _ _ (ih (w ∘ Sum.inl) (t ∘ Sum.inl)) (jh (w ∘ Sum.inr) (t ∘ Sum.inr))
    convert h
    all_goals funext i; cases i <;> rfl

abbrev RowFun (X Y : Slots s) := ∀ k, (ofSlots X).Row k → (ofSlots Y).Row k

inductive Switch : (X Y : Slots s) → RowFun X Y → Prop
  | instant {X Y f} (g : (ofSlots X).grade = (ofSlots Y).grade)
      (t) (x : (ofSlots X).At t) (y : (ofSlots Y).At t) : Switch X Y f
  | tensor {X Y Z W f g} : Switch X Y f → Switch Z W g →
      Switch (X ⋈ Z) (Y ⋈ W) (fun k x => (f k x.1, g k x.2))
  | trans {X Y Z f g} : Switch X Y f → Switch Y Z g →
      Switch X Z (fun k x => g k (f k x))
  | exch (X Y Z W) :
      Switch ((X ⋈ Y) ⋈ (Z ⋈ W)) ((X ⋈ Z) ⋈ (Y ⋈ W))
        (fun _ x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))

variable {A B C D : Bundle s}

def exch (A B C D : Bundle s) :
    Iso ((A ⊗ᵦ B) ⊗ᵦ (C ⊗ᵦ D)) ((A ⊗ᵦ C) ⊗ᵦ (B ⊗ᵦ D)) :=
  (Iso.assoc ..).trans (((Iso.refl _).pair
    (((Iso.assoc ..).symm.trans ((Iso.comm ..).pair (.refl _))).trans (.assoc ..))).trans
    (Iso.assoc ..).symm)


lemma partition (X : Slots s) (p : (ofSlots X).Slot → Prop) :
    ∃ (Y Z : Slots s) (e : Iso (ofSlots X) (ofSlots (Y ⋈ Z))),
      (∀ i, p (e.slot (.inl i))) ∧ (∀ j, ¬ p (e.slot (.inr j))) ∧
      Switch X (Y ⋈ Z) (fun k => e.row k) := by
  induction X using slots_induction with
  | one =>
    exact ⟨.one, .one, (Iso.right _).symm, fun i => (nomatch i), fun i => (nomatch i),
      .instant (Iso.right _).grades.symm 0 (fun i => (nomatch i)) (fun i => (nomatch i))⟩
  | leaf x t =>
    by_cases h : p ()
    · exact ⟨.leaf x t, .one, (Iso.right _).symm, fun _ => h, fun i => (nomatch i),
        .instant (Iso.right _).grades.symm t (fun _ => rfl) (@Sum.rec _ _ _ (fun _ => rfl) (fun i => Empty.elim i))⟩
    · exact ⟨.one, .leaf x t, (Iso.left _).symm, fun i => (nomatch i), fun _ => h,
        .instant (Iso.left _).grades.symm t (fun _ => rfl) (@Sum.rec _ _ _ (fun i => Empty.elim i) (fun _ => rfl))⟩
  | pair _ _ ih jh =>
    obtain ⟨Y,Z,e,a,b,h⟩ := ih (p ∘ Sum.inl)
    obtain ⟨U,V,d,c,g,h'⟩ := jh (p ∘ Sum.inr)
    exact ⟨Y ⋈ U, Z ⋈ V, (e.pair d).trans
      (exch (ofSlots Y) (ofSlots Z) (ofSlots U) (ofSlots V)),
      @Sum.rec _ _ _ a c, @Sum.rec _ _ _ b g,
      (h.tensor h').trans (.exch Y Z U V)⟩


lemma slot_factor {α β γ δ : Type} (e : α ⊕ β ≃ γ ⊕ δ)
    (h : ∀ i, (e (.inl i)).isLeft = true) (k : ∀ i, ¬ (e (.inr i)).isLeft = true) :
    ∃ (l : α ≃ γ) (r : β ≃ δ), e.symm = Equiv.sumCongr l.symm r.symm := by
  choose l a using fun i => Sum.isLeft_iff.mp (h i)
  choose r b using fun i => Sum.isRight_iff.mp (by simpa using k i)
  have he : ⇑e = Sum.map l r := by funext x; cases x <;> [apply a; apply b]
  obtain ⟨p,q⟩ := Sum.map_bijective.mp (he ▸ e.bijective)
  exact ⟨.ofBijective l p, .ofBijective r q, congrArg Equiv.symm
    (show e = Equiv.sumCongr (.ofBijective l p) (.ofBijective r q) from Equiv.ext (congrFun he))⟩

def route (e : B.Slot ≃ A.Slot)
    (g : ∀ i, (A.wire (e i)).grade = (B.wire i).grade) (t : ∀ i, A.time (e i) = B.time i)
    (w : ∀ k i, (A.wire (e i)).basis k → (B.wire i).basis k) :
    Route A B where
  slot := e
  grade := g
  time := t
  wire := w
  row k a := (B.tuple k).symm fun i => w k i (A.tuple k a (e i))
  reads := by simp


lemma route_factor (e : Route (A ⊗ᵦ B) (C ⊗ᵦ D))
    (h : ∀ i, Sum.isLeft (e.slot.symm (.inl i)) = true)
    (k : ∀ i, ¬ Sum.isLeft (e.slot.symm (.inr i)) = true) :
    ∃ (l : Route A C) (r : Route B D), e.row = (l.pair r).row := by
  obtain ⟨s,g,t,w,u,hu⟩ := e
  obtain ⟨l,r,h⟩ := slot_factor s.symm h k
  rw [Equiv.symm_symm] at h
  subst s
  let x : Route A C := route l.symm (fun i => g (.inl i)) (fun i => t (.inl i))
    (fun n i => w n (.inl i))
  let y : Route B D := route r.symm (fun i => g (.inr i)) (fun i => t (.inr i))
    (fun n i => w n (.inr i))
  refine ⟨x,y,?_⟩
  change u = _
  funext n a
  apply ((C ⊗ᵦ D).tuple n).injective
  funext i
  rw [hu, (x.pair y).reads]
  cases i <;> rfl

lemma at_transfer (e : Route A B) {t} (h : B.At t) : A.At t := by
  rintro i
  obtain ⟨j,rfl⟩ := e.slot.surjective i
  exact (e.time j).trans (h j)


theorem switch {X Y : Slots s} (e : Route (ofSlots X) (ofSlots Y)) : Switch X Y e.row := by
  induction Y using slots_induction generalizing X with
  | one =>
    have h : (ofSlots (Slots.one (s := s))).At 0 := fun i => nomatch i
    exact .instant e.grades _ (at_transfer e h) h
  | leaf a t =>
    have h : (ofSlots (.leaf a t)).At t := fun _ => rfl
    exact .instant e.grades _ (at_transfer e h) h
  | pair Y Z ih jh =>
    obtain ⟨U,V,d,f,g,h⟩ := partition X fun i => Sum.isLeft (e.slot.symm i)
    obtain ⟨l,r,w⟩ := route_factor (A := ofSlots U) (B := ofSlots V)
      (C := ofSlots Y) (D := ofSlots Z) (d.symm.route.trans e) f g
    have k : Switch (U ⋈ V) (Y ⋈ Z) (l.pair r).row := (ih l).tensor (jh r)
    rw [← w] at k
    have he : e.row = fun n a => (d.symm.route.trans e).row n (d.row n a) := by
      funext n a
      exact congrArg _ ((d.row n).symm_apply_apply _).symm
    rw [he]
    exact h.trans k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
