module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Induction

/-!
# Partitioning the slots of a bundle
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network


open OC Filter
open Classical

variable {ι : Type}

structure Part (U L R : Set ι) : Prop where
  union : U = L ∪ R
  disj : ∀ i ∈ L, i ∉ R

namespace Part

variable {U L R : Set ι} (h : Part U L R)
include h

lemma left : L ⊆ U := by rw [h.union]; exact Set.subset_union_left
lemma right : R ⊆ U := by rw [h.union]; exact Set.subset_union_right

lemma cases {i} (hi : i ∈ U) : i ∈ L ∨ i ∈ R := by rwa [h.union] at hi

lemma flip : Part U R L := ⟨h.union.trans (Set.union_comm ..), fun _ hi g => h.disj _ g hi⟩

def slot : L ⊕ R ≃ U :=
  Equiv.ofBijective (Sum.elim (Set.inclusion h.left) (Set.inclusion h.right)) (by
    constructor
    · rintro (⟨i,hi⟩ | ⟨i,hi⟩) (⟨j,hj⟩ | ⟨j,hj⟩) e <;>
        obtain rfl : i = j := congrArg Subtype.val e
      · rfl
      · exact (h.disj _ hi hj).elim
      · exact (h.disj _ hj hi).elim
      · rfl
    · rintro ⟨i,hi⟩
      rcases h.cases hi with hi | hi
      · exact ⟨.inl ⟨_,hi⟩,rfl⟩
      · exact ⟨.inr ⟨_,hi⟩,rfl⟩)

lemma sum [Finite ι] {M : Type} [AddCommMonoid M] (f : ι → M) :
    ∑ᶠ i : U, f i = (∑ᶠ i : L, f i) + ∑ᶠ i : R, f i := by
  rw [← finsum_comp_equiv h.slot]; exact finsum_sum_type _

lemma prod [Finite ι] {M : Type} [CommMonoid M] (f : U → M) :
    ∏ᶠ i, f i = (∏ᶠ i : L, f ⟨i,h.left i.2⟩) * ∏ᶠ i : R, f ⟨i,h.right i.2⟩ := by
  let := Fintype.ofFinite L
  let := Fintype.ofFinite R
  rw [← finprod_comp_equiv h.slot, finprod_eq_prod_of_fintype, Fintype.prod_sum_type,
    finprod_eq_prod_of_fintype,finprod_eq_prod_of_fintype]
  rfl

def tuple (F : ι → Type) : (∀ i : U, F i) ≃ (∀ i : L, F i) × (∀ i : R, F i) :=
  ((Equiv.piCongrLeft (fun i : U => F i) h.slot).symm.trans
    (Equiv.sumPiEquivProdPi (fun i => F (h.slot i))))

end Part

variable {s : Scale}
variable {A B A' B' C : Bundle s}

abbrev sub (A : Bundle s) (U : Set A.Slot) : Bundle s := A.sub (· ∈ U)

def Part.iso {U L R : Set A.Slot} (h : Part U L R) :
    Iso (sub A U) (sub A L ⊗ᵦ sub A R) where
  slot := h.slot
  grade := by rintro (_|_) <;> rfl
  time := by rintro (_|_) <;> rfl
  wire _ := Sum.rec (fun _ => .refl _) (fun _ => .refl _)
  row k := h.tuple (fun i => (A.wire i).basis k)
  reads _ _ := by rintro (_|_) <;> rfl
  score k a := by
    rw [Bundle.score_pair]
    conv_rhs => unfold Bundle.score; rw [← finsum_comp_equiv h.slot]
    rw [finsum_sum_type]; rfl

def allIso (A : Bundle s) {U : Set A.Slot} (h : ∀ i, i ∈ U) : Iso A (sub A U) :=
  Iso.localMatch ⟨Subtype.val,fun i => ⟨_,h i⟩,fun _ => rfl,fun _ => rfl⟩ (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => .refl _) fun _ _ _ => rfl

def emptyIso (A : Bundle s) {U : Set A.Slot} (h : ∀ i, i ∉ U) : Iso (sub A U) .one :=
  letI : IsEmpty (sub A U).Slot := ⟨fun i => h _ i.2⟩
  .empty _

def sameIso (A : Bundle s) {U V : Set A.Slot} (h : ∀ i, i ∈ U ↔ i ∈ V) :
    Iso (sub A U) (sub A V) :=
  Iso.localMatch (Equiv.subtypeEquivRight (fun i => (h i).symm)) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => .refl _) fun _ _ _ => rfl

def cross (A B C : Bundle s) : Iso (A ⊗ᵦ B ⊗ᵦ C) (B ⊗ᵦ A ⊗ᵦ C) :=
  (Iso.assoc ..).symm.trans ((Iso.pair (.comm ..) (.refl _)).trans (.assoc ..))

def last (A B C : Bundle s) : Iso ((A ⊗ᵦ B) ⊗ᵦ C) ((A ⊗ᵦ C) ⊗ᵦ B) :=
  (Iso.assoc ..).trans ((Iso.pair (.refl _) (.comm ..)).trans (.symm (.assoc ..)))

def grid (A B C D : Bundle s) :
    Iso ((A ⊗ᵦ B) ⊗ᵦ (C ⊗ᵦ D)) ((A ⊗ᵦ C) ⊗ᵦ (B ⊗ᵦ D)) :=
  (Iso.assoc ..).trans ((Iso.pair (.refl _) (cross ..)).trans (.symm (.assoc ..)))

lemma route_fst (r : Route (A ⊗ᵦ B) (A' ⊗ᵦ B'))
    (left : ∀ i, ∃ j, r.slot (.inl i) = .inl j)
    (right : ∀ i, ∃ j, r.slot (.inr i) = .inr j) :
    ∃ f : Route A A', ∀ k a b, (r.row k (a,b)).1 = f.row k a := by
  choose g hg using left
  let e : A'.Slot ≃ A.Slot := Equiv.ofBijective g (by
    constructor
    · intro x y h
      exact Sum.inl.inj (r.slot.injective (by rw [hg,hg,h]))
    · intro y
      obtain ⟨x|x,h⟩ := r.slot.surjective (.inl y)
      · exact ⟨_,Sum.inl.inj ((hg x).symm.trans h)⟩
      · obtain ⟨_,h'⟩ := right x; cases h'.symm.trans h)
  have step (i : A'.Slot) (j) (h : r.slot (.inl i) = j) :
      ((A ⊗ᵦ B).wire j).grade = (A'.wire i).grade ∧ (A ⊗ᵦ B).time j = A'.time i ∧
      ∀ k, ∃ w : ((A ⊗ᵦ B).wire j).basis k → (A'.wire i).basis k, ∀ a,
        A'.tuple k (r.row k a).1 i = w ((A ⊗ᵦ B).tuple k a j) := by
    subst j
    exact ⟨r.grade _,r.time _,fun k => ⟨_,fun a => r.reads k a (.inl i)⟩⟩
  choose w hw using fun k i => (step i _ (hg i)).2.2 k
  let f : Route A A' :=
    { slot := e
      grade := fun i => (step _ _ (hg i)).1
      time := fun i => (step _ _ (hg i)).2.1
      wire := w
      row := fun k a => (A'.tuple k).symm fun i => w k i (A.tuple k a (e i))
      reads := fun k a i => by rw [Equiv.apply_symm_apply] }
  refine ⟨f,fun k a b => (A'.tuple k).injective (funext fun i => ?_)⟩
  rw [f.reads]
  exact hw ..

lemma route_snd (r : Route (A ⊗ᵦ B) (A' ⊗ᵦ B'))
    (left : ∀ i, ∃ j, r.slot (.inl i) = .inl j)
    (right : ∀ i, ∃ j, r.slot (.inr i) = .inr j) :
    ∃ f : Route B B', ∀ k a b, (r.row k (a,b)).2 = f.row k b := by
  obtain ⟨f,hf⟩ := route_fst ((Iso.comm ..).route.trans (r.trans (Iso.comm ..).route))
    (fun i => by
      obtain ⟨j,h⟩ := right i
      refine ⟨j,?_⟩
      have := congrArg Sum.swap h; exact this)
    (fun i => by
      obtain ⟨j,h⟩ := left i
      refine ⟨j,?_⟩
      have := congrArg Sum.swap h; exact this)
  exact ⟨f,fun k a b => hf k b a⟩

variable {Z : Bundle s}

lemma route_split (r : Route (A ⊗ᵦ Z) (B ⊗ᵦ C))
    (cut : ∀ i j, r.slot (.inl i) ≠ .inr j) :
    ∃ (L R : Bundle s) (e : Iso A (L ⊗ᵦ R)) (f : Route L B) (g : Route (R ⊗ᵦ Z) C),
      ∀ k a z, r.row k (a,z) = (f.row k (e.row k a).1, g.row k ((e.row k a).2,z)) := by
  let P : Set A.Slot := {i | ∃ b, r.slot (.inl b) = .inl i}
  let L := sub A P
  let R := sub A Pᶜ
  let e : Iso A (L ⊗ᵦ R) :=
    (allIso A (U := Set.univ) (by simp)).trans
      (Part.iso ⟨(Set.union_compl_self P).symm,fun _ h h' => h' h⟩)
  let d : Iso (A ⊗ᵦ Z) (L ⊗ᵦ R ⊗ᵦ Z) := (e.pair (.refl Z)).trans (.assoc ..)
  let r' := d.symm.route.trans r
  have h₀ i j (h : r.slot i = d.slot j) : r'.slot i = j :=
    d.slot.symm_apply_eq.mpr h
  have left i : ∃ j, r'.slot (.inl i) = .inl j := by
    cases h : r.slot (.inl i) with
    | inl j => exact ⟨⟨j,i,h⟩,h₀ _ _ h⟩
    | inr j => exact (cut _ _ h).elim
  have right i : ∃ j, r'.slot (.inr i) = .inr j := by
    cases h : r.slot (.inr i) with
    | inl j =>
      refine ⟨.inl ⟨j,?_⟩,h₀ _ _ h⟩
      rintro ⟨_,h'⟩
      cases r.slot.injective (h'.trans h.symm)
    | inr j => exact ⟨.inr j,h₀ _ _ h⟩
  obtain ⟨f,hf⟩ := route_fst r' left right
  obtain ⟨g,hg⟩ := route_snd r' left right
  refine ⟨_,_,e,f,g,fun k a z => ?_⟩
  have : r.row k (a,z) = r'.row k (d.row k (a,z)) :=
    congrArg (r.row k) ((d.row k).symm_apply_apply _).symm
  rw [this]
  exact Prod.ext (hf k _ _) (hg k _ _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Network
