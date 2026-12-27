module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.PairPull

/-!
# Comparing tuples through pull

A bridge has two systems with vertices transported to a common
diagram category via pulls. If the pulls fix internal cuts of the list,
then a coincidence at the vertices compatible with edge transports
induces a coincidence on tuples (unique through the legs).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C D V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] [Category* D] [Abelian D] [Category* V] [Abelian V]
  {S : Scene ι T} {P : Pull T C V} {Q : Pull T D V}

variable {K L : Finset ι} {i j k : ι} {F G : List (Edge ι)}

variable [LinearOrder ι]

lemma Pull.Rigid.pins (r : P.Rigid S K) (w : Snoc L K j) : P.Pins S L j :=
  fun _ hi => r (w.sub hi) w.mem (w.lt hi)

omit [LinearOrder ι] in
lemma Bundle.slot_isZero (X : Bundle S C) (h : IsZero X.obj) (F : List (Edge ι)) :
    IsZero (X.slot F) :=
  h.of_epi (X.π F)

namespace PosSys

section

variable (X : PosSys S C K) {Z : T ⥤ V}

/-- Adding the last vertex exhibits the longer tuple as a pair. -/
abbrev lastPair (w : Snoc L K j) : PPair (X.cap w).req where
  bundle := X.tuple
  short := X.res w.sub
  top := X.leg w.mem
  shape := X.step w
  leg hi F e := by
    rw [PosSys.Cap.arm, On.pre_ar, X.res_leg_assoc]
    exact X.law _ _ _ _ e

lemma pull_slot_ext (r : P.Rigid S K) (out : Outside K F)
    {f g : Z ⟶ P.u.obj (X.tuple.slot F)}
    (legs : ∀ ⦃i⦄ (hi : i ∈ K),
      f ≫ P.u.map ((X.leg hi).ar F .nil) = g ≫ P.u.map ((X.leg hi).ar F .nil)) :
    f = g := by
  induction K using Snoc.induction with
  | empty =>
    exact (P.u.map_isZero (X.tuple.slot_isZero X.isZero F)).eq_of_tgt _ _
  | step L K j w ih =>
    apply (X.lastPair w).pull_slot_ext (r.pins w) (out.mono w.sub)
    · apply ih (X.sub w.sub) (r.sub w.sub) (out.mono w.sub)
      intro i hi
      simp only [lastPair]
      rw [Category.assoc, Category.assoc,
        ← P.u.map_comp, X.res_leg]
      exact legs _
    · exact legs w.mem

lemma pull_ext (r : P.Rigid S K)
    {f g : Z ⟶ P.u.obj X.tuple.obj}
    (legs : ∀ ⦃i⦄ (hi : i ∈ K),
      f ≫ P.u.map (X.leg hi).hom = g ≫ P.u.map (X.leg hi).hom) :
    f = g :=
  X.pull_slot_ext r .nil legs

end

/-- Bridge of systems. -/
structure Bridge (P : Pull T C V) (Q : Pull T D V)
    (X : PosSys S C K) (Y : PosSys S D K) where
  left : P.Rigid S K
  right : Q.Rigid S K
  v {i : ι} (hi : i ∈ K) : Coinc P Q (X.v hi) (Y.v hi)
  edge {i j : ι} (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) :
    P.u.map ((X.t hi hj lt).ar _ .refl) ≫
        ((v hj).slot (left.slot hi hj lt) (right.slot hi hj lt)).hom =
      ((v hi).slot (left.slot hi hj lt) (right.slot hi hj lt)).hom ≫
        Q.u.map ((Y.t hi hj lt).ar _ .refl)

namespace Bridge

attribute [reassoc] edge

variable {X X' : PosSys S C K} {Y Y' : PosSys S D K}
    (b : Bridge P Q X Y)

abbrev sub (s : L ⊆ K) : Bridge P Q (X.sub s) (Y.sub s) where
  left := b.left.sub s
  right := b.right.sub s
  v hi := b.v (s hi)
  edge hi hj := b.edge (s hi) (s hj)

lemma exists_tuple :
    ∃ e : Coinc P Q X.tuple Y.tuple, ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map (X.leg hi).hom ≫ (b.v hi).hom = e.hom ≫ Q.u.map (Y.leg hi).hom := by
  induction K using Snoc.induction with
  | empty =>
    exact ⟨⟨(P.u.map_isZero X.isZero).iso (Q.u.map_isZero Y.isZero)⟩, fun _ hi => by simp at hi⟩
  | step L K j w ih =>
    obtain ⟨s, leg⟩ := ih (b.sub w.sub)
    obtain ⟨e, hs, ht⟩ := (X.lastPair w).pull_exists (Y.lastPair w)
      (b.left.pins w) (b.right.pins w) s (b.v w.mem) (by
        intro i hi
        rw [PosSys.Cap.arm, PosSys.Cap.arm, On.pre_ar, On.pre_ar,
          P.u.map_comp, Q.u.map_comp, Category.assoc]
        have h := s.slot_sq
          ((b.left.pins w).slot hi) ((b.right.pins w).slot hi) (b.v (w.sub hi))
          _ _ (leg hi)
        rw [b.edge, ← Category.assoc, h, Category.assoc])
    refine ⟨e, fun i hi => ?_⟩
    rcases w.cases hi with hi' | rfl
    · rw [← X.res_leg_hom w.sub hi', ← Y.res_leg_hom w.sub hi',
        P.u.map_comp, Q.u.map_comp, Category.assoc]
      rw [leg hi', ← Category.assoc, hs, Category.assoc]
    · exact ht

/-- Coincidence on tuples. -/
def tuple : Coinc P Q X.tuple Y.tuple :=
  b.exists_tuple.choose

@[reassoc]
lemma leg (hi : i ∈ K) :
    P.u.map (X.leg hi).hom ≫ (b.v hi).hom =
      b.tuple.hom ≫ Q.u.map (Y.leg hi).hom :=
  b.exists_tuple.choose_spec hi

@[reassoc]
lemma leg_rev (hi : i ∈ K) :
    b.tuple.hom ≫ Q.u.map (Y.leg hi).hom =
      P.u.map (X.leg hi).hom ≫ (b.v hi).hom :=
  (b.leg hi).symm

@[reassoc]
lemma leg_slot (p : P.Slot S F) (q : Q.Slot S F) (hi : i ∈ K) :
    P.u.map ((X.leg hi).ar F .nil) ≫ ((b.v hi).slot p q).hom =
      (b.tuple.slot p q).hom ≫ Q.u.map ((Y.leg hi).ar F .nil) :=
  Coinc.slot_sq _ _ _ _ _ _ (b.leg hi)

@[reassoc]
lemma res (s : L ⊆ K) :
    P.u.map (X.res s).hom ≫ (b.sub s).tuple.hom =
      b.tuple.hom ≫ Q.u.map (Y.res s).hom := by
  apply (Y.sub s).pull_ext (b.right.sub s)
  intro i hi
  rw [Category.assoc, leg_rev, ← P.u.map_comp_assoc, X.res_leg_hom]
  rw [Category.assoc, ← Q.u.map_comp, Y.res_leg_hom, leg_rev]

@[reassoc]
lemma gr (w : Snoc L K j) :
    P.u.map (X.step w).gr ≫
        b.tuple.hom =
      ((b.v w.mem).dip (b.left.pins w).div (b.right.pins w).div).hom ≫
        Q.u.map (Y.step w).gr := by
  apply Y.pull_ext b.right
  intro i hi
  rw [Category.assoc, leg_rev, ← P.u.map_comp_assoc, Category.assoc, ← Q.u.map_comp]
  rcases w.cases hi with hi' | rfl
  · erw [X.step_old w hi', Y.step_old w hi']
    simp
  · erw [(X.step w).comm, (Y.step w).comm]
    exact (b.v hi).dip_in _ _

@[reassoc]
lemma map (b' : Bridge P Q X' Y') (f : Hom [] X X') (g : Hom [] Y Y')
    (sq : ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map (f.v hi).hom ≫ (b'.v hi).hom = (b.v hi).hom ≫ Q.u.map (g.v hi).hom) :
    P.u.map (f.map .nil).hom ≫ b'.tuple.hom = b.tuple.hom ≫ Q.u.map (g.map .nil).hom := by
  apply Y'.pull_ext b.right
  intro i hi
  rw [Category.assoc, leg_rev, ← P.u.map_comp_assoc, f.map_leg_hom, Category.assoc,
    ← Q.u.map_comp, g.map_leg_hom, Q.u.map_comp, leg_rev_assoc,
    P.u.map_comp, Category.assoc, sq]

@[reassoc]
lemma slot_map (b' : Bridge P Q X' Y') (p : P.Slot S F) (q : Q.Slot S F)
    (out : Outside K F) (f : Hom F X X') (g : Hom F Y Y')
    (sq : ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map ((f.v hi).ar F .refl) ≫ ((b'.v hi).slot p q).hom =
      ((b.v hi).slot p q).hom ≫ Q.u.map ((g.v hi).ar F .refl)) :
    P.u.map ((f.map out).ar F .refl) ≫ (b'.tuple.slot p q).hom =
      (b.tuple.slot p q).hom ≫ Q.u.map ((g.map out).ar F .refl) := by
  apply Y'.pull_slot_ext b.right out
  intro i hi
  rw [Category.assoc, ← leg_slot, ← P.u.map_comp_assoc, f.map_leg, Category.assoc,
    ← Q.u.map_comp, g.map_leg, Q.u.map_comp, ← leg_slot_assoc,
    P.u.map_comp, Category.assoc, sq]

end Bridge

end PosSys

namespace NegSys

section

variable (X : NegSys S C K) {Z : T ⥤ V}

/-- Adding the last vertex exhibits the longer tuple as a pair. -/
abbrev lastPair (w : Snoc L K j) : NPair (X.cap w).req where
  bundle := X.tuple
  short := X.res w.sub
  top := X.leg w.mem
  shape := X.step w
  leg hi F e := by
    rw [NegSys.Cap.arm, On.post_ar, Category.assoc, X.res_leg]
    exact X.law _ _ _ _ e

lemma pull_slot_ext (r : P.Rigid S K) (out : Outside K F) (hz : Stiff S K Z)
    {f g : P.u.obj (X.tuple.slot F) ⟶ Z}
    (legs : ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map ((X.leg hi).ar F .nil) ≫ f = P.u.map ((X.leg hi).ar F .nil) ≫ g) :
    f = g := by
  induction K using Snoc.induction with
  | empty =>
    exact (P.u.map_isZero (X.tuple.slot_isZero X.isZero F)).eq_of_src _ _
  | step L K j w ih =>
    apply (X.lastPair w).pull_slot_ext (r.pins w) (out.mono w.sub)
      (fun _ hi => hz (w.sub hi) w.mem (w.lt hi))
    · apply ih (X.sub w.sub) (r.sub w.sub) (out.mono w.sub) (hz.sub w.sub)
      intro i hi
      simp only [lastPair]
      rw [← P.u.map_comp_assoc, X.res_leg, ← P.u.map_comp_assoc, X.res_leg]
      exact legs _
    · exact legs w.mem

lemma pull_ext (r : P.Rigid S K) (hz : Stiff S K Z)
    {f g : P.u.obj X.tuple.obj ⟶ Z}
    (legs : ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map (X.leg hi).hom ≫ f = P.u.map (X.leg hi).hom ≫ g) :
    f = g :=
  X.pull_slot_ext r .nil hz legs

end

/-- Bridge of systems. -/
structure Bridge (P : Pull T C V) (Q : Pull T D V)
    (X : NegSys S C K) (Y : NegSys S D K) where
  left : P.Rigid S K
  right : Q.Rigid S K
  v {i : ι} (hi : i ∈ K) : Coinc P Q (X.v hi) (Y.v hi)
  edge {i j : ι} (hi : i ∈ K) (hj : j ∈ K) (lt : i < j) :
    P.u.map ((X.t hi hj lt).ar _ .refl) ≫
        ((v hi).slot (left.slot hi hj lt) (right.slot hi hj lt)).hom =
      ((v hj).slot (left.slot hi hj lt) (right.slot hi hj lt)).hom ≫
        Q.u.map ((Y.t hi hj lt).ar _ .refl)

namespace Bridge

attribute [reassoc] edge

variable {X X' : NegSys S C K} {Y Y' : NegSys S D K}
    (b : Bridge P Q X Y)

abbrev sub (s : L ⊆ K) : Bridge P Q (X.sub s) (Y.sub s) where
  left := b.left.sub s
  right := b.right.sub s
  v hi := b.v (s hi)
  edge hi hj := b.edge (s hi) (s hj)

lemma exists_tuple :
    ∃ e : Coinc P Q X.tuple Y.tuple, ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map (X.leg hi).hom ≫ e.hom = (b.v hi).hom ≫ Q.u.map (Y.leg hi).hom := by
  induction K using Snoc.induction with
  | empty =>
    exact ⟨⟨(P.u.map_isZero X.isZero).iso (Q.u.map_isZero Y.isZero)⟩, fun _ hi => by simp at hi⟩
  | step L K j w ih =>
    obtain ⟨s, leg⟩ := ih (b.sub w.sub)
    obtain ⟨e, hs, ht⟩ := (X.lastPair w).pull_exists (Y.lastPair w)
      (b.left.pins w) (b.right.pins w) s (b.v w.mem) (by
        intro i hi
        rw [NegSys.Cap.arm, NegSys.Cap.arm, On.post_ar, On.post_ar,
          P.u.map_comp, Q.u.map_comp, Category.assoc]
        have h := (b.v (w.sub hi)).slot_sq
          ((b.left.pins w).slot hi) ((b.right.pins w).slot hi) s
          _ _ (leg hi)
        rw [h, b.edge_assoc])
    refine ⟨e, fun i hi => ?_⟩
    rcases w.cases hi with hi' | rfl
    · rw [← X.res_leg_hom w.sub hi', ← Y.res_leg_hom w.sub hi',
        P.u.map_comp, Q.u.map_comp, Category.assoc]
      rw [hs, ← Category.assoc, leg hi', Category.assoc]
    · exact ht

/-- Coincidence on tuples. -/
def tuple : Coinc P Q X.tuple Y.tuple :=
  b.exists_tuple.choose

@[reassoc]
lemma leg (hi : i ∈ K) :
    P.u.map (X.leg hi).hom ≫ b.tuple.hom =
      (b.v hi).hom ≫ Q.u.map (Y.leg hi).hom :=
  b.exists_tuple.choose_spec hi

@[reassoc]
lemma leg_rev (hi : i ∈ K) :
    (b.v hi).hom ≫ Q.u.map (Y.leg hi).hom =
      P.u.map (X.leg hi).hom ≫ b.tuple.hom :=
  (b.leg hi).symm

@[reassoc]
lemma leg_slot (p : P.Slot S F) (q : Q.Slot S F) (hi : i ∈ K) :
    P.u.map ((X.leg hi).ar F .nil) ≫ (b.tuple.slot p q).hom =
      ((b.v hi).slot p q).hom ≫ Q.u.map ((Y.leg hi).ar F .nil) :=
  Coinc.slot_sq _ _ _ _ _ _ (b.leg hi)

@[reassoc]
lemma res (s : L ⊆ K) :
    P.u.map (X.res s).hom ≫ b.tuple.hom =
      (b.sub s).tuple.hom ≫ Q.u.map (Y.res s).hom := by
  apply (X.sub s).pull_ext (b.left.sub s) ((Stiff.pull b.right _).sub s)
  intro i hi
  rw [← P.u.map_comp_assoc, X.res_leg_hom, leg_assoc, ← Q.u.map_comp, Y.res_leg_hom, leg]

@[reassoc]
lemma gr (w : Snoc L K j) :
    P.u.map (X.step w).gr ≫
        ((b.v w.mem).rise (b.left.pins w).div (b.right.pins w).div).hom =
      b.tuple.hom ≫
        Q.u.map (Y.step w).gr := by
  apply X.pull_ext b.left (Stiff.pull b.right ((Y.v w.mem).twist _))
  intro i hi
  erw [leg_assoc, ← P.u.map_comp_assoc, ← Q.u.map_comp]
  rcases w.cases hi with hi' | rfl
  · erw [X.step_old w hi', Y.step_old w hi']
    simp
  · erw [(X.step w).comm, (Y.step w).comm]
    exact (b.v hi).rise_out _ _

@[reassoc]
lemma map (b' : Bridge P Q X' Y') (f : Hom [] X X') (g : Hom [] Y Y')
    (sq : ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map (f.v hi).hom ≫ (b'.v hi).hom = (b.v hi).hom ≫ Q.u.map (g.v hi).hom) :
    P.u.map (f.map .nil).hom ≫ b'.tuple.hom = b.tuple.hom ≫ Q.u.map (g.map .nil).hom := by
  apply X.pull_ext b.left (Stiff.pull b.right _)
  intro i hi
  rw [← P.u.map_comp_assoc, f.map_leg_hom, leg_assoc, ← Q.u.map_comp, g.map_leg_hom,
    P.u.map_comp, Category.assoc, leg, ← Category.assoc, sq, Category.assoc, Q.u.map_comp]

@[reassoc]
lemma slot_map (b' : Bridge P Q X' Y') (p : P.Slot S F) (q : Q.Slot S F)
    (out : Outside K F) (f : Hom F X X') (g : Hom F Y Y')
    (sq : ∀ ⦃i⦄ (hi : i ∈ K),
      P.u.map ((f.v hi).ar F .refl) ≫ ((b'.v hi).slot p q).hom =
      ((b.v hi).slot p q).hom ≫ Q.u.map ((g.v hi).ar F .refl)) :
    P.u.map ((f.map out).ar F .refl) ≫ (b'.tuple.slot p q).hom =
      (b.tuple.slot p q).hom ≫ Q.u.map ((g.map out).ar F .refl) := by
  apply X.pull_slot_ext b.left out (Stiff.slot b.right out _)
  intro i hi
  rw [← P.u.map_comp_assoc, f.map_leg, leg_slot_assoc, ← Q.u.map_comp, g.map_leg,
    P.u.map_comp, Category.assoc, leg_slot, ← Category.assoc, sq, Category.assoc, Q.u.map_comp]

end Bridge

end NegSys

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
