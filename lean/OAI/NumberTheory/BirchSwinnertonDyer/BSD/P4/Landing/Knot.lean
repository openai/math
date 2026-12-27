module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Bed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Layers

/-!
# Recording arrows across a faithful forgetful step and a realization step
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category

variable {H C D : Type*} [Category* H] [Category* C] [Category* D]
variable (U : D ⥤ H) (V : D ⥤ C)

/-- Relating objects in H (weak depth) and C (local), through D (strong depth).
U will be faithful and V the realization; we allow working with a subobject
on the C side, as we usually start with integral versions. -/
structure Knot (U : D ⥤ H) (V : D ⥤ C) where
  X : D
  A : C
  i : A ⟶ V.obj X
  mono : Mono i

namespace Knot

/-- With full realized object. -/
abbrev tops (X : D) : Knot U V := ⟨X, _, 𝟙 _, inferInstance⟩

variable {U V}

abbrev weak (x : Knot U V) : H := U.obj x.X
abbrev full (x : Knot U V) : Knot U V := tops U V x.X

variable {x y z : Knot U V}

/-- Recording an arrow across the passage from weak depth to strong depth
and realization, and optionally to a restriction of the latter arrow. -/
def Lash (x y : Knot U V) (f : x.weak ⟶ y.weak) (a : x.A ⟶ y.A) : Prop :=
  ∃ g : x.X ⟶ y.X, U.map g = f ∧ x.i ≫ V.map g = a ≫ y.i

namespace Lash

variable {f f' : x.weak ⟶ y.weak} {a a' : x.A ⟶ y.A}

lemma congr (h : x.Lash y f a) (e : f = f') (d : a = a') : x.Lash y f' a' := e ▸ d ▸ h

lemma top {X Y : D} (g : X ⟶ Y) :
    (tops U V X).Lash (tops U V Y) (U.map g) (V.map g) :=
  ⟨g, rfl, (id_comp _).trans (comp_id _).symm⟩

lemma id (x : Knot U V) : x.Lash x (𝟙 _) (𝟙 _) :=
  ⟨𝟙 _, U.map_id _, by rw [V.map_id, id_comp, comp_id]⟩

lemma to_full (x : Knot U V) : x.Lash x.full (𝟙 _) x.i :=
  ⟨𝟙 _, U.map_id _, by rw [V.map_id]⟩

lemma from_full (x : Knot U V) [IsIso x.i] : x.full.Lash x (𝟙 _) (inv x.i) :=
  ⟨𝟙 _, U.map_id _, by rw [V.map_id, comp_id, IsIso.inv_hom_id]⟩

lemma comp (h : x.Lash y f a) {g : y.weak ⟶ z.weak} {b : y.A ⟶ z.A} (k : y.Lash z g b) :
    x.Lash z (f ≫ g) (a ≫ b) := by
  obtain ⟨r,rfl,hr⟩ := h
  obtain ⟨s,rfl,hs⟩ := k
  refine ⟨r ≫ s, U.map_comp .., ?_⟩
  rw [V.map_comp, ← assoc, hr, assoc, hs, assoc]

lemma square [U.Faithful] (h : x.Lash y f a) {g : x.X ⟶ y.X} (e : U.map g = f) :
    x.i ≫ V.map g = a ≫ y.i := by
  obtain ⟨g',rfl,hg⟩ := h
  rwa [U.map_injective e]

lemma settle [U.Faithful] (h : x.Lash y f a) (k : x.Lash y f' a')
    (e : f = f') : a = a' := by
  obtain ⟨g,rfl,hg⟩ := h
  have := y.mono
  rw [← cancel_mono y.i, ← hg, k.square e]

lemma restrict (h : x.Lash y.full f (a ≫ y.i)) : x.Lash y f a := by
  obtain ⟨g,rfl,hg⟩ := h
  exact ⟨g,rfl,hg.trans (comp_id _)⟩

def lift (h : x.Lash y f a) : x.X ⟶ y.X := h.choose

lemma forget (h : x.Lash y f a) : U.map h.lift = f := h.choose_spec.1
lemma realizes (h : x.Lash y f a) : x.i ≫ V.map h.lift = a ≫ y.i := h.choose_spec.2

end Lash

variable {f f' : x.weak ⟶ y.weak} {a a' : x.A ⟶ y.A}

section
variable {E : Type*} [Category* E] (F : C ⥤ E) [F.PreservesMonomorphisms]

abbrev post (x : Knot U V) : Knot U (V ⋙ F) :=
  have := x.mono
  ⟨x.X, F.obj x.A, F.map x.i, inferInstanceAs (Mono (F.map x.i))⟩

lemma Lash.post (h : x.Lash y f a) : (x.post F).Lash (y.post F) f (F.map a) :=
  ⟨h.lift, h.forget, (F.map_comp ..).symm.trans <|
    (congrArg F.map h.realizes).trans (F.map_comp ..)⟩

lemma Lash.post_top {X : D} :
    ((tops U V X).post F).Lash (tops U (V ⋙ F) X) (𝟙 _) (𝟙 _) :=
  (Lash.to_full _).congr rfl (F.map_id _)
end

variable [Preadditive C] [Preadditive D] [Preadditive H] [U.Additive] [V.Additive]

open Preadditive

lemma Lash.zero (x y : Knot U V) : x.Lash y 0 0 :=
  ⟨0, U.map_zero _ _, by simp⟩

lemma Lash.add (h : x.Lash y f a) (k : x.Lash y f' a') :
    x.Lash y (f+f') (a+a') :=
  ⟨h.lift + k.lift, by rw [U.map_add, h.forget, k.forget],
    by rw [V.map_add, comp_add, add_comp, h.realizes, k.realizes]⟩

lemma Lash.neg (h : x.Lash y f a) :
    x.Lash y (-f) (-a) :=
  ⟨-h.lift, by rw [U.map_neg, h.forget],
    by rw [V.map_neg, comp_neg, neg_comp, h.realizes]⟩

lemma Lash.sub (h : x.Lash y f a) (k : x.Lash y f' a') :
    x.Lash y (f-f') (a-a') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

lemma Lash.sum {α : Type*} {f : α → (x.weak ⟶ y.weak)} {a : α → (x.A ⟶ y.A)}
    (s : Finset α) (h : ∀ i, x.Lash y (f i) (a i)) :
    x.Lash y (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero ..
  | insert i s e ih => rw [Finset.sum_insert e, Finset.sum_insert e]; exact (h i).add ih

lemma Lash.nsmul (h : x.Lash y f a) (n : ℕ) : x.Lash y (n • f) (n • a) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; exact .zero ..
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

/-- Combine two knots using chosen sums on each side. -/
abbrev join (x y : Knot U V) (s : BinSum x.X y.X) (t : BinSum x.A y.A) : Knot U V where
  X := s.pt
  A := t.pt
  i := t.map (s.image V) x.i y.i
  mono := by
    constructor
    intro _ g h e
    have := x.mono
    have := y.mono
    apply t.hom_ext
    · rw [← cancel_mono x.i, assoc, assoc, ← t.map_fst (s.image V) x.i y.i,
        ← assoc, e, assoc]
    · rw [← cancel_mono y.i, assoc, assoc, ← t.map_snd (s.image V) x.i y.i,
        ← assoc, e, assoc]

/-- Three knots related as direct sum. -/
structure Spread (x y z : Knot U V) (s : SumFrame x.weak y.weak z.weak)
    (t : SumFrame x.A y.A z.A) : Prop where
  fst : z.Lash x s.fst t.fst
  snd : z.Lash y s.snd t.snd
  inl : x.Lash z s.inl t.inl
  inr : y.Lash z s.inr t.inr

lemma spread_join (x y : Knot U V) (s : BinSum x.X y.X) (t : BinSum x.A y.A) :
    Spread x y (join x y s t) (s.image U).fixed t.fixed where
  fst := ⟨s.fst, rfl, t.map_fst (s.image V) _ _⟩
  snd := ⟨s.snd, rfl, t.map_snd (s.image V) _ _⟩
  inl := ⟨s.inl, rfl, (t.inl_map (s.image V) _ _).symm⟩
  inr := ⟨s.inr, rfl, (t.inr_map (s.image V) _ _).symm⟩

lemma spread_tops {X Y Z : D} (s : SumFrame X Y Z) :
    Spread (tops U V X) (tops U V Y) (tops U V Z) (s.image U) (s.image V) where
  fst := .top s.fst
  snd := .top s.snd
  inl := .top s.inl
  inr := .top s.inr

variable {s : SumFrame x.weak y.weak z.weak} {t : SumFrame x.A y.A z.A} {w : Knot U V}

lemma Spread.left (h : Spread x y z s t)
    {f : z.weak ⟶ w.weak} {a : z.A ⟶ w.A}
    (l : x.Lash w (s.inl ≫ f) (t.inl ≫ a)) (r : y.Lash w (s.inr ≫ f) (t.inr ≫ a)) :
    z.Lash w f a := by
  have p := (h.fst.comp l).add (h.snd.comp r)
  simpa only [← assoc, ← add_comp, s.total, t.total, id_comp] using p

lemma Spread.right (h : Spread x y z s t)
    {f : w.weak ⟶ z.weak} {a : w.A ⟶ z.A}
    (l : w.Lash x (f ≫ s.fst) (a ≫ t.fst)) (r : w.Lash y (f ≫ s.snd) (a ≫ t.snd)) :
    w.Lash z f a := by
  have p := (l.comp h.inl).add (r.comp h.inr)
  simpa only [assoc, ← comp_add, s.total, t.total, comp_id] using p

end Knot

open Rec Knot

section
variable [Preadditive D] [Preadditive C]

/-- Two slot systems and a hook between them after realization.
We usually compute `hook` by duplication; it's given as data so it can also
be literally identity for slots with full realization. -/
structure Hawser (U : D ⥤ H) (V : D ⥤ C) [V.Additive] where
  X : Slots D
  A : Slots C
  i (n : ℤ) : A.lane n ⟶ V.obj (X.lane n)
  mono (n : ℤ) : Mono (i n)
  hook (n : ℤ) : A.term n ⟶ V.obj (X.term n) := A.dia (X.image V) i n
  hook_eq (n : ℤ) : hook n = A.dia (X.image V) i n := by intros; rfl

variable [V.Additive]

namespace Hawser

abbrev tops (X : Slots D) : Hawser U V where
  X := X
  A := X.image V
  i _ := 𝟙 _
  mono _ := inferInstance
  hook _ := 𝟙 _
  hook_eq n := (Slots.dia_id _ n).symm

variable {U V} (x y : Hawser U V)

abbrev lane (n : ℤ) : Knot U V := ⟨_,_,_,x.mono n⟩

abbrev term (n : ℤ) : Knot U V :=
  ⟨_,_,x.hook n, by
    rw [x.hook_eq]
    exact (join (x.lane (n-1)) (x.lane n) (x.X.sum n) (x.A.sum n)).mono⟩

variable [Preadditive H] [U.Additive]

abbrev weak : Slots H := x.X.image U

lemma spread (n : ℤ) :
    Spread (x.lane (n-1)) (x.lane n) (x.term n)
      (x.weak.sum n).fixed (x.A.sum n).fixed where
  fst := ⟨(x.X.sum n).fst, rfl, by
    change x.hook n ≫ _ = _
    rw [x.hook_eq]; exact x.A.dia_fst (x.X.image V) ..⟩
  snd := ⟨(x.X.sum n).snd, rfl, by
    change x.hook n ≫ _ = _
    rw [x.hook_eq]; exact x.A.dia_snd (x.X.image V) ..⟩
  inl := ⟨(x.X.sum n).inl, rfl, by
    change _ = _ ≫ x.hook n
    rw [x.hook_eq]; exact (x.A.inl_dia (x.X.image V) x.i n).symm⟩
  inr := ⟨(x.X.sum n).inr, rfl, by
    change _ = _ ≫ x.hook n
    rw [x.hook_eq]; exact (x.A.inr_dia (x.X.image V) x.i n).symm⟩

lemma feed (b : Rest) (n : ℤ) :
    (x.lane (b.idx n)).Lash (x.term n) (x.weak.feed b n) (x.A.feed b n) := by
  cases b
  · exact (x.spread n).inl
  · exact (x.spread n).inr

lemma tap (b : Rest) (n : ℤ) :
    (x.term n).Lash (x.lane (b.idx n)) (x.weak.tap b n) (x.A.tap b n) := by
  cases b
  · exact (x.spread n).fst
  · exact (x.spread n).snd

variable {w : Knot U V}

lemma from_feed (n : ℤ) {f : x.weak.term n ⟶ w.weak} {a : x.A.term n ⟶ w.A}
    (h : ∀ b : Rest, (x.lane (b.idx n)).Lash w
      (x.weak.feed b n ≫ f) (x.A.feed b n ≫ a)) :
    (x.term n).Lash w f a :=
  (x.spread n).left (h .echo) (h .new)

lemma from_tap (n : ℤ) {f : w.weak ⟶ x.weak.term n} {a : w.A ⟶ x.A.term n}
    (h : ∀ b : Rest, w.Lash (x.lane (b.idx n))
      (f ≫ x.weak.tap b n) (a ≫ x.A.tap b n)) :
    w.Lash (x.term n) f a :=
  (x.spread n).right (h .echo) (h .new)

lemma dia {f : ∀ n, x.weak.lane n ⟶ y.weak.lane n}
    {a : ∀ n, x.A.lane n ⟶ y.A.lane n}
    (h : ∀ n, (x.lane n).Lash (y.lane n) (f n) (a n)) (n : ℤ) :
    (x.term n).Lash (y.term n) (x.weak.dia y.weak f n) (x.A.dia y.A a n) :=
  x.from_feed n fun b =>
    ((h _).comp (y.feed b n)).congr (Slots.feed_dia ..).symm
      (Slots.feed_dia ..).symm

lemma d0 (n : ℤ) :
    (x.term n).Lash (x.term (n+1)) (x.weak.d0 n) (x.A.d0 n) := by
  refine ⟨x.X.d0 n, x.X.map_d0 U n, ?_⟩
  change x.hook _ ≫ _ = _ ≫ x.hook _
  rw [x.X.map_d0 V n, x.hook_eq, x.hook_eq]
  exact x.A.d0_dia ..

end Hawser
end

variable [Abelian C] [Preadditive D]
  [HasLimitsOfShape ℕᵒᵖ C] [HasColimitsOfShape ℕ C]
variable {p : ℕ} {K : Keel C D p}

namespace Keel.Moor

variable {I : Type*} [Category* I] {E : I ⥤ D} {F : I ⥤ C}
  (m : K.Moor E F)

abbrev knot (X : I) : Knot U K.rev :=
  ⟨E.obj X, F.obj X, m.hook X, (m.hooked X).mono⟩

lemma lash {X Y : I} (f : X ⟶ Y) :
    (m.knot U X).Lash (m.knot U Y) (U.map (E.map f)) (F.map f) :=
  ⟨E.map f, rfl, (m.naturality f).symm⟩

end Keel.Moor

variable {U}

lemma Hawser.tie (x : Hawser U K.rev) (h : ∀ n, K.Tie (x.i n)) (n : ℤ)
    (s : K.Sober (x.X.sum n).fixed) :
    K.Tie (x.hook n) := by
  refine ⟨(x.term n).mono, ?_⟩
  rw [x.hook_eq, Slots.dia, BinSum.imageSubobject_map, (h _).wt_eq, (h _).wt_eq]
  exact s.wt_bin.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
