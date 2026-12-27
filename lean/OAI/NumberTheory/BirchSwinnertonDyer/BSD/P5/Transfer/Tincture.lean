module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Linen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Glimmer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Casing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.InkSlot

/-!
# Indigo: the exact cell image of a rational arrow

Use this even when objects are not definitionally equal to a preferred
specification (e.g., two equivalent spellings of a start or end depth).
With this interface we can lift the rational meters to casings in Ink.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory

variable {I J : Type} {C : Context} {u : Profile I}

open Spindle Panel P3.Vol

open Invariant

abbrev skyA (C : Context) := stellar C.R.W
abbrev skyQ (C : Context) := rational C.R.W

lemma sky_eq (C : Context) : skyA C = silk C ⋙ skyQ C := rfl

/-- Matching objects. -/
def Cobalt (C : Context) (M : I → Raw C.R.A) (A : I → InkCat C) : Prop :=
  (fun i => (A i).raw) = M

variable {M N K : I → Raw C.R.A} {A B D : I → InkCat C}

/-- Underlying cell; non-abbreviation (avoid large WHNF during kernel defeq checks). -/
def spark (f : dot u A ⟶ dot u B) (i : I) :
    (A i).obj ⟶ (B i).obj := (f.cell i).hom

lemma spark_ext {f g : dot u A ⟶ dot u B} (h : ∀ i, spark f i = spark g i) : f = g :=
  Hom.cell_ext fun i => InkCat.hom_ext (h i)

lemma spark_id (i : I) : spark (𝟙 (dot u A)) i = 𝟙 _ := by
  rw [spark,Hom.cell_id]
  rfl

lemma spark_comp (f : dot u A ⟶ dot u B) (g : dot u B ⟶ dot u D) (i) :
    spark (f ≫ g) i = spark f i ≫ spark g i := by
  rw [spark,Hom.cell_comp]
  rfl

lemma spark_zero (i : I) : spark (0 : dot u A ⟶ dot u B) i = 0 := rfl

lemma spark_add (f g : dot u A ⟶ dot u B) (i) :
    spark (f + g) i = spark f i + spark g i := rfl

def tinted (f : ∀ i, (A i).obj ⟶ (B i).obj)
    (s : ∀ i, (A i).Allows (B i) (f i)) (w : Weight u (fun _ => 0) f) :
    dot u A ⟶ dot u B :=
  dotMap (fun i => ⟨_,s i⟩) w

lemma spark_tinted (f : ∀ i, (A i).obj ⟶ (B i).obj)
    (s : ∀ i, (A i).Allows (B i) (f i)) (w : Weight u (fun _ => 0) f) (i) :
    spark (tinted f s w) i = f i := rfl

lemma sq_spark {g : dot u A ⟶ dot u B} (h : SubQ u (spark g)) : Good g :=
  ⟨fun e k => (h.reindex e).rescale k (u.reindex e).lin⟩

lemma allows_skyA {X Y : InkCat C} {f : X.raw ⟶ Y.raw} (h : f.over (block C)) :
    X.Allows Y ((skyA C).map f) :=
  InkCat.allows_complex (.lit h)

lemma allows_skyQ {X Y : InkCat C} {f : Arrow X.raw Y.raw} (h : f.over (yarn C)) :
    X.Allows Y ((skyQ C).map f) := by
  let ρ := C.R.W.actArch
  refine InkCat.allows_complex (f := (Ban.evalRaw ρ).map f) (fun i j => ?_)
  change End.of (Ban.evalIncl ρ _ i ≫ (Ban.evalRaw ρ).map f ≫ Ban.evalProj ρ _ j) ∈ _
  rw [Ban.evalIncl_map_proj]
  exact C.R.arch_of_mem_Λsupport (h j i)

structure Indigo {C : Context} {M N : I → Raw C.R.A} {A B : I → InkCat C}
    (f : ∀ i, Arrow (M i) (N i))
    (g : dot u A ⟶ dot u B) : Prop where
  src : Cobalt C M A
  tgt : Cobalt C N B
  cell (i) : HEq (spark g i) ((skyQ C).map (f i))

namespace Indigo
variable {f f' : ∀ i, Arrow (M i) (N i)}
    {g g' : dot u A ⟶ dot u B}

lemma lifts (a : Cobalt C M A) (b : Cobalt C N B)
    (s : ∀ i, (f i).over (yarn C)) (w : Ordinary u f) : ∃ g : dot u A ⟶ dot u B, Indigo f g := by
  cases a; cases b
  exact ⟨tinted _ (fun i => allows_skyQ (s i)) w.rational, rfl,rfl,fun _ => .rfl⟩

lemma cheap (h : Indigo f g) (w : SubQ u f) : Good g := by
  cases h.src; cases h.tgt
  exact sq_spark (w.rational.congr fun i => eq_of_heq (h.cell i).symm)

lemma eq (h : Indigo f g) (k : Indigo f' g') (e : ∀ i, f i = f' i) : g = g' :=
  spark_ext fun i => eq_of_heq ((h.cell i).trans (by rw [e]; exact (k.cell i).symm))

lemma comp {p : ∀ i, Arrow (N i) (K i)} {q : dot u B ⟶ dot u D}
    (h : Indigo f g) (j : Indigo p q) :
    Indigo (fun i => f i ≫ p i) (g ≫ q) := by
  cases h.src; cases h.tgt; cases j.tgt
  refine ⟨rfl,rfl, fun i => ?_⟩
  rw [spark_comp,eq_of_heq (h.cell i),eq_of_heq (j.cell i),(skyQ C).map_comp]

lemma id (a : Cobalt C M A) :
    Indigo (fun i => (𝟙 _ : Arrow (M i) (M i))) (𝟙 (dot u A)) := by
  cases a
  exact ⟨rfl,rfl,fun i => by rw [spark_id,(skyQ C).map_id]; rfl⟩

lemma zero (a : Cobalt C M A) (b : Cobalt C N B) :
    Indigo (fun i => (0 : Arrow (M i) (N i))) (0 : dot u A ⟶ dot u B) := by
  cases a; cases b
  exact ⟨rfl,rfl,fun i => by rw [spark_zero,(skyQ C).map_zero]⟩

lemma add (h : Indigo f g) (k : Indigo f' g') :
    Indigo (fun i => f i + f' i) (g + g') := by
  cases h.src; cases h.tgt
  exact ⟨rfl,rfl,fun i => by
    rw [spark_add,eq_of_heq (h.cell i),eq_of_heq (k.cell i),(skyQ C).map_add]⟩

lemma sum (a : Cobalt C M A) (b : Cobalt C N B)
    (s : Finset J)
    {f : J → ∀ i, Arrow (M i) (N i)}
    {g : J → (dot u A ⟶ dot u B)}
    (h : ∀ j, Indigo (f j) (g j)) :
    Indigo (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (u:=u) a b
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

end Indigo

abbrev skyAll (C : Context) (_ : I) := C.model.axes

variable {f : RawArrow M N} {g : dot u A ⟶ dot u B}

lemma Warrant.indigo (h : Warrant u (skyAll C) f)
    (a : Cobalt C M A) (b : Cobalt C N B) :
    ∃ g : dot u A ⟶ dot u B, Indigo f g :=
  Indigo.lifts a b h.over h.ordinary

lemma Stamp.good (h : Stamp u (skyAll C) f) (i : Indigo f g) :
    Good g :=
  i.cheap h.deal.affordable

namespace Meter

variable (x : Meter u (skyAll C) M) (a : Cobalt C M A)

abbrev slab (i : I) : InkCat C := ⟨x.disk i, x.over i⟩

lemma slab_eq : Cobalt C x.disk x.slab := rfl

def give : dot u A ⟶ dot u x.slab := (x.put_ok.indigo a x.slab_eq).choose
def take : dot u x.slab ⟶ dot u A := (x.run_ok.indigo x.slab_eq a).choose

lemma blue_give : Indigo x.put (x.give a) := Exists.choose_spec _
lemma blue_take : Indigo x.run (x.take a) := Exists.choose_spec _

lemma pair : x.give a ≫ x.take a = 𝟙 _ :=
  ((x.blue_give a).comp (x.blue_take a)).eq (.id a) x.id

@[reducible] def casing : Casing (dot u A) :=
  ⟨_, x.give a,x.take a,by rw [x.pair,Category.comp_id],
   x.stamp.good ((x.blue_take a).comp (x.blue_give a)),
   by rw [x.pair, sub_self]; exact Soot.zero⟩

lemma perfect : (x.casing a).Perfect := x.pair a

lemma mundane (h : Idle x) : (x.casing a).Mundane :=
  ⟨h.put.good (x.blue_give a),h.run.good (x.blue_take a)⟩

variable {x a} {y : Meter u (skyAll C) N} {b : Cobalt C N B}

lemma fare_out (h : Stamp u (skyAll C) (fun i => x.run i ≫ f i)) (i : Indigo f g) :
    (x.casing a).Fare Casing.plain g :=
  (Casing.to_plain ..).mpr (h.good ((x.blue_take a).comp i))

lemma fare (h : x.Fare y f) (i : Indigo f g) :
    (x.casing a).Fare (y.casing b) g :=
  h.stamp.good ((x.blue_take a).comp (i.comp (y.blue_give b)))

lemma retract (h : x.HasRetract y f) (i : Indigo f g) :
    ∃ r, (y.casing b).Fare (x.casing a) r ∧ g ≫ r = 𝟙 _ :=
  let ⟨_,p,h⟩ := h
  let ⟨_,l⟩ := p.warrant.indigo b a
  ⟨_, fare p l, (i.comp l).eq (.id a) h⟩

lemma detect (h : x.HasRetract y f) (i : Indigo f g) :
    (x.casing a).Detect (y.casing b) g := by
  obtain ⟨r,p,e⟩ := retract (a:=a) (b:=b) h i
  refine ⟨_,p.comp (x.casing a).pay_put,?_⟩
  change _ ≫ _ ≫ (r ≫ x.give a) ≫ x.take a = _
  rw [Category.assoc,x.pair,Category.comp_id,e,Category.comp_id]

lemma seat (h : x.HasSeat y f) (i : Indigo f g) :
    (x.casing a).Seat (y.casing b) g := by
  obtain ⟨_,p,h⟩ := h
  obtain ⟨r,l⟩ := p.warrant.indigo b a
  refine ⟨_, (fare (a:=b) (b:=a) p l).comp (x.casing a).pay_put, ?_⟩
  change (r ≫ x.give a) ≫ x.take a ≫ _ = _
  rw [Category.assoc,reassoc_of% x.pair]
  exact (l.comp i).eq (.id b) h

lemma decode [Fintype J]
    {f : J → RawArrow M N} {g : J → (dot u A ⟶ dot u B)}
    (m : Cobalt C N B)
    (r : J → RawArrow N M)
    (p : ∀ j, Stamp u (skyAll C) (fun i => r j i ≫ x.put i))
    (e : ∀ i, ∑ j, f j i ≫ r j i = 𝟙 _)
    (h : ∀ j, Indigo (f j) (g j)) :
    (x.casing a).Decode Casing.plain g := by
  have k j : Warrant u (skyAll C) (r j) :=
    ((p j).warrant.comp x.run_ok).congr (by simp [Meter.id])
  choose l hl using fun j => (k j).indigo m a
  refine ⟨l, fun j => (Casing.from_plain ..).mpr ((p j).good ((hl j).comp (x.blue_give a))), ?_⟩
  rw [(Indigo.sum a a Finset.univ (fun j => (h j).comp (hl j))).eq (.id a) e,
    Category.comp_id]

end Meter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
