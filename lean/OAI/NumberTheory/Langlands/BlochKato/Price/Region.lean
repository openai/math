module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Hom

/-!
# Restricting the region or coupon submodule
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Pre
open scoped Classical
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable {p : Set I} {C : Pre O K s} {M : Submodule K C.V}

structure Region (C : Pre O K s) (p : Set I) (M : Submodule K C.V) : Prop where
  sub : p ⊆ s
  scope : M ≤ C.living p
  unit : C.u ∈ M
  prod {x y} : x ∈ M → y ∈ M → C.t x y ∈ M
  act {i : s} : i.val ∈ p → ∀ a {x}, x ∈ M → C.act i a x ∈ M

theorem region_full (unit : C.u ∈ M)
    (prod : ∀ {x y}, x ∈ M → y ∈ M → C.t x y ∈ M)
    (act : ∀ i a {x}, x ∈ M → C.act i a x ∈ M) :
    C.Region s M :=
  ⟨Set.Subset.refl _, fun _ _ => C.lives_full _, unit, prod, fun {_} _ => act _⟩

theorem region (C : Pre O K s) (hp : p ⊆ s) : C.Region p (C.living p) :=
  ⟨hp, le_rfl, C.lives_u _, Lives.t, fun {_} hi a _ hx => Lives.act hx hi a⟩

namespace Region
variable (r : C.Region p M)

abbrev emb : p ↪ s := ⟨Set.inclusion r.sub, Set.inclusion_injective _⟩

def action (i : p) :
    (C.S (r.emb i)).R →ₛₗ[algebraMap O K] Module.End K M where
  toFun a := (C.act _ a).restrict (fun _ h => r.act i.property a h)
  map_add' a b := LinearMap.ext fun x => Subtype.ext <|
    DFunLike.congr_fun (map_add (C.act _) a b) x.val
  map_smul' a b := LinearMap.ext fun x => Subtype.ext <|
    DFunLike.congr_fun ((C.act _).map_smulₛₗ a b) x.val

def tensor : M →ₗ[K] M →ₗ[K] M where
  toFun x := (C.t x.val).restrict (fun _ h => r.prod x.property h)
  map_add' x y := LinearMap.ext fun z => Subtype.ext <|
    DFunLike.congr_fun (map_add C.t x.val y.val) z.val
  map_smul' a x := LinearMap.ext fun z => Subtype.ext <|
    DFunLike.congr_fun (map_smul C.t a x.val) z.val

@[instance_reducible] def base : Base O K p where
  S i := C.S (r.emb i)
  V := M
  u := ⟨C.u,r.unit⟩
  act := r.action
  t := r.tensor
  law _ a b := LinearMap.ext fun x => Subtype.ext <|
    DFunLike.congr_fun (C.law _ a b) x.val
  commute h a b := LinearMap.ext fun x => Subtype.ext <|
    DFunLike.congr_fun (C.commute (r.emb.injective.ne h) a b).eq x.val

def val : r.base.V →ₗ[K] C.V := M.subtype

lemma inj : Function.Injective r.val := Subtype.val_injective

lemma val_t (x y) : r.val (r.base.t x y) = C.t (r.val x) (r.val y) := rfl
lemma val_act (i a x) : r.val (r.base.act i a x) = C.act (r.emb i) a (r.val x) := rfl
lemma val_u : r.val r.base.u = C.u := rfl

lemma on {q : Finset p} {x} (h : r.base.On q x) : C.On (↑(q.map r.emb)) (r.val x) := by
  intro i hi
  by_cases e : i.val ∈ p
  · let j : p := ⟨i,e⟩
    exact congrArg r.val (h j (fun hj => hi (Finset.mem_map.mpr ⟨j,hj,rfl⟩)))
  · exact r.scope x.property i e

abbrev pullMaps (a : C.Maps) : r.base.Maps := fun i => a (r.emb i)

lemma surj : Function.Surjective r.pullMaps :=
  fun a => ⟨(fun i => if hi : i.val ∈ p then a ⟨i,hi⟩ else 0),
    funext fun j => dite_eq_left j.property⟩

lemma op (q : Finset p) (a x) :
    r.val (r.base.op q (r.pullMaps a) x) = C.op (q.map r.emb) a (r.val x) := by
  induction q using Finset.induction_on with
  | empty => simp
  | @insert i q hi ih =>
    rw [Finset.map_insert,r.base.op_insert hi,C.op_insert (by simpa using hi),
      Module.End.mul_apply,Module.End.mul_apply,val_act,ih]

lemma valid : r.base.Valid where
  localize x := by
    obtain ⟨q,_,h⟩ := C.lives (r.val x)
    refine ⟨q.subtype (· ∈ p), fun i hi => ?_⟩
    exact r.inj (h (r.emb i) (fun e => hi (Finset.mem_subtype.mpr e)))
  support i x := by
    obtain ⟨a,o,e⟩ := C.valid.support (r.emb i) (r.val x)
    exact ⟨a,o,r.inj e⟩
  eu i := r.inj (C.valid.eu _)
  nat i a b x y := r.inj (C.valid.nat (r.emb i) a b (r.val x) (r.val y))
  left q a _ ha := by
    obtain ⟨a, rfl⟩ := r.surj a
    apply r.inj
    refine (r.op q (fun i => (C.S i).L (a i)) _).trans ?_
    simp only [val_t,val_u,op]
    exact C.valid.left _ a (r.on ha)
  right q a _ ha := by
    obtain ⟨a, rfl⟩ := r.surj a
    apply r.inj
    refine (r.op q (fun i => (C.S i).Rho (a i)) _).trans ?_
    simp only [val_t,val_u,op]
    exact C.valid.right _ a (r.on ha)
  braid q a b _ _ ha hb := by
    obtain ⟨a, rfl⟩ := r.surj a
    obtain ⟨b, rfl⟩ := r.surj b
    apply r.inj
    refine (r.op q (fun i => (C.S i).B (a i) (b i)) _).trans ?_
    simp only [val_t,op]
    exact C.valid.braid _ a b (r.on ha) (r.on hb)
  assoc q a b c _ _ _ ha hb hc := by
    obtain ⟨a, rfl⟩ := r.surj a
    obtain ⟨b, rfl⟩ := r.surj b
    obtain ⟨c, rfl⟩ := r.surj c
    apply r.inj
    refine (r.op q (fun i => (C.S i).A (a i) (b i) (c i)) _).trans ?_
    simp only [val_t,op]
    exact C.valid.assoc _ a b c (r.on ha) (r.on hb) (r.on hc)

@[instance_reducible] def pre : Pre O K p where
  toBase := r.base
  valid := r.valid
  frame i := C.frame (r.emb i)

def inc : r.pre.V →ₗ[K] C.V := r.val

def hom : r.pre.Hom C where
  incl := r.sub
  site _ := .id _
  map := r.inc
  act _ _ _ := rfl
  outside hi x := r.scope x.property _ hi
  u := rfl
  t _ _ := rfl

lemma injective : Function.Injective r.inc := r.inj

@[simp] lemma hom_map : r.hom.map = r.inc := rfl

@[simp] lemma inc_u : r.inc r.pre.u = C.u := rfl

@[simp] lemma inc_t (x y) : r.inc (r.pre.t x y) = C.t (r.inc x) (r.inc y) := rfl

lemma inc_act (i a x) : r.inc (r.pre.act i a x) = C.act (r.emb i) a (r.inc x) := rfl

@[simp] lemma inc_mk (x) (h) : r.inc ⟨x,h⟩ = x := rfl

lemma lives_iff {q x} : r.pre.Lives q x ↔ C.Lives q (r.inc x) :=
  ⟨r.hom.lives, fun h i hi => r.injective (h (r.emb i) hi)⟩

lemma gives_iff {q} (sub : q ⊆ p) {α : Type} {x y : α → r.pre.V} :
    r.pre.Gives q x y ↔ C.Gives q (r.inc ∘ x) (r.inc ∘ y) := by
  refine ⟨r.hom.gives, ?_⟩
  rintro ⟨t,ht,a,e⟩
  let u := t.preimage r.emb r.emb.injective.injOn
  have g : u.map r.emb = t := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_preimage.mp hj
    · intro hi
      let j : p := ⟨i, sub (ht hi)⟩
      exact Finset.mem_map.mpr ⟨j,Finset.mem_preimage.mpr hi,rfl⟩
  refine ⟨u, fun _ hi => ht (Finset.mem_preimage.mp hi), r.pullMaps a, fun j => r.injective ?_⟩
  exact (r.op u a (x j)).trans (by rw [g]; exact e j)

lemma supply_iff {q} (sub : q ⊆ p) {x y} :
    r.pre.Supply q x y ↔ C.Supply q (r.inc x) (r.inc y) :=
  r.gives_iff sub

lemma inc_mark_of {m : Mark I} (h : ∀ i : s, i.val ∉ p → m i = 0) :
    r.inc (r.pre.mark m) = C.mark m := by
  obtain ⟨t,ht⟩ := Mark.bounds p (fun _ : Unit => m)
  have g (i : s) (hi : i ∉ t.map r.emb) : m i = 0 := by
    by_cases e : i.val ∈ p
    · exact ht () ⟨i,e⟩ (fun hi' => hi (Finset.mem_map.mpr ⟨_,hi',rfl⟩))
    · exact h i e
  rw [r.pre.mark_eq _ (ht ()), C.mark_eq _ g]
  exact r.op t (C.col m) r.pre.u

lemma inc_mark {m : Mark I} (h : m.On p) : r.inc (r.pre.mark m) = C.mark m :=
  r.inc_mark_of fun i => Mark.on_iff.mp h i

lemma inc_label {m : Mark I} (h : m.On p) (x) :
    r.inc (r.pre.label m x) = C.label m (r.inc x) := by
  simp [label, r.inc_mark h]

lemma inc_tag {q : Finset I} (h : (↑q : Set I) ⊆ p) (j x) :
    r.inc (r.pre.tag q j x) = C.tag q j (r.inc x) :=
  r.inc_label (Mark.on_tag_of_subset h _) _

lemma inc_pair {q : Finset I} (h : (↑q : Set I) ⊆ p) (x y) :
    r.inc (r.pre.pair q x y) = C.pair q (r.inc x) (r.inc y) := by
  simp [pair, r.inc_tag h]

@[simp] lemma inc_power (x n) :
    r.inc (r.pre.power x n) = C.power (r.inc x) n := by
  induction n <;> simp [power, *]

lemma inc_eval {P : Pencil K I} (h : P.On p) (z) :
    r.inc (r.pre.eval P z) = C.eval P (fun j => r.inc (z j)) := by
  simp only [eval,Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  simp only [r.inc_label (h m hm), map_smul]

lemma inc_column {P : Pencil K I} (h : P.On p) (x j) :
    r.inc (r.pre.column P x j) = C.column P (r.inc x) j := by
  simp only [column,Finsupp.sum,map_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [map_smul,r.inc_label (h m hm)]

end Region

abbrev restrict (C : Pre O K s) (hp : p ⊆ s) : Pre O K p :=
  (C.region hp).pre

end Pre

namespace Room

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s p : Set I} (C : Room k s) (hp : p ⊆ s)

/-- Restrict positions and take all coupons living there. Underlying pre-room
is `(C.region hp).pre`, so use the `Pre.Region` lemmas. -/
abbrev restrict : Room k p :=
  C.pull (C.region hp).hom

lemma restrict_pre : (C.restrict hp).toPre = (C.region hp).pre := rfl

def restrictHom : (C.restrict hp).Hom C :=
  C.pullHom _

lemma restrictHom_map : (C.restrictHom hp).map = (C.region hp).inc := rfl

lemma restrict_h (x) :
    (C.restrict hp).h x = C.h ((C.region hp).inc x) := rfl

lemma restrict_width {q : Finset I} (h : (↑q : Set I) ⊆ p) :
    (C.restrict hp).width q = C.width q :=
  ((C.restrictHom hp).width h).symm

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
