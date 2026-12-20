module

public import OAI.NumberTheory.BSD.Cat.Henkin.Defs
import OAI.NumberTheory.BSD.Cat.Henkin.Syntax
import Mathlib.Algebra.Group.Shrink

/-!
# Concrete elements for a regular doctrine

We solve the point-model problem first without size constraints.
Our points are built from eligible Henkin terms, with two terms equal
if their difference eventually evaluates into the bottom predicate.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Doctrine
open AddSeed
universe ℓ u v w
variable {S : AddSeed.{u,v}} (D : Doctrine.{w} S)

@[expose] public section

/-- Interpretation by groups, homomorphisms, and actual subgroups. -/
structure Points where
  α : S.Obj → Type ℓ
  [group (X) : AddCommGroup (α X)]
  map {X Y : S.Obj} (f : X ⟶ₚ Y) : α X →+ α Y
  map_id {X} (x : α X) : map (S.id X) x = x
  map_comp {X Y Z : S.Obj} (g : Y ⟶ₚ Z) (f : X ⟶ₚ Y) (x : α X) :
    map (g ∘ₚ f) x = map g (map f x)
  map_add {X Y : S.Obj} (f g : X ⟶ₚ Y) (x : α X) :
    map (f + g) x = map f x + map g x
  cut {X} (U : D.Cut X) : AddSubgroup (α X)
  cut_bot (X) : cut (⊥ : D.Cut X) = ⊥
  pull {X Y : S.Obj} (f : X ⟶ₚ Y) (V : D.Cut Y) (x : α X) :
    x ∈ cut (D.pull f V) ↔ map f x ∈ cut V
  lift {X Y : S.Obj} (f : X ⟶ₚ Y) (U : D.Cut X) (y : α Y) :
    y ∈ cut (D.push f U) → ∃ x ∈ cut U, map f x = y
  principal {X} (x : α X) :
    ∃ U : D.Cut X, ∀ V, x ∈ cut V ↔ U ≤ V
  attained {X} (U : D.Cut X) :
    ∃ x, ∀ V, x ∈ cut V ↔ U ≤ V

namespace Points

attribute [instance] group
variable {D} (P : D.Points) {X Y : S.Obj}

@[simp] theorem cut_le {U V : D.Cut X} :
    P.cut U ≤ P.cut V ↔ U ≤ V := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := P.attained U
    exact (hx V).mp (h ((hx U).mpr le_rfl))
  · intro h x hx
    obtain ⟨_,k⟩ := P.principal x
    exact (k V).mpr (((k U).mp hx).trans h)

theorem cut_top (X) : P.cut (⊤ : D.Cut X) = ⊤ := by
  apply top_le_iff.mp
  intro x _
  obtain ⟨_,k⟩ := P.principal x
  exact (k ⊤).mpr le_top

theorem cut_inf (U V : D.Cut X) :
    P.cut (U ⊓ V) = P.cut U ⊓ P.cut V := by
  ext x
  obtain ⟨_,k⟩ := P.principal x
  rw [k, D.le_inf, ← k U, ← k V]
  rfl

theorem cut_pull (f : X ⟶ₚ Y) (V : D.Cut Y) :
    P.cut (D.pull f V) = (P.cut V).comap (P.map f) :=
  SetLike.ext (P.pull f V)

theorem cut_push (f : X ⟶ₚ Y) (U : D.Cut X) :
    P.cut (D.push f U) = (P.cut U).map (P.map f) := by
  refine le_antisymm (fun y => P.lift f U y) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (P.pull f _ x).mp (P.cut_le.mpr ((D.gc ..).mp le_rfl) hx)

end Points
end

/-! ## Construction -/

namespace TermModel
variable {X Y : S.Obj}

/-- Use the image of the eligible terms in the space of functions
on environments, to get a group structure for free. -/
def raw (X : S.Obj) : AddSubgroup (∀ e : D.Env, e.A ⟶ₚ X) :=
  AddSubgroup.ofSub
    {a | ∃ t : D.Term X, t.Eligible ∧ ∀ e, e.eval t = a e}
    ⟨0, .zero, by simp [Term.Eligible], by simp [Env.eval]⟩
    (by
      rintro a ⟨t,ht,h⟩ b ⟨u,hu,k⟩
      refine ⟨.sub t u, by rw [Term.Eligible]; exact ⟨ht,hu⟩, fun e => ?_⟩
      rw [Env.eval, h, k, sub_eq_add_neg]
      rfl)

variable {D}

def term (t : D.Term X) (h : t.Eligible) : raw D X :=
  ⟨fun e => e.eval t, t, h, fun _ => rfl⟩

theorem exists_term (a : raw D X) : ∃ t h, term t h = a := by
  obtain ⟨t,h,k⟩ := a.property
  exact ⟨t,h,Subtype.ext (funext k)⟩

def rawMap (D : Doctrine S) (f : X ⟶ₚ Y) : raw D X →+ raw D Y where
  toFun a := ⟨fun e => f ∘ₚ a.val e, by
    obtain ⟨t,h,k⟩ := a.property
    exact ⟨.map f t, by rw [Term.Eligible]; exact h, fun e => by rw [Env.eval, k]⟩⟩
  map_zero' := Subtype.ext (funext fun _ => S.comp_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => S.comp_add ..)

def rawCut (U : D.Cut X) : AddSubgroup (raw D X) :=
  AddSubgroup.ofSub
    {a | Ev (fun e => D.push (a.val e) e.U ≤ U)}
    ⟨0, Ev.all (fun _ => D.push_zero ..)⟩
    (by
      intro a ha b hb
      rw [← sub_eq_add_neg]
      exact (Ev.and ha hb).mono (fun _ h => D.push_sub h.1 h.2))

theorem rawCut_mono {U V : D.Cut X} (h : U ≤ V) : rawCut U ≤ rawCut V :=
  fun _ ha => Ev.mono ha (fun _ hx => hx.trans h)

theorem rawPull (f : X ⟶ₚ Y) (V : D.Cut Y) (a : raw D X) :
    a ∈ rawCut (D.pull f V) ↔ rawMap D f a ∈ rawCut V := by
  have h (e : D.Env) :
      D.push (a.val e) e.U ≤ D.pull f V ↔ D.push (f ∘ₚ a.val e) e.U ≤ V := by
    rw [D.push_comp, D.gc f]
  exact ⟨fun k => Ev.mono k (fun e => (h e).mp), fun k => Ev.mono k (fun e => (h e).mpr)⟩

abbrev Q (D : Doctrine S) (X) := (raw D X) ⧸ rawCut (⊥ : D.Cut X)

def q : raw D X →+ Q D X := QuotientAddGroup.mk' _

theorem surj : Function.Surjective (q (D := D) (X := X)) :=
  QuotientAddGroup.mk'_surjective _

theorem eq {a b : raw D X} : q a = q b ↔ a - b ∈ rawCut (⊥ : D.Cut X) :=
  QuotientAddGroup.eq_iff_sub_mem

def map (D : Doctrine S) (f : X ⟶ₚ Y) : Q D X →+ Q D Y :=
  QuotientAddGroup.map _ _ (rawMap D f)
    (fun a ha => (rawPull f ⊥ a).mp (rawCut_mono bot_le ha))

theorem map_q (f : X ⟶ₚ Y) (a : raw D X) :
    map D f (q a) = q (rawMap D f a) := rfl

def cut (U : D.Cut X) : AddSubgroup (Q D X) := (rawCut U).map q

theorem mem (U : D.Cut X) (a : raw D X) : q a ∈ cut U ↔ a ∈ rawCut U := by
  refine ⟨?_, fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨b,hb,e⟩
  simpa using (rawCut U).sub_mem hb (rawCut_mono bot_le (eq.mp e))

def model (reg : D.Regular) : D.Points where
  α := Q D
  map := map D
  cut := cut
  map_id x := by
    obtain ⟨a,rfl⟩ := surj x
    rw [map_q]
    exact congrArg _ (Subtype.ext (funext fun _ => S.id_comp _))
  map_comp g f x := by
    obtain ⟨a,rfl⟩ := surj x
    rw [map_q, map_q, map_q]
    exact congrArg _ (Subtype.ext (funext fun _ => S.assoc ..))
  map_add f g x := by
    obtain ⟨a,rfl⟩ := surj x
    rw [map_q, map_q, map_q, ← map_add]
    exact congrArg _ (Subtype.ext (funext fun _ => S.add_comp ..))
  cut_bot X := by
    apply le_bot_iff.mp
    rintro _ ⟨a,h,rfl⟩
    change q a = 0
    rw [← map_zero q, eq, sub_zero]
    exact h
  pull f V x := by
    obtain ⟨a,rfl⟩ := surj x
    rw [map_q, mem, mem, rawPull]
  principal x := by
    obtain ⟨a,rfl⟩ := surj x
    obtain ⟨t,h,rfl⟩ := exists_term a
    obtain ⟨U,k⟩ := t.principal reg h
    exact ⟨U, fun V => (mem ..).trans (k V)⟩
  attained U := by
    obtain ⟨t,h,k⟩ := Term.attained reg U
    exact ⟨q (term t h), fun V => (mem ..).trans (k V)⟩
  lift f U y hy := by
    obtain ⟨a,rfl⟩ := surj y
    obtain ⟨t,h,rfl⟩ := exists_term a
    rw [mem] at hy
    have k : (Term.lift f U t).Eligible := by
      rw [Term.Eligible]
      exact ⟨h, t.localize reg h _ hy⟩
    have s := t.lift_spec reg f U k
    refine ⟨q (term _ k), (mem ..).mpr (s.mono (fun _ z => z.1)), ?_⟩
    symm
    rw [map_q, eq]
    exact s.mono (fun _ z => z.2)

end TermModel

public theorem points (hr : D.Regular) : Nonempty (Points.{max u v w} D) :=
  ⟨TermModel.model hr⟩

/-!
## A small submodel for the predicate calculus

Work over an essential skeleton of the seed. We have a small
alphabet: predicates modulo equivalence, and wires modulo their
graphs as such predicates. Close a small family of elements
(including generic elements of every predicate) under subtraction,
wires, and taking witnesses for existential images of predicates.
-/

namespace Points
variable {D} (P : D.Points) {X Y : S.Obj}

theorem inv_hom (i : X ≅ₚ Y) (x : P.α X) :
    P.map i.inv (P.map i.hom x) = x := by
  rw [← P.map_comp, i.inv_hom, P.map_id]

def graph (f : X ⟶ₚ Y) : AddSubgroup (P.α (S.prod X Y)) :=
  P.cut (D.push (S.pair (S.id X) f) ⊤)

theorem map_eq {f g : X ⟶ₚ Y} (h : P.graph f = P.graph g) :
    P.map f = P.map g := by
  unfold graph at h
  rw [cut_push, cut_push, cut_top] at h
  ext x
  have k := h.le (show _ ∈ (⊤ : AddSubgroup (P.α X)).map (P.map (S.pair (S.id X) f))
    from ⟨x,trivial,rfl⟩)
  obtain ⟨y,_,e⟩ := k
  have l := congrArg (P.map (S.fst _ _)) e
  rw [← P.map_comp, ← P.map_comp, S.fst_pair, S.fst_pair, P.map_id, P.map_id] at l
  subst y
  simpa only [← P.map_comp, S.snd_pair] using congrArg (P.map (S.snd _ _)) e.symm

structure Alphabet where
  I : Type 1
  A : I → S.Obj
  skel (X : S.Obj) : ∃ i, Nonempty (X ≅ₚ A i)
  K : S.Obj → Type 1
  read {X : S.Obj} : K X → D.Cut X
  surj {X : S.Obj} (U : D.Cut X) : ∃ k, P.cut (read k) = P.cut U

theorem alphabet (hs : S.EssSmall) (hc : D.Small) : Nonempty P.Alphabet := by
  obtain ⟨I,A,ha⟩ := hs
  unfold Doctrine.Small at hc
  refine ⟨⟨I, A, ha, fun X => Shrink (Antisymmetrization (D.Cut X) (· ≤ ·)),
    fun k => ofAntisymmetrization _ ((equivShrink _).symm k), ?_⟩⟩
  intro X U
  refine ⟨equivShrink _ (toAntisymmetrization _ U), ?_⟩
  rw [Equiv.symm_apply_apply, le_antisymm_iff, P.cut_le, P.cut_le,
    ← toAntisymmetrization_le_toAntisymmetrization_iff]
  constructor
  · simp
  · rw [← toAntisymmetrization_le_toAntisymmetrization_iff]
    simp

namespace Alphabet

variable {P} (L : P.Alphabet)

def wire (k : L.K (S.prod X Y)) : X ⟶ₚ Y :=
  Classical.epsilon fun f => P.graph f = P.cut (L.read k)

theorem reads (f : X ⟶ₚ Y) : ∃ k, P.map (L.wire k) = P.map f := by
  obtain ⟨k,e⟩ := L.surj (D.push (S.pair (S.id X) f) ⊤)
  refine ⟨k, P.map_eq (Eq.trans ?_ e)⟩
  exact Classical.epsilon_spec (show ∃ g : X ⟶ₚ Y, P.graph g = P.cut (L.read k) from ⟨f,e.symm⟩)

inductive Code : L.I → Type 1
  | zero {i} : Code i
  | sub {i} : Code i → Code i → Code i
  | generic {i} : L.K (L.A i) → Code i
  | image {i j} : L.K (S.prod (L.A i) (L.A j)) → Code i → Code j
  | lift {i j} : L.K (S.prod (L.A i) (L.A j)) → L.K (L.A i) → Code j → Code i

def eval : {i : L.I} → L.Code i → P.α (L.A i)
  | _, .zero => 0
  | _, .sub a b => eval a - eval b
  | _, .generic k => (P.attained (L.read k)).choose
  | _, .image k a => P.map (L.wire k) (eval a)
  | _, .lift k l b =>
    Classical.epsilon fun x => x ∈ P.cut (L.read l) ∧ P.map (L.wire k) x = eval b

def group (i : L.I) : AddSubgroup (P.α (L.A i)) :=
  AddSubgroup.ofSub (Set.range L.eval)
    ⟨0,.zero,by rw [eval]⟩
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩; exact ⟨.sub a b, by rw [eval, sub_eq_add_neg]⟩)

variable {i j : L.I}

theorem group_map (f : L.A i ⟶ₚ L.A j) (x) (hx : x ∈ L.group i) :
    P.map f x ∈ L.group j := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨k,h⟩ := L.reads f
  exact ⟨.image k a, by rw [eval, h]⟩

theorem group_generic (U : D.Cut (L.A i)) :
    ∃ x ∈ L.group i, ∀ V, x ∈ P.cut V ↔ P.cut U ≤ P.cut V := by
  obtain ⟨k,h⟩ := L.surj U
  refine ⟨L.eval (.generic k), ⟨_,rfl⟩, fun V => ?_⟩
  rw [eval, ← h, P.cut_le]
  exact (P.attained _).choose_spec V

theorem group_lift (f : L.A i ⟶ₚ L.A j) (U : D.Cut (L.A i))
    (y) (hy : y ∈ L.group j)
    (h : ∃ x ∈ P.cut U, P.map f x = y) :
    ∃ x ∈ L.group i, x ∈ P.cut U ∧ P.map f x = y := by
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨k,hk⟩ := L.reads f
  obtain ⟨l,hl⟩ := L.surj U
  rw [← hk, ← hl] at h ⊢
  exact ⟨L.eval (.lift k l b), ⟨_,rfl⟩, by rw [eval]; exact Classical.epsilon_spec h⟩

/-- Extend the subgroup to every sort. -/
def sub (X : S.Obj) : AddSubgroup (P.α X) where
  carrier := {x | ∀ i (f : X ⟶ₚ L.A i), P.map f x ∈ L.group i}
  zero_mem' i f := by rw [map_zero]; exact (L.group i).zero_mem
  add_mem' hx hy i f := by
    rw [_root_.map_add]; exact (L.group i).add_mem (hx i f) (hy i f)
  neg_mem' hx i f := by rw [map_neg]; exact (L.group i).neg_mem (hx i f)

theorem sub_map (f : X ⟶ₚ Y) (x) (hx : x ∈ L.sub X) : P.map f x ∈ L.sub Y :=
  fun j g => by rw [← P.map_comp]; exact hx j _

theorem sub_of_group (x) (hx : x ∈ L.group i) : x ∈ L.sub (L.A i) :=
  fun _ f => L.group_map f x hx

local instance (X : S.Obj) : _root_.Small.{1} (L.sub X) := by
  obtain ⟨i,⟨e⟩⟩ := L.skel X
  let f (a : L.Code i) : L.sub X :=
    ⟨P.map e.inv (L.eval a), L.sub_map _ _ (L.sub_of_group _ ⟨a,rfl⟩)⟩
  apply small_of_surjective (f := f)
  rintro ⟨x,hx⟩
  obtain ⟨a,h⟩ := hx i e.hom
  refine ⟨a, Subtype.ext ?_⟩
  change P.map e.inv (L.eval a) = x
  rw [h, P.inv_hom]

theorem sub_generic (U : D.Cut X) : ∃ x ∈ L.sub X, ∀ V, x ∈ P.cut V ↔ U ≤ V := by
  obtain ⟨i,⟨e⟩⟩ := L.skel X
  obtain ⟨z,hz,h⟩ := L.group_generic (D.pull e.inv U)
  refine ⟨_, L.sub_map e.inv z (L.sub_of_group z hz), fun V => ?_⟩
  rw [← P.pull, h, ← P.cut_le, P.cut_pull, P.cut_pull]
  refine ⟨fun k x hx => ?_, fun k _ hx => k hx⟩
  rw [← P.inv_hom e x] at hx ⊢
  exact k (x := P.map e.hom x) hx

theorem sub_lift (f : X ⟶ₚ Y) (U : D.Cut X)
    (y) (hy : y ∈ L.sub Y) (h : y ∈ P.cut (D.push f U)) :
    ∃ x ∈ L.sub X, x ∈ P.cut U ∧ P.map f x = y := by
  obtain ⟨i,⟨e⟩⟩ := L.skel X
  obtain ⟨j,⟨e'⟩⟩ := L.skel Y
  have k := L.group_lift (e'.hom ∘ₚ f ∘ₚ e.inv) (D.pull e.inv U) _ (hy j e'.hom)
  simp only [P.pull, P.map_comp] at k
  obtain ⟨x,hx,g⟩ := P.lift f U y h
  obtain ⟨z,hz,q,r⟩ := k ⟨P.map e.hom x, by rw [P.inv_hom, g]; exact ⟨hx,rfl⟩⟩
  exact ⟨_, L.sub_map e.inv z (L.sub_of_group z hz), q,
    Function.LeftInverse.injective (P.inv_hom e') r⟩

abbrev β (X : S.Obj) := Shrink.{1} (L.sub X)

def incl : L.β X →+ P.α X :=
  (L.sub X).subtype.comp Shrink.addEquiv.toAddMonoidHom

theorem incl_inj : Function.Injective (L.incl (X := X)) :=
  fun _ _ h => Shrink.addEquiv.injective (Subtype.ext h)

theorem incl_mem (x : L.β X) : L.incl x ∈ L.sub X :=
  (Shrink.addEquiv x).property

theorem incl_of_mem (x) (hx : x ∈ L.sub X) : ∃ a, L.incl a = x := by
  obtain ⟨a,ha⟩ := (Shrink.addEquiv (α := L.sub X)).surjective ⟨x,hx⟩
  exact ⟨a, congrArg Subtype.val ha⟩

def map (f : X ⟶ₚ Y) : L.β X →+ L.β Y :=
  Shrink.addEquiv.symm.toAddMonoidHom.comp
    (((P.map f).comp L.incl).codRestrict _ (fun x => L.sub_map _ _ (L.incl_mem x)))

theorem incl_map (f : X ⟶ₚ Y) (x : L.β X) :
    L.incl (L.map f x) = P.map f (L.incl x) :=
  congrArg Subtype.val (Shrink.addEquiv.apply_symm_apply _)

def small : Points.{1} D where
  α := L.β
  map := L.map
  map_id x := L.incl_inj (by rw [incl_map, P.map_id])
  map_comp g f x := L.incl_inj (by rw [incl_map, incl_map, incl_map, P.map_comp])
  map_add f g x := L.incl_inj (by rw [_root_.map_add, incl_map, incl_map, incl_map, P.map_add])
  cut U := (P.cut U).comap L.incl
  cut_bot X := by
    rw [P.cut_bot]
    apply le_bot_iff.mp
    intro x h
    exact L.incl_inj (by rw [map_zero]; exact h)
  pull f V x := by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_comap, incl_map, P.pull]
  lift f U y h := by
    obtain ⟨x,hx,q,r⟩ := L.sub_lift f U _ (L.incl_mem y) h
    obtain ⟨a,rfl⟩ := L.incl_of_mem x hx
    exact ⟨a, q, L.incl_inj (by rw [incl_map, r])⟩
  principal x := P.principal (L.incl x)
  attained U := by
    obtain ⟨x,hx,q⟩ := L.sub_generic U
    obtain ⟨a,rfl⟩ := L.incl_of_mem x hx
    exact ⟨a,q⟩

end Points.Alphabet

public theorem small_points (hr : D.Regular) (hs : S.EssSmall) (hc : D.Small) :
    Nonempty (Points.{1} D) := by
  obtain ⟨P⟩ := D.points hr
  obtain ⟨L⟩ := P.alphabet hs hc
  exact ⟨L.small⟩

end ShaFiniteness.Doctrine
