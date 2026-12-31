module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre

/-!
# Elementary algebra of the site actions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
namespace Base

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  {α : Type} (C : Base O K s)
  {p q : Finset s} {a b : C.Maps} {i : s}

lemma act_act (i) (a b) (x) : C.act i a (C.act i b x) = C.act i (a * b) x := by
  rw [C.law, Module.End.mul_apply]

lemma act_comm {j} (ij : i ≠ j) (a b) (x) :
    C.act i a (C.act j b x) = C.act j b (C.act i a x) :=
  DFunLike.congr_fun (C.commute ij a b).eq x

@[simp] lemma op_empty (a) : C.op ∅ a = 1 := by simp [op]

@[simp] lemma op_singleton (i a) : C.op {i} a = C.act i (a i) := by simp [op]

lemma op_insert [DecidableEq s] (hi : i ∉ p) (a) :
    C.op (insert i p) a = C.act i (a i) * C.op p a :=
  p.noncommProd_insert_of_notMem _ _ _ hi

lemma op_insert' [DecidableEq s] (hi : i ∉ p) (a) :
    C.op (insert i p) a = C.op p a * C.act i (a i) :=
  p.noncommProd_insert_of_notMem' _ _ _ hi

lemma op_union [DecidableEq s] (h : Disjoint p q) (a) :
    C.op (p ∪ q) a = C.op p a * C.op q a :=
  Finset.noncommProd_union_of_disjoint h _ _

lemma op_congr (h : ∀ i ∈ p, a i = b i) :
    C.op p a = C.op p b := by
  unfold op
  apply Finset.noncommProd_congr rfl
  exact fun i hi => congrArg (C.act i) (h i hi)

lemma op_mul (p) (a b) :
    C.op p (fun i => a i * b i) = C.op p a * C.op p b := by
  unfold op
  rw [← Finset.noncommProd_mul_distrib _ _ _ _ (fun _ _ _ _ ij => C.commute ij _ _)]
  apply Finset.noncommProd_congr rfl
  exact fun i _ => C.law i _ _

lemma op_op (p a b x) :
    C.op p a (C.op p b x) = C.op p (fun i => a i * b i) x := by
  rw [C.op_mul, Module.End.mul_apply]

lemma act_op_commute (hi : i ∉ p) (v a) :
    Commute (C.act i v) (C.op p a) :=
  p.noncommProd_commute _ _ _ fun j hj => C.commute (by rintro rfl; exact hi hj) _ _

lemma act_op_comm (hi : i ∉ p) (v a x) :
    C.act i v (C.op p a x) = C.op p a (C.act i v x) :=
  DFunLike.congr_fun (C.act_op_commute hi v a).eq x

lemma op_congr_apply {x} (h : ∀ i ∈ p, C.act i (a i) x = C.act i (b i) x) :
    C.op p a x = C.op p b x := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    simp only [C.op_insert hi, Module.End.mul_apply]
    rw [ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),
        act_op_comm _ hi, h i (by simp), ← act_op_comm _ hi]

lemma op_fix {x} (h : ∀ i ∈ p, C.act i (a i) x = x) :
    C.op p a x = x := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    rw [C.op_insert hi, Module.End.mul_apply, ih (fun j hj => h j (by simp [hj]))]
    exact h i (by simp)

lemma op_of_subset (pq : p ⊆ q) {x} (h : ∀ i ∈ q, i ∉ p → C.act i (a i) x = x) :
    C.op q a x = C.op p a x := by
  rw [← Finset.union_sdiff_of_subset pq, C.op_union Finset.disjoint_sdiff, Module.End.mul_apply]
  rw [C.op_fix (p := q \ p) (fun i hi => h i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)]

lemma op_zero_of_apply (hi : i ∈ p) {x} (h : C.act i (a i) x = 0) :
    C.op p a x = 0 := by
  rw [← Finset.insert_erase hi, C.op_insert' (Finset.notMem_erase _ _),
    Module.End.mul_apply, h, map_zero]

lemma act_mul_op (hi : i ∈ p) (v) (hi' : v * a i = b i)
    (h : ∀ j ∈ p, j ≠ i → a j = b j) :
    C.act i v * C.op p a = C.op p b := by
  have eq : C.op (p.erase i) a = C.op (p.erase i) b :=
    C.op_congr fun j hj => h j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  rw [← Finset.insert_erase hi]
  simp only [C.op_insert (Finset.notMem_erase _ _)]
  rw [eq, ← mul_assoc, ← C.law, hi']

lemma mul_op [DecidableEq s] (p q : Finset s) (a b) :
    ∃ c, C.op p a * C.op q b = C.op (p ∪ q) c := by
  induction p using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | @insert i p hi ih =>
    obtain ⟨c, h⟩ := ih
    rw [C.op_insert hi, Finset.insert_union, mul_assoc, h]
    by_cases hin : i ∈ p ∪ q
    · refine ⟨Function.update c i (a i * c i), ?_⟩
      rw [Finset.insert_eq_of_mem hin]
      exact C.act_mul_op hin _ (by simp) (fun _ _ ne => (Function.update_of_ne ne ..).symm)
    · refine ⟨Function.update c i (a i), ?_⟩
      rw [C.op_insert hin, Function.update_self]
      congr 1
      exact C.op_congr fun j hj => (Function.update_of_ne (by rintro rfl; exact hin hj) ..).symm

/-- Naturality with respect to site actions extends to any patch. -/
lemma op_nat
    (nat : ∀ i a b x y, C.act i ((C.S i).t a b) (C.t x y) = C.t (C.act i a x) (C.act i b y))
    (p) (a b : C.Maps) (x y) :
    C.op p (fun i => (C.S i).t (a i) (b i)) (C.t x y) =
    C.t (C.op p a x) (C.op p b y) := by
  induction p using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi ih => simp only [C.op_insert hi, Module.End.mul_apply, ih, nat]

lemma On.mono {C : Base O K s} {p q x} (h : C.On p x) (sub : p ⊆ q) : C.On q x :=
  fun i hi => h i (fun hip => hi (sub hip))

variable {C} {t : Set s} {x y : C.V}

lemma On.act (h : C.On t x) (hi : i ∈ t) (v) : C.On t (C.act i v x) := by
  intro j hj
  rw [C.act_comm (by rintro rfl; exact hj hi), h j hj]

lemma On.op (h : C.On t x) (sub : (↑p : Set s) ⊆ t) (a) :
    C.On t (C.op p a x) := by
  intro i hi
  rw [C.act_op_comm (fun hip => hi (sub hip)), h i hi]

def fixed (C : Base O K s) (t : Set s) : Submodule K C.V where
  carrier := {x | C.On t x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi]
  smul_mem' c x hx i hi := by rw [map_smul, hx i hi]

lemma mem_fixed : x ∈ C.fixed t ↔ C.On t x := Iff.rfl

lemma On.prod (h : C.On t x) (k : C.On t y) (v : C.Valid) :
    C.On t (C.t x y) := by
  intro i hi
  rw [← (C.S i).te, v.nat, h i hi, k i hi]

lemma Valid.on_u (v : C.Valid) (t) : C.On t C.u := fun i _ => v.eu i

end Base

namespace Draft

variable {O α : Type} [CommRing O] (D : Draft O)

theorem common_finset (t : Finset D.R) :
    ∃ e, D.Obj e ∧ ∀ x ∈ t, e * x = x ∧ x * e = x := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, D.obj_zero, by simp⟩
  | @insert x t _ ih =>
    obtain ⟨f, _, h⟩ := ih
    obtain ⟨e, obj, hx, l, r⟩ := D.units x f
    refine ⟨e, obj, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    obtain ⟨a,b⟩ := h y hy
    constructor
    · rw [← a, ← mul_assoc, l]
    · rw [← b, mul_assoc, r]

lemma common [Finite α] (x : α → D.R) :
    ∃ e, D.Obj e ∧ ∀ i, e * x i = x i ∧ x i * e = x i := by
  let := Fintype.ofFinite α
  obtain ⟨e, obj, h⟩ := D.common_finset (Finset.univ.image x)
  exact ⟨e, obj, fun i => h _ (by simp)⟩

end Draft
namespace Base

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
    {α : Type} (C : Base O K s)
    (supports : ∀ i x, ∃ y, (C.S i).Obj y ∧ C.act i y x = x)
include supports

lemma seat (i) [Finite α] (x : α → C.V) :
    ∃ y, (C.S i).Obj y ∧ ∀ a, C.act i y (x a) = x a := by
  choose z _ h using fun a => supports i (x a)
  obtain ⟨y,obj,g⟩ := (C.S i).common z
  refine ⟨y,obj, fun a => ?_⟩
  rw [← h a, act_act, (g a).1]

lemma seat_all [Finite α] (x : α → C.V) :
    ∃ f : C.Maps, (∀ i, (C.S i).Obj (f i)) ∧ ∀ i a, C.act i (f i) (x a) = x a := by
  choose f o h using fun i => C.seat supports i x
  exact ⟨f,o,h⟩

lemma op_seat [Finite α] (x : α → C.V) :
    ∃ f, ∀ p a, C.op p f (x a) = x a := by
  obtain ⟨f,_,h⟩ := C.seat_all supports x
  exact ⟨f, fun p a => C.op_fix (fun i _ => h i a)⟩

lemma op_enlarge [Finite α] (x : α → C.V) {p q : Finset s} (sub : p ⊆ q) (a) :
    ∃ b, ∀ i, C.op q b (x i) = C.op p a (x i) := by
  obtain ⟨f,_,h⟩ := C.seat_all supports x
  let b : C.Maps := fun i => if i ∈ p then a i else f i
  have eq : C.op p b = C.op p a := C.op_congr fun i hi => ite_eq_left hi
  exact ⟨b, fun i =>
    (C.op_of_subset sub (fun j _ hj => by simp [b,hj,h])).trans (DFunLike.congr_fun eq (x i))⟩

omit supports

lemma Valid.localize_all {C : Base O K s} (v : C.Valid) [Finite α] (x : α → C.V) :
    ∃ p : Finset s, ∀ i, C.On p (x i) := by
  let := Fintype.ofFinite α
  choose q h using fun i => v.localize (x i)
  exact ⟨Finset.univ.biUnion q, fun i =>
    (h i).mono fun _ hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩⟩
end Base

end OAI.NumberTheory.Langlands.BlochKato.Price
