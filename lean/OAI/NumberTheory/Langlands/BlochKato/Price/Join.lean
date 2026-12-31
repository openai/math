module

public import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# External product: the pre-room

Given a room over s and one over t (prices not needed yet), specify
at each position of s ∪ t a cell, i.e. a local external product site.
It takes an operation from each factor (absent position = no data),
and produces a local operation acting on coupons as expected.
Exclusive positions use the trivial cells; shared positions will
later be filled in using tensor product of sites over O.

Given a family of cells ("loom"), the joint pre-room has coupon space
the tensor product over k. This file constructs it (`Loom.pre`) and
proves the two rooms include via strict homs. Sectors living on a
patch are spanned by pure coupons whose factors live on it (project
off-patch onto the ε-sector).

For coherence, reduce to pure coupons by additivity, to pure maps
using naturality (e.g. write f as f r with r pure; the latter acts
compatibly; the former slides past the coherence map).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
open Function
variable {O k I : Type} [CommRing O] [CommRing k] [Algebra O k] {s : Set I} {t : Set I}
open TensorProduct

namespace Base
variable (C : Base O k s)

/-- Totalize the local maps over all labels; commands at absent positions carry no data. -/
abbrev Handle (i : I) := ∀ hi : PLift (i ∈ s), (C.S ⟨i, hi.down⟩).R

abbrev Drive := ∀ i, C.Handle i

def run (p : Finset I) (a : C.Drive) : Module.End k C.V :=
  C.op (p.subtype (· ∈ s)) (fun i => a i ⟨i.property⟩)

def turn (i : I) (a : C.Handle i) : Module.End k C.V :=
  if hi : i ∈ s then C.act ⟨i, hi⟩ (a ⟨hi⟩) else 1

lemma run_empty (a) : C.run ∅ a = 1 := by
  rw [run, show (∅ : Finset I).subtype (· ∈ s) = ∅ by ext; simp, op_empty]

lemma run_congr {p} {a b : C.Drive} (h : ∀ i ∈ p, a i = b i) :
    C.run p a = C.run p b :=
  C.op_congr (by intro i hi; rw [h i (Finset.mem_subtype.mp hi)])

lemma run_insert [DecidableEq I] {p} {i} (hi : i ∉ p) (a) :
    C.run (insert i p) a = C.turn i (a i) * C.run p a := by
  unfold run turn
  split
  next h =>
    rw [show (insert i p).subtype (· ∈ s) = insert (⟨i, h⟩ : s) (p.subtype _) by
      ext; simp [Subtype.ext_iff], C.op_insert]
    simpa using hi
  next h =>
    rw [show (insert i p).subtype (· ∈ s) = p.subtype _ by
      ext j; simp [show j.1 ≠ i from fun e => h (e ▸ j.property)], one_mul]

lemma run_run (p a b x) : C.run p a (C.run p b x) = C.run p (a*b) x :=
  C.op_op ..

end Base

namespace Base
variable (C : Base O k s) {i : I}

def ObjH (a : C.Handle i) := ∀ h, (C.S ⟨i, h.down⟩).Obj (a h)
def tt (a b : C.Handle i) : C.Handle i := fun h => (C.S _).t (a h) (b h)
def ll (a : C.Handle i) : C.Handle i := fun h => (C.S _).L (a h)
def rr (a : C.Handle i) : C.Handle i := fun h => (C.S _).Rho (a h)
def bb (a b : C.Handle i) : C.Handle i := fun h => (C.S _).B (a h) (b h)
def aa (a b c : C.Handle i) : C.Handle i := fun h => (C.S _).A (a h) (b h) (c h)
def e : C.Drive := fun _ _ => (C.S _).e
def fill (hi : i ∈ s) (a : (C.S ⟨i, hi⟩).R) : C.Handle i := fun _ => a
end Base

def Pre.cc (C : Pre O k s) (i : I) (j : ℕ) : C.toBase.Handle i :=
  fun _ => (C.frame _).c j

namespace Exchange

/-- Local interaction interface, uniform at shared and private positions. -/
structure Cell (C : Pre O k s) (D : Pre O k t) (i : I) where
  S : Site O
  frame : S.Frame
  act : S.R →ₛₗ[algebraMap O k] Module.End k (C.V ⊗[k] D.V)
  w : C.toBase.Handle i → D.toBase.Handle i → S.R
  mul (a x b y) : w a x * w b y = w (a*b) (x*y)
  e : w (C.toBase.e i) (D.toBase.e i) = S.e
  obj (a x) : C.ObjH a → D.ObjH x → S.Obj (w a x)
  tt (a x b y) : S.t (w a x) (w b y) = w (C.tt a b) (D.tt x y)
  L (a x) : S.L (w a x) = w (C.ll a) (D.ll x)
  Rho (a x) : S.Rho (w a x) = w (C.rr a) (D.rr x)
  B (a x b y) : S.B (w a x) (w b y) = w (C.bb a b) (D.bb x y)
  A (a x b y c z) : S.A (w a x) (w b y) (w c z) = w (C.aa a b c) (D.aa x y z)
  col (j) : w (C.cc i j) (D.cc i j) = frame.c j
  tmul (a b x y) : act (w a b) (x ⊗ₜ y) = C.turn i a x ⊗ₜ D.turn i b y
  lin1 (h : i ∈ s) : IsLinearMap O (fun a => w (C.fill h a) (D.e i))
  lin2 (h : i ∈ t) : IsLinearMap O (fun b => w (C.e i) (D.fill h b))
  span (r : S.R) : ∃ (n : ℕ) (a : Fin n → _) (b : Fin n → _),
    (i ∉ s ∩ t → n = 1) ∧ ∑ j, w (a j) (b j) = r

namespace Cell
variable (C : Pre O k s) (D : Pre O k t) {i : I}

def solo1 (h : i ∈ s) (g : i ∉ t) : Cell C D i where
  S := C.S ⟨_, h⟩
  frame := C.frame _
  act := (LinearMap.rTensorHom D.V).comp (C.act _)
  w a _ := a ⟨h⟩
  mul := by intros; rfl
  e := rfl
  obj _ _ ha _ := ha _
  tt := by intros; rfl
  L := by intros; rfl
  Rho := by intros; rfl
  B := by intros; rfl
  A := by intros; rfl
  col := by intros; rfl
  tmul _ _ _ _ := by rw [Base.turn, dite_eq_left h, Base.turn, dite_eq_right g]; rfl
  lin1 _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  lin2 z := (g z).elim
  span r := ⟨1, fun _ _ => r, fun _ => 0, fun _ => rfl, by simp⟩

def solo2 (g : i ∉ s) (h : i ∈ t) : Cell C D i where
  S := D.S ⟨_, h⟩
  frame := D.frame _
  act := (LinearMap.lTensorHom C.V).comp (D.act _)
  w _ b := b ⟨h⟩
  mul := by intros; rfl
  e := rfl
  obj _ _ _ hb := hb _
  tt := by intros; rfl
  L := by intros; rfl
  Rho := by intros; rfl
  B := by intros; rfl
  A := by intros; rfl
  col := by intros; rfl
  tmul _ _ _ _ := by rw [Base.turn, dite_eq_right g, Base.turn, dite_eq_left h]; rfl
  lin1 z := (g z).elim
  lin2 _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  span r := ⟨1, 0, fun _ _ => r, by simp⟩

variable {C D} (W : Cell C D i)

def incl1 (h : i ∈ s) : (C.S ⟨i, h⟩).Hom W.S where
  map := IsLinearMap.mk' _ (W.lin1 h)
  obj ha := W.obj _ _ (fun _ => ha) (fun _ => (D.S _).obj_e)
  e := W.e
  mul := by
    intros
    refine Eq.symm ((W.mul ..).trans (congrArg₂ W.w rfl ?_))
    exact funext fun _ => (D.S _).idem (D.S _).obj_e
  t := by
    intros
    refine Eq.symm ((W.tt ..).trans (congrArg₂ W.w rfl ?_))
    exact funext fun _ => (D.S _).te
  L := by
    intros
    refine Eq.symm ((W.L ..).trans (congrArg₂ W.w rfl ?_))
    exact funext fun _ => (D.S _).Le
  Rho := by
    intros
    refine Eq.symm ((W.Rho ..).trans (congrArg₂ W.w rfl ?_))
    exact funext fun _ => (D.S _).Re
  B := by
    intros
    refine Eq.symm ((W.B ..).trans (congrArg₂ W.w rfl ?_))
    exact funext fun _ => (D.S _).Be
  A := by
    intros
    refine Eq.symm ((W.A ..).trans (congrArg₂ W.w rfl ?_))
    exact funext fun _ => (D.S _).Ae

def incl2 (h : i ∈ t) : (D.S ⟨i, h⟩).Hom W.S where
  map := IsLinearMap.mk' _ (W.lin2 h)
  obj ha := W.obj _ _ (fun _ => (C.S _).obj_e) (fun _ => ha)
  e := W.e
  mul := by
    intros
    refine Eq.symm ((W.mul ..).trans (congrArg₂ W.w ?_ rfl))
    exact funext fun _ => (C.S _).idem (C.S _).obj_e
  t := by
    intros
    refine Eq.symm ((W.tt ..).trans (congrArg₂ W.w ?_ rfl))
    exact funext fun _ => (C.S _).te
  L := by
    intros
    refine Eq.symm ((W.L ..).trans (congrArg₂ W.w ?_ rfl))
    exact funext fun _ => (C.S _).Le
  Rho := by
    intros
    refine Eq.symm ((W.Rho ..).trans (congrArg₂ W.w ?_ rfl))
    exact funext fun _ => (C.S _).Re
  B := by
    intros
    refine Eq.symm ((W.B ..).trans (congrArg₂ W.w ?_ rfl))
    exact funext fun _ => (C.S _).Be
  A := by
    intros
    refine Eq.symm ((W.A ..).trans (congrArg₂ W.w ?_ rfl))
    exact funext fun _ => (C.S _).Ae

end Cell

end Exchange

namespace Base
variable (C : Base O k s) {i : I}

lemma handle_unit {α : Type} [Finite α] (x : α → C.Handle i) :
    ∃ h, C.ObjH h ∧ ∀ j, h * x j = x j ∧ x j * h = x j := by
  choose h hh e using fun g : PLift (i ∈ s) =>
    (C.S ⟨i, g.down⟩).common (fun j => x j g)
  exact ⟨h, hh, fun j => ⟨funext fun g => (e g j).1, funext fun g => (e g j).2⟩⟩

lemma turn_mul (a b : C.Handle i) :
    C.turn i (a*b) = C.turn i a * C.turn i b := by
  unfold turn
  split
  · exact C.law ..
  · rw [one_mul]

lemma turn_comm {j} (hne : i ≠ j) (a b) :
    Commute (C.turn i a) (C.turn j b) := by
  unfold turn
  split
  · split
    · exact C.commute (fun h => hne (congrArg Subtype.val h)) _ _
    · exact Commute.one_right _
  · exact Commute.one_left _

lemma turn_nat (v : C.Valid) (a b : C.Handle i) (x y) :
    C.turn i (C.tt a b) (C.t x y) = C.t (C.turn i a x) (C.turn i b y) := by
  unfold turn
  split
  · exact v.nat ..
  · rfl

end Base

namespace Exchange.Cell
variable {C : Pre O k s} {D : Pre O k t} {i : I} (W : Cell C D i)

lemma right_unit (r : W.S.R) : ∃ a b, r * W.w a b = r := by
  obtain ⟨n, x, y, _, rfl⟩ := W.span r
  obtain ⟨a, _, ha⟩ := C.handle_unit x
  obtain ⟨b, _, hb⟩ := D.handle_unit y
  refine ⟨a, b, ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [W.mul, (ha j).2, (hb j).2]

lemma build {motive : W.S.R → Prop}
    (pure : ∀ a b, motive (W.w a b))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y)) (r) : motive r := by
  obtain ⟨n, x, y, _, rfl⟩ := W.span r
  generalize (Finset.univ : Finset (Fin n)) = t
  induction t using Finset.induction with
  | empty => exact zero
  | @insert _ _ h ih => rw [Finset.sum_insert h]; exact add _ _ (pure ..) ih

lemma law (a b) : W.act (a*b) = W.act a * W.act b := by
  induction a using W.build with
  | zero => simp
  | add a a' h h' => rw [add_mul, map_add, h, h', map_add, add_mul]
  | pure =>
    induction b using W.build with
    | zero => simp
    | add b b' h h' => rw [mul_add, map_add, h, h', map_add, mul_add]
    | pure =>
      refine TensorProduct.ext' fun x y => ?_
      rw [Module.End.mul_apply, W.mul, W.tmul, W.tmul, W.tmul, Base.turn_mul, Base.turn_mul]
      rfl

lemma commute {j} (T : Cell C D j) (hne : i ≠ j) (a b) :
    Commute (W.act a) (T.act b) := by
  induction a using W.build with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add _ _ h h' => rw [map_add]; exact h.add_left h'
  | pure =>
    induction b using T.build with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add _ _ h h' => rw [map_add]; exact h.add_right h'
    | pure =>
      refine TensorProduct.ext' fun x y => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, T.tmul, W.tmul, W.tmul, T.tmul,
        ← Module.End.mul_apply, ← Module.End.mul_apply,
        (C.turn_comm hne ..).eq, (D.turn_comm hne ..).eq]
      rfl

end Exchange.Cell

namespace Exchange

/-- Pair two action maps to tensor endomorphism action. Also used with
product on coupons and product on arrows. -/
def paired {R K X Y M N : Type} [CommRing R] [CommRing K]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {σ : R →+* K} (f : X →ₛₗ[σ] Module.End K M) (g : Y →ₛₗ[σ] Module.End K N) :
    X ⊗[R] Y →ₛₗ[σ] Module.End K (M ⊗[K] N) :=
  TensorProduct.lift (((TensorProduct.mapBilinear (RingHom.id K) ..).comp f).flip.comp g).flip

end Exchange

namespace Exchange

structure Loom (C : Pre O k s) (D : Pre O k t) where
  site : ∀ i : ↥(s ∪ t), Cell C D i

namespace Loom
variable {C : Pre O k s} {D : Pre O k t} (E : Loom C D)

abbrev base : Base O k (s ∪ t) where
  S i := (E.site i).S
  V := C.V ⊗[k] D.V
  act i := (E.site i).act
  law i := (E.site i).law
  commute h := Cell.commute _ _ (fun e => h (Subtype.ext e))
  u := C.u ⊗ₜ D.u
  t := paired C.t D.t

/-- Notation shield for pure coupons. -/
def sew : C.V →ₗ[k] D.V →ₗ[k] E.base.V := TensorProduct.mk k _ _

lemma act (i a b x y) :
    E.base.act i ((E.site i).w a b) (E.sew x y) =
      E.sew (C.turn i a x) (D.turn i b y) :=
  (E.site i).tmul ..

lemma prod (x y u v) :
    E.base.t (E.sew x y) (E.sew u v) = E.sew (C.t x u) (D.t y v) := rfl

lemma build {motive : E.base.V → Prop} (zero : motive 0)
    (pure : ∀ x y, motive (E.sew x y))
    (add : ∀ a b, motive a → motive b → motive (a + b)) (z) : motive z := by
  rw [← zero_add z]
  apply add 0 z zero
  exact TensorProduct.inductionOn z pure add

private lemma nat (i : ↥(s ∪ t)) (a b : (E.site i).S.R) (x y) :
    E.base.act i ((E.site i).S.t a b) (E.base.t x y) =
      E.base.t (E.base.act i a x) (E.base.act i b y) := by
  induction a using (E.site i).build with
  | pure =>
    induction b using (E.site i).build with
    | pure =>
      induction x using E.build with
      | pure =>
        induction y using E.build with
        | pure =>
          rw [prod, (E.site i).tt, act, act, act, prod,
            C.turn_nat C.valid, D.turn_nat D.valid]
        | zero => simp
        | add _ _ h h' => simp only [map_add, h, h']
      | zero => simp
      | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | zero => simp
    | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | zero => simp
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']

def wrap (i : I) (a : C.Handle i) (b : D.Handle i) : E.base.Handle i :=
  fun h => (E.site ⟨i, h.down⟩).w a b

lemma turn_wrap (i a b x y) :
    E.base.turn i (E.wrap i a b) (E.sew x y) =
      E.sew (C.turn i a x) (D.turn i b y) := by
  rw [Base.turn]
  split
  next h => exact E.act ⟨_, h⟩ ..
  next h =>
    simp only [Set.mem_union, not_or] at h
    rw [Base.turn, dite_eq_right h.1, Base.turn, dite_eq_right h.2]
    rfl

def pair (a : C.Drive) (b : D.Drive) : E.base.Drive :=
  fun i => E.wrap i (a i) (b i)

lemma run_pair (p a b x y) :
    E.base.run p (E.pair a b) (E.sew x y) =
      E.sew (C.run p a x) (D.run p b y) := by
  induction p using Finset.induction with
  | empty => simp [Base.run_empty]
  | @insert i p h ih =>
    rw [E.base.run_insert h, C.run_insert h, D.run_insert h, Module.End.mul_apply, ih]
    exact E.turn_wrap ..

lemma pair_e : E.pair C.e D.e = E.base.e :=
  funext fun _ => funext fun _ => Cell.e _

end Loom
end Exchange

namespace Base
variable (C : Base O k s)

def Here (p : Set I) := C.On (Subtype.val ⁻¹' p)

lemma here_iff (p x) : C.Here p x ↔ ∀ i ∉ p, C.turn i (C.e i) x = x := by
  constructor
  · intro h i hi
    rw [turn]
    split
    next z => exact h ⟨i, z⟩ hi
    next => rfl
  · intro h i hi
    specialize h i hi
    rw [turn, dite_eq_left i.property] at h
    exact h

lemma here_clear (p : Set I) (q : Finset I) (x) (h : C.Here (p ∪ q) x) :
    C.Here p (C.run q C.e x) := by
  intro i hi
  unfold run
  by_cases hm : i ∈ q.subtype (· ∈ s)
  · rw [← Module.End.mul_apply, C.act_mul_op hm]
    · exact (C.S i).idem (C.S i).obj_e
    · intros; rfl
  · rw [C.act_op_comm hm, h i]

    exact not_or.mpr ⟨hi, fun z => hm (Finset.mem_subtype.mpr z)⟩

lemma here_small {α : Type} [Finite α] (v : C.Valid) (x : α → C.V) :
    ∃ p : Finset I, ∀ i, C.Here p (x i) := by
  obtain ⟨p, h⟩ := v.localize_all x
  exact ⟨p.image Subtype.val, fun i => (h i).mono fun _ z => Finset.mem_image_of_mem _ z⟩

lemma Here.mono {C : Base O k s} {p q x} (h : C.Here p x) (sub : p ⊆ q) : C.Here q x :=
  On.mono h (Set.preimage_mono sub)

lemma run_fix {x} {p : Finset I} {a}
    (h : ∀ i : s, i.val ∈ p → C.act i (a i ⟨i.property⟩) x = x) :
    C.run p a x = x := C.op_fix fun i hi => h i (Finset.mem_subtype.mp hi)

end Base
namespace Exchange.Loom
variable {C : Pre O k s} {D : Pre O k t} (E : Loom C D)

lemma here_sew {p x y} (hx : C.Here p x) (hy : D.Here p y) : E.base.Here p (E.sew x y) := by
  rw [Base.here_iff] at *
  intro i hi
  rw [← E.pair_e]
  exact (E.turn_wrap ..).trans (by rw [hx i hi, hy i hi])

lemma split (z : E.base.V) :
    ∃ (n : ℕ) (x : Fin n → C.V) (y : Fin n → D.V), ∑ i, E.sew (x i) (y i) = z := by
  obtain ⟨n, x, y, h⟩ := TensorProduct.exists_sum_tmul_eq z
  exact ⟨n, x, y, h.symm⟩

lemma split_here {p z} (h : E.base.Here p z) :
    ∃ (n : ℕ) (x : Fin n → C.V) (y : Fin n → D.V),
      (∀ i, C.Here p (x i)) ∧ (∀ i, D.Here p (y i)) ∧ ∑ i, E.sew (x i) (y i) = z := by
  obtain ⟨n, x, y, e⟩ := E.split z
  obtain ⟨l, hl⟩ := C.here_small C.valid x
  obtain ⟨r, hr⟩ := D.here_small D.valid y
  let q := (l ∪ r).filter (· ∉ p)
  have sub : (l : Set I) ∪ r ⊆ p ∪ (q : Set I) := by
    intro i hi
    by_cases g : i ∈ p
    · exact .inl g
    · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hi, g⟩)
  refine ⟨n, fun i => C.run q C.e (x i), fun i => D.run q D.e (y i),
    fun i => C.here_clear _ _ _ ((hl i).mono (fun _ z => sub (.inl z))),
    fun i => D.here_clear _ _ _ ((hr i).mono (fun _ z => sub (.inr z))), ?_⟩
  simp_rw [← E.run_pair]
  rw [E.pair_e, ← map_sum, e]
  exact E.base.run_fix fun i hi =>
    h i (Finset.mem_filter.mp hi).2

@[elab_as_elim] lemma build_here {p} {motive : E.base.V → Prop} (zero : motive 0)
    (pure : ∀ x y, C.Here p x → D.Here p y → motive (E.sew x y))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (z) (h : E.base.Here p z) : motive z := by
  obtain ⟨n, x, y, hx, hy, e⟩ := E.split_here h
  rw [← e]
  generalize (Finset.univ : Finset (Fin n)) = u
  induction u using Finset.induction with
  | empty => exact zero
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact add _ _ (pure _ _ (hx i) (hy i)) ih

private lemma small (z : E.base.V) : ∃ p : Finset I, E.base.Here p z := by
  obtain ⟨n, x, y, rfl⟩ := E.split z
  obtain ⟨l, hl⟩ := C.here_small C.valid x
  obtain ⟨r, hr⟩ := D.here_small D.valid y
  refine ⟨l ∪ r, ?_⟩
  rw [Finset.coe_union]
  exact (E.base.fixed _).sum_mem fun i _ =>
    E.here_sew ((hl i).mono Set.subset_union_left) ((hr i).mono Set.subset_union_right)

end Exchange.Loom

namespace Base
variable (C : Base O k s)

lemma handle_seat (v : C.Valid) (i : I) {α : Type} [Finite α] (x : α → C.V) :
    ∃ a, C.ObjH a ∧ ∀ j, C.turn i a (x j) = x j := by
  by_cases hi : i ∈ s
  · obtain ⟨a, h, e⟩ := C.seat v.support ⟨i, hi⟩ x
    exact ⟨fun _ => a, fun _ => h, fun j => by rw [turn, dite_eq_left hi]; exact e j⟩
  · exact ⟨0, fun g => (hi g.down).elim, fun _ => by rw [turn, dite_eq_right hi]; rfl⟩

end Base

namespace Exchange.Loom
variable {C : Pre O k s} {D : Pre O k t} (E : Loom C D)

private lemma support (i) (z : E.base.V) : ∃ r, (E.base.S i).Obj r ∧ E.base.act i r z = z := by
  obtain ⟨n, x, y, rfl⟩ := E.split z
  obtain ⟨a, ha, h⟩ := C.handle_seat C.valid i x
  obtain ⟨b, hb, g⟩ := D.handle_seat D.valid i y
  exact ⟨_, (E.site i).obj _ _ ha hb, by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [act, h, g]⟩

end Exchange.Loom

namespace Base
variable (C : Base O k s)

def part (_C : Base O k s) (p : Finset I) := p.subtype (· ∈ s)

lemma mem_part {p i} : i ∈ C.part p ↔ i.val ∈ p := Finset.mem_subtype

lemma here_part {p : Finset I} {x} :
    C.Here p x ↔ C.On (C.part p) x := by
  simp [Here, On, mem_part]

lemma all_part (q : Finset s) : ∃ p, C.part p = q := by
  refine ⟨q.image Subtype.val, ?_⟩
  ext
  simp [mem_part, Subtype.val_injective.eq_iff]

def asMaps (a : C.Drive) : C.Maps := fun i => a i ⟨i.property⟩

lemma run_op (p a) : C.run p a = C.op (C.part p) (C.asMaps a) := rfl

end Base
namespace Exchange.Loom
variable {C : Pre O k s} {D : Pre O k t} (E : Loom C D)

private def warp (a : C.Drive) (b : D.Drive) : E.base.Maps := E.base.asMaps (E.pair a b)

private lemma warped (p a b x y) :
    E.base.op (E.base.part p) (E.warp a b) (E.sew x y) =
      E.sew (C.op (C.part p) (C.asMaps a) x) (D.op (D.part p) (D.asMaps b) y) :=
  E.run_pair ..

private lemma pad (r : E.base.Maps) : ∃ a b, ∀ i, r i * E.warp a b i = r i := by
  choose a b h using fun i => (E.site i).right_unit (r i)
  refine ⟨fun i => if g : i ∈ s ∪ t then a ⟨i, g⟩ else 0,
    fun i => if g : i ∈ s ∪ t then b ⟨i, g⟩ else 0, fun i => ?_⟩
  simpa only [warp, Base.asMaps, pair, dite_eq_left i.property, wrap] using h i

private lemma assoc (p) (r s' t') {x y z}
    (hx : E.base.On (E.base.part p) x)
    (hy : E.base.On (E.base.part p) y)
    (hz : E.base.On (E.base.part p) z) :
    E.base.op (E.base.part p) (fun i => (E.base.S i).A (r i) (s' i) (t' i))
      (E.base.t (E.base.t x y) z) =
    E.base.t (E.base.op (E.base.part p) r x)
      (E.base.t (E.base.op (E.base.part p) s' y) (E.base.op (E.base.part p) t' z)) := by
  obtain ⟨a, d, ha⟩ := E.pad r
  obtain ⟨b, e, hb⟩ := E.pad s'
  obtain ⟨c, f, hc⟩ := E.pad t'
  let l := E.base.op (E.base.part p)
  suffices hp : l (fun i => (E.base.S i).A (E.warp a d i) (E.warp b e i) (E.warp c f i))
      (E.base.t (E.base.t x y) z) =
      E.base.t (l (E.warp a d) x) (E.base.t (l (E.warp b e) y) (l (E.warp c f) z)) by
    replace hp := congrArg (l (fun i => (E.base.S i).t (r i) ((E.base.S i).t (s' i) (t' i)))) hp
    unfold l at hp
    rw [Base.op_nat _ E.nat, Base.op_nat _ E.nat, Base.op_op, Base.op_op,
      Base.op_op, Base.op_op] at hp
    have rel i :
        (E.base.S i).t (r i) ((E.base.S i).t (s' i) (t' i)) *
            (E.base.S i).A (E.warp a d i) (E.warp b e i) (E.warp c f i) =
          (E.base.S i).A (r i) (s' i) (t' i) :=
      ((E.base.S i).assoc.fl (r i, s' i, t' i) (E.warp a d i, E.warp b e i, E.warp c f i)).trans
        (by dsimp only [Prod.fst_mul, Prod.snd_mul]; rw [ha, hb, hc])
    simpa only [rel, ha, hb, hc] using hp
  unfold l
  rw [← Base.here_part] at hx hy hz
  refine E.build_here (by simp) ?_ ?_ x hx
  swap
  · intro _ _ h h'; simp only [map_add, LinearMap.add_apply, h, h']
  intro x x' hx hx'
  refine E.build_here (by simp) ?_ ?_ y hy
  swap
  · intro _ _ h h'; simp only [map_add, LinearMap.add_apply, h, h']
  intro y y' hy hy'
  refine E.build_here (by simp) ?_ ?_ z hz
  swap
  · intro _ _ h h'; simp only [map_add, h, h']
  intro z z' hz hz'
  have g :
      (fun i => (E.base.S i).A (E.warp a d i) (E.warp b e i) (E.warp c f i)) =
      E.warp (fun i => C.aa (a i) (b i) (c i)) (fun i => D.aa (d i) (e i) (f i)) :=
    funext fun i => (E.site i).A ..
  rw [g, prod, prod, warped, warped, warped, warped, prod, prod]
  rw [Base.here_part] at hx hy hz hx' hy' hz'
  exact congrArg₂ (fun m n => E.sew m n)
    (C.valid.assoc _ _ _ _ hx hy hz)
    (D.valid.assoc _ _ _ _ hx' hy' hz')

private lemma braid (p) (r t') {x y}
    (hx : E.base.On (E.base.part p) x)
    (hy : E.base.On (E.base.part p) y) :
    E.base.op (E.base.part p) (fun i => (E.base.S i).B (r i) (t' i))
      (E.base.t x y) =
    E.base.t (E.base.op (E.base.part p) t' y) (E.base.op (E.base.part p) r x) := by
  obtain ⟨a, d, ha⟩ := E.pad r
  obtain ⟨b, e, hb⟩ := E.pad t'
  let l := E.base.op (E.base.part p)
  suffices hp : l (fun i => (E.base.S i).B (E.warp a d i) (E.warp b e i)) (E.base.t x y) =
      E.base.t (l (E.warp b e) y) (l (E.warp a d) x) by
    replace hp := congrArg (l (fun i => (E.base.S i).t (t' i) (r i))) hp
    unfold l at hp
    rw [Base.op_nat _ E.nat, Base.op_op, Base.op_op, Base.op_op] at hp
    have rel i :
        (E.base.S i).t (t' i) (r i) * (E.base.S i).B (E.warp a d i) (E.warp b e i) =
          (E.base.S i).B (r i) (t' i) :=
      ((E.base.S i).braid.fl (r i, t' i) (E.warp a d i, E.warp b e i)).trans
        (by dsimp only [Prod.fst_mul, Prod.snd_mul]; rw [ha, hb])
    simpa only [rel, ha, hb] using hp
  unfold l
  rw [← Base.here_part] at hx hy
  refine E.build_here (by simp) ?_ ?_ x hx
  swap
  · intro _ _ h h'; simp only [map_add, LinearMap.add_apply, h, h']
  intro x x' hx hx'
  refine E.build_here (by simp) ?_ ?_ y hy
  swap
  · intro _ _ h h'; simp only [map_add, LinearMap.add_apply, h, h']
  intro y y' hy hy'
  have g :
      (fun i => (E.base.S i).B (E.warp a d i) (E.warp b e i)) =
      E.warp (fun i => C.bb (a i) (b i)) (fun i => D.bb (d i) (e i)) :=
    funext fun i => (E.site i).B ..
  rw [g, prod, warped, warped, warped, prod]
  rw [Base.here_part] at hx hy hx' hy'
  exact congrArg₂ (fun m n => E.sew m n)
    (C.valid.braid _ _ _ hx hy)
    (D.valid.braid _ _ _ hx' hy')

lemma unit : E.base.u = E.sew C.u D.u := rfl

private lemma left (p r) {x} (hx : E.base.On (E.base.part p) x) :
    E.base.op (E.base.part p) (fun i => (E.base.S i).L (r i)) (E.base.t E.base.u x) =
    E.base.op (E.base.part p) r x := by
  obtain ⟨a, b, h⟩ := E.pad r
  let l := E.base.op (E.base.part p)
  suffices hp : l (fun i => (E.base.S i).L (E.warp a b i)) (E.base.t E.base.u x) =
      l (E.warp a b) x by
    have rel i : r i * (E.base.S i).L (E.warp a b i) = (E.base.S i).L (r i) :=
      ((E.base.S i).left.fl ..).trans (congrArg _ (h i))
    replace hp := congrArg (l r) hp
    unfold l at hp
    rw [Base.op_op, Base.op_op] at hp
    simpa only [rel, h] using hp
  unfold l
  rw [← Base.here_part] at hx
  refine E.build_here (by simp) ?_ ?_ x hx
  swap
  · intro _ _ g g'; simp only [map_add, g, g']
  intro x x' hx hx'
  have f : (fun i => (E.base.S i).L (E.warp a b i)) =
      E.warp (fun i => C.ll (a i)) (fun i => D.ll (b i)) :=
    funext fun i => (E.site i).L ..
  rw [f, unit, prod, warped, warped]
  rw [Base.here_part] at hx hx'
  exact congrArg₂ (fun m n => E.sew m n)
    (C.valid.left _ _ hx)
    (D.valid.left _ _ hx')

private lemma right (p r) {x} (hx : E.base.On (E.base.part p) x) :
    E.base.op (E.base.part p) (fun i => (E.base.S i).Rho (r i)) (E.base.t x E.base.u) =
    E.base.op (E.base.part p) r x := by
  obtain ⟨a, b, h⟩ := E.pad r
  let l := E.base.op (E.base.part p)
  suffices hp : l (fun i => (E.base.S i).Rho (E.warp a b i)) (E.base.t x E.base.u) =
      l (E.warp a b) x by
    have rel i : r i * (E.base.S i).Rho (E.warp a b i) = (E.base.S i).Rho (r i) :=
      ((E.base.S i).right.fl ..).trans (congrArg _ (h i))
    replace hp := congrArg (l r) hp
    unfold l at hp
    rw [Base.op_op, Base.op_op] at hp
    simpa only [rel, h] using hp
  unfold l
  rw [← Base.here_part] at hx
  refine E.build_here (by simp) ?_ ?_ x hx
  swap
  · intro _ _ g g'; simp only [map_add, LinearMap.add_apply, g, g']
  intro x x' hx hx'
  have f : (fun i => (E.base.S i).Rho (E.warp a b i)) =
      E.warp (fun i => C.rr (a i)) (fun i => D.rr (b i)) :=
    funext fun i => (E.site i).Rho ..
  rw [f, unit, prod, warped, warped]
  rw [Base.here_part] at hx hx'
  exact congrArg₂ (fun m n => E.sew m n)
    (C.valid.right _ _ hx)
    (D.valid.right _ _ hx')

lemma valid : E.base.Valid where
    localize := fun x => by
      obtain ⟨p, h⟩ := E.small x
      exact ⟨_, (E.base.here_part).mp h⟩
    support := E.support
    eu := fun i => by
      have h : E.base.Here ∅ E.base.u :=
        E.here_sew (C.valid.on_u _) (D.valid.on_u _)
      exact h i (fun he => he)
    nat := E.nat
    left := by intro p; obtain ⟨_, rfl⟩ := E.base.all_part p; exact E.left _
    right := by intro p; obtain ⟨_, rfl⟩ := E.base.all_part p; exact E.right _
    braid := by intro p; obtain ⟨_, rfl⟩ := E.base.all_part p; exact E.braid _
    assoc := by intro p; obtain ⟨_, rfl⟩ := E.base.all_part p; exact E.assoc _

abbrev pre : Pre O k (s ∪ t) where
  toBase := E.base
  frame i := (E.site i).frame
  valid := E.valid

def incl1 : C.Hom E.pre where
  incl := Set.subset_union_left
  site i := (E.site ⟨i, .inl i.property⟩).incl1 i.property
  map := E.sew.flip D.u
  act i a x := by
    let j : ↥(s ∪ t) := ⟨i, .inl i.property⟩
    symm
    refine (E.act j (C.fill i.property a) (D.e i) x D.u).trans ?_
    have hd : D.Here ∅ D.u := D.valid.on_u _
    rw [(D.here_iff _ _).mp hd j (by simp), Base.turn, dite_eq_left i.property]
    rfl
  outside {i} hi x := by
    have hx : C.Here s x := fun j h => (h j.property).elim
    exact E.here_sew hx (D.valid.on_u _) i hi
  u := rfl
  t x y := by
    have hu := D.valid.left ∅ (fun _ => 0) (D.valid.on_u _)
    rw [D.op_empty, D.op_empty] at hu
    exact ((E.prod x D.u y D.u).trans (congrArg _ hu)).symm

def incl2 : D.Hom E.pre where
  incl := Set.subset_union_right
  site i := (E.site ⟨i, .inr i.property⟩).incl2 i.property
  map := E.sew C.u
  act i a x := by
    let j : ↥(s ∪ t) := ⟨i, .inr i.property⟩
    symm
    refine (E.act j (C.e i) (D.fill i.property a) C.u x).trans ?_
    have hc : C.Here ∅ C.u := C.valid.on_u _
    rw [(C.here_iff _ _).mp hc j (by simp), Base.turn, dite_eq_left i.property]
    rfl
  outside {i} hi x := by
    have hx : D.Here t x := fun j h => (h j.property).elim
    exact E.here_sew (C.valid.on_u _) hx i hi
  u := rfl
  t x y := by
    have hu := C.valid.left ∅ (fun _ => 0) (C.valid.on_u _)
    rw [C.op_empty, C.op_empty] at hu
    exact ((E.prod C.u x C.u y).trans (congrArg (fun z => E.sew z _) hu)).symm

end Exchange.Loom
end OAI.NumberTheory.Langlands.BlochKato.Price
