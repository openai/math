module
public import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-!
# Criterion to build pre-rooms on finite sets
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {O K : Type} [CommRing O] [CommRing K] [Algebra O K] {I : Type} {s : Set I}
namespace Base
variable (C : Base O K s)

open Finset

def Fits (x : C.V) (a : C.Maps) : Prop :=
  ∀ i, (C.S i).Obj (a i) ∧ C.act i (a i) x = x

/-- For each coherence law and each tuple of coupons may verify on some supports. -/
structure Test [Fintype s] : Prop where
  eu (i) : C.act i (C.S i).e C.u = C.u
  nat (i a b x y) :
    C.act i ((C.S i).t a b) (C.t x y) =
    C.t (C.act i a x) (C.act i b y)
  left (x) : ∃ a, C.Fits x a ∧
    C.op univ (fun i => (C.S i).L (a i)) (C.t C.u x) = x
  right (x) : ∃ a, C.Fits x a ∧
    C.op univ (fun i => (C.S i).Rho (a i)) (C.t x C.u) = x
  braid (x y) : ∃ a b, C.Fits x a ∧ C.Fits y b ∧
    C.op univ (fun i => (C.S i).B (a i) (b i)) (C.t x y) = C.t y x
  assoc (x y z) : ∃ a b c, C.Fits x a ∧ C.Fits y b ∧ C.Fits z c ∧
    C.op univ (fun i => (C.S i).A (a i) (b i) (c i)) (C.t (C.t x y) z) = C.t x (C.t y z)

namespace Test

private theorem shift {p : Finset s} {x y α β} (h : C.op p α x = x)
    (e : C.op p β x = y)
    (a b : C.Maps) (eq : ∀ i, a i * α i = b i * β i) :
    C.op p a x = C.op p b y := by
  conv_lhs => rw [← h, op_op]
  rw [← e, op_op]
  exact congrArg (fun c => C.op p c x) (funext eq)

variable [Fintype s]
private theorem omit_rest (p : Finset s) (a b : C.Maps) (x : C.V) (hx : C.On p x)
    (in_eq : ∀ i ∈ p, a i = b i) (out_eq : ∀ i ∉ p, a i = (C.S i).e) :
    C.op univ a x = C.op p b x := by
  rw [C.op_of_subset (subset_univ p) (fun i _ hi => by
    rw [out_eq i hi]
    exact hx _ hi), C.op_congr in_eq]

private abbrev v : C.Maps := fun i => (C.S i).e
private abbrev cross (a b : C.Maps) : C.Maps :=
  fun i => (C.S i).t (a i) (b i)

variable {C} (T : C.Test)
include T

private theorem cross_op (p) (a b : C.Maps) (x y) :
    C.op p (cross C a b) (C.t x y) = C.t (C.op p a x) (C.op p b y) :=
  C.op_nat T.nat p a b x y

private theorem u_fixed : C.op univ (v C) C.u = C.u := C.op_fix (fun i _ => T.eu i)

omit T in
private theorem fits_fixed {x : C.V} {a : C.Maps} (h : C.Fits x a) :
    C.op univ a x = x := C.op_fix (fun i _ => (h i).2)

private theorem left_top (a : C.Maps) (x : C.V) :
    C.op univ (fun i => (C.S i).L (a i)) (C.t C.u x) = C.op univ a x := by
  obtain ⟨p,hp,e⟩ := T.left x
  exact shift C (α:=cross C (v C) p) (by rw [T.cross_op,T.u_fixed,fits_fixed hp])
    e _ _ (fun i => ((C.S i).left.fr ..).trans ((C.S i).left.fl ..).symm)

private theorem right_top (a : C.Maps) (x : C.V) :
    C.op univ (fun i => (C.S i).Rho (a i)) (C.t x C.u) = C.op univ a x := by
  obtain ⟨p,hp,e⟩ := T.right x
  exact shift C (α:=cross C p (v C)) (by rw [T.cross_op,fits_fixed hp,T.u_fixed])
    e _ _ (fun i => ((C.S i).right.fr ..).trans ((C.S i).right.fl ..).symm)

private theorem braid_top (a b : C.Maps) (x y : C.V) :
    C.op univ (fun i => (C.S i).B (a i) (b i)) (C.t x y) =
      C.t (C.op univ b y) (C.op univ a x) := by
  obtain ⟨p,q,hp,hq,e⟩ := T.braid x y
  rw [← T.cross_op]
  exact shift C (α:=cross C p q) (by rw [T.cross_op,fits_fixed hp,fits_fixed hq])
    e _ _ (fun i => ((C.S i).braid.fr (a i,b i) (p i,q i)).trans ((C.S i).braid.fl ..).symm)

private theorem assoc_top (a b c : C.Maps) (x y z : C.V) :
    C.op univ (fun i => (C.S i).A (a i) (b i) (c i)) (C.t (C.t x y) z) =
      C.t (C.op univ a x) (C.t (C.op univ b y) (C.op univ c z)) := by
  obtain ⟨p,q,r,hp,hq,hr,e⟩ := T.assoc x y z
  rw [← T.cross_op, ← T.cross_op]
  exact shift C (α:=cross C (cross C p q) r)
    (by rw [T.cross_op,T.cross_op,fits_fixed hp,fits_fixed hq,fits_fixed hr])
    e _ _ (fun i =>
      ((C.S i).assoc.fr (a i,b i,c i) (p i,q i,r i)).trans ((C.S i).assoc.fl ..).symm)

private theorem on_u {p} : C.On p C.u := fun i _ => T.eu i

private theorem on_pair {p} {x y : C.V} (hx : C.On p x) (hy : C.On p y) :
    C.On p (C.t x y) := by
  intro i hi
  rw [← (C.S i).te,T.nat,hx i hi,hy i hi]

open scoped Classical in
private def fill (p : Finset s) (a : C.Maps) : C.Maps :=
  fun i => if i ∈ p then a i else (C.S i).e

omit T in
private theorem filled {p : Finset s} (a : C.Maps) {x} (hx : C.On p x) :
    C.op univ (fill p a) x = C.op p a x :=
  omit_rest C p _ _ _ hx (fun _ hi => ite_eq_left hi) (fun _ hi => ite_eq_right hi)

theorem valid : C.Valid where
  localize x := ⟨univ,fun i hi => (hi (mem_univ i)).elim⟩
  support i x := by
    obtain ⟨a,h,_⟩ := T.left x
    exact ⟨_,h i⟩
  eu := T.eu
  nat := T.nat
  left p a x hx := by
    rw [← filled a hx, ← T.left_top]
    exact (omit_rest C p _ _ _ (T.on_pair T.on_u hx)
      (fun _ hi => by simp [fill,hi])
      (fun i hi => by simpa [fill,hi] using (C.S i).Le)).symm
  right p a x hx := by
    rw [← filled a hx, ← T.right_top]
    exact (omit_rest C p _ _ _ (T.on_pair hx T.on_u)
      (fun _ hi => by simp [fill,hi])
      (fun i hi => by simpa [fill,hi] using (C.S i).Re)).symm
  braid p a b x y hx hy := by
    rw [← filled a hx, ← filled b hy, ← T.braid_top]
    exact (omit_rest C p _ _ _ (T.on_pair hx hy)
      (fun _ hi => by simp [fill,hi])
      (fun i hi => by simpa [fill,hi] using (C.S i).Be)).symm
  assoc p a b c x y z hx hy hz := by
    rw [← filled a hx, ← filled b hy, ← filled c hz, ← T.assoc_top]
    exact (omit_rest C p _ _ _ (T.on_pair (T.on_pair hx hy) hz)
      (fun _ hi => by simp [fill,hi])
      (fun i hi => by simpa [fill,hi] using (C.S i).Ae)).symm
