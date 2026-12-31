module

public import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps

/-!
# Verifying coupon coherence in a cyclic model

When the unit generates on every finite window, it suffices to
check that the tensor of unit with unit is unit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
    (C : Base O K s)

def seed (p : Finset s) (a : C.Maps) := C.op p a C.u

structure CyclicAction : Prop where
  localize (x : C.V) : ∃ p : Finset s, C.On p x
  support (i) (x : C.V) : ∃ y, (C.S i).Obj y ∧ C.act i y x = x
  eu (i) : C.act i (C.S i).e C.u = C.u
  nat (i a b x y) :
    C.act i ((C.S i).t a b) (C.t x y) =
    C.t (C.act i a x) (C.act i b y)
  unit : C.t C.u C.u = C.u
  span (p) (x) : C.On (p : Finset s) x →
    x ∈ Submodule.span K (Set.range (seed C p))

lemma op_seed (p a b) :
    C.op p a (seed C p b) = seed C p (fun i => a i * b i) := C.op_op ..

namespace CyclicAction

private lemma path {T A : Type} [Mul T] [Mul A]
    {F G f g : T → A} (h : Between F G f g) (a b : T)
    {e z} (he : F e = z) (hf : f e = z) :
    f a * F b * z = G (a*b) * z := by
  rw [h.fr, ← he, h.fr, ← h.fl, hf, he]

variable {C} (h : CyclicAction C)
include h

lemma tensor (p a b) :
    C.t (seed C p a) (seed C p b) =
    seed C p (fun i => (C.S i).t (a i) (b i)) := by
  rw [seed, seed, ← C.op_nat h.nat, h.unit]
  rfl

lemma one (p) : seed C p (fun i => (C.S i).e) = C.u :=
  C.op_fix (fun i _ => h.eu i)

lemma eq {p} {a b : C.Maps}
    (e : ∀ i, a i * (C.S i).e = b i * (C.S i).e) :
    seed C p a = seed C p b := by
  rw [seed, seed, ← h.one p, op_seed, op_seed]
  exact congrArg _ (funext e)

lemma induction (p : Finset s) {P : C.V → Prop}
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (r : K) x, P x → P (r • x))
    (basis : ∀ a, P (seed C p a)) : ∀ x, C.On p x → P x :=
  fun x hx => Submodule.span_induction
    (p := fun x _ => P x)
    (by rintro _ ⟨a, rfl⟩; exact basis a) zero
    (fun _ _ _ _ => add _ _) (fun _ _ _ => smul _ _) (h.span p x hx)

lemma left (p : Finset s) (a : C.Maps) (x) (hx : C.On p x) :
    C.op p (fun i => (C.S i).L (a i)) (C.t C.u x) = C.op p a x := by
  revert x
  refine h.induction p (by simp) (fun _ _ e f => by simp [e, f]) (fun _ _ e => by simp [e]) ?_
  intro d
  rw [← h.one p, h.tensor, op_seed, op_seed]
  apply h.eq
  intro i
  exact path (C.S i).left _ (d i) (C.S i).te (C.S i).Le

lemma right (p : Finset s) (a : C.Maps) (x) (hx : C.On p x) :
    C.op p (fun i => (C.S i).Rho (a i)) (C.t x C.u) = C.op p a x := by
  revert x
  refine h.induction p (by simp) (fun _ _ e f => by simp [e, f]) (fun _ _ e => by simp [e]) ?_
  intro d
  rw [← h.one p, h.tensor, op_seed, op_seed]
  apply h.eq
  intro i
  exact path (C.S i).right _ (d i) (C.S i).te (C.S i).Re

lemma braid (p : Finset s) (a b : C.Maps) (x y) (hx : C.On p x) (hy : C.On p y) :
    C.op p (fun i => (C.S i).B (a i) (b i)) (C.t x y) =
    C.t (C.op p b y) (C.op p a x) := by
  revert x
  refine h.induction p (by simp) (fun _ _ e f => by simp [e, f]) (fun _ _ e => by simp [e]) ?_
  intro d
  revert y
  refine h.induction p (by simp) (fun _ _ e f => by simp [e, f]) (fun _ _ e => by simp [e]) ?_
  intro g
  simp only [h.tensor, op_seed]
  apply h.eq
  intro i
  exact path (C.S i).braid (a i, b i) (d i, g i)
    (e := ((C.S i).e, (C.S i).e)) (C.S i).te (C.S i).Be

lemma assoc (p : Finset s) (a b c : C.Maps) (x y z)
    (hx : C.On p x) (hy : C.On p y) (hz : C.On p z) :
    C.op p (fun i => (C.S i).A (a i) (b i) (c i)) (C.t (C.t x y) z) =
    C.t (C.op p a x) (C.t (C.op p b y) (C.op p c z)) := by
  revert x
  refine h.induction p (by simp) (fun _ _ e f => by simp [e, f]) (fun _ _ e => by simp [e]) ?_
  intro d
  revert y
  refine h.induction p (by simp) (fun _ _ e f => by simp [e, f]) (fun _ _ e => by simp [e]) ?_
  intro g
  revert z
  refine h.induction p (by simp) (fun _ _ e f => by simp [e, f]) (fun _ _ e => by simp [e]) ?_
  intro r
  simp only [h.tensor, op_seed]
  apply h.eq
  intro i
  exact path (C.S i).assoc (a i, b i, c i) (d i, g i, r i)
    (e := ((C.S i).e, (C.S i).e, (C.S i).e))
    (by simp only [(C.S i).te]) (C.S i).Ae

theorem valid : C.Valid where
  localize := h.localize
  support := h.support
  eu := h.eu
  nat := h.nat
  left p a := h.left p a _
  right p a := h.right p a _
  braid p a b := h.braid p a b _ _
  assoc p a b c := h.assoc p a b c _ _ _

end CyclicAction

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
