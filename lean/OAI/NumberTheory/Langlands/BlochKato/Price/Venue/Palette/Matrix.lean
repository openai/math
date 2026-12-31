module

public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic
public import Mathlib.Data.DFinsupp.BigOperators
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.BlochKato.Price.Laws
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The stabilizing matrix algebra

Underlying algebra and pair-of-ports tensor product.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Venue

open scoped Ac
variable {O : Type} [CommRing O]

/-- A palette of ports. Fix pairings to combine two ports into one. -/
structure Palette (C : Venue O) where
  I : Type
  obj : I → C
  pair : I → I → I
  pair_inj : ∀ {i i' j j'}, pair i i' = pair j j' → i = j ∧ i' = j'
  merge (i j : I) : IsoA (obj i ⊗ₒ obj j) (obj (pair i j))

namespace Palette

variable {C : Venue O} (P : Palette C)

/-- Matrices. Index order input-output; multiplication order last-first. -/
def Mat := Π₀ z : P.I × P.I, Mor (P.obj z.1) (P.obj z.2)
instance : AddCommGroup P.Mat := inferInstanceAs (AddCommGroup (Π₀ _, _))

open Classical

abbrev Edge (i j : P.I) := Mor (P.obj i) (P.obj j)

abbrev Entry (ij : P.I × P.I) := P.Edge ij.1 ij.2

def slot {i j : P.I} : P.Edge i j →+ P.Mat :=
  DFinsupp.singleAddHom P.Entry (i,j)

theorem slot_injective {i j : P.I} : Function.Injective (P.slot (i := i) (j := j)) := by
  intro x y h
  have h' := congrArg (fun a : P.Mat => DFinsupp.toFun a (i,j)) h
  change DFinsupp.single (β := P.Entry) (i,j) x _ = DFinsupp.single (β := P.Entry) (i,j) y _ at h'
  simpa only [DFinsupp.single_eq_same] using h'

theorem induction {p : P.Mat → Prop} (x : P.Mat) (zero : p 0)
    (slot : ∀ i j (f : P.Edge i j), p (P.slot f))
    (add : ∀ x y, p x → p y → p (x+y)) : p x :=
  DFinsupp.induction x zero (fun z f y _ _ ih => add _ y (slot z.1 z.2 f) ih)

def extend {M : Type} [AddCommGroup M] :
    (∀ i j, P.Edge i j →+ M) →+ (P.Mat →+ M) :=
  (DFinsupp.liftAddHom (β := P.Entry) (γ := M)).toAddMonoidHom.comp
    { toFun := fun f z => f z.1 z.2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem extend_slot {M : Type} [AddCommGroup M]
    (f : ∀ i j, P.Edge i j →+ M) {i j} (x : P.Edge i j) :
    P.extend f (P.slot x) = f i j x :=
  DFinsupp.liftAddHom_apply_single (fun z : P.I × P.I => f z.1 z.2) (i,j) x

def bilinear {M : Type} [AddCommGroup M]
    (f : ∀ i j k l, P.Edge i j →+ P.Edge k l →+ M) :
    P.Mat →+ P.Mat →+ M :=
  P.extend fun i j => P.extend.comp
    { toFun := fun x k l => f i j k l x
      map_zero' := funext fun _ => funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _ }

theorem bilinear_slot {M : Type} [AddCommGroup M]
    (f : ∀ i j k l, P.Edge i j →+ P.Edge k l →+ M)
    {i j k l} (x : P.Edge i j) (y : P.Edge k l) :
    P.bilinear f (P.slot x) (P.slot y) = f i j k l x y := by
  rw [bilinear, extend_slot, AddMonoidHom.comp_apply, extend_slot]
  rfl

def junction (i j : P.I) : P.Edge i j :=
  if h : i = j then h ▸ aid (P.obj i) else 0

theorem junction_eq (i : P.I) : P.junction i i = aid _ := by rw [junction, dite_eq_left rfl]

def mulOp : P.Mat →+ P.Mat →+ P.Mat :=
  P.bilinear fun i j k l => AddMonoidHom.mk'
    (fun f => AddMonoidHom.mk'
      (fun g => P.slot (g ≫ₐ P.junction l i ≫ₐ f)) (by
        intro g h; rw [Mor.add_seq, map_add]))
    (by
      intro f f'
      ext g
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Mor.seq_add, map_add])

instance : NonUnitalNonAssocRing P.Mat where
  toAddCommGroup := inferInstance
  mul x y := P.mulOp x y
  zero_mul y := show P.mulOp 0 y = 0 by rw [map_zero, AddMonoidHom.zero_apply]
  mul_zero x := (P.mulOp x).map_zero
  left_distrib x := (P.mulOp x).map_add
  right_distrib x y z := show P.mulOp (x+y) z = _ by rw [map_add]; rfl

theorem mul_slot {i j k l} (f : P.Edge i j) (g : P.Edge k l) :
    P.slot f * P.slot g = P.slot (g ≫ₐ P.junction l i ≫ₐ f) := by
  change P.mulOp _ _ = _
  rw [mulOp, bilinear_slot]
  rfl

theorem slot_seq {i j k} (f : P.Edge i j) (g : P.Edge j k) :
    P.slot (f ≫ₐ g) = P.slot g * P.slot f := by
  rw [mul_slot, junction_eq, Mor.aid_seq]

theorem mismatch {i j k l} (f : P.Edge i j) (g : P.Edge k l)
    (hne : l ≠ i) : P.slot f * P.slot g = 0 := by
  rw [mul_slot, junction, dite_eq_right hne, Mor.zero_seq, Mor.seq_zero, map_zero]

instance : NonUnitalRing P.Mat where
  mul_assoc x y z := by
    induction x using P.induction with
    | zero => simp
    | add _ _ ih hj => rw [add_mul, add_mul, add_mul, ih, hj]
    | slot =>
      induction y using P.induction with
      | zero => simp
      | add _ _ ih hj => rw [mul_add, add_mul, add_mul, mul_add, ih, hj]
      | slot =>
        induction z using P.induction with
        | zero => simp
        | add _ _ ih hj => rw [mul_add, mul_add, mul_add, ih, hj]
        | slot => simp only [mul_slot, Mor.seq_assoc]

abbrev bar (i : P.I) : P.Mat := P.slot (aid (P.obj i))

theorem corner_in {i j} (f : P.Edge i j) :
    P.bar j * P.slot f = P.slot f ∧ P.slot f * P.bar i = P.slot f := by
  simp only [bar, ← slot_seq, Mor.seq_aid, Mor.aid_seq, and_self]

theorem corner_full (i j) (x : P.Mat) :
    ∃ f : P.Edge i j, P.slot f = P.bar j * x * P.bar i := by
  induction x using P.induction with
  | zero => exact ⟨0, by rw [mul_zero, zero_mul, map_zero]⟩
  | slot => rw [bar, bar, mul_slot, mul_slot]; exact ⟨_, rfl⟩
  | add _ _ ih hj =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := hj
    exact ⟨f + g, by rw [map_add, hf, hg, mul_add, add_mul]⟩

/-- Every finite collection is supported by finitely many bars. -/
theorem backing (s : Finset P.Mat) :
    ∃ t : Finset P.I, ∀ x ∈ s, (∑ i ∈ t, P.bar i) * x = x ∧ x * (∑ i ∈ t, P.bar i) = x := by
  have key (x : P.Mat) :
      ∃ t : Finset P.I, ∀ u ⊇ t,
        (∑ i ∈ u, P.bar i) * x = x ∧ x * (∑ i ∈ u, P.bar i) = x := by
    induction x using P.induction with
    | zero => exact ⟨∅, fun _ _ => ⟨mul_zero _, zero_mul _⟩⟩
    | slot i j f =>
      refine ⟨{i,j}, fun u hu => ?_⟩
      rw [Finset.sum_mul, Finset.mul_sum,
        Finset.sum_eq_single_of_mem j (hu (by simp)),
        Finset.sum_eq_single_of_mem i (hu (by simp))]
      · exact P.corner_in _
      · exact fun k _ hk => P.mismatch _ _ hk
      · exact fun k _ hk => P.mismatch _ _ hk.symm
    | add x y ih hj =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, ht⟩ := hj
      refine ⟨s ∪ t, fun u hu => ?_⟩
      obtain ⟨a,b⟩ := hs u ((Finset.subset_union_left).trans hu)
      obtain ⟨c,d⟩ := ht u ((Finset.subset_union_right).trans hu)
      rw [mul_add, add_mul, a,b,c,d]
      exact ⟨rfl,rfl⟩
  choose t ht using key
  exact ⟨s.biUnion t, fun x hx => ht x _ (Finset.subset_biUnion_of_mem _ hx)⟩

def action (a : O) : P.Mat →+ P.Mat :=
  P.extend (fun _ _ => P.slot.comp (AddMonoidHom.mk' (C.scale a) (C.scale_add a)))

theorem action_slot (a : O) {i j} (f : P.Edge i j) :
    P.action a (P.slot f) = P.slot (C.scale a f) := by rw [action, extend_slot]; rfl

local instance : SMul O P.Mat := ⟨fun a x => P.action a x⟩

@[instance_reducible]
def modOp : Module O P.Mat where
  smul_zero a := map_zero (P.action a)
  smul_add a := map_add (P.action a)
  add_smul a b x := by
    change P.action (a+b) x = P.action a x + P.action b x
    induction x using P.induction with
    | zero => simp
    | slot => simp only [action_slot, C.add_scale, map_add]
    | add _ _ ih hj => rw [map_add, map_add, map_add, ih, hj, add_add_add_comm]
  zero_smul x := by
    change P.action 0 x = 0
    induction x using P.induction with
    | zero => simp
    | slot => rw [action_slot, C.zero_scale, map_zero]
    | add _ _ ih hj => rw [map_add, ih, hj, zero_add]
  mul_smul a b x := by
    change P.action (a*b) x = P.action a (P.action b x)
    induction x using P.induction with
    | zero => simp
    | slot => simp only [action_slot, C.mul_scale]
    | add _ _ ih hj => rw [map_add, map_add, map_add, ih, hj]
  one_smul x := by
    change P.action 1 x = x
    induction x using P.induction with
    | zero => simp
    | slot => rw [action_slot, C.one_scale]
    | add _ _ ih hj => rw [map_add, ih, hj]

theorem mul_act (x : P.Mat) (a : O) (y : P.Mat) :
    x * P.action a y = P.action a (x*y) := by
  induction x using P.induction with
  | zero => simp
  | add _ _ ih hj => rw [add_mul, add_mul, map_add, ih, hj]
  | slot =>
    induction y using P.induction with
    | zero => simp
    | add _ _ ih hj => rw [map_add, mul_add, mul_add, map_add, ih, hj]
    | slot => simp only [action_slot, mul_slot, C.scale_seq]

theorem act_mul (a : O) (x y : P.Mat) :
    P.action a x * y = P.action a (x*y) := by
  induction y using P.induction with
  | zero => simp
  | add _ _ ih hj => rw [mul_add, mul_add, map_add, ih, hj]
  | slot =>
    induction x using P.induction with
    | zero => simp
    | add _ _ ih hj => rw [map_add, add_mul, add_mul, map_add, ih, hj]
    | slot => simp only [action_slot, mul_slot, C.seq_scale]

def braidSlot {i j k l} (f : P.Edge i j) (g : P.Edge k l) :
    P.Edge (P.pair i k) (P.pair j l) :=
  (P.merge i k).inv ≫ₐ f ⊗ₐ g ≫ₐ (P.merge j l).hom

def loom : P.Mat →+ P.Mat →+ P.Mat :=
  P.bilinear fun _ _ _ _ => AddMonoidHom.mk'
    (fun f => AddMonoidHom.mk'
      (fun g => P.slot (P.braidSlot f g)) (by
        intro g h; simp only [braidSlot, tMap_add, Mor.add_seq, Mor.seq_add, map_add]))
    (by
      intro f f'
      ext g
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply,
        braidSlot, add_tMap, Mor.add_seq, Mor.seq_add, map_add])

theorem loom_slot {i j k l} (f : P.Edge i j) (g : P.Edge k l) :
    P.loom (P.slot f) (P.slot g) = P.slot (P.braidSlot f g) := by
  rw [loom, bilinear_slot]
  rfl

theorem loom_bar (i j) : P.loom (P.bar i) (P.bar j) = P.bar (P.pair i j) := by
  rw [bar, bar, loom_slot, braidSlot, tMap_aid, Mor.aid_seq, IsoA.inv_hom]

theorem loom_mul (x y z w : P.Mat) :
    P.loom (x*z) (y*w) = P.loom x y * P.loom z w := by
  induction x using P.induction with
  | zero => simp
  | add _ _ ih hj =>
    simp only [add_mul, map_add, AddMonoidHom.add_apply, ih,hj]
  | slot i j f =>
    induction y using P.induction with
    | zero => simp
    | add _ _ ih hj => simp only [add_mul, map_add, ih,hj]
    | slot i' j' f' =>
      induction z using P.induction with
      | zero => simp
      | add _ _ ih hj => simp only [mul_add, map_add, AddMonoidHom.add_apply, ih,hj]
      | slot k l g =>
        induction w using P.induction with
        | zero => simp
        | add _ _ ih hj => simp only [mul_add, map_add, ih,hj]
        | slot k' l' g' =>
          rw [loom_slot, loom_slot]
          by_cases h : l = i ∧ l' = i'
          · rcases h with ⟨rfl,rfl⟩
            rw [← slot_seq, ← slot_seq, loom_slot, ← slot_seq]
            simp only [braidSlot, tMap_seq, Mor.seq_assoc, IsoA.hom_inv_seq]
          · rw [mismatch _ (P.braidSlot f f') _ (mt P.pair_inj h)]
            rcases not_and_or.mp h with h | h
            · rw [mismatch _ f _ h, map_zero, AddMonoidHom.zero_apply]
            · rw [mismatch _ f' _ h, map_zero]

theorem loom_left (a : O) (x y : P.Mat) :
    P.loom (P.action a x) y = P.action a (P.loom x y) := by
  induction y using P.induction with
  | zero => simp
  | add _ _ ih hj => simp only [map_add, ih,hj]
  | slot =>
    induction x using P.induction with
    | zero => simp
    | add _ _ ih hj => simp only [map_add, AddMonoidHom.add_apply, ih,hj]
    | slot =>
      simp only [action_slot, loom_slot, braidSlot, C.scale_tMap, C.scale_seq, C.seq_scale]

theorem loom_right (a : O) (x y : P.Mat) :
    P.loom x (P.action a y) = P.action a (P.loom x y) := by
  induction x using P.induction with
  | zero => simp
  | add _ _ ih hj => simp only [map_add, AddMonoidHom.add_apply, ih,hj]
  | slot =>
    induction y using P.induction with
    | zero => simp
    | add _ _ ih hj => simp only [map_add, ih,hj]
    | slot =>
      simp only [action_slot, loom_slot, braidSlot, C.tMap_scale, C.scale_seq, C.seq_scale]

end Palette

end OAI.NumberTheory.Langlands.BlochKato.Price.Venue
