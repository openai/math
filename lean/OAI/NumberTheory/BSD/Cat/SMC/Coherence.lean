module
public import OAI.NumberTheory.BSD.Cat.SMC.Prod
public import OAI.NumberTheory.BSD.Cat.SMC.Zip
import OAI.NumberTheory.BSD.Cat.Wire.SMC

/-!
# Symmetric monoidal coherence

If a bag of variables has no duplicates, parallel structural
paths through forms on that bag interpret equally. Proof: exploit
that tensor multiplication is itself symmetric monoidal.
Thus path equality is closed under pointwise tensor of assignments
of variables. Split into assignments with a single active variable.

A few particular identities (associativity etc for the tensorator;
unit coherence) are dispensed with by `smc_diagram`, which independently
computes proofs of fixed-size binary tensor identities. Here instead
the paths and arities can be variable and arbitrary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat.SMC
open Obj

def mul (C : SMC) [C.Tensor] : Fun (C.prod C) C where
  obj X := X.1 ⊗ˢ X.2
  map f := f.1 ⊗ʰ f.2
  map_id X := id_tens_id X.1 X.2
  map_comp g f := Hom.tens_comp g.1 f.1 g.2 f.2

namespace Mul
variable {C : SMC} [C.Tensor]

def cross (w x y z : C.Obj) :
    (w ⊗ˢ x) ⊗ˢ y ⊗ˢ z ≅ˢ (w ⊗ˢ y) ⊗ˢ x ⊗ˢ z :=
  (w.assoc x _).trans <|
    ((Iso.refl w).tens <|
      (x.assoc y z).symm.trans <|
        ((x.braid y).tens (.refl z)).trans (y.assoc x z)).trans <|
      (w.assoc y _).symm

theorem naturality {w x y z w' x' y' z' : C.Obj}
    (a : w ⟶ˢ w') (b : x ⟶ˢ x') (c : y ⟶ˢ y') (d : z ⟶ˢ z') :
    (cross w' x' y' z').hom ∘ˢ (a ⊗ʰ b) ⊗ʰ c ⊗ʰ d =
      (a ⊗ʰ c) ⊗ʰ b ⊗ʰ d ∘ˢ (cross w x y z).hom := by
  unfold cross
  smc_diagram

theorem assoc (a a' b b' c c' : C.Obj) :
    (a ⊗ˢ a').id ⊗ʰ (cross b c b' c').hom ∘ˢ
      (cross a (b ⊗ˢ c) a' (b' ⊗ˢ c')).hom ∘ˢ
      (a.assoc b c).hom ⊗ʰ (a'.assoc b' c').hom =
    ((a ⊗ˢ a').assoc (b ⊗ˢ b') (c ⊗ˢ c')).hom ∘ˢ
      (cross a b a' b').hom ⊗ʰ (c ⊗ˢ c').id ∘ˢ
      (cross (a ⊗ˢ b) c (a' ⊗ˢ b') c').hom := by
  unfold cross
  smc_diagram

theorem braid (a a' b b' : C.Obj) :
    (cross b a b' a').hom ∘ˢ (a.braid b).hom ⊗ʰ (a'.braid b').hom =
    ((a ⊗ˢ a').braid (b ⊗ˢ b')).hom ∘ˢ (cross a b a' b').hom := by
  unfold cross
  smc_diagram

theorem unitLeft (a a' : C.Obj) :
    a.unitLeft.hom ⊗ʰ a'.unitLeft.hom =
    (a ⊗ˢ a').unitLeft.hom ∘ˢ C.unit.unitLeft.hom ⊗ʰ (a ⊗ˢ a').id ∘ˢ
      (cross C.unit a C.unit a').hom := by
  unfold cross
  smc_diagram

theorem unitRight (a a' : C.Obj) :
    a.unitRight.hom ⊗ʰ a'.unitRight.hom =
    (a ⊗ˢ a').unitRight.hom ∘ˢ (a ⊗ˢ a').id ⊗ʰ C.unit.unitLeft.hom ∘ˢ
      (cross a C.unit a' C.unit).hom := by
  unfold cross
  smc_diagram

end Mul

instance (C : SMC) [C.Tensor] : C.mul.Monoidal where
  tens X Y := Mul.cross X.1 Y.1 X.2 Y.2
  unit := C.unit.unitLeft
  naturality f g := Mul.naturality f.1 g.1 f.2 g.2
  assoc X Y Z := Mul.assoc X.1 X.2 Y.1 Y.2 Z.1 Z.2
  braid X Y := Mul.braid X.1 X.2 Y.1 Y.2
  unitLeft X := Mul.unitLeft X.1 X.2
  unitRight X := Mul.unitRight X.1 X.2

end OAI.NumberTheory.BSD.Cat.SMC

/-!
## One-spot coherence

Auxiliary base case for symmetric monoidal coherence: if variable
occurrences are interpreted by the unit, with at most one exception,
all parallel wirings agree.

Decorate each subtree with either a comparison to the unit, a comparison
to a single fixed object, or nothing ('overflow'). Merge these decorations
at tensor nodes using unitors. They are compatible with wiring paths by
the elementary unit coherence. If total cost ≤ 1, no overflow.
-/

namespace OAI.NumberTheory.BSD.Cat.Form.Coherence
open SMC SMC.Obj
variable {C : SMC} [C.Tensor]

inductive Spot (A X : C.Obj)
  | off : (X ≅ˢ C.unit) → Spot A X
  | on : (X ≅ˢ A) → Spot A X
  | overflow

namespace Spot

variable {A X Y Z : C.Obj}

def cost : Spot A X → ℕ
  | .off _ => 0
  | .on _ => 1
  | .overflow => 2

def unit : Spot A C.unit := .off (.refl _)

def tens : Spot A X → Spot A Y → Spot A (X ⊗ˢ Y)
  | .off e, .off f => .off ((e.tens f).trans (unitLeft _))
  | .off e, .on f => .on ((e.tens f).trans (unitLeft _))
  | .on e, .off f => .on ((e.tens f).trans (unitRight _))
  | _, _ => .overflow

theorem cost_tens (x : Spot A X) (y : Spot A Y) :
    (x.tens y).cost ≤ x.cost + y.cost := by
  cases x <;> cases y <;> simp [cost,tens]

def pull (e : X ≅ˢ Y) : Spot A Y → Spot A X
  | .off f => .off (e.trans f)
  | .on f => .on (e.trans f)
  | .overflow => .overflow

theorem cost_pull (e : X ≅ˢ Y) (y : Spot A Y) :
    (pull e y).cost = y.cost := by cases y <;> rfl

theorem pull_refl (x : Spot A X) : pull (.refl X) x = x := by
  cases x <;> simp [pull, Iso.ext_iff]

theorem pull_symm (e : X ≅ˢ Y) (y : Spot A Y) :
    pull e.symm (pull e y) = y := by
  cases y <;> simp [pull, Iso.ext_iff]

theorem pull_trans (e : X ≅ˢ Y) (f : Y ≅ˢ Z) (z : Spot A Z) :
    pull (e.trans f) z = pull e (pull f z) := by
  cases z <;> simp [pull, Iso.ext_iff]

theorem pull_tens {X' Y' : C.Obj} (e : X ≅ˢ X') (f : Y ≅ˢ Y') (x : Spot A X') (y : Spot A Y') :
    pull (e.tens f) (x.tens y) = (pull e x).tens (pull f y) := by
  cases x <;> cases y <;> try rfl
  all_goals simp [pull, tens, Iso.ext_iff]

theorem unique {e f : X ≅ˢ Y} {y : Spot A Y} (h : y.cost ≤ 1)
    (he : pull e y = pull f y) : e = f := by
  cases y with
  | overflow => simp [cost] at h
  | off i | on i =>
    simp [pull, Iso.ext_iff] at he
    exact Iso.ext (i.cancel_left he)

def pack : {n : ℕ} → {X : Fin n → C.Obj} → (∀ i, Spot A (X i)) → Spot A (Obj.pack X)
  | 0, X, _ => pull (Obj.packZero X) unit
  | _+1, X, x => pull (Obj.packSucc X) ((x 0).tens (pack fun i => x i.succ))

theorem cost_pack {n : ℕ} {X : Fin n → C.Obj} (x : ∀ i, Spot A (X i)) :
    (pack x).cost ≤ ∑ i, (x i).cost := by
  induction n with
  | zero => rw [pack,cost_pull]; exact Nat.zero_le _
  | succ n ih =>
    rw [pack,cost_pull, Fin.sum_univ_succ]
    exact le_trans (cost_tens _ _) (Nat.add_le_add le_rfl (ih _))

theorem assoc (x : Spot A X) (y : Spot A Y) (z : Spot A Z) :
    pull (Obj.assoc X Y Z) (x.tens (y.tens z)) = (x.tens y).tens z := by
  cases x <;> cases y <;> cases z <;> try rfl
  all_goals simp [pull, tens, Iso.ext_iff]; smc_diagram

theorem braid (x : Spot A X) (y : Spot A Y) :
    pull (Obj.braid X Y) (y.tens x) = x.tens y := by
  cases x <;> cases y <;> try rfl
  all_goals simp [pull, tens, Iso.ext_iff]; smc_diagram

theorem unitLeft (x : Spot A X) :
    pull X.unitLeft x = unit.tens x := by
  cases x <;> try rfl
  all_goals simp [pull, unit, tens, Iso.ext_iff]; smc_diagram

theorem unitRight (x : Spot A X) :
    pull X.unitRight x = x.tens unit := by
  cases x <;> try rfl
  all_goals simp [pull, unit, tens, Iso.ext_iff]; smc_diagram

end Spot

variable {α : Type*} {t u : Form α}
variable {A : C.Obj} {X : α → C.Obj} (x : ∀ a, Spot A (X a))

def label (t : Form α) : Spot A (t.eval X) :=
  Form.rec x Spot.unit (fun _ _ => Spot.tens) (fun _ => Spot.pack) t

theorem cost_label (t : Form α) :
    (label x t).cost ≤ (t.bag.map fun a => (x a).cost).sum := by
  induction t with
  | var a =>
    simp only [bag_var, Multiset.map_singleton, Multiset.sum_singleton]
    exact le_rfl
  | unit => exact Nat.zero_le _
  | tens t u ht hu =>
    rw [bag_tens, Multiset.map_add, Multiset.sum_add]
    exact le_trans (Spot.cost_tens (label x t) (label x u)) (Nat.add_le_add ht hu)
  | pack t ht =>
    let f : Multiset α →+ ℕ := {
      toFun := fun b => (b.map fun a => (x a).cost).sum
      map_zero' := by simp
      map_add' := by intros; simp
    }
    change _ ≤ f (∑ i, (t i).bag)
    rw [map_sum]
    exact le_trans (Spot.cost_pack (fun i => label x (t i))) (Finset.sum_le_sum fun i _ => ht i)

theorem path_label (p : Path t u) :
    Spot.pull (p.eval X) (label x u) = label x t := by
  induction p with
  | refl t => exact Spot.pull_refl _
  | symm p ih =>
    rw [← ih]
    exact Spot.pull_symm (p.eval X) _
  | trans p q ih jh =>
    exact (Spot.pull_trans (p.eval X) (q.eval X) _).trans (by rw [jh, ih])
  | @tens t t' u u' p q ih jh =>
    exact (Spot.pull_tens (p.eval X) (q.eval X) (label x t') (label x u')).trans
      (by rw [ih, jh]; rfl)
  | assoc t u v => exact Spot.assoc (label x t) (label x u) (label x v)
  | braid t u => exact Spot.braid (label x t) (label x u)
  | unitLeft t => exact Spot.unitLeft (label x t)
  | unitRight t => exact Spot.unitRight (label x t)
  | packZero t =>
    change _ = Spot.pack (fun i => label x (t i))
    rw [Spot.pack]
    rfl
  | packSucc t =>
    change _ = Spot.pack (fun i => label x (t i))
    rw [Spot.pack]
    rfl

theorem base (p q : Path t u)
    (h : (t.bag.map fun a => (x a).cost).sum ≤ 1) :
    p.eval X = q.eval X := by
  rw [p.bag_eq] at h
  exact Spot.unique ((cost_label x u).trans h) ((path_label x p).trans (path_label x q).symm)

end OAI.NumberTheory.BSD.Cat.Form.Coherence

namespace OAI.NumberTheory.BSD.Cat.Form
open SMC SMC.Obj
variable {C : SMC} [C.Tensor] {D : SMC} [D.Tensor]
  {α : Type*} {t u : Form α} (p q : Path t u)

namespace Coherence

theorem transport (F : Fun C D) [F.Monoidal] {X : α → C.Obj} {Y : α → D.Obj}
    (e : ∀ i, F.obj (X i) ≅ˢ Y i) :
    F.map (p.eval X).hom = F.map (q.eval X).hom ↔ p.eval Y = q.eval Y := by
  have w (r : Path t u) :
      (F.zipEvalIso e u).hom ∘ˢ F.map (r.eval X).hom =
      (r.eval Y).hom ∘ˢ (F.zipEvalIso e t).hom := by
    rw [F.zipEvalIso_hom, F.zipEvalIso_hom]
    exact (F.rel_path r (fun i => (e i).hom)).w
  constructor
  · intro h
    apply Iso.ext
    apply (F.zipEvalIso e t).cancel_right
    rw [← w, ← w, h]
  · intro h
    apply (F.zipEvalIso e u).cancel_left
    rw [w,w,h]

theorem split (X Y Z : α → C.Obj)
    (e : ∀ a, Y a ⊗ˢ Z a ≅ˢ X a)
    (hy : p.eval Y = q.eval Y)
    (hz : p.eval Z = q.eval Z) :
    p.eval X = q.eval X := by
  let yz : α → (C.prod C).Obj := fun a => (Y a, Z a)
  apply (transport p q C.mul (X := yz) e).mp
  apply congrArg
  exact Prod.ext
    ((transport p q (C.fst C) (X := yz) (Y := Y) (fun _ => .refl _)).mpr hy)
    ((transport p q (C.snd C) (X := yz) (Y := Z) (fun _ => .refl _)).mpr hz)

theorem inactive (X : α → C.Obj) (h : ∀ a ∈ t.bag, Nonempty (X a ≅ˢ C.unit)) :
    p.eval X = q.eval X := by
  classical
  let x (a : α) : Spot C.unit (X a) :=
    if ha : a ∈ t.bag then .off (h a ha).some else .overflow
  apply base x
  rw [Multiset.map_congr rfl (g := fun _ => 0) (by
    intro a ha
    simp [x,ha,Spot.cost])]
  simp

theorem single (X : α → C.Obj) (a : α)
    (h : ∀ i, i ≠ a → Nonempty (X i ≅ˢ C.unit))
    (hn : t.bag.Nodup) : p.eval X = q.eval X := by
  classical
  let x (i : α) : Spot (X a) (X i) :=
    if hi : i = a then .on (by subst i; exact .refl _)
    else .off (h i hi).some
  apply base x
  let s : Finset α := ⟨t.bag, hn⟩
  change ∑ i ∈ s, (x i).cost ≤ 1
  have hx (i : α) : (x i).cost = if i = a then 1 else 0 := by
    by_cases hi : i = a <;> simp [x,hi,Spot.cost]
  simp only [hx, Finset.sum_ite_eq']
  split <;> simp

theorem all (X : α → C.Obj) (hn : t.bag.Nodup) :
    p.eval X = q.eval X := by
  classical
  suffices ∀ (s : Finset α) (X : α → C.Obj),
      (∀ i ∈ t.bag, i ∉ s → Nonempty (X i ≅ˢ C.unit)) → p.eval X = q.eval X from
    this ⟨t.bag, hn⟩ X (fun _ hb hs => (hs hb).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro X h
    exact inactive p q X (fun i hb => h i hb (Finset.notMem_empty i))
  | @insert a s _ ih =>
    intro X h
    let Y i := if i = a then X i else C.unit
    let Z i := if i = a then C.unit else X i
    apply split p q X Y Z
    · intro i
      dsimp only [Y,Z]
      split
      · exact unitRight _
      · exact unitLeft _
    · exact single p q Y a (fun i hi => by
        rw [show Y i = C.unit from ite_eq_right hi]
        exact ⟨.refl _⟩) hn
    · apply ih
      intro i hb hs
      dsimp only [Z]
      split
      · exact ⟨.refl _⟩
      · rename_i hi
        exact h i hb (by simp [hi,hs])

end Coherence

/-- Symmetric monoidal coherence: parallel paths through forms with
no duplicate wires give the same structural isomorphism. -/
theorem Path.eval_unique (X : α → C.Obj) (hn : t.bag.Nodup) :
    p.eval X = q.eval X :=
  Coherence.all p q X hn

end OAI.NumberTheory.BSD.Cat.Form
