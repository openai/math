module

public import OAI.NumberTheory.Langlands.SGPi0
public import OAI.NumberTheory.Langlands.UFrame.Germ

/-!
# Germs of symmetric monoidal groupoids

Arrows are represented by sequences of *optional* gates since an arrow may
only exist on an ultrafilter-large set of indices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack

open Filter SG

variable {I : Type} (U : UFrame I) {G : I → SG.{0,0}}

@[instance_reducible] def BoxObj (G : I → SG.{0,0}) := ∀ i, G i

namespace BoxObj

@[instance_reducible] def unit (G : I → SG.{0,0}) : BoxObj G := fun i => (G i).one

@[instance_reducible]
def mul (X Y : BoxObj G) : BoxObj G := fun i => X i ⋄₉ Y i

end BoxObj

abbrev Events (X Y : BoxObj G) := ∀ i, Option (GA (X i) (Y i))

def Ticket (X Y : BoxObj G) :=
  { g : U.Germ (fun i => Option (GA (X i) (Y i))) //
    U.Pred (fun _ a => a.isSome = true) g }

namespace Ticket

variable {U} {X Y Z W : BoxObj G}

/-- Canonical representative. -/
def run (g : Ticket U X Y) : Events X Y := g.val.rep

/-- Representative. -/
def Reps (g : Ticket U X Y) (f : Events X Y) : Prop := g.val = U.cls f

theorem canonical (g : Ticket U X Y) : g.Reps g.run := g.val.eq_cls_rep

theorem reps_iff {g : Ticket U X Y} {f : Events X Y} :
    g.Reps f ↔ ∀ᶠ i in U.f, g.run i = f i := by
  change g.val = _ ↔ _
  rw [← U.cls_eq, ← g.canonical]

theorem Reps.live {g : Ticket U X Y} {f} (h : g.Reps f) :
    ∀ᶠ i in U.f, ∃ a, f i = some a := by

  have hv := g.property
  rw [h, U.pred_cls] at hv
  exact hv.mono fun _ => Option.isSome_iff_exists.mp

theorem same {g g' : Ticket U X Y} {f f'} (h : g.Reps f) (h' : g'.Reps f')
    (z : ∀ᶠ i in U.f, f i = f' i) : g = g' :=
  Subtype.ext (h.trans ((U.cls_eq.mpr z).trans h'.symm))

theorem ext {g g' : Ticket U X Y}
    (h : ∀ᶠ i in U.f, g.run i = g'.run i) : g = g' := same g.canonical g'.canonical h

/-- Make an optional-gate array into a ticket. -/
def lift (f : Events X Y) (h : ∀ᶠ i in U.f, ∃ a, f i = some a) : Ticket U X Y :=
  ⟨U.cls f, by rw [U.pred_cls]; exact h.mono fun _ => Option.isSome_iff_exists.mpr⟩

theorem atLift (f : Events X Y) (h : ∀ᶠ i in U.f, ∃ a, f i = some a) :
    (lift f h).Reps f := rfl

def total (U : UFrame I) (f : ∀ i, GA (X i) (Y i)) : Ticket U X Y :=
  lift (fun i => some (f i)) (Eventually.of_forall fun _ => ⟨_, rfl⟩)

theorem all (f : ∀ i, GA (X i) (Y i)) :
    (total U f).Reps (fun i => some (f i)) := rfl


def seq (x : Ticket U X Y) (y : Ticket U Y Z) : Ticket U X Z :=
  lift (fun i => do return (← x.run i) ≫₉ (← y.run i)) (by
    filter_upwards [x.canonical.live, y.canonical.live] with i ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a ≫₉ b, by rw [ha, hb]; rfl⟩)

def inv (x : Ticket U X Y) : Ticket U Y X :=
  lift (fun i => do return (← x.run i).inv) (by
    filter_upwards [x.canonical.live] with i ⟨a, ha⟩
    exact ⟨a.inv, by rw [ha]; rfl⟩)

def tensor (x : Ticket U X Y) (y : Ticket U W Z) : Ticket U (X.mul W) (Y.mul Z) :=
  lift (fun i => do return (← x.run i) ⊗₉ (← y.run i)) (by
    filter_upwards [x.canonical.live, y.canonical.live] with i ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a ⊗₉ b, by rw [ha, hb]; rfl⟩)

theorem Reps.seq {x : Ticket U X Y} {y : Ticket U Y Z}
    {f g} (h : x.Reps f) (k : y.Reps g) :
    (x.seq y).Reps (fun i => do return (← f i) ≫₉ (← g i)) := by
  unfold Ticket.seq lift
  apply U.cls_eq.mpr
  filter_upwards [reps_iff.mp h, reps_iff.mp k] with i a b
  rw [a, b]

theorem Reps.inv {x : Ticket U X Y} {f} (h : x.Reps f) :
    (x.inv).Reps (fun i => do return (← f i).inv) := by

  unfold Ticket.inv lift
  apply U.cls_eq.mpr
  filter_upwards [reps_iff.mp h] with i a
  rw [a]

theorem Reps.tensor {x : Ticket U X Y} {y : Ticket U W Z}
    {f g} (h : x.Reps f) (k : y.Reps g) :
    (x.tensor y).Reps (fun i => do return (← f i) ⊗₉ (← g i)) := by
  unfold Ticket.tensor lift
  apply U.cls_eq.mpr
  filter_upwards [reps_iff.mp h, reps_iff.mp k] with i a b
  rw [a, b]

end Ticket

open Ticket

local macro "gate" : tactic => `(tactic|
  (repeat' with_reducible_and_instances first
    | apply Reps.seq
    | apply Reps.tensor
    | apply Reps.inv
    | exact Ticket.all _
    | exact canonical _))

local macro "replica" : tactic => `(tactic|
  (apply same; gate; gate))

/-- Germ arrows, unquotiented objects. -/
@[instance_reducible] def sg (G : I → SG.{0,0}) : SG.{0,0} where
  Carrier := BoxObj G
  Hom := Ticket U
  id X := total U (fun i => .id (X i))
  seq := seq
  inv := inv
  unit := BoxObj.unit G
  mul := BoxObj.mul
  tensor := tensor
  assoc X Y Z := total U (fun i => .assoc (X i) (Y i) (Z i))
  braid X Y := total U (fun i => .braid (X i) (Y i))
  lUnit X := total U (fun i => .lUnit (X i))
  rUnit X := total U (fun i => .rUnit (X i))


  id_seq a := by
    replica
    filter_upwards [a.canonical.live] with i
      ⟨a', ha⟩
    rw [ha]
    exact congrArg some (GA.id_seq a')
  seq_id a := by
    replica
    filter_upwards [a.canonical.live] with i
      ⟨a', ha⟩
    rw [ha]
    exact congrArg some (GA.seq_id a')
  seq_assoc a b c := by
    replica
    filter_upwards [a.canonical.live, b.canonical.live, c.canonical.live] with i
      ⟨a', ha⟩ ⟨b', hb⟩ ⟨c', hc⟩
    rw [ha, hb, hc]
    exact congrArg some (GA.seq_assoc a' b' c')
  seq_inv a := by
    replica
    filter_upwards [a.canonical.live] with i
      ⟨a', ha⟩
    rw [ha]
    exact congrArg some (GA.seq_inv a')
  inv_seq a := by
    replica
    filter_upwards [a.canonical.live] with i
      ⟨a', ha⟩
    rw [ha]
    exact congrArg some (GA.inv_seq a')
  tensor_id X Y := by
    replica
    filter_upwards with i
    exact congrArg some (GA.tensor_id (X i) (Y i))
  tensor_seq a b c d := by
    replica
    filter_upwards [a.canonical.live, b.canonical.live, c.canonical.live, d.canonical.live] with i
      ⟨a', ha⟩ ⟨b', hb⟩ ⟨c', hc⟩ ⟨d', hd⟩
    rw [ha, hb, hc, hd]
    exact congrArg some (GA.tensor_seq a' b' c' d')
  assoc_nat a b c := by
    replica
    filter_upwards [a.canonical.live, b.canonical.live, c.canonical.live] with i
      ⟨a', ha⟩ ⟨b', hb⟩ ⟨c', hc⟩
    rw [ha, hb, hc]
    exact congrArg some (GA.assoc_nat a' b' c')
  braid_nat a b := by
    replica
    filter_upwards [a.canonical.live, b.canonical.live] with i
      ⟨a', ha⟩ ⟨b', hb⟩
    rw [ha, hb]
    exact congrArg some (GA.braid_nat a' b')
  lUnit_nat a := by
    replica
    filter_upwards [a.canonical.live] with i
      ⟨a', ha⟩
    rw [ha]
    exact congrArg some (GA.lUnit_nat a')
  rUnit_nat a := by
    replica
    filter_upwards [a.canonical.live] with i
      ⟨a', ha⟩
    rw [ha]
    exact congrArg some (GA.rUnit_nat a')
  pentagon W X Y Z := by
    replica
    filter_upwards with i
    exact congrArg some (GA.pentagon (W i) (X i) (Y i) (Z i))
  symmetry X Y := by
    replica
    filter_upwards with i
    exact congrArg some (GA.symmetry (X i) (Y i))
  hexagon X Y Z := by
    replica
    filter_upwards with i
    exact congrArg some (GA.hexagon (X i) (Y i) (Z i))
  triangle X Y := by
    replica
    filter_upwards with i
    exact congrArg some (GA.triangle (X i) (Y i))


variable {U} {X Y Z W : sg U G}

/-- Canonical observation at index `i`. -/
def Shows (i : I) (f : GA X Y) (a : GA (X i) (Y i)) : Prop :=
  run f i = some a

lemma show_some (f : GA X Y) : ∀ᶠ i in U.f, ∃ a, Shows i f a := (canonical f).live

lemma unique {f f' : GA X Y}
    (h : ∀ᶠ i in U.f, ∃ a, Shows i f a ∧ Shows i f' a) : f = f' :=
  Ticket.ext (h.mono (by rintro _ ⟨a, h, h'⟩; exact h.trans h'.symm))

lemma showseq (f : GA X Y) (g : GA Y Z) :
    ∀ᶠ i in U.f, ∀ a b, Shows i f a → Shows i g b → Shows i (f ≫₉ g) (a ≫₉ b) := by
  filter_upwards [reps_iff.mp ((canonical f).seq (canonical g))] with i h a b hf hg
  exact h.trans (by rw [hf, hg]; rfl)

lemma showinv (f : GA X Y) :
    ∀ᶠ i in U.f, ∀ a, Shows i f a → Shows i f.inv a.inv := by
  filter_upwards [reps_iff.mp ((canonical f).inv)] with i h a hf
  exact h.trans (by rw [hf]; rfl)

lemma showtensor (f : GA X Y) (g : GA W Z) :
    ∀ᶠ i in U.f, ∀ a b, Shows i f a → Shows i g b → Shows i (f ⊗₉ g) (a ⊗₉ b) := by
  filter_upwards [reps_iff.mp ((canonical f).tensor (canonical g))] with i h a b hf hg
  exact h.trans (by rw [hf, hg]; rfl)

variable (X Y Z)

lemma showid :
    ∀ᶠ i in U.f, Shows i (GA.id X) (GA.id (X i)) :=
  reps_iff.mp (Ticket.all _)

lemma showassoc :
    ∀ᶠ i in U.f, Shows i (GA.assoc X Y Z) (GA.assoc (X i) (Y i) (Z i)) :=
  reps_iff.mp (Ticket.all _)

lemma showbraid :
    ∀ᶠ i in U.f, Shows i (GA.braid X Y) (GA.braid (X i) (Y i)) :=
  reps_iff.mp (Ticket.all _)

lemma showlUnit :
    ∀ᶠ i in U.f, Shows i (GA.lUnit X) (GA.lUnit (X i)) :=
  reps_iff.mp (Ticket.all _)

lemma showrUnit :
    ∀ᶠ i in U.f, Shows i (GA.rUnit X) (GA.rUnit (X i)) :=
  reps_iff.mp (Ticket.all _)

variable {X Y}

open Classical in
/-- Partial arrow. -/
def pick {P : I → Prop} (h : ∀ᶠ i in U.f, P i) (f : ∀ i, P i → GA (X i) (Y i)) :
    GA X Y :=
  Ticket.lift (U := U) (fun i => if p : P i then some (f i p) else none)
    (h.mono (by intro i hi; exact ⟨_, dite_eq_left hi⟩))

lemma picked {P : I → Prop} (h : ∀ᶠ i in U.f, P i) (f : ∀ i, P i → GA (X i) (Y i)) :
    ∀ᶠ i in U.f, ∀ hi, Shows i (pick h f) (f i hi) := by
  classical
  have e : Ticket.Reps (pick h f) (fun i => if p : P i then some (f i p) else none) := rfl
  filter_upwards [reps_iff.mp e] with i h' hi
  exact h'.trans (dite_eq_left hi)

theorem cl_iff : cl X = cl Y ↔ ∀ᶠ i in U.f, cl (X i) = cl (Y i) := by
  refine ⟨fun h => ?_, fun h => (pick h (fun _ => GA.link)).cl_eq⟩
  filter_upwards [show_some (.link h)] with i ⟨a, _⟩
  exact a.cl_eq

instance [∀ i, IsCancelMul (G i).Pi0] : IsCancelMul (sg U G).Pi0 :=
  @CommMagma.IsLeftCancelMul.toIsCancelMul _ _ ⟨by
    intro s t r
    induction s using Pi0.induction with | _ X =>
    induction t using Pi0.induction with | _ Y =>
    induction r using Pi0.induction with | _ Z =>
    dsimp only
    rw [← cl_prod, ← cl_prod, cl_iff, cl_iff]
    exact fun h => h.mono fun i => mul_left_cancel (a := cl (X i)) (b := cl (Y i)) (c := cl (Z i))⟩

instance [∀ i, Subsingleton (GA (G i).one (G i).one)] :
    Subsingleton (GA (sg U G).one (sg U G).one) := ⟨fun f g => unique (by
  filter_upwards [show_some f, show_some g] with i ⟨a, ha⟩ ⟨b, hb⟩
  obtain rfl : a = b := Subsingleton.elim (α := GA (G i).one (G i).one) a b
  exact ⟨a, ha, hb⟩)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack

