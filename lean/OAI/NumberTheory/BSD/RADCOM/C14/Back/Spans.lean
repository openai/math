module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
public import OAI.NumberTheory.BSD.RADCOM.Rank.FMeet
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# A calculus of spanning

E.g. `Spans X (fun P => ∀ i j, H i j → P (gen i j))` to mean
that the join of the indicated generators equals X.
A join is characterized by the closed ideals containing it (in turn
determined by principal ideals). Working with such predicates lets us
quickly substitute maps of generators into a spanning argument.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Filter

variable {C : Sheet} [C.Length]

structure IdealTest (P : C.Cut → Prop) : Prop where
  bot : P ⊥
  lower {X Y} : X ≤ Y → P Y → P X
  sup {X Y} : P X → P Y → P (X ⊔ Y)
  closed : IsClosed {X | P X}

/-- A specification of the generators of a cut. -/
structure Spans (X : C.Cut) (all : (C.Cut → Prop) → Prop) : Prop where
  test {P : C.Cut → Prop} : IdealTest P → (P X ↔ all P)

namespace Spans
variable {X : C.Cut} {all : (C.Cut → Prop) → Prop}

section
variable [C.Complete]

theorem le_iff (h : Spans X all) {Y : C.Cut} : X ≤ Y ↔ all (· ≤ Y) :=
  h.test (P := (· ≤ Y)) ⟨bot_le, le_trans, sup_le, isClosed_Iic⟩

theorem le (h : Spans X all) {Y : C.Cut} : all (· ≤ Y) → X ≤ Y :=
  h.le_iff.mpr

theorem gens (h : Spans X all) : all (· ≤ X) :=
  h.le_iff.mp le_rfl

theorem of_lub {s : Set C.Cut} (h : IsLUB s X) :
    Spans X (fun P => ∀ x ∈ s, P x) := by
  constructor
  intro P p
  refine ⟨fun hX x hx => p.lower (h.1 hx) hX, fun g => ?_⟩
  let t := {x | x ≤ X ∧ P x}
  have ht : IsLUB t X :=
    ⟨fun _ hx => hx.1, fun _ b => h.2 fun x hx => b ⟨h.1 hx, g x hx⟩⟩
  have : Nonempty t := ⟨⟨⊥,bot_le,p.bot⟩⟩
  have : IsDirectedOrder t :=
    DirectedOn.isDirectedOrder fun x hx y hy =>
      ⟨_, ⟨sup_le hx.1 hy.1,p.sup hx.2 hy.2⟩, le_sup_left, le_sup_right⟩
  exact p.closed.mem_of_tendsto (SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ ht)
    (.of_forall fun x => x.property.2)

theorem sSup {s : Set C.Cut} (h : BddAbove s) :
    Spans (sSup s) (fun P => ∀ x ∈ s, P x) :=
  of_lub (Cut.isLUB_sSup_bdd h)
end

theorem iff (h : Spans X all) {all' : (C.Cut → Prop) → Prop}
    (eq : ∀ P, IdealTest P → (all P ↔ all' P)) : Spans X all' :=
  ⟨fun p => (h.test p).trans (eq _ p)⟩

theorem fin {ι : Type*} (s : Finset ι) (Y : ι → C.Cut) :
    Spans (s.sup Y) (fun P => ∀ i ∈ s, P (Y i)) := by
  classical
  constructor
  intro P p
  refine ⟨fun h i hi => p.lower (Finset.le_sup hi) h, ?_⟩
  induction s using Finset.induction_on with
  | empty => intro; rw [Finset.sup_empty]; exact p.bot
  | @insert i s _ ih =>
    intro h
    rw [Finset.sup_insert]
    exact p.sup (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem lift (h : Spans X all) (f : C.Cut → C.Cut) (bot : f ⊥ = ⊥)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (c : Continuous f) :
    Spans (f X) (fun P => all (fun x => P (f x))) where
  test {P} p := h.test (P := fun x => P (f x)) {
    bot := by rw [bot]; exact p.bot
    lower := fun e => p.lower (sup_eq_right.mp (by rw [← sup, sup_eq_right.mpr e]))
    sup := fun hx hy => by rw [sup]; exact p.sup hx hy
    closed := p.closed.preimage c
  }

theorem map (h : Spans X all) (f : C.Arr) :
    Spans (f.map X) (fun P => all (fun x => P (f.map x))) :=
  h.lift _ f.map_bot f.map_sup f.continuous_map

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

theorem mul (h : Spans X all) (Y : C.Cut) :
    Spans (X * Y) (fun P => all (fun x => P (x * Y))) :=
  h.lift (· * Y) (Cut.bot_mul_cut _) (fun _ _ => Cut.sup_mul_cut ..)
    (continuous_id.mul continuous_const)

theorem mulLeft (h : Spans X all) (Y : C.Cut) :
    Spans (Y * X) (fun P => all (fun x => P (Y * x))) :=
  h.lift (Y * ·) (Cut.mul_bot_cut _) (fun _ _ => Cut.mul_sup_cut ..)
    (continuous_const.mul continuous_id)

end Spans

section
open Sheet.Ob
variable [BackAPI] {ι : Type*}

omit [C.Length] in
lemma perp_fmeet (A : C.Ob) (s : Finset ι) (f : ι → C.Cut) :
    A.perp (fmeet A.full s f) = s.sup (fun i => A.perp (f i)) := by
  apply eq_of_forall_ge_iff
  intro Y
  simp only [perp_le_iff, le_fmeet_iff, orth_le, true_and, Finset.sup_le_iff]

omit [C.Length] in
lemma perp_fjoin (A : C.Ob) (U : C.Cut) (s : Finset ι) (f : ι → C.Cut) :
    A.perp (fjoin U s f) = fmeet (A.perp U) s (fun i => A.perp (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => rw [fjoin_insert, fmeet_insert, perp_sup, ih]

lemma perp_infimum [C.Complete] (A : C.Ob) (s : Set ι) (f : ι → C.Cut) :
    Spans (A.perp (sInf (insert A.full (f '' s)))) (fun P => ∀ i ∈ s, P (A.perp (f i))) := by
  have h := isGLB_csInf (Set.insert_nonempty A.full (f '' s)) (OrderBot.bddBelow _)
  apply (Spans.of_lub (s := (fun i => A.perp (f i)) '' s) ?_).iff
  · intro P _
    simp
  constructor
  · rintro _ ⟨i,hi,rfl⟩
    exact perp_anti _ (h.1 (Set.mem_insert_of_mem _ ⟨i,hi,rfl⟩))
  · intro Y hy
    refine perp_le_iff.mpr (h.2 ?_)
    rintro _ (rfl | ⟨i,hi,rfl⟩)
    · exact orth_le ..
    · exact perp_le_iff.mp (hy ⟨i,hi,rfl⟩)
end

end OAI.NumberTheory.BSD.RADCOM.C14
