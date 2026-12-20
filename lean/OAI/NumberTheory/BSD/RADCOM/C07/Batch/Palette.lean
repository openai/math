module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Blend
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Formula

/-!
# Finite positive lattice with pencil probes

Starting from a cut representation of a positive alphabet on a pencil
module, adjoin all plus events of a family of commuting matrix gears,
on a slightly smaller domain.
* Flat cuts for expressions
* Boolean implication law (order-reversing)
* Half-length rule, iterated

Specialization is treated separately.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Arr Pen

variable {T : Tower} {C : Sheet}
variable {α ι : Type*}

/-- Family of probes suitable for simultaneous firing. -/
structure Turns (F : Pen T C) (J : Finset ι) (p : ι → Turn T C) : Prop where
  valid : ∀ j ∈ J, (p j).Valid F
  comm {i j} : i ∈ J → j ∈ J → i ≠ j → ∀ u ∈ F.dom, ((p i).g u).Comm ((p j).g u)

/-- Amount to pay (in width space) to fire all probes. -/
def fee (J : Finset ι) (p : ι → Turn T C) : HMat ℕ :=
  ∑ i ∈ J, (p i).d

abbrev paid (F : Pen T C) (J : Finset ι) (p : ι → Turn T C) : Set (HMat ℕ) :=
  pay F.dom (fee J p)

namespace Turns

variable {F : Pen T C} {J : Finset ι} {p : ι → Turn T C}

theorem sub (h : Turns F J p) {I} (hi : I ⊆ J) : Turns F I p where
  valid _ hj := h.valid _ (hi hj)
  comm hx hy := h.comm (hi hx) (hi hy)

theorem fee_nonneg (h : Turns F J p) : 0 ≤ fee J p :=
  Finset.sum_nonneg fun i hi => (h.valid i hi).step.nonneg

theorem fee_width (h : Turns F J p) : (fee J p).Width F.supp :=
  HMat.Width.sum fun i hi => (h.valid i hi).width

theorem subset (h : Turns F J p) (hf : F.Ex) : paid F J p ⊆ F.dom :=
  pay_sub hf.toDomain h.fee_width h.fee_nonneg

theorem ex (h : Turns F J p) (hf : F.Ex) : (F.over (paid F J p)).Ex :=
  hf.over (h.subset hf) (pay_domain hf.toDomain h.fee_width)

theorem push {D : Sheet} (η : C.Map D) [η.Total] (h : Turns F J p) :
    Turns (F.push η) J (fun i => (p i).push η) where
  valid i hi := (h.valid i hi).push η
  comm hi hj ne u hu :=
    (h.comm hi hj ne u hu).push η ((h.valid _ hi).gear hu) ((h.valid _ hj).gear hu)

end Turns

variable {F : Pen T C} {J : Finset ι} {p : ι → Turn T C}
variable {i : ι}

@[simp] theorem fee_empty (p : ι → Turn T C) : fee ∅ p = 0 := by simp [fee]

theorem fee_insert [DecidableEq ι] (hi : i ∉ J) :
    fee (insert i J) p = (p i).d + fee J p := Finset.sum_insert hi

theorem paid_insert [DecidableEq ι] (hi : i ∉ J) :
    paid F (insert i J) p = pay (paid F J p) (p i).d := by rw [paid, fee_insert hi, ← pay_pay]

/-- Join (AND) to X all paid plus kernels. -/
def plusAll (F : Pen T C) (J : Finset ι) (p : ι → Turn T C) (X : HMat ℕ → C.Cut)
    (u : HMat ℕ) : C.Cut :=
  J.sup (fun i => (p i).plus F u) ⊔ X u

variable {X : HMat ℕ → C.Cut}

@[simp] theorem plusAll_empty (F : Pen T C) (p : ι → Turn T C) (X) :
    plusAll F ∅ p X = X := by funext; simp [plusAll]

theorem plusAll_insert [DecidableEq ι] :
    plusAll F (insert i J) p X = (p i).plus F ⊔ plusAll F J p X := by
  funext; simp [plusAll, sup_assoc]

namespace Turns

theorem stable_plusAll [DecidableEq ι] (h : Turns F (insert i J) p) (hf : F.Ex)
    (hi : i ∉ J) (hx : (p i).Stable F X) :
    (p i).Stable F (plusAll F J p X) := by
  intro u hu
  refine Gear.Stable.sup ?_ (hx hu)
  refine Finset.sup_induction .bot (fun _ h _ => Gear.Stable.sup h) ?_
  intro j hj
  have a : j ∈ insert i J := Finset.mem_insert_of_mem hj
  have b := Finset.mem_insert_self i J
  exact (h.valid _ a).stable_plus hf (h.valid _ b)
    (h.comm a b (fun e => hi (e ▸ hj))) hu

theorem flat_plusAll (h : Turns F J p) (hf : F.Ex)
    (hx : F.FlatCut X) (hs : ∀ j ∈ J, (p j).Stable F X) :
    (F.over (paid F J p)).FlatCut (plusAll F J p X) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa [paid]
  | @insert i J hi ih =>
    have old := h.sub (Finset.subset_insert ..)
    have ai := Finset.mem_insert_self i J
    have k := (h.valid i ai).over (old.subset hf)
    have x := ih old (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have s := h.stable_plusAll hf hi (hs i ai)
    rw [paid_insert hi, plusAll_insert]
    exact k.plus_flat (old.ex hf) ⟨x, fun _ hu => s (old.subset hf hu)⟩

open OAI.NumberTheory.HeckeWeil.AR in
theorem half [C.Length] (h : Turns F J p) (hf : F.Ex)
    (hx : F.FlatCut X) (hs : ∀ j ∈ J, (p j).Stable F X)
    {u} (hu : u ∈ paid F J p) :
    (F.obj u).rk - len (plusAll F J p X u) =
      ((F.obj (u+fee J p)).rk - len (X (u+fee J p))) / 2^J.card := by
  classical
  induction J using Finset.induction_on generalizing u with
  | empty => simp
  | @insert i J hi ih =>
    have old := h.sub (Finset.subset_insert ..)
    have ai := Finset.mem_insert_self i J
    have k := (h.valid i ai).over (old.subset hf)
    have s0 := h.stable_plusAll hf hi (hs i ai)
    have s j (hj : j ∈ J) := hs j (Finset.mem_insert_of_mem hj)
    have x := old.flat_plusAll hf hx s
    rw [paid_insert hi] at hu
    rw [plusAll_insert, Pi.sup_apply]
    calc
      _ = ((F.obj (u+(p i).d)).rk - len (plusAll F J p X (u+(p i).d))) / 2 :=
        k.plus_half (old.ex hf) x (fun _ hv => s0 (old.subset hf hv)) hu
      _ = _ := by
        rw [ih old s (k.add (old.ex hf) (k.undo (old.ex hf) hu)),
          fee_insert hi, add_assoc, Finset.card_insert_of_notMem hi, pow_succ, div_div]

end Turns

/-- A kernel assignment for an alphabet, on a pencil. -/
structure Palette (C : Sheet) (α : Type*) where
  atVar : α → HMat ℕ → C.Cut

namespace Palette

variable (P : Palette C α) (F : Pen T C)

/-- The primal kernel of a positive expression. -/
def read (e : PosExpr α) : HMat ℕ → C.Cut :=
  e.kern F.full ⊥ P.atVar

@[simp] theorem read_var (a) : P.read F (.var a) = P.atVar a := rfl
@[simp] theorem read_top : P.read F .top = ⊥ := rfl
@[simp] theorem read_bot : P.read F .bot = F.full := rfl
@[simp] theorem read_inf (e f) : P.read F (.inf e f) = P.read F e ⊔ P.read F f := rfl
@[simp] theorem read_sup (e f) : P.read F (.sup e f) = P.read F e ⊓ P.read F f := rfl

theorem read_apply (e : PosExpr α) (u) :
    P.read F e u = e.kern (F.full u) ⊥ (fun a => P.atVar a u) := by
  induction e <;> simp [*]

@[simp] theorem read_over (D) : P.read (F.over D) = P.read F := rfl

structure Laws : Prop where
  flat (e) : F.FlatCut (P.read F e)
  imp {e f : PosExpr α} : e.Implies f → ∀ u ∈ F.dom, P.read F f u ≤ P.read F e u

def Ready (J : Finset ι) (p : ι → Turn T C) : Prop :=
  ∀ i ∈ J, ∀ a, (p i).Stable F (P.atVar a)

open Classical in
/-- Add the plus events. Unused positions default to truth. -/
def fire (J : Finset ι) (p : ι → Turn T C) : Palette C (α ⊕ ι) where
  atVar
  | .inl a => P.atVar a
  | .inr j => if j ∈ J then (p j).plus F else ⊥

theorem fire_inl (J : Finset ι) (p : ι → Turn T C) (a) :
    (P.fire F J p).atVar (.inl a) = P.atVar a := rfl

theorem fire_inr (hi : i ∈ J) :
    (P.fire F J p).atVar (.inr i) = (p i).plus F := ite_eq_left hi

theorem fire_off (hi : i ∉ J) :
    (P.fire F J p).atVar (.inr i) = ⊥ := ite_eq_right hi

@[simp] def unset : α ⊕ ι → PosExpr α
  | .inl a => .var a
  | .inr _ => .top

@[simp] def setProbe [DecidableEq ι] (i : ι) (c : PosExpr (α ⊕ ι)) :
    α ⊕ ι → PosExpr (α ⊕ ι)
  | .inl a => .var (.inl a)
  | .inr j => if j = i then c else .var (.inr j)

theorem read_empty (p : ι → Turn T C) (e) :
    (P.fire F ∅ p).read F e = P.read F (e.bind unset) := by
  unfold read
  rw [PosExpr.kern_bind]
  congr
  funext a
  cases a
  · rfl
  · rw [fire_off _ _ (Finset.notMem_empty _)]
    rfl

variable {F P}

theorem imp_bind {β : Type*} {e f : PosExpr α} (k : e.Implies f) (s : α → PosExpr β) :
    (e.bind s).Implies (f.bind s) := by
  intro q
  rw [PosExpr.interpret_bind, PosExpr.interpret_bind]
  exact k _

theorem Laws.fire_empty (k : P.Laws F) (p : ι → Turn T C) :
    (P.fire F ∅ p).Laws F where
  flat _ := by rw [read_empty]; exact k.flat _
  imp h := by rw [read_empty, read_empty]; exact k.imp (imp_bind h _)

theorem stable_read {q : Turn T C} (k : q.Valid F)
    (h : ∀ a, q.Stable F (P.atVar a)) (e) : q.Stable F (P.read F e) := by
  intro u hu
  induction e with
  | var a => exact h a hu
  | top => exact .bot
  | bot => exact k.full hu
  | inf _ _ a b => exact a.sup b
  | sup _ _ a b => exact a.inf b

theorem Ready.sub {K} (h : P.Ready F J p) (hs : K ⊆ J) : P.Ready F K p :=
  fun _ hi => h _ (hs hi)

section Step

variable [DecidableEq ι]

structure Step (P : Palette C α) (F : Pen T C)
    (J : Finset ι) (p : ι → Turn T C) (i : ι) : Prop where
  ex : F.Ex
  turns : Turns F (insert i J) p
  ready : P.Ready F (insert i J) p
  fresh : i ∉ J
  old : (P.fire F J p).Laws (F.over (paid F J p))

namespace Step
variable (k : P.Step F J p i)
include k

local notation "F₀" => F.over (paid F J p)
local notation "Q" => P.fire F J p
local notation "R" => P.fire F (insert i J) p

theorem oldTurns : Turns F J p := k.turns.sub (Finset.subset_insert ..)
theorem overEx : (F₀).Ex := k.oldTurns.ex k.ex

theorem valid : (p i).Valid (F₀) :=
  (k.turns.valid _ (Finset.mem_insert_self ..)).over (k.oldTurns.subset k.ex)

theorem safe (e) : (p i).Safe (F₀) ((Q).read F e) where
  flat := k.old.flat e
  stable := by
    have a := Finset.mem_insert_self i J
    change (p i).Stable (F₀) ((Q).read (F₀) e)
    refine stable_read k.valid ?_ e
    rintro (c | j)
    · exact fun _ hu => k.ready i a c (k.oldTurns.subset k.ex hu)
    · by_cases hj : j ∈ J
      · rw [fire_inr _ _ hj]
        exact fun _ hu =>
          (k.oldTurns.valid j hj).stable_plus k.ex (k.turns.valid i a)
            (k.turns.comm (Finset.mem_insert_of_mem hj) a (fun e => k.fresh (e ▸ hj)))
            (k.oldTurns.subset k.ex hu)
      · rw [fire_off _ _ hj]; exact fun _ _ => .bot

omit k in
private theorem old_probe (j) (hne : j ≠ i) :
    (R).atVar (.inr j) = (Q).atVar (.inr j) := by
  unfold fire
  simp [hne]

theorem blend (e : PosExpr (α ⊕ ι)) :
    (p i).Blend (F₀)
      ((Q).read F (e.bind (setProbe i .bot)))
      ((Q).read F (e.bind (setProbe i .top))) ((R).read F e) := by
  induction e with
  | var a =>
    cases a with
    | inl c =>
      simp only [PosExpr.bind, setProbe, read_var, fire_inl]
      simpa [fire_inl] using k.valid.fixed k.overEx (k.safe (.var (.inl c)))
    | inr j =>
      by_cases h : j = i
      · subst j
        simp only [PosExpr.bind, setProbe, ↓reduceIte, read_bot, read_top, read_var]
        rw [fire_inr _ _ (Finset.mem_insert_self ..)]
        exact k.valid.activated k.overEx
      · simp only [PosExpr.bind, setProbe, h, ↓reduceIte, read_var]
        rw [old_probe j h]
        exact k.valid.fixed k.overEx (k.safe (.var (.inr j)))
  | bot => exact k.valid.fixed k.overEx (k.safe .bot)
  | top => exact k.valid.fixed k.overEx (k.safe .top)
  | sup _ _ a b =>
    simp only [read_sup, PosExpr.bind]
    exact a.inf b
  | inf _ _ a b =>
    simp only [read_inf, PosExpr.bind]
    exact a.sup b

theorem laws : (R).Laws (F.over (paid F (insert i J) p)) where
  flat e := by
    rw [paid_insert k.fresh, read_over]
    exact k.valid.flat k.overEx (k.safe _) (k.safe _) (k.blend e)
  imp {e f} h u hu := by
    rw [paid_insert k.fresh] at hu
    rw [read_over]
    exact k.valid.mono k.overEx (k.safe _) (k.safe _) (k.blend f) (k.blend e)
      (k.old.imp (imp_bind h _)) (k.old.imp (imp_bind h _)) hu

end Step
end Step

/-- Simultaneous firing. -/
theorem Laws.fire (k : P.Laws F) (hf : F.Ex) (ht : Turns F J p)
    (hr : P.Ready F J p) :
    (P.fire F J p).Laws (F.over (paid F J p)) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa [paid] using k.fire_empty p
  | @insert i J hi ih =>
    exact Step.laws ⟨hf, ht, hr, hi,
      ih (ht.sub (Finset.subset_insert ..)) (hr.sub (Finset.subset_insert ..))⟩

end Palette
end OAI.NumberTheory.BSD.RADCOM.Trials
