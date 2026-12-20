module

public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

universe u

inductive PosExpr (α : Type u) : Type u
| var (a : α)
| top
| bot
| sup (e f : PosExpr α)
| inf (e f : PosExpr α)

namespace PosExpr

variable {α β γ : Type*}

/-- The set of variable names actually used. -/
@[simp] def vars : PosExpr α → Set α
| var a => {a}
| top | bot => ∅
| sup e f | inf e f => e.vars ∪ f.vars

lemma finite_vars (e : PosExpr α) : e.vars.Finite := by
  induction e with
  | var => exact Set.finite_singleton _
  | top | bot => exact Set.finite_empty
  | sup _ _ he hf | inf _ _ he hf => exact he.union hf

/-- Substitute for all variables. -/
@[simp] def bind (f : α → PosExpr β) : PosExpr α → PosExpr β
| var a => f a
| top => top
| bot => bot
| sup e g => sup (bind f e) (bind f g)
| inf e g => inf (bind f e) (bind f g)

/-- Relabel variables. -/
def map (f : α → β) : PosExpr α → PosExpr β :=
  bind fun a => var (f a)

@[simp] lemma map_var (f : α → β) (a : α) : (var a).map f = var (f a) := rfl

@[simp] lemma map_top (f : α → β) : map f top = top := rfl
@[simp] lemma map_bot (f : α → β) : map f bot = bot := rfl
@[simp] lemma map_sup (f : α → β) (e g : PosExpr α) :
    (sup e g).map f = sup (e.map f) (g.map f) := rfl
@[simp] lemma map_inf (f : α → β) (e g : PosExpr α) :
    (inf e g).map f = inf (e.map f) (g.map f) := rfl

lemma mem_vars_bind (f : α → PosExpr β) (e : PosExpr α) (b : β) :
    b ∈ (e.bind f).vars ↔ ∃ a ∈ e.vars, b ∈ (f a).vars := by
  induction e with
  | var => simp
  | top | bot => simp
  | sup _ _ he hg | inf _ _ he hg =>
    simp only [bind, vars, Set.mem_union, he, hg, or_and_right, exists_or]

@[simp] lemma vars_map (f : α → β) (e : PosExpr α) :
    (e.map f).vars = f '' e.vars := by
  ext
  simp [map, mem_vars_bind, eq_comm]

lemma bind_congr {f g : α → PosExpr β} (e : PosExpr α)
    (h : Set.EqOn f g e.vars) : e.bind f = e.bind g := by
  induction e with
  | var => exact h (Set.mem_singleton _)
  | top | bot => rfl
  | sup _ _ he hk | inf _ _ he hk =>
    rw [bind, bind, he (by intro a ha; exact h (.inl ha)), hk (by intro a ha; exact h (.inr ha))]

@[simp] lemma bind_id (e : PosExpr α) : e.bind var = e := by induction e <;> simp [*]

lemma bind_bind (f : α → PosExpr β) (g : β → PosExpr γ) (e : PosExpr α) :
    (e.bind f).bind g = e.bind (fun a => (f a).bind g) := by induction e <;> simp [*]

section Eval

variable {X : Type*} [Max X] [Min X]

/-- Interpret with explicit bounds (not necessarily absolute top and bottom). -/
@[simp] def eval (one zero : X) (p : α → X) : PosExpr α → X
| var a => p a
| top => one
| bot => zero
| sup e f => eval one zero p e ⊔ eval one zero p f
| inf e f => eval one zero p e ⊓ eval one zero p f

@[simp] lemma eval_bind (one zero : X) (p : β → X) (f : α → PosExpr β) (e : PosExpr α) :
    (e.bind f).eval one zero p = e.eval one zero (fun a => (f a).eval one zero p) := by
  induction e <;> simp [*]

@[simp] lemma eval_map (one zero : X) (p : β → X) (f : α → β) (e : PosExpr α) :
    (e.map f).eval one zero p = e.eval one zero (fun a => p (f a)) := by
  simp only [map, eval_bind, eval]

lemma eval_prop (R : X → Prop) (e : PosExpr α)
    {one zero : X} {p : α → X} (htop : R one) (hbot : R zero)
    (hsup : ∀ ⦃a b⦄, R a → R b → R (a ⊔ b))
    (hinf : ∀ ⦃a b⦄, R a → R b → R (a ⊓ b))
    (hp : ∀ a ∈ e.vars, R (p a)) :
    R (e.eval one zero p) := by
  induction e with
  | var => exact hp _ (Set.mem_singleton _)
  | top => exact htop
  | bot => exact hbot
  | sup _ _ he hf =>
    exact hsup (he fun a ha => hp a (.inl ha)) (hf fun a ha => hp a (.inr ha))
  | inf _ _ he hf =>
    exact hinf (he fun a ha => hp a (.inl ha)) (hf fun a ha => hp a (.inr ha))

lemma eval_rel {Y : Type*} [Max Y] [Min Y] (R : X → Y → Prop) (e : PosExpr α)
    {one zero : X} {p : α → X} {one' zero' : Y} {p' : α → Y}
    (htop : R one one') (hbot : R zero zero')
    (hsup : ∀ ⦃a a' b b'⦄, R a a' → R b b' → R (a ⊔ b) (a' ⊔ b'))
    (hinf : ∀ ⦃a a' b b'⦄, R a a' → R b b' → R (a ⊓ b) (a' ⊓ b'))
    (hp : ∀ a ∈ e.vars, R (p a) (p' a)) :
    R (e.eval one zero p) (e.eval one' zero' p') := by
  induction e with
  | var => exact hp _ (Set.mem_singleton _)
  | top => exact htop
  | bot => exact hbot
  | sup _ _ he hf =>
    exact hsup (he fun a ha => hp a (.inl ha)) (hf fun a ha => hp a (.inr ha))
  | inf _ _ he hf =>
    exact hinf (he fun a ha => hp a (.inl ha)) (hf fun a ha => hp a (.inr ha))

lemma eval_congr (e : PosExpr α) {one zero : X} {p p' : α → X}
    (hp : Set.EqOn p p' e.vars) :
    e.eval one zero p = e.eval one zero p' := by
  refine e.eval_rel Eq rfl rfl ?_ ?_ (fun _ h => hp h) <;> rintro _ _ _ _ rfl rfl <;> rfl

/-- Evaluate as vanishing conditions in primal. The first argument
`hi` is the largest permitted primal kernel, the second the smallest. -/
def kern (hi lo : X) (p : α → X) (e : PosExpr α) : X :=
  e.eval (X := Xᵒᵈ) lo hi p

variable (hi lo : X) (p : α → X)

@[simp] lemma kern_var (a : α) : (var a).kern hi lo p = p a := rfl
@[simp] lemma kern_top : kern hi lo p top = lo := rfl
@[simp] lemma kern_bot : kern hi lo p bot = hi := rfl
@[simp] lemma kern_sup (e f : PosExpr α) :
    (sup e f).kern hi lo p = e.kern hi lo p ⊓ f.kern hi lo p := rfl
@[simp] lemma kern_inf (e f : PosExpr α) :
    (inf e f).kern hi lo p = e.kern hi lo p ⊔ f.kern hi lo p := rfl
@[simp] lemma kern_bind (f : β → PosExpr α) (e : PosExpr β) :
    (e.bind f).kern hi lo p = e.kern hi lo (fun b => (f b).kern hi lo p) :=
  eval_bind (X := Xᵒᵈ) lo hi p f e
@[simp] lemma kern_map (f : β → α) (e : PosExpr β) :
    (e.map f).kern hi lo p = e.kern hi lo (fun b => p (f b)) :=
  eval_map (X := Xᵒᵈ) lo hi p f e

end Eval

lemma eval_mono {X : Type*} [Lattice X] (e : PosExpr α)
    {one zero one' zero' : X} {p p' : α → X}
    (h : one ≤ one') (g : zero ≤ zero') (hp : ∀ a ∈ e.vars, p a ≤ p' a) :
    e.eval one zero p ≤ e.eval one' zero' p' :=
  e.eval_rel (· ≤ ·) h g (fun _ _ _ _ => sup_le_sup)
    (fun _ _ _ _ => inf_le_inf) hp

/-- Boolean interpretation. -/
def interpret (p : α → Prop) (e : PosExpr α) : Prop := e.eval True False p

section

variable (p : α → Prop)

@[simp] lemma interpret_var (a : α) : (var a).interpret p ↔ p a := .rfl
@[simp] lemma interpret_top : interpret p top := trivial
@[simp] lemma interpret_bot : ¬ interpret p bot := id
@[simp] lemma interpret_sup (e f : PosExpr α) :
    (sup e f).interpret p ↔ e.interpret p ∨ f.interpret p := .rfl
@[simp] lemma interpret_inf (e f : PosExpr α) :
    (inf e f).interpret p ↔ e.interpret p ∧ f.interpret p := .rfl
@[simp] lemma interpret_bind (f : β → PosExpr α) (e : PosExpr β) :
    (e.bind f).interpret p ↔ e.interpret (fun b => (f b).interpret p) :=
  iff_of_eq (eval_bind _ _ _ _ _)
@[simp] lemma interpret_map (f : β → α) (e : PosExpr β) :
    (e.map f).interpret p ↔ e.interpret (fun b => p (f b)) :=
  iff_of_eq (eval_map _ _ _ _ _)
end

lemma interpret_mono (e : PosExpr α) {p p' : α → Prop}
    (h : ∀ a ∈ e.vars, p a → p' a) :
    e.interpret p → e.interpret p' :=
  e.eval_mono (one := True) (zero := False) (p := p) (p' := p') le_rfl le_rfl h

/-- Boolean implication, with no external relations on the variables. -/
def Implies (e f : PosExpr α) : Prop := ∀ p : α → Prop, e.interpret p → f.interpret p

/-- A clause here is any conjunction (on a subset of the variables)
which suffices for truth. Even without distributivity in X, its meet is a
lower bound on the evaluation of the expression. -/
lemma le_eval_of_clause {X : Type*} [Lattice X] (e : PosExpr α)
    {one zero x : X} {p : α → X} {q : α → Prop}
    (hx : x ≤ one) (hq : e.interpret q) (hp : ∀ a ∈ e.vars, q a → x ≤ p a) :
    x ≤ e.eval one zero p := by
  refine eval_rel (fun (Q : Prop) y => Q → x ≤ y) (p := q) e (one := True) (zero := False)
    (fun _ => hx) False.elim ?_ ?_ hp hq
  · rintro _ _ _ _ ha hb (h | h)
    · exact le_sup_of_le_left (ha h)
    · exact le_sup_of_le_right (hb h)
  · exact fun _ _ _ _ ha hb h => le_inf (ha h.1) (hb h.2)

lemma kern_le_of_clause {X : Type*} [Lattice X] (e : PosExpr α)
    {hi lo x : X} {p : α → X} {q : α → Prop}
    (hx : lo ≤ x) (hq : e.interpret q) (hp : ∀ a ∈ e.vars, q a → p a ≤ x) :
    e.kern hi lo p ≤ x :=
  e.le_eval_of_clause (X := Xᵒᵈ) (one := lo) (zero := hi) (x := x) (p := p) hx hq hp

end PosExpr
end OAI.NumberTheory.BSD.RADCOM
