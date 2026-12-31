module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Effective.Tactic

/-!
# Elementary computation and discrete types

We finish bootstrapping the framework. After another few primitives on names (using
the positive logic in `Basic`), elementary computability results mostly follow by
composition. We accumulate rules for the `effective` tactic while simultaneously using
it to do this composition for us. A recurring proof pattern with `implement` lets us
rewrite the goal to an already computable expression, then verify the equality.

We also develop a small API for `Presents`: it says the representation on one type is
effectively equivalent to that induced by a given map to another type. Often it is
convenient to prove this without returning to the level of names; see `Presents.of_test`.

The `Disc` class lets us reason generically about discrete data, e.g. deciding equality,
semideciding existence, and proving computability via semidecision of the graph (`of_graph`).
It includes an effective enumeration, allowing failed decodes (in particular the type
may be empty). We give instance constructions below.

We also add computational rules, in particular for natural number operations, Boolean
decisions and bounded quantifiers. As a first search operation we have `Nat.find`
(given a decision procedure for the predicate).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Four
public noncomputable section

variable {α β γ : Type} [Rep α] [Rep β] [Rep γ] {o : Oracle}

open GM
open Rep (Names)

@[simp] theorem ans_eq_true (p : Prop) : ans p = true ↔ p := by simp [ans]

@[simp] theorem ans_eq_false (p : Prop) : ans p = false ↔ ¬ p := by simp [ans]

namespace Comp

/-! ## A few more general-purpose lemmas -/

/-- To compute a target value, give an equal one and prove it computable. -/
theorem implement {x : α} (y : α) (h : Comp o y) (e : y = x) : Comp o x :=
  e ▸ h

theorem congr {f g : α → β} (hf : Comp o f) (h : ∀ x, f x = g x) : Comp o g :=
  funext h ▸ hf

theorem congr_iff {p q : α → Prop} (hp : Comp o p) (h : ∀ x, p x ↔ q x) : Comp o q :=
  hp.congr (fun x => propext (h x))

theorem of_eq {f g : α → β} (e : ∀ x, f x = g x) (h : Comp o g) : Comp o f :=
  h.congr fun x => (e x).symm

theorem of_eq₂ {f g : α → β → γ} (e : ∀ x y, f x y = g x y)
    (h : Comp o g) : Comp o f :=
  of_eq (fun x => funext (e x)) h

theorem of_iff {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hq : Comp o q) : Comp o p :=
  hq.congr_iff fun x => (h x).symm

theorem of_iff₂ {p q : α → β → Prop}
    (h : ∀ x y, p x y ↔ q x y) (hq : Comp o q) : Comp o p :=
  hq.congr fun x => funext fun y => propext (h x y).symm

@[effective] theorem prod_mk : Comp o (@Prod.mk α β) := curry Comp.id

@[effective] theorem prod_fst : Comp o (@Prod.fst α β) :=
  (Pos.var.col' 0).tracks fun _ _ h => h.1

@[effective] theorem prod_snd : Comp o (@Prod.snd α β) :=
  (Pos.var.col' 1).tracks fun _ _ h => h.2

theorem uncurry {f : α → β → γ} (hf : Comp o f) :
    Comp o (fun p : α × β => f p.1 p.2) :=
  (hf.comp prod_fst).apply prod_snd

theorem pair {a : α} {b : β} (ha : Comp o a) (hb : Comp o b) : Comp o (a, b) :=
  (prod_mk.app ha).app hb

theorem pair' {f : α → β} {g : α → γ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => (f x, g x)) :=
  (prod_mk.comp hf).apply hg

theorem fst {f : α → β × γ} (hf : Comp o f) : Comp o (fun x => (f x).1) :=
  prod_fst.comp hf

theorem snd {f : α → β × γ} (hf : Comp o f) : Comp o (fun x => (f x).2) :=
  prod_snd.comp hf

@[effective] theorem fn_id : Comp o (@_root_.id α) := Comp.id

@[effective] theorem fn_comp : Comp o (@Function.comp α β γ) := by
  unfold Function.comp
  effective

@[effective] theorem setOf_op : Comp o (@_root_.Set.ofPred α) := Comp.id

@[effective] theorem mem : Comp o (Membership.mem : Set α → α → Prop) := Comp.id

end Comp

/-! ## Presentations -/

namespace Presents

theorem via {δ : Type} (f : δ → β) :
    letI := Rep.via f
    Presents f := by
  let := Rep.via f
  obtain ⟨r, hr, e⟩ := (Pos.var (o := 0)).lam
  exact ⟨Pos.var.tracks fun _ _ h => h,
    r, hr, fun y _ h => (e y).symm ▸ h⟩

/-- To show the backward direction of a presentation, one may test on arbitrary families. -/
theorem of_test {f : α → β} (hf : Comp 0 f)
    (h : ∀ {δ : Type} [Rep δ] (g : δ → α),
      Comp 0 (fun x => f (g x)) → Comp 0 g) : Presents f := by
  -- Test with α itself, equipped with the representation induced by f.
  exact ⟨hf, @h α (Rep.via f) (fun x => x) (@comp α β (Rep.via f) _ _ (via f))⟩

protected theorem id : Presents (fun x : α => x) :=
  of_test Comp.id (fun _ h => h)

/-- To compute a function, it suffices to compute its values in a presentation. -/
theorem pull {f : β → γ} (hf : Presents f) {g : α → β}
    (h : Comp o (fun x => f (g x))) : Comp o g := by
  obtain ⟨r, hr, e⟩ := hf.back
  obtain ⟨s, hs, d⟩ := h
  exact (hr.lift.pos.app (hs.pos.app Pos.var)).tracks fun _ _ hx => e _ _ (d _ _ hx)

theorem comp_iff {f : β → γ} (hf : Presents f) {g : α → β} :
    Comp o g ↔ Comp o (fun x => f (g x)) :=
  ⟨hf.comp.lift.comp, hf.pull⟩

theorem value_iff {f : α → β} (hf : Presents f) {x : α} :
    Comp o x ↔ Comp o (f x) := by
  refine ⟨hf.comp.lift.app, ?_⟩
  obtain ⟨r, hr, e⟩ := hf.back
  exact fun ⟨_, hs, d⟩ => ⟨_, hr.lift.app hs, e _ _ d⟩

theorem trans {f : α → β} {g : β → γ} (hf : Presents f) (hg : Presents g) :
    Presents (fun x => g (f x)) :=
  of_test (hg.comp.comp hf.comp) (fun _ h => hf.pull (hg.pull h))

theorem of_inv {f : α → β} {g : β → α}
    (hf : Comp 0 f) (hg : Comp 0 g) (h : ∀ x, g (f x) = x) : Presents f :=
  of_test hf (fun u hu => (hg.comp hu).congr fun x => h (u x))

theorem post {f : β → γ} (hf : Presents f) :
    Presents (fun g : α → β => fun x => f (g x)) := by
  have := hf.comp
  exact of_test (by effective) fun g hg => Comp.curry (hf.pull hg.uncurry)

theorem subtype {p : α → Prop} : Presents (@Subtype.val α p) :=
  Presents.via _

end Presents

namespace Comp

@[effective] theorem sub_val {p : α → Prop} : Comp o (@Subtype.val α p) :=
  Presents.subtype.comp.lift

@[effective] theorem sub_mk {p : β → Prop} {f : α → β} {h : ∀ x, p (f x)} (hf : Comp o f) :
    Comp o (fun x => (⟨f x, h x⟩ : Subtype p)) :=
  Presents.subtype.pull hf

theorem compOn {f : α → β} (hf : Comp o f) {s : Set α} : CompOn o f s :=
  hf.comp sub_val

end Comp

namespace CompOn
variable {f g : α → β} {s t : Set α}

theorem congrOn (hf : CompOn o f s) (h : Set.EqOn f g s) : CompOn o g s :=
  Comp.congr hf (fun x => h x.2)

theorem comp {g : γ → α} (hf : CompOn o f s) (hg : Comp o g)
    (h : ∀ x, g x ∈ s) : Comp o (fun x => f (g x)) :=
  Comp.comp (g := fun x => (⟨g x, h x⟩ : s)) hf (Comp.sub_mk hg)

theorem mono (hf : CompOn o f s) (h : t ⊆ s) : CompOn o f t :=
  hf.comp Comp.sub_val fun x => h x.2

theorem app (hf : CompOn o f s) {x : α} (hx : Comp o x) (h : x ∈ s) :
    Comp o (f x) :=
  Comp.app hf (x := ⟨x, h⟩) hx

end CompOn

/-! ## Primitive operations -/

namespace Comp

private theorem pos_num (n : ℕ) : Pos o (fun _ => ({n} : Info)) :=
  Pos.eq .id (.const n)

-- Local for bootstrapping; downstream the `Disc.comp` rule subsumes this.
@[local effective] theorem nat_val (n : ℕ) : Comp o n :=
  ⟨_, (pos_num n).ce, rfl⟩

@[local effective] theorem bool_val (b : Bool) : Comp o b :=
  nat_val b.toNat

-- Nonuniform: any *individual* truth value is computable.
@[effective high] theorem prop_val (p : Prop) : Comp o p :=
  (bool_val (ans p)).const.of_ans.app (nat_val 0)

theorem of_primrec {f : ℕ → ℕ} (hf : Primrec f) : Comp o f :=
  graph_iff.mpr <| Pos.ce <| Pos.eq
    (hf.comp (Primrec.fst.comp .unpair)) (Primrec.snd.comp .unpair)

@[effective] theorem succ : Comp o Nat.succ :=
  of_primrec .succ

@[effective] theorem unpair : Comp o Nat.unpair :=
  (of_primrec (Primrec.fst.comp .unpair)).pair' (of_primrec (Primrec.snd.comp .unpair))

@[effective] theorem nat_pair : Comp o Nat.pair := by
  let F (s : Info) : Info :=
    {n | n.unpair.1 ∈ col s 0 ∧ n.unpair.2 ∈ col s 1}
  have hp : Pos o F :=
    ((Pos.var.col' 0).sub (Primrec.fst.comp .unpair)).and
      ((Pos.var.col' 1).sub (Primrec.snd.comp .unpair))
  refine curry (hp.tracks ?_)
  rintro s ⟨a, b⟩ ⟨(ha : col s 0 = {a}), (hb : col s 1 = {b})⟩
  change F s = {Nat.pair a b}
  refine Set.ext fun n => ?_
  simp only [F, ha, hb, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact (Nat.pair_unpair _).symm
  · rintro rfl
    simp

theorem of_primrec₂ {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) : Comp o f := by
  refine curry (((of_primrec (Primrec₂.unpaired.mpr hf)).comp nat_pair.uncurry).congr ?_)
  simp

theorem presents_bool : Presents Bool.toNat := Presents.via _

@[effective] theorem bool_toNat : Comp o Bool.toNat :=
  presents_bool.comp.lift

theorem of_primrecBool {f : ℕ → Bool} (hf : Primrec f) : Comp o f :=
  presents_bool.pull (of_primrec ((Primrec.dom_bool _).comp hf))

theorem of_primrecBool₂ {f : ℕ → ℕ → Bool} (hf : Primrec₂ f) : Comp o f :=
  presents_bool.post.pull (of_primrec₂ ((Primrec.dom_bool _).comp₂ hf))

theorem of_primrecRel {r : ℕ → ℕ → Prop} (hr : PrimrecRel r) :
    Comp o (fun x y => ans (r x y)) := by
  classical
  exact of_primrecBool₂ hr.decide

theorem nat_ans_eq : Comp o (fun x y : ℕ => ans (x = y)) :=
  of_primrecRel Primrec.eq

/-! ### Booleans and branching -/

private def switch (b x y : Info) : Info := {n | (1 ∈ b ∧ n ∈ x) ∨ (0 ∈ b ∧ n ∈ y)}

private theorem pos_switch {p f g : Info → Info}
    (hp : Pos o p) (hf : Pos o f) (hg : Pos o g) :
    Pos o (fun s => switch (p s) (f s) (g s)) :=
  ((hp.sub (.const 1)).and hf).or ((hp.sub (.const 0)).and hg)

private theorem switch_eq {p : Prop} [Decidable p] {b x y : Info} (h : Names b (ans p)) :
    switch b x y = if p then x else y := by
  obtain (rfl : b = {(ans p).toNat}) := h
  split <;> simp [switch, ans, *]

/-- Branching by a computably decidable test: each branch may assume its condition. -/
@[effective] theorem dite_fn {p : α → Prop} {d : ∀ x, Decidable (p x)}
    {f : ∀ x, p x → β} {g : ∀ x, ¬p x → β}
    (hp : Comp o (fun x => ans (p x)))
    (hf : Comp o (fun x : Subtype p => f x x.2))
    (hg : Comp o (fun x : {x // ¬p x} => g x x.2)) :
    Comp o (fun x => @_root_.dite β (p x) (d x) (f x) (g x)) := by
  obtain ⟨r, hr, er⟩ := hp
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  refine (pos_switch (hr.pos.app Pos.var) (hu.pos.app Pos.var)
    (hv.pos.app Pos.var)).tracks fun s x hx => ?_
  let := d x
  rw [switch_eq (er _ _ hx)]
  by_cases h : p x
  · simpa only [ite_eq_left h, dite_eq_left h] using eu s ⟨x, h⟩ hx
  · simpa only [ite_eq_right h, dite_eq_right h] using ev s ⟨x, h⟩ hx

@[effective] theorem ite_fn {p : α → Prop} {d : ∀ x, Decidable (p x)}
    {f g : α → β} (hp : Comp o (fun x => ans (p x))) (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => @_root_.ite β (p x) (d x) (f x) (g x)) :=
  dite_fn hp (hf.comp sub_val) (hg.comp sub_val)

@[effective] theorem decide_eq {p : α → Prop} {d : ∀ x, Decidable (p x)}
    (hp : Comp o (fun x => ans (p x))) :
    Comp o (fun x => @Decidable.decide (p x) (d x)) :=
  hp.congr fun _ => congrArg (@Decidable.decide _) (Subsingleton.elim _ _)

-- Local as an effective rule; downstream this is a special case of decidable equality.
@[local effective] theorem ans_bool {f : α → Bool} (hf : Comp o f) :
    Comp o (fun x => ans (f x)) :=
  hf.congr fun _ => by simp [ans]

@[effective] theorem cond_op : Comp o (@_root_.cond α) := by
  refine implement (fun b x y => if b then x else y) (by effective) ?_
  funext b _ _
  cases b <;> rfl

@[effective] theorem bool_not : Comp o Bool.not := by
  refine implement (fun b => cond b false true) (by effective) ?_
  funext b
  cases b <;> rfl

@[effective] theorem bool_and : Comp o Bool.and := by
  refine implement (fun a b => cond a b false) (by effective) ?_
  funext a _
  cases a <;> rfl

@[effective] theorem bool_or : Comp o Bool.or := by
  refine implement (fun a b => cond a true b) (by effective) ?_
  funext a _
  cases a <;> rfl

/-! ### Option -/

@[effective] theorem option_none : Comp o (@Option.none α) := by
  have hp : Comp o (false, false) := by effective
  obtain ⟨s, hs, h, -⟩ := hp
  exact ⟨s, hs, h, fun _ h => by cases h⟩

@[effective] theorem option_some : Comp o (@Option.some α) := by
  have hp : Comp o (fun a : α => (true, a)) := by effective
  obtain ⟨r, hr, e⟩ := hp
  refine ⟨r, hr, fun s a hs => ⟨(e s a hs).1, ?_⟩⟩
  rintro _ h
  cases h
  exact (e s a hs).2

@[effective] theorem option_isSome : Comp o (@Option.isSome α) :=
  (Pos.var.col' 0).tracks fun _ _ h => h.1

@[effective] theorem option_get {f : α → Option β} {h : ∀ x, (f x).isSome}
    (hf : Comp o f) : Comp o (fun x => (f x).get (h x)) := by
  obtain ⟨r, hr, e⟩ := hf
  exact ((hr.pos.app Pos.var).col' 1).tracks fun s a hs =>
    (e s a hs).2 _ (Option.some_get _).symm

@[effective] theorem option_elim : Comp o (@Option.elim α β) := by
  refine implement (fun x y f => if h : x.isSome then f (x.get h) else y)
    (by effective) ?_
  funext x _ _
  cases x <;> rfl

@[effective] theorem option_map : Comp o (@Option.map α β) := by
  refine implement (fun f x => x.elim none (fun y => some (f y))) (by effective) ?_
  funext _ x
  cases x <;> rfl

@[effective] theorem option_bind : Comp o (@Option.bind α β) := by
  refine implement (fun x f => x.elim none f) (by effective) ?_
  funext x _
  cases x <;> rfl

@[effective] theorem option_getD : Comp o (@Option.getD α) := by
  refine implement (fun x y => x.elim y id) (by effective) ?_
  funext x _
  cases x <;> rfl

/-! ### Positive logic -/

@[effective] theorem and_op : Comp o And :=
  curry (((Pos.var.col' 0).and (Pos.var.col' 1)).tracks fun _ _ h => and_congr h.1 h.2)

@[effective] theorem or_op : Comp o Or :=
  curry (((Pos.var.col' 0).or (Pos.var.col' 1)).tracks fun _ _ h => or_congr h.1 h.2)

theorem and {p q : α → Prop} (hp : Comp o p) (hq : Comp o q) :
    Comp o (fun x => p x ∧ q x) := (and_op.comp hp).apply hq

theorem or {p q : α → Prop} (hp : Comp o p) (hq : Comp o q) :
    Comp o (fun x => p x ∨ q x) := (or_op.comp hp).apply hq

-- For the next two rules the right-hand computation is guaranteed to return correct
-- information only if p holds. Otherwise the right-hand output can be arbitrary: for
-- existential the left-hand test (of p) blocks spurious successes, and for universal the
-- left-hand test (of ¬p) suffices to witness success.

@[effective] theorem exists_proof {p : α → Prop} {q : ∀ x, p x → Prop}
    (hp : Comp o p) (hq : Comp o (fun x : Subtype p => q x x.2)) :
    Comp o (fun x => ∃ h, q x h) := by
  obtain ⟨r, hr, e⟩ := hp
  obtain ⟨t, ht, d⟩ := hq
  refine ((hr.pos.app Pos.var).and (ht.pos.app Pos.var)).tracks fun s x h => ?_
  change (0 ∈ ap r s ∧ 0 ∈ ap t s) ↔ ∃ h, q x h
  rw [show 0 ∈ ap r s ↔ p x from e s x h]
  exact ⟨fun ⟨hx, a⟩ => ⟨hx, (d s ⟨x, hx⟩ h).1 a⟩,
    fun ⟨hx, a⟩ => ⟨hx, (d s ⟨x, hx⟩ h).2 a⟩⟩

@[effective] theorem forall_proof {p : α → Prop} {q : ∀ x, p x → Prop}
    (hp : Comp o (fun x => ¬p x)) (hq : Comp o (fun x : Subtype p => q x x.2)) :
    Comp o (fun x => ∀ h, q x h) := by
  obtain ⟨r, hr, e⟩ := hp
  obtain ⟨t, ht, d⟩ := hq
  refine ((hr.pos.app Pos.var).or (ht.pos.app Pos.var)).tracks fun s x h => ?_
  change (0 ∈ ap r s ∨ 0 ∈ ap t s) ↔ ∀ h, q x h
  rw [show 0 ∈ ap r s ↔ ¬p x from e s x h, ← imp_iff_not_or]
  exact forall_congr' fun hx => d s ⟨x, hx⟩ h

theorem nat_exists_op : Comp o (@Exists ℕ) := by
  let F (s : Info) : Info := {k | ∃ n, k ∈ ap s {n}}
  have hp : Pos o F := (Pos.var.askNat .fst .snd).ex
  exact hp.tracks fun _ _ h => exists_congr fun n => h _ n rfl

theorem nat_of_graph {f : α → ℕ} (h : Comp o (fun x n => f x = n)) : Comp o f := by
  obtain ⟨r, hr, e⟩ := h
  let F (s : Info) : Info := {n | 0 ∈ ap (ap r s) {n}}
  have hp : Pos o F := (hr.pos.app Pos.var).askNat (.const 0) .id
  refine hp.tracks fun s x hs => ?_
  refine Set.ext fun n => ?_
  have hn : 0 ∈ ap (ap r s) {n} ↔ f x = n := e s x hs _ n rfl
  exact hn.trans eq_comm

theorem ans_of_both {p : α → Prop} (hp : Comp o p) (hn : Comp o (fun x => ¬p x)) :
    Comp o (fun x => ans (p x)) := by
  refine presents_bool.pull (nat_of_graph ?_)
  have eq : Comp o (fun a b : ℕ => ans (a = b)) := nat_ans_eq
  refine implement (fun x n => (p x ∧ 1 = n) ∨ (¬p x ∧ 0 = n)) (by effective) ?_
  funext x n
  by_cases h : p x <;> simp [h, ans]

theorem not_of_ans {p : α → Prop} (hp : Comp o (fun x => ans (p x))) :
    Comp o (fun x => ¬p x) :=
  of_ans ((bool_not.comp hp).congr fun x => by simp [ans])

/-! ## Recursion -/

/-- A single-recursive-call scheme. `h₀` treats base inputs (those satisfying `p`).
`hs` treats all other inputs, taking as additional input the answer at `pred`. -/
theorem linear_rec {f : α → β} (p : α → Prop) (pred : α → α) (rank : α → ℕ)
    (hp : Comp o (fun x => ans (p x))) (hg : Comp o pred)
    (lt : ∀ x, ¬p x → rank (pred x) < rank x)
    (h₀ : Comp o (fun x : Subtype p => f x))
    (hs : Comp o (fun z : {z : α × β // ¬p z.1 ∧ f (pred z.1) = z.2} => f z.val.1)) :
    Comp o f := by
  classical
  obtain ⟨b, hb, eb⟩ := hp
  obtain ⟨g, hg, eg⟩ := hg
  obtain ⟨u, hu, eu⟩ := h₀
  obtain ⟨v, hv, ev⟩ := hs
  -- Imagine having access to the desired operator r, and call it recursively.
  let step (r s : Info) :=
    switch (ap b s) (ap u s) (ap v (bundle s (ap r (ap g s))))
  have pos : Pos o (fun t => step (col t 0) (col t 1)) :=
    let recName := Pos.var (o := o) |>.col' 0
    let arg := Pos.var (o := o) |>.col' 1
    pos_switch (hb.pos.app arg) (hu.pos.app arg)
      (hv.pos.app (arg.pair (recName.app (hg.pos.app arg))))
  obtain ⟨r, hr, e⟩ := pos.fix
  refine ⟨r, hr, ?_⟩
  intro s x
  induction x using (measure rank).wf.induction generalizing s with
  | h x ih =>
    intro hx
    rw [e, left, right]
    dsimp only [step]
    rw [switch_eq (eb s x hx)]
    split
    · rename_i hp'
      exact eu _ ⟨x, hp'⟩ hx
    · rename_i hn
      have sub := ih (pred x) (lt x hn) _ (eg s x hx)
      exact ev _ ⟨(x, _), hn, rfl⟩ (Rep.pair hx sub)

/-- Recursion with a type invariant varying with input and step. -/
theorem nat_rec_invariant {f : α → ℕ → β} (p : α → ℕ → β → Prop)
    (h0 : Comp o (fun x => f x 0))
    {step : {t : α × ℕ × β // p t.1 t.2.1 t.2.2} → β}
    (hs : Comp o step)
    (hp : ∀ x n, p x n (f x n))
    (heq : ∀ x n, step ⟨(x, n, f x n), hp x n⟩ = f x (n + 1)) :
    Comp o f := by
  have predC : Comp o Nat.pred := of_primrec .pred
  have eqC := nat_ans_eq (o := o)
  apply curry
  refine linear_rec (fun x => x.2 = 0) (fun x => (x.1, x.2.pred)) Prod.snd
    (by effective) (by effective) (fun _ => Nat.pred_lt) ?_ ?_
  · exact (h0.comp sub_val.fst).congr fun x => congrArg (f x.val.1) x.2.symm
  · have hp' (x n y) (e : f x n = y) : p x n y := e ▸ hp x n
    refine implement (fun z => step
      ⟨(z.val.1.1, z.val.1.2.pred, z.val.2), hp' _ _ _ z.property.2⟩)
      (by effective) ?_
    funext z
    rcases z with ⟨⟨⟨x, _ | n⟩, y⟩, hn, e⟩
    · exact (hn rfl).elim
    · change f x n = y at e
      subst y
      exact heq x n

@[effective] theorem nat_rec : Comp o (@Nat.rec (fun _ => α)) := by
  apply curry
  refine nat_rec_invariant (fun _ _ _ => True) prod_fst
    (step := fun t => t.val.1.2 t.val.2.1 t.val.2.2)
    (by effective) (fun _ _ => trivial) (fun _ _ => rfl)

end Comp

end

public noncomputable section

variable {α β γ : Type} [Rep α] [Rep β] [Rep γ] {o : Oracle}

/-! ## Discrete spaces -/

instance : Disc ℕ where
  encode n := n
  decode := some
  encode_comp := Comp.id
  decode_comp := Comp.option_some
  decode_encode _ := rfl

theorem Comp.via_some {f : α → β} (h : Comp o (fun x => some (f x))) : Comp o f :=
  option_get (h := fun _ => rfl) h

namespace Disc
variable [Disc α]

attribute [effective] encode_comp decode_comp
attribute [simp] decode_encode

theorem encode_injective : Function.Injective (encode : α → ℕ) := by
  intro a b h
  simpa only [decode_encode, Option.some.injEq] using congrArg (decode (α := α)) h

theorem presents : Presents (encode : α → ℕ) := by
  refine Presents.of_test encode_comp fun g hg => ?_
  have h : Comp 0 (fun x => some (g x)) :=
    (decode_comp.comp hg).congr (fun _ => decode_encode _)
  exact Comp.via_some h

@[effective] theorem comp (a : α) : Comp o a :=
  presents.value_iff.mpr (Comp.nat_val _)

end Disc

namespace Comp

@[effective] theorem ans_eq [Disc β] {f g : α → β} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => ans (f x = g x)) := by
  have := nat_ans_eq (o := o)
  refine implement (fun x => ans (Disc.encode (f x) = Disc.encode (g x))) (by effective) ?_
  simp only [Disc.encode_injective.eq_iff]

@[effective] theorem eq_op [Disc α] : Comp o (@Eq α) :=
  curry (of_ans (ans_eq prod_fst prod_snd))

@[effective] theorem ne_op [Disc α] : Comp o (@Ne α) :=
  curry (not_of_ans (ans_eq prod_fst prod_snd))

@[effective] theorem beq_op [Disc α] [BEq α] [LawfulBEq α] : Comp o (@BEq.beq α _) := by
  refine implement (fun a b => ans (a = b)) (by effective) ?_
  funext a b
  exact Bool.eq_iff_iff.mpr ((ans_eq_true _).trans beq_iff_eq.symm)

@[effective] theorem exists_op [Disc α] : Comp o (@Exists α) := by
  have := nat_exists_op (o := o)
  refine implement (fun p => ∃ n, (Disc.decode n).elim False p) (by effective) ?_
  funext p
  apply propext
  constructor
  · rintro ⟨n, h⟩
    cases e : Disc.decode (α := α) n with
    | none => simp [e] at h
    | some x => exact ⟨x, by simpa [e] using h⟩
  · rintro ⟨x, h⟩
    exact ⟨Disc.encode x, by simpa using h⟩

theorem ex [Disc β] {p : α → β → Prop} (h : Comp o p) : Comp o (fun x => ∃ y, p x y) :=
  exists_op.comp h

/-- To compute a discrete output, it suffices to semidecide the graph. -/
theorem of_graph [Disc β] {f : α → β} (h : Comp o (fun x y => f x = y)) :
    Comp o f := by
  apply Disc.presents.pull
  apply nat_of_graph
  refine implement (fun x n => ∃ y, f x = y ∧ Disc.encode y = n) (by effective) ?_
  simp

/-! ## Natural numbers -/

@[effective] theorem iterate : Comp o (@Nat.iterate α) := by
  refine implement (fun f n x => Nat.rec x (fun _ y => f y) n) (by effective) ?_
  funext f n x
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg f ih

@[effective] theorem nat_recAux : Comp o (@Nat.recAux (fun _ => α)) :=
  nat_rec

@[effective] theorem nat_add : Comp o (HAdd.hAdd : ℕ → ℕ → ℕ) :=
  of_primrec₂ Primrec.nat_add

@[effective] theorem nat_sub : Comp o (HSub.hSub : ℕ → ℕ → ℕ) :=
  of_primrec₂ Primrec.nat_sub

@[effective] theorem nat_mul : Comp o (HMul.hMul : ℕ → ℕ → ℕ) :=
  of_primrec₂ Primrec.nat_mul

@[effective] theorem nat_div : Comp o (HDiv.hDiv : ℕ → ℕ → ℕ) :=
  of_primrec₂ Primrec.nat_div

@[effective] theorem nat_mod : Comp o (HMod.hMod : ℕ → ℕ → ℕ) :=
  of_primrec₂ Primrec.nat_mod

@[effective] theorem nat_pow : Comp o (HPow.hPow : ℕ → ℕ → ℕ) :=
  of_primrec₂ (Primrec₂.unpaired'.mp .pow)

@[effective] theorem nat_min : Comp o (min : ℕ → ℕ → ℕ) :=
  of_primrec₂ Primrec.nat_min

@[effective] theorem nat_max : Comp o (max : ℕ → ℕ → ℕ) :=
  of_primrec₂ Primrec.nat_max

@[effective] theorem nat_ans_le {f g : α → ℕ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => ans (f x ≤ g x)) :=
  ((of_primrecRel Primrec.nat_le).comp hf).apply hg

@[effective] theorem nat_ans_lt {f g : α → ℕ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => ans (f x < g x)) :=
  ((of_primrecRel Primrec.nat_lt).comp hf).apply hg

@[effective] theorem nat_ans_dvd {f g : α → ℕ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => ans (f x ∣ g x)) := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  effective

@[effective] theorem nat_pred : Comp o Nat.pred :=
  of_primrec .pred

@[effective] theorem nat_gcd : Comp o Nat.gcd := by
  apply curry
  refine linear_rec (fun x => x.1 = 0) (fun x => (x.2 % x.1, x.1)) Prod.fst
    (by effective) (by effective) (fun _ h => Nat.mod_lt _ (Nat.pos_of_ne_zero h)) ?_ ?_
  · refine implement (fun x => x.val.2) (by effective) ?_
    funext x
    simp [x.2]
  · exact sub_val.snd.congr fun z => z.2.2.symm.trans (Nat.gcd_rec _ _).symm

@[effective] theorem nat_log2 : Comp o Nat.log2 := by
  apply nat_of_graph
  refine implement
    (fun n k => if n = 0 then 0 = k else 2 ^ k ≤ n ∧ n < 2 ^ (k + 1))
    (by effective) ?_
  funext n k
  by_cases h : n = 0
  · simp [h]
  · simp only [ite_eq_right h, Nat.log2_eq_iff h]

@[effective] theorem nat_testBit : Comp o Nat.testBit := by
  refine implement (fun x i => decide (x / 2 ^ i % 2 = 1)) (by effective) ?_
  funext x i
  exact Nat.testBit_eq_decide_div_mod_eq.symm

@[effective] theorem nat_bodd : Comp o Nat.bodd :=
  of_primrecBool Primrec.nat_bodd

/-! ## Boolean answers and quantifiers -/

variable {p q : α → Prop}

@[effective] theorem ans_not (hp : Comp o (fun x => ans (p x))) :
    Comp o (fun x => ans (¬p x)) :=
  (bool_not.comp hp).congr fun _ => by simp [ans]

@[effective] theorem ans_and (hp : Comp o (fun x => ans (p x)))
    (hq : Comp o (fun x => ans (q x))) :
    Comp o (fun x => ans (p x ∧ q x)) :=
  ((bool_and.comp hp).apply hq).congr fun _ =>
    Bool.eq_iff_iff.mpr (by simp)

@[effective] theorem ans_or (hp : Comp o (fun x => ans (p x)))
    (hq : Comp o (fun x => ans (q x))) :
    Comp o (fun x => ans (p x ∨ q x)) :=
  ((bool_or.comp hp).apply hq).congr fun _ =>
    Bool.eq_iff_iff.mpr (by simp)

@[effective] theorem ans_imp (hp : Comp o (fun x => ans (p x)))
    (hq : Comp o (fun x => ans (q x))) :
    Comp o (fun x => ans (p x → q x)) := by
  simp only [imp_iff_not_or]
  exact hp.ans_not.ans_or hq

@[effective] theorem ans_iff (hp : Comp o (fun x => ans (p x)))
    (hq : Comp o (fun x => ans (q x))) :
    Comp o (fun x => ans (p x ↔ q x)) := by
  simp only [iff_iff_implies_and_implies]
  exact (hp.ans_imp hq).ans_and (hq.ans_imp hp)

omit [Rep β] in
@[effective] theorem ans_ne {f g : α → β} (h : Comp o (fun x => ans (f x = g x))) :
    Comp o (fun x => ans (f x ≠ g x)) :=
  ans_not h

@[effective] theorem ge {δ : Type} [LE δ] {f g : α → δ}
    (h : Comp o (fun x => g x ≤ f x)) :
    Comp o (fun x => f x ≥ g x) := h

@[effective] theorem ans_ge {δ : Type} [LE δ] {f g : α → δ}
    (h : Comp o (fun x => ans (g x ≤ f x))) :
    Comp o (fun x => ans (f x ≥ g x)) := h

@[effective] theorem gt {δ : Type} [LT δ] {f g : α → δ}
    (h : Comp o (fun x => g x < f x)) :
    Comp o (fun x => f x > g x) := h

@[effective] theorem ans_gt {δ : Type} [LT δ] {f g : α → δ}
    (h : Comp o (fun x => ans (g x < f x))) :
    Comp o (fun x => ans (f x > g x)) := h

@[effective] theorem not_not (hp : Comp o p) : Comp o (fun x => ¬¬p x) := by
  simpa using hp

theorem ans_of_neg (h : Comp o (fun x => ans (¬p x))) : Comp o (fun x => ans (p x)) := by
  simpa using h.ans_not

@[effective] theorem ans_forall_proof {q : ∀ x, p x → Prop}
    (hp : Comp o (fun x => ans (p x)))
    (hq : Comp o (fun x : Subtype p => ans (q x x.2))) :
    Comp o (fun x => ans (∀ h, q x h)) := by
  refine ans_of_both (forall_proof hp.not_of_ans hq.of_ans) ?_
  simp only [not_forall]
  exact exists_proof hp.of_ans hq.not_of_ans

theorem ans_of_forall [Disc β] {r : α → β → Prop}
    (h : Comp o (fun x y => ans (r x y))) (g : Comp o (fun x => ∀ y, r x y)) :
    Comp o (fun x => ans (∀ y, r x y)) := by
  apply ans_of_both g
  simp only [not_forall]
  exact ex (curry h.uncurry.not_of_ans)

@[effective] theorem finite_forall [Disc β] [Finite β] {p : α → β → Prop}
    (h : Comp o p) : Comp o (fun x => ∀ y, p x y) := by
  classical
  have aux (s : Finset β) : Comp o (fun x => ∀ y ∈ s, p x y) := by
    induction s using Finset.induction_on with
    | empty => simpa using (prop_val True (o := o)).const (α := α)
    | @insert y s _ ih =>
      simp only [Finset.forall_mem_insert]
      exact (h.apply (Disc.comp y).const).and ih
  let := Fintype.ofFinite β
  simpa using aux Finset.univ

@[effective] theorem finite_ans_forall [Disc β] [Finite β] {p : α → β → Prop}
    (h : Comp o (fun x y => ans (p x y))) :
    Comp o (fun x => ans (∀ y, p x y)) :=
  ans_of_forall h (finite_forall (curry h.uncurry.of_ans))

@[effective] theorem finite_ans_exists [Disc β] [Finite β] {p : α → β → Prop}
    (h : Comp o (fun x y => ans (p x y))) :
    Comp o (fun x => ans (∃ y, p x y)) := by
  apply ans_of_neg
  simp only [not_exists]
  effective

private theorem forall_of_bound {r : α → ℕ → Prop} (h : Comp o r)
    {f : α → ℕ} (hf : Comp o f)
    (b : ∀ x i, ¬i < f x → r x i) :
    Comp o (fun x => ∀ i, r x i) := by
  have H : Comp o (fun x n => ∀ i < n, r x i) := by
    refine implement (fun x n => Nat.rec True (fun i a => a ∧ r x i) n)
      (by effective) ?_
    funext x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.forall_lt_succ_right, ← ih]
  refine (H.apply hf).congr_iff fun x => ⟨fun g i => ?_, fun g i _ => g i⟩
  exact (em (i < f x)).elim (g i) (b x i)

@[effective] theorem forall_lt {f : α → ℕ}
    {q : ∀ x i, i < f x → Prop} (hf : Comp o f)
    (hq : Comp o (fun x i => ∀ h, q x i h)) :
    Comp o (fun x => ∀ i h, q x i h) :=
  forall_of_bound hq hf (fun _ _ a b => (a b).elim)

@[effective] theorem ans_forall_lt {f : α → ℕ}
    {q : ∀ x i, i < f x → Prop} (hf : Comp o f)
    (hq : Comp o (fun x i => ans (∀ h, q x i h))) :
    Comp o (fun x => ans (∀ i h, q x i h)) :=
  ans_of_forall hq (forall_lt hf (curry hq.uncurry.of_ans))

@[effective] theorem ans_exists_lt {f : α → ℕ} {q : α → ℕ → Prop} (hf : Comp o f)
    (hq : Comp o (fun x i => ans (q x i))) :
    Comp o (fun x => ans (∃ i < f x, q x i)) := by
  apply ans_of_neg
  simp only [not_exists, not_and]
  effective

@[effective] theorem forall_le {f : α → ℕ}
    {q : ∀ x i, i ≤ f x → Prop} (hf : Comp o f)
    (hq : Comp o (fun x i => ∀ h, q x i h)) :
    Comp o (fun x => ∀ i h, q x i h) :=
  forall_of_bound hq (succ.comp hf) (fun _ _ a b => (a (Nat.lt_succ_of_le b)).elim)

@[effective] theorem ans_forall_le {f : α → ℕ}
    {q : ∀ x i, i ≤ f x → Prop} (hf : Comp o f)
    (hq : Comp o (fun x i => ans (∀ h, q x i h))) :
    Comp o (fun x => ans (∀ i h, q x i h)) :=
  ans_of_forall hq (forall_le hf (curry hq.uncurry.of_ans))

@[effective] theorem ans_exists_le {f : α → ℕ} {q : α → ℕ → Prop} (hf : Comp o f)
    (hq : Comp o (fun x i => ans (q x i))) :
    Comp o (fun x => ans (∃ i ≤ f x, q x i)) := by
  apply ans_of_neg
  simp only [not_exists, not_and]
  effective

@[effective] theorem nat_find {q : α → ℕ → Prop}
    {d : ∀ x, DecidablePred (q x)} {h : ∀ x, ∃ n, q x n}
    (hq : Comp o (fun x n => ans (q x n))) :
    Comp o (fun x => @Nat.find (q x) (d x) (h x)) := by
  apply of_graph
  simp only [Nat.find_eq_iff]
  effective

/-- Search given a decision procedure. Contrast `Comp.search` with only
semidecision but requiring sharp inputs. -/
theorem search_decidable [Disc β] {r : α → β → Prop}
    (hr : Comp o (fun x y => ans (r x y)))
    (h : ∀ x, ∃ y, r x y) :
    ∃ f : α → β, Comp o f ∧ ∀ x, r x (f x) := by
  classical
  let check (x : α) (n : ℕ) := (Disc.decode n).elim false (fun y => ans (r x y))
  have hc : Comp o check := by
    have : Comp o false := bool_val _
    unfold check
    effective
  have ex (x : α) : ∃ n, check x n = true := by
    obtain ⟨y, hy⟩ := h x
    exact ⟨Disc.encode y, by simp [check, hy]⟩
  let d (x : α) := Disc.decode (α := β) (Nat.find (ex x))
  have hd : Comp o d := Disc.decode_comp.lift.comp (nat_find (curry hc.uncurry.ans_bool))
  have found (x) : ∃ y, d x = some y ∧ r x y := by
    have e : (d x).elim false (fun y => ans (r x y)) = true := Nat.find_spec (ex x)
    revert e
    cases d x with
    | none => exact fun h => by cases h
    | some y => exact fun h => ⟨y, rfl, (ans_eq_true _).mp h⟩
  choose f hf hf' using found
  exact ⟨f, via_some (hd.congr hf), hf'⟩

end Comp

/-! ## Instances -/

/-- Retracts of discrete spaces are discrete (partial decoder with decidable success). -/
@[expose, implicit_reducible]
def Disc.ofEncoding [Disc β] (f : α → β) (g : β → Option α) (hf : Comp 0 f) (hg : Comp 0 g)
    (h : ∀ x, g (f x) = some x) : Disc α :=
  { encode := fun x => encode (f x)
    decode := fun n => (decode n).bind g
    encode_comp := by effective
    decode_comp := by effective
    decode_encode := by simp [h] }

@[implicit_reducible]
def Disc.subtype [Disc α] {p : α → Prop} (hp : Comp 0 (fun x => ans (p x))) :
    Disc (Subtype p) :=
  open Classical in
  ofEncoding Subtype.val (fun x => if h : p x then some ⟨x, h⟩ else none)
    (by effective) (by effective) (fun x => dite_eq_left x.2)

instance : Disc Unit := by
  have : Comp 0 () := Comp.nat_val 0
  exact Disc.ofEncoding (fun _ => (0 : ℕ)) (fun _ => some ())
    (by effective) (by effective) (fun _ => rfl)

instance : Disc Bool :=
  Disc.ofEncoding Bool.toNat (fun n => some (decide (n = 1)))
    (by effective) (by effective) (fun b => by cases b <;> rfl)

instance [Disc α] : Disc (Option α) :=
  Disc.ofEncoding (fun x => x.elim 0 (fun a => Disc.encode a + 1))
    (fun n => some (if n = 0 then none else Disc.decode (n - 1)))
    (by effective) (by effective)
    (fun x => by cases x <;> simp)

instance [Disc α] [Disc β] : Disc (α × β) :=
  Disc.ofEncoding (fun x => Nat.pair (Disc.encode x.1) (Disc.encode x.2))
    (fun n => (Disc.decode n.unpair.1).bind fun x =>
      (Disc.decode n.unpair.2).map fun y => (x, y))
    (by effective) (by effective) (by simp)

namespace Comp

private theorem sum_presents : Presents (fun x : α ⊕ β => (x.getLeft?, x.getRight?)) :=
  Presents.via _

@[effective] theorem sum_getLeft : Comp o (@Sum.getLeft? α β) :=
  sum_presents.comp.lift.fst

@[effective] theorem sum_getRight : Comp o (@Sum.getRight? α β) :=
  sum_presents.comp.lift.snd

@[effective] theorem sum_inl : Comp o (@Sum.inl α β) :=
  sum_presents.pull (option_some.pair' option_none.const)

@[effective] theorem sum_inr : Comp o (@Sum.inr α β) :=
  sum_presents.pull (option_none.const.pair' option_some)

@[effective] theorem sum_elim : Comp o (@Sum.elim α β γ) := by
  apply curry
  apply curry
  apply via_some
  refine implement (fun x => x.2.getLeft?.elim (x.2.getRight?.map x.1.2)
    (fun a => some (x.1.1 a))) (by effective) ?_
  funext x
  cases x.2 <;> rfl

private theorem fin_presents {n} : Presents (@Fin.val n) := Presents.via _

@[effective] theorem fin_val {n : ℕ} : Comp o (@Fin.val n) :=
  fin_presents.comp.lift

@[effective] theorem fin_mk {n : ℕ} {f : α → ℕ} {h : ∀ x, f x < n}
    (hf : Comp o f) : Comp o (fun x => (⟨f x, h x⟩ : Fin n)) :=
  fin_presents.pull hf

end Comp

instance [Disc α] [Disc β] : Disc (α ⊕ β) :=
  Disc.ofEncoding (fun x => (x.getLeft?, x.getRight?))
    (fun z => z.1.elim (z.2.map Sum.inr) (fun x => some (.inl x)))
    (by effective) (by effective) (fun x => by cases x <;> rfl)

instance (n : ℕ) : Disc (Fin n) :=
  Disc.ofEncoding Fin.val (fun i => if h : i < n then some ⟨i, h⟩ else none)
    (by effective) (by effective) (fun x => dite_eq_left x.isLt)

end

/-! ## Finite tuples -/

public section

namespace Comp

variable {ι α : Type} [Rep ι] [Disc ι] [Finite ι] [Rep α] {o : Oracle}

/-- Pointwise = uniform for a finite tuple. -/
theorem pi_iff {f : ι → α} : Comp o f ↔ ∀ i, Comp o (f i) := by
  classical
  refine ⟨fun h i => h.app (Disc.comp _), fun h => ?_⟩
  have partialTuple (s : Finset ι) :
      ∃ g : ι → Option α, Comp o g ∧ ∀ i ∈ s, g i = some (f i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => none, by effective, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g, hg, he⟩ := ih
      have := h i
      refine ⟨fun j => if j = i then some (f i) else g j, by effective, fun j hj => ?_⟩
      by_cases e : j = i
      · simp [e]
      · exact (ite_eq_right e).trans (he j ((Finset.mem_insert.mp hj).resolve_left e))
  let := Fintype.ofFinite ι
  obtain ⟨g, hg, he⟩ := partialTuple Finset.univ
  have hall : Comp o (fun i => some (f i)) :=
    hg.congr fun i => he i (Finset.mem_univ _)
  exact via_some hall

theorem pi_iff₂ {β : Type} [Rep β] {f : β → ι → α} :
    Comp o f ↔ ∀ i, Comp o (fun x => f x i) := by
  constructor
  · intro h i; effective
  · intro h
    let g i x := f x i
    have hg : Comp o g := pi_iff.mpr h
    change Comp o (fun x i => g i x)
    effective

end Comp

variable {α β : Type} [Rep α] [Rep β] {o : Oracle}

/-- On finite discrete types, all maps to discrete types are computable. -/
theorem Comp.of_finite [Disc α] [Finite α] [Disc β] (f : α → β) :
    Comp o f :=
  Comp.pi_iff.mpr fun _ => Disc.comp _

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
