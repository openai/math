module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Score
public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickBasic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus

/-!
# A building calculus for finite gates

Used to construct the program for the spatial forcing score.

We must use *finite* gates fixed independently of the timing and the scale
of execution. Input domains must be disjoint; likewise outputs. We prepare
gates in local coordinates and group them at state slots. Slots will be
placed far apart. This lets us check separation locally (inputs at any given
slot, outputs likewise), including with feedback.

The fundamental piece is a machine with input and output ports. Besides its
private slots, it can use:
* one slot per input port, as source only;
* one slot per output port, as target only.

Machines thus wire together linearly. We can reason compositionally about
**achievable contracts** (`Build`): there is a machine guaranteeing this
contract. The guarantee is for *every* placement (including its hidden slots)
and every world in which all the machine's placed gates are present.

In particular the contract can be entirely semantic. It may even specialize
to some carefully-chosen tape configurations, or states reached at a
particular time. Since separation is ensured independently, the contract
doesn't need to specify what happens on *other* inputs or why the next
operation couldn't be confused with a different one somewhere else in
the machine. For example, in an adder circuit a low-level operation can be
verified for a bit tuple with a scratch field assumed to have a particular
value. As long as we arrange to arrive in that state, we can run the adder,
without needing guards or inactive-crossing checks when composing machines.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

open Function Set

/-- Place a local gate from the slot at `x` to the slot at `y`. -/
def place (g : Gate) (x y : Plane) : Gate :=
  ⟨{z | z - x ∈ g.dom}, fun z => y + g.go (z - x)⟩

structure Legal (g : Gate) : Prop where
  nonempty : g.dom.Nonempty
  compact : IsCompact g.dom
  convex : Convex ℝ g.dom
  allowable : Allowable g.go

/-- Sliding pieces locally unambiguous. Used on both ends of a family of gates. -/
def Separate {A I : Type} (σ : A → I) (patch : A → Set Plane) : Prop :=
  ∀ a b, σ a = σ b → ∀ z, z ∈ patch a → z ∈ patch b → a = b

/-- A finite board with private slots `H`, ports, and gate family.
Separation checked in local coordinates. -/
structure Board (I O : Type) where
  H : Type
  A : Type
  [finH : Finite H]
  [finA : Finite A]
  src : A → I ⊕ H
  dst : A → O ⊕ H
  g : A → Gate
  legal : ∀ a, Legal (g a)
  inputs : Separate src (fun a => (g a).dom)
  outputs : Separate dst (fun a => (g a).target)

attribute [instance] Board.finH Board.finA

/-- Contract on world and port placements. -/
abbrev Contract (W I O : Type) := W → (I → Plane) → (O → Plane) → Prop

variable {W I O J : Type}

def Board.render (b : Board I O) (x : I → Plane) (y : O → Plane)
    (z : b.H → Plane) (a : b.A) : Gate :=
  place (b.g a) (Sum.elim x z (b.src a)) (Sum.elim y z (b.dst a))

/-- Contract achievability. -/
def Build (gates : W → Set Gate) (C : Contract W I O) : Prop :=
  ∃ b : Board I O, ∀ w x y z, (∀ a, b.render x y z a ∈ gates w) → C w x y

variable {gates : W → Set Gate}

/-- Changing contract. -/
theorem Build.post {C D : Contract W I O} (hc : Build gates C)
    (h : ∀ w x y, C w x y → D w x y) : Build gates D := by
  obtain ⟨b, hb⟩ := hc
  exact ⟨b, fun w x y z hr => h w x y (hb w x y z hr)⟩

/-! ## Port routing and feedback -/

/-- Moving slots injectively preserves local separation. -/
lemma Separate.map {A : Type} {σ : A → I} {p : A → Set Plane}
    (h : Separate σ p) {f : I → J} (hf : Injective f) : Separate (f ∘ σ) p :=
  fun _ _ e => h _ _ (hf e)

section Wire

variable {I' O' H : Type}

-- Extend port routing to internal slots.
private def via (f : I → I' ⊕ J) : I ⊕ H → I' ⊕ (J ⊕ H) :=
  Equiv.sumAssoc .. ∘ Sum.map f id

private lemma via_inj {f : I → I' ⊕ J} (hf : Injective f) :
    Injective (via (H := H) f) :=
  (Equiv.sumAssoc ..).injective.comp (Sum.map_injective.mpr ⟨hf, injective_id⟩)

private lemma via_slot (f : I → I' ⊕ J) (x : I' → Plane) (z : J ⊕ H → Plane)
    (u : I ⊕ H) :
    Sum.elim (Sum.elim x (z ∘ Sum.inl) ∘ f) (z ∘ Sum.inr) u =
      Sum.elim x z (via f u) := by
  cases u with
  | inl i =>
    change Sum.elim _ _ (f i) = Sum.elim _ _ (Equiv.sumAssoc I' J H (.inl (f i)))
    cases f i <;> rfl
  | inr _ => rfl

/-- Arbitrary routing: each port assigned an external port or hidden
junction. Assignment injective on input ports, injective on output ports. -/
theorem Build.wire {C : Contract W I O} {D : Contract W I' O'} [Finite J]
    (hc : Build gates C) (i : I → I' ⊕ J) (o : O → O' ⊕ J)
    (hi : Injective i) (ho : Injective o)
    (h : ∀ w x y z, C w (Sum.elim x z ∘ i) (Sum.elim y z ∘ o) → D w x y) :
    Build gates D := by
  obtain ⟨b, hb⟩ := hc
  let b' : Board I' O' := {
    H := J ⊕ b.H
    A := b.A
    src := via i ∘ b.src
    dst := via o ∘ b.dst
    g := b.g
    legal := b.legal
    inputs := b.inputs.map (via_inj hi)
    outputs := b.outputs.map (via_inj ho)
  }
  refine ⟨b', fun w x y (z : J ⊕ b.H → Plane) hr => ?_⟩
  refine h w x y (z ∘ Sum.inl) (hb w _ _ (z ∘ Sum.inr) fun a => ?_)
  rw [Board.render, via_slot, via_slot]
  exact hr a

theorem Build.ports {C : Contract W I O} {D : Contract W I' O'}
    (hc : Build gates C) (i : I → I') (o : O → O')
    (hi : Injective i) (ho : Injective o)
    (h : ∀ w x y, C w (x ∘ i) (y ∘ o) → D w x y) : Build gates D :=
  hc.wire (J := Empty) (Sum.inl ∘ i) (Sum.inl ∘ o)
    (Sum.inl_injective.comp hi) (Sum.inl_injective.comp ho) (fun w x y _ => h w x y)

/-- Route the output ports. -/
theorem Build.route {C : Contract W I O}
    (hc : Build gates C) {f : O → O'} (hf : Injective f) :
    Build gates (fun w x y => C w x (y ∘ f)) :=
  hc.ports id f injective_id hf (fun _ _ _ h => h)

/-- Expose a selection of ports as the ports of the new board. -/
theorem Build.select {C : Contract W I I} {D : Contract W J J} [Finite I]
    (hc : Build gates C) (f : J → I) (hf : Injective f)
    (h : ∀ w x y, C w x y → D w (x ∘ f) (y ∘ f)) : Build gates D := by
  classical
  let u (i : I) : J ⊕ I := if hi : ∃ j, f j = i then .inl hi.choose else .inr i
  have hu : LeftInverse (Sum.elim f id) u := by
    intro i
    dsimp only [u]
    split
    · rename_i hi
      exact hi.choose_spec
    · rfl
  refine hc.wire u u hu.injective hu.injective ?_
  intro w x y z hc'
  have e (x : J → Plane) : (Sum.elim x z ∘ u) ∘ f = x := by
    funext j
    have hi : ∃ j', f j' = f j := ⟨j, rfl⟩
    rw [comp_apply, comp_apply, show u (f j) = .inl hi.choose from dite_eq_left hi, hf hi.choose_spec]
    rfl
  have hd := h w _ _ hc'
  rwa [e, e] at hd

end Wire

/-! ## Parallel composition -/

section Parallel

variable {α : Type} {L R : α → Type}

private def tagged (i : α) : L i ⊕ R i → Sigma L ⊕ Sigma R :=
  Sum.map (Sigma.mk i) (Sigma.mk i)

private lemma tag (i : α) (u : L i ⊕ R i) :
    Sum.elim Sigma.fst Sigma.fst (tagged i u) = i := by
  cases u <;> rfl

private lemma tag_inj (i : α) : Injective (tagged (L := L) (R := R) i) :=
  Sum.map_injective.mpr
    ⟨fun _ _ e => eq_of_heq (Sigma.mk.inj e).2, fun _ _ e => eq_of_heq (Sigma.mk.inj e).2⟩

private lemma tag_slot (i : α) (x : Sigma L → Plane) (z : Sigma R → Plane)
    (u : L i ⊕ R i) :
    Sum.elim (x ∘ Sigma.mk i) (z ∘ Sigma.mk i) u = Sum.elim x z (tagged i u) := by
  cases u <;> rfl

private lemma tag_sep {A : α → Type} (σ : ∀ i, A i → L i ⊕ R i)
    (p : ∀ i, A i → Set Plane) (h : ∀ i, Separate (σ i) (p i)) :
    Separate (fun a : Sigma A => tagged a.1 (σ a.1 a.2)) (fun a => p a.1 a.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ e z ha hb
  have := congrArg (Sum.elim Sigma.fst Sigma.fst) e
  rw [tag, tag] at this
  obtain rfl : i = j := this
  exact congrArg (Sigma.mk _) (h i a b (tag_inj i e) z ha hb)

theorem Build.parallel [Finite α] {C : ∀ i, Contract W (L i) (R i)}
    (hc : ∀ i, Build gates (C i)) :
    Build gates (I := Sigma L) (O := Sigma R)
      (fun w x y => ∀ i, C i w (x ∘ Sigma.mk i) (y ∘ Sigma.mk i)) := by
  simp only [Build] at hc
  choose b hb using hc
  let b' : Board (Sigma L) (Sigma R) := {
    H := Σ i, (b i).H
    A := Σ i, (b i).A
    src a := tagged a.1 ((b a.1).src a.2)
    dst a := tagged a.1 ((b a.1).dst a.2)
    g a := (b a.1).g a.2
    legal a := (b a.1).legal a.2
    inputs := tag_sep _ (fun i a => ((b i).g a).dom) (fun i => (b i).inputs)
    outputs := tag_sep _ (fun i a => ((b i).g a).target) (fun i => (b i).outputs)
  }
  refine ⟨b', fun w x y (z : (Σ i, (b i).H) → Plane) hr i =>
    hb i w _ _ (z ∘ @Sigma.mk _ (fun j => (b j).H) i) (fun a => ?_)⟩
  rw [Board.render, tag_slot, tag_slot]
  exact hr ⟨i, a⟩

theorem Build.par [Finite α] {C : α → Contract W I O}
    (hc : ∀ i, Build gates (C i)) :
    Build gates (I := α × I) (O := α × O)
      (fun w x y => ∀ i, C i w (x ∘ Prod.mk i) (y ∘ Prod.mk i)) :=
  (Build.parallel hc).ports _ _
    (Equiv.sigmaEquivProd α I).injective (Equiv.sigmaEquivProd α O).injective
    (fun _ _ _ h => h)

end Parallel

theorem Build.each [Finite I] {C : I → Contract W Unit Unit}
    (hc : ∀ i, Build gates (C i)) :
    Build gates (fun w x y => ∀ i, C i w (fun _ => x i) (fun _ => y i)) :=
  (Build.par hc).ports Prod.fst Prod.fst
    (fun _ _ h => Prod.ext h (Subsingleton.elim ..))
    (fun _ _ h => Prod.ext h (Subsingleton.elim ..)) (fun _ _ _ h => h)

theorem Build.both {I' O' : Type} {C : Contract W I O} {D : Contract W I' O'}
    (hc : Build gates C) (hd : Build gates D) :
    Build gates (fun w x y => C w (x ∘ Sum.inl) (y ∘ Sum.inl) ∧
      D w (x ∘ Sum.inr) (y ∘ Sum.inr)) := by
  let T : ∀ b : Bool, Contract W (bif b then I' else I) (bif b then O' else O)
    | false => C
    | true => D
  have h : ∀ b, Build gates (T b)
    | false => hc
    | true => hd
  exact (Build.parallel h).ports _ _
    (Equiv.sumEquivSigmaBool I I').symm.injective
    (Equiv.sumEquivSigmaBool O O').symm.injective
    (fun _ _ _ h => ⟨h false, h true⟩)

/-! ## Sequencing -/

theorem Build.link [Finite J] {A : Contract W I J} {B : Contract W J O}
    (ha : Build gates A) (hb : Build gates B) :
    Build gates (fun w x z => ∃ y, A w x y ∧ B w y z) :=
  (ha.both hb).wire id Sum.swap injective_id (Equiv.sumComm ..).injective
    (fun _ _ _ y h => ⟨y, h⟩)

/-- Prove `Build gates D` in two parts: achieve `A` from the designated
inputs to some intermediate ports, then (conditionally on `A`) achieve `D`
by continuing to the designated outputs. This form is convenient to apply
repeatedly with `.seq`, `.seq`, ... and finally `.post`; in the final proof
one hangs on to hypotheses from all the intermediate steps. -/
theorem Build.seq [Finite J] {A : Contract W I J} {D : Contract W I O}
    (ha : Build gates A)
    (h : Build gates (fun w y z => ∀ x, A w x y → D w x z)) :
    Build gates D :=
  (ha.link h).post (by
    rintro _ x _ ⟨_, h₁, h₂⟩
    exact h₂ x h₁)

/-! ## Small boards -/

theorem Build.single (g : Gate) (hg : Legal g) :
    Build gates (fun w x y => place g (x ()) (y ()) ∈ gates w) := by
  let b : Board Unit Unit := {
    H := Empty
    A := Unit
    src := Sum.inl
    dst := Sum.inl
    g := fun _ => g
    legal := fun _ => hg
    inputs := fun _ _ _ _ _ _ => rfl
    outputs := fun _ _ _ _ _ _ => rfl
  }
  exact ⟨b, fun _ _ _ _ h => h ()⟩

/-! ## Threading

A machine can have many ports because, for example, the same code
and gates need to be reused by many callers. We may want to make a
sequence of such calls, using the same machine.

`Build.thread` is a convenient special case of wiring: thread in
sequence the ports numbered 0 to n-1, then feed to another machine.
That final machine lets the operation make sense even with n zero.
We do this in lanes, indexed by `I`.
-/

section Thread

variable {n : ℕ}

private def junction (i : I) (k : ℕ) : I ⊕ (I × Fin (n + 1)) :=
  if k = 0 then .inl i else .inr (i, ⟨min k n, Nat.lt_succ_of_le (min_le_right ..)⟩)

private lemma junction_inj {i j : I} {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n)
    (e : junction (n := n) i k = junction j l) : i = j ∧ k = l := by
  have decode (i : I) (k : ℕ) (hk : k ≤ n) :
      Sum.elim (fun j => (j, 0)) (fun p => (p.1, p.2.val)) (junction (n := n) i k) = (i, k) := by
    unfold junction
    split
    · subst k
      rfl
    · exact Prod.ext rfl (min_eq_left hk)
  apply Prod.mk.inj
  rw [← decode i k hk, e, decode j l hl]

theorem Build.thread [Finite I]
    {C : Contract W (I × Fin n) (I × Fin n)}
    {T : Contract W I O}
    (hc : Build gates C) (ht : Build gates T) :
    Build gates (fun w x y =>
      ∃ f : ℕ → I → Plane, f 0 = x ∧
        C w (fun p => f p.2.val p.1) (fun p => f (p.2.val + 1) p.1) ∧
        T w (f n) y) := by
  refine (hc.both ht).wire (J := I × Fin (n + 1))
    (Sum.elim (fun p => junction p.1 p.2.val) (fun i => junction i n))
    (Sum.elim (fun p => Sum.inr (p.1, p.2.succ)) Sum.inl) ?_ ?_ ?_
  · refine Sum.elim_injective.mpr ⟨fun {p q} e => ?_, fun {_ _} e => ?_, fun p _ e => ?_⟩
    · have h := junction_inj p.2.isLt.le q.2.isLt.le e
      exact Prod.ext h.1 (Fin.ext h.2)
    · exact (junction_inj le_rfl le_rfl e).1
    · exact p.2.isLt.ne (junction_inj p.2.isLt.le le_rfl e).2
  · refine Sum.elim_injective.mpr ⟨fun {_ _} e => ?_, Sum.inl_injective, fun _ _ => Sum.inr_ne_inl⟩
    have h := Prod.mk.inj (Sum.inr.inj e)
    exact Prod.ext h.1 (Fin.succ_injective _ h.2)
  intro w x y z h
  let f k i := Sum.elim x z (junction i k)
  refine ⟨f, rfl, ?_, h.2⟩
  have e : (fun p : I × Fin n => f (p.2.val + 1) p.1) = fun p => z (p.1, p.2.succ) := by
    funext p
    unfold f junction
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    exact congrArg z (Prod.ext rfl (Fin.ext (min_eq_left p.2.isLt)))
  rw [e]
  exact h.1

end Thread

/-! ## Feedback via another board -/

/-- Connect `B` as subroutine in a machine with some ports dedicated
to calling/returning. Used for the feedback of a loop body. -/
theorem Build.plug {K : Type} [Finite J] [Finite K]
    {A : Contract W (I ⊕ K) (O ⊕ J)} {B : Contract W J K}
    (ha : Build gates A) (hb : Build gates B) :
    Build gates (fun w x y => ∃ u v,
      A w (Sum.elim x v) (Sum.elim y u) ∧ B w u v) := by
  refine (ha.both hb).wire
    (Equiv.sumAssoc I K J)
    (Sum.map id Sum.swap ∘ Equiv.sumAssoc O J K)
    (Equiv.sumAssoc ..).injective
    ((Sum.map_injective.mpr ⟨injective_id, (Equiv.sumComm ..).injective⟩).comp
      (Equiv.sumAssoc ..).injective)
    (fun w x y z h => ?_)
  refine ⟨z ∘ Sum.inr, z ∘ Sum.inl, ?_, h.2⟩
  convert h.1 using 1 <;> funext i <;> cases i <;> rfl

section Loop

/-- A pair of slots, indexed by a control bit. -/
def pair (x y : Plane) (b : Bool) : Plane := bif b then y else x

private def relabel : I × Bool → I ⊕ I
  | (i, false) => .inl i
  | (i, true) => .inr i

private lemma relabel_injective : Injective (relabel (I := I)) := by
  rintro ⟨i, _|_⟩ ⟨j, _|_⟩ h <;> cases h <;> rfl

/-- Loop wiring. In each lane `i` we connect
* input to junction (false);
* junction (false) to body;
* body to junction (true);
* junction (true) to output. -/
theorem Build.loop [Finite I]
    {A : I → Contract W Bool Bool} {B : Contract W I I}
    (ha : ∀ i, Build gates (A i)) (hb : Build gates B) :
    Build gates (fun w x y => ∃ u v,
      (∀ i, A i w (pair (x i) (v i)) (pair (u i) (y i))) ∧ B w u v) := by
  have step : Build gates (I := I ⊕ I) (O := I ⊕ I)
      (fun w x y => ∀ i, A i w (pair (x (.inl i)) (x (.inr i)))
        (pair (y (.inr i)) (y (.inl i)))) := by
    refine (Build.par ha).ports relabel (Sum.swap ∘ relabel)
      relabel_injective ((Equiv.sumComm ..).injective.comp relabel_injective) ?_
    intro w x y h i
    convert h i using 1 <;> funext b <;> cases b <;> rfl
  exact step.plug hb

end Loop

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine

/-!
# Placing slots and sealing the machine

A built machine with one input and one output can be installed as a valid
program, with two additional gates taking the root state to the input slot
and the output slot back to the root. We will use simple translations for
these additional gates. The root slot is where we leave room to send and
receive (see `Program.Valid`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force

open Function Set

/-! ## Gate basics -/

namespace Allowable

variable {f g : Plane → Plane}

lemma continuous (hf : Allowable f) : Continuous f := by
  obtain ⟨w, _, rfl⟩ := hf
  exact w.continuous_act

lemma comp (hg : Allowable g) (hf : Allowable f) : Allowable (g ∘ f) := by
  obtain ⟨v, hv, rfl⟩ := hf
  obtain ⟨w, hw, rfl⟩ := hg
  exact ⟨v ++ w, hv.append hw, funext (Word.act_append v w)⟩

protected lemma id : Allowable id :=
  ⟨[], Word.dyadic_nil, rfl⟩

lemma translate {x : Plane} (hx : DyadPoint x) : Allowable (fun z => z + x) :=
  ⟨Word.translate x, Word.dyadic_translate hx, funext (Word.act_translate x)⟩

lemma add_left {x : Plane} (hx : DyadPoint x) : Allowable (fun z => x + z) := by
  rw [funext (add_comm x)]
  exact translate hx

lemma sub_right {x : Plane} (hx : DyadPoint x) : Allowable (fun z => z - x) := by
  simp only [sub_eq_add_neg]
  exact translate hx.neg

lemma squeeze (a : Rn 2) (hne : ∀ i, a i ≠ 0)
    (ha : ∀ i, IsDyad (a i)) (hb : ∀ i, IsDyad (a i)⁻¹) :
    Allowable (fun z => (a, a⁻¹) * z) :=
  ⟨Word.squeezeAll a, Word.dyadic_squeezeAll ha hb, funext (Word.act_squeezeAll hne)⟩

end Allowable

namespace Machine

lemma place_dom (g : Gate) (x y : Plane) :
    (place g x y).dom = (x + ·) '' g.dom := by
  ext z
  change z - x ∈ g.dom ↔ _
  constructor
  · exact fun h => ⟨_, h, add_sub_cancel ..⟩
  · rintro ⟨_, h, rfl⟩
    rwa [add_sub_cancel_left]

lemma of_mem_place_target {g : Gate} {x y z : Plane}
    (h : z ∈ (place g x y).target) : z - y ∈ g.target := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w - x, hw, (add_sub_cancel_left ..).symm⟩

lemma Legal.target_compact {g : Gate} (hg : Legal g) : IsCompact g.target :=
  hg.compact.image hg.allowable.continuous

lemma Legal.placed {g : Gate} (hg : Legal g) {x y : Plane}
    (hx : DyadPoint x) (hy : DyadPoint y) : Legal (place g x y) where
  nonempty := by rw [place_dom]; exact hg.nonempty.image _
  compact := by rw [place_dom]; exact hg.compact.image (continuous_const.add continuous_id)
  convex := by rw [place_dom]; exact hg.convex.translate _
  allowable :=
    (Allowable.add_left hy).comp (hg.allowable.comp (Allowable.sub_right hx))

end Machine

/-- Frame at a slot. Center is slot plus the local center. -/
def Frame.shift (x : Plane) (f : Frame) : Frame := ⟨x + f.center, f.diag⟩

lemma Frame.Valid.shift {f : Frame} {σ : ℝ} (h : f.Valid σ) (x : Plane) :
    (f.shift x).Valid σ :=
  ⟨h.norm, h.factor⟩

lemma Frame.shift_put (x : Plane) (f : Frame) (z : Plane) :
    (f.shift x).put z = x + f.put z :=
  add_assoc ..

@[simp] lemma Frame.shift_zero (f : Frame) : f.shift 0 = f := by
  rw [shift, zero_add]

namespace Machine

/-- To justify executing a placed gate, check the local domain and action. -/
lemma place_hop {E : Env} {K : Set Plane} {x y : Plane} {g : Gate}
    {u v : Frame} {f : Plane → Plane} (hg : place g x y ∈ E.gates)
    (hd : MapsTo u.put K g.dom) (he : ∀ z, g.go (u.put z) = v.put (f z)) :
    Hop E K f (u.shift x) (v.shift y) := by
  refine ⟨_, hg, ?_, fun z hz => ?_⟩
  · funext z
    change y + g.go ((u.shift x).put z - x) = (v.shift y).put (f z)
    rw [Frame.shift_put, Frame.shift_put, add_sub_cancel_left, he]
  · change (u.shift x).put z - x ∈ g.dom
    rw [Frame.shift_put, add_sub_cancel_left]
    exact hd hz

/-! ## Placement on slots -/

private lemma placements {S : Type} [Finite S] (root : S) {K : Set Plane}
    (hK : IsCompact K) :
    ∃ p : S → Plane, p root = 0 ∧ (∀ i, DyadPoint (p i)) ∧
      ∀ (i j : S) (z : Plane), z - p i ∈ K → z - p j ∈ K → i = j := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨d, hd⟩ := exists_nat_gt (r + r)
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let k (i : S) : ℤ := (e i).val
  have hk : Injective k := fun _ _ h => e.injective (Fin.ext (Int.ofNat_inj.mp h))
  let a : Plane := pos 0 1
  have ha : DyadPoint a := DyadPoint.eQ _
  have hn : ‖a‖ = 1 := (pos_norm ..).trans abs_one
  let p i := ((k i - k root : ℝ) * d) • a
  refine ⟨p, by simp only [p, sub_self, zero_mul, zero_smul],
    fun i => ?_, fun i j z hi hj => ?_⟩
  · exact ha.smul (((IsDyad.intCast _).sub (IsDyad.intCast _)).mul (IsDyad.natCast _))
  by_contra h
  have hu : dist (p i) (p j) ≤ r + r := by
    apply (dist_triangle _ z _).trans
    rw [dist_comm (p i), dist_eq_norm z (p i), dist_eq_norm z (p j)]
    apply add_le_add
    · exact mem_closedBall_zero_iff.mp (hr hi)
    · exact mem_closedBall_zero_iff.mp (hr hj)
  -- But distinct slot centers are at least d apart.
  apply hd.not_ge
  refine le_trans ?_ hu
  unfold p
  rw [dist_eq_norm, ← sub_smul, ← sub_mul, sub_sub_sub_cancel_right, norm_smul,
    hn, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  apply le_mul_of_one_le_left (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (hk.ne h))

private lemma side {A S : Type} {loc : A → S} {p : S → Plane} {root : S}
    {K hole : Set Plane} {patch : A → Set Plane}
    (p0 : p root = 0)
    (hp : ∀ (i j : S) (z : Plane), z - p i ∈ K → z - p j ∈ K → i = j)
    (sub : ∀ a, patch a ⊆ K) (subh : hole ⊆ K)
    (sep : Separate loc patch) (free : ∀ a, loc a = root → Disjoint (patch a) hole)
    (m : A → Gate) (proj : Gate → Set Plane)
    (hm : ∀ a z, z ∈ proj (m a) → z - p (loc a) ∈ patch a) :
    (range m).PairwiseDisjoint proj ∧ ∀ g ∈ range m, Disjoint (proj g) hole := by
  constructor
  · rw [pairwiseDisjoint_iff]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨z, ha, hb⟩
    have h := hm _ _ ha
    have h' := hm _ _ hb
    have e := hp _ _ _ (sub a h) (sub b h')
    rw [e] at h
    exact congrArg m (sep a b e _ h h')
  · rintro _ ⟨a, rfl⟩
    rw [disjoint_left]
    intro z hz hzh
    have h := hm _ _ hz
    have e : loc a = root := hp _ _ _ (sub a h) (by rw [p0, sub_zero]; exact subh hzh)
    rw [e, p0, sub_zero] at h
    exact disjoint_left.mp (free _ e) h hzh

/-- Reserved hole on the inputs. -/
def sendHole := Metric.closedBall (pos 0 201) (1 / 2)
/-- Reserved hole on the outputs. -/
def recvHole := Metric.closedBall (pos 0 101) (1 / 2)

private lemma install {S A : Type} [Finite S] [Finite A] (root : S)
    {go : A → Gate} {src dst : A → S}
    (legal : ∀ a, Legal (go a))
    (input : Separate src (fun a => (go a).dom))
    (output : Separate dst (fun a => (go a).target))
    (send : ∀ a, src a = root → Disjoint (go a).dom sendHole)
    (recv : ∀ a, dst a = root → Disjoint (go a).target recvHole)
    {e : ℕ} {R : ℝ} (he : 0 < e) (hR : 0 < R) :
    ∃ (p : Program) (x : S → Plane), p.Valid ∧ p.exp = e ∧ p.radius = R ∧ x root = 0 ∧
      ∀ a, place (go a) (x (src a)) (x (dst a)) ∈ p.gates := by
  let K := (⋃ a, (go a).dom ∪ (go a).target) ∪ (sendHole ∪ recvHole)
  have k : IsCompact K :=
    (isCompact_iUnion fun a => (legal a).compact.union (legal a).target_compact).union
      ((isCompact_closedBall ..).union (isCompact_closedBall ..))
  obtain ⟨x, x0, xd, hx⟩ := placements root k
  let m a := place (go a) (x (src a)) (x (dst a))
  have lm : ∀ g ∈ range m, Legal g := by
    rintro _ ⟨a, rfl⟩
    exact (legal a).placed (xd _) (xd _)
  -- All local patches are in K; deduce global separation.
  have si : ∀ a, (go a).dom ⊆ K :=
    fun a _ h => .inl (mem_iUnion.mpr ⟨a, .inl h⟩)
  have so : ∀ a, (go a).target ⊆ K :=
    fun a _ h => .inl (mem_iUnion.mpr ⟨a, .inr h⟩)
  have hs : sendHole ⊆ K := fun _ h => .inr (.inl h)
  have hr : recvHole ⊆ K := fun _ h => .inr (.inr h)
  obtain ⟨hi, hs'⟩ := side x0 hx si hs input send m Gate.dom (fun _ _ h => h)
  obtain ⟨ho, hr'⟩ := side x0 hx so hr output recv m Gate.target
    (fun _ _ => of_mem_place_target)
  exact ⟨⟨range m, e, R⟩, x, {
    finite := finite_range m
    nonempty g hg := (lm g hg).nonempty
    compact g hg := (lm g hg).compact
    convex g hg := (lm g hg).convex
    allowable g hg := (lm g hg).allowable
    inputs := hi
    outputs := ho
    send := hs'
    receive := hr'
    exponent := he
    radius := hR
  }, rfl, rfl, x0, fun a => mem_range_self (f := m) a⟩

/-! ## Closing up a board -/

section

variable {A H : Type}

-- Put two more edges (indexed by bool) on a board:
-- false enters from root, true exits to root.
-- Port slots: false at board input, true at output.

private abbrev Slot (H : Type) := Option (Bool ⊕ H)

-- In input safety, use the following constructions with side = false.
-- Then it is the entering edge that uses the root slot.
-- Likewise output safety uses side = true.
private def port (side : Bool) (u : Unit ⊕ H) : Slot H :=
  some (Sum.map (fun _ => side) id u)

private def extra (side a : Bool) : Slot H :=
  if a = side then none else some (.inl a)

private def loc (side : Bool) (σ : A → Unit ⊕ H) : A ⊕ Bool → Slot H :=
  Sum.elim (port side) (extra side) ∘ Sum.map σ id

private lemma slot_inj (side : Bool) :
    Injective (Sum.elim (port (H := H) side) (extra side)) := by
  refine Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩
  · intro u v h
    exact Sum.map_injective.mpr ⟨fun _ _ _ => rfl, injective_id⟩ (Option.some.inj h)
  · intro a b h
    cases side <;> cases a <;> cases b <;> cases h <;> rfl
  · intro u a h
    cases side <;> cases a <;> cases u <;> cases h

private lemma sep_extend (side : Bool) {σ : A → Unit ⊕ H}
    (p : A ⊕ Bool → Set Plane) (h : Separate σ (p ∘ Sum.inl)) :
    Separate (loc side σ) p := by
  refine Separate.map ?_ (slot_inj side)
  rintro (a|a) (b|b) e z ha hb
  · exact congrArg Sum.inl (h a b (Sum.inl.inj e) z ha hb)
  · cases e
  · cases e
  · exact congrArg Sum.inr (Sum.inr.inj e)

private lemma eq_of_root {side : Bool} {σ : A → Unit ⊕ H} {a : A ⊕ Bool}
    (h : loc side σ a = none) : a = .inr side := by
  cases a with
  | inl _ => cases h
  | inr b => cases side <;> cases b <;> cases h <;> rfl

private lemma slot_comp (p : Slot H → Plane) (side : Bool) (u : Unit ⊕ H) :
    Sum.elim (fun _ => p (some (.inl side))) (fun v => p (some (.inr v))) u =
      p (port side u) := by
  cases u <;> rfl

end

/-- Seal a board with a pair of gates into a valid program. -/
theorem Build.seal {W : Type} {gates : W → Set Gate} {C : Contract W Unit Unit}
    (h : Build gates C)
    {f g : Gate} (hf : Legal f) (hg : Legal g)
    (hs : Disjoint f.dom sendHole) (hr : Disjoint g.target recvHole)
    {e : ℕ} {R : ℝ} (he : 0 < e) (hR : 0 < R) :
    ∃ (p : Program) (x y : Plane),
      p.Valid ∧ p.exp = e ∧ p.radius = R ∧
      place f 0 x ∈ p.gates ∧ place g y 0 ∈ p.gates ∧
      ∀ w, gates w = p.gates → C w (fun _ => x) (fun _ => y) := by
  obtain ⟨b, hb⟩ := h
  let a := Sum.elim b.g (fun t : Bool => bif t then g else f)
  have hl : ∀ i, Legal (a i) := by
    rintro (i|(_|_))
    · exact b.legal i
    · exact hf
    · exact hg
  obtain ⟨p, q, pv, pe, pr, q0, hmem⟩ :=
    install (src := loc false b.src) (dst := loc true b.dst)
      none hl (sep_extend _ _ b.inputs) (sep_extend _ _ b.outputs)
      (fun _ he => by rw [eq_of_root he]; exact hs)
      (fun _ he => by rw [eq_of_root he]; exact hr) he hR
  refine ⟨p, q (some (.inl false)), q (some (.inl true)), pv, pe, pr, ?_, ?_, ?_⟩
  · rw [← q0]
    exact hmem (.inr false)
  · rw [← q0]
    exact hmem (.inr true)
  · intro w hw
    apply hb w _ _ (fun i => q (some (.inr i)))
    intro i
    rw [Board.render, slot_comp, slot_comp, hw]
    exact hmem (.inl i)

end OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine
