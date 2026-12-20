module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Basic

/-!
# Circuit cost of validation; subtype and Option encodings

Some interface types we'll need as guess types. When compiling a proof
of circuit cost into an actual gadget, we'll want validation of encodings.
`Ready` specifies cheap validity testing (a strengthened form inductive through
products and Option). Thus e.g. we can build a guess bus out of various Ready
buses, validate the whole, and default if validation fails.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

/-- Validation of a bus encoding. -/
def Valid (α : Type) [Bus α] (u : Pin α → Bool) : Prop :=
  u ∈ Set.range (send (α := α))

def updated (α : Type) [Bus α] (u : Pin α → Bool) (p : Prop × Prop) : Prop × Prop :=
  (p.1 ∧ Valid α u, p.2 ∧ ∀ i, u i = false)

/-- Buses admitting linear gate cost validation, for use where a bus value is
to be *guessed*. Typically use with finite Pin. Strengthened for induction:
maintain two accumulator flags, validity and all-false. -/
class Ready (α : Type) [Bus α] : Prop where
  step : Gates (fun p : _ × _ => updated α p.1 p.2) (1024 * width α)

variable {σ ι α β : Type} [Bus α] [Bus β] {D : Deck σ} {k : ℕ}

attribute [wire_rule] Ready.step

@[wire_rule] lemma Ready.test [Ready α] :
    Gates (Valid α) (1024 * width α) := by
  have h : Gates (fun u => (updated α u (True, True)).1) (1024 * width α) := by wire; oom
  simpa [updated] using h

lemma tally_zero [Finite ι] : tally (fun _ : ι => 0) = 0 := by
  cases nonempty_fintype ι
  simp [tally_eq]

lemma Ready.empty [IsEmpty (Pin α)] : Ready α := by
  constructor
  by_cases h : Nonempty α
  · have hv u : Valid α u := ⟨h.some, Subsingleton.elim ..⟩
    rw [show updated α = fun _ p => p by funext u p; simp [updated, hv]]
    wire; oom
  · have hv u : ¬Valid α u := by rintro ⟨a, _⟩; exact h ⟨a⟩
    rw [show updated α = fun _ p => (False, p.2) by funext u p; simp [updated, hv]]
    wire; oom

lemma Ready.of_test [Finite (Pin α)]
    (h : Gates (Valid α) (64 * width α)) : Ready α := by
  cases isEmpty_or_nonempty (Pin α)
  · exact .empty
  have hp : 1 ≤ width α := Nat.card_pos
  constructor
  unfold updated
  wire [h]; oom

lemma Ready.full [Finite (Pin α)] (h : ∀ u, Valid α u) : Ready α :=
  Ready.of_test (by rw [show Valid α = fun _ => True by ext; simp [h]]; wire; oom)

instance : Ready Bool :=
  .full (fun u => ⟨u (), funext (fun | () => rfl)⟩)

instance : Ready Prop := by
  apply Ready.full
  intro u
  refine ⟨u (), ?_⟩
  funext i; cases i
  change @decide (u () = true) (Classical.propDecidable _) = _
  simp

instance : Ready Unit :=
  letI : IsEmpty (Pin Unit) := inferInstanceAs (IsEmpty Empty)
  Ready.empty

lemma Ready.equiv {δ : Type} (e : δ ≃ α) [Ready α] :
    @Ready δ (Bus.equiv e) := by
  let : Bus δ := Bus.equiv e
  have hv : Valid δ = Valid α := by
    ext u; constructor
    · rintro ⟨d, rfl⟩; exact ⟨e d, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e.symm a, congrArg send (e.apply_symm_apply a)⟩
  constructor
  unfold updated
  rw [hv]
  exact Ready.step (α := α)

instance [Finite (Pin α)] [Finite (Pin β)] [Ready α] [Ready β] : Ready (α × β) := by
  let f (p : (Pin (α × β) → Bool) × (Prop × Prop)) :=
    updated α (fun i => p.1 (Sum.inl i))
      (updated β (fun j => p.1 (Sum.inr j)) p.2)
  constructor
  have h : Gates f (1024 * width (α × β)) := by
    unfold f
    wire; simp only [tally_zero]; oom
  apply h.congr
  rintro ⟨u, p⟩
  apply Prod.ext
  · apply propext
    constructor
    · rintro ⟨⟨h, b, hb⟩, a, ha⟩
      exact ⟨h, (a, b), funext (fun | .inl i => congrFun ha i | .inr j => congrFun hb j)⟩
    · rintro ⟨h, ⟨a, b⟩, rfl⟩; exact ⟨⟨h, b, rfl⟩, a, rfl⟩
  · apply propext
    exact ⟨fun ⟨⟨h, hb⟩, ha⟩ => ⟨h, fun | .inl i => ha i | .inr j => hb j⟩,
      fun ⟨h, hz⟩ => ⟨⟨h, fun _ => hz _⟩, fun _ => hz _⟩⟩

instance {A : ι → Type} [∀ i, Bus (A i)] [∀ i, Ready (A i)] [Finite ι]
    [∀ i, Finite (Pin (A i))] : Ready (∀ i, A i) := by
  classical
  cases nonempty_fintype ι
  let f (s : Finset ι) (u : Pin (∀ i, A i) → Bool) (p : Prop × Prop) :=
    (p.1 ∧ ∀ i ∈ s, Valid (A i) (fun j => u ⟨i, j⟩),
     p.2 ∧ ∀ i ∈ s, ∀ j, u ⟨i, j⟩ = false)
  have h (s : Finset ι) :
      Gates (fun p : _ × _ => f s p.1 p.2) (1024 * ∑ i ∈ s, width (A i)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show f ∅ = fun _ p => p by funext u p; simp [f]]
      wire; oom
    | @insert i s hi ih =>
      have q : Gates (fun p : (Pin (∀ i, A i) → Bool) × _ =>
          updated (A i) (fun j => p.1 ⟨i, j⟩) (f s p.1 p.2))
          (1024 * ∑ j ∈ insert i s, width (A j)) := by
        wire [ih]; simp only [Finset.sum_insert hi, tally_zero]; oom
      exact q.congr (by simp [f, updated, and_assoc, and_comm, and_left_comm])
  constructor
  rw [width_pi, tally_eq]
  apply (h _).congr
  rintro ⟨u, p⟩
  have hv : Valid (∀ i, A i) u ↔ ∀ i, Valid (A i) (fun j => u ⟨i, j⟩) := by
    constructor
    · rintro ⟨a, rfl⟩ i; exact ⟨a i, rfl⟩
    · intro hh
      choose a ha using hh
      exact ⟨a, funext fun ⟨i, j⟩ => congrFun (ha i) j⟩
  have hz : (∀ i, u i = false) ↔ (∀ i j, u ⟨i, j⟩ = false) :=
    ⟨fun h _ _ => h _, fun h ⟨i, j⟩ => h i j⟩
  simp [f, updated, hv, hz]

section Subtype
variable {p : α → Prop}

instance : Bus {a // p a} := Bus.induce _ Subtype.val_injective
instance [Finite (Pin α)] : Finite (Pin {a // p a}) :=
  inferInstanceAs (Finite (Pin α))

@[oom_hint] lemma width_subtype : width {a // p a} = width α := rfl

@[wire_rule] lemma Gates.val : Gates (@Subtype.val _ p) 0 :=
  Cost.own {a // p a}

@[wire_rule] lemma Cost.subtype {x : σ → α} (hp : ∀ s, p (x s)) (h : Cost D x k) :
    Cost D (fun s => (⟨x s, hp s⟩ : {a // p a})) k := h

end Subtype

section Option

instance : Bus (Option α) where
  Pin := Option (Pin α)
  send
    | none, _ => false
    | some _, none => true
    | some a, some i => send a i
  inj := by
    rintro (_ | a) (_ | b) h
    · rfl
    · cases congrFun h none
    · cases congrFun h none
    exact congrArg some (Bus.inj (funext fun i => congrFun h (some i)))

instance [Finite (Pin α)] : Finite (Pin (Option α)) :=
  inferInstanceAs (Finite (Option (Pin α)))

@[oom_hint] lemma width_option [Finite (Pin α)] : width (Option α) = width α + 1 :=
  Finite.card_option

@[wire_rule] lemma Gates.someOpt : Gates (@some α) 0 := by
  apply Makes.free
  rintro _ ⟨_ | i, rfl⟩
  · exact .inr ⟨true, rfl⟩
  · exact .inl ⟨i, rfl⟩

@[wire_rule] lemma Gates.isSome : Gates (fun x : Option α => x.isSome) 0 :=
  Cost.zero_bool.mpr (.inl ⟨none, funext (by intro x; cases x <;> rfl)⟩)

@[wire_rule] lemma Cost.get {x : σ → Option α} (hp : ∀ s, (x s).isSome) (h : Cost D x k) :
    Cost D (fun s => (x s).get (hp s)) k := by
  apply h.makes.restrict
  rintro _ ⟨i, rfl⟩
  refine ⟨some i, funext fun s => ?_⟩
  suffices ∀ a : Option α, ∀ h, send a (some i) = send (a.get h) i from this _ _
  rintro (_ | a)
  · simp
  intro; rfl

@[wire_rule] lemma Gates.getD [Finite (Pin α)] :
    Gates (fun p : Option α × α => p.1.getD p.2) (4 * width α) := by
  have h : Gates (fun p : Option α × α =>
      if hp : p.1.isSome then p.1.get hp else p.2) (4 * width α) := by
    wire; oom
  exact h.congr (by rintro ⟨_ | a, b⟩ <;> rfl)

instance [Finite (Pin α)] [Ready α] : Ready (Option α) := by
  constructor
  have h : Gates (fun p : (Pin (Option α) → Bool) × (Prop × Prop) =>
      let q := updated α (fun i => p.1 (some i)) (True, True)
      (p.2.1 ∧ (if p.1 none then q.1 else q.2), p.2.2 ∧ p.1 none = false ∧ q.2))
      (1024 * width (Option α)) := by
    wire; simp only [tally_zero]; oom
  apply h.congr
  rintro ⟨u, p⟩
  have hz : (∀ i, u i = false) ↔ u none = false ∧ ∀ i, u (some i) = false :=
    ⟨fun h => ⟨h _, fun _ => h _⟩, fun h => fun | none => h.1 | some i => h.2 i⟩
  have hv : Valid (Option α) u ↔
      if u none then Valid α (fun i => u (some i)) else ∀ i, u (some i) = false := by
    constructor
    · rintro ⟨_ | a, rfl⟩
      · rw [ite_eq_right (by change false ≠ true; decide)]; intro; rfl
      · rw [ite_eq_left (by rfl)]; exact ⟨a, rfl⟩
    split
    · rename_i hn
      exact fun ⟨a, ha⟩ => ⟨some a, funext (fun | none => hn.symm | some i => congrFun ha i)⟩
    · rename_i hn
      simp only [Bool.not_eq_true] at hn
      exact fun h => ⟨none, funext (fun | none => hn.symm | some i => (h i).symm)⟩
  simp only [updated, true_and, hz, hv]

end Option

/-- Decode a promised valid string. -/
def decoded (α : Type) [Bus α] (u : Pin α → Bool) (h : Valid α u) : α :=
  h.choose

lemma send_decoded (u : Pin α → Bool) (h : Valid α u) :
    send (decoded α u h) = u := h.choose_spec

@[wire_rule] lemma Cost.decoded_wire (x : σ → Pin α → Bool)
    (hv : ∀ s, Valid α (x s)) (h : Cost D x k) :
    Cost D (fun s => decoded α (x s) (hv s)) k := by
  rwa [← cost_send, show (fun s => send (decoded α (x s) (hv s))) = x
    from funext (fun _ => send_decoded ..)]

/-- Decode if valid. -/
def decode? (α : Type) [Bus α] (u : Pin α → Bool) : Option α :=
  open scoped Classical in
  if h : Valid α u then some (decoded α u h) else none

lemma decode_eq (u : Pin α → Bool) (a : α) :
    decode? α u = some a ↔ u = send a := by
  unfold decode?
  split
  · rw [Option.some.injEq, ← Bus.inj.eq_iff, send_decoded]
  · rename_i h; exact iff_of_false (by simp) (by rintro rfl; exact h ⟨a, rfl⟩)

@[wire_rule] lemma Gates.decode [Ready α] [Finite (Pin α)] :
    Gates (decode? α) (2048 * (1 + width α)) := by
  unfold decode?
  wire; oom

end OAI.NumberTheory.HeckeWeil.Flats
