module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Tactic

/-!
# Basic circuit cost rules

Boolean and Prop logic; operations with pins; arrays; branches; loops.
Besides the usual Boolean identities, use semantic arguments freely (`Cost.congr`
etc.). For branching with a branch hypothesis we use the ability to extend
circuits computed on a promise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

attribute [wire_rule] Cost.pair Cost.fst Cost.snd
attribute [wire_rule 100000] Cost.eval

variable {σ τ ι α β : Type} {D : Deck σ} {k l m : ℕ}

@[wire_rule 1] lemma Cost.lam [Finite ι] {A : ι → Type} [∀ i, Bus (A i)]
    {x : σ → ∀ i, A i} {ks : ι → ℕ}
    (h : ∀ i, Cost D (fun s => x s i) (ks i)) :
    Cost D (fun s i => x s i) (tally ks) :=
  Cost.pi' x ks h

@[implicit_reducible] def Bus.induce [Bus β] (f : α → β) (hf : Function.Injective f) : Bus α where
  Pin := Pin β
  send a := send (f a)
  inj := Bus.inj.comp hf

@[implicit_reducible] def Bus.equiv [Bus β] (e : α ≃ β) : Bus α :=
  induce _ e.injective

@[implicit_reducible] def Bus.trivial (α : Type) [Subsingleton α] : Bus α where
  Pin := Empty
  send _ := Empty.elim
  inj _ _ _ := Subsingleton.elim ..

instance : Bus Unit := Bus.trivial Unit
instance : Finite (Pin Unit) := inferInstanceAs (Finite Empty)

@[oom_hint] lemma width_unit : width Unit = 0 :=
  show Nat.card Empty = 0 by simp

instance : Bus Bool where
  Pin := Unit
  send x _ := x
  inj _ _ h := congrFun h ()

instance : Finite (Pin Bool) := inferInstanceAs (Finite Unit)

@[oom_hint] lemma width_bool : width Bool = 1 :=
  show Nat.card Unit = 1 by simp

lemma signals_bool (b : σ → Bool) : signals b = {b} :=
  Set.ext fun _ => ⟨by rintro ⟨i, rfl⟩; rfl, by rintro rfl; exact ⟨(), rfl⟩⟩

lemma signals_bits (b : σ → ι → Bool) :
    signals b = Set.range fun i s => b s i :=
  Set.ext fun _ => ⟨by rintro ⟨⟨i, _⟩, rfl⟩; exact ⟨i, rfl⟩,
    by rintro ⟨i, rfl⟩; exact ⟨⟨i, ()⟩, rfl⟩⟩

lemma signals_send [Bus α] (x : σ → α) :
    signals (fun s => send (x s)) = signals x :=
  signals_bits _

lemma cost_send [Bus α] (x : σ → α) :
    Cost D (fun s => send (x s)) k ↔ Cost D x k := by rw [Cost, signals_send]; rfl

@[wire_rule] lemma Cost.send_wire [Bus α] {x : σ → α} (h : Cost D x k) :
    Cost D (fun s => send (x s)) k := (cost_send x).mpr h

lemma Cost.zero_bool {x : σ → Bool} :
    Cost D x 0 ↔ x ∈ D.wires.free := by
  rw [Cost, signals_bool]
  exact ⟨fun h => h.zero rfl, fun h => .free (Set.singleton_subset_iff.mpr h)⟩

lemma Gates.binary (f : Bool → Bool → Bool) :
    Gates (fun p : Bool × Bool => f p.1 p.2) 1 := by
  rw [Gates, Cost, signals_bool]
  exact Makes.of_op (.compute f (.inl ⟨Sum.inl (), rfl⟩) (.inl ⟨Sum.inr (), rfl⟩))

lemma Gates.unary (f : Bool → Bool) : Gates f 1 := by
  rw [Gates, Cost, signals_bool]
  exact Makes.of_op (.compute (fun x _ => f x) (.inl ⟨(), rfl⟩) (.inl ⟨(), rfl⟩))

lemma Cost.shiftBit {x : σ → Bool} {n : σ → σ} (h : Cost D x k) (hn : n ∈ D.moves) :
    Cost D (fun s => x (n s)) (k + 1) := by
  apply h.bind
  rw [Cost, signals_bool]
  exact Makes.of_op (.shift hn (.inl (.inr ⟨(), rfl⟩)))

section
open scoped Classical

instance : Bus Prop :=
  Bus.induce (fun p => decide p) (by intro p q h; simpa using h)

instance : Finite (Pin Prop) := inferInstanceAs (Finite Unit)

@[oom_hint] lemma width_prop : width Prop = 1 := width_bool

lemma Gates.binProp (f : Prop → Prop → Prop) :
    Gates (fun p : Prop × Prop => f p.1 p.2) 1 := by
  change Cost _ (fun p : Prop × Prop => decide (f p.1 p.2)) _
  have h := Gates.binary (fun b c => decide (f b c))
  have z : Cost (.own (Prop × Prop)) (fun p => (decide p.1, decide p.2)) 0 :=
    Cost.own (Prop × Prop)
  exact (z.map h).congr (by simp)

lemma Gates.unProp (f : Prop → Prop) : Gates f 1 := by
  have z : Cost (.own Prop) (fun p => (p, p)) 0 := by wire; oom
  exact z.map (Gates.binProp (fun x _ => f x))

end

@[wire_rule] lemma Cost.decide_wire (p : σ → Prop) [∀ s, Decidable (p s)] (h : Cost D p k) :
    Cost D (fun s => decide (p s)) k := by
  have g : Cost D (fun s => send (p s) ()) k := h
  refine g.congr ?_
  intro s; change @decide _ (Classical.propDecidable _) = _; congr

@[wire_rule 5000] lemma Gates.true_eq : Gates (fun b : Bool => b = true) 0 := by
  classical
  change Cost _ (fun b => @decide (b = true) (Classical.propDecidable _)) _
  exact (Cost.own Bool).congr (by simp)

@[wire_rule 100] lemma Gates.andBool :
    Gates (fun p : Bool × Bool => (p.1 && p.2)) 1 :=
  Gates.binary (fun x y => (x && y))

@[wire_rule 100] lemma Gates.orBool :
    Gates (fun p : Bool × Bool => (p.1 || p.2)) 1 :=
  Gates.binary (fun x y => (x || y))

@[wire_rule 100] lemma Gates.xorBool :
    Gates (fun p : Bool × Bool => xor p.1 p.2) 1 :=
  Gates.binary (fun x y => xor x y)

@[wire_rule 100] lemma Gates.beqBool :
    Gates (fun p : Bool × Bool => (p.1 == p.2)) 1 :=
  Gates.binary (fun x y => (x == y))

@[wire_rule 100] lemma Gates.bneBool :
    Gates (fun p : Bool × Bool => (p.1 != p.2)) 1 :=
  Gates.binary (fun x y => (x != y))

@[wire_rule 100] lemma Gates.andProp :
    Gates (fun p : Prop × Prop => (p.1 ∧ p.2)) 1 :=
  Gates.binProp (fun x y => (x ∧ y))

@[wire_rule 100] lemma Gates.orProp :
    Gates (fun p : Prop × Prop => (p.1 ∨ p.2)) 1 :=
  Gates.binProp (fun x y => (x ∨ y))

@[wire_rule 100] lemma Gates.iffProp :
    Gates (fun p : Prop × Prop => (p.1 ↔ p.2)) 1 :=
  Gates.binProp (fun x y => (x ↔ y))

@[wire_rule 100] lemma Gates.impProp :
    Gates (fun p : Prop × Prop => (p.1 → p.2)) 1 :=
  Gates.binProp (fun x y => (x → y))

@[wire_rule] lemma Gates.notBool : Gates (fun x : Bool => !x) 1 :=
  Gates.unary _

@[wire_rule] lemma Gates.notProp : Gates (fun p : Prop => ¬p) 1 :=
  Gates.unProp _

attribute [wire_rule] id Function.comp

section Pins
variable [Bus α]

lemma Cost.zero_send {x : σ → α}
    (h : ∀ i, Cost D (fun s => send (x s) i) 0) :
    Cost D x 0 :=
  Makes.free (by rintro _ ⟨i, rfl⟩; exact Cost.zero_bool.mp (h i))

lemma Cost.pins [Finite (Pin α)] {x : σ → α}
    (h : ∀ i, Cost D (fun s => send (x s) i) k) :
    Cost D x (width α * k) := by
  cases nonempty_fintype (Pin α)
  rw [← cost_send]
  exact (Cost.pi h).le (by simp [width, Nat.card_eq_fintype_card])

lemma Cost.shift {x : σ → α} [Finite (Pin α)] {n : σ → σ}
    (h : Cost D x k) (hn : n ∈ D.moves) :
    Cost D (fun s => x (n s)) (k + width α) := by
  apply h.bind
  rw [← mul_one (width α)]
  apply pins
  intro i
  exact ((Cost.last D x).send_wire.eval i).shiftBit hn

end Pins

/-- Bound for a sequence of states. -/
lemma Cost.loop {n : ℕ} [Bus α] (x : σ → Fin (n + 1) → α) {ks : Fin n → ℕ}
    (h : Cost D (fun s => x s 0) k)
    (g : ∀ i, Cost (D.add (fun s => x s i.castSucc)) (fun s => x s i.succ) (ks i)) :
    Cost D x (k + ∑ i, ks i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    apply h.makes.restrict
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain rfl : i = 0 := by omega
    exact ⟨j, rfl⟩
  | succ n ih =>
    let y s (i : Fin (n + 1)) := x s i.castSucc
    have hy := ih y (ks := fun i => ks i.castSucc) h (fun i => g _)
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    apply hy.bind
    have hl : Cost (D.add y) (fun s => x s (Fin.last _)) (ks (Fin.last n)) := by
      apply (g (Fin.last n)).makes.weaken
      rintro z (hz | ⟨j, rfl⟩)
      · exact .inl hz
      · exact .inr ⟨⟨Fin.last n, j⟩, rfl⟩
    refine (hl.makes.pass (U := signals y) Set.subset_union_right).restrict ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => exact .inr ⟨j, rfl⟩
    | cast i => exact .inl ⟨⟨i, j⟩, rfl⟩

/-- Sequential loop returning all states, including initial. -/
def run (n : ℕ) (init : α) (step : Fin n → α → α) : Fin (n + 1) → α :=
  Fin.induction init step

lemma run_zero (n) (init : α) (step : Fin n → α → α) :
    run n init step 0 = init := by simp [run]

lemma run_succ {n} (init : α) (step : Fin n → α → α) (i : Fin n) :
    run n init step i.succ = step i (run n init step i.castSucc) := by simp [run]

@[wire_rule] lemma Cost.run_wire [Bus α] {n} (init : σ → α)
    (step : σ → Fin n → α → α) {ks : Fin n → ℕ}
    (h : Cost D init k)
    (g : ∀ i : Fin n, Cost
      (D.add (fun s => run n (init s) (step s) i.castSucc))
      (fun s => step s i (run n (init s) (step s) i.castSucc)) (ks i)) :
    Cost D (fun s => run n (init s) (step s)) (k + ∑ i, ks i) :=
  loop _ (h.congr (fun _ => (run_zero ..).symm))
    (fun i => (g i).congr (fun _ => (run_succ ..).symm))

section Quant

lemma Gates.allFin [Finite ι] :
    Gates (fun x : ι → Prop => ∀ i, x i) (Nat.card ι) := by
  classical
  cases nonempty_fintype ι
  have H (s : Finset ι) : Gates (fun x : ι → Prop => ∀ i ∈ s, x i) s.card := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty]
      wire; oom
    | @insert i s hi ih =>
      simp only [Finset.forall_mem_insert, Finset.card_insert_of_notMem hi]
      let z : Cost (.own (ι → Prop)) (fun x => ∀ i ∈ s, x i) s.card := ih
      wire [z]; oom
  simpa [Nat.card_eq_fintype_card] using H Finset.univ

attribute [wire_rule] Gates.allFin

@[wire_rule] lemma Gates.existsFin [Finite ι] :
    Gates (fun x : ι → Prop => ∃ i, x i) (4 * (1 + Nat.card ι)) := by
  have h : Gates (fun x : ι → Prop => ¬∀ i, ¬x i) (4 * (1 + Nat.card ι)) := by wire; oom
  exact h.congr (by simp)

end Quant

section Eq

@[wire_rule 1] lemma Gates.eq_pin [Bus α] [Finite (Pin α)] :
    Gates (fun p : α × α => p.1 = p.2) (2 * width α) := by
  have be : Gates (fun p : Bool × Bool => p.1 = p.2) 1 := by
    classical
    exact Gates.binary (fun x y => @decide (x = y) (Classical.propDecidable _))
  have h : Gates (fun p : α × α => ∀ i, send p.1 i = send p.2 i) (2 * width α) := by
    wire [be]; unfold width; oom
  exact h.congr (fun _ => propext (funext_iff.symm.trans Bus.inj.eq_iff))

attribute [wire_rule] Ne
end Eq

section Branch
variable [Bus α] {p : σ → Prop} [∀ s, Decidable (p s)] {x y : σ → α}

lemma Gates.itePin [Finite (Pin α)] :
    Gates (fun u : Prop × α × α =>
      @ite _ u.1 (Classical.propDecidable _) u.2.1 u.2.2) (4 * width α) := by
  classical
  rw [mul_comm]
  apply Cost.pins
  intro i
  have h : Gates (fun u : Prop × α × α =>
      decide u.1 && send u.2.1 i || !decide u.1 && send u.2.2 i) 4 := by
    wire; oom
  exact Cost.congr h (by intro u; split <;> simp_all)

@[wire_rule 1] lemma Cost.itePin [Finite (Pin α)]
    (hp : Cost D p k) (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if p s then x s else y s) (k + (l + m) + 4 * width α) :=
  ((hp.pair (hx.pair hy)).map Gates.itePin).congr (by intro s; congr)

-- Even with a promise on inputs we get some outputs when the promise
-- is broken; thus pay as usual for computing both branches then mux.
lemma Cost.extend_send (f : τ → σ) (x : τ → α)
    (h : Cost (D.pull f) x k) :
    ∃ u : σ → Pin α → Bool, Cost D u k ∧ ∀ t, u (f t) = send (x t) := by
  obtain ⟨S, hS, hx⟩ := h.extend
  have hbit i := hx (Set.mem_range_self i)
  choose z hz he using hbit
  refine ⟨fun s i => z i s, hS.restrict ?_, fun t => funext fun i => congrFun (he i) t⟩
  rw [signals_bits]
  rintro _ ⟨i, rfl⟩; exact hz _

@[wire_rule 1] lemma Cost.ditePin [Finite (Pin α)]
    (a : (s : σ) → p s → α) (b : (s : σ) → ¬p s → α)
    (hp : Cost D p k)
    (ha : Cost (D.pull Subtype.val) (fun t : {s // p s} => a t.1 t.2) l)
    (hb : Cost (D.pull Subtype.val) (fun t : {s // ¬p s} => b t.1 t.2) m) :
    Cost D (fun s => dite (p s) (a s) (b s)) (k + (l + m) + 4 * width α) := by
  obtain ⟨u, hu, he⟩ := ha.extend_send
  obtain ⟨v, hv, hf⟩ := hb.extend_send
  have h := Cost.itePin hp hu hv
  rw [width_fun, width_bool, mul_one] at h
  rw [← cost_send]
  exact h.congr (by
    intro s
    split <;> rename_i hs
    · exact he ⟨_, hs⟩
    · exact hf ⟨_, hs⟩)

-- For static condition, only pay for one branch.
@[wire_rule 100000] lemma Cost.static (q : Prop) [Decidable q]
    (hx : Cost D x l) (hy : Cost D y m) :
    Cost D (fun s => if q then x s else y s) (if q then l else m) := by
  by_cases h : q <;> simp only [h, ite_true, ite_false] <;> assumption

@[wire_rule 100000] lemma Cost.staticD (q : Prop) [Decidable q]
    (a : σ → q → α) (b : σ → ¬q → α) (ka : q → ℕ) (kb : ¬q → ℕ)
    (ha : ∀ h, Cost D (fun s => a s h) (ka h))
    (hb : ∀ h, Cost D (fun s => b s h) (kb h)) :
    Cost D (fun s => dite q (a s) (b s)) (dite q ka kb) := by
  by_cases h : q
  · simpa [h] using ha h
  · simpa [h] using hb h

@[oom_hint] theorem dite_up (q : Prop) [Decidable q] (ka : q → ℕ) (kb : ¬q → ℕ) :
    dite q ka kb ≤ max (peak fun h : PLift q => ka h.down)
      (peak fun h : PLift (¬q) => kb h.down) := by
  by_cases h : q
  · rw [dite_eq_left h]
    exact (le_peak (fun p : PLift q => ka p.down) ⟨h⟩).trans (le_max_left ..)
  · rw [dite_eq_right h]
    exact (le_peak (fun p : PLift (¬q) => kb p.down) ⟨h⟩).trans (le_max_right ..)

end Branch

section Read
variable [Bus α] [Bus ι] [Finite (Pin α)] [Finite ι] [Finite (Pin ι)]

-- Dynamic array indexing. Share the expansion of the address, then it's
-- linear in the array width.
lemma Gates.read :
    Gates (fun p : (ι → α) × ι => p.1 p.2)
      (64 * (1 + Nat.card ι) * (width α + width ι)) := by
  classical
  rw [Gates, ← cost_send]
  have h : Gates (fun p : (ι → α) × ι =>
      let q := fun i => i = p.2
      fun j => decide (∃ i, q i ∧ send (p.1 i) j = true))
      (64 * (1 + Nat.card ι) * (width α + width ι)) := by
    wire; unfold width; oom
  exact Cost.congr h (by simp)

@[wire_rule 0] lemma Cost.read {x : σ → ι → α} {i : σ → ι}
    (hx : Cost D x k) (hi : Cost D i l) :
    Cost D (fun s => x s (i s))
      (k + l + 64 * (1 + Nat.card ι) * (width α + width ι)) :=
  (hx.pair hi).map Gates.read

end Read

@[oom_hint] lemma card_pin [Bus α] : Nat.card (Pin α) = width α := rfl

end OAI.NumberTheory.HeckeWeil.Flats
