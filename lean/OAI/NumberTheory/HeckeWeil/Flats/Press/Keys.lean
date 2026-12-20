module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Tree

/-! Task dictionary namespaces. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable (c : Scale)

/-- Bits available within a slot. -/
@[oom_hint] def keyspace := c.p ^ ⌜500⌝

/-- Key allocation, a family per slot. -/
def slots : (Fin c.p × Bits (keyspace c)) ↪ c.TaskKey :=
  (Function.Embedding.nonempty_of_card_le (by
    rw [show Fintype.card c.TaskKey = 2 ^ c.keyBits by oom]
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    oom)).some

/-- Slot number by dictionary key. -/
def part : c.TaskKey → ℕ := Function.extend (slots c) (fun p => p.1.val) (fun _ => 0)

variable {c : Scale}

/-- Dictionary obligation that can be fulfilled within an interval of slots. -/
def Reserved (l h : ℕ) (P : c.Dictionary → Prop) : Prop :=
  l ≤ h ∧ ∃ d : c.Dictionary, ∀ e : c.Dictionary,
    (∀ i k, l ≤ part c k → part c k < h → e i k = d i k) → P e

namespace Reserved

variable {P Q : c.Dictionary → Prop} {l m h : ℕ}

lemma exists_dict (p : Reserved l h P) : ∃ d, P d :=
  p.2.imp fun d f => f d (fun _ _ _ _ => rfl)

lemma and (p : Reserved l m P) (q : Reserved m h Q) :
    Reserved l h (fun d => P d ∧ Q d) := by
  obtain ⟨a, d, hd⟩ := p
  obtain ⟨b, e, he⟩ := q
  refine ⟨a.trans b, fun i k => if part c k < m then d i k else e i k,
    fun f hf => ⟨hd f (fun i k s t => ?_), he f (fun i k s t => ?_)⟩⟩
  · exact (hf i k s (t.trans_le b)).trans (ite_eq_left t)
  · exact (hf i k (a.trans s) t).trans (ite_eq_right (not_lt_of_ge s))

end Reserved

/-- Do-nothing processor for inhabitation. -/
def emptyProcessor (c : Scale) : c.Processor :=
  ⟨default, fun _ => none, fun s _ => s, fun _ => 0⟩

/-- Fulfill a family of processor requirements with one slot. -/
lemma dedicate {A : Type} [Finite A] (P : A → c.Processor → Prop)
    (able : ∀ a, ∃ p, P a p) (small : Nat.clog 2 (Nat.card A) ≤ keyspace c)
    {n} (hn : n < c.p) :
    ∃ key : A → c.TaskKey, Reserved n (n + 1) fun d => ∀ a i, P a (d i (key a)) := by
  let := Fintype.ofFinite A
  choose proc hp using able
  obtain ⟨e⟩ : Nonempty (A ↪ Bits (keyspace c)) :=
    Function.Embedding.nonempty_of_card_le (by oom)
  let key (a : A) := slots c (⟨n, hn⟩, e a)
  have inj : Function.Injective key := fun _ _ h =>
    e.injective (Prod.mk.inj ((slots c).injective h)).2
  refine ⟨key, Nat.le_succ _, fun _ => Function.extend key proc (fun _ => emptyProcessor c),
    fun d hd a i => ?_⟩
  dsimp only at hd
  have v : part c (key a) = n := (slots c).injective.extend_apply ..
  rw [hd i _ v.ge (by omega), inj.extend_apply]
  exact hp _

end OAI.NumberTheory.HeckeWeil.Flats.Press
