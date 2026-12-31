module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout.Need

/-!
# Free nodes

Syntactic pool of nodes. Each has countably many parents (each named
with a port) and prescribes constraints between them and a fresh block of
variables (the new node's ports). Tag and permission flag for later cloning.

We use the greatest activation satisfying a projection side condition:
activate only if every finite constraint is existentially feasible in
the previous context (any initial segment containing the parents).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout

open Set

structure Label (W : Field) where
  idx : Set ℕ
  rules : System W (idx ⊕ ℕ)

inductive Node (W : Field)
  | grow (L : Label W) (tag : ℕ) (allow : Bool) (port : L.idx → ℕ) (parent : L.idx → Node W)

abbrev Var (W : Field) := Node W × ℕ

variable {W : Field}

def Node.L : Node W → Label W | .grow l _ _ _ _ => l
def Node.tag : Node W → ℕ | .grow _ t _ _ _ => t
def Node.allow : Node W → Bool | .grow _ _ a _ _ => a

def Node.up : (n : Node W) → n.L.idx → Var W
  | .grow _ _ _ port parent => fun i => (parent i, port i)

def Node.make (L : Label W) (t : ℕ) (a : Bool) (p : L.idx → Var W) : Node W :=
  .grow L t a (Prod.snd ∘ p) (Prod.fst ∘ p)

theorem Node.eta (n : Node W) : make n.L n.tag n.allow n.up = n := by cases n; rfl

def Node.vars (n : Node W) : n.L.idx ⊕ ℕ → Var W :=
  Sum.elim n.up (Prod.mk n)

def Ready (s : Set (Node W)) (n : Node W) :=
  ∀ i, (n.up i).1 ∈ s

def Base (s : Set (Node W)) :=
  ∀ ⦃n⦄, n ∈ s → Ready s n

variable {s t : Set (Node W)} {n : Node W}

theorem Ready.mono (h : Ready s n) (le : s ⊆ t) : Ready t n :=
  fun i => le (h i)

theorem base_empty : Base (∅ : Set (Node W)) := fun _ h => h.elim
theorem base_univ : Base (univ : Set (Node W)) := fun _ _ _ => trivial

theorem Base.insert (h : Base s) (r : Ready s n) : Base (insert n s) :=
  fun _ hx => Ready.mono ((mem_insert_iff.mp hx).elim (fun e => e ▸ r) (fun h' => h h'))
    (subset_insert _ _)

theorem Base.sUnion (S : Set (Set (Node W))) (h : ∀ s ∈ S, Base s) :
    Base (⋃₀ S) := by
  rintro _ ⟨s,hs,hx⟩
  exact (h s hs hx).mono (subset_sUnion_of_mem hs)

theorem all_ready (s : Set (Node W)) (h : ∀ n, Ready s n → n ∈ s) : s = univ := by
  apply eq_univ_iff_forall.mpr
  intro n
  induction n with
  | grow _ _ _ _ _ ih => exact h _ ih

def vars (s : Set (Node W)) : Set (Var W) := Prod.fst ⁻¹' s

def rules (active s : Set (Node W)) : Set (Obs W (Var W)) :=
  {A | ∃ n ∈ s, n ∈ active ∧ ∃ B ∈ n.L.rules.basis, A = B.sub n.vars}

theorem rules_mono {a b : Set (Node W)} (ha : a ⊆ b) (le : s ⊆ t) :
    rules a s ⊆ rules b t := by
  rintro _ ⟨n,h,r,k⟩
  exact ⟨n,le h,ha r,k⟩

def gate (a : Set (Node W)) : Set (Node W) :=
  {n | n.allow ∧ ∀ s, Base s → Ready s n →
    ∀ B ∈ n.L.rules.basis, Need (rules a s) (B.left.sub n.up)}

private theorem mono_gate : Monotone (@gate W) :=
  fun _ _ le _ h => ⟨h.1,fun _ hb r _ t => (h.2 _ hb r _ t).mono (rules_mono le Subset.rfl)⟩

def active : Set (Node W) := ⋃₀ {a | a ⊆ gate a}

theorem active_eq : active = gate (W := W) active := by
  have le : active ⊆ gate (W := W) active :=
    sUnion_subset fun a ha => Subset.trans ha (mono_gate (subset_sUnion_of_mem ha))
  exact le.antisymm (subset_sUnion_of_mem (show gate active ⊆ gate (gate active) from mono_gate le))

abbrev ctx (s : Set (Node W)) := rules active s
abbrev full (W : Field) := ctx (univ : Set (Node W))

theorem ctx_mono (le : s ⊆ t) : ctx s ⊆ ctx t :=
  rules_mono Subset.rfl le

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Sprout
