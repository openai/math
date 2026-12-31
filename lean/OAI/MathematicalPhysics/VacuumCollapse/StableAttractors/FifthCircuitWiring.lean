module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
import Mathlib.Data.Multiset.Pairwise

/-!
# Circuit composition

Internal closure rules for wiring, flow and address allocation.
For their use see `Circuit.Build`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Fifth

theorem Zone.Sub.refl (z : Zone) : z.Sub z := by cases z <;> simp [Zone.Sub]

theorem Zone.Sub.trans {u v w : Zone} (hu : u.Sub v) (hv : v.Sub w) : u.Sub w := by
  cases u with
  | bank => trivial
  | dac =>
    intro he
    subst w
    cases v
    · exact hu rfl
    · exact hv rfl
    · cases hv
    · obtain ⟨_, h⟩ := hv; cases h
  | bus =>
    change v = _ at hu
    subst v; exact hv
  | send _ =>
    obtain ⟨_, rfl⟩ := hu; exact hv

namespace Gate

variable {g : Gate} {s : Socket} {a : Addr}

theorem mem_take : s ∈ g.take ↔ ∃ i ∈ g.ins, g.consumes i = s := Multiset.mem_map

theorem mem_give : s ∈ g.give ↔ ∃ i ∈ g.links, g.sends i = s := Multiset.mem_map

theorem consumes_mem (h : a ∈ g.ins) : g.consumes a ∈ g.take :=
  mem_take.mpr ⟨_, h, rfl⟩

theorem sends_mem (h : a ∈ g.links) : g.sends a ∈ g.give :=
  mem_give.mpr ⟨_, h, rfl⟩

theorem mem_links :
    a ∈ g.links ↔ a ∈ g.outs ∧ g.emits a = .link (g.sends a) (g.shift a) := Finset.mem_filter

end Gate

namespace Layout

variable {l : Layout} {g : Gate} {s : Socket} {a : Addr}

theorem mem_takes : s ∈ l.takes ↔ ∃ g ∈ l, s ∈ g.take := Multiset.mem_bind

theorem mem_gives : s ∈ l.gives ↔ ∃ g ∈ l, s ∈ g.give := Multiset.mem_bind

theorem consumes_mem (hg : g ∈ l) (ha : a ∈ g.ins) : g.consumes a ∈ l.takes :=
  mem_takes.mpr ⟨_, hg, Gate.consumes_mem ha⟩

theorem sends_mem (hg : g ∈ l) (ha : a ∈ g.links) : g.sends a ∈ l.gives :=
  mem_gives.mpr ⟨_, hg, Gate.sends_mem ha⟩

private theorem uniq {α β γ : Type*} (keys : α → Multiset β) (f : α → β → γ)
    {ms : Multiset α} {x x' : α} {y y' : β}
    (h : (ms.bind (fun x => (keys x).map (f x))).Nodup)
    (hx : x ∈ ms) (hy : y ∈ keys x) (hx' : x' ∈ ms) (hy' : y' ∈ keys x')
    (he : f x y = f x' y') : x = x' ∧ y = y' := by
  rw [Multiset.nodup_bind] at h
  have : x = x' := by
    by_contra hn
    exact Multiset.disjoint_left.mp (h.2.forall hx hx' hn)
      (Multiset.mem_map.mpr ⟨_, hy, he⟩)
      (Multiset.mem_map.mpr ⟨_, hy', rfl⟩)
  cases this
  exact ⟨rfl, Multiset.inj_on_of_nodup_map (h.1 _ hx) _ hy _ hy' he⟩

theorem get_spec {t : Addr} (ht : t ∈ l.board.gates) :
    l.get t ∈ l ∧ (l.get t).addr = t := by
  obtain ⟨_, hg, h⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ht)
  exact Classical.epsilon_spec (p := fun g : Gate => g ∈ l ∧ g.addr = t) ⟨_, hg, h⟩

theorem addr_mem (h : g ∈ l) : g.addr ∈ l.board.gates :=
  Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨_, h, rfl⟩)

theorem recv_spec (hs : s ∈ l.takes) :
    (l.recv s).1 ∈ l ∧ (l.recv s).2 ∈ (l.recv s).1.ins ∧
      (l.recv s).1.consumes (l.recv s).2 = s := by
  obtain ⟨g, hg, h⟩ := mem_takes.mp hs
  obtain ⟨a, ha, h⟩ := Gate.mem_take.mp h
  exact Classical.epsilon_spec (p := fun p : Gate × Addr =>
    p.1 ∈ l ∧ p.2 ∈ p.1.ins ∧ p.1.consumes p.2 = s) ⟨⟨g, a⟩, hg, ha, h⟩

theorem send_spec (hs : s ∈ l.gives) :
    (l.send s).1 ∈ l ∧ (l.send s).2 ∈ (l.send s).1.links ∧
      (l.send s).1.sends (l.send s).2 = s := by
  obtain ⟨g, hg, h⟩ := mem_gives.mp hs
  obtain ⟨a, ha, h⟩ := Gate.mem_give.mp h
  exact Classical.epsilon_spec (p := fun p : Gate × Addr =>
    p.1 ∈ l ∧ p.2 ∈ p.1.links ∧ p.1.sends p.2 = s) ⟨⟨g, a⟩, hg, ha, h⟩

namespace Wired

variable (w : l.Wired) {g' : Gate} {a' : Addr}
include w

theorem consumes_uniq (hg : g ∈ l) (ha : a ∈ g.ins) (hg' : g' ∈ l) (ha' : a' ∈ g'.ins)
    (he : g.consumes a = g'.consumes a') : g = g' ∧ a = a' :=
  uniq (ms := l) (fun g : Gate => g.ins.val) Gate.consumes
    (show l.takes.Nodup from w.balance ▸ w.nodup) hg ha hg' ha' he

theorem sends_uniq (hg : g ∈ l) (ha : a ∈ g.links) (hg' : g' ∈ l) (ha' : a' ∈ g'.links)
    (he : g.sends a = g'.sends a') : g = g' ∧ a = a' :=
  uniq (ms := l) (fun g : Gate => g.links.val) Gate.sends w.nodup hg ha hg' ha' he

theorem get_addr (hg : g ∈ l) : l.get g.addr = g := by
  obtain ⟨hg', he⟩ := get_spec (addr_mem hg)
  exact Multiset.inj_on_of_nodup_map w.addr _ hg' _ hg he

theorem recv_consumes (hg : g ∈ l) (ha : a ∈ g.ins) : l.recv (g.consumes a) = (g, a) := by
  obtain ⟨hg', ha', he⟩ := recv_spec (consumes_mem hg ha)
  exact Prod.ext_iff.mpr (w.consumes_uniq hg' ha' hg ha he)

theorem send_sends (hg : g ∈ l) (ha : a ∈ g.links) : l.send (g.sends a) = (g, a) := by
  obtain ⟨hg', ha', he⟩ := send_spec (sends_mem hg ha)
  exact Prod.ext_iff.mpr (w.sends_uniq hg' ha' hg ha he)

end Wired
end Layout

end Fifth
end

section
namespace Addr

variable {ι : Type*} [Encodable ι] (r : Addr)

theorem self_mem_tree : r ∈ r.tree := List.suffix_refl r

theorem branch_tree (k : ℕ) : tree (k :: r) ⊆ r.tree :=
  fun _ h => (List.suffix_cons k r).trans h

theorem slots_tree : r.slots ⊆ r.tree := r.branch_tree 0

theorem slot_mem (i : ι) : r.slot i ∈ r.slots := List.suffix_cons _ _

theorem slot_injective : Function.Injective (r.slot (ι := ι)) :=
  fun _ _ h => Encodable.encode_injective (List.cons.inj h).1

theorem child_tree (i : ι) : (r.child i).tree ⊆ r.tree :=
  (branch_tree (1 :: r) _).trans (r.branch_tree 1)

theorem disjoint_branch {i j : ℕ} (h : i ≠ j) :
    Disjoint (tree (i :: r)) (tree (j :: r)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hxy⟩
  have he : x ++ [i] = y ++ [j] :=
    List.append_cancel_right (bs := r) (by simpa using hxy.symm)
  apply h
  simpa using congrArg List.getLast? he

theorem disjoint_child {i j : ι} (h : i ≠ j) :
    Disjoint (r.child i).tree (r.child j).tree :=
  disjoint_branch _ (Encodable.encode_injective.ne h)

theorem disjoint_slots_child (i : ι) : Disjoint r.slots (r.child i).tree :=
  (r.disjoint_branch (by decide : 0 ≠ 1)).mono_right (branch_tree _ _)

end Addr
end

namespace Fifth

variable {r : Set Addr} {xs ys : Multiset Socket} {l : Layout}

namespace Wiring

theorem closed (w : Wiring r 0 0 l) : l.Wired where
  addr := w.addr
  balance := w.takes.trans w.gives.symm
  nodup := by rw [w.gives, add_zero]; exact w.nodup

theorem of_hidden (hs : Multiset Socket)
    (addr : (l.map Gate.addr).Nodup) (gates : ∀ g ∈ l, g.addr ∈ r)
    (takes : l.takes = hs + xs) (gives : l.gives = hs + ys)
    (nodup : hs.Nodup) (slots : ∀ s ∈ hs, s.id ∈ r) : Wiring r xs ys l := by
  have eh : l.hidden ys = hs := by rw [Layout.hidden, gives, add_tsub_cancel_right]
  subst hs
  exact ⟨addr, gates, takes, gives, nodup, slots⟩

theorem singleton (g : Gate) (hg : g.addr ∈ r) : Wiring r g.take g.give {g} := by
  apply of_hidden 0
  · simp
  · simpa using hg
  · simp [Layout.takes]
  · simp [Layout.gives]
  · simp
  · simp

section

variable {ι : Type*} {ids : Finset ι} {block : ι → Layout}

private theorem total {α} (f : Gate → Multiset α)
    (hidden boundary : ι → Multiset α) (join outside : Multiset α)
    (hw : ∀ i ∈ ids, (block i).bind f = hidden i + boundary i)
    (h : ∑ i ∈ ids, boundary i = join + outside) :
    (∑ i ∈ ids, block i).bind f = (∑ i ∈ ids, hidden i) + join + outside := by
  rw [add_assoc, ← h, ← Finset.sum_add_distrib]
  exact Multiset.bind_assoc.trans (Finset.sum_congr rfl hw)

/-- Parallel composition, with matching of the joined sockets. -/
theorem fold [Encodable ι] {base : Addr} {inputs outputs : ι → Multiset Socket}
    (hw : ∀ i ∈ ids, Wiring (base.child i).tree (inputs i) (outputs i) (block i))
    (join : Multiset Socket)
    (hi : ∑ i ∈ ids, inputs i = join + xs)
    (ho : ∑ i ∈ ids, outputs i = join + ys)
    (hn : join.Nodup)
    (hs : ∀ s ∈ join, s.id ∈ base.slots) :
    Wiring base.tree xs ys (∑ i ∈ ids, block i) ∧
      (∑ i ∈ ids, block i).hidden ys = (∑ i ∈ ids, (block i).hidden (outputs i)) + join := by
  let hidden i := (block i).hidden (outputs i)
  have gives := total Gate.give hidden outputs join ys (fun i h => (hw i h).gives) ho
  refine ⟨?_, by unfold Layout.hidden Layout.gives; rw [gives, add_tsub_cancel_right]; rfl⟩
  refine of_hidden _ ?_ ?_
    (total Gate.take hidden inputs join xs (fun i h => (hw i h).takes) hi) gives ?_ ?_
  · change ((ids.val.bind block).map Gate.addr).Nodup
    rw [Multiset.map_bind, Multiset.nodup_bind]
    refine ⟨fun i h => (hw i h).addr, ids.2.pairwise ?_⟩
    intro i hi j hj hn
    apply Multiset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨g, hg, he⟩ := Multiset.mem_map.mp ha
    obtain ⟨g', hg', he'⟩ := Multiset.mem_map.mp ha'
    exact Set.disjoint_left.mp (base.disjoint_child hn)
      (he ▸ (hw i hi).gates _ hg : a ∈ _) (he' ▸ (hw j hj).gates _ hg')
  · intro g hg
    obtain ⟨i, hi, hg⟩ := Multiset.mem_sum.mp hg
    exact base.child_tree i ((hw _ hi).gates _ hg)
  · rw [Multiset.nodup_add]
    refine ⟨Multiset.nodup_bind.mpr ⟨fun i h => (hw i h).nodup, ids.2.pairwise ?_⟩, hn, ?_⟩
    · intro i hi j hj hn
      exact Multiset.disjoint_left.mpr fun h h' =>
        Set.disjoint_left.mp (base.disjoint_child hn)
          ((hw _ hi).slots _ h) ((hw _ hj).slots _ h')
    · rw [Multiset.disjoint_left]
      intro s h h'
      obtain ⟨i, hi, h⟩ := Multiset.mem_sum.mp h
      exact Set.disjoint_left.mp (base.disjoint_slots_child i)
        (hs _ h') ((hw _ hi).slots _ h)
  · intro s h
    rcases Multiset.mem_add.mp h with h | h
    · obtain ⟨i, hi, h⟩ := Multiset.mem_sum.mp h
      exact base.child_tree i ((hw _ hi).slots _ h)
    · exact base.slots_tree (hs _ h)

end

end Wiring

theorem Wiring.output (w : Wiring r xs ys l) {s} (hs : s ∈ ys) : s ∈ l.gives := by
  rw [w.gives]
  exact Multiset.mem_add.mpr (.inr hs)

theorem Wiring.input (w : Wiring r xs ys l) {s} (hs : s ∈ xs) : s ∈ l.takes := by
  rw [w.takes]
  exact Multiset.mem_add.mpr (.inr hs)

variable {n m : ℕ} {s : Socket}

namespace Ready

theorem start (h : s ∈ xs ∨ s.cut) : Ready xs l n s := by
  cases n with
  | zero => rwa [Ready]
  | succ _ => rw [Ready]; exact .inl h

theorem via {g : Gate} (hg : g ∈ l) (hs : s ∈ g.give) (h : ∀ t ∈ g.take, Ready xs l n t) :
    Ready xs l (n+1) s := by rw [Ready]; exact .inr ⟨_, hg, hs, h⟩

theorem next (h : Ready xs l n s) : Ready xs l (n+1) s := by
  induction n generalizing s with
  | zero => rw [Ready] at h; exact start h
  | succ n ih =>
    rw [Ready] at h
    rcases h with h | ⟨g, hg, hs, ht⟩
    · exact start h
    · exact via hg hs fun _ h => ih (ht _ h)

theorem mono (le : n ≤ m) (h : Ready xs l n s) : Ready xs l m s := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.next

theorem substitute {l' : Layout} (h : Ready ys l m s)
    (hl : l ⊆ l') (hy : ∀ t ∈ ys, Ready xs l' n t) :
    Ready xs l' (n+m) s := by
  have base (t : Socket) (ht : t ∈ ys ∨ t.cut) : Ready xs l' n t :=
    ht.elim (hy t) (fun hc => start (.inr hc))
  induction m generalizing s with
  | zero => rw [Ready] at h; exact base _ h
  | succ m ih =>
    rw [Ready] at h
    rcases h with h | ⟨g, hg, hs, ht⟩
    · exact (base _ h).mono (Nat.le_add_right ..)
    · exact via (hl hg) hs fun _ h => ih (ht _ h)

end Ready

namespace Flow

theorem mono (f : Flow xs n l) (le : n ≤ m) : Flow xs m l :=
  fun _ hs => (f _ hs).mono le

theorem singleton (g : Gate) : Flow g.take 1 {g} := by
  intro s hs
  have : s ∈ g.give := by simpa [Layout.gives] using hs
  exact Ready.via (Multiset.mem_singleton.mpr rfl) this fun _ h => Ready.start (.inl h)

/-- Schedule each block after its inputs are ready. -/
theorem fold {ι : Type*} {ids : Finset ι} {block : ι → Layout}
    {inputs : ι → Multiset Socket} {depth : ι → ℕ}
    (hf : ∀ i ∈ ids, Flow (inputs i) (depth i) (block i))
    (time : ι → ℕ) (hte : ∀ i ∈ ids, time i + depth i ≤ n)
    (hfeed : ∀ i ∈ ids, ∀ t ∈ inputs i, t ∈ xs ∨ t.cut ∨
      ∃ j ∈ ids, time j < time i ∧ time j + depth j ≤ time i ∧ t ∈ (block j).gives) :
    Flow xs n (∑ i ∈ ids, block i) := by
  have all (k : ℕ) : ∀ i ∈ ids, time i < k → ∀ s ∈ (block i).gives,
      Ready xs (∑ i ∈ ids, block i) (time i + depth i) s := by
    induction k with
    | zero => intro i _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro i hi ht s hs
      refine (hf i hi s hs).substitute (fun _ h => Multiset.mem_sum.mpr ⟨i, hi, h⟩) ?_
      intro t h
      rcases hfeed i hi t h with h | h | ⟨j, hj, hlt, hle, h⟩
      · exact Ready.start (.inl h)
      · exact Ready.start (.inr h)
      · exact (ih j hj (lt_of_lt_of_le hlt (Nat.le_of_lt_succ ht)) _ h).mono hle
  intro s hs
  obtain ⟨g, hg, hs⟩ := Layout.mem_gives.mp hs
  obtain ⟨i, hi, hg⟩ := Multiset.mem_sum.mp hg
  exact (all _ i hi (Nat.lt_succ_self _) _ (Layout.mem_gives.mpr ⟨g, hg, hs⟩)).mono (hte i hi)

end Flow
end Fifth

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
