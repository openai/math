module

public import OAI.Geometry.Langlands.EF.Currency.Pattern.Ledger
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.Currency.Soft

/-!
# A fixed-scale batch

A batch is a packet padded out for use as one of many rows.
Slot length is fixed; only a prefix is active.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template

abbrev Slot (n : ℕ) := Fin n → Bool

/-- All bits zero after an initial segment. -/
def Padded (k : ℕ) {n : ℕ} (x : Slot n) : Prop :=
  ∀ i, k ≤ i.val → x i = false

def resize (k : ℕ) {n : ℕ} (x : Slot n) : Slot k :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else false

section

variable {k n : ℕ}

lemma rewire_resize : Rewire (resize k (n := n)) := by
  refine .pi fun i => ?_
  unfold resize
  split
  · exact .eval _
  · exact .const _

lemma padded_of_le (h : n ≤ k) (x : Slot n) : Padded k x :=
  fun i hi => False.elim (Nat.not_le_of_lt i.isLt (h.trans hi))

lemma resize_resize {x : Slot n} (h : Padded k x) : resize n (resize k x) = x := by
  funext i
  unfold resize
  split
  · exact dite_eq_left i.isLt
  · exact (h i (by omega)).symm

lemma padded_resize (k : ℕ) (x : Slot n) : Padded n (resize k x) :=
  fun _ hi => dite_eq_right (not_lt.mpr hi)

end

variable {V D J : Type}

namespace Pattern

variable (p : Pattern V D J)

structure Ticket (U : ℕ) (ε : ℝ) (m : ℕ) where
  shift : Obar.Pair
  load : Links V J → ℕ
  fit : p.Fit U ε m shift load
  gates : Gates p.demand p.supply (scale m p.want) (fun _ => m*U)
  padded {a z} :
    ∏ᶠ v, gates.table v a (paired z) ≠ 0 → ∀ e, Padded (load e) (z e)

structure Batch (U : ℕ) (ε : ℝ) (m : ℕ) where
  ticket : BitVec m → p.Ticket U ε m
  identity (a) :
    Soft (fun i => (ticket i).shift) (wireId a) (fun i => (ticket i).gates.value a)

private def void [Finite V] [Nonempty V] (U : ℕ) (ε : ℝ) (m : ℕ) :
    p.Ticket U ε m where
  shift := 0
  load := fun _ => 0
  fit := p.fit_zero ..
  gates := {
    table := fun _ _ _ => 0
    bound := by simp
    agree := fun _ _ => rfl
  }
  padded := by
    intro _ _ h
    exact (FS.ne_of_prod_ne h (Classical.ofNonempty : V) rfl).elim

variable {p} {U m : ℕ} {ε : ℝ}

private lemma void_value [Finite V] [Nonempty V] (a) :
    (p.void U ε m).gates.value a = 0 := by
  by_contra h
  obtain ⟨_, e⟩ := FS.exists_ne_of_sum_ne h
  exact FS.ne_of_prod_ne e (Classical.ofNonempty : V) rfl

private lemma padded_ticket [Finite V] {o : Obar.Pair} {y : Links V J → ℕ}
    (hy : p.Fit U ε m o y) (g : Gates p.demand p.supply (scale m p.want) y) :
    ∃ t : p.Ticket U ε m, t.shift = o ∧ ∀ a, t.gates.value a = g.value a := by
  classical
  let y' := fun _ : Links V J => m * U
  -- Forcing padding at initial ends suffices.
  let ok v (z : Pegs y') := ∀ e, p.supply e false = v → Padded (y e) (z e false)
  let f : Gates p.demand p.supply (scale m p.want) y' := {
    table := fun v a z =>
      if ok v z then g.table v a (fun e b => resize _ (z e b)) else 0
    bound := by
      intro v a z
      split
      · exact g.bound ..
      · simp
    agree := by
      intro v a a' z z' h hz
      have : ok v z = ok v z' := by
        apply propext
        constructor <;> intro u e hv
        · rw [← hz _ _ hv]; exact u e hv
        · rw [hz _ _ hv]; exact u e hv
      simp only [this]
      split
      · exact g.agree h fun e b hv => congrArg _ (hz e b hv)
      · rfl
  }
  have pad (a z) (h : ∏ᶠ v, f.table v a (paired z) ≠ 0) (e) :
      Padded (y e) (z e) := by
    have t := FS.ne_of_prod_ne h (p.supply e false)
    simp only [f] at t
    split at t
    · rename_i hok; exact hok e rfl
    · exact (t rfl).elim
  refine ⟨⟨o, y, hy, f, pad _ _⟩, rfl, ?_⟩
  intro a
  let up : Strings y → Strings y' := fun z e => resize _ (z e)
  let down : Strings y' → Strings y := fun z e => resize _ (z e)
  have left (z) : down (up z) = z := funext fun e =>
    resize_resize (padded_of_le (hy.width e) _)
  have eq (z) :
      ∏ᶠ v, g.table v a (paired z) = ∏ᶠ v, f.table v a (paired (up z)) := by
    apply finprod_congr
    intro v
    have hok : ok v (paired (up z)) := fun e _ => padded_resize _ _
    simp only [f, ite_eq_left hok]
    change g.table v a _ = g.table v a (paired (down (up z)))
    rw [left]
  symm
  change g.value a = f.value a
  refine FS.sum_bij_inv (fun z _ => up z) (fun z _ => down z)
    (fun z _ => ⟨eq z, fun _ => left z⟩) ?_
  intro z h
  have right : up (down z) = z := funext fun e => resize_resize (pad a z h e)
  exact ⟨by rw [eq, right]; exact h, right⟩

def splitOffset (k : ℤ) : Obar.Pair := (k.toNat, (-k).toNat)

lemma level_splitOffset (k : ℤ) : level (splitOffset k) = k.natAbs := by
  simp only [level, splitOffset]
  omega

lemma batch_of_packet [Finite V] [Nonempty V]
    (t : Packet p.demand p.supply (scale m p.want))
    (ht : ∀ r ∈ t.records, p.Fit U ε m (splitOffset r.1) r.2)
    (hc : t.records.card ≤ 2^m) : Nonempty (p.Batch U ε m) := by
  choose tickets w h using fun r => padded_ticket (ht _ r.2) (t.gates r)
  let := Fintype.ofFinite (BitVec m)
  obtain ⟨e⟩ : Nonempty (t.records ↪ BitVec m) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, Bits.card, width_bitVec]
    exact hc
  refine ⟨⟨Function.extend e tickets (fun _ => p.void U ε m), fun a => ?_⟩⟩
  have orig : Soft (fun r : t.records => splitOffset r.val.1) (wireId a)
      (fun r => (t.gates r).value a) := by
    have (k : ℤ) : Obar.signed (splitOffset k) = k := by
      simp only [Obar.signed, splitOffset]
      omega
    refine Soft.of_identity (by simpa only [this] using t.identity a) ?_
    simp only [splitOffset]
    intro r
    omega
  apply orig.embed e
  · intro r; rw [e.injective.extend_apply, w]
  · intro r; rw [e.injective.extend_apply, h]
  · intro b hb
    rw [Function.extend_apply' _ _ b hb]
    exact void_value a

end Pattern

end OAI.Geometry.Langlands.EF.Currency
