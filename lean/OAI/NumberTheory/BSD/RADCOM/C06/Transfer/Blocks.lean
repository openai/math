module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Defs
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Arity
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer
open Sheet Finset

structure Blocks where
  c : Color
  z : Finset ℕ
  l : Finset ℕ
  r : Finset ℕ
  z_disj : Disjoint z (l ∪ r)
  disj : Disjoint l r
  z_card : z.card = l.card
  card : l.card = r.card
  two : 2 ≤ z.card
  z_color : ∀ i ∈ z, color i = c
  color_eq : ∀ i ∈ l ∪ r, color i = c

namespace Blocks
variable (b : Blocks)

def pool : Set ℕ := {i | color i = b.c}
def s : Finset ℕ := b.l ∪ b.r

theorem infinite : b.pool.Infinite :=
  Set.infinite_coe_iff.mp (inferInstanceAs (Infinite {i // color i = b.c}))

theorem z_sub : (↑b.z : Set ℕ) ⊆ b.pool := fun _ h => b.z_color _ h
theorem sub : (↑b.s : Set ℕ) ⊆ b.pool := fun _ h => b.color_eq _ h

theorem left : b.l ⊆ b.s := subset_union_left
theorem right : b.r ⊆ b.s := subset_union_right

local notation "R" => WallDom.rat

def grades : HMat ℕ → Prop := (R b.l).Valid

def domain (A : HMat ℕ) (v : QRow ℕ) : Prop :=
  PacketRow b.r v ∧ ∃ X Y, (R b.l).Valid X ∧ (R b.r).Valid Y ∧ A = X + Y

theorem closed : (R b.s).MarkClosed b.grades where
  zero := WallDom.valid_zero ..
  add h h' := WallDom.Valid.add h h'
  valid h h' := h.add (WallDom.Valid.mono h' b.left)

abbrev Hybrid {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {T : Tower} (q : PacketRF W P E) (m : MarkMap T (W.R P)) : Prop :=
  q.MarkedOn b.s b.grades b.domain m

/-- We can put a requested finite set into the right block. -/
theorem covering {c : Color} {t : Finset ℕ} (hc : ∀ i ∈ t, color i = c) :
    ∃ b : Blocks, b.c = c ∧ t ⊆ b.r := by
  let p : Set ℕ := {i | color i = c}
  have hp : p.Infinite :=
    Set.infinite_coe_iff.mp (inferInstanceAs (Infinite {i // color i = c}))
  obtain ⟨u,hu,nu⟩ := hp.exists_subset_card_eq 2
  let r := t ∪ u
  obtain ⟨l,hl,nl⟩ := (hp.sdiff r.finite_toSet).exists_subset_card_eq r.card
  obtain ⟨z,hz,nz⟩ := (hp.sdiff (l ∪ r).finite_toSet).exists_subset_card_eq l.card
  refine ⟨⟨c,z,l,r, disjoint_left.mpr fun _ h => (hz h).2,
    disjoint_left.mpr (fun _ h => (hl h).2), nz, nl, ?_, fun _ h => (hz h).1, ?_⟩,
    rfl, subset_union_left⟩
  · rw [nz,nl,← nu]
    exact card_le_card subset_union_right
  · intro i h
    rcases mem_union.mp h with h | h
    · exact (hl h).1
    rcases mem_union.mp h with h | h
    · exact hc _ h
    · exact hu h

private theorem equiv_countable {α β : Type} [Countable α] [Countable β]
    {s : Set α} {t : Set β} (hs : s.Infinite) (ht : t.Infinite) :
    Nonempty (s ≃ t) :=
  have := Set.infinite_coe_iff.mpr hs
  have := Set.infinite_coe_iff.mpr ht
  let := Encodable.ofCountable s
  let := Encodable.ofCountable t
  let := Denumerable.ofEncodableOfInfinite s
  let := Denumerable.ofEncodableOfInfinite t
  ⟨(Denumerable.eqv s).trans (Denumerable.eqv t).symm⟩

theorem infinite_compl : b.poolᶜ.Infinite := by
  obtain ⟨c,h⟩ : ∃ c : Color, c ≠ b.c := by
    cases b.c
    · exact ⟨.M, by decide⟩
    · exact ⟨.E, by decide⟩
  have : {i | color i = c}.Infinite :=
    Set.infinite_coe_iff.mp (inferInstanceAs (Infinite {i // color i = c}))
  exact this.mono fun _ e e' => h (Eq.trans (Eq.symm e) e')

theorem exists_grid : ∃ g : Grid, b.pool ⊆ g.base := by
  classical
  let L : Set (ℕ × ℕ) := {p | p.2 = 0}
  have hL : L.Infinite :=
    Set.infinite_coe_iff.mp (Infinite.of_injective (fun i : ℕ => ⟨(i,0), rfl⟩)
      (fun _ _ h => congrArg (fun p => p.val.1) h))
  have hH : Lᶜ.Infinite :=
    Set.infinite_coe_iff.mp (Infinite.of_injective (fun i : ℕ => ⟨(i,1), Nat.succ_ne_zero _⟩)
      (fun _ _ h => congrArg (fun p => p.val.1) h))
  obtain ⟨e⟩ := equiv_countable b.infinite hL
  obtain ⟨f⟩ := equiv_countable b.infinite_compl hH
  obtain ⟨g,hg⟩ := (Equiv.Set.compl e).symm f
  refine ⟨g, fun i hi => ?_⟩
  change g (⟨i,hi⟩ : b.pool).val ∈ L
  exact (hg ⟨i,hi⟩).symm ▸ (e ⟨i,hi⟩).property

end Blocks
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
