module

public import OAI.Combinatorics.Langlands.Crossing.State
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Ring.Defs
import OAI.Combinatorics.Langlands.Crossing.Dual
import Mathlib.Data.Finset.Sort

/-!
# Reusable junction identity
-/

@[expose] public section
noncomputable section

namespace OAI.Combinatorics.Langlands.Crossing

open Finset

/-- A packet of labels. -/
structure Packet (N : ℕ) where
  m : ℕ
  pos : 0 < m
  labels : Finset State
  ok (a : State) : a ∈ labels → #a = m ∧ wt a = N

/-- We include a spectator factor to customize baths. -/
abbrev World := State × ℕ

def Covers {A : Type*} (v : A ↪ World) (N : ℕ) (d : World) (s : ℤ) : Prop :=
  ∀ c : State, |(wt c:ℤ) - wt d.1 - s| ≤ N → (c, d.2) ∈ Set.range v

structure Junction (R : Type*) [CommRing R] (I : Type*) [DecidableEq I] (N : ℕ) where
  x : ℤ → I → World → World → R
  x' : ℤ → I → World → World → R
  y : I → World → World → R
  iden (i j : I) (a d : World) (s : ℤ) {A B : Type} [Fintype A] [Fintype B]
      (v : A ↪ World) (w : B ↪ World) :
    Covers v N d s → Covers w N a (-s) →
    (∑ c, y j a (v c) * x s i (v c) d) +
      (∑ c, x' s i a (w c) * y j (w c) d) = if i = j ∧ a = d then 1 else 0
end OAI.Combinatorics.Langlands.Crossing

end
end

noncomputable section
namespace OAI.Combinatorics.Langlands.Crossing

open Finset

def sheet {A : Type*} [Fintype A] (v : A ↪ World) (tag : ℕ) : Finset State :=
  ((univ.map v).filter (fun w => w.2 = tag)).image Prod.fst

theorem sheet_mem {A : Type*} [Fintype A] (v : A ↪ World) (tag : ℕ) (c : State) :
    c ∈ sheet v tag ↔ (c,tag) ∈ Set.range v := by
  simp only [sheet, mem_image, mem_filter, mem_map, mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨⟨a,n⟩,⟨h,rfl⟩,rfl⟩; exact h
  · exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

def spectator (M : Mat) (a d : World) : ℤ :=
  if a.2 = d.2 then M a.1 d.1 else 0

theorem sheet_sum {A : Type*} [Fintype A] (v : A ↪ World) (M N : Mat) (a d : World) :
    (∑ c, spectator M a (v c) * spectator N (v c) d) =
      if a.2 = d.2 then ∑ c ∈ sheet v d.2, M a.1 c * N c d.1 else 0 := by
  split
  · rename_i he
    rw [sheet, sum_image, sum_filter, sum_map]
    · refine sum_congr rfl (fun c _ => ?_)
      simp only [spectator, he]
      by_cases h : (v c).2 = d.2
      · simp [h]
      · rw [ite_eq_right h, mul_zero, ite_eq_right h]
    · intro x hx y hy h
      exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · rename_i he
    apply sum_eq_zero
    intro c _
    by_cases h : (v c).2 = d.2 <;> simp [spectator, h, he]

theorem junction_of_codes {N : ℕ} {I : Type*} [DecidableEq I]
    (code : I ↪ List ℕ) (m : ℕ) (pos : 0 < m)
    (sort : ∀ i, (code i).Pairwise (· > ·))
    (len : ∀ i, (code i).length = m)
    (sum : ∀ i, 2 * (code i).sum + m = N) :
    Nonempty (Junction ℤ I N) := by
  let Yj (j : I) := Y cf cg (code j)
  have hx (i : I) : Hits m (code i).sum (dual (code i)) :=
    Span.hits pos (by simpa [len] using span_dual (code i))
  unfold Hits at hx
  choose X hX using hx
  refine ⟨fun s i a d => -(rev (m+m) * spectator (X i s) a d),
    fun s i => spectator (X i s), fun j => spectator (Yj j), ?_⟩
  intro i j a d s A B _ _ v w hv hw
  simp only [mul_neg, mul_left_comm _ (rev _), sum_neg_distrib, ← mul_sum, sheet_sum]
  by_cases h : a.2 = d.2
  · rw [ite_eq_left h,ite_eq_left h, neg_add_eq_sub]
    have wei := sum i
    have hs : (code j).sum = (code i).sum := by have := sum j; omega
    dsimp only [Yj]
    rw [hX i s (code j) (len j) hs]
    · rw [dual_eq _ _ (sort i) (sort j) (by rw [len,len]) hs.le]
      simp only [code.injective.eq_iff, unitMat, Prod.ext_iff, h, and_true, ite_mul, one_mul,
        zero_mul, ← ite_and]
    · intro c hc; rw [sheet_mem, ← h]; apply hw
      rw [abs_le] at hc ⊢; omega
    · intro c hc; rw [sheet_mem]; apply hv; omega
  · simp [h,Prod.ext_iff]

public theorem wt_eq (a : State) : wt a = 2 * (∑ i ∈ a, i) + #a := by
  simp [wt,sum_add_distrib,mul_sum]

def modes : State ↪ List ℕ where
  toFun a := a.sort (· ≥ ·)
  inj' a b h := by simpa using congrArg List.toFinset h

theorem packet_self {N} (p : Packet N) (a : p.labels) :
    (modes a.val).length = p.m ∧ 2 * (modes a.val).sum + p.m = N := by
  obtain ⟨h,k⟩ := p.ok a.val a.property
  change (a.val.sort (· ≥ ·)).length = _ ∧ 2 * (a.val.sort (· ≥ ·)).sum + _ = _
  have hs : ∑ i ∈ a.val, i = (a.val.sort (· ≥ ·)).sum := by
    simpa using List.sum_toFinset id (a.val.sort_nodup (· ≥ ·))
  rw [wt_eq,h,hs] at k
  exact ⟨by simpa,k⟩

public theorem Packet.junction {N} (p : Packet N)
    (R : Type*) [CommRing R] (I : Type*) [DecidableEq I] [Fintype I]
    (hI : Fintype.card I ≤ #p.labels) :
    Nonempty (Junction R I N) := by
  obtain ⟨e⟩ : Nonempty (I ↪ p.labels) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let code : I ↪ List ℕ := e.trans ((Function.Embedding.subtype _).trans modes)
  obtain ⟨J⟩ := junction_of_codes (N := N) code p.m p.pos
    (fun i => (sortedGT_sort (e i).val).pairwise)
    (fun i => (packet_self p (e i)).1) (fun i => (packet_self p (e i)).2)
  let r := Int.castRingHom R
  refine ⟨fun s i a b => r (J.x s i a b), fun s i a b => r (J.x' s i a b),
    fun j a b => r (J.y j a b), ?_⟩
  intro i j a d s A B _ _ v w hv hw
  simpa only [map_add, map_sum, map_mul, apply_ite r, map_zero, map_one]
    using congrArg r (J.iden i j a d s v w hv hw)

public theorem fill_world (A : Type) [Fintype A] (s : Finset World)
    (hs : #s ≤ Fintype.card A) :
    ∃ v : A ↪ World, ∀ x ∈ s, x ∈ Set.range v := by
  obtain ⟨t,hs',ht⟩ := Infinite.exists_superset_card_eq s _ hs
  let e : A ≃ t := (Fintype.equivFin A).trans (equivFinOfCardEq ht).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro x hx
  let y : t := ⟨x,hs' hx⟩
  exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩

end OAI.Combinatorics.Langlands.Crossing
