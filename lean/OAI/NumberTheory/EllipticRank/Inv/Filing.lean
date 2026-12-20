module

public import OAI.NumberTheory.EllipticRank.Inv.Book

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Filing

open scoped Classical

structure Closed (s : Finset P.C.Tok) : Prop where
  good : ∀ t ∈ s, P.Good t
  down (f : P.C.Fork) (b) : f.child b ∈ s → (∀ a, f.child a ∈ s) ∧ f.src.All (· ∈ s)

theorem Closed.biUnion {ι : Type*} (s : Finset ι) (c : ι → Finset P.C.Tok)
    (hc : ∀ i ∈ s, Closed (c i)) :
    Closed (s.biUnion c) where
  good t h := by
    obtain ⟨i,m,h⟩ := Finset.mem_biUnion.mp h
    exact (hc i m).good t h
  down f b h := by
    obtain ⟨i,m,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,d⟩ := (hc i m).down _ _ h
    exact ⟨fun j => Finset.mem_biUnion.mpr ⟨i,m,a j⟩,
      fun j => Finset.mem_biUnion.mpr ⟨i,m,d j⟩⟩

theorem Closed.insertFork {s : Finset P.C.Tok} (hs : Closed s)
    (f : P.C.Fork) (g : P.GoodFork f) (a : f.src.All (· ∈ s)) :
    Closed (s ∪ Finset.univ.image f.child) where
  good t h := by
    rcases Finset.mem_union.mp h with l|h
    · exact hs.good t l
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
      exact g.child b

  down f' b h := by
    rcases Finset.mem_union.mp h with l|h
    · obtain ⟨t,d⟩ := hs.down _ _ l
      exact ⟨fun j => Finset.mem_union_left _ (t j),
        fun j => Finset.mem_union_left _ (d j)⟩
    · obtain ⟨_,_,e⟩ := Finset.mem_image.mp h
      have eq := congrArg Catalog.Tok.view e
      rw [Catalog.Tok.view_child,Catalog.Tok.view_child] at eq
      have ef := (Prod.mk.inj (Sum.inr.inj eq)).1
      subst f'
      exact ⟨fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        fun j => Finset.mem_union_left _ (a j)⟩

theorem bi_size {ι α : Type*} [DecidableEq α] (s : Finset ι) (c : ι → Finset α)
    {n} (h : ∀ i ∈ s, (c i).card ≤ n) :
    (s.biUnion c).card ≤ s.card * n :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum h).trans_eq (by simp))

/-- Close up from one token: closed-set size bounded in terms of depth and M. -/
theorem one (t : P.C.Tok) (ht : P.Good t) :
    ∀ d, t.depth ≤ d → ∃ s, Closed s ∧ t ∈ s ∧ s.card ≤ (P.s.M ^ 2)^d := by
  have m : 1 ≤ P.s.M ^ 2 := by pay
  induction t using Catalog.Tok.induction with
  | seed k =>
    intro d _
    refine ⟨{.seed k}, ⟨?_,?_⟩, by simp, by simpa using one_le_pow₀ (n := d) m⟩
    · simpa using ht
    · intro f b h
      have := congrArg Catalog.Tok.view (Finset.mem_singleton.mp h)
      simp at this

  | child f b ih =>
    intro d hd
    rw [Catalog.Fork.depth_child] at hd
    cases d with
    | zero => simp [Catalog.Fork.depth] at hd
    | succ d =>
      have g := (good_child b).mp ht
      choose s c hit bound using fun i => ih i (g.arg i) d
        (Nat.le_of_lt_succ ((f.arg_lt i).trans_le hd))
      have cs := Closed.biUnion Finset.univ s fun i _ => c i
      have arg : f.src.All (· ∈ Finset.univ.biUnion s) :=
        fun i => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,hit i⟩
      refine ⟨_,cs.insertFork f g arg,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)),
        (Finset.card_union_le ..).trans ((Nat.add_le_add
          (bi_size _ s (fun i _ => bound i)) Finset.card_image_le).trans ?_)⟩
      rw [Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,pow_succ]
      pay [g.n,one_le_pow₀ (n := d) m]

/-- Include any small set of good tokens in a cabinet. -/
theorem cabinet (u : Finset P.C.Tok)
    (small : u.card ≤ P.s.T)
    (g : ∀ t ∈ u, P.Good t) :
    ∃ C : P.Cabinet, u ⊆ C.tokens := by
  choose s c hit bound using fun t : {t // t ∈ u} =>
    one _ (g t.1 t.2) _ (g t.1 t.2).2
  have cs := Closed.biUnion u.attach s fun t _ => c t
  refine ⟨⟨_,?_,fun h => cs.good _ h,fun h => cs.down _ _ h⟩,?_⟩

  · refine (bi_size _ s (fun t _ => bound t)).trans ?_
    rw [Finset.card_attach,pow_right_comm]
    change u.card * P.s.T^2 ≤ _
    pay [small]
  · exact fun t h => Finset.mem_biUnion.mpr
      ⟨⟨t,h⟩,Finset.mem_attach _ _,hit ⟨t,h⟩⟩

end Filing
end OAI.NumberTheory.EllipticRank.Inv.Palette
