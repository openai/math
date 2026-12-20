module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Road

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

namespace Core
open Finset

theorem shift {U : Type} [Finite U] (A B L R : Finset U)
    (ab : ∀ i, i ∈ A → i ∉ B) (lr : ∀ i, i ∈ L → i ∉ R)
    (al : A.card = L.card) (br : B.card = R.card) :
    ∃ p : Equiv.Perm U, A.map p.toEmbedding = L ∧ B.map p.toEmbedding = R ∧
      (∀ i, i ∉ A → i ∉ B → i ∉ L → i ∉ R → p i = i) := by
  classical
  let a : A ≃ L := Fintype.equivOfCardEq (by simpa)
  let b : B ≃ R := Fintype.equivOfCardEq (by simpa)
  let f i := if m : i ∈ A then (a ⟨i,m⟩).val
    else if n : i ∈ B then (b ⟨i,n⟩).val else i
  obtain ⟨p,k⟩ := extend (fun i => i ∈ A ∨ i ∈ B ∨ (i ∉ L ∧ i ∉ R)) f (by
    intro i j hi hj
    have x (i : A) := (a i).property
    have y (i : B) := (b i).property
    unfold f
    split_ifs <;> intro e
    all_goals
      first
      | exact congr_arg Subtype.val (a.injective (Subtype.ext e))
      | exact congr_arg Subtype.val (b.injective (Subtype.ext e))
      | grind)
  refine ⟨p, eq_of_subset_of_card_le ?_ (by simp [al]),
    eq_of_subset_of_card_le ?_ (by simp [br]), ?_⟩
  · intro i m; obtain ⟨j,n,rfl⟩ := mem_map.mp m
    simp [k j (.inl n),f,n]
  · intro i m; obtain ⟨j,n,rfl⟩ := mem_map.mp m
    have e : j ∉ A := fun m => ab j m n
    simp [k j (.inr (.inl n)),f,n,e]
  · intro i n s l r; rw [k i (.inr (.inr ⟨l,r⟩))]; simp [f,n,s]

end Core

def apart (A B : Mask) := ∀ i, i ∈ A → i ∉ B

theorem shift (A B L R : Mask) (ab : apart A B) (lr : apart L R)
    (al : HFinset.card A = HFinset.card L)
    (br : HFinset.card B = HFinset.card R) :
    ∃ p, himage p A = L ∧ himage p B = R ∧
      ∀ i, i ∉ A → i ∉ B → i ∉ L → i ∉ R → p i = i := by
  unfold apart at *
  standardize with ab lr al br
  exact Core.shift A B L R ab lr al br

/-- Deck rectangle setup: S vs T, A vs B, to shift second pair away. -/
structure Shape (S T A B : Mask) : Prop where
  s : S ⊆ deck
  t : T ⊆ deck
  a : A ⊆ deck
  b : B ⊆ deck
  ab : apart A B
  clearS : ∀ i ∈ S, i ∉ A ∧ i ∉ B
  clearT : ∀ i ∈ T, i ∉ A ∧ i ∉ B

/-- Transport toggles from deck to today's retirement blocks. -/
theorem Shape.shift {S T A B} (e : Shape S T A B) (i : Time) (w b) :
    let C := road (hval i+1) w b
    ∃ p : HPerm Col, (∀ j, j ∈ past (hval i) → p j = j) ∧
    himage p (S ∪ C) = S ∪ C ∧ himage p (T ∪ C) = T ∪ C ∧
    ∃ k, himage p A = left (hval i) k ∧ himage p B = rhs (hval i) k := by
  intro C
  let n := hval i
  have l : n < rounds := by unfold n; standardize; exact i.isLt
  have nl : n+1 ≤ rounds := by standardize with l; omega
  have size (D : Mask) (d : D ⊆ deck) : ∃ j : Size, HFinset.card D = hval j := by
    have v := deck_card
    standardize with d v
    exact ⟨⟨_,(Finset.card_le_card d).trans_lt (by omega)⟩,rfl⟩
  obtain ⟨s,sa⟩ := size _ e.a
  obtain ⟨r,rb⟩ := size _ e.b
  let k := ipair s r
  obtain ⟨p,a,g,f⟩ := Kayak.shift A B _ _ e.ab (blocks n k).2.2
    (by rw [(blocks_card l k).1]; simpa [k]) (by rw [(blocks_card l k).2]; simpa [k])
  have fixed j (na : j ∉ A) (nb : j ∉ B)
      (np : j ∉ past (n+1) \ past n) : p j = j :=
    f j na nb (fun m => np ((blocks n k).1 m)) (fun m => np ((blocks n k).2.1 m))
  have imm (D : Mask) (d : D ⊆ deck) (c : ∀ j ∈ D, j ∉ A ∧ j ∉ B) :
      himage p (D ∪ C) = D ∪ C := by
    have x : ∀ j ∈ D ∪ C, p j = j := by
      intro j m
      rcases HFinset.mem_union.mp m with u|u
      · exact fixed j (c j u).1 (c j u).2 (fun h => deck_clear (d u) _ (HFinset.mem_sdiff.mp h).1)
      · obtain ⟨v,z⟩ := clear_road nl u
        exact fixed j (fun h => v (e.a h)) (fun h => v (e.b h))
          (fun h => z (HFinset.mem_sdiff.mp h).1)
    standardize with x
    exact Finset.eq_of_subset_of_card_le (by
      intro j m
      obtain ⟨i,u,rfl⟩ := Finset.mem_map.mp m
      simpa only [Equiv.coe_toEmbedding,x i u] using u)
      (by simp)
  exact ⟨p,fun j h => fixed j (fun m => deck_clear (e.a m) _ h)
    (fun m => deck_clear (e.b m) _ h) (fun m => (HFinset.mem_sdiff.mp m).2 h),
    imm S e.s e.clearS, imm T e.t e.clearT,k,a,g⟩
