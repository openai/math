module

public import OAI.NumberTheory.Langlands.ED.Code.Star

/-!
# Configurations exist
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix


lemma Primitive.exists_distinct {p} (hp : Primitive p) (I : Type) [Fintype I] :
    ∃ a : I → Plane, Distinct p a := by
  obtain ⟨q,hq⟩ := hp
  let f (i : I) := Infinite.natEmbedding DeckMod ((Fintype.equivFin I) i)
  have hf : Function.Injective f := fun _ _ h =>
    (Fintype.equivFin I).injective (Fin.ext ((Infinite.natEmbedding DeckMod).injective h))
  choose x hx using fun i => red_surjective (f i)
  refine ⟨fun i => x i • vp q, ?_⟩
  unfold det₂ at hq
  simp only [Distinct, dotProduct_smul, ← cast_dot, hq, Int.cast_one, smul_eq_mul,
    mul_one, hx]
  exact hf

private lemma finite_samples [TorsionCounts] {I : Type} [Fintype I] {p q : Bool → Dir}
    (h : ∀ j k, det₂ (p j) (q k) ≠ 0)
    (a b : Bool → I → Plane) :
    ∃ s : Finset DeckMod, ∀ j k i l x y,
      Periods (along (q k) (b k l) y - along (p j) (a j i) x) →
      red x ∈ s ∧ red y ∈ s := by
  let D j k := Fin ((det₂ (p j) (q k)) ^ 2).toNat
  have hd j k : Fintype.card (D j k) = (det₂ (p j) (q k)) ^ 2 := by
    rw [Fintype.card_fin, Int.toNat_of_nonneg (sq_nonneg _)]
  choose t u hc using fun j k i l =>
    TorsionCounts.crossings (h j k) (a j i) (b k l) (hd j k)
  let S := Σ j k, I × I × D j k
  let t' (v : S) := red (t v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
  let u' (v : S) := red (u v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2)
  refine ⟨((Set.finite_range t').union (Set.finite_range u')).toFinset, ?_⟩
  intro j k i l x y h
  obtain ⟨z,hx,hy⟩ := (hc j k i l).full _ _ h
  rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  exact ⟨Or.inl ⟨⟨j,k,i,l,z⟩,hx.symm⟩, Or.inr ⟨⟨j,k,i,l,z⟩,hy.symm⟩⟩

private lemma cap {G : Set Mat} (hf : G.Finite) (p q : Bool → Dir) :
    ∃ N : ℕ, ∀ B ∈ G, ∀ j,
      deg B (p j) + 1 < N ∧ -B.det * deg B (p j) < N ∧
      deg (-B) (q j) + 1 < N ∧ -(-B).det * deg (-B) (q j) < N := by
  let := hf.fintype
  obtain ⟨M,hM⟩ := Finite.exists_le (fun z : G × Bool =>
    let B := z.1.val
    let d := deg B (p z.2)
    let e := deg (-B) (q z.2)
    max (max (d+1) (-B.det*d)) (max (e+1) (-(-B).det*e)))
  refine ⟨M.toNat+1, fun B hB j => ?_⟩
  specialize hM (⟨B,hB⟩,j)
  dsimp only at hM
  omega

private lemma choose_sample (s : Finset DeckMod) (J : Type) [Fintype J]
    (h : s.card ≤ Fintype.card J) :
    ∃ t : J → P, Function.Injective (red ∘ t) ∧
      ∀ z ∈ s, ∃ i, red (t i) = z := by
  obtain ⟨u,hs,hu⟩ := Infinite.exists_superset_card_eq _ _ h
  let e : J ≃ u := Fintype.equivOfCardEq (by simp [hu])
  choose t ht using fun i => red_surjective (e i).val
  refine ⟨t, fun i j hij => ?_, fun z hz => ?_⟩
  · simp only [Function.comp_apply, ht] at hij
    exact e.injective (Subtype.ext hij)
  · exact ⟨e.symm ⟨z,hs hz⟩, by simp [ht]⟩

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionCounts]

theorem configLaw : ConfigLaw where
  get {p q G} hf h := by
    by_cases hg : G.Nonempty
    swap
    · refine ⟨0, fun I _ _ => ⟨0, fun J _ _ => ?_⟩⟩
      exact ⟨⟨fun j => ⟨_, 0, 0, 0⟩, fun k => ⟨_, 0, 0, 0⟩⟩, fun _ => rfl, fun _ => rfl,
        fun B hb => (hg ⟨B,hb⟩).elim⟩
    obtain ⟨B₀,h₀⟩ := hg
    have ha := (h B₀ h₀).pairs
    obtain ⟨N,hN⟩ := cap hf p q
    refine ⟨N, fun I _ hi => ?_⟩
    choose a ha' using fun j => (ha j j).prim_pos.exists_distinct I
    choose b hb' using fun j => (ha j j).prim_neg.exists_distinct I
    have hind j k := (ha j k).independent
    obtain ⟨s,hs⟩ := finite_samples hind a b
    refine ⟨max N s.card, fun J _ hj => ?_⟩
    rw [max_le_iff] at hj
    obtain ⟨t,ht,ht'⟩ := choose_sample s J hj.2
    obtain ⟨w,hn,hw,-⟩ := exists_residue ht
    let S : Panel J := ⟨t,w⟩
    have hS : S.OK := ⟨ht,hn,fun {_} hh => hw _ hh⟩
    have hlo j : 1 ≤ (det₂ (p j) (q j)) ^ 2 := by
      have := sq_pos_of_ne_zero (hind j j)
      omega
    have hi' := Int.ofNat_le.mpr hi
    have hj' := Int.ofNat_le.mpr hj.1
    refine ⟨⟨fun j => ⟨p j, a j, S⟩, fun k => ⟨q k, b k, S⟩⟩, fun _ => rfl, fun _ => rfl,
      fun B hb => ⟨h B hb, ?_, ?_, ?_⟩⟩
    · exact fun j => ⟨hS, (hlo j).trans_lt ((h B hb).pairs j j).ample_pos,
        (hN B hb j).1.trans_le hj', ha' j, (hN B hb j).2.1.trans_le hi'⟩
    · exact fun j => ⟨hS, (hlo j).trans_lt ((h B hb).pairs j j).ample_neg,
        (hN B hb j).2.2.1.trans_le hj', hb' j, (hN B hb j).2.2.2.trans_le hi'⟩
    · intro j k i l x y hxy
      obtain ⟨hx,hy⟩ := hs j k i l x y hxy
      obtain ⟨m,hm⟩ := ht' _ hx
      obtain ⟨n,hn⟩ := ht' _ hy
      exact ⟨m,n,hm.symm,hn.symm⟩
end OAI.NumberTheory.Langlands.ED.Code
