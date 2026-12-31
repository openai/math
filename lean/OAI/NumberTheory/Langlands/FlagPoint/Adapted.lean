module

public import OAI.NumberTheory.Langlands.FlagPoint.Split
public import OAI.NumberTheory.Langlands.FlagPoint.Grades
import OAI.NumberTheory.Langlands.HasRank.Spanning

/-! # Adapted bases -/

public section

namespace OAI.NumberTheory.Langlands.FlagPoint
open Module Submodule FlagShape

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable {m : ℕ} {w : Fin m → ℕ} {J : Type} [Fintype J]

/-- Testing whether a basis gives a flag. -/
lemma split_eq_iff (x : FlagPoint R M w) (b : Basis J R M) (l : Level w J) :
    split b l = x ↔ ∀ j, b j ∈ x.F (l.level j).castSucc := by
  refine ⟨by rintro rfl j; exact split_basis_mem _ _ le_rfl, fun h => ?_⟩
  refine eq_of_le (fun v => span_le.mpr ?_)
  rintro _ ⟨j, hj, rfl⟩
  exact x.anti (show v ≤ _ from hj) (h j)

lemma exists_split (x : FlagPoint R M w) (l : Level w J)
    (h : ∀ i, Nonempty (Basis {j // l.level j = i} R (x.Gr i))) :
    ∃ b, split b l = x := by
  let q i := (x.grade i).kernel.mkQ
  let b i := (h i).some
  have hl i (j : {j // l.level j = i}) : ∃ u, q i u = b i j :=
    mkQ_surjective _ _
  choose u hu using hl
  let v j := (u (l.level j) ⟨j,rfl⟩).val
  have eq i (j : {j // l.level j = i}) : (u i j).val = v j := by
    obtain ⟨j,rfl⟩ := j
    rfl
  have sp (k : Fin (m+1)) : x.F k ≤ span R (Set.range v) := by
    induction k using Fin.reverseInduction with
    | last => rw [x.last]; exact bot_le
    | cast i ih =>
      let A := (span R (Set.range v)).comap (x.F i.castSucc).subtype
      have he : ⊤ ≤ A.map (q i) := by
        rw [← (b i).span_eq, span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨u i j, subset_span ?_, hu i j⟩
        exact ⟨_, (eq i j).symm⟩
      have hk : (q i).ker ≤ A := by
        unfold q
        rw [ker_mkQ]
        exact comap_mono ih
      have ha : ⊤ ≤ A := by
        have := comap_mono (f := q i) he
        simpa only [comap_top, comap_map_eq, sup_eq_left.mpr hk] using this
      exact fun z hz => ha (show (⟨z,hz⟩ : x.F i.castSucc) ∈ ⊤ from trivial)
  have hr : HasRank R M (Nat.card J) := by
    rw [Nat.card_eq_fintype_card, l.total]
    exact x.ambient
  obtain ⟨B, hB⟩ := hr.basis_of_spanning (top_unique (x.zero ▸ sp 0))
  refine ⟨B, (x.split_eq_iff B l).mpr (fun j => ?_)⟩
  rw [hB]
  exact (u _ _).property

lemma local_split [IsLocalRing R] (x : FlagPoint R M w) (l : Level w J) :
    ∃ b, split b l = x := by
  refine x.exists_split _ (fun i => HasRank.local_basis ?_)
  rw [Nat.card_eq_fintype_card, l.card]
  exact (x.grade i).hasRank

end OAI.NumberTheory.Langlands.FlagPoint
