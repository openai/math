module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Row
/-!
# Selecting rows to supplement a subspace
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First.IMat
open Tape Filter

private lemma supplement_aux {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Finite ι] (v : ι → V) (S : Submodule F V) :
    ∃ I : Set ι,
      S ⊔ Submodule.span F (v '' I) = S ⊔ Submodule.span F (Set.range v) ∧
      Disjoint S (Submodule.span F (v '' I)) ∧
      Module.finrank F (Submodule.span F (v '' I)) = I.ncard := by
  classical
  let R I := S ⊔ Submodule.span F (v '' I)
  let P := {I : Set ι | Module.finrank F S + I.ncard ≤ Module.finrank F (R I)}
  have hp : P.Nonempty := ⟨∅, by simp [P,R]; exact Submodule.finrank_mono le_sup_left⟩
  obtain ⟨I,hI,hmax⟩ := Set.Finite.exists_maximalFor id P P.toFinite hp
  change Module.finrank F S + I.ncard ≤ Module.finrank F (R I) at hI
  have hle : Module.finrank F (Submodule.span F (v '' I)) ≤ I.ncard := by
    cases nonempty_fintype ι
    refine le_trans (finrank_span_le_card _) ?_
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact Set.ncard_image_le I.toFinite
  have hr := S.finrank_sup_add_finrank_inf_eq (Submodule.span F (v '' I))
  refine ⟨I,?_, disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by unfold R at hI; omega)),
    by unfold R at hI; omega⟩
  apply le_antisymm (sup_le_sup_left (Submodule.span_mono (Set.image_subset_range ..)) _)
  refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  have mem (J : Set ι) (hi : i ∈ J) : v i ∈ R J :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨i,hi,rfl⟩)
  change v i ∈ R I
  by_contra h
  have hi := mt (mem I) h
  have hlt : R I < R (insert i I) :=
    ⟨sup_le_sup le_rfl (Submodule.span_mono <| Set.image_mono <| Set.subset_insert ..),
      fun hh => h (hh (mem _ <| Set.mem_insert ..))⟩
  have hP : insert i I ∈ P := by
    unfold P
    rw [Set.mem_ofPred_eq, Set.ncard_insert_of_notMem hi]
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  exact hi ((show insert i I ⊆ I from hmax hP (Set.subset_insert ..)) (Set.mem_insert ..))

variable {M : WeightPlan} {d e : Dim M} {K : NF}

lemma Small.supplement {A : IMat d e} {s : ℝ} (hA : A.Small K s) (S : Row e) :
    ∃ (f : Dim M) (R : IMat f e), R.Small K s ∧
      S ⊔ R.row = S ⊔ A.row ∧ S ⊓ R.row = ⊥ ∧ R.row.ratio = f.ratio := by
  classical
  choose I hI hd hr using fun i => supplement_aux (A i).row (S i)
  let f := d.sub I
  let R := (sub d I).mul A
  have eR i : R.row i = Submodule.span KB ((A i).row '' I i) := by
    rw [row, ← Set.range_domRestrict]
    congr 2
    exact funext fun j => funext fun k => select_mul _ _ _ _ _
  have hsub : (sub d I).Small K 0 := small_select _
  refine ⟨f,R,by simpa using hsub.mul hA, ?_, ?_, ?_⟩
  · funext i
    rw [Pi.sup_apply, eR]
    exact hI i
  · funext i
    rw [Pi.inf_apply, eR]
    exact disjoint_iff.mp (hd i)
  · apply tendsto_nhds_unique R.row.tendsto_ratio
    exact f.tendsto_ratio.congr fun i => by
      rw [eR, hr, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]

lemma complement_row (S : Row e) (K : NF) :
    ∃ (f : Dim M) (R : IMat f e), R.Small K 0 ∧
      S ⊔ R.row = ⊤ ∧ S ⊓ R.row = ⊥ ∧ R.row.ratio = f.ratio := by
  simpa [row_one] using (small_one (K := K)).supplement S

lemma Full.exists_square {A : IMat d e} (hA : A.Full) (K : NF) :
    ∃ B : IMat e d, B.Small K 0 ∧ (B.mul A).Full := by
  classical
  have aux (i) (hi : A.row i = ⊤) :
      ∃ B : Matrix (e.idx i) (d.idx i) KB, (∀ j k, B j k = 0 ∨ B j k = 1) ∧
        Submodule.span KB (Set.range (B * A i).row) = ⊤ := by
    obtain ⟨I,hI,-,hr⟩ := supplement_aux (A i).row (⊥ : Submodule KB (e.idx i → KB))
    rw [bot_sup_eq, bot_sup_eq, ← row, hi] at hI
    rw [hI, finrank_top, Module.finrank_pi, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card] at hr
    let g := Fintype.equivOfCardEq hr
    let B := (one d i).submatrix (fun j => (g j).val) id
    refine ⟨B, fun j k => ?_, ?_⟩
    · by_cases h : (g j).val = k <;> simp [B, one, Matrix.one_apply, h]
    · have he : (B * A i).row = (I.domRestrict (A i).row) ∘ g := by
        funext j k
        change (one d i * A i) (g j) k = _
        rw [one, Matrix.one_mul]
        rfl
      rwa [he, Set.range_comp, Set.range_eq_univ.mpr g.surjective, Set.image_univ,
        Set.range_domRestrict]
  choose! B h using aux
  exact ⟨B, small_of_binary (hA.mono fun i hi => (h i hi).1), hA.mono fun i hi => (h i hi).2⟩

end OAI.NumberTheory.BSD.RADCOM.First.IMat
