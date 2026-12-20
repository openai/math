module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star
import Mathlib.Tactic.Linarith

/-! # Packing portions in a prefix -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Fits

variable {ι κ : Type} {lo w : ι → ℝ} {h : ℝ}

lemma mono (H : Fits lo w h) {h' : ℝ} (le : h ≤ h') : Fits lo w h' :=
  ⟨H.lo_nonneg, H.nonneg, fun i => (H.le i).trans le, H.disjoint⟩

lemma reindex (H : Fits lo w h) {f : κ → ι} (hf : Function.Injective f) :
    Fits (lo ∘ f) (w ∘ f) h :=
  ⟨fun _ => H.lo_nonneg _, fun _ => H.nonneg _, fun _ => H.le _,
    fun _ _ he => H.disjoint (hf.ne he)⟩

lemma empty [IsEmpty ι] : Fits lo w h :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun i => isEmptyElim i⟩

lemma singleton [Subsingleton ι] {x : ℝ} (hx : 0 ≤ x) :
    Fits (fun _ : ι => 0) (fun _ => x) x :=
  ⟨fun _ => le_rfl, fun _ => hx, fun _ => zero_add _ |>.le,
    fun _ _ he => (he (Subsingleton.elim _ _)).elim⟩


private lemma sep {x y z t : ℝ} (hyz : y ≤ z) : Disjoint (Set.Ico x y) (Set.Ico z t) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge (hyz.trans h₂.1)

/-- Place the second collection just after the first. -/
lemma append {lo' w' : κ → ℝ} {h' : ℝ} (H : Fits lo w h) (H' : Fits lo' w' h')
    (hh : 0 ≤ h) (hh' : 0 ≤ h') :
    Fits (Sum.elim lo (fun i => h + lo' i)) (Sum.elim w w') (h + h') := by
  constructor
  · rintro (i|i)
    · exact H.lo_nonneg _
    · exact add_nonneg hh (H'.lo_nonneg _)
  · rintro (i|i)
    · exact H.nonneg _
    · exact H'.nonneg _
  · rintro (i|i)
    · exact (H.le i).trans (le_add_of_nonneg_right hh')
    · exact le_trans (add_assoc ..).le (add_le_add le_rfl (H'.le i))
  · rintro (i|i) (j|j) he
    · exact H.disjoint (fun hij => he (hij ▸ rfl))
    · exact sep ((H.le i).trans (le_add_of_nonneg_right (H'.lo_nonneg j)))
    · exact (sep ((H.le j).trans (le_add_of_nonneg_right (H'.lo_nonneg i)))).symm
    · apply Set.disjoint_left.mpr
      rintro x ⟨hi, hi'⟩ ⟨hj, hj'⟩
      simp only [Sum.elim_inr] at hi hi' hj hj'
      have hx : x - h ∈ Set.Ico (lo' i) (lo' i + w' i) := by constructor <;> linarith
      exact Set.disjoint_left.mp (H'.disjoint (i := i) (j := j)
        (fun hij => he (hij ▸ rfl))) hx (by constructor <;> linarith)


lemma pack [Fintype ι] (hw : ∀ i, 0 ≤ w i) (hh : ∑ i, w i ≤ h) : ∃ lo, Fits lo w h := by
  let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let s (i : ι) := Finset.univ.filter (· < i)
  let lo i := ∑ j ∈ s i, w j
  have H (i) : lo i + w i = ∑ j ∈ insert i (s i), w j := by
    rw [Finset.sum_insert (by simp [s]), add_comm]
  refine ⟨lo, fun _ => Finset.sum_nonneg (fun _ _ => hw _), hw, ?_, ?_⟩
  · intro i
    rw [H]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => hw _)).trans hh
  · have hsep {i j : ι} (hij : i < j) : lo i + w i ≤ lo j := by
      rw [H]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw _)
      intro k
      simp [s]
      exact fun h => h.elim (· ▸ hij) (·.trans hij)
    intro i j he
    exact (lt_or_gt_of_ne he).elim (fun h => sep (hsep h)) (fun h => (sep (hsep h)).symm)


/-- Reserve an initial portion for the extra index. -/
lemma pack_extra [Fintype ι] {x : ℝ} (hw : ∀ i, 0 ≤ w i) (hx : 0 ≤ x)
    (hh : x + ∑ i, w i ≤ h) :
    ∃ lo, Fits (Sum.elim lo (fun _ : Unit => 0)) (Sum.elim w (fun _ => x)) h := by
  obtain ⟨lo, H⟩ := pack hw le_rfl
  have H' := (((singleton (ι := Unit) hx).append H hx
    (Finset.sum_nonneg (fun _ _ => hw _))).mono hh).reindex (Equiv.sumComm _ _).injective
  refine ⟨fun i => x + lo i, ?_⟩
  convert H' using 1 <;> ext y <;> cases y <;> rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Fits
