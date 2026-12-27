module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeometryPoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth

/-!
# Vector growth computation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.VectorGrowth

lemma sup'_apply {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → Pole) (x : Label) :
    s.sup' hs f x = s.sup' hs (fun i => f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons _ _ _ hs ih => rw [Finset.sup'_cons hs, Finset.sup'_cons hs, sup_apply, ih]

variable {ι : Type} [Fintype ι] {z : ι → Qbar} {F : Level}

@[simp] lemma vecGrowth_zero : vecGrowth (0 : ι → Qbar) = 0 := by
  simp [vecGrowth]

lemma vecGrowth_fits (z : ι → Qbar) (i : ι) : (vecGrowth z).Fits (z i) := by
  classical
  by_cases h : z i = 0
  · rw [h]
    exact .zero _
  apply (Fits.self _).mono
  unfold vecGrowth
  rw [_root_.dite_eq_left (by exact ⟨i, by simp [h]⟩)]
  exact Finset.le_sup' (f := fun i => growth (z i)) (by simp [h])

lemma vecGrowth_eq (hz : z ≠ 0) (x : Label) :
    ∃ i, z i ≠ 0 ∧ vecGrowth z x = growth (z i) x := by
  classical
  obtain ⟨j, hj : z _ ≠ 0⟩ := Function.ne_iff.mp hz
  have h : (Finset.univ.filter fun i => z i ≠ 0).Nonempty := ⟨j, by simpa⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' h (fun i => growth (z i) x)
  refine ⟨_, (Finset.mem_filter.mp hi).2, ?_⟩
  simp only [vecGrowth, _root_.dite_eq_left h, sup'_apply]
  exact he

lemma isPin_vecGrowth (z : ι → Qbar) : (vecGrowth z).IsPin := by
  rintro t
  rcases eq_or_ne z 0 with rfl|hz
  · simp
  · obtain ⟨_,_,he⟩ := vecGrowth_eq hz (.inr t)
    rw [he, growth_inr]

@[simp] lemma vecGrowth_inr (z : ι → Qbar) (t) : vecGrowth z (.inr t) = 0 :=
  isPin_vecGrowth z t

lemma vecGrowth_attain (hz : z ≠ 0) (u : AbsPlace) :
    ∃ i, Real.exp (vecGrowth z (.inl u)) = u.abs (z i) := by
  obtain ⟨i,hi,he⟩ := vecGrowth_eq hz (.inl u)
  exact ⟨i, by rw [he, growth_inl, Real.exp_log (u.abs.pos_iff.mpr hi)]⟩

lemma exp_vecGrowth [Nonempty ι] (hz : z ≠ 0) (u : AbsPlace) :
    Real.exp (vecGrowth z (.inl u)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => u.abs (z i)) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ => vecGrowth_fits _ i u)
  obtain ⟨i,hi⟩ := vecGrowth_attain hz u
  exact hi.trans_le (Finset.le_sup' (f := fun i => u.abs (z i)) (Finset.mem_univ i))

lemma vecGrowth_inl [Nonempty ι] (z : ι → Qbar) (u : AbsPlace) :
    vecGrowth z (.inl u) =
      Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i => u.abs (z i))) := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp
  rw [← exp_vecGrowth hz, Real.log_exp]

lemma vecGrowth_le (hz : z ≠ 0) {p : Pole} (h : ∀ i, p.Fits (z i)) :
    vecGrowth z ≤ p.pin := by
  rintro (u|t)
  · rw [pin_inl, ← Real.exp_le_exp]
    obtain ⟨i,he⟩ := vecGrowth_attain hz u
    exact he.trans_le (h i u)
  · simp

lemma width_vecGrowth_nonneg (z : ι → Qbar) : 0 ≤ (vecGrowth z).width := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  rw [← (isPin_vecGrowth z).pin_eq]
  exact (vecGrowth_fits z i).width_nonneg hi

private lemma vecGrowth_smul_le (hz : z ≠ 0) {a : Qbar} (ha : a ≠ 0) :
    vecGrowth (a • z) ≤ growth a + vecGrowth z := by
  rw [← ((isPin_growth a).add (isPin_vecGrowth z)).pin_eq]
  exact vecGrowth_le (smul_ne_zero ha hz) fun i => (Fits.self _).mul (vecGrowth_fits _ i)

lemma vecGrowth_smul (hz : z ≠ 0) {a : Qbar} (ha : a ≠ 0) :
    vecGrowth (a • z) = growth a + vecGrowth z := by
  refine le_antisymm (vecGrowth_smul_le hz ha) ?_
  rw [← le_neg_add_iff_add_le]
  simpa [ha] using vecGrowth_smul_le (smul_ne_zero ha hz) (inv_ne_zero ha)

lemma width_vecGrowth_smul {a : Qbar} (ha : a ≠ 0) (z : ι → Qbar) :
    (vecGrowth (a • z)).width = (vecGrowth z).width := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp
  rw [vecGrowth_smul hz ha, width_add, width_growth, zero_add]

omit [Fintype ι] in
private lemma atLevel_sup' (F : Level) {s : Finset ι} (hs : s.Nonempty)
    (f : ι → Pole) (h : ∀ i, (f i).AtLevel F) : (s.sup' hs f).AtLevel F := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simpa using h _
  | cons _ _ _ hs ih =>
    rw [Finset.sup'_cons hs]
    exact (h _).sup ih

lemma vecGrowth_atLevel (z : ι → F) : (vecGrowth fun i => (z i : Qbar)).AtLevel F := by
  unfold vecGrowth
  dsimp
  split
  · exact atLevel_sup' F _ _ fun i => growth_atLevel _
  exact .zero _

variable [Nonempty ι]

lemma down_vecGrowth (z : ι → F) (v : Place F) :
    (vecGrowth fun i => (z i : Qbar)).down F v =
      Real.log (Finset.univ.sup' Finset.univ_nonempty fun i =>
        ‖algebraMap F v.Completion (z i)‖) := by
  simp only [down_eq, vecGrowth_inl, AbsPlace.abs_coe]
  rw [Level.res_above]

lemma width_vecGrowth (z : ι → F) :
    (vecGrowth fun i => (z i : Qbar)).width =
      ∑ᶠ v : Place F, Real.log (Finset.univ.sup' Finset.univ_nonempty fun i =>
        ‖algebraMap F v.Completion (z i)‖) * F.mass v := by
  rw [← (isPin_vecGrowth _).pin_eq, (vecGrowth_atLevel z).width_pin]
  simp only [down_vecGrowth]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.VectorGrowth
