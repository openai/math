module

public import OAI.NumberTheory.Langlands.AG.GLocalization
public import OAI.NumberTheory.Langlands.AG.SplitAPI

/-!
# Frobenius splitting from localization
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace G

open GLengthExact GLocalization

private lemma int_induction {P : ℤ → Prop} (i : ℤ)
    (neg : ∀ i, i < 0 → P i) (step : ∀ i, P (i-1) → P i) : P i := by
  suffices ∀ n : ℕ, ∀ i : ℤ, i < n → P i from this i.toNat.succ i (by omega)
  intro n
  induction n with
  | zero => simpa using neg
  | succ n ih => exact fun i hi => step i (ih _ (by omega))

private lemma from_induction {a : ℤ} {P : ∀ i : ℤ, a ≤ i → Prop}
    (start : P a le_rfl) (step : ∀ i (hi : a ≤ i-1), P (i-1) hi → P i (by omega)) :
    ∀ i h, P i h := by
  intro i h
  suffices ∀ n : ℕ, ∀ i (h : a ≤ i), i ≤ a + n → P i h from
    this (i-a).toNat i h (by omega)
  intro n
  induction n with
  | zero => intro i h e; have : i = a := (by omega); subst i; exact start
  | succ n ih =>
    intro i h e
    rcases h.eq_or_lt with rfl|l
    · exact start
    exact step i (by omega) (ih _ _ (by omega))

variable {k : Type} [Field k] [GBasic k] [GFrAPI k] [GLocalization k]
variable {X : Space k} [QP X] {i j : ℤ}
variable (hw : Function.Injective (weight k))
include hw

private lemma bounded (i : ℤ) :
    ∀ z : filt X i, z ∈ gradeLE (eig _) i := by
  apply int_induction i
  · intro i hi
    have e : dimLE X i = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hi.not_ge ((iDim_nonneg x).trans hx)
    change ∀ z : G (dimLE X i), z ∈ gradeLE (eig _) i
    rw [e]
    intro z
    rw [empty z]; exact Submodule.zero_mem _
  intro i ih z
  let s := dimLE X i
  let t := dimLE X (i-1)
  have l : i - 1 ≤ i := by omega
  have surj (x : G t) : ∃ y ∈ gradeLE (eig s) i,
      fr s y - weight k i • y = incl t s x := by
    refine gradeLE_induction (ih x) ?_ ?_
    · intro j hj x hx
      have hx' := include_eig (dimLE_mono l) hx
      let c := weight k j - weight k i
      have hn : c ≠ 0 := sub_ne_zero.mpr (hw.ne (by omega))
      refine ⟨c⁻¹ • incl t s x, Submodule.smul_mem _ _
        (gradeLE_mono _ (hj.trans l) (grade_le _ _ hx')), ?_⟩
      rw [map_smul, mem_eig.mp hx', smul_comm (weight k i), ← smul_sub,
        ← sub_smul, inv_smul_smul₀ hn]
    · rintro _ _ ⟨y,hy,ey⟩ ⟨z,hz,ez⟩
      exact ⟨y+z, Submodule.add_mem _ hy hz, by
        rw [map_add,smul_add,add_sub_add_comm,ey,ez,map_add]⟩
  obtain ⟨x,e⟩ := cycle_exact X i (fr _ z - weight k i • z)
    (by rw [map_sub, cycle_fr, map_smul, sub_self])
  obtain ⟨y,hy,ey⟩ := surj x
  have hz : z-y ∈ eig s i := by
    rw [mem_eig, map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub]
    exact (ey.trans e).symm
  exact sub_add_cancel z y ▸ Submodule.add_mem _ (grade_le _ _ hz) hy

private lemma split_filt (X : Space k) [QP X] (i : ℤ) :
    SplitGrading (eig (dimLE X i)) := by
  apply split_eigen hw
  apply top_unique
  intro x _
  refine gradeLE_induction (bounded hw i x)
    (fun j _ _ hy => Submodule.subset_span ⟨j,hy⟩) ?_
  exact fun _ _ ha hb => Submodule.add_mem _ ha hb

omit hw [GBasic k] [GFrAPI k] in
private lemma upper (X : Space k) [QP X] (i : ℤ) :
    ∃ m ≥ i, dimLE X m = Set.univ := by
  have h := GLengthAPI.dim_finite X
  obtain ⟨n,hn⟩ := exists_dim_le_nat h
  exact ⟨max i n, le_max_left _ _, Set.eq_univ_of_univ_subset
    (((dim_le_nat h n).mp hn).trans (dimLE_mono (le_max_right _ _)))⟩

private lemma split_all (X : Space k) [QP X] : SplitGrading (grading X) := by
  obtain ⟨m,-,e⟩ := upper X 0
  change SplitGrading (eig (Set.univ : Set X.Pt))
  rw [← e]; exact split_filt hw X m

private lemma le_filt (z : filt X i) :
    incl _ _ z ∈ gradeLE (grading X) i := by
  refine gradeLE_induction (bounded hw i z) ?_ ?_
  · intro j hj x hx
    exact gradeLE_mono _ hj (grade_le _ _ (include_eig (Set.subset_univ _) hx))
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

omit [GBasic k] [GFrAPI k] in
private lemma cycle_zero {z : filt X i} (hz : z ∈ eig _ j) (hne : j ≠ i) :
    cycle X i z = 0 := by
  have e := cycle_fr X i z
  rw [mem_eig.mp hz,map_smul, ← sub_eq_zero, ← sub_smul] at e
  exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (hw.ne hne))

private lemma cycle_proj (z : filt X i) :
    cycle X i (gradeProj (eig _) i z) = cycle X i z := by
  induction z using (split_filt hw X i).inductionOn with
  | homog j z hz =>
    rw [(split_filt hw X i).proj_eq i hz]
    split
    · rfl
    · rename_i h; rw [cycle_zero hw hz (Ne.symm h), map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]

private lemma range_aux (j : ℤ) :
    ∀ m, j ≤ m → ∀ z : filt X m, z ∈ eig _ j →
      ∃ x : filt X j, incl _ _ x = z := by
  refine from_induction (fun z _ => ⟨_,incl_id _ z⟩) ?_
  intro m hm ih z hz
  obtain ⟨y,e⟩ := cycle_exact X m z (cycle_zero hw hz (by omega))
  have l := dimLE_mono (X := X) (show m-1 ≤ m by omega)
  have s := split_filt hw X (m-1)
  have t := split_filt hw X m
  obtain ⟨x,hx⟩ := ih _ (s.proj_mem j y)
  refine ⟨x, ?_⟩
  rw [← incl_incl (dimLE_mono hm) l, hx, s.map_proj t _ (fun _ _ => include_eig l),
    e, t.proj_self hz]

private lemma range_all (X : Space k) [QP X] (i : ℤ) :
    (incl (dimLE X i) Set.univ).range = gradeLE (grading X) i := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact le_filt hw x
  · intro z hz
    refine gradeLE_induction hz ?_ (fun _ _ => Submodule.add_mem _)
    intro j hj z hz
    obtain ⟨m,l,e⟩ := upper X j
    have aux : ∀ z : G Set.univ, z ∈ eig (Set.univ : Set X.Pt) j →
        ∃ x : filt X j, incl _ _ x = z := by
      rw [← e]; exact range_aux hw j m l
    obtain ⟨x,rfl⟩ := aux z hz
    exact ⟨_,incl_incl (dimLE_mono hj) (Set.subset_univ _) x⟩

omit [GBasic k] in
private lemma ker_aux {z : filt X i} (hz : z ∈ eig _ i) :
    ∀ m, i+1 ≤ m → incl _ (dimLE X m) z = 0 → incl _ (dimLE X (i+1)) z = 0 := by
  refine from_induction (fun h => h) ?_
  intro m hm ih h
  apply ih
  have l := dimLE_mono (X := X) (show i ≤ m-1 by omega)
  rw [← incl_incl l (dimLE_mono (by omega))] at h
  exact eigen_inter_zero (hw.ne (by omega)) (include_eig l hz)
    (ker_eigen X m _ h)

private lemma real_aux (z : filt X i) :
    realize X (cycle X i z) = gradeProj (grading X) i (incl _ _ z) := by
  have c : ∀ c ∈ Cy.graded X i, ∃ x : filt X i,
      cycle X i x = c ∧ gradeProj (grading X) i (incl _ _ x) = realize X c := by
    intro c hc
    refine Cy.supported_induction hc ?_ ?_ ?_ ?_
    · exact ⟨0,by simp⟩
    · rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
      exact ⟨x+y, by simp [hx,hy]⟩
    · rintro r _ ⟨x,rfl,hx⟩
      exact ⟨r • x, by simp [hx]⟩
    · intro x h
      change iDim x = i at h
      refine ⟨_,cycle_point h,?_⟩
      rw [incl_cl (Set.subset_univ _) (point_cohDim h.le), realize_gen, h]
  obtain ⟨x,hx,e⟩ := c (cycle X i z) (by rw [← cycle_range]; exact ⟨_,rfl⟩)
  obtain ⟨y,hy⟩ := cycle_exact X i (x-z) (by rw [map_sub,hx,sub_self])
  rw [← e, ← sub_eq_zero, ← map_sub, ← map_sub, ← hy,
    incl_incl (dimLE_mono (by omega)) (Set.subset_univ _)]
  exact (split_all hw X).le_iff.mp (le_filt hw y) i (by omega)

private lemma real_ker {c : Cy X} (hc : c ∈ Cy.graded X i) (h : realize X c = 0) :
    ∃ z : filt X i, cycle X i z = c ∧ incl _ (dimLE X (i+1)) z = 0 := by
  rw [← cycle_range] at hc
  obtain ⟨z,rfl⟩ := hc
  obtain ⟨m,l,e⟩ := upper X (i+1)
  have s := split_filt hw X i
  refine ⟨_,cycle_proj hw z, ker_aux hw (s.proj_mem i z) m l ?_⟩
  rw [e,s.map_proj (split_all hw X) _ (fun _ _ => include_eig (Set.subset_univ _))]
  exact (real_aux hw z).symm.trans h

omit hw in
theorem splitAPI_of_char (hc : 1 < ringChar k) : GSplitAPI k := by
  have h : (1 : ℚ) < ringChar k := by exact_mod_cast hc
  have hw : Function.Injective (weight k) := (zpow_right_strictMono₀ h).injective
  exact {
    weight_injective := hw
    weight_ne := fun i => zpow_ne_zero i (zero_lt_one.trans h).ne'
    split := split_all hw
    incl_range := range_all hw
    realize_cycle := fun _ _ _ => real_aux hw
    realize_ker := real_ker hw
  }

end G
end OAI.NumberTheory.Langlands.AG
