module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Elimination

/-!
# Graded congruence diagonalization

`HMat.Graded.exists_diag`: diagonalize by invertible graded congruence,
when each coefficient ring is a star division subring.

`HMat.Graded.exists_diag_row`: for PSD matrices, simultaneously send a
chosen nonzero graded row to a coordinate vector at a chosen pivot.

More generally, we diagonalize over coefficient subrings with an abstract
"good pivot" property. Later used for p-local diagonalization at odd primes.
-/

noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.HMat

public section

/-- In any set of real coefficients there is a "good pivot" dividing all
coefficients with real pairings realizable by differences (up to a factor 4). -/
@[expose] def HasPivots (R : Set ℍ) : Prop :=
  ∀ D : Set ℝ, D.Nonempty → (∀ d ∈ D, (d : ℍ) ∈ R) →
    ∃ d ∈ D, ∀ x ∈ R, x ≠ 0 →
      (∀ y ∈ R, ∃ a ∈ D, ∃ b ∈ D, a - b = 4 * (x*y).re) →
      ∃ z ∈ R, (d : ℍ) * z = x

lemma hasPivots_field (F : QField) : HasPivots F := by
  intro D hD hm
  by_cases hn : ∃ d ∈ D, d ≠ 0
  · obtain ⟨d,hd,hz⟩ := hn
    refine ⟨d,hd,fun x hx _ _ => ⟨(d:ℍ)⁻¹ * x, mul_mem (inv_mem (hm d hd)) hx, ?_⟩⟩
    exact mul_inv_cancel_left₀ (fun h => hz (congrArg (fun x : ℍ => x.re) h)) _
  · push Not at hn
    obtain ⟨d,hd⟩ := hD
    refine ⟨d,hd,fun x hx nz h => False.elim ?_⟩
    obtain ⟨a,ha,b,hb,he⟩ := h _ (star_mem hx)
    rw [hn a ha,hn b hb,Quaternion.self_mul_star,Quaternion.re_coe] at he
    exact Quaternion.normSq_ne_zero.mpr nz (by linarith)

end

variable {ι C S : Type} [SetLike S ℍ] {A : HMat ι} {c : ι → C} {s : Finset ι} {i : ι}

private lemma plus_minus (p x z y : ℍ) :
    (p + x*y + star y * (star x + z*y)).re -
    (p + x*(-y) + star (-y) * (star x + z * (-y))).re = 4 * (x*y).re := by
  simp only [mul_neg, star_neg, mul_add, neg_mul, neg_neg,
    ← star_mul, Quaternion.re_add, Quaternion.re_neg, Quaternion.re_star]
  ring

section pivots

variable [SubringClass S ℍ] [StarMemClass S ℍ] {K : C → S}

/-- Isolate one more row using a good pivot. -/
private lemma isolate_one (hg : A.Graded K c) (hs : A.On s) (hi : i ∈ s)
    (hpiv : HasPivots (K (c i))) :
    ∃ P : QMat ι ι, P.IsFrame K c s ∧ (A.pull P).Lone i ∧
      ∀ j, A.Lone j → (A.pull P).Lone j := by
  classical
  -- Possible pivots when keeping already isolated rows.
  let D := {d : ℝ | ∃ P : QMat ι ι, P.IsFrame K c s ∧
    (∀ k, k ≠ i → A.Lone k → (A.pull P).Lone k) ∧ d = (A.pull P).diagonal i}
  have hD : D.Nonempty :=
    ⟨_,.diagId s,.diagId _,fun k _ hk => by rwa [hs.pull_diagId],rfl⟩
  have hm : ∀ d ∈ D, (d : ℍ) ∈ K (c i) := by
    rintro _ ⟨P,hP,_,rfl⟩
    rw [coe_diagonal]
    exact (hg.pull hP.graded).mem i i
  obtain ⟨_,⟨P,hP,hl,rfl⟩,hp⟩ := hpiv D hD hm
  let B := A.pull P
  have bg : B.Graded K c := hg.pull hP.graded
  have bs : B.On s := on_pull A hP.on.2
  -- Pivot divides every off-diagonal entry in the row, by polarization.
  have hd (j) (hij : i ≠ j) (nz : B i j ≠ 0) :
      ∃ z ∈ K (c i), B i i * z = B i j := by
    rw [← coe_diagonal]
    refine hp _ (bg.mem i j) nz (fun y hy => ?_)
    have mem (t : ℍ) (ht : t ∈ K (c i)) :
        (B i i + B i j * t + star t * (B j i + B j j * t)).re ∈ D := by
      let v := QMat.single () i t
      have vg : v.Graded K (fun _ => c j) c := by
        rw [← bg.color nz]
        apply QMat.Graded.single
        · rfl
        · exact ht
      have hf := QMat.isFrame_shear_of_zero (bs.2 nz) vg (QMat.cols_single _ hi t)
        (by simp [v,QMat.single_apply,hij.symm])
      refine ⟨_,hP.mul hf,?_,?_⟩
      · intro k hki hk
        have lk := hl k hki hk
        have hkj : k ≠ j := by
          rintro rfl
          exact nz (lk.flip hij)
        rw [pull_mul]
        exact lk.pull_shear bs hkj (by simp [v,QMat.single_apply,hki])
      · rw [pull_mul]
        change _ = (B.pull (.shear s j v) i i).re
        rw [bs.pull_shear, show v () i = t by simp [v,QMat.single_apply]]
    refine ⟨_, mem y hy, _, mem (-y) (neg_mem hy), ?_⟩
    rw [← B.star_apply i j]
    exact plus_minus _ _ _ _
  obtain ⟨Q,hQ,li,lkeep,_⟩ := bg.exists_isolate bs hi hd
  refine ⟨_,hP.mul hQ,?_⟩
  rw [pull_mul]
  refine ⟨li,fun j hj => ?_⟩
  by_cases hji : j = i
  · rwa [hji]
  · exact lkeep j (hl j hji hj)

public lemma Graded.exists_diag_of_hasPivots (hg : A.Graded K c) (s : Finset ι)
    (hp : ∀ k, HasPivots (K k)) :
    ∃ P : QMat ι ι, P.IsFrame K c s ∧ (A.pull P).Diagonal := by
  classical
  have h (t : Finset ι) (ht : t ⊆ s) :
      ∃ P : QMat ι ι, P.IsFrame K c s ∧ ∀ i ∈ t, (A.pull P).Lone i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_,.diagId _,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨hi,hs'⟩ := Finset.insert_subset_iff.mp ht
      obtain ⟨P,hP,l⟩ := ih hs'
      obtain ⟨Q,hQ,li,lkeep⟩ :=
        isolate_one (hg.pull hP.graded) (on_pull A hP.on.2) hi (hp _)
      refine ⟨_,hP.mul hQ,?_⟩
      rw [pull_mul]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact li
      · exact lkeep j (l j hj)
  obtain ⟨P,hP,l⟩ := h s (by rfl)
  refine ⟨P,hP,?_⟩
  intro i j hij
  by_cases hi : i ∈ s
  · exact l i hi hij
  · exact (on_pull A hP.on.2).lone hi hij

end pivots

public section

variable {F : C → QField}

/-- Diagonalize by graded congruence, invertible on `s`. -/
lemma Graded.exists_diag (hg : A.Graded F c) (s : Finset ι) :
    ∃ P : QMat ι ι, P.IsFrame F c s ∧ (A.pull P).Diagonal :=
  hg.exists_diag_of_hasPivots s (fun _ => hasPivots_field _)

private lemma psd_divides (hg : A.Graded F c) (h : 0 ≤ A) {i j} (nz : A i j ≠ 0) :
    ∃ z ∈ F (c i), A i i * z = A i j := by
  have hi : A i i ≠ 0 := by
    intro he
    have hq : A.quad (.unitCol i) = 0 := by rw [quad_unitCol,diagonal,he]; rfl
    exact nz (by rw [← star_apply, ← QMat.mul_unitCol_apply A.mat i j (),
      (quad_eq_zero h).mp hq, QMat.zero_apply, star_zero])
  exact ⟨_, mul_mem (inv_mem (hg.mem i i)) (hg.mem i j), mul_inv_cancel_left₀ hi _⟩

/-- PSD diagonalization simultaneously normalizing a graded row. -/
lemma Graded.exists_diag_row {k} {u : QRow ι} (hg : A.Graded F c) (h : 0 ≤ A)
    (hu : u.Graded F (fun _ => k) c) (hs : u.Cols s) (hi : u () i ≠ 0) :
    ∃ P : QMat ι ι, P.IsFrame F c s ∧ (A.pull P).Diagonal ∧ u * P = QMat.unitRow i := by
  classical
  have aux (t : Finset ι) (ht : t ⊆ s.erase i) :
      ∃ P : QMat ι ι, P.IsFrame F c s ∧ u * P = QMat.unitRow i ∧
        ∀ j ∈ t, (A.pull P).Lone j := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨P,hP,e⟩ := hu.exists_normalize hs hi
      exact ⟨P,hP,e,by simp⟩
    | @insert j t _ ih =>
      obtain ⟨hj,ht'⟩ := Finset.insert_subset_iff.mp ht
      obtain ⟨P,hP,e,l⟩ := ih ht'
      obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
      have bg := hg.pull hP.graded
      obtain ⟨Q,hQ,lj,lkeep,e'⟩ := bg.exists_isolate (on_pull A hP.on.2) hjs
        (fun _ _ => psd_divides bg (pull_nonneg h P))
      refine ⟨_,hP.mul hQ,?_,?_⟩
      · rw [← QMat.mul_assoc,e,e' i (hs hi) hne.symm]
      rw [pull_mul]
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact lj
      · exact lkeep k (l k hk)
  obtain ⟨P,hP,e,l⟩ := aux (s.erase i) (by rfl)
  have lone (j) (hne : j ≠ i) : (A.pull P).Lone j := by
    by_cases hj : j ∈ s
    · exact l j (Finset.mem_erase.mpr ⟨hne,hj⟩)
    · exact (on_pull A hP.on.2).lone hj
  refine ⟨P,hP,?_,e⟩
  intro j k hjk
  by_cases hji : j = i
  · subst j
    exact (lone k hjk.symm).flip hjk
  · exact lone j hji hjk

end
end OAI.NumberTheory.BSD.RADCOM.HMat
