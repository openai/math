module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Unary
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Pencil
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Decompose
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Integral

/-!
# Tower laws via diagonalization

The unary nonnegativity and pencil lift cases extend to diagonal widths
by external Künneth. Then diagonalize by congruence on a finite support,
simultaneously with the pencil direction for lifting.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open HMat

variable {T : Tower} {W V : HMat ℕ} {I : Finset ℕ} {s t a : T.A} {P Q : QMat ℕ ℕ}

private lemma diag_split (hd : W.Diagonal) (hW : W.Allowed) (i : ℕ) :
    ∃ (q : ℚ) (B : HMat ℕ) (J : Finset ℕ), (q : ℝ) = W.diagonal i ∧
      B.Width J ∧ Disjoint {i} J ∧ W = q • diagId {i} + B := by
  choose q hq using hW.rat_diagonal
  obtain ⟨I,hI⟩ := W.exists_on
  let f (j : ℕ) := q j • diagId {j}
  let J := (insert i I).erase i
  refine ⟨q i, ∑ j ∈ J, f j, J,hq i,.sum (fun j hj =>
    ((Width.diagId _).rat_smul _).mono (Finset.singleton_subset_iff.mpr hj)), by simp [J], ?_⟩
  rw [show q i • diagId {i} = f i from rfl, Finset.add_sum_erase _ _ (Finset.mem_insert_self ..)]
  simp only [f, ← Rat.cast_smul_eq_qsmul ℝ,hq]
  exact hd.eq_sum (hI.mono (Finset.subset_insert ..))

private lemma diag_support (hd : W.Diagonal) :
    ∃ I, W.On I ∧ ∀ i ∈ I, W i i ≠ 0 := by
  classical
  obtain ⟨I,hI⟩ := W.exists_on
  refine ⟨I.filter (fun i => W i i ≠ 0),⟨?_,?_⟩,fun _ hi => (Finset.mem_filter.mp hi).2⟩
  all_goals
    intro i j nz
    have : i = j := by_contra fun h => nz (hd h)
    subst j
    exact Finset.mem_filter.mpr ⟨hI.1 nz,nz⟩

variable [T.BasicLaws]

private lemma back (hP : P.Allowed) (hQ : Q.Allowed) (e : P*Q = QMat.diagId I)
    (hI : W.On I) (hs : s ∈ T.H W) :
    T.pull Q (T.pull P s) = s := by
  rw [T.pull_pull hQ hP, e, T.pull_diagId hI hs]

private lemma pull_congr_diag (hd : W.Diagonal)
    (hP : P.Allowed) (hQ : Q.Allowed) (hs : s ∈ T.H W)
    (e : W.mat * P = W.mat * Q) : T.pull P s = T.pull Q s := by
  obtain ⟨I,hI,hn⟩ := diag_support hd
  have he : QMat.diagId I * P = QMat.diagId I * Q := by
    apply QMat.ext
    intro i j
    rw [QMat.diagId_mul_apply, QMat.diagId_mul_apply]
    split
    · next hi =>
      apply mul_left_cancel₀ (hn i hi)
      rw [← hd.mul_apply, ← hd.mul_apply, e]
    · rfl
  rw [← T.pull_diagId hI hs, T.pull_pull hP (.diagId I), T.pull_pull hQ (.diagId I), he]

private lemma pull_congr
    (hP : P.Allowed) (hQ : Q.Allowed) (hs : s ∈ T.H W)
    (e : W.mat * P = W.mat * Q) : T.pull P s = T.pull Q s := by
  obtain rfl | hne := eq_or_ne s 0
  · simp
  obtain ⟨I,hI⟩ := W.exists_on
  obtain ⟨F,hF,d⟩ := (T.allowed hs hne).exists_diag I
  obtain ⟨G,hG,hFG,-⟩ := hF.symm
  rw [← back hF.graded hG.graded hFG hI hs, T.pull_pull hP hG.graded, T.pull_pull hQ hG.graded]
  apply pull_congr_diag d (hG.graded.mul hP) (hG.graded.mul hQ) (T.pull_mem hF.graded hs)
  have he : (W.pull F).mat * G = F.adj * W.mat := by
    rw [mat_pull, QMat.mul_assoc, hFG, QMat.mul_assoc, hI.2.mul_diagId]
  rw [← QMat.mul_assoc _ G P, ← QMat.mul_assoc _ G Q, he, QMat.mul_assoc,
    QMat.mul_assoc, e]

variable [Curve.WidthRank] [T.CoreBridge] [T.Levels]

private lemma nonneg_diag (hd : W.Diagonal) (ha : a ∈ T.H W) (hne : a ≠ 0) :
    0 ≤ W := by
  have h (i : ℕ) : 0 ≤ W.diagonal i := by
    obtain ⟨q,B,J,hq,hB,hJ,e⟩ := diag_split hd (T.allowed ha hne) i
    rw [e] at ha
    rw [← hq]
    by_contra hn
    apply hne
    refine T.kunneth_induction ((Width.diagId _).rat_smul _) hB hJ ha ?_ ?_
    · intro x y hx _
      obtain rfl | hx0 := eq_or_ne x 0
      · exact zero_mul _
      · exact (hn (by exact_mod_cast nonneg_unary hx hx0)).elim
    · intro x y _ _ hx hy
      rw [hx,hy,add_zero]
  obtain ⟨I,hI⟩ := W.exists_on
  rw [hd.eq_sum hI]
  exact Finset.sum_nonneg fun i _ => smul_nonneg (h i) (diagId_nonneg _)

private lemma nonneg (ha : a ∈ T.H W) (hne : a ≠ 0) : 0 ≤ W := by
  obtain ⟨I,hI⟩ := W.exists_on
  obtain ⟨F,hF,d⟩ := (T.allowed ha hne).exists_diag I
  obtain ⟨G,hG,hFG,-⟩ := hF.symm
  have hn : T.pull F a ≠ 0 := by
    intro hz; apply hne
    rw [← back hF.graded hG.graded hFG hI ha, hz, map_zero]
  have := pull_nonneg (nonneg_diag d (T.pull_mem hF.graded ha) hn) G
  rwa [← pull_mul, hFG, hI.pull_diagId] at this

private lemma lift_diag {r : ℝ}
    (h : T.Pencil W s t) (i : ℕ) (q : ℚ) (hq : 0 < q) (e : W = q • diagId {i})
    (hd : V.Diagonal) (hV : V.Allowed) (ha : a ∈ T.H V)
    (hr : 2 < r) (hle : r • W ≤ V) :
    ∃ x ∈ T.H (V-W), ∃ y ∈ T.H (V-W), a = s*x + t*y := by
  subst W
  obtain ⟨v,B,J,hv,hB,hJ,e⟩ := diag_split hd hV i
  have hvq : 2*q < v := by
    have := diagonal_mono hle i
    rw [← Rat.cast_smul_eq_qsmul ℝ, smul_smul, diagonal_smul, diagonal_diagId,
      ite_eq_left (Finset.mem_singleton_self i), mul_one, ← hv] at this
    exact_mod_cast (mul_lt_mul_of_pos_right hr (by positivity)).trans_le this
  subst V
  rw [add_sub_right_comm]
  refine T.kunneth_induction ((Width.diagId _).rat_smul _) hB hJ ha ?_ ?_
  · intro u b hu hb
    obtain ⟨x,hx,y,hy,rfl⟩ := pencil_lift_unary h hq.le hu hvq
    exact ⟨_,T.mul_mem hx hb,_,T.mul_mem hy hb,by ring⟩
  · rintro a₁ a₂ _ _ ⟨x,hx,y,hy,rfl⟩ ⟨u,hu,v,hv,rfl⟩
    exact ⟨_,add_mem hx hu,_,add_mem hy hv,by ring⟩

private lemma pencil_lift (h : T.Pencil W s t) (hw : W.Step) (ha : a ∈ T.H V)
    (hr : ∃ r : ℝ, 2 < r ∧ r • W ≤ V) :
    ∃ x ∈ T.H (V-W), ∃ y ∈ T.H (V-W), a = s*x + t*y := by
  obtain rfl | hW := eq_or_ne W 0
  · exact pencil_lift_dim h ha (Filter.Eventually.of_forall (by
      intro D; rw [sub_zero, sub_zero, two_mul]))
  obtain rfl | ha0 := eq_or_ne a 0
  · exact ⟨0,zero_mem _,0,zero_mem _,by simp⟩
  obtain ⟨r,hr,hle⟩ := hr
  have hV := T.allowed ha ha0
  obtain ⟨I,hI⟩ := W.exists_on
  obtain ⟨J,hJ⟩ := V.exists_on
  have hIW : W.On (I ∪ J) := hI.mono Finset.subset_union_left
  have hIV : V.On (I ∪ J) := hJ.mono Finset.subset_union_right
  obtain ⟨F,hF,d,i,-,q,hq,e⟩ := hV.exists_diag_step (nonneg ha ha0) hw hIW hW
  obtain ⟨G,hG,hFG,-⟩ := hF.symm
  obtain ⟨x,hx,y,hy,he⟩ := lift_diag (h.pull hF.graded) i q hq e d
    (hV.pull hF.graded) (T.pull_mem hF.graded ha) hr
    (by rw [← smul_pull]; exact pull_mono F hle)
  have hx' := T.pull_mem hG.graded hx
  have hy' := T.pull_mem hG.graded hy
  rw [← sub_pull, ← pull_mul, hFG, (hIV.sub hIW).pull_diagId] at hx' hy'
  refine ⟨_,hx',_,hy',?_⟩
  rw [← back hF.graded hG.graded hFG hIV ha, he, map_add, map_mul, map_mul,
    back hF.graded hG.graded hFG hIW h.left, back hF.graded hG.graded hFG hIW h.right]

public theorem laws : T.Laws where
  nonneg := nonneg
  pull_congr := pull_congr
  exists_pencil := exists_pencil
  pencil_kernel := pencil_kernel
  pencil_lift := pencil_lift

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
