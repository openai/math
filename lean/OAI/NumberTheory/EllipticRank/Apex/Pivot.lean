module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Pivot
open Finset Matrix Real

variable {K ι : Type} [Field K]
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (p : ι → ℝ)

/-- Weighted sup with weights exp(-p) is at most exp(-t). -/
def Bound (x : ι → K) (t : ℝ) : Prop :=
  ∀ i, v (x i) ≤ exp (p i - t)

variable {v p}

include hv in
lemma Bound.add {x y : ι → K} {t : ℝ} (hx : Bound v p x t) (hy : Bound v p y t) :
    Bound v p (x + y) t :=
  fun i => (hv ..).trans (max_le (hx i) (hy i))

lemma Bound.smul {x : ι → K} {s t : ℝ} (hx : Bound v p x s) {a : K}
    (ha : v a ≤ exp (s - t)) : Bound v p (a • x) t := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact (mul_le_mul ha (hx i) (v.nonneg _) (exp_pos _).le).trans_eq (by
    rw [← exp_add]; congr 1; ring)

variable (v p) [Fintype ι]

private lemma exact_depth {x : ι → K} (hx : x ≠ 0) :
    ∃ t k, Bound v p x t ∧ v (x k) = exp (p k - t) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h; exact hx (funext h)
  obtain ⟨k, hk, h⟩ := exists_min_image (univ.filter fun j => x j ≠ 0)
    (fun j => p j - log (v (x j))) ⟨i, by simpa⟩
  refine ⟨p k - log (v (x k)), k, ?_, by rw [sub_sub_cancel, exp_log (v.pos (mem_filter.mp hk).2)]⟩
  intro j
  by_cases hj : x j = 0
  · rw [hj, map_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (v.pos hj)]
  linarith [h j (mem_filter.mpr ⟨mem_univ _, hj⟩)]

include hv in
/-- Minimize weighted sup on affine space. For nonzero difference
y-z, pick k attaining its weighted sup. Adding a multiple to clear
coordinate k doesn't increase weighted sup. So reduce coordinate count. -/
private lemma optimum (s : Finset ι) (P : (ι → K) → Prop) (ne : ∃ x, P x)
    (nz : ¬ P 0)
    (aff : ∀ x y z (a : K), P x → P y → P z → P (x + a • (y - z)))
    (supp : ∀ x, P x → ∀ i ∉ s, x i = 0) :
    ∃ t x, P x ∧ Bound v p x t ∧ ∀ u y, P y → Bound v p y u → u ≤ t := by
  induction s using strongInductionOn generalizing P with
  | _ s ih =>
    obtain ⟨y, hy⟩ := ne
    by_cases h : ∀ z, P z → y = z
    · obtain ⟨t, k, b, e⟩ := exact_depth v p (show y ≠ 0 from fun e => nz (e ▸ hy))
      refine ⟨t, y, hy, b, fun u z hz bz => ?_⟩
      rw [← h z hz] at bz
      linarith [exp_le_exp.mp (e ▸ bz k)]
    push Not at h
    obtain ⟨z, hz, hn⟩ := h
    obtain ⟨w, k, b, e⟩ := exact_depth v p (sub_ne_zero.mpr hn)
    have pos : 0 < v ((y - z) k) := e.symm ▸ exp_pos _
    have hn' := v.pos_iff.mp pos
    have ks : k ∈ s := by
      by_contra hs
      exact hn' (by rw [Pi.sub_apply, supp y hy k hs, supp z hz k hs, sub_self])
    let a (x : ι → K) := -(x k / (y - z) k)
    let f (x : ι → K) := x + a x • (y - z)
    let Q (x : ι → K) := P x ∧ x k = 0
    have hf x (hx : P x) : Q (f x) :=
      ⟨aff _ _ _ _ hx hy hz, by
        change x k + -(x k / (y - z) k) * (y - z) k = 0
        rw [neg_mul, div_mul_cancel₀ _ hn', add_neg_cancel]⟩
    obtain ⟨t, x, hx, bx, max⟩ := ih (s.erase k) (erase_ssubset ks) Q ⟨_, hf y hy⟩
      (fun h => nz h.1)
      (fun _ _ _ _ X Y Z => ⟨aff _ _ _ _ X.1 Y.1 Z.1, by simp [X.2, Y.2, Z.2]⟩)
      (fun x h i hi => by
        by_cases e : i = k
        · exact e.symm ▸ h.2
        exact supp x h.1 i fun hi' => hi (mem_erase.mpr ⟨e, hi'⟩))
    refine ⟨t, x, hx.1, bx, fun u x' hx' bx' => max _ _ (hf x' hx') (bx'.add hv (b.smul ?_))⟩
    unfold a; rw [AbsoluteValue.map_neg, map_div₀, div_le_iff₀ pos, e, ← exp_add]
    exact (bx' k).trans (exp_le_exp.mpr (by linarith))

variable [DecidableEq ι] {Γ : Type} [LinearOrder Γ]

/-- An integral unimodular matrix, and ordering weights. -/
structure Spin (Γ : Type) where
  A : Matrix ι ι K
  B : Matrix ι ι K
  inv : A * B = 1
  low i j : v (A i j) ≤ 1
  blow i j : v (B i j) ≤ 1
  wt : ι → Γ
  inj : Function.Injective wt

variable {v} (s : Spin (ι := ι) v Γ)

/-- Affine constraints specifying lead position. -/
def Leads (i : ι) (x : ι → K) : Prop :=
  (s.A *ᵥ x) i = 1 ∧ ∀ j, s.wt j < s.wt i → (s.A *ᵥ x) j = 0

lemma leads_col (i : ι) : Leads s i (s.B.col i) := by
  have e (j) : (s.A *ᵥ s.B.col i) j = if j = i then 1 else 0 := by
    change (s.A * s.B) j i = _
    rw [s.inv, Matrix.one_apply]
  exact ⟨by rw [e, ite_eq_left rfl], fun j h => by rw [e, ite_eq_right (ne_of_apply_ne _ h.ne)]⟩

/-- Pivot scores: maximize each outgoing score independently
(`exists_step`) subject to A*C lower unitriangular and weighted sup
bounds on columns of C. -/
structure Step (q : ι → ℝ) (C : Matrix ι ι K) : Prop where
  leads i : Leads s i (C.col i)
  bound i : Bound v p (C.col i) (q i)
  opt i t x : Leads s i x → Bound v p x t → t ≤ q i

include hv in
lemma exists_step : ∃ q C, Step p s q C := by
  choose q col l b m using fun i =>
    optimum v hv p univ (Leads s i) ⟨_, leads_col s i⟩
      (fun h => by simpa using h.1)
      (by
        intro x y z a X Y Z
        rw [Leads, mulVec_add, mulVec_smul, mulVec_sub]
        exact ⟨by simp [X.1, Y.1, Z.1], fun j h => by simp [X.2 j h, Y.2 j h, Z.2 j h]⟩)
      (by simp)
  exact ⟨q, of (Function.swap col), l, b, m⟩

variable {p s} {q : ι → ℝ} {C : Matrix ι ι K}

lemma Step.diag (h : Step p s q C) (i) : (s.A * C) i i = 1 := (h.leads i).1
lemma Step.tri (h : Step p s q C) (i j) (lt : s.wt i < s.wt j) :
    (s.A * C) i j = 0 := (h.leads j).2 i lt

lemma Step.det (h : Step p s q C) : s.A.det * C.det = 1 := by
  rw [← det_mul, @Matrix.det_of_isLowerTriangular _ _ _ _ _ (.lift' s.wt s.inj) _ (fun i j => h.tri i j)]
  simp [h.diag]

lemma Step.unit (h : Step p s q C) : IsUnit C.det :=
  isUnit_iff_ne_zero.mpr (fun e => by simpa [e] using h.det)

include hv in
/-- Reverse bound on coordinates: triangle orthogonality by peeling
off the first nonzero one. -/
lemma Step.reverse (h : Step p s q C) (z : ι → K) (t : ℝ)
    (hz : Bound v p (C *ᵥ z) t) : Bound v q z t := by
  suffices ∀ (u : Finset ι) (z : ι → K), Bound v p (C *ᵥ z) t →
      (∀ j ∉ u, z j = 0) → Bound v q z t from this univ z hz (by simp)
  intro u
  induction u using strongInductionOn with
  | _ u ih =>
    intro z hz zu
    rcases u.eq_empty_or_nonempty with rfl | hu
    · intro j; rw [zu j (by simp), map_zero]; exact (exp_pos _).le
    obtain ⟨i, hi, hf⟩ := exists_min_image u s.wt hu
    have bi : v (z i) ≤ exp (q i - t) := by
      by_cases hi' : z i = 0
      · rw [hi', map_zero]; exact (exp_pos _).le
      have first (j) (le : s.wt j ≤ s.wt i) :
          ((s.A * C) *ᵥ z) j = (s.A * C) j i * z i := by
        apply sum_eq_single_of_mem _ (mem_univ i)
        intro k _ ne
        change (s.A * C) j k * z k = 0
        by_cases ku : k ∈ u
        · rw [h.tri _ _ (le.trans_lt ((hf k ku).lt_of_ne (s.inj.ne ne.symm))), zero_mul]
        · rw [zu k ku, mul_zero]
      rw [← log_le_iff_le_exp (v.pos hi'), le_sub_iff_add_le]
      apply h.opt _ _ ((z i)⁻¹ • (C *ᵥ z))
      · rw [Leads, mulVec_smul, mulVec_mulVec]
        exact ⟨by simp [first i le_rfl, h.diag, hi'],
          fun j hj => by simp [first j hj.le, h.tri j i hj]⟩
      · apply hz.smul
        rw [map_inv₀, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub,
          exp_neg, exp_log (v.pos hi')]
    intro j
    by_cases e : j = i
    · exact e.symm ▸ bi
    have b := ih _ (erase_ssubset hi) (z + Pi.single i (-z i))
      (by
        rw [mulVec_add, mulVec_single]
        apply hz.add hv
        simpa using (h.bound i).smul (show v (-z i) ≤ exp (q i - t) from by
          rwa [AbsoluteValue.map_neg]))
      (fun k nk => by
        by_cases ek : k = i
        · simp [ek]
        simp [Pi.single_eq_of_ne ek, zu k (fun hk => nk (mem_erase.mpr ⟨ek, hk⟩))])
      j
    simpa [Pi.single_eq_of_ne e] using b

include hv in
private lemma det_bound {M : Matrix ι ι K} (p q : ι → ℝ)
    (h : ∀ i j, v (M i j) ≤ exp (p i - q j)) :
    v M.det ≤ exp (∑ i, p i - ∑ i, q i) := by
  rw [det_apply]
  apply (hv.apply_sum_le_sup univ_nonempty).trans
  apply sup'_le
  intro σ _
  rw [v.map_units_int_smul, v.map_prod, ← Equiv.sum_comp σ p,
    ← sum_sub_distrib, exp_sum]
  exact prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => h ..)

include hv in
private lemma sum_bound {A M : Matrix ι ι K} (lo : ∀ i j, v (A i j) ≤ 1)
    (d : A.det * M.det = 1)
    (b : ∀ i j, v (M i j) ≤ exp (p i - q j)) :
    ∑ i, q i ≤ ∑ i, p i := by
  have b₁ := det_bound hv (M := A) (fun _ => 0) (fun _ => 0) (by simpa)
  have b₂ := mul_le_mul b₁ (det_bound hv p q b) (v.nonneg _) (exp_pos _).le
  rw [← map_mul, d] at b₂
  simpa [one_le_exp_iff] using b₂

include hv in
/-- Determinants: C and inverse have absolute determinant one;
use column bounds forward and back to compare total scores. -/
lemma Step.total (h : Step p s q C) :
    ∑ i, q i = ∑ i, p i := by
  apply le_antisymm
  · exact sum_bound hv s.low h.det (fun i j => h.bound j i)
  have inv := C.mul_nonsing_inv h.unit
  apply sum_bound hv (M := C⁻¹) s.blow
  · calc
      _ = (s.A.det * s.B.det) * (C.det * C⁻¹.det) := by
        linear_combination -s.B.det * C⁻¹.det * h.det
      _ = 1 := by rw [← det_mul, s.inv, ← det_mul, inv, det_one, one_mul]
  intro i j
  refine h.reverse hv (C⁻¹.col j) (p j) ?_ i
  intro k
  change v ((C * C⁻¹) k j) ≤ _
  rw [inv, Matrix.one_apply]
  split
  · subst k; simp
  · rw [map_zero]; exact (exp_pos _).le

lemma Step.min (h : Step p s q C) (a : ℝ) (ha : ∀ i, a ≤ p i) (i) : a ≤ q i :=
  h.opt _ _ _ (leads_col s i) fun j =>
    (s.blow j i).trans (one_le_exp_iff.mpr (sub_nonneg.mpr (ha j)))

include hv in
/-- Pivot the truncated scores instead; outputs dominate
truncated pivot outputs. -/
lemma Step.truncate (h : Step p s q C) (t : ℝ) :
    ∑ i, max (q i) t ≤ ∑ i, max (p i) t := by
  obtain ⟨r, D, g⟩ := exists_step hv (fun i => max (p i) t) s
  rw [← g.total hv]
  refine sum_le_sum fun i _ => max_le (g.opt _ _ _ (h.leads i) ?_)
    (g.min t (fun _ => le_max_right ..) i)
  exact fun j => (h.bound i j).trans (by gcongr; exact le_max_left ..)

section Gini
omit [DecidableEq ι]

private def energy (p : ι → ℝ) : ℝ := ∑ j, ∑ i, max (p i) (p j)

/-- Going halfway strictly decreases energy unless unchanged. -/
private lemma strict_energy (ne : p ≠ q)
    (contract : ∀ t, ∑ i, max (q i) t ≤ ∑ i, max (p i) t) :
    energy (fun i => (p i + q i) / 2) < energy p := by
  let m i := (p i + q i) / 2
  have est t i : max (m i) t ≤ (max (p i) t + max (q i) t) / 2 := by
    unfold m
    apply max_le <;> linarith [le_max_left (p i) t, le_max_left (q i) t,
      le_max_right (p i) t, le_max_right (q i) t]
  have next t : ∑ i, (max (p i) t + max (q i) t) / 2 ≤ ∑ i, max (p i) t := by
    rw [← sum_div, sum_add_distrib]
    linarith [contract t]
  have weak t : ∑ i, max (m i) t ≤ ∑ i, max (p i) t :=
    (sum_le_sum fun i _ => est t i).trans (next t)
  calc
    energy m < ∑ j, ∑ i, max (p i) (m j) := by
      obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by_contra fun h => ne (funext (not_exists_not.mp h))
      refine sum_lt_sum (fun j _ => weak _) ⟨i, mem_univ _, ?_⟩
      apply lt_of_lt_of_le _ (next _)
      refine sum_lt_sum (fun j _ => est _ _) ⟨i, mem_univ _, ?_⟩
      rw [max_self]
      unfold m
      rcases hi.lt_or_gt with h|h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        linarith
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        linarith
    _ = ∑ i, ∑ j, max (m j) (p i) := by rw [sum_comm]; simp_rw [max_comm (p _)]
    _ ≤ energy p := sum_le_sum fun i _ => weak _

end Gini

/-- A spin sends the admissible scores to themselves (set-wise inclusion). -/
def Stable (u : Set (ι → ℝ)) (s : Spin (ι := ι) v Γ) : Prop :=
  ∀ p q C, Step p s q C → p ∈ u → q ∈ u

include hv in
/-- We can reach scores jointly fixed by any spins preserving
a closed convex admissible set. The key is that pivoting contracts
at each truncation, hence going halfway strictly decreases Gini-spread
unless already fixed. -/
theorem fixed [Nonempty ι] {u : Set (ι → ℝ)} (cl : IsClosed u)
    (mid : ∀ p ∈ u, ∀ q ∈ u, (fun i => (p i + q i) / 2) ∈ u) (hp : p ∈ u) :
    ∃ r ∈ u, ∑ i, r i = ∑ i, p i ∧
      ∀ {G : Type} [LinearOrder G] (s : Spin (ι := ι) v G),
        Stable u s → ∃ C, Step r s r C := by
  let a := univ.inf' univ_nonempty p
  let b := univ.sup' univ_nonempty p
  let U := (Set.Icc (fun _ : ι => a) (fun _ => b) ∩ u) ∩
    {x | ∑ i, x i = ∑ i, p i}
  have K : IsCompact U :=
    (isCompact_Icc.inter_right cl).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have pU : p ∈ U := ⟨⟨⟨fun _ => inf'_le _ (mem_univ _),
    fun _ => le_sup' _ (mem_univ _)⟩, hp⟩, rfl⟩
  obtain ⟨r, ⟨⟨⟨al, bu⟩, ru⟩, tot⟩, hr⟩ :=
    K.exists_isMinOn ⟨_, pU⟩ (f := energy) (by unfold energy; fun_prop)
  change ∑ i, r i = ∑ i, p i at tot
  refine ⟨r, ru, tot, ?_⟩
  intro G _ t st
  obtain ⟨q, C, h⟩ := exists_step hv r t
  refine ⟨C, ?_⟩
  by_cases e : r = q
  · subst q; exact h
  have qb i : q i ≤ b := by
    by_contra! gt
    apply (h.truncate hv b).not_gt
    exact sum_lt_sum (fun j _ => by rw [max_eq_right (bu j)]; exact le_max_right ..)
      ⟨i, mem_univ _, by rw [max_eq_right (bu i), max_eq_left gt.le]; exact gt⟩
  exfalso
  apply (strict_energy e (h.truncate hv)).not_ge
  apply hr
  refine ⟨⟨⟨fun i => ?_, fun i => ?_⟩, mid _ ru _ (st _ _ _ h ru)⟩, ?_⟩
  · linarith [al i, h.min a al i]
  · linarith [bu i, qb i]
  · change ∑ i, (r i + q i) / 2 = ∑ i, p i
    rw [← sum_div, sum_add_distrib, h.total hv, tot]; ring

include hv in
/-- Two-spin lower bound. At fixed scores, first spin ensures
score at o at least average; second spin spreads it to every
index (less loss e from valuation). -/
theorem two {u : Set (ι → ℝ)} (cl : IsClosed u)
    (mid : ∀ p ∈ u, ∀ q ∈ u, (fun i => (p i + q i) / 2) ∈ u) (hp : p ∈ u)
    {G : Type} [LinearOrder G]
    (t : Spin (ι := ι) v G) (st : Stable u s) (tt : Stable u t)
    (o : ι) (first : ∀ j, s.wt o ≤ s.wt j) (ones : ∀ j, s.A o j = 1)
    (last : ∀ j, t.wt j ≤ t.wt o)
    (e : ℝ) (coeff : ∀ j, exp (-e) ≤ v (t.B j o)) :
    ∃ r ∈ u, ∀ j, (∑ i, p i) / Fintype.card ι - e ≤ r j := by
  have : Nonempty ι := ⟨o⟩
  obtain ⟨r, ru, tot, fix⟩ := fixed hv cl mid hp
  obtain ⟨_, h⟩ := fix s st
  have ro i : r i ≤ r o := by
    apply h.opt o _ (Pi.single i 1)
    · exact ⟨by simp [ones], fun j lt => (lt.not_ge (first j)).elim⟩
    intro j
    by_cases eq : j = i
    · subst j; simp
    · rw [Pi.single_eq_of_ne eq, map_zero]; exact (exp_pos _).le
  have avg : (∑ i, p i) / Fintype.card ι ≤ r o := by
    rw [← tot, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]
    simpa using sum_le_sum fun i (_ : i ∈ univ) => ro i
  obtain ⟨D, g⟩ := fix t tt
  have col : t.A *ᵥ (D.col o) = Pi.single o 1 := by
    ext j
    by_cases eq : j = o
    · subst j; rw [(g.leads o).1, Pi.single_eq_same]
    · rw [(g.leads o).2 _ ((last j).lt_of_ne (t.inj.ne eq)), Pi.single_eq_of_ne eq]
  have dc : D.col o = t.B.col o := by
    simpa [mulVec_mulVec, mul_eq_one_comm.mp t.inv] using congrArg (t.B.mulVec) col
  refine ⟨r, ru, fun j => ?_⟩
  have b := g.bound o
  rw [dc] at b
  linarith [exp_le_exp.mp ((coeff j).trans (b j))]

end Pivot
end OAI.NumberTheory.EllipticRank.Apex
