module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Field.GeomSum

/-!
# Coefficient bound by evaluation on a circle

For both complex and ultrametric norms. And: test on points with
well-conditioned evaluation matrix (where a discriminant polynomial
isn't too small): via circle near unit radius; ultrametrically,
even via Gauss norm at unit radius.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Circle
open Polynomial

variable {K : Type} [NormedField K]

private lemma fourier {p : K[X]} {i N : ℕ} (hi : i ≤ p.natDegree) (hN : p.natDegree < N)
    (r : K) {ζ : K} (hζ : IsPrimitiveRoot ζ N) :
    (p.coeff i * r^i) * N =
      ∑ j ∈ Finset.range N, p.eval (r * ζ^j) / (ζ^i)^j := by
  simp_rw [eval_eq_sum_range, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  have rearr (m j : ℕ) : p.coeff m * (r * ζ^j)^m * ((ζ^i)^j)⁻¹ =
      p.coeff m * r^m * (ζ^m / ζ^i)^j := by
    rw [mul_pow, pow_right_comm ζ j m, div_pow]; ring
  simp_rw [rearr, ← Finset.mul_sum]
  have hn := pow_ne_zero i (hζ.ne_zero (by omega))
  rw [Finset.sum_eq_single_of_mem i (by simpa [Nat.lt_succ_iff] using hi)]
  · simp [div_self hn]
  · intro m hm hmi
    rw [Finset.mem_range] at hm
    have h : ζ^m / ζ^i ≠ 1 := fun h =>
      hmi (hζ.pow_inj (by omega) (by omega) ((div_eq_one_iff_eq hn).mp h))
    rw [geom_sum_eq h, div_pow, pow_right_comm ζ m, pow_right_comm ζ i, hζ.pow_eq_one]
    simp

/-- Roots-of-unity extraction. -/
lemma coeff_le [CharZero K] [IsAlgClosed K]
    (hc : IsUltrametricDist K ∨ ∀ n : ℕ, ‖(n:K)‖ = n)
    {r : K} {A : ℝ} {p : K[X]} (h : ∀ t : K, ‖t‖ = ‖r‖ → ‖p.eval t‖ ≤ A)
    (i : ℕ) : ‖p.coeff i‖ * ‖r‖^i ≤ A := by
  have hA := (norm_nonneg _).trans (h _ rfl)
  by_cases hi : p.natDegree < i
  · simpa [coeff_eq_zero_of_natDegree_lt hi]
  obtain ⟨N,hN,hN'⟩ : ∃ N > p.natDegree, 1 ≤ ‖(N:K)‖ := by
    let n := p.natDegree + 1
    rcases hc with hu|ha
    · have := IsUltrametricDist.norm_add_le_max (-(n:K)) ((n+1:ℕ):K)
      rw [norm_neg, show -(n:K) + ((n+1:ℕ):K) = 1 by push_cast; ring, norm_one, le_max_iff] at this
      exact this.imp (fun h => ⟨n,by omega,h⟩) (fun h => ⟨n+1,by omega,h⟩) |>.elim id id
    · exact ⟨n, by omega, by rw [ha]; exact_mod_cast Nat.succ_pos _⟩
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_root _ (degree_cyclotomic_pos N K (by omega)).ne'
  rw [isRoot_cyclotomic_iff_charZero (by omega)] at hζ
  have hz := (pow_left_inj₀ (norm_nonneg ζ) zero_le_one (show N ≠ 0 by omega)).mp
    (by rw [← norm_pow, hζ.pow_eq_one, norm_one, one_pow])

  apply le_of_mul_le_mul_right _ (one_pos.trans_le hN')
  rw [← norm_pow, ← norm_mul, ← norm_mul, fourier (not_lt.mp hi) hN r hζ]
  have hj (j : ℕ) : ‖p.eval (r * ζ ^ j) / (ζ ^ i) ^ j‖ ≤ A := by
    simpa [hz] using h (r * ζ ^ j) (by simp [hz])
  rcases hc with hu|ha
  · exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hA fun j _ => hj j).trans
      (le_mul_of_one_le_right hA hN')
  · simpa [ha, mul_comm] using
      norm_sum_le_of_le (Finset.range N) (fun j _ => hj j)

private lemma prod_min (l : Multiset K) (r : K) (h : ∀ x ∈ l, ‖r‖ ≠ ‖x‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : K, ‖t‖ = ‖r‖ → c ≤ ‖(l.map (t - ·)).prod‖ := by
  induction l using Multiset.induction with
  | empty => exact ⟨1,by norm_num⟩
  | @cons x l ih =>
    obtain ⟨c,hc,f⟩ := ih (fun y hy => h y (by simp [hy]))
    have hx : 0 < |‖r‖ - ‖x‖| := abs_pos.mpr (sub_ne_zero.mpr (h x (by simp)))
    refine ⟨_, mul_pos hx hc, fun t ht => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ← ht]
    exact mul_le_mul (abs_norm_sub_norm_le t x) (f t ht) hc.le (norm_nonneg _)

variable {F : Type} [NontriviallyNormedField F] [IsAlgClosed F]

variable (F) in
lemma below_one {a : ℝ} (ha : 0 ≤ a) (h : a < 1) :
    ∃ r : F, a < ‖r‖ ∧ ‖r‖ < 1 := by
  obtain ⟨x,hx,hx'⟩ := NormedField.exists_norm_lt F one_pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hx h
  have hp : n ≠ 0 := by rintro rfl; rw [pow_zero] at hn; exact hn.not_gt hx'
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hp)
  refine ⟨r, ?_⟩
  simpa [pow_lt_pow_iff_left₀ ha (norm_nonneg _) hp,
    pow_lt_one_iff_of_nonneg (norm_nonneg _) hp] using (And.intro hn hx')

private lemma avoid {bad : Set F} (hb : bad.Finite) {a : ℝ} (ha : 0 ≤ a) (h : a < 1) :
    ∃ r : F, a < ‖r‖ ∧ ‖r‖ < 1 ∧ ∀ t : F, ‖t‖ = ‖r‖ → t ∉ bad := by
  induction bad, hb using Set.Finite.induction_on generalizing a with
  | empty =>
    obtain ⟨r,h₁,h₂⟩ := below_one F ha h
    exact ⟨r,h₁,h₂,fun _ _ => not_false⟩
  | @insert x s _ _ ih =>
    obtain ⟨r,hr₁,hr₂,f,hx⟩ : ∃ r : F, a < ‖r‖ ∧ ‖r‖ < 1 ∧
        (∀ t : F, ‖t‖ = ‖r‖ → t ∉ s) ∧ ‖x‖ ≠ ‖r‖ := by
      by_cases hx : ‖x‖ < 1
      · obtain ⟨r,h₁,h₂,f⟩ := ih (le_max_of_le_left ha) (max_lt h hx)
        rw [max_lt_iff] at h₁
        exact ⟨r,h₁.1,h₂,f,h₁.2.ne⟩
      obtain ⟨r,h₁,h₂,f⟩ := ih ha h
      exact ⟨r,h₁,h₂,f,(h₂.trans_le (not_lt.mp hx)).ne'⟩
    refine ⟨r,hr₁,hr₂,fun t ht ht' => ?_⟩
    rcases ht' with rfl|hbad
    · exact hx ht
    · exact f t ht hbad

open Filter

private lemma away {p : F[X]} (hp : p ≠ 0) {Good : F → Prop} (hg : ∀ᶠ t in cofinite, Good t)
    {a : ℝ} (ha : 0 ≤ a) (h : a < 1) :
    ∃ (r : F), a < ‖r‖ ∧ ‖r‖ < 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t : F, ‖t‖ = ‖r‖ → Good t ∧ c ≤ ‖p.eval t‖ := by
  classical
  have hb : {t | ¬ Good t}.Finite := hg
  obtain ⟨r,hr,hr',g⟩ := avoid (hb.union p.roots.toFinset.finite_toSet) ha h
  obtain ⟨c,hc,f⟩ := prod_min p.roots r
    (fun x hx he => g x he.symm (.inr (by simpa using hx)))
  refine ⟨r,hr,hr',‖p.leadingCoeff‖ * c, mul_pos (by simpa) hc, fun t ht =>
    ⟨not_not.mp (fun hf => g t ht (.inl hf)), ?_⟩⟩
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
  gcongr
  exact f t ht


/-- Coefficient test at good samples where the discriminant
is sufficiently far from zero. -/
def Cuts (p : K[X]) (Good : K → Prop) (a c : ℝ) : Prop :=
  ∀ (q : K[X]) (i : ℕ) (r : ℝ),
    (∀ t, ‖t‖ ≤ 1 → Good t → c^2 ≤ ‖p.eval t‖ → ‖q.eval t‖ ≤ r) →
    ‖q.coeff i‖ * a^i ≤ r

lemma cuts_inf [CharZero F] (hc : ∀ n : ℕ, ‖(n:F)‖ = n)
    {p : F[X]} (hp : p ≠ 0) {Good : F → Prop} (hg : ∀ᶠ t in cofinite, Good t)
    {b : ℝ} (hb : 1 < b) :
    ∃ a, b⁻¹ < a ∧ a ≤ 1 ∧ ∃ c > 0, Cuts p Good a c := by
  obtain ⟨r,hr,hr',c,hc',h⟩ := away hp hg (inv_nonneg.mpr (zero_le_one.trans hb.le))
    (inv_lt_one_of_one_lt₀ hb)
  refine ⟨_,hr,hr'.le,√c,Real.sqrt_pos.mpr hc', fun q i _ f => coeff_le (.inr hc) (fun t ht => ?_) i⟩
  exact f t (ht.trans_le hr'.le) (h t ht).1 (by rw [Real.sq_sqrt hc'.le]; exact (h t ht).2)

section Gauss
variable [IsAlgClosed K] [IsUltrametricDist K]

open IsUltrametricDist

private lemma repel (s : Finset K) (hne : s.Nonempty) (hs : ∀ x ∈ s, ‖x‖ ≤ 1) :
    ∃ t, ‖t‖ ≤ 1 ∧ ∀ x ∈ s, 1 ≤ ‖t - x‖ := by
  classical
  let p := ∏ x ∈ s, (X - C x)
  have hp : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos]
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simpa using hne
  obtain ⟨t,h⟩ := IsAlgClosed.exists_root (p - C 1) (by rw [degree_sub_C hp]; exact hp.ne')
  rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at h
  have hp : ∏ x ∈ s, ‖t - x‖ = 1 := by
    simpa [p,eval_prod] using congrArg norm h
  have ht : ‖t‖ ≤ 1 := by
    by_contra! hb
    apply hp.not_gt
    rw [← Finset.prod_const_one (s := s)]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => one_pos) (fun x hx => ?_) hne
    by_contra! hsmall
    exact hb.not_ge (by simpa using
      (norm_add_le_max (t-x) x).trans (max_le hsmall (hs x hx)))
  refine ⟨t,ht,fun x hx => ?_⟩
  rw [← hp, ← Finset.mul_prod_erase _ _ hx]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro y hy
  rw [sub_eq_add_neg]
  apply (norm_add_le_max t (-y)).trans
  rw [norm_neg]
  exact max_le ht (hs y (Finset.mem_of_mem_erase hy))

private lemma farther (s : Finset K) :
    ∃ t, ‖t‖ ≤ 1 ∧ t ∉ s ∧ ∀ z : K, ‖z‖ ≤ 1 → ∀ x ∈ s, ‖z - x‖ ≤ ‖t - x‖ := by
  classical
  obtain ⟨t,ht,h⟩ := repel ((insert 0 s).filter (‖·‖ ≤ 1))
    ⟨0,by simp⟩ (fun _ h => (Finset.mem_filter.mp h).2)
  have sep (x : K) (hx : x ∈ s) : 1 ≤ ‖t - x‖ := by
    by_cases hb : ‖x‖ ≤ 1
    · exact h x (by simp [hx,hb])
    by_contra! hsmall
    exact hb (by simpa using (norm_add_le_max t (-(t-x))).trans (max_le ht (by rw [norm_neg]; exact hsmall.le)))
  refine ⟨t,ht,fun hm => ?_, fun z hz x hx => ?_⟩
  · exact (sep _ hm).not_gt (by simp)
  have : ‖z-t‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max z (-t)).trans (max_le hz (by simpa))
  simpa using (norm_add_le_max (z-t) (t-x)).trans (max_le ((this).trans (sep x hx)) le_rfl)

omit [IsAlgClosed K] [IsUltrametricDist K] in
private lemma farther_prod (l : Multiset K) {z t : K} (h : ∀ x ∈ l, ‖z - x‖ ≤ ‖t - x‖) :
    ‖(l.map (z - ·)).prod‖ ≤ ‖(l.map (t - ·)).prod‖ := by
  induction l using Multiset.induction with
  | empty => simp
  | cons x l ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    gcongr
    · exact h x (by simp)
    · exact ih (fun y hy => h y (by simp [hy]))

/-- Finite places: test at a point realizing both Gauss norms and
admitting good samples. -/
lemma cuts_fin [CharZero K] {p : K[X]} {c : ℝ} {j} (hc : c^2 ≤ ‖p.coeff j‖)
    {Good : K → Prop} (hg : ∀ᶠ t in cofinite, Good t) : Cuts p Good 1 c := by
  classical
  intro q i r f
  have hf : {t | ¬ Good t}.Finite := hg
  let s := hf.toFinset ∪ (p.roots.toFinset ∪ q.roots.toFinset)
  obtain ⟨t,ht,ha,h⟩ := farther s
  have bnd (p : K[X]) (j : ℕ) (hp : ∀ x ∈ p.roots, x ∈ s) : ‖p.coeff j‖ ≤ ‖p.eval t‖ := by
    suffices ‖p.coeff j‖ * ‖(1 : K)‖^j ≤ ‖p.eval t‖ by simpa
    apply coeff_le (.inl inferInstance)
    intro z hz
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots,
      (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul]
    gcongr
    exact farther_prod _ fun x hx => h z (by rw [hz,norm_one]) x (hp x hx)
  rw [one_pow,mul_one]
  apply (bnd q i (fun x hx => by simp [s,hx])).trans
  apply f t ht _ (hc.trans (bnd p _ (fun x hx => by simp [s,hx])))
  exact not_not.mp (fun hb => ha (by simp [s,hb]))

end Gauss

/-! ## Trace pairing and Cramer -/

variable {ι : Type} [Fintype ι]
open Matrix

private lemma same_trace [DecidableEq ι] {M A B : Matrix ι ι K} (h : IsUnit M) (e : M * A = B * M) :
    A.trace = B.trace := by
  obtain ⟨u, rfl⟩ := h
  rw [← one_mul A, ← Units.inv_mul u, Matrix.mul_assoc, e, trace_mul_comm, Matrix.mul_assoc,
      Units.mul_inv, Matrix.mul_one]

variable [DecidableEq ι] {R : Type} [CommRing R]

def gramBlock (C : ι → Matrix ι ι R) : Matrix ι ι R :=
  .of fun i j => (C i * C j).trace

def Diag (C : ι → Matrix ι ι R) (φ : R →+* K) (M : Matrix ι ι K) :=
  IsUnit M ∧ ∀ i, M * φ.mapMatrix (C i) = diagonal (M.col i) * M

private lemma gram {C : ι → Matrix ι ι R} {φ : R →+* K} {M} (h : Diag C φ M) :
    φ.mapMatrix (gramBlock C) = M.transpose * M := by
  ext i j
  change φ (C i * C j).trace = _
  have htr (A : Matrix ι ι R) :
      φ A.trace = (φ.mapMatrix A).trace := by
    rw [Matrix.trace, Matrix.trace, map_sum]
    rfl
  rw [htr, map_mul]
  trans (diagonal (M.col i) * diagonal (M.col j)).trace
  · apply same_trace h.1
    rw [← Matrix.mul_assoc, h.2, Matrix.mul_assoc, h.2, Matrix.mul_assoc]
  rw [diagonal_mul_diagonal, trace_diagonal]
  rfl

def disc (C : ι → Matrix ι ι R) : R := (gramBlock C).det

lemma disc_map {C : ι → Matrix ι ι R} {φ : R →+* K} {M} (h : Diag C φ M) :
    φ (disc C) = M.det ^ 2 := by rw [disc, RingHom.map_det, gram h, det_mul,det_transpose,sq]

lemma regular {C : ι → Matrix ι ι R} {φ : R →+* K} {M} (h : Diag C φ M) :
    disc C ≠ 0 := by
  have hm : IsUnit M.det := h.1.map (Matrix.detMonoidHom : Matrix ι ι K →* K)
  intro e
  exact pow_ne_zero 2 hm.ne_zero (by rw [← disc_map h,e,map_zero])

open scoped Classical in
def fee (K : Type) [NormedField K] (n : ℕ) : ℝ :=
  if IsUltrametricDist K then 1 else n+1

lemma fee_hi {n} : fee K n ≤ n+1 := by unfold fee; split <;> simp

omit [DecidableEq ι] in
lemma sum_fee {f : ι → K} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖∑ i, f i‖ ≤ fee K (Fintype.card ι) * C := by
  unfold fee
  split
  · rw [one_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun i _ => hf i
  · rw [add_mul,one_mul]
    apply le_add_of_le_of_nonneg _ hc
    simpa using norm_sum_le_of_le Finset.univ (fun i _ => hf i)

lemma solve {M : Matrix ι ι K} {D C : ℝ} (hd : 1 ≤ D) (hc : 0 ≤ C) (hm : ∀ i j, ‖M i j‖ ≤ D)
    {v : ι → K} (hv : ∀ i, ‖(M *ᵥ v) i‖ ≤ C) (i : ι) :
    ‖M.det‖ * ‖v i‖ ≤ fee K (Fintype.card (Equiv.Perm ι)) * (C * D ^ Fintype.card ι) := by
  have e := M.cramer_apply (M *ᵥ v) i
  rw [cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul, smul_mulVec,one_mulVec] at e
  rw [← norm_smul, ← Pi.smul_apply, e, det_apply']
  refine sum_fee (by positivity) (fun σ => ?_)
  have hu (u : ℤˣ) : ‖((u : ℤ) : K)‖ = 1 := by rcases Int.units_eq_one_or u with rfl|rfl <;> simp
  rw [norm_mul, hu,one_mul,norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    updateCol_self]
  gcongr
  · exact hv _
  calc
    _ ≤ ∏ _j ∈ Finset.univ.erase i, D := by
        gcongr with j hj
        rw [updateCol_ne (Finset.mem_erase.mp hj).1]
        exact hm ..
    _ ≤ _ := by rw [Finset.prod_const]; gcongr; exact Finset.card_le_univ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Circle
