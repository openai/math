module

public import OAI.NumberTheory.BSD.C04.B.Complete.Gauss
public import OAI.NumberTheory.BSD.C04.B.Complete.JetRows

/-!
# Gauss norm estimates for the jet matrix

At a good finite place. We need only the flag and lattice
properties of the jet matrix; no explicit Taylor coefficients
or model-theoretic arguments.
-/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Matrix

namespace OAI.NumberTheory.BSD.AG.JetGauss

variable {E : Geo} {n : ℕ} {p : Nat.Primes} (e : ℂ ≃+* Cp p) {P : Pt}
local notation "w" => World.fin e

/-- A section with Gauss norm proportional to `r^k` and order
at least `k` minimizes Gauss norm given its prefix through `k`. -/
private lemma minimal (good : E.Good p) {f g : Sects E 1 n} {k : ℕ}
    (hf : ∀ r ∈ Set.Ioc (0 : ℝ) 1, gaussS w P r f = r^k * supS E n w f)
    (hg : (k : ℕ∞) ≤ unaryOrder E n P g)
    (h : ((k+1 : ℕ) : ℕ∞) ≤ unaryOrder E n P (f - g : Sects E 1 n))
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    gaussS w P r f ≤ gaussS w P r g := by
  by_contra! bad
  obtain ⟨a,ha,ha'⟩ := exists_between (show (0 : ℝ) < 1 from zero_lt_one)
  have hu := gaussS_add w P (a*r) (f-g) g
  have har := (mul_le_of_le_one_left hr.1.le ha'.le).trans hr.2
  rw [sub_add_cancel, hf _ ⟨mul_pos ha hr.1,har⟩, mul_pow, mul_assoc, ← hf r hr] at hu
  apply hu.not_gt
  apply max_lt
  · refine (Gauss.upper_order_ratio e good hr ⟨ha,ha'.le⟩ h).trans_lt ?_
    rw [gaussS_sub_eq bad]
    apply mul_lt_mul_of_pos_right _ ((gaussS_nonneg ..).trans_lt bad)
    exact pow_lt_pow_right_of_lt_one₀ ha ha' (Nat.lt_succ_self k)
  · exact (Gauss.upper_order_ratio e good hr ⟨ha,ha'.le⟩ hg).trans_lt
      (mul_lt_mul_of_pos_left bad (pow_pos ha _))

variable [NeZero n]

public def sect (E : Geo) : (Fin n → ℂ) ≃ₗ[ℂ] Sects E 1 n :=
  (unaryBasis E n).equivFun.symm

private lemma sect_repr (E : Geo) (x : Fin n → ℂ) (i : Fin n) :
    (unaryBasis E n).repr (sect E x) i = x i :=
  congrFun ((unaryBasis E n).equivFun.apply_symm_apply x) i

variable {F : Amb}
local notation "J" => jetMat E n F P p

section
variable [JetMatAPI] [NumberField F] (hP : P ∈ Defined E F)
include hP

private lemma flag {k : ℕ} (hk : k < n) (x : Fin n → ℂ) :
    (∀ i, i.val < k → (J *ᵥ x) i = 0) ↔
      (k : ℕ∞) ≤ unaryOrder E n P (sect E x) := by
  rw [(jetMat_spec hP n p).flag hk, sect, Module.Basis.equivFun_symm_apply]
  simp


private lemma order {k : ℕ} {x : Fin n → ℂ} (h : ∀ i, i.val < k → (J *ᵥ x) i = 0) :
    (k : ℕ∞) ≤ unaryOrder E n P (sect E x) := by
  rcases lt_or_ge k n with hk|hk
  · exact (flag hP hk x).mp h
  have hz : J *ᵥ x = 0 := funext fun i => h i (i.isLt.trans_le hk)
  have hx : x = 0 := by
    rw [← one_mulVec x, ← nonsing_inv_mul J (isUnit_det_jetMat hP n p),
      ← mulVec_mulVec, hz, mulVec_zero]
  have hu : unaryOrder E n P (sect E x) = ⊤ := by
    rw [hx, map_zero, unaryOrder, Submodule.coe_zero, map_zero]
    rw [analyticOrderAt_eq_top]
    exact Filter.Eventually.of_forall fun z => by simp [Theta.trace]
  rw [hu]; exact le_top

omit [NeZero n] in
private lemma col (i j : Fin n) :
    (J *ᵥ J⁻¹.col j) i = if i = j then 1 else 0 := by
  change (J * J⁻¹) i j = _
  rw [mul_nonsing_inv J (isUnit_det_jetMat hP n p), one_apply]

end

section
variable [UnaryBasisAPI]

public lemma sup_le (E : Geo) (x : Fin n → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ‖e (x i)‖ ≤ b) :
    supS E n w (sect E x) ≤ b := by
  have := supS_basis_le w (unaryBasis E n) (sect E x) hb fun i => by
    rw [sect_repr]
    exact (mul_le_of_le_one_right ((w).v.nonneg _) (UnaryBasisAPI.fin E n e i)).trans (h i)
  simpa [(w).loss_ultra]

public lemma le_sup (good : E.Good p) (x : Fin n → ℂ) (i : Fin n) :
    ‖e (x i)‖ ≤ supS E n w (sect E x) := by
  simpa only [sect_repr] using UnaryBasisAPI.good E n good e (sect E x) i

end

variable [JetMatAPI] [UnaryBasisAPI] [NumberField F]
    (good : E.Good p) (hP : P ∈ Defined E F)
include hP

public lemma sup_col (j : Fin n) :
    supS E n w (sect E (J⁻¹.col j)) ≤ 1 :=
  sup_le e _ _ zero_le_one fun i => inv_jetMat_fin hP n e i j

include good

public lemma row_le_sup (x : Fin n → ℂ) (i : Fin n) :
    ‖e ((J *ᵥ x) i)‖ ≤ supS E n w (sect E x) := by
  rw [mulVec, dotProduct, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (supS_nonneg ..) fun j _ => ?_
  rw [map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (jetMat_fin hP n p e i j)).trans
    (le_sup e good x j)

variable {r : ℝ}

public lemma gauss_col (j : Fin n) (hr : r ∈ Set.Ioc 0 1) :
    gaussS w P r (sect E (J⁻¹.col j)) ≤ r^j.val :=
  (Gauss.upper_order e good hr (order hP fun i hi => (col hP i j).trans
    (ite_eq_right (ne_of_lt (show i < j from hi))))).trans
    (mul_le_of_le_one_right (pow_nonneg hr.1.le _) (sup_col e hP j))

public lemma trunc (x : Fin n → ℂ) (k : ℕ) (hr : r ∈ Set.Ioc 0 1)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, i.val < k → r^i.val * ‖e ((J *ᵥ x) i)‖ ≤ b) :
    ∃ y, gaussS w P r (sect E y) ≤ b ∧
      (k : ℕ∞) ≤ unaryOrder E n P (sect E (x-y)) ∧
      (∀ i, (J *ᵥ y) i = if i.val < k then (J *ᵥ x) i else 0) := by
  let y := ∑ i : Fin n with i.val < k, (J *ᵥ x) i • (J⁻¹.col i)
  have hy (i : Fin n) : (J *ᵥ y) i = if i.val < k then (J *ᵥ x) i else 0 := by
    simp [y, mulVec_sum, mulVec_smul, Finset.sum_apply, col hP]
  refine ⟨y, ?_, order hP (p := p) (fun i hi => ?_), hy⟩
  · unfold y
    rw [map_sum]
    refine gaussS_sum_le hb fun i hi => ?_
    rw [map_smul, gaussS_smul, mul_comm]
    exact (mul_le_mul_of_nonneg_right (gauss_col e good hP i hr) ((w).v.nonneg _)).trans
      (h i (Finset.mem_filter.mp hi).2)
  · rw [mulVec_sub, Pi.sub_apply, hy, ite_eq_left hi, sub_self]

open scoped Classical

/-- Vector realizing prescribed prefix of the form `(0,...,0,c)` and
vanishing to prescribed orders elsewhere; optimal norm, disk norm. -/
public lemma delta_vec (k : Fin n) (c : ℂ) (s : Multiset Pt)
    (h : k.val + s.card + 2 ≤ n) (far : ∀ Q ∈ s, E.rho w (P - Q) = 1) :
    (∃ y, supS E n w (sect E y) ≤ ‖e c‖ ∧
      (∀ i, i < k → (J *ᵥ y) i = 0) ∧ (J *ᵥ y) k = c ∧
      ∀ Q ∈ Defined E F, ∀ i, i.val < s.count Q →
        (jetMat E n F Q p *ᵥ y) i = 0) ∧
    ∀ x, (∀ i, i < k → (J *ᵥ x) i = 0) → (J *ᵥ x) k = c →
      ∀ r ∈ Set.Ioc (0 : ℝ) 1, r^k.val * ‖e c‖ ≤ gaussS w P r (sect E x) := by
  obtain ⟨f,-,ho,hs,hg⟩ := Gauss.witness e good P k.val s h far
  obtain ⟨z,rfl⟩ := (sect E).surjective f
  have hz := (flag (p := p) hP k.isLt z).mpr ho.ge
  have hn : (J *ᵥ z) k ≠ 0 := by
    intro h0
    have : ((k.val + 1 : ℕ) : ℕ∞) ≤ unaryOrder E n P (sect E z) := by
      refine order (p := p) hP fun i hi => ?_
      rcases lt_or_eq_of_le (show i ≤ k from Nat.le_of_lt_succ hi) with hi|rfl
      · exact hz i hi
      · exact h0
    rw [ho] at this
    exact (Nat.not_succ_le_self _ (by exact_mod_cast this))
  let y := (c / (J *ᵥ z) k) • z
  have hy (i : Fin n) (hi : i < k) : (J *ᵥ y) i = 0 := by
    rw [mulVec_smul, Pi.smul_apply, hz i hi, smul_zero]
  have hyk : (J *ᵥ y) k = c := by
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hn]
  have hyg (r : ℝ) (hr : r ∈ Set.Ioc 0 1) :
      gaussS w P r (sect E y) = r^k.val * supS E n w (sect E y) := by
    rw [map_smul, gaussS_smul, hg r hr, Submodule.coe_smul_of_tower, supS_smul, mul_left_comm]
  have hm (x) (hx : ∀ i, i < k → (J *ᵥ x) i = 0) (hxk : (J *ᵥ x) k = c)
      (r : ℝ) (hr : r ∈ Set.Ioc 0 1) :
      gaussS w P r (sect E y) ≤ gaussS w P r (sect E x) := by
    refine minimal e good hyg (order hP hx) ?_ hr
    rw [← map_sub]
    refine order (p := p) hP fun i hi => ?_
    rw [mulVec_sub, Pi.sub_apply]
    rcases lt_or_eq_of_le (show i ≤ k from Nat.le_of_lt_succ hi) with hi|hi
    · rw [hy i hi, hx i hi, sub_self]
    · rw [hi, hyk, hxk, sub_self]
  refine ⟨⟨y, ?_, hy, hyk, ?_⟩, ?_⟩
  · have hl := hm (c • J⁻¹.col k)
      (fun i hi => by simp [mulVec_smul, col hP, hi.ne])
      (by simp [mulVec_smul, col hP])
      1 ⟨zero_lt_one, le_rfl⟩
    rw [map_smul _ c, gaussS_smul, gaussS_one, gaussS_one] at hl
    exact hl.trans (mul_le_of_le_one_right ((w).v.nonneg _) (sup_col e hP k))
  · intro Q hQ i hi
    have hc : s.count Q < n := (Multiset.count_le_card ..).trans_lt (by omega)
    have := (flag (p := p) hQ hc z).mpr (hs Q) i hi
    rw [mulVec_smul, Pi.smul_apply, this, smul_zero]
  · intro x hx hxk r hr
    refine le_trans ?_ (hm x hx hxk r hr)
    rw [hyg r hr]
    have := row_le_sup e good hP y k
    rw [hyk] at this
    exact mul_le_mul_of_nonneg_left this (pow_nonneg hr.1.le _)

/-- A factor `r` per row, except that the last row may cost one more. -/
public lemma row_le_gauss (x : Fin n → ℂ) (hr : r ∈ Set.Ioc 0 1) (k : Fin n)
    (hk : k.val + 2 ≤ n) :
    r^k.val * ‖e ((J *ᵥ x) k)‖ ≤ gaussS w P r (sect E x) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    obtain ⟨y,hy,_,hy'⟩ := trunc e good hP x k.val hr (gaussS_nonneg ..)
      (fun i hi => ih i hi (by omega))
    have hd := (delta_vec e good hP k ((J *ᵥ x) k) 0
      (by simpa) (by simp)).2
    refine (hd (x-y) ?_ ?_ r hr).trans ?_
    · intro i hi
      rw [mulVec_sub, Pi.sub_apply, hy', ite_eq_left (show i.val < k.val from hi), sub_self]
    · rw [mulVec_sub, Pi.sub_apply, hy', ite_eq_right (lt_irrefl _), sub_zero]
    · rw [map_sub]
      exact (gaussS_sub ..).trans (max_le le_rfl hy)

public lemma prefix_le_gauss (x : Fin n → ℂ) (hr : r ∈ Set.Ioc 0 1)
    {z : ℕ} (hz : z ≤ n) (i : Fin z) :
    r^z * ‖e ((jetRows E n F P p hz *ᵥ x) i)‖ ≤ gaussS w P r (sect E x) := by
  let j := Fin.castLE hz i
  have hj : j.val < z := i.isLt
  change r^z * ‖e ((J *ᵥ x) j)‖ ≤ _
  rcases lt_or_eq_of_le hz with h|rfl
  · exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr.1.le hr.2 hj.le) (norm_nonneg _))
      (row_le_gauss e good hP x hr j (by omega))
  · exact le_trans (mul_le_mul_of_nonneg_left (row_le_sup e good hP x j)
      (pow_nonneg hr.1.le _)) (Gauss.lower_n e good _ _ hr)

end OAI.NumberTheory.BSD.AG.JetGauss
