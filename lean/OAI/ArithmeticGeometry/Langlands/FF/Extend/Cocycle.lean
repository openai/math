module

import Mathlib.Analysis.Real.Cardinality
public import OAI.ArithmeticGeometry.Langlands.FF.Extend.Descent

/-!
# An invariant-lift obstruction

If x is a Kummer coordinate of irrational valuation and τ
multiplies it by a root of unity of order dividing m, then the norm
of a difference τ(b)-b cannot be 1 on the rational subfield.
Clear denominators: the cyclic norm of a denominator has leading
term in degree divisible by m, whereas a polynomial difference has
leading term (if nonzero) in degree not divisible by m.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Extend

open Filter Topology

open IntermediateField IsUltrametricDist

variable {F : Type} [NormedField F] [IsUltrametricDist F]
variable {k : Type} [Field k] [Algebra k F]

def Separates (k : Type) [Field k] [Algebra k F] (x : F) : Prop :=
  ∀ (a b : k) (i j : ℕ), 0 < ‖algebraMap k F a * x^i‖ →
    ‖algebraMap k F a * x^i‖ = ‖algebraMap k F b * x^j‖ → i = j


private lemma dominant {x : F} (h : Separates k x) (s : Finset ℕ) (a : ℕ → k)
    (hne : 0 < ‖∑ i ∈ s, algebraMap k F (a i) * x^i‖) :
    ∃ i ∈ s, ‖∑ j ∈ s, algebraMap k F (a j) * x^j‖ =
      ‖algebraMap k F (a i) * x^i‖ := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at *
    by_cases hz : ∑ j ∈ s, algebraMap k F (a j) * x^j = 0
    · exact ⟨i,by simp,by rw [hz, add_zero]⟩
    obtain ⟨j,hj,he⟩ := ih (norm_pos_iff.mpr hz)
    rw [norm_add_eq_max_of_norm_ne_norm, he]
    · rcases max_choice ‖algebraMap k F (a i)*x^i‖ ‖algebraMap k F (a j)*x^j‖ with e | e
      · exact ⟨i,by simp,e⟩
      · exact ⟨j,by simp [hj],e⟩
    · intro e
      have := h _ _ _ _ (e.symm ▸ norm_pos_iff.mpr hz) (e.trans he)
      exact hi (this.symm ▸ hj)

omit [IsUltrametricDist F] in
private lemma repr {x z : F} (hz : z ∈ Algebra.adjoin k ({x} : Set F)) :
    ∃ (s : Finset ℕ) (a : ℕ → k), z = ∑ i ∈ s, algebraMap k F (a i) * x^i := by

  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p,rfl⟩ := hz
  exact ⟨p.support,p.coeff,by simpa only [map_sum,map_mul,map_pow,Polynomial.aeval_C,
    Polynomial.aeval_X] using! congrArg (Polynomial.aeval x) p.as_sum_support_C_mul_X_pow⟩

private lemma error {x : F} (h : Separates k x) (τ : F →ₐ[k] F) (u : k)
    (hx : τ x = algebraMap k F u * x)
    {z : F} (hz : z ∈ Algebra.adjoin k ({x} : Set F)) (hne : 0 < ‖τ z - z‖) :
    ∃ (i : ℕ) (a : k), ‖τ z-z‖ = ‖algebraMap k F a * x^i‖ ∧ u^i ≠ 1 := by
  obtain ⟨s,a,ha⟩ := repr hz
  have e : τ z - z = ∑ i ∈ s, algebraMap k F ((u^i-1)*a i)*x^i := by
    rw [ha,map_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul,map_pow,hx,τ.commutes,mul_pow,map_mul,map_sub,map_pow,map_one]
    ring
  rw [e] at hne ⊢
  obtain ⟨i, -, hi⟩ := dominant h s _ hne
  refine ⟨i,_, hi, fun e' => ?_⟩
  rw [hi,e',sub_self,zero_mul,map_zero,zero_mul,norm_zero] at hne
  exact lt_irrefl _ hne


theorem difference {x : F} (h : Separates k x) (τ : F →ₐ[k] F)
    (hnorm : ∀ z, ‖τ z‖ = ‖z‖)
    (u : k) (hx : τ x = algebraMap k F u * x) (m : ℕ) (hm : 0 < m) (hu : u^m = 1)
    (z : F) (hz : z ∈ k⟮x⟯) : ‖τ z - z‖ ≠ 1 := by
  intro he
  let A := Algebra.adjoin k ({x} : Set F)
  obtain ⟨w, hw, d, hd, e⟩ := mem_adjoin_iff_div.mp hz
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp [e] at he
  have tx (n : ℕ) : (τ ^ n) x = algebraMap k F (u^n) * x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ, AlgHom.mul_apply, ih, map_mul, τ.commutes, hx,
        map_mul, mul_assoc]
  let a (n : ℕ) := (τ ^ n) d
  obtain ⟨s,c,hc⟩ := repr hd
  have ea n : a n = ∑ i ∈ s, algebraMap k F (c i) * (algebraMap k F (u^n) * x)^i := by
    simp only [a,hc,map_sum,map_mul,map_pow,AlgHom.commutes,tx]
  have ha n : a n ∈ A := by
    rw [ea]
    exact sum_mem fun _ _ => mul_mem (A.algebraMap_mem _) (pow_mem
      (mul_mem (A.algebraMap_mem _) (Algebra.subset_adjoin rfl)) _)

  have am : a m = a 0 := by rw [ea,ea,hu,pow_zero]
  have succ n : τ (a n) = a (n+1) := by unfold a; rw [pow_succ', AlgHom.mul_apply]
  have na n : ‖a n‖ = ‖d‖ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← succ, hnorm, ih]
  let y := ∏ n ∈ Finset.range m, a n
  have fix : τ y = y := by
    apply mul_right_cancel₀ (show a 0 ≠ 0 from hd0)
    conv_rhs => rw [← am]
    unfold y
    simp_rw [map_prod, succ]
    rw [← Finset.prod_range_succ', Finset.prod_range_succ]
  have ny : ‖τ (y*z) - y*z‖ = ‖d‖^m := by
    rw [map_mul,fix,← mul_sub,norm_mul,he,mul_one]
    simp [y, norm_prod, na]
  have hy : y*z ∈ A := by
    have e0 : a 0 = d := rfl
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    unfold y
    rw [Finset.prod_range_succ',e0,mul_assoc,e,mul_div_cancel₀ _ hd0]
    exact mul_mem (prod_mem (fun _ _ => ha _)) hw
  have hd' := norm_pos_iff.mpr hd0
  obtain ⟨i,b,hb,hb'⟩ := error h τ u hx hy (ny.symm ▸ pow_pos hd' _)
  obtain ⟨j,-,hj⟩ := dominant h s c (hc ▸ hd')
  rw [← hc] at hj

  rw [ny] at hb
  have ij : i = j*m := by
    apply h b (c j ^ m) i (j*m) (hb ▸ pow_pos hd' _)
    rw [← hb, hj, ← norm_pow,mul_pow, pow_mul,map_pow]
  exact hb' (by rw [ij,mul_comm,pow_mul,hu,one_pow])


variable {Ω : Type} [NontriviallyNormedField Ω] [CharZero Ω] [CompleteSpace Ω]
  [IsUltrametricDist Ω] [IsAlgClosed Ω] [Rich Ω]
variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω]

theorem obstruction [Sen.AxAPI]
    (K : IntermediateField ℚ_[p] Ω) [IsAlgClosed K]
    (S : Set Ω) (hs : S.Countable) (hk : S ⊆ K) (hd : (K : Set Ω) ⊆ closure S)
    (x : ℕ → Ω) (hx : ∀ i, x (i+1)^p = x i) (hx' : ∀ i, x i ≠ 0)
    (sep : ∀ i, Separates K (x i))
    (u : ℕ → K) (hu : ∀ i, u (i+1)^p = u i) (hu' : u 0 = 1)
    (b : Ω)
    (hb : ∀ φ, Pres φ → Fixes S φ → (∀ i, φ (x i) = x i) → φ b = b) :
    ∃ φ, Pres φ ∧ Fixes S φ ∧ (∀ i, φ (x i) = u i * x i) ∧ ‖φ b - b‖ ≠ 1 := by
  -- Descent to the completed union.
  let L i := (K⟮x i⟯).restrictScalars ℚ_[p]
  let M := ⨆ i, L i
  have hm : Monotone L :=
    monotone_nat_of_le_succ fun i => show K⟮x i⟯ ≤ K⟮x (i+1)⟯ from
      adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (by
        rw [← hx i]
        exact pow_mem (mem_adjoin_simple_self K (x (i+1))) _))

  have sub : S ∪ Set.range x ⊆ M := by
    rintro _ (hv|⟨i,rfl⟩)
    · exact (le_iSup L 0) (K⟮x 0⟯.algebraMap_mem ⟨_,hk hv⟩)
    · exact (le_iSup L i) (mem_adjoin_simple_self K _)
  have bc : b ∈ closure (M : Set Ω) :=
    descent (close M) isClosed_closure (hs.union (Set.countable_range x))
      (sub.trans subset_closure) b (fun φ hφ h =>
        hb φ hφ (fun z hz => h z (Or.inl hz)) (fun i => h _ (Or.inr ⟨i,rfl⟩)))
  obtain ⟨z,hz,hzb⟩ := Metric.mem_closure_iff.mp bc 1 one_pos
  rw [show (M : Set Ω) = _ from coe_iSup_of_directed hm.directed_le] at hz
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
  -- Twisting endomorphism.
  have hp (i) : u i ^ (p^i) = 1 := by
    induction i with
    | zero => rw [pow_zero,pow_one,hu']
    | succ i ih => rw [pow_succ', pow_mul, hu, ih]
  let y i := (u i : Ω) * x i
  have hy i : y (i+1)^p = y i := by
    unfold y
    rw [mul_pow,hx, ← hu i]
    rfl
  have e (i) (a : K) : dist (y i) a = dist (x i) a := by
    have one : ‖(u i : Ω)‖ = 1 := by
      have hpn : 0 < p^i := pow_pos (Fact.out : p.Prime).pos i
      change ‖u i‖ = 1
      exact pow_left_inj₀ (norm_nonneg _) zero_le_one hpn.ne' |>.mp (by rw [← norm_pow,hp,norm_one,one_pow])

    have ne : dist (x i) 0 ≠ dist 0 (a:Ω) := by
      rw [dist_zero_left,dist_zero_right]
      intro eq
      apply Nat.one_ne_zero
      exact sep i 1 a 1 0 (by rw [map_one,pow_one,one_mul]; exact norm_pos_iff.mpr (hx' i))
        (by rw [map_one,pow_one,one_mul,pow_zero,mul_one]; exact eq)
    have de : dist (y i) 0 = dist (x i) 0 := by simp [y,one]
    rw [dist_eq_max_of_dist_ne_dist _ _ _ (de.symm ▸ ne), de,
      dist_eq_max_of_dist_ne_dist _ _ _ ne]
  have : IsAlgClosed (K.restrictScalars ℚ) := inferInstanceAs (IsAlgClosed K)
  obtain ⟨φ,hφ,hφS,hφx⟩ := root_move p (K.restrictScalars ℚ) hs hk x y hx hy e
  refine ⟨φ,hφ,hφS,hφx,?_⟩
  have hc := (AddMonoidHomClass.isometry_of_norm φ hφ).continuous
  let τ : Ω →ₐ[K] Ω := { φ with
    commutes' := fun a => (show Set.EqOn φ id (closure S) from
      Set.EqOn.closure (fun z hz => hφS z hz) hc continuous_id) (hd a.prop) }
  have ne : ‖φ z - z‖ ≠ 1 :=
    difference (sep n) τ hφ (u n) (hφx n) _
      (pow_pos (Fact.out : p.Prime).pos n) (hp n) z hn
  intro he
  have lt : ‖φ (z-b) - (z-b)‖ < 1 := by
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
    rw [hφ, norm_neg,max_self, ← dist_eq_norm, dist_comm]
    exact hzb

  have e' : φ z - z = φ (z-b) - (z-b) + (φ b - b) := by rw [map_sub]; abel
  exact ne (by rw [e',norm_add_eq_max_of_norm_ne_norm
    ((lt.trans_eq he.symm).ne), he,max_eq_right lt.le])


omit [CompleteSpace Ω] [IsAlgClosed Ω] in
lemma outside (K : IntermediateField ℚ_[p] Ω)
    (S : Set Ω) (hs : S.Countable) (hd : (K : Set Ω) ⊆ closure S) :
    ∃ x : Ω, x ≠ 0 ∧ ‖x‖ < 1 ∧ ∀ a : K, ‖a‖ ≠ ‖x‖ := by
  obtain ⟨r,⟨hr,hr'⟩,h⟩ : ∃ r ∈ Set.Ioo (0:ℝ) 1, r ∉ norm '' S := by
    by_contra! h
    exact not_le_of_gt zero_lt_one (Cardinal.Real.Ioo_countable_iff.mp ((hs.image norm).mono (fun r => h r)))
  obtain ⟨x,hx⟩ := Rich.values (F := Ω) r hr
  subst r
  refine ⟨x,norm_pos_iff.mp hr,hr', fun a ha => ?_⟩
  obtain ⟨b,hb,hb'⟩ := Metric.mem_closure_iff.mp (hd a.prop) ‖x‖ hr
  refine h ⟨b,hb,?_⟩
  have eq : dist (a : Ω) 0 = ‖x‖ := (dist_zero_right _).trans ha
  rw [dist_comm, ← eq] at hb'
  rw [← eq, ← dist_zero_right b, dist_eq_max_of_dist_ne_dist _ _ _ hb'.ne,
    max_eq_right hb'.le]

omit [CharZero Ω] [CompleteSpace Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] [Rich Ω] in
lemma separates (K : IntermediateField ℚ_[p] Ω) [IsAlgClosed K]
    (x : Ω) (n : ℕ) (hx : ∀ a : K, ‖a‖ ≠ ‖x^n‖) : Separates K x := by
  have hn (a : K) : ‖a‖ ≠ ‖x‖ := fun h => hx (a^n) (by rw [norm_pow,h,norm_pow])

  have aux (a b : K) (i j : ℕ) (hp : 0 < ‖(a:Ω) * x^i‖)
      (he : ‖(a:Ω)*x^i‖ = ‖(b:Ω)*x^j‖) : j ≤ i := by
    by_contra! h
    rw [norm_mul] at hp
    rw [norm_mul,norm_mul, show j = (j-i)+i by omega, pow_add,norm_mul,← mul_assoc] at he
    have h0 : ‖(b:Ω)‖ ≠ 0 := by
      intro e
      rw [he,e,zero_mul,zero_mul] at hp
      exact lt_irrefl _ hp
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (a/b) (show 0 < (j-i) by omega)
    apply hn c
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (show j-i ≠ 0 by omega)).mp
    rw [← norm_pow,hc,norm_div]
    refine (div_eq_iff h0).mpr ?_
    rw [mul_comm, ← norm_pow]
    exact mul_right_cancel₀ (right_ne_zero_of_mul hp.ne') he
  intro a b i j hp he
  exact le_antisymm (aux b a j i (he ▸ hp) he.symm) (aux a b i j hp he)

end OAI.ArithmeticGeometry.Langlands.FF.Extend
