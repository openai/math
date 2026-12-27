module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends.Shapiro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base.DiscTower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.CalibrationImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cup

/-!
# Permutation calibration

Euler factor for the augmentation representation. Then put together
paired calibration and Shapiro calculation to determine the slope on
the augmentation.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
open Common Hodge Polynomial Module _root_.CategoryTheory CategoryTheory
open scoped Site BSD.ModuleTop

variable {p : Nat.Primes} (K : Base p)

lemma charpoly_sigma :
    K.sigma.toLinearMap.charpoly = X ^ localDeg ℚ_[p] K - C 1 := by
  have ho : orderOf K.sigma = localDeg ℚ_[p] K :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one K.sigma_pow)
      ((K.sigma_pow_eq_one_iff _).mp (pow_orderOf_eq_one _))
  have h := localDeg_pos ℚ_[p] K
  have hf : IsOfFinOrder K.sigma := orderOf_pos_iff.mp (ho.symm ▸ h)
  have hd := K.sigma.toLinearMap.minpoly_dvd_charpoly
  rw [minpoly_algEquiv_toLinearMap _ hf, ho] at hd
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_X_pow_sub_C _ h.ne') (LinearMap.charpoly_monic _) hd ?_
  rw [LinearMap.charpoly_natDegree, K.unr_degree, natDegree_X_pow_sub_C]

lemma euler_perm : euler (P K) = 1 - X ^ localDeg ℚ_[p] K := by
  rw [euler, charpoly_same _ K.sigma.toLinearMap (evalD K .cris)
      (fun x => (evalD_phi K x).symm),
    charpoly_sigma, reverse, natDegree_X_pow_sub_C, reflect_sub, reflect_C]
  simp

lemma eval_euler_twist (V : CRep ℚ_[p] (Gp p))
    [Module.Finite ℚ_[p] V] [ContinuousSMul ℚ_[p] V]
    (n : ℤ) (a : ℚ_[p]) :
    (euler (V.tateTwist p n)).eval a = (euler V).eval (a * (p : ℚ_[p])^(-n)) := by
  rw [eval_euler, eval_euler]
  let e : Cris (base p) V ≃ₗ[ℚ_[p]] Cris (base p) (V.tateTwist p n) :=
    Cris.twist (base p) V n
  refine Eq.trans ?_ (LinearMap.det_conj _ e)
  apply congrArg
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change e x - a • Cris.phi _ _ (e x) =
    e (e.symm (e x) - (_ : ℚ_[p]) • Cris.phi _ _ (e.symm (e x)))
  rw [e.symm_apply_apply, map_sub, map_smul, mul_smul]
  dsimp only [e]
  rw [Cris.phi_twist]

variable {K} {L : Base p} [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)]

omit [IsScalarTower K L (PadicAlgCl p)] in
lemma Wide.degree (hw : Wide K L) :
    localDeg ℚ_[p] L = localDeg ℚ_[p] K * finrank K L := by
  rw [localDeg_mul _ K L, ← localRam_mul_localDeg, hw.ram, one_mul]

lemma Wide.euler_split (hw : Wide K L) :
    euler (P L) = euler (P K) * euler (A K L) := by
  have h : IsSum (R := ℚ_[p]) (D.map .cris (base p) (pull ℚ_[p] (K.le L)))
      (D.map .cris (base p) (incl K L ℚ_[p])) :=
    (hw.split ℚ_[p]).periods (K := base p) .cris
  unfold euler
  rw [h.charpoly (Cris.phi_map (base p) (pull ℚ_[p] (K.le L)))
    (Cris.phi_map (base p) (incl K L ℚ_[p])), reverse_mul]
  rw [(LinearMap.charpoly_monic _).leadingCoeff, (LinearMap.charpoly_monic _).leadingCoeff,
    one_mul]
  exact one_ne_zero

lemma Wide.euler_A (hw : Wide K L) :
    euler (A K L) =
      ∑ i ∈ Finset.range (finrank K L), (X ^ localDeg ℚ_[p] K) ^ i := by
  apply mul_left_cancel₀ (euler_ne_zero (P K))
  rw [← hw.euler_split, euler_perm, euler_perm, mul_neg_geom_sum, ← pow_mul, hw.degree]

private lemma at_one (hw : Wide K L) :
    (euler (A K L)).eval 1 ≠ 0 ∧ ((euler (A K L)).eval 1).valuation = 0 := by
  have e : (euler (A K L)).eval 1 = finrank K L := by
    rw [hw.euler_A, eval_finsetSum]
    simp
  rw [e]
  exact ⟨Nat.cast_ne_zero.mpr (zero_lt_one.trans hw.large).ne', hw.val_rank⟩

private lemma val_diff (x : ℚ_[p]) (hx : x.valuation < 0) :
    1 - x ≠ 0 ∧ (1 - x).valuation = x.valuation := by
  have neg {a : ℚ_[p]} : (-a).valuation = a.valuation := by
    have h : (-a)^2 = a^2 := by ring
    have := congrArg Padic.valuation h
    rw [Padic.valuation_pow, Padic.valuation_pow] at this
    omega
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have hn : 1 - x ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hx)
  refine ⟨hn, ?_⟩
  have h₁ := Padic.le_valuation_add (x := 1) (y := -x) (by rwa [← sub_eq_add_neg])
  have e : 1 + -(1-x) = x := by abel
  have h₂ := Padic.le_valuation_add (show 1 + -(1-x) ≠ 0 by rwa [e])
  rw [e, Padic.valuation_one, neg] at h₂
  rw [Padic.valuation_one, neg, ← sub_eq_add_neg] at h₁
  omega

private lemma inv_perm (K : Base p) :
    (euler (P K)).eval (p : ℚ_[p])⁻¹ ≠ 0 ∧
      ((euler (P K)).eval (p : ℚ_[p])⁻¹).valuation = -(localDeg ℚ_[p] K : ℤ) := by
  rw [euler_perm, eval_sub, eval_one, eval_pow, eval_X]
  have hv : ((p : ℚ_[p])⁻¹ ^ localDeg ℚ_[p] K).valuation = -(localDeg ℚ_[p] K : ℤ) := by
    simp [Padic.valuation_pow]
  rw [← hv]
  apply val_diff
  have := localDeg_pos ℚ_[p] K
  omega

private lemma twist_one (hw : Wide K L) :
    (euler ((A K L).tateTwist p 1)).eval 1 ≠ 0 ∧
      ((euler ((A K L).tateTwist p 1)).eval 1).valuation =
      -((localDeg ℚ_[p] L : ℤ) - localDeg ℚ_[p] K) := by
  rw [eval_euler_twist, zpow_neg, zpow_one, one_mul]
  obtain ⟨hn,hv⟩ := inv_perm L
  rw [hw.euler_split, eval_mul] at hn hv
  obtain ⟨h,h'⟩ := mul_ne_zero_iff.mp hn
  refine ⟨h', ?_⟩
  rw [Padic.valuation_mul h h', (inv_perm K).2] at hv
  omega

lemma Wide.regular_delta (hw : Wide K L) :
    Regular (A K L) 1 ∧ Regular ((A K L).tateTwist p 1) 1 ∧
      delta (A K L) 1 = (localDeg ℚ_[p] L : ℤ) - localDeg ℚ_[p] K ∧
      delta ((A K L).tateTwist p 1) 1 = -delta (A K L) 1 := by
  let e := (dotA K L ℚ_[p]).tateDualIso hw.perfect.bijective
  let f := (dotA K L ℚ_[p]).flip.tateDualIso hw.perfect.flip.bijective
  obtain ⟨h,hd⟩ := at_one hw
  obtain ⟨h',hd'⟩ := twist_one hw
  unfold Regular delta
  rw [inv_one, ← euler_iso e, ← euler_iso f, hd, hd']
  exact ⟨⟨h,h'⟩, ⟨h',h⟩, by omega, by omega⟩

/-! ## Conclusion -/

variable {ι : Type}

private lemma adapted {V : CRep ℚ_[p] (Gp p)} (h : Weights (base p) V 0 0)
    (a : Basis ι ℚ_[p] (DR (base p) V)) :
    DR.Adapted (K := base p) a (fun _ => 0) := by
  intro n x
  by_cases hn : n < 0
  · have hz : DR.fil (base p) V (-n) = ⊥ :=
      bot_unique ((DR.fil_anti (base p) V (show 1-0 ≤ -n by omega)).trans h.2.le)
    rw [hz, Submodule.mem_bot]
    constructor
    · rintro rfl; simp
    · intro h
      exact a.ext_elem (by simpa using fun i => h i hn)
  · have ht : DR.fil (base p) V (-n) = ⊤ :=
      top_unique (h.1.ge.trans (DR.fil_anti (base p) V (by omega)))
    simp [ht, hn]

private lemma tau_twist (hw : Wide K L) (hr : Regular (A K L) 1)
    (v : ι → ((A K L).tateTwist p 1).H1) :
    ((latticeA K L).tateTwist 1).tau v =
      ZWeight.weight p ((latticeA K L).tateTwist 1).inc.H1 v := by
  have ht : Submodule.torsion ℤ_[p] (latticeA K L).T.H1 = ⊥ :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mp hw.torsion_free
  rw [CRep.ZLattice.tau, hw.perfect.alog_second (base p) hr.noCrisFixed.invariants,
    ZWeight.tors, ht, alog_unique, Nat.cast_zero, sub_zero]

private lemma tone_one (S : Slope p) (V : CRep ℚ_[p] (Gp p))
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V] [Fintype ι]
    (T : V.ZLattice p) (d : Basis ι ℚ_[p] (DR (base p) V))
    (u : Basis ι ℚ_[p] V.H1) (v : Basis ι ℚ_[p] (V.tateTwist p 1).H1)
    (hV : IsDR (base p) V) (hu : IsBK d (fun _ => 0) u)
    (hv : IsBK (V := V.tateTwist p 1) (d.map (DR.twist (base p) V 1)) (fun _ => 1) v)
    (hr : Regular V 1) (hr' : Regular (V.tateTwist p 1) 1) :
    S.s (V.tateTwist p 1) =
      (((T.tau u - delta V 1) - ((T.tateTwist 1).tau v - delta (V.tateTwist p 1) 1) : ℤ) : ℝ) := by

  have h := S.tone V 1 T d (fun _ => 0) u v hV hu hv (fun _ => le_rfl) le_rfl hr hr'
  have ht : toll p 1 (fun _ : ι => 0) = 0 := by simp [toll]
  rw [ht, Int.cast_zero, sub_zero, Nat.cast_one (R := ℝ), one_mul] at h
  push_cast
  exact eq_sub_of_add_eq' (eq_sub_iff_add_eq.mp h)

lemma Wide.slope (S : Slope p) (hw : Wide K L) :
    S.s ((A K L).tateTwist p 1) = ((L.discVal - K.discVal : ℤ) : ℝ) := by
  obtain ⟨hr,hr',hδ,hδ'⟩ := hw.regular_delta
  obtain ⟨hpot,hwt⟩ := artin_isPotST_weights (K := base p) (finite_A K L)
  have hd := hpot.isDR
  have hd' := hd.twist 1
  let a := finBasis ℚ_[p] (DR (base p) (A K L))
  have ha := adapted hwt a
  obtain ⟨u,hu⟩ := ha.exists_isBK hd hr.noCrisFixed hr.dual_noCrisFixed
  obtain ⟨v,hv⟩ := (ha.twist 1).exists_isBK hd' hr'.noCrisFixed hr'.dual_noCrisFixed
  have sum : (latticeA K L).tau u + ((latticeA K L).tateTwist 1).tau v =
      (Ends.gram (pairDR (dotA K L ℚ_[p])) a).valuation := by
    rw [hw.perfect.tau_calibration hd hd' hr.noCrisFixed hr'.noCrisFixed hu hv]
    simp only [Basis.map_apply]
    rfl
  have diff := hw.aug_count a v hv
  rw [← sum, ← tau_twist hw hr v] at diff
  rw [tone_one S _ (latticeA K L) a u v hd hu hv hr hr']
  apply congrArg
  omega

theorem permutation (S : Slope p) (K : Base p) :
    ∃ (e : ℕ) (A : CRep ℚ_[p] (Gp p))
      (_ : Module.Finite ℚ_[p] A) (_ : IsModuleTopology ℚ_[p] A),
      0 < e ∧ (Set.range A.ρ).Finite ∧
      (∀ g ∈ localInertia ℚ_[p], A.ρ.character g =
        (e * Representation.permCount K.iota.toMonoidHom.range g : ℚ_[p])) ∧
      S.s (A.tateTwist p 1) = (e : ℝ) * K.discVal := by
  obtain ⟨L,_,_,hw⟩ := exists_wide K
  refine ⟨finrank K L - 1, A K L, inferInstance, inferInstance,
    Nat.sub_pos_of_lt hw.large, finite_A K L, ?_, ?_⟩
  · intro g hg
    rw [eq_sub_of_add_eq' (hw.character g).symm, character_P, character_P,
      subgroup, K.permCount_tower L hw.ram g hg, subgroup,
      Nat.cast_sub hw.large.le, Nat.cast_mul, Nat.cast_one, sub_mul, one_mul]
  · rw [hw.slope S, K.discVal_tower L hw.ram, Nat.cast_sub hw.large.le]
    push_cast
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ends
