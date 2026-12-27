module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Forms
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-! Level one: the Hauptmodul. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F
open UpperHalfPlane Auto Polynomial Filter Topology
open scoped LaurentSeries MatrixGroups

variable {f g : F}

public section

lemma level_one : f.Level 1 ↔ ∀ γ, slash (GQ.int γ) f = f :=
  ⟨fun h γ ↦ h γ (CongruenceSubgroup.mem_Gamma_one _),fun h γ _ ↦ h γ⟩

lemma slash_j (γ) : slash (GQ.int γ) j = j := level_one.mp level_j γ

abbrev jRing := Algebra.adjoin ℂ ({j} : Set F)

lemma jRing_le : jRing ≤ holRing := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hol_j)

lemma hol_aeval (p : ℂ[X]) : (aeval j p).Hol :=
  jRing_le (by rw [jRing,Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p,rfl⟩)

lemma slash_aeval (p : ℂ[X]) (γ) : slash (GQ.int γ) (aeval j p) = aeval j p := by
  rw [← aeval_algHom_apply,slash_j]

end


public lemma transcendental_j : Transcendental ℂ j := by
  rintro ⟨p,hp,h⟩
  obtain ⟨a,e⟩ := (IsAlgClosed.splits p).mem_range_of_isRoot hp
    (i := algebraMap ℂ F) (x := j) (by rw [IsRoot,eval_map]; exact h)
  have ha := good_j.coeff
  rw [q_j.unique (by rw [← e,AlgHom.commutes]; exact Mer.q_const (by decide) a),
      LaurentSeries.algebraMap_apply] at ha
  simp at ha

private lemma const_of_bounded (l : f.Level 1) (h : f.Hol) (b : IsBoundedAtImInfty f.mer) :
    ∃ c, f = algebraMap ℂ F c := by
  have sl (γ : SL(2,ℤ)) : SlashAction.map (0:ℤ) γ (f.mer : ℍ → ℂ) = f.mer := by
    ext z
    rw [ModularForm.SL_slash_apply,neg_zero,zpow_zero,mul_one,
        ← Mer.slash_int, ← mer_slash,level_one.mp l γ]
  let u : ModularForm 𝒮ℒ 0 := {
    toFun := f.mer
    slash_action_eq' := by rintro _ ⟨γ,rfl⟩; exact sl γ
    holo' := mdifferentiable_iff.mpr (fun z hz ↦
      (AnalyticAt.differentiableAt (h ⟨z,hz⟩)).differentiableWithinAt)
    bdd_at_cusps' := fun hc ↦ (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
      (fun γ _ ↦ by rw [sl]; exact b)
  }
  obtain ⟨c,e⟩ := ModularFormClass.levelOne_weight_zero_const u
  refine ⟨c,ext ?_⟩
  rw [AlgHom.commutes]
  exact Mer.ext fun z ↦ by rw [Mer.algebraMap_apply]; exact congrFun e z


private lemma principal (n : ℕ) (l : f.Level 1) (h : f.Hol)
    {s} (q : f.mer.HasQ 1 s) (e : ∀ i : ℤ, i < -n → s.coeff i = 0) : f ∈ jRing := by
  induction n generalizing f s with
  | zero =>
    obtain ⟨c,rfl⟩ := const_of_bounded l h (q.bounded
      (HahnSeries.le_orderTop_iff_forall.mpr <| by simpa using e))
    exact jRing.algebraMap_mem _
  | succ n ih =>
    let c := s.coeff (-(n.succ:ℤ))
    let g := algebraMap ℂ F c * j^n.succ
    have gm : g ∈ jRing := jRing.mul_mem (jRing.algebraMap_mem _) (jRing.pow_mem
      (Algebra.subset_adjoin <| Set.mem_singleton _) _)
    have t : (mer (f-g)).HasQ 1 (s - algebraMap ℂ _ c * qexp 1 j ^ n.succ) := by
      simp only [g,map_sub,map_mul,map_pow,AlgHom.commutes]
      exact q.sub ((Mer.q_const q.pos c).mul (q_j.pow _))
    rw [← sub_add_cancel f g]
    refine jRing.add_mem (ih ?_ (holRing.sub_mem h (jRing_le gm)) t ?_) gm
    · rw [level_one]
      intro γ; simp [g,level_one.mp l,slash_j]
    · have r := good_j.pow n.succ
      rw [mul_neg_one] at r
      intro i ei
      rw [HahnSeries.coeff_sub,LaurentSeries.algebraMap_apply]
      change _ - (HahnSeries.single (0:ℤ) c * _).coeff _ = _
      rw [HahnSeries.coeff_single_mul,sub_zero]
      rcases lt_or_eq_of_le (show i ≤ -(n.succ:ℤ) by omega) with p|rfl
      · simp [r.zero p,e _ p]
      · rw [r.coeff,mul_one,sub_self]


public section

lemma mem_jRing (l : f.Level 1) (h : f.Hol) : f ∈ jRing :=
  principal (-(qexp 1 f).order).toNat l h (l.hasQ (by decide)) fun i e ↦
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)

lemma polynomial (l : f.Level 1) (h : f.Hol) : ∃ p : ℂ[X], aeval j p = f := by
  have t := mem_jRing l h
  rw [jRing,Algebra.adjoin_singleton_eq_range_aeval] at t
  exact t

lemma j_surjective : Function.Surjective j.mer := by
  intro c
  by_contra! h
  let g := j - algebraMap ℂ F c
  have v (z) : g.mer z ≠ 0 := by
    simp only [g,map_sub,AlgHom.commutes]
    rw [((hol_j z).spec.sub (.scalar c)).eq]
    exact sub_ne_zero.mpr (h z)
  have n : g ≠ 0 := fun e ↦ v I (by rw [e,map_zero,Mer.zero_apply])
  have l : (g⁻¹).Level 1 := level_one.mpr fun γ ↦ by simp [g,slash_j]
  obtain ⟨p,hp⟩ := polynomial l (by rw [Hol,map_inv₀]; exact Mer.hol_inv v)
  have e : p * (X - C c) = 1 := by
    apply transcendental_iff_injective.mp transcendental_j
    rw [map_mul,hp,map_sub,aeval_X,aeval_C,map_one]
    exact inv_mul_cancel₀ n
  simpa using congrArg (aeval c) e

end


/-! Clearing poles -/

open HahnSeries in
private lemma raise (s t : ℂ⸨X⸩) (p : 0 < s.orderTop) :
    ∃ n : ℕ, 0 ≤ (s^n*t).orderTop := by
  by_cases x : s = 0
  · exact ⟨1,by simp [x]⟩
  by_cases y : t = 0
  · exact ⟨0,by simp [y]⟩
  have h : 0 < s.order := WithTop.coe_lt_coe.mp
    (by rwa [order_eq_orderTop_of_ne_zero x])
  obtain ⟨n,hn⟩ := Archimedean.arch (-t.order) h
  exact ⟨n,by
    rw [zero_le_orderTop_iff,order_mul (pow_ne_zero _ x) y,order_pow]
    exact neg_le_iff_add_nonneg.mp hn⟩

private def Clears (f : F) (p : ℂ[X]) (z : ℍ) : Prop := (mer (aeval j p * f)).Reg z

private lemma Clears.dvd {p q z} (h : Clears f p z) (e : p ∣ q) : Clears f q z := by
  obtain ⟨r,rfl⟩ := e
  rw [Clears,map_mul (aeval j),mul_comm (aeval _ p),mul_assoc,map_mul]
  exact (hol_aeval r z).mul h

private lemma Clears.near {p z} (h : Clears f p z) : ∀ᶠ w in 𝓝 z, Clears f p w :=
  (continuous_coe.tendsto z).eventually (AnalyticAt.eventually_analyticAt h)


private lemma clears_point (f : F) (z : ℍ) : ∃ p : ℂ[X], p ≠ 0 ∧ Clears f p z := by
  let c := j.mer z
  have v : (j.mer - algebraMap ℂ Mer c).Spec z 0 := sub_self c ▸ (hol_j z).spec.sub (.scalar c)
  have h := lt_of_le_of_ne ((Mer.reg_iff ..).mp v.reg) (Ne.symm (fun e ↦
    ((Mer.ne_zero_iff ..).mpr e) v.eq))
  obtain ⟨n,hn⟩ := raise _ (Mer.expansion z f.mer) h
  exact ⟨(X-C c)^n, pow_ne_zero _ (X_sub_C_ne_zero c),by
    simpa only [Clears,Mer.reg_iff,map_mul,map_pow,map_sub,aeval_X,aeval_C,AlgHom.commutes] using hn⟩

private lemma clears_compact (f : F) {S : Set ℍ} (h : IsCompact S) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ z ∈ S, Clears f p z := by
  refine h.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,one_ne_zero,by simp⟩
  · rintro _ _ e ⟨p,n,c⟩; exact ⟨p,n,fun z hz ↦ c z (e hz)⟩
  · rintro _ _ ⟨p,a,b⟩ ⟨q,c,d⟩
    exact ⟨p*q,mul_ne_zero a c,fun z hz ↦ Or.elim hz (fun h ↦ (b z h).dvd (dvd_mul_right ..))
      (fun h ↦ (d z h).dvd (dvd_mul_left ..))⟩
  · intro z _
    obtain ⟨p,n,c⟩ := clears_point f z
    exact ⟨_,mem_nhdsWithin_of_mem_nhds c.near,p,n,fun _ h ↦ h⟩


private lemma clears_fd (f : F) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ z ∈ ModularGroup.fd, Clears f p z := by
  obtain ⟨A,h⟩ := (atImInfty_mem _).mp f.modular.growth.reg
  obtain ⟨p,n,k⟩ := clears_compact f (ModularGroup.isCompact_truncatedFundamentalDomain A)
  refine ⟨p,n,fun z hz ↦ ?_⟩
  rcases le_total z.im A with a|a
  · exact k z ⟨hz,a⟩
  · rw [Clears,map_mul]
    exact (hol_aeval p z).mul (h z a)

public lemma clear (f : F) : ∃ p : ℂ[X], p ≠ 0 ∧ (aeval j p * f).Hol := by
  choose p pn hp using clears_fd
  let s := f.orbit_finite.toFinset
  refine ⟨∏ g ∈ s, p g,Finset.prod_ne_zero_iff.mpr (fun g _ ↦ pn _),fun z ↦ ?_⟩
  obtain ⟨γ,v⟩ := ModularGroup.exists_smul_mem_fd z
  have e : slash (GQ.int γ⁻¹) f ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨_,rfl⟩
  have w := (hp _ _ v).dvd (Finset.dvd_prod_of_mem p e)
  have x : (GQ.real (GQ.int γ⁻¹)) • (γ • z) = z := by rw [GQ.real_int]; exact inv_smul_smul γ z
  rw [← x,← Mer.reg_slash,← mer_slash,map_mul (slash _),slash_aeval]
  exact w


/-! The level-one base -/

open scoped IntermediateField

section
variable (K : Type) [Field K] [Algebra K F] [Algebra K ℂ] [IsScalarTower K ℂ F]

private def base : RatFunc K →ₐ[K] F :=
  IsFractionRing.liftAlgHom (transcendental_iff_injective.mp (transcendental_j.of_tower_top K))

private lemma base_poly (p : K[X]) : base K (algebraMap K[X] _ p) = aeval j p := by
  rw [base, IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]; rfl

private lemma base_num (r : RatFunc K) : base K r = aeval j r.num / aeval j r.denom := by
  conv_lhs => rw [← r.num_div_denom,map_div₀,base_poly,base_poly]

private lemma base_range : (∃ r, base K r = f) ↔ f ∈ K⟮j⟯ := by
  rw [IntermediateField.mem_adjoin_simple_iff]
  refine ⟨?_,?_⟩
  · rintro ⟨r,rfl⟩; exact ⟨_,_,base_num K r⟩
  · rintro ⟨p,q,rfl⟩
    rw [← base_poly,← base_poly]; exact ⟨_,map_div₀ _ _ _⟩

end

public section

@[no_expose] instance : Algebra (RatFunc ℂ) F := (base ℂ).toAlgebra
@[no_expose] instance : Algebra (RatFunc ℚ) F := (base ℚ).toAlgebra
instance : IsScalarTower ℂ (RatFunc ℂ) F :=
  .of_algebraMap_eq fun a ↦ ((base ℂ).commutes a).symm

lemma baseC_poly (p : ℂ[X]) :
    algebraMap (RatFunc ℂ) F (algebraMap ℂ[X] _ p) = aeval j p := base_poly _ _


lemma baseQ_poly (p : ℚ[X]) :
    algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] _ p) = aeval j p := base_poly _ _

lemma baseC_X : algebraMap (RatFunc ℂ) F RatFunc.X = j := by
  rw [← RatFunc.algebraMap_X,baseC_poly,aeval_X]
lemma baseQ_X : algebraMap (RatFunc ℚ) F RatFunc.X = j := by
  rw [← RatFunc.algebraMap_X,baseQ_poly,aeval_X]

lemma baseC_num (r : RatFunc ℂ) :
    algebraMap _ F r = aeval j r.num / aeval j r.denom := base_num _ _
lemma baseQ_num (r : RatFunc ℚ) :
    algebraMap _ F r = aeval j r.num / aeval j r.denom := base_num _ _

lemma baseC_range : (∃ r, algebraMap (RatFunc ℂ) F r = f) ↔ f ∈ ℂ⟮j⟯ := base_range ℂ
lemma baseQ_range : (∃ r, algebraMap (RatFunc ℚ) F r = f) ↔ f ∈ ℚ⟮j⟯ := base_range ℚ

lemma levelField_one : levelField 1 = ℂ⟮j⟯ := by
  apply le_antisymm _ (IntermediateField.adjoin_simple_le_iff.mpr level_j)
  intro f h
  rw [IntermediateField.mem_adjoin_simple_iff]
  obtain ⟨p,n,c⟩ := clear f
  obtain ⟨q,e⟩ := polynomial ((level_one.mpr (slash_aeval p)).mul h) c
  exact ⟨q,p,by
    rw [e,mul_comm,mul_div_cancel_right₀]
    exact fun e ↦ transcendental_j ⟨p,n,e⟩⟩


lemma level_baseC : f.Level 1 ↔ ∃ r, algebraMap (RatFunc ℂ) F r = f := by
  rw [← mem_levelField,levelField_one,baseC_range]

lemma slash_baseC (r : RatFunc ℂ) (γ) :
    slash (GQ.int γ) (algebraMap _ F r) = algebraMap _ F r :=
  level_one.mp (level_baseC.mpr ⟨_,rfl⟩) γ

lemma slash_baseQ (r : RatFunc ℚ) (γ) :
    slash (GQ.int γ) (algebraMap _ F r) = algebraMap _ F r := by
  apply level_one.mp
  exact (IntermediateField.adjoin_simple_le_iff.mpr
    (show j ∈ (levelField 1).restrictScalars ℚ from level_j))
    (baseQ_range.mp ⟨_,rfl⟩)

/-- Level field viewed over the fixed base. -/
@[expose] def over (N : ℕ) : IntermediateField (RatFunc ℂ) F where
  carrier := levelField N
  add_mem' := Level.add
  mul_mem' := Level.mul
  inv_mem' _ := Level.inv
  algebraMap_mem' _ := (level_baseC.mpr ⟨_,rfl⟩).mono (one_dvd N)

lemma mem_over {N} : f ∈ over N ↔ f.Level N := Iff.rfl

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F
