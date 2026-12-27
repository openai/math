module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BrauerCores
public import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Function Topology

section Norm
variable {F E : Type} [NontriviallyNormedField F] [LocalFld F]
  [NontriviallyNormedField E] [LocalFld E]
  [NormedAlgebra F E] [FiniteDimensional F E]
  (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E)

open unitsRep GalAbs

private abbrev small := (unitsRep F).res (restrict i)
private abbrev big := (small i).coind (restrict i) (restrict_isOpenEmbedding i)


private abbrev shrink : (big i).res (restrict i) ⟶ unitsRep E :=
  CRep.coindEval _ _ _ ≫ along i

private abbrev tr : big i ⟶ unitsRep F := CRep.coindTrace _ _ _

private def value (x : Eˣ) : big i :=
  ⟨fun _ ↦ Additive.ofMul (Units.map (embedding i).toMonoidHom x),
   fun σ _ ↦ by
     apply Additive.toMul.injective
     exact Units.ext (restrict_embedding i σ _).symm⟩

private theorem shrink_val (x : Eˣ) :
    shrink i (value i x) = includeBase (.ofMul x) :=
  Additive.toMul.injective (Units.ext (embedding_commutes i _))

private theorem tr_val (x : Eˣ) :
    tr i (value i x) = includeBase (.ofMul (Units.map (Algebra.norm F) x)) := by
  have := (restrict i).toMonoidHom.range.quotient_finite_of_isOpen
    (restrict_isOpenEmbedding i).isOpen_range
  let := Fintype.ofFinite (GalAbs F ⧸ (restrict i).toMonoidHom.range)
  have hu (v : small i) :
      tr i (CRep.coindUnit _ _ (small i) v) = (v : unitsRep F) :=
    congrArg (fun f ↦ f v) (CRep.coindUnit_trace _ _ _)
  rw [← CRep.coind_decompose _ _ (.standard _) (value i x), map_sum]
  simp only [inv_inv,(tr i).comm,hu]
  apply (Additive.toMul (α := (AlgebraicClosure F)ˣ)).injective
  apply Units.ext
  erw [toMul_sum,Units.coe_prod]

  change _ = algebraMap F (AlgebraicClosure F) (Algebra.norm F (x:E))
  rw [Algebra.norm_eq_prod_embeddings]
  apply Fintype.prod_equiv (cosetEquiv i)
  intro j
  have e := cosetEquiv_mk i j.out
  rw [QuotientGroup.out_eq'] at e
  rw [e]
  rfl

variable (χ : Char F)

private def cyc (x : Eˣ) : (big i).cochains.X 2 :=
  (⟨fun g ↦ carry (χ.val (g 0)) (χ.val (g 1)) • value i x,
    Char.continuous_eventual fun g ↦ by
      filter_upwards [(continuous_apply (0 : Fin 2)).continuousAt.eventually (χ.eventual (g 0)),
        (continuous_apply (1 : Fin 2)).continuousAt.eventually (χ.eventual (g 1))]
        with h h0 h1
      rw [h0,h1]⟩ : (big i).Cochain 2)

private theorem cyc_d (x : Eˣ) :
    (big i).cochains.d 2 (2+1) (cyc i χ x) = 0 := by
  rw [show (big i).cochains.d 2 (2+1) = ModuleCat.ofHom ((big i).d 2)
      from (big i).cochains_d 2]
  refine ContinuousMap.ext fun g => (CRep.d_apply _ g).trans ?_
  have eq : (fun y => (big i).ρ (y 0)⁻¹ ((cyc i χ x : (big i).Cochain 2) (CRep.steps y))) =
      fun y => carry (χ.val (CRep.steps y 0)) (χ.val (CRep.steps y 1)) • value i x := by
    funext y
    change (big i).ρ _ (carry _ _ • value i x) = _
    rw [map_zsmul]; rfl
  rw [eq, Simplex.δ, Fin.sum_univ_four]
  generalize CRep.walk 1 g = y
  let d (i j : Fin 4) := χ.val (y i * (y j)⁻¹)
  let u := value i x
  change (1 : ℤ) • carry (d 1 2) (d 2 3) • u + (-1 : ℤ) • carry (d 0 2) (d 2 3) • u +
    (1 : ℤ) • carry (d 0 1) (d 1 3) • u + (-1 : ℤ) • carry (d 0 1) (d 1 2) • u = 0
  have hd (i j k : Fin 4) : d i j + d j k = d i k := by
    unfold d
    rw [← χ.val_mul, mul_assoc, inv_mul_cancel_left]
  rw [one_smul, neg_one_zsmul, one_smul, neg_one_zsmul, ← sub_zsmul,
    ← add_zsmul, ← hd 0 1 2, ← hd 1 2 3, carry_cocycle, add_neg_cancel]


/-- Projection formula for the symbol pairing over local fields. -/
public theorem inv_symbol_norm (x : Eˣ) :
    bhn.inv E ((χ.restrict i).symbol x) =
    bhn.inv F (χ.symbol (Units.map (Algebra.norm F) x)) := by
  let z := (big i).cochains.cls 2 _ (cyc_d i χ x)
  have htr : (tr i).H 2 z = χ.symbol (Units.map (Algebra.norm F) x) := by
    rw [Char.symbol, CochainComplex.homologyMap_cls]
    refine CochainComplex.cls_congr _ _ (ContinuousMap.ext fun g => ?_)
    change tr i (carry _ _ • value i x) = χ.cycle _ g
    rw [map_zsmul,tr_val,Char.cycle_apply]
    rfl
  have hsh : CRep.mapH (restrict i) (shrink i) 2 z = (χ.restrict i).symbol x := by
    rw [Char.symbol, CochainComplex.homologyMap_cls]
    refine CochainComplex.cls_congr _ _ (ContinuousMap.ext fun g => ?_)
    change shrink i (carry _ _ • value i x) = (χ.restrict i).cycle _ g
    rw [map_zsmul,shrink_val,Char.cycle_apply]
    rfl

  rw [← hsh, ← htr, shrink, CRep.mapH_post, ← CRep.shapiroH_hom,
    ConcreteCategory.comp_apply, tr, ← CRep.shapiroH_cores, ConcreteCategory.comp_apply,
    inv_cores]

end Norm

section Rat
open Filter

variable (p : ℕ) [Fact p.Prime] {n : ℕ}
  (ψ : (ZMod (p^n))ˣ →* Multiplicative QModZ)

private def char (K : Type) [Field K] [CharZero K] : Char K where
  hom := ψ.comp (cycMod K (p^n))
  open_ker := Subgroup.isOpen_of_mem_nhds (g := 1) _ <|
    mem_of_superset ((cycMod_open_ker K (p^n)).mem_nhds (map_one _))
      (fun _ (h : cycMod _ _ _ = 1) ↦ (congrArg ψ h).trans (map_one _))

private theorem char_restrict {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (char p ψ K).restrict i = char p ψ L :=
  Char.ext (fun _ ↦ congrArg (Multiplicative.toAdd ∘ ψ) (cycMod_galRestrict ..))


private abbrev inc (u : ℤ_[p]ˣ) : ℚ_[p]ˣ :=
  Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom u

private abbrev red (n : ℕ) : ℤ_[p]ˣ →* (ZMod (p^n))ˣ :=
  Units.map (PadicInt.toZModPow n).toMonoidHom

private def defect : ℤ_[p]ˣ →* Multiplicative QModZ :=
  ((invariant ℚ_[p]).toMultiplicative.comp
    ((char p ψ ℚ_[p]).symbolHom.comp
      (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom))) * ψ.comp (red p n)

private theorem prime (u : ℤ_[p]ˣ) (r : ℕ) (hr : r.Prime) (hu : (u : ℤ_[p]) = r) :
    defect p ψ u = 1 := by
  classical
  let a := ratPlace ⟨p,Fact.out⟩
  let b := ratPlace ⟨r,hr⟩
  let va := Place.finite a
  let vb := Place.finite b
  let x : ℚˣ := Units.mk0 r (Nat.cast_ne_zero.mpr hr.ne_zero)
  let χ := char p ψ ℚ
  let y (v : Place ℚ) := invariant v.Completion (loc v (χ.symbol x))
  have hx v : (inclUnit v x : v.Completion) = r := map_natCast (algebraMap ℚ _) _
  have huu : (inc p u : ℚ_[p]) = r :=
    (congrArg (algebraMap ℤ_[p] ℚ_[p]) hu).trans (map_natCast _ _)
  have ne : va ≠ vb := by
    have nrm : ‖(r : ℚ_[p])‖ = 1 := huu ▸ PadicInt.isUnit_iff.mp u.isUnit
    exact fun h ↦ (Nat.coprime_primes (Fact.out : p.Prime) hr).mp
      (Padic.norm_natCast_eq_one_iff.mp nrm)
      (congrArg (fun v ↦ v.p.val) (Place.finite.inj h))
  have aside (v : FPlace ℚ) (h : Place.finite v ≠ va) :
      y (.finite v) =
        (LocalFld.ord v.Completion (inclUnit (.finite v) x)).toAdd • χ.val v.arithFrob ∧
      (cycMod ℚ (p^n) v.arithFrob).val = v.q := by
    have hv : ¬ v.p.val ∣ p^n := fun d ↦ h (congrArg Place.finite (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq v.p.prop (Fact.out : p.Prime)).mp (v.p.prop.dvd_of_dvd_pow d))))
    refine ⟨?_,cycMod_arithFrob v hv⟩
    unfold y
    rw [loc_symbol]
    exact frob_formula χ v (fun _ hg ↦
      (congrArg ψ (cycMod_inertia v hv hg)).trans (map_one _)) _

  have off (v) (ha : v ≠ va) (hb : v ≠ vb) : y v = 0 := by
    cases v with
    | finite v =>
      have h := Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes v.p.prop hr).mpr
        (fun e ↦ hb (congrArg Place.finite (Subtype.ext e))))
      rw [(aside v ha).1, (norm_iff v _ 0).mp ?_, zero_smul]
      rw [v.localDegree_rat,pow_one,neg_zero,zpow_zero]
      erw [hx]
      exact h
    | infinite v =>
      let : NontriviallyNormedField (Place.infinite v).Completion :=
        inferInstanceAs (NontriviallyNormedField ℝ)
      let z : v.Completionˣ :=
        (Units.mk0 (Real.sqrt r) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr.pos)).ne')
      have eq : inclUnit (.infinite v) x = z^2 :=
        Units.ext ((hx _).trans (Real.sq_sqrt (Nat.cast_nonneg _)).symm)
      unfold y
      rw [loc_symbol,eq,Char.symbol_pow,map_nsmul]
      exact (_root_.ite_eq_left v.localDegree_rat).mp (((invariant_arch v).2 _).mp ⟨_,rfl⟩)
  have ya : y va = invariant ℚ_[p] ((char p ψ ℚ_[p]).symbol (inc p u)) := by
    let : NontriviallyNormedField va.Completion :=
      inferInstanceAs (NontriviallyNormedField ℚ_[p])
    let : CharZero va.Completion := inferInstanceAs (CharZero ℚ_[p])
    have hx' : inclUnit va x = inc p u := Units.ext ((hx _).trans huu.symm)
    unfold y χ
    rw [loc_symbol,hx',Char.atPlace,char_restrict]
    rfl
  have yb : y vb = (ψ (red p n u)).toAdd := by
    change y (.finite b) = _
    rw [(aside b ne.symm).1, (norm_iff b _ 1).mp ?_, one_smul]
    · exact congrArg (Multiplicative.toAdd ∘ ψ) (Units.ext
        ((aside b ne.symm).2.trans
          ((congrArg (PadicInt.toZModPow n) hu).trans (map_natCast _ _)).symm))
    · rw [b.localDegree_rat,pow_one,zpow_neg,zpow_one]
      erw [hx]
      have : Fact r.Prime := ⟨hr⟩
      exact Padic.norm_p
  have sum : ∑ᶠ v, y v = 0 :=
    (exact_global _ (loc_finite _)).mp ⟨_,fun _ ↦ rfl⟩
  have sup : support y ⊆ (↑({va,vb} : Finset (Place ℚ))) := by
    intro v hv
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr fun ha ↦ by_contra fun hb ↦ hv (off v ha hb)
  rw [finsum_eq_sum_of_support_subset y sup,Finset.sum_pair ne,ya,yb] at sum
  exact sum

private theorem nat (u : ℤ_[p]ˣ) (r : ℕ) (hu : (u : ℤ_[p]) = r) :
    defect p ψ u = 1 := by
  induction r using Nat.recOnMul generalizing u with
  | zero => exact (u.ne_zero (hu.trans (Nat.cast_zero))).elim
  | one =>
    rw [show u = 1 from Units.ext (hu.trans Nat.cast_one),map_one]
  | prime r hr => exact prime p ψ u r hr hu
  | mul a b ha hb =>
    rw [Nat.cast_mul] at hu
    obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := (Commute.all (a : ℤ_[p]) b).isUnit_mul_iff.mp (hu ▸ u.isUnit)
    rw [show u = s * t from Units.ext (hu.trans (congrArg₂ _ hs.symm ht.symm)),
      map_mul,ha s hs,hb t ht,mul_one]


private theorem defect_one (u : ℤ_[p]ˣ) : defect p ψ u = 1 := by
  let d := Nat.card (ZMod (p^n))ˣ
  have hd : d ≠ 0 := Nat.card_pos.ne'
  let a : ℚ_[p] := inc p u
  have hm : map (fun z ↦ a * z ^ d) (𝓝 1) = 𝓝 a := by
    simpa using ((hasStrictDerivAt_pow d (1 : ℚ_[p])).const_mul a).map_nhds_eq
      (mul_ne_zero (inc p u).ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hd)
        (pow_ne_zero _ one_ne_zero)))
  have mv : (fun z ↦ a * z ^ d) '' Metric.sphere 0 1 ∈ 𝓝 a := by
    rw [← hm]
    exact image_mem_map ((IsUltrametricDist.isOpen_sphere _ one_ne_zero).mem_nhds (by simp))
  have cv : Tendsto ((↑) : ℤ_[p] → ℚ_[p]) (𝓝 u.val) (𝓝 a) :=
    continuous_subtype_val.tendsto u.val
  obtain ⟨_,⟨z,hz,e⟩,m,rfl⟩ := mem_closure_iff_nhds.mp (PadicInt.denseRange_natCast u.val)
    _ (cv mv)

  have hz' : ‖z‖ = 1 := by simpa using hz
  let z' : ℤ_[p] := ⟨z,hz'.le⟩
  obtain ⟨t,ht⟩ : IsUnit z' := PadicInt.isUnit_iff.mpr hz'
  have h := nat p ψ (u*t^d) m (by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,ht]
    exact Subtype.ext e)
  have pow : (defect p ψ t)^d = 1 := by
    let χ := char p ψ ℚ_[p]
    obtain ⟨g,hg⟩ := (localInv_symbol_range χ _).mp
      ⟨inc p t,rfl⟩
    change ((Multiplicative.ofAdd (invariant ℚ_[p] (χ.symbol (inc p t)))) *
      ψ (red p n t)) ^ d = 1
    erw [invariant_local, ← hg]
    change (ψ (cycMod ℚ_[p] (p^n) g) * _) ^ d = _
    rw [← map_mul,← map_pow,pow_card_eq_one',map_one]
  rwa [map_mul,map_pow,pow,mul_one] at h


end Rat

public theorem cyc_formula
    {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [LocalFld F]
    [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] {n : ℕ} (χ : Char F)
    (ψ : (ZMod (p^n))ˣ →* Multiplicative QModZ) (h : ∀ g, χ.hom g = ψ (cycMod F (p^n) g))
    (x : Fˣ) (u : ℤ_[p]ˣ) (hx : Algebra.norm ℚ_[p] (x:F) = (u : ℤ_[p])) :
    bhn.inv F (χ.symbol x) = -(ψ (Units.map (PadicInt.toZModPow n).toMonoidHom u)).toAdd := by
  let i := GalAbs.lift ℚ_[p] F
  rw [show χ = char p ψ F from Char.ext fun _ ↦ congrArg _ (h _),
    ← char_restrict p ψ i, inv_symbol_norm,
    show Units.map (Algebra.norm ℚ_[p]) x = inc p u from Units.ext hx,bhn_eq]
  exact eq_neg_of_add_eq_zero_left (defect_one p ψ u)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br
