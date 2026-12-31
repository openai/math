module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.ArithmeticGeometry.Langlands.Geo.Verify.Inputs
public import OAI.NumberTheory.Langlands.DimensionCriterion
public import OAI.NumberTheory.Langlands.LiftAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.FRep.FRepFactors
import OAI.NumberTheory.Langlands.FRep.GeoFactors
import OAI.NumberTheory.Langlands.FRep.Exterior
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.DeRhamPeriodDimensions
import OAI.NumberTheory.Langlands.PeriodCoeff
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-!
# Dictionary endpoints for `Geometric` and `ht`

`Geo.Verify.Closure` provides the
specialization at the actual period rings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.Geo.Verify

open Module

variable {p : ℕ} [Fact p.Prime] [PeriodRings]

/-- A multiset correctly lists the filtration jumps with multiplicity at this embedding.
Convention: negate filtration degree. Finite support of jumps follows at
once (a jump forces multiset membership), even if the multiset was defined by `finsum`. -/
structure Jumps {E G : Type} [Field E] [Algebra ℚ_[p] E] [Group G] (X : FRep E G)
    (i : G →* Gp p) (τ : fixedBase i →ₐ[ℚ_[p]] E) (w : Multiset ℤ) : Prop where
  finite : FiniteDimensional E (X.DdR i)
  filtration : Antitone (X.DdRFil i)
  size : w.card = X.dim
  dim (n : ℤ) : X.dimDdRFil i τ n = (w.filter (· ≤ -n)).card

lemma Jumps.count {E G : Type} [Field E] [Algebra ℚ_[p] E] [Group G] {X : FRep E G}
    {i : G →* Gp p} {τ : fixedBase i →ₐ[ℚ_[p]] E} {w : Multiset ℤ} (h : Jumps X i τ w) (n : ℤ) :
    w.count n + X.dimDdRFil i τ (-n + 1) = X.dimDdRFil i τ (-n) := by
  rw [h.dim, h.dim]
  clear h
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    simp only [Multiset.count_cons, Multiset.filter_cons, Multiset.card_add]
    split_ifs <;> simp only [Multiset.card_singleton, Multiset.card_zero] <;> omega

/-- Local dictionary. -/
structure Local {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (X : FRep (QpBar p) (AbsGal K)) : Prop where
  same (Y) : X.Iso Y →
    ((X.LocalGeometric ↔ Y.LocalGeometric) ∧ X.localHT = Y.localHT)
  test (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base) :
    X.LocalGeometric ↔ X.IsContinuous ∧ X.DRAdmissible c.galMap.toMonoidHom
  jumps (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base) (τ : PEmbedding p K) :
    X.LocalGeometric →
      Jumps X c.galMap.toMonoidHom (c.labelEquiv hc τ) (X.localHT τ)

omit [PeriodRings] in
lemma openGal {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base) :
    IsOpen (Set.range c.galMap.toMonoidHom) :=
  (c.isOpenEmbedding_galMap (c.finite_of_padic hc)).isOpen_range

variable [PeriodRingFacts]

/-- Same, using the finite coefficient field (not assumed to contain the extension
for computing the de Rham test). -/
structure Model {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (X : FRep (QpBar p) (AbsGal K)) (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base)
    {E : IntermediateField ℚ_[p] (QpBar p)} [FiniteDimensional ℚ_[p] E]
    (Y : FRep E (AbsGal K)) : Prop where
  finite : FiniteDimensional (fixedBase c.galMap.toMonoidHom) (Y.invariantDR (openGal c hc))
  test : X.LocalGeometric ↔ X.IsContinuous ∧
    finrank (fixedBase c.galMap.toMonoidHom) (Y.invariantDR (openGal c hc)) =
      finrank ℚ_[p] (Y.restrictScalars ℚ_[p])
  jumps (τ : PEmbedding p K) (t : fixedBase c.galMap.toMonoidHom →ₐ[ℚ_[p]] E)
      (ht : E.val.comp t = c.labelEquiv hc τ) :
    X.LocalGeometric → Jumps Y c.galMap.toMonoidHom t (X.localHT τ)

/-- Global: use local dictionary. By `same` and `loc`, independent of choice
of extension of the localization map to algebraic closures. -/
structure Global {F : Type} [Field F] [NumberField F]
    (X : FRep (QpBar p) (AbsGal F)) : Prop where
  test : X.Geometric ↔ X.IsContinuous ∧ X.FinitelyRamified ∧
    ∀ v : FinPlace F, v.p.val = p → (X.loc v).LocalGeometric
  ht (v : FinPlace F) (τ : PEmbedding p v.Comp) :
    X.ht (τ.val.comp (algebraMap _ _)) = (X.loc v).localHT τ
  size (σ) : X.Geometric → (X.ht σ).card = X.dim
  weight : 0 < X.dim →
    0 < ((finrank ℚ F : ℚ) * X.dim) ∧
      X.arithWeight * ((finrank ℚ F : ℚ) * X.dim) = 2 * ∑ σ, ((X.ht σ).sum : ℚ)
  model (v : FinPlace F) {E : IntermediateField ℚ_[p] (QpBar p)}
      (Y : FRep E (AbsGal F)) :
    (Y.baseChange (QpBar p)).Iso X → ((Y.loc v).baseChange (QpBar p)).Iso (X.loc v)

variable (p)

structure Dictionary : Prop where
  localDict {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (X : FRep (QpBar p) (AbsGal K)) : Local X
  model {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (X : FRep (QpBar p) (AbsGal K)) (c : ClosureHom ℚ_[p] K) (hc : Isometry c.base)
      {E : IntermediateField ℚ_[p] (QpBar p)} [FiniteDimensional ℚ_[p] E]
      (Y : FRep E (AbsGal K)) :
    (Y.baseChange (QpBar p)).Iso X → Model X c hc Y
  globalDict {F : Type} [Field F] [NumberField F] (X : FRep (QpBar p) (AbsGal F)) : Global X
  convention (F : Type) [Field F] [NumberField F] :
    (FRep.tateLine F p 1).Geometric ∧ ∀ τ, (FRep.tateLine F p 1).ht τ = {1}

end OAI.ArithmeticGeometry.Langlands.Geo.Verify

namespace OAI.ArithmeticGeometry.Langlands.Geo.Verify

/-! ## Conditional proof -/

open Module FRep

variable {p : ℕ} [Fact p.Prime] [PeriodRings]

private lemma globalDict [GeoAPI] {F : Type} [Field F] [NumberField F]
    (X : FRep (QpBar p) (AbsGal F)) : Global X where
  test := by
    refine ⟨fun h => ⟨h.isContinuous, h.finitelyRamified, fun v _ => h.loc v⟩,
      fun ⟨con, unram, loc⟩ => ⟨con, unram, fun v => ?_⟩⟩
    by_cases hp : v.p.val = p
    · exact loc v hp
    · exact (localGeometric_iff_of_ne (by rwa [v.resChar_comp])).mpr (con.loc v)
  ht := X.ht_local
  size σ h := h.ht_card σ
  weight h := by
    have hf : 0 < finrank ℚ F := finrank_pos
    have hf' : 0 < (finrank ℚ F : ℚ) := by exact_mod_cast hf
    have hx : 0 < (X.dim : ℚ) := by exact_mod_cast h
    have pos := mul_pos hf' hx
    exact ⟨pos, div_mul_cancel₀ _ pos.ne'⟩
  model v _ _ e := e.loc v

variable [PeriodRingFacts]

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [GeoAPI] [GeoLiftAPI]

private lemma localDict (X : FRep (QpBar p) (AbsGal K)) : Local X where
  same _ e := ⟨e.localGeometric_iff, e.localHT⟩
  test := localGeometric_iff
  jumps c hc τ h := by
    have hd := ((localGeometric_iff c hc).mp h).2
    have o := openGal c hc
    refine ⟨hd.finiteDdR o, fun _ _ hl _ hv => ⟨hv.1, PT.fil_anti hl hv.2⟩, h.localHT_card τ, ?_⟩
    rw [h.localHT_eq c hc τ]
    exact hd.dimDdRFil_eq o _

theorem proof : Dictionary p where
  localDict := localDict
  model X c hc _ _ Y e := {
    finite := (Y.invariantDR_finite _).1
    test := by rw [localGeometric_iff c hc, ← e.dRAdmissible_iff,
      dRAdmissible_baseChange_iff, ← dRAdmissible_iff_finrank]
    jumps τ t ht h := by
      have h' := e.localGeometric_iff.mpr h
      have hd := (dRAdmissible_baseChange_iff ..).mp ((localGeometric_iff c hc).mp h').2
      rw [← e.localHT]
      have j := (localDict _).jumps c hc τ h'
      refine ⟨hd.finiteDdR (openGal c hc),
        fun _ _ hl _ hv => ⟨hv.1, PT.fil_anti hl hv.2⟩,
        j.size.trans (dim_baseChange ..), fun n => ?_⟩
      rw [← j.dim, ← ht]
      exact (Y.dimDdRFil_baseChange _ _ _ _).symm
  }
  globalDict := globalDict
  convention _ := ⟨geometric_tateLine _, ht_tateLine _⟩

end OAI.ArithmeticGeometry.Langlands.Geo.Verify

namespace OAI.ArithmeticGeometry.Langlands.Geo.Verify

/-! ## Supplementary verification endpoints -/

open scoped TensorProduct
open Module

variable {p : ℕ} [Fact p.Prime] [PeriodRings]

omit [PeriodRings] in
private lemma extraction {R M : Type} [Field R] [AddCommGroup M] [Module R M]
    (s : Set M) : Submodule.span R s = ⊤ ↔ ∃ ι : Type, ∃ b : Basis ι R M, ∀ i, b i ∈ s := by
  constructor
  · intro h
    obtain ⟨t, sub, e, lin⟩ := exists_linearIndependent R s
    refine ⟨_, Basis.mk lin (by simp [e,h]), fun i => ?_⟩
    simpa using sub i.property
  · rintro ⟨_, b, hb⟩
    exact top_unique (b.span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.mpr hb)))

lemma Model.basis [PeriodRingFacts]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)} {c : ClosureHom ℚ_[p] K} {hc : Isometry c.base}
    {E : IntermediateField ℚ_[p] (QpBar p)} [FiniteDimensional ℚ_[p] E]
    {Y : FRep E (AbsGal K)} (h : Model X c hc Y) :
    X.LocalGeometric ↔ X.IsContinuous ∧
      ∃ ι : Type, ∃ b : Basis ι (BdR p) (BdR p ⊗[ℚ_[p]] Y.restrictScalars ℚ_[p]),
        ∀ i, b i ∈ Y.invariantDR (openGal c hc) := by
  rw [h.test]
  exact and_congr Iff.rfl
    (((FRep.regularDR (openGal c hc)).invariant_info _).2.2.symm.trans (extraction _))

open FRep

structure Stable {K : Type} [Field K] (P : FRep (QpBar p) (AbsGal K) → Prop) : Prop where
  one : P 1
  artin (X) : X.OpenKer → P X
  subquotient (X Y) : X.IsSubquotient Y → P Y → P X
  ss (X) : P X → P X.ss
  prod (X Y) : P X → P Y → P (X.prod Y)
  pi {ι : Type} [Finite ι] (X : ι → _) : (∀ i, P (X i)) → P (pi X)
  tensor (X Y) : P X → P Y → P (X.tensor Y)
  dual (X) : P X → P X.dual
  linHom (X Y) : P X → P Y → P (X.linHom Y)
  exterior (X) (n : ℕ) : P X → P (X.exterior n)
  det (X) : P X → P (line X.det)
  map (X) (σ : Gp p) : P X → P (X.map σ.toRingHom)
  tateLine (n : ℤ) : P (tateLine K p n)
  tate (X) (n : ℤ) : P X → P (X.tate n)

variable (p)

/-- Some geometricity side conditions, e.g. for conclusions
that refer to `ht` of a constituent without repeating that
the constituent is geometric. -/
structure Preservation : Prop where
  number (F : Type) [Field F] [NumberField F] :
    Stable (Geometric (F := F) (p := p))
  nonarch (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    Stable (LocalGeometric (K := K) (p := p))
  number_res {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      (X : FRep (QpBar p) (AbsGal F)) (f : ClosureHom F E) :
    (X.galRes f).Geometric ↔ X.Geometric
  local_res {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
      (X : FRep (QpBar p) (AbsGal K)) (f : ClosureHom K L) (hf : Isometry f.base) :
    (X.galRes f).LocalGeometric ↔ X.LocalGeometric
  localize {F K : Type} [Field F] [NumberField F]
      [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (X : FRep (QpBar p) (AbsGal F)) (f : ClosureHom F K) :
    X.Geometric → (X.galRes f).LocalGeometric

theorem preservation_proof [GeoAPI] : Preservation p where
  number _ := {
    one := geometric_one
    artin _ h := h.geometric
    subquotient _ _ sub h := h.of_subquotient sub
    ss _ h := h.ss
    prod _ _ h k := h.prod k
    pi _ h := geometric_pi_iff.mpr h
    tensor _ _ h k := h.tensor k
    dual _ h := h.dual
    linHom _ _ h k := h.linHom k
    exterior _ _ h := h.exterior _
    det _ h := h.det
    map _ _ h := h.map _
    tateLine _ := geometric_tateLine _
    tate _ _ h := h.tate _
  }
  nonarch _ := {
    one := localGeometric_one
    artin _ h := h.localGeometric
    subquotient _ _ sub h := h.of_subquotient sub
    ss _ h := h.ss
    prod _ _ h k := h.prod k
    pi _ h := localGeometric_pi_iff.mpr h
    tensor _ _ h k := h.tensor k
    dual _ h := h.dual
    linHom _ _ h k := h.linHom k
    exterior _ _ h := h.exterior _
    det _ h := h.det
    map _ _ h := h.map _
    tateLine _ := localGeometric_tateLine _
    tate _ _ h := h.tate _
  }
  number_res _ _ := geometric_galRes_iff _
  local_res _ _ h := localGeometric_galRes_iff _ h
  localize _ _ h := h.localGalRes _

end OAI.ArithmeticGeometry.Langlands.Geo.Verify
