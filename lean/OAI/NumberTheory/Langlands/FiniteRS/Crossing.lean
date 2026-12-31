module

public import OAI.NumberTheory.Langlands.BZ.WhTheory
public import OAI.NumberTheory.Langlands.FiniteRS.CrossMap
public import OAI.NumberTheory.Langlands.BZ.Classification
import OAI.NumberTheory.Langlands.BZ.IrredTwist
import OAI.NumberTheory.Langlands.BZ.Irr.WhGeneric
import OAI.NumberTheory.Langlands.FiniteRS.CrossConverges
import OAI.NumberTheory.Langlands.FiniteRS.Tiny
import OAI.NumberTheory.Langlands.FiniteRS.CrossRange

/-! # Local coefficient of a crossing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open RepresentationTheory.Langlands
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b n : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {σ : SmRep (MGL b K)}

/-! ## Detect Hom on Whittaker lines -/
section
/-- A basis of the Whittaker functional line. -/
structure IsBasis (L : wh ψ π) : Prop where
  char : ψ ≠ 1
  ne : L ≠ 0
  rank : Module.finrank ℂ (wh ψ π) = 1

variable {L : BZ.wh ψ π} {S : BZ.wh ψ σ}

omit [LocalFld K] [IsUltrametricDist K] in
lemma IsBasis.prop (h : IsBasis L) (M : BZ.wh ψ π) : ∃ c : ℂ, c • L = M :=
  (finrank_eq_one_iff_of_nonzero' L h.ne).mp h.rank M

lemma Generic.basis [Analysis] (g : Generic ψ π) : ∃ L : BZ.wh ψ π, IsBasis L := by
  obtain ⟨L,hL⟩ := g.exists_wh
  refine ⟨L,g.char,hL,(finrank_eq_one_iff_of_nonzero' L hL).mpr fun M => ?_⟩
  obtain ⟨c,hc⟩ := GK.Theory.wh_unique g.irred g.adm g.char
    L.property (fun e => hL (Subtype.ext e)) M.property
  exact ⟨c,Subtype.ext hc.symm⟩

variable [WhTheory K] {τ : SmRep (MGL a K)} {T : wh ψ τ}

lemma IsBasis.detect (hl : IsBasis L) (ht : IsBasis T) (i : π.Irred)
    {f : π.Hom τ} (hf : f ≠ 0) :
    whPull ψ f T ≠ 0 := by
  obtain ⟨M,hM⟩ := whPull_surjective ψ f (i.injective hf) L
  obtain ⟨_,rfl⟩ := ht.prop M
  intro e
  rw [map_smul, e, smul_zero] at hM
  exact hl.ne hM.symm


/-- Dimension one bound for Hom, hence comparison by any common nonzero value. -/
lemma IsBasis.hom_ext (hl : IsBasis L) (ht : IsBasis T) (i : π.Irred)
    (f g : π.Hom τ) (v : π) (ℓ : τ →ₗ[ℂ] ℂ) (h : ℓ (f v) = ℓ (g v))
    (hn : ℓ (f v) ≠ 0) : f = g := by
  have hf : f ≠ 0 := by rintro rfl; exact hn (map_zero ℓ)
  have hb : IsBasis (whPull ψ f T) := ⟨hl.char,hl.detect ht i hf,hl.rank⟩
  obtain ⟨c,hc⟩ := hb.prop (whPull ψ g T)
  have e : c • f = g := by
    by_contra hfg
    apply hl.detect ht i (sub_ne_zero.mpr hfg)
    ext w
    change T.val (c • f w - g w) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr (show (c • whPull ψ f T).val w = _ by rw [hc]; rfl)
  subst g
  change _ = ℓ (c • f v) at h
  rw [map_smul, smul_eq_mul] at h
  rw [show c = 1 from mul_right_cancel₀ hn (by rw [one_mul, ← h]), one_smul]


variable [WhInduction K] [MeasurableSpace K] [BorelSpace K]

abbrev lam (h : a+b=n) (L : wh ψ π) (S : wh ψ σ) :=
  inducedWh ψ.haar h L S

lemma IsBasis.lam_basis (hl : IsBasis L) (hs : IsBasis S) (h : a+b=n) :
    IsBasis (lam h L S) := by
  refine ⟨hl.char,inducedWh_ne_zero hl.char ψ.haar h hl.ne hs.ne,?_⟩
  have : FiniteDimensional ℂ (wh ψ π) := .of_finrank_pos (by rw [hl.rank]; decide)
  have : FiniteDimensional ℂ (wh ψ σ) := .of_finrank_pos (by rw [hs.rank]; decide)
  unfold lowerProdAt
  rw [(wh_prodAt (rev h) hl.char σ π).some.finrank_eq, Module.finrank_tensorProduct,
    hl.rank, hs.rank, mul_one]

omit [WhTheory K] in
lemma lam_smul (hψ : ψ ≠ 1) (h : a+b=n) (L : wh ψ π) (S : wh ψ σ) (x y : ℂ) :
    lam h (x • L) (y • S) = (x * y) • lam h L S := by
  refine wh_ext_onOpen hψ fun v hv => ?_
  change _ = x * y * (lam h L S).val v
  rw [inducedWh_onOpen hψ _ h _ _ hv, inducedWh_onOpen hψ _ h _ _ hv, ← integral_const_mul]
  congr 1
  ext X
  unfold inducedWhIntegrand
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, tensorEval_smul]
  ring


end

/-! ## Local coefficient -/

variable [MeasurableSpace K] [BorelSpace K]

def Rescales (h : a+b=n) (ψ : AddCharacter K) (M : Operator h π σ) (c : ℂ) : Prop :=
  ∀ L : wh ψ π, ∀ S : wh ψ σ, whPull ψ M (lam (rev h) S L) = c • lam h L S

/-- Pointwise hypotheses for characterizing the coefficient in a region of parameters. -/
structure Crossing (h : a+b=n) (ψ : AddCharacter K)
    (π : SmRep (MGL a K)) (σ : SmRep (MGL b K)) (c : ℂ) : Prop where
  left : Generic ψ π
  right : Generic ψ σ
  source : (lowerProdAt h π σ).Irred
  ne : c ≠ 0
  conv : Converges h ψ π σ
  crosses : ∃ M : Operator h π σ, IsCrossMap h ψ M ∧ Rescales h ψ M c

class CrossingInput : Prop extends Analysis where
  classification : AllClassification
  wh : AllWhTheory
  wind : AllWhInduction
  assoc : AllLowerAssociation

attribute [scoped instance low] CrossingInput.classification CrossingInput.wh
  CrossingInput.wind CrossingInput.assoc

variable (h : a+b=n)


structure Bump {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (φ : X → ℂ) : Prop where
  lc : IsLocallyConstant φ
  compact : HasCompactSupport φ
  integral : ∫ x, φ x ∂μ = 1

lemma bump {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {x : X} {P : X → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ φ, Bump μ φ ∧ ∀ y, φ y ≠ 0 → P y := by
  obtain ⟨s,hc,ho,hx,hs⟩ := compact_open h
  have hr : 0 < μ.real s :=
    ENNReal.toReal_pos (ho.measure_pos μ ⟨x,hx⟩).ne' hc.measure_lt_top.ne
  let c := (μ.real s : ℂ)⁻¹
  refine ⟨s.indicator (fun _ => c), ⟨?_,?_,?_⟩, ?_⟩
  · exact (LocallyConstant.indicator (.const X c) (show IsClopen s from ⟨hc.isClosed,ho⟩)).2
  · exact HasCompactSupport.of_support_subset_isCompact hc Set.support_indicator_subset
  · rw [integral_indicator ho.measurableSet, setIntegral_const, Complex.real_smul]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
  · intro y hy
    exact hs y (by_contra fun e => hy (Set.indicator_of_notMem e _))


lemma rect_bump (ψ : AddCharacter K) (a b : ℕ) :
    ∃ φ : Matrix (Fin a) (Fin b) K → ℂ, Bump (rect ψ) φ := by
  obtain ⟨φ,hφ,_⟩ := bump (rect ψ) (x := (0 : Matrix (Fin a) (Fin b) K)) (eventually_true _)
  exact ⟨φ,hφ⟩

lemma bump_section [WhInduction K] {φ : Matrix (Fin a) (Fin b) K → ℂ}
    (hφ : Bump (rect ψ) φ) (v : π.V ⊗[ℂ] σ.V) :
    ∃ f : lowerProdAt h π σ, OnOpen h f ∧
      ∀ Y, lowerEval h π σ (rad₂ a b h Y) f = φ Y • v :=
  open_section h π σ ((fun z => z • v) ∘ φ) (hφ.lc.comp _)
    (hφ.compact.comp_left (zero_smul _ _))

lemma IsCrossMap.ne [CrossingInput] (hp : Generic ψ π) (hs : Generic ψ σ)
    {M : Operator h π σ} (hm : IsCrossMap h ψ M) : M ≠ 0 := by
  obtain ⟨L,x,hx⟩ := hp.wh_nonzero
  obtain ⟨S,y,hy⟩ := hs.wh_nonzero
  obtain ⟨φ,hφ⟩ := rect_bump ψ a b
  obtain ⟨f,_,hf⟩ := bump_section h hφ (x ⊗ₜ[ℂ] y)
  have e := congrArg (tensorEval S.val L.val) (hm.lower_test hp hs f φ hφ.integral _ hf)
  rw [tensorEval_comm, tensorEval_tmul] at e
  rintro rfl
  exact mul_ne_zero hx hy (by simpa using e.symm)


lemma crossing [CrossingInput] (hp : Generic ψ π) (hs : Generic ψ σ)
    (hi : (lowerProdAt h π σ).Irred) (hc : Converges h ψ π σ) :
    ∃ c : ℂ, Crossing h ψ π σ c := by
  obtain ⟨M,hm⟩ := crossMap_exists h hp hs hc
  obtain ⟨L,hl⟩ := hp.basis
  obtain ⟨S,ht⟩ := hs.basis
  obtain ⟨c,e⟩ := (hl.lam_basis ht h).prop (whPull ψ M (lam (rev h) S L))
  refine ⟨c,hp,hs,hi,?_,hc,M,hm,?_⟩
  · rintro rfl
    exact (hl.lam_basis ht h).detect (ht.lam_basis hl _) hi (hm.ne h hp hs)
      (e.symm.trans (zero_smul _ _))
  · intro L' S'
    obtain ⟨x,rfl⟩ := hl.prop L'
    obtain ⟨y,rfl⟩ := ht.prop S'
    rw [lam_smul hp.char, map_smul, ← e, lam_smul hp.char, smul_comm c, mul_comm x y]

omit [MeasurableSpace K] [BorelSpace K] in
lemma Generic.twist (hp : Generic ψ π) (χ : LocalChar K) :
    Generic ψ (π.detTwist χ) :=
  ⟨hp.char,hp.irred.detTwist _,by rw [wh_detTwist]; exact hp.wh⟩


omit [MeasurableSpace K] [BorelSpace K] in
private lemma ig (hp : Generic ψ π) : IrredGeneric π :=
  ⟨hp.irred,(Irr.generic_ofRep_iff hp.irred hp.char).mpr hp.wh⟩

/-- Existence on a left half-plane. -/
lemma eventually_crossing [CrossingInput] (hp : Generic ψ π) (hs : Generic ψ σ) :
    ∀ᶠ s in leftHalf, ∃ c : ℂ, Crossing h ψ (positive π s) (negative σ s) c := by
  have t : Tendsto (fun s => s.re + -1) leftHalf cofinite :=
    (tendsto_atBot_add_const_right _ _ tendsto_comap).mono_right atBot_le_cofinite
  filter_upwards [crossing_converges h hp hs,
    t.eventually (IrredGeneric.eventually_lower_normPow h (ig hp) (ig hs))] with s hc hi
  refine crossing h (hp.twist _) (hs.twist _) (hi _ _ ?_).1 hc
  simp
  ring

end OAI.NumberTheory.Langlands.FiniteRS
