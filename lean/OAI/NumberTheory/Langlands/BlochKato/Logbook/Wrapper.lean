module

public import OAI.NumberTheory.Langlands.BlochKato.Logbook.Statement
public import OAI.NumberTheory.Langlands.BlochKato.Headlines
public import OAI.NumberTheory.Langlands.BlochKato.ArtinOrder
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Foundation
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Reliable
import OAI.NumberTheory.Langlands.FRep.ModelComparison
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteModel
import OAI.NumberTheory.Langlands.BlochKato.ArithCheck.Transitions
import OAI.NumberTheory.Langlands.ClosureHom.Factor
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.ArithmeticGeometry.Langlands.Geo.Verify.Degree

/-!
# Assembling logbook

Wrapper proofs, given closure-level results.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Logbook

open ArithmeticGeometry.Langlands Langlands

open Langlands.FinPlace
open scoped _root_.NumberField TensorProduct

variable {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]
variable [PeriodRings] [LocalWDData]

open Langlands.WeightMonodromy.Charter

omit [PeriodRings] [LocalWDData] in
private theorem arithmetic : Arithmetic ℓ F where
  restriction i g x := i.bar_galMap g x
  places i _ w := ⟨mem_above _, mem_restrict w i⟩
  cyclotomic _ _ _ h := cyclo_spec _ _ _ h
  tate _ m := ⟨cycloPow _ _ m, rfl, fun _ => rfl⟩
  dagger _ := rfl
  galRes _ _ := rfl
  loc _ _ := rfl

private theorem dictionary (b : Beaker ℓ)
    (B : (library ℓ F).Basics) (S : ∀ v : FinPlace F, Sound b (vista ℓ v)) :
    Dictionary b F where
  local_data v := ⟨B.sites v, B.views v, S v⟩
  geometric X := (geometric X).symm
  wd X v h := ⟨B.local_good ((geometric X).mpr h) v, rfl⟩
  frob v := by
    obtain ⟨-, -, -, -, ⟨g, e, -, hg⟩, eq⟩ := places v
    exact ⟨g, e, hg ▸ eq⟩
  weight _ _ _ := Iff.rfl

private theorem selmer (scalar : ScalarBasics)
    (X : FRep (QpBar ℓ) (AbsGal F)) (h : X.Geometric) : Selmer X where
  loc c v := ⟨X.locZ1 v c, fun _ => rfl, rfl⟩
  selmer := X.mem_selmer
  ext := (scalar X h).1
  criterion T z := by
    obtain ⟨c, rfl⟩ := X.mkH1_surjective z
    rw [((scalar X h).2 T).2.1, (scalar X h).1]
  finite T := ((scalar X h).2 T).1
  h0 := X.homDim_one

omit [PeriodRings] [LocalWDData] in
open Langlands.WeilDegree in
private theorem roots {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    (D : WD (QpBar ℓ) W) : Roots D := by
  refine ⟨⟨D.kerInclusion.comp (D.ker.fixedIncl (inertia W)),
    D.kerInclusion_injective.comp Subtype.val_injective, fun x => ⟨?_, ?_⟩⟩,
    (frob W)⁻¹, by rw [deg_inv, deg_frob], rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.val.property, fun g h =>
      congrArg Subtype.val (y.property ⟨g, h⟩)⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨⟨x, h⟩, fun g => Subtype.ext (h' g.val g.property)⟩, rfl⟩

private theorem euler (scalar : ScalarBasics)
    (X : FRep (QpBar ℓ) (AbsGal F)) (h : X.Geometric) (ι : QpBar ℓ ≃+* ℂ)
    (T : Finset (FinPlace F)) : Euler X ι T where
  roots _ := roots _
  product := by
    obtain ⟨a, h⟩ := ((scalar X h).2 T).2.2 ι
    exact ⟨a, fun s hs => ⟨(h s hs).2.2, (h s hs).1, (h s hs).2.1⟩⟩
  meromorphic := MerUnits.nf _
  order := MerUnits.meromorphicOrderAt_eq _
  zero := rfl

open Langlands.FRep

private theorem artin (hv : Virtual) (hg : Genuine)
    (X : FRep (QpBar ℓ) (AbsGal F)) (geo : X.Geometric) (T : Finset (FinPlace F))
    (fd : (X.selmerTower ℓ T).Admissible) :
    Artin X T (X.selmerTower ℓ T) (incl X T) where
  smooth := X.smooth_selmerTower ℓ T
  levels i := by
    let e := X.selmerFixedEquiv ℓ T i
    refine ⟨Subtype.val_injective.comp e.injective, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨z, rfl⟩ g
      exact (e z).property ⟨_, g, rfl⟩
    · intro h
      have h' : x ∈ (X.selmerTower ℓ T).fixed i.range := by
        rintro ⟨_, g, rfl⟩
        exact h g
      obtain ⟨z, hz⟩ := e.surjective ⟨x, h'⟩
      exact ⟨z, congrArg Subtype.val hz⟩
  transport i j σ le c hc := by
    -- Factor through the σ-conjugate level n.
    let n := conjLevel i σ
    have tr (g) : i.galMap g = σ⁻¹ * n.galMap g * σ := by
      rw [mul_assoc, ← conjLevel_galMap, inv_mul_cancel_left]
    have hj : j.range ≤ n.range := by
      rintro _ ⟨h, rfl⟩
      obtain ⟨g, hg⟩ := le h
      exact ⟨g, mul_left_cancel (mul_right_cancel ((tr g).symm.trans hg))⟩
    obtain ⟨a, rfl⟩ := n.exists_factor n.finite j hj
    obtain ⟨b, cb, B⟩ := ArithCheck.conj ℓ X T i σ c hc
    have hb : (X.galRes n).mkH1 b ∈ (X.galRes n).selmer (above n.base T) := by
      rw [← B]
      exact Subtype.property _
    obtain ⟨d, bd, D⟩ := ArithCheck.up ℓ X T n a b hb
    have hd : (X.galRes (a.comp n)).mkH1 d ∈
        (X.galRes (a.comp n)).selmer (above (a.comp n).base T) := by
      rw [← D]
      exact Subtype.property _
    refine ⟨d, ?_, hd, Subtype.ext ?_⟩
    · intro h g he
      rw [a.comp_galMap_apply] at he
      have : g = a.galMap h :=
        (i.isOpenEmbedding_galMap i.finite).injective (he.trans (tr _).symm)
      rw [bd, cb, this]
    · change X.galAtGerm _ ((X.galRes _).mkH1 d) = _
      rw [← D, galAtGerm_up]
      change X.galAtGerm _ ((X.galRes _).mkH1 b) = _
      rw [← B, galAtGerm_conj]
      rfl
  formula i τ hτ ι := by
    change τ.OpenKer at hτ
    have openMap := (i.isOpenEmbedding_galMap i.finite).isOpenMap
    refine ⟨hτ.intertwining_finite (fd.along _ openMap),
      τ.ρ.intertwining_finite _, ?_, ?_⟩
    · have e := X.ρ.smoothPartHom _ openMap hτ.smooth
      rw [← e.finrank_eq]
      exact hv geo ι T i hτ
    · rintro rfl h
      exact hg geo h i hτ

private theorem orders (C : CentralOrder) (M : MixedOrder)
    (B : ArtinBasics) (A : ArtinOrder)
    (X : FRep (QpBar ℓ) (AbsGal F)) (geo : X.Geometric) : Orders X where
  central ι weight :=
    let h := C ι X geo weight
    ⟨h.2.2.2.2, h.2.2.1⟩
  mixed ι T := (M ι X geo T).2.2
  artin T := artin A.tower_virtual A.tower_genuine X geo T ((B geo).admissible T)
  dagger := (B geo).dual_tate 1
  restriction := (B geo).restriction
  twists i _ h := ((B geo).twist i h).2

/-! Transcribing BK kernel comparisons in terms of ordinary tensors. -/

omit [PeriodRings] [LocalWDData] in
public theorem test_of_PT {E G A : Type} [NontriviallyNormedField E] [Algebra ℚ_[ℓ] E]
    [Group G] [TopologicalSpace G] [CommRing A] [Algebra ℚ_[ℓ] A]
    {i : G →* Gp ℓ} {act : Gp ℓ → (A →ₐ[ℚ_[ℓ]] A)}
    {Y : FRep E G} {L : Submodule E Y.H1}
    (σ : Representation ℚ_[ℓ] G A) (ha : ∀ g a, σ g a = act (i g) a)
    (h : ∀ c : Y.Z1, Y.mkH1 c ∈ L ↔
      ∃ x, ∀ g, PT.tmul ℚ_[ℓ] E (c g) 1 = Y.diag σ g x - x) :
    Test i act Y L := by
  let := Module.compHom Y (algebraMap ℚ_[ℓ] E)
  have : IsScalarTower ℚ_[ℓ] E Y :=
    ⟨fun a b y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let e := PT.equivTensor ℚ_[ℓ] E Y A
  have tm y a : e.symm (y ⊗ₜ a) = PT.tmul ℚ_[ℓ] E y a := rfl
  refine ⟨fun g => (e.conj (Y.diag σ g)).restrictScalars ℚ_[ℓ], ?_, fun c => ?_⟩
  · intro g y a
    apply e.symm.injective
    rw [LinearMap.restrictScalars_apply, LinearEquiv.conj_apply_apply, e.symm_apply_apply,
      tm, tm, diag_tmul, ha]
  · rw [h, e.symm.surjective.exists]
    refine exists_congr fun x => forall_congr' fun g => Iff.symm ?_
    rw [← e.symm.injective.eq_iff, tm, map_sub,
      LinearMap.restrictScalars_apply, LinearEquiv.conj_apply_apply, e.symm_apply_apply]

/-- Input to assembly. -/
@[expose] public def Kernels {b : Beaker ℓ} (c : Crystal b) : Prop :=
  ∀ {E G : Type} [NontriviallyNormedField E] [NormedAlgebra ℚ_[ℓ] E]
    [Group G] [TopologicalSpace G]
    (Y : FRep E G) (i : G →* Gp ℓ), IsOpen (Set.range i) →
    Test i c.gal Y (Y.pCondition i .f) ∧ Test i b.gal Y (Y.pCondition i .g)

omit [LocalWDData] in
private theorem conditions {b : Beaker ℓ} {c : Crystal b} (h : Kernels c)
    (v : FinPlace F) : Local c v where
  here hv := by
    have h' : (resChar v.Comp).val = ℓ := by rwa [v.resChar_comp]
    let i := pClosure v.Comp ℓ h'
    refine ⟨i, isometry_pClosure _ _ h', fun {_} _ _ Y => ?_⟩
    rw [localCondition_at _ h']
    exact h Y _ ((i.isOpenEmbedding_galMap (finite_pClosure ..)).isOpenMap.isOpen_range)
  away hv {_ _ _} Y := by
    have h' : (resChar v.Comp).val ≠ ℓ := by rwa [v.resChar_comp]
    rw [localCondition_away _ h']
    refine ⟨fun c => ?_, rfl⟩
    rw [awayCondition_f, mkH1_mem_unramH1]
    refine exists_congr fun _ => forall_congr' fun g => imp_congr ?_ Iff.rfl
    simpa [AbsGal.mem_inertia] using Geo.Verify.degree v.Comp g 0
  extension {E _ _ _ _ _ Y} cont {X} a := by
    refine ⟨LinearEquiv.ofBijective _ (bijective_modelH1 a cont), ?_,
      modelH1_mem_local a⟩
    intro c
    refine ⟨a.congrZ1 (Y.extendZ1 (QpBar ℓ) c), fun _ => rfl, ?_⟩
    change a.congrH1 (Y.baseChangeH1 (QpBar ℓ) (1 ⊗ₜ Y.mkH1 c)) = _
    rw [baseChangeH1_tmul, one_smul, extendH1_mkH1, Equiv.congrH1_mkH1]

/-- Last assembly, given reliability, explicit kernel calculations
with concrete period rings, and scalar and equivariant results. -/
public theorem assemble (r : ∀ (p : ℕ) [Fact p.Prime], Reliable (library p))
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ (b : Beaker p) (c : Crystal b),
      Standard b ∧ Kernels c ∧
        ∀ {F : Type} [Field F] [NumberField F] (v : FinPlace F), Sound b (vista p v))
    (S : ScalarBasics) (C : CentralOrder) (M : MixedOrder)
    (B : ArtinBasics) (A : ArtinOrder) : Statement := by
  refine ⟨background, fun p _ => ?_⟩
  obtain ⟨b, c, std, kernels, sound⟩ := h p
  refine ⟨exists_padic_complex_equiv p, b, std, c, fun F _ _ => ?_⟩
  obtain ⟨-, _, -, basics⟩ := r p
  exact ⟨arithmetic, dictionary b (basics F).1 sound,
    conditions kernels, fun _ h => h.exists_finite_model ℚ_[p],
    fun X g => ⟨selmer S X g, euler S X g, orders C M B A X g⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.Logbook
