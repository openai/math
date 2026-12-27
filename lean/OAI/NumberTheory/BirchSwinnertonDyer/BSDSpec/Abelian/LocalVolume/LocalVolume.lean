module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ArchVolume.ArchVolume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Volume.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Neron
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# Finite volumes and the period
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common Module

namespace LocalVolume

variable {K : Type} [Field K] {d : ℕ}

section

variable (A : AV K) (b : A.spec.LieBasis d)
variable (F : Type) [NontriviallyNormedField F] [LocalFld F] [Algebra K F]


section
variable (N : Neron (LocalInt F) (A.spec.over F))

abbrev usual := Neron.usual (A.toGS.bc (algebraMap K F)) N

lemma bc : IsBaseChange F (usual A F N).lie := by
  have h : (usual A F N).IsNeron := Neron.usual_isNeron _ _
  have := h.smooth
  have := h.iso
  exact GroupModel.isBaseChange_lie _

include b in
lemma basis_exists : Nonempty (N.G.LieBasis d) := by
  have h : (usual A F N).IsNeron := Neron.usual_isNeron _ _
  have := h.smooth
  let G := (usual A F N).scheme
  have : Module.Free (LocalInt F) G.Lie := by infer_instance
  have dim : finrank (LocalInt F) G.Lie = d := by
    rw [← (bc A F N).finrank_eq]
    exact (A.toGS.finrank_lieOver_eq).trans ((lieBasis_iff A d).mp ⟨b⟩)
  exact ⟨Lie.ofBasis G (Module.finBasisOfFinrankEq _ _ dim)⟩

variable (l : N.G.LieBasis d)

def basis : Basis (Fin d) F (A.LieOver F) :=
  (bc A F N).basis (Lie.basis (usual A F N).scheme l)

lemma eqn (i) (v : Fin d → F) :
    A.spec.lincomb b.b (algebraMap K F) v =
      N.generic.app _ (N.G.extend (algebraMap _ F) 1 (l.b i)) ↔
      Lie.chart A.toGS b (basis A F N l i) = v := by
  have key : N.generic.app _ (N.G.extend (algebraMap _ F) 1 (l.b i)) =
      (basis A F N l i).val := by
    let G := (usual A F N).scheme
    have he := Lie.extend G (1 : F) (Lie.vec G l i)
    rw [one_smul] at he
    rw [basis, IsBaseChange.basis_apply, Lie.basis_apply]
    exact congrArg (N.generic.app _) he
  rw [Lie.lincomb_eq, key, (GS.Lie.val_injective _).eq_iff,
      LinearEquiv.symm_apply_eq, eq_comm]

lemma span_basis :
    Submodule.span (LocalInt F) (Set.range (basis A F N l)) =
      (A.bc (algebraMap K F)).localLie := by
  rw [← Neron.lie_range (A.bc (algebraMap K F)) N]
  let M := usual A F N
  change _ = M.lie.range
  rw [LinearMap.range_eq_map, ← (Lie.basis M.scheme l).span_eq, Submodule.map_span,
    ← Set.range_comp]
  congr 2
  exact funext fun i => IsBaseChange.basis_apply _ _ _

end

lemma ex : Nonempty (FinData b F (LocalInt F)) := by
  let AF := A.bc (algebraMap K F)
  let N : Neron (LocalInt F) (A.spec.over F) := Neron.canonical AF
  obtain ⟨l⟩ := basis_exists A b F N
  exact ⟨⟨N, Neron.canonical_special AF, l,
    Matrix.of fun i => Lie.chart A.toGS b (basis A F N l i), fun i =>
      (eqn A b F N l i _).mpr rfl⟩⟩

variable (D : FinData b F (LocalInt F))

def change : (Fin d → F) ≃ₗ[F] (Fin d → F) :=
  (basis A F D.N D.basis).equivFun.symm.trans (Lie.chart A.toGS b)

lemma det : (change A b F D).toLinearMap.det = D.M.det := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun F (Fin d)), ← Matrix.det_transpose D.M]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Matrix.transpose_apply,
    Pi.basisFun_apply]
  unfold change
  simpa using congrFun ((eqn A b F _ _ _ _).mp (D.eqn j)) i

lemma mem (x : A.LieOver F) :
    x ∈ (A.bc (algebraMap K F)).localLie ↔
      ‖(change A b F D).symm (Lie.chart A.toGS b x)‖ ≤ 1 := by
  rw [← span_basis A F D.N D.basis, Basis.mem_span_iff_repr_mem, change,
    LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.symm_apply_apply, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i => ?_
  rw [Basis.equivFun_apply]
  constructor
  · rintro ⟨z,h⟩
    exact h ▸ z.prop
  · intro h
    exact ⟨⟨_,h⟩,rfl⟩

end

variable [NumberField K] (A : AV K) (b : A.spec.LieBasis d)

section
variable [Places K]

abbrev Family :=
  ∀ v : FPlace K, FinData b v.Completion (LocalInt v.Completion)

variable (D : Family A b)

def frame : Volume.Frame K d := fun v => change A b _ (D v)

def term (v : FPlace K) : ℝ := ‖(D v).M.det‖ ^ v.localDegree

lemma term_eq : term A b D = Volume.mass (frame A b D) := by
  funext v
  rw [term, ← det A b]
  rfl

variable (y : Basis (Volume.Index K d) ℚ A.Lie)

lemma integral (hy : A.IsNeronBasis y) :
    Volume.Integral (frame A b D) (y.map (ArchVolume.coords A b)) := by
  let c := ArchVolume.coords A b
  intro x
  obtain ⟨z,rfl⟩ := c.surjective x
  rw [Basis.coe_map, Set.range_comp]
  change c z ∈ Submodule.span ℤ ((c.restrictScalars ℤ).toLinearMap '' _) ↔ _
  rw [← Submodule.map_span, hy, Submodule.mem_map_equiv]
  change c.symm (c z) ∈ _ ↔ _
  rw [LinearEquiv.symm_apply_apply, A.mem_integralLieZ]
  refine forall_congr' fun v => ?_
  have e : Lie.chart A.toGS b (A.lieExtend v.Completion z) =
      algebraMap K v.Completion ∘ c z := funext (Lie.chart_lieExtend A.toGS b z)
  rw [← e]
  exact mem A b _ (D v) _

lemma term_support : Set.Finite {v | term A b D v ≠ 1} := by
  obtain ⟨y,hy⟩ := ArchVolume.basis_exists A b
  rw [term_eq]
  exact Volume.mass_eventually (integral A b D y hy)

lemma product (hy : A.IsNeronBasis y) :
    (∏ᶠ v, term A b D v) * |((ArchVolume.reference A b).det y : ℝ)| = 1 := by
  rw [term_eq, ArchVolume.reference, Basis.det_map, LinearEquiv.symm_symm, ← Basis.coe_map]
  exact Volume.formula (integral A b D y hy)

lemma period (U : ArchVolume.Family A b) :
    (Real.sqrt |(NumberField.discr K : ℝ)| ^ d)⁻¹ *
    (∏ᶠ v, ArchVolume.term A b U v) * (∏ᶠ v, term A b D v) = A.period := by
  obtain ⟨z,hz⟩ := ArchVolume.basis_exists A b
  have h : Real.sqrt |(NumberField.discr K : ℝ)| ^ d ≠ 0 := by
    have := NumberField.discr_ne_zero K
    positivity
  rw [ArchVolume.product A b U z hz, mul_assoc (_ ^ d), inv_mul_cancel_left₀ h,
    mul_comm _ (∏ᶠ _, _), ← mul_assoc, product A b D z hz, one_mul]

end

variable (C : Completions K)

lemma localData_ex : Nonempty (LocalData C b) := by
  refine ⟨⟨fun v => ?_, fun v => ?_⟩⟩
  · exact Classical.choice (ex A b (C.finite v).F)
  · letI := (C.infinite v).rc
    letI := (C.infinite v).alg
    exact Classical.choice (ArchVolume.ex A b (C.infinite v).F)

variable (Y : LocalData C b)

lemma period_eq : letI := C.places; Y.period = A.period :=
  letI := C.places
  period A b Y.finite Y.infinite

lemma tamagawa_eq : letI := C.places; Y.tamagawa = A.tamagawa :=
  letI := C.places
  funext fun v : FPlace K => Neron.tamagawa (A.locAV v) (Y.finite v).N _

lemma ok : LocalOk A.spec C where
  lie := ⟨_, (lieBasis_iff A _).mpr rfl⟩
  data b := localData_ex A b C
  support {d b} Y := by
    let := C.places
    rw [tamagawa_eq A]
    exact ⟨A.finite_mulSupport_tamagawa, term_support A b Y.finite⟩

lemma finprod_eq : letI := C.places
    (∏ᶠ v, (Y.tamagawa v : ℝ)) = ((∏ᶠ v, A.tamagawa v : ℕ) : ℝ) := by
  let := C.places
  rw [tamagawa_eq A]
  exact (map_finprod (Nat.castRingHom ℝ) A.finite_mulSupport_tamagawa).symm

end LocalVolume

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
