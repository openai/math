module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Discriminant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Ad.Door Polynomial

local notation "Ω" => AlgebraicClosure ℚ

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {d : ℕ}

namespace Blueprint

/-- Specialization with coefficients mapped. -/
def spec (b : Blueprint d R) (f : R →+* S) (z : S) : Specimen d S :=
  b.toSpecimen.bc (eval₂RingHom f z)

theorem spec_bc (b : Blueprint d R) (f : R →+* S) (g : S →+* T) (z : T) :
    (b.bc f).spec g z = b.spec (g.comp f) z := by
  rw [spec, bc_toSpecimen, Specimen.bc_bc, spec]
  congr 1
  ext <;> simp

theorem bc_spec (b : Blueprint d R) (f : R →+* S) (z : S) (g : S →+* T) :
    (b.spec f z).bc g = b.spec (g.comp f) (g z) := by
  rw [spec, Specimen.bc_bc, spec]
  congr 1
  ext <;> simp

theorem spec_zero (b : Blueprint d R) (f : R →+* S) :
    b.spec f 0 = b.atZero.bc f := by
  simpa [show b.spec (.id R) 0 = b.atZero from rfl] using (b.bc_spec (.id R) 0 f).symm

theorem spec_one (b : Blueprint d R) (f : R →+* S) :
    b.spec f 1 = fermat d S := by
  have : b.spec (.id R) 1 = _ := b.at_one
  simpa [this] using (b.bc_spec (.id R) 1 f).symm

end Blueprint

/-- A CY polynomial family on the latch line, good on its punctured open. -/
@[ext]
structure Flower (B : Latch) (d : ℕ) where
  plan : Blueprint d B.K
  smooth : ((plan.toSpecimen.bc B.plus.lc).bc B.delete).Good

namespace Flower

variable {B : Latch} (F : Flower B d)

/-- Model over the plus line, including the center. -/
def whole : Specimen d B.A :=
  F.plan.toSpecimen.bc B.plus.lc

/-- Model over the punctured line. -/
@[instance_reducible]
def work : Specimen d B.R :=
  F.whole.bc B.delete

theorem good : F.work.Good := F.smooth

/-- Fiber polynomial. -/
@[instance_reducible]
def spec (z : B.U) : Specimen d ℂ :=
  F.work.bc (B.minus.atPoint z)

theorem spec_good (z : B.U) : (F.spec z).Good :=
  F.good.bc _

/-- Original blueprint (after base change). -/
def blue : Blueprint d Ω := F.plan.bc B.K.val.toRingHom

theorem whole_eq : F.whole = F.plan.spec B.plus.C B.plus.z := by
  rw [whole, Blueprint.spec]
  congr 1
  ext <;> simp [Strip.lc_C,Strip.z]

theorem work_eq : F.work = F.plan.spec B.minus.C B.minus.z := by
  rw [work, whole_eq, Blueprint.bc_spec, Latch.delete_z]
  congr 1
  ext x; exact B.delete_C x

theorem whole_center : F.whole.bc B.center = F.plan.atZero := by
  have e : B.center.comp B.plus.C = .id _ := RingHom.ext B.center_C
  rw [whole_eq, Blueprint.bc_spec, e, Latch.center_z, Blueprint.spec_zero, Specimen.bc_id]

theorem work_aux : F.work.bc B.aux = fermat d B.K := by
  rw [work_eq, Blueprint.bc_spec, Latch.aux_z, Blueprint.spec_one]

theorem spec_plan (z : B.U) : F.spec z = F.plan.spec B.σ z := by
  rw [spec, work_eq, Blueprint.bc_spec, Strip.atPoint_z]
  congr 1
  exact RingHom.ext (B.minus.atPoint_C z)

theorem spec_blue (z : B.U) : F.spec z = F.blue.spec qbarComplex.toRingHom z := by
  rw [spec_plan, blue, Blueprint.spec_bc]; rfl

theorem spec_one : F.spec B.one = fermat d ℂ := by
  rw [spec_plan, Latch.coe_one, Blueprint.spec_one]

theorem whole_spec (z : B.plus.U) :
    F.whole.bc (B.plus.atPoint z) = F.blue.spec qbarComplex.toRingHom z := by
  rw [whole_eq, Blueprint.bc_spec, Strip.atPoint_z, blue, Blueprint.spec_bc]
  congr 1
  exact RingHom.ext (B.plus.atPoint_C z)

/-- Square-cusp condition. -/
def Splits (b : BaseLeaf d B.K) : Prop := F.plan.atZero = b.square

theorem splits_iff (b : BaseLeaf d B.K) :
    F.Splits b ↔ F.blue.atZero = (b.bc B.K.val.toRingHom).square := by
  rw [blue, Blueprint.bc_atZero, ← BaseLeaf.bc_square]
  exact ⟨fun h => congrArg (·.bc B.K.val.toRingHom) h, Specimen.bc_inj B.K.val.toRingHom.injective⟩

end Flower

/-! ## Enrollment of finite packets -/

open scoped Classical in
def Blueprint.coefficients (p : Blueprint d R) : Finset R :=
  p.q.coefficients.biUnion Polynomial.coeffs

theorem Blueprint.descend (p : Blueprint d S) {f : R →+* S}
    (hf : Function.Injective f) (hc : ∀ x ∈ p.coefficients, x ∈ Set.range f) :
    ∃ b : Blueprint d R, b.bc f = p := by
  classical
  have hinj : Function.Injective (mapRingHom f) := map_injective f hf
  have : ∀ q ∈ p.q.coefficients, q ∈ Set.range (mapRingHom f) := by
    intro q hq
    change q ∈ lifts f
    rw [lifts_iff_coeff_lifts]
    intro n
    by_cases h : q.coeff n = 0
    · exact ⟨0, by simp [h]⟩
    · exact hc _ (Finset.mem_biUnion.mpr ⟨_,hq,coeff_mem_coeffs h⟩)
  obtain ⟨q,hq⟩ := p.q.descend hinj this
  let b : Specimen d R[X] := ⟨q,by rw [← q.degree_bc hinj,hq]; exact p.deg_le⟩
  have e : b.bc (mapRingHom f) = p.toSpecimen := Specimen.ext hq
  refine ⟨⟨b,?_⟩,Blueprint.ext hq⟩
  have c : f.comp (evalRingHom 1) = (evalRingHom 1).comp (mapRingHom f) := by ext <;> simp
  apply Specimen.bc_inj hf
  rw [Specimen.bc_bc,c,← Specimen.bc_bc,e,p.at_one,bc_fermat]

/-- Every finite packet can be planted on one punctured line. -/
theorem enroll {ι : Type*} [Finite ι] {d : ι → ℕ} (p : ∀ i, Blueprint (d i) Ω)
    (extra : Finset Ω) :
    ∃ (B : Latch) (F : ∀ i, Flower B (d i)),
      (∀ i, (F i).blue = p i) ∧ ∀ x ∈ extra, x ∈ B.K := by
  classical
  cases nonempty_fintype ι
  -- Field of definition.
  let s := extra ∪ Finset.univ.biUnion (fun i => (p i).coefficients)
  let K := IntermediateField.adjoin ℚ (s : Set Ω)
  choose b hb using fun i => (p i).descend K.val.toRingHom.injective (fun x hx =>
    ⟨⟨x,IntermediateField.subset_adjoin ℚ (s : Set Ω)
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))⟩,rfl⟩)
  -- Product of discriminant minors, remove zero factor.
  let disc := ∏ i, (b i).minor
  have h1 : (evalRingHom 1) disc ≠ 0 := by
    unfold disc
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [Specimen.map_minor,(b i).at_one]
    exact Specimen.minor_fermat _
  obtain ⟨q,he,hq⟩ := disc.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (by intro h; rw [h,map_zero] at h1; contradiction) 0
  rw [dvd_iff_isRoot] at hq
  rw [map_zero,sub_zero] at he
  have : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ
  let B : Latch :=
    { K := K
      finite := IntermediateField.finiteDimensional_adjoin fun _ _ =>
        Algebra.IsIntegral.isIntegral _
      p := q
      ne_zero := hq
      ne_one := by rw [he] at h1; simpa using h1 }
  -- Invertibility over the line.
  let r : K[X] →+* B.R := B.delete.comp B.plus.lc
  have hu : IsUnit (r disc) := by
    rw [he,map_mul,map_pow]
    refine IsUnit.mul (IsUnit.pow _ ?_) (B.plus.unit_lc.map B.delete)
    change IsUnit (B.delete B.plus.z)
    rw [B.delete_z]
    exact B.unit_z
  have good (i : ι) : ((b i).toSpecimen.bc r).Good := by
    refine Specimen.good_of_minor (algebraMap ℚ B.R) _ (isUnit_of_dvd_unit ?_ hu)
    rw [← Specimen.map_minor]
    exact map_dvd r (Finset.dvd_prod_of_mem (fun j => (b j).minor) (Finset.mem_univ i))
  exact ⟨B,fun i => ⟨b i,good i⟩,hb,fun x hx =>
    IntermediateField.subset_adjoin ℚ (s : Set Ω) (Finset.mem_union_left _ hx)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
