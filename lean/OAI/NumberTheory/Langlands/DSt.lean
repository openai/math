module

public import OAI.NumberTheory.Langlands.StOps
public import OAI.NumberTheory.Langlands.PeriodOps
public import OAI.NumberTheory.Langlands.FRep.Admissible
public import OAI.NumberTheory.Langlands.PeriodFinite

/-!
# Semistable and crystalline periods

Without any admissibility assumptions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℚ_[p] E]

namespace PT

variable (X : Type) [AddCommGroup X] [Module E X]

variable (p E) in
/-- The map on period tensors induced by BCris ⟶ BSt. -/
def crisToSt : PT ℚ_[p] E X (BCris p) →ₗ[E] PT ℚ_[p] E X (BSt p) :=
  map LinearMap.id (IsScalarTower.toAlgHom ..).toLinearMap

variable (p E)

theorem stPhi_bijective : Function.Bijective (stPhi p E X) :=
  map_bijective Function.bijective_id (BSt.phi p).bijective

theorem crisPhi_bijective : Function.Bijective (crisPhi p E X) :=
  map_bijective Function.bijective_id (BCris.phi p).bijective

variable [PeriodRingFacts]

theorem crisToSt_injective : Function.Injective (crisToSt p E X) :=
  map_injective Function.injective_id (BSt.cris_injective p)

theorem crisToSt_exact : Function.Exact (crisToSt p E X) (stMon p E X) :=
  exact_right E X fun _ => BSt.N_eq_zero

theorem stMon_surjective : Function.Surjective (stMon p E X) :=
  map_surjective Function.surjective_id (BSt.N_surjective p)

variable {p E X}

theorem stPhi_crisToSt (x : PT ℚ_[p] E X (BCris p)) :
    stPhi p E X (crisToSt p E X x) = crisToSt p E X (crisPhi p E X x) := by
  unfold stPhi crisPhi crisToSt
  rw [map_map, map_map]
  exact congrArg (fun g => PT.map _ g x) (LinearMap.ext BSt.phi_cris)

theorem stMon_stPhi (x : PT ℚ_[p] E X (BSt p)) :
    stMon p E X (stPhi p E X x) = p • stPhi p E X (stMon p E X x) := by
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih', map_add, map_add, nsmul_add]
  | tmul _ _ =>
    rw [stPhi_tmul, stMon_tmul, BSt.N_phi, ← nsmul_eq_mul, map_nsmul, stMon_tmul, stPhi_tmul]

end PT

namespace FRep

variable [PeriodRingFacts] {G : Type} [Group G] (X : FRep E G) (i : G →* Gp p)

theorem crisToSt_mem_iff (x : PT ℚ_[p] E X (BCris p)) :
    PT.crisToSt p E X x ∈ X.DSt i ↔ x ∈ X.DCris i :=
  map_right_mem_periods_iff _ (fun g y => (BSt.smul_cris (i g) y).symm)
    (BSt.cris_injective _)

/-- Inclusion of periods. -/
def DCrisToSt : X.DCris i →ₗ[E] X.DSt i :=
  (PT.crisToSt p E X).restrict fun _ => (X.crisToSt_mem_iff i _).mpr

@[simp] theorem coe_DCrisToSt (x : X.DCris i) :
    (X.DCrisToSt i x).val = PT.crisToSt p E X x := rfl

theorem DCrisToSt_injective : Function.Injective (X.DCrisToSt i) :=
  fun _ _ h => Subtype.ext (PT.crisToSt_injective p E X (congrArg Subtype.val h))

theorem stPhi_mem_iff (x : PT ℚ_[p] E X (BSt p)) :
    PT.stPhi p E X x ∈ X.DSt i ↔ x ∈ X.DSt i :=
  map_right_mem_periods_iff _ (fun g y => (BSt.smul_phi (i g) y).symm)
    (BSt.phi p).injective

/-- Frobenius on periods. -/
def DStPhi : Module.End E (X.DSt i) :=
  (PT.stPhi p E X).restrict fun _ => (X.stPhi_mem_iff i _).mpr

theorem crisPhi_mem_iff (x : PT ℚ_[p] E X (BCris p)) :
    PT.crisPhi p E X x ∈ X.DCris i ↔ x ∈ X.DCris i :=
  map_right_mem_periods_iff _ (fun g y => (BCris.smul_phi (i g) y).symm)
    (BCris.phi p).injective

/-- Frobenius on periods. -/
def DCrisPhi : Module.End E (X.DCris i) :=
  (PT.crisPhi p E X).restrict fun _ => (X.crisPhi_mem_iff i _).mpr

@[simp] theorem coe_DStPhi (x : X.DSt i) :
    (X.DStPhi i x).val = PT.stPhi p E X x := rfl

theorem DStPhi_bijective : Function.Bijective (X.DStPhi i) := by
  obtain ⟨hi, hs⟩ := PT.stPhi_bijective p E X
  refine ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨⟨x, (X.stPhi_mem_iff i _).mp hy⟩, rfl⟩

@[simp] theorem coe_DCrisPhi (x : X.DCris i) :
    (X.DCrisPhi i x).val = PT.crisPhi p E X x := rfl

theorem DCrisPhi_bijective : Function.Bijective (X.DCrisPhi i) := by
  obtain ⟨hi, hs⟩ := PT.crisPhi_bijective p E X
  refine ⟨fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨⟨x, (X.crisPhi_mem_iff i _).mp hy⟩, rfl⟩

theorem DStPhi_DCrisToSt (x : X.DCris i) :
    X.DStPhi i (X.DCrisToSt i x) = X.DCrisToSt i (X.DCrisPhi i x) :=
  Subtype.ext (PT.stPhi_crisToSt _)

/-- Monodromy on periods. -/
def DStN : Module.End E (X.DSt i) :=
  (PT.stMon p E X).restrict fun _ =>
    map_right_mem_periods _ (fun g y => (BSt.smul_N (i g) y).symm)

@[simp] theorem coe_DStN (x : X.DSt i) :
    (X.DStN i x).val = PT.stMon p E X x := rfl

theorem DStN_phi (x : X.DSt i) :
    X.DStN i (X.DStPhi i x) = p • X.DStPhi i (X.DStN i x) :=
  Subtype.ext (PT.stMon_stPhi _)

theorem DCrisToSt_exact : Function.Exact (X.DCrisToSt i) (X.DStN i) := by
  intro x
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (PT.crisToSt_exact p E X x).mp (congrArg Subtype.val h)
    exact ⟨⟨y, (X.crisToSt_mem_iff i _).mp (hy.symm ▸ x.prop)⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext ((PT.crisToSt_exact p E X _).mpr ⟨y, rfl⟩)

variable {i}

theorem finiteDSt (hi : IsOpen (Set.range i)) :
    FiniteDimensional E (X.DSt i) := by
  have := X.finiteDdR hi
  let e := (IsScalarTower.toAlgHom ℚ_[p] (BSt p) (BdR p)).toLinearMap
  let f : X.DSt i →ₗ[E] X.DdR i :=
    (PT.map LinearMap.id e).restrict fun _ =>
      map_right_mem_periods e (fun g y => (BdR.smul_st (i g) y).symm)
  have hj : Function.Injective e := BSt.injective p
  exact FiniteDimensional.of_injective f fun _ _ he => Subtype.ext
    (PT.map_injective (f := LinearMap.id) Function.injective_id hj (congrArg Subtype.val he))

theorem finiteDCris (hi : IsOpen (Set.range i)) :
    FiniteDimensional E (X.DCris i) := by
  have := X.finiteDSt hi
  exact FiniteDimensional.of_injective (X.DCrisToSt i) (X.DCrisToSt_injective i)

theorem finiteDCrisFixed (hi : IsOpen (Set.range i)) :
    FiniteDimensional E (X.DCrisFixed i) := by
  have := X.finiteDCris hi
  exact Submodule.finiteDimensional_of_le inf_le_left

end FRep
end OAI.NumberTheory.Langlands
