module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportReal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess

/-!
## Support of real, rational and integral operators

Supported tame rational operators induce supported real operators.
On tame integral operators we also have the converse, so we can
compute their support by real-support pullback.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open P3.Vol

variable (R : Realization) {S T : Set ℝ}

theorem realSupport_mono : Monotone R.realSupport := by
    rw [Contract.eq_realSupport]
    exact R.program.real_mono

theorem realSupport_comm (h : Disjoint S T)
    {f g : End R.W.arch} (hf : f ∈ R.realSupport S)
    (hg : g ∈ R.realSupport T) : Commute f g := by
    rw [Contract.eq_realSupport] at hf hg
    exact R.program.real_comm h hf hg

/-- The archimedean component of a rational endomorphism. -/
def archRat : End R.W →+* End R.W.arch :=
  Lat.archAct (RingHom.id _)

theorem archRat_injective : Function.Injective R.archRat :=
  Lat.archAct_injective _ Function.injective_id

@[simp] theorem archRat_coeHom (f : End R.W) :
    (R.archRat f).coeHom = f.coeHom.arch := rfl

/-- Pullback of real support (auxiliary for defining `Asupport`). -/
def realPullback (S : Set ℝ) : Subalgebra ℚ (End R.W) where
  __ := (R.realSupport S).toSubring.comap R.archRat
  algebraMap_mem' q := by
    change R.archRat (algebraMap ℚ _ q) ∈ R.realSupport S
    have h : R.archRat (algebraMap ℚ _ q) =
        algebraMap ℝ _ q := by
      apply End.coeHom_injective
      change q • 𝟙 R.W.arch = (q : ℝ) • 𝟙 R.W.arch
      rw [Rat.cast_smul_eq_qsmul]
    rw [h]
    exact (R.realSupport S).algebraMap_mem _

/-- Pullback of real support (auxiliary for defining `Asupport`).
Not claimed equal to `Λsupport`! -/
def realPullbackΛ (S : Set ℝ) : Subalgebra ℚ R.W.Λ :=
  (R.realPullback S).comap R.W.actAlg

/-- Supported tame integral operators. -/
def Asupport (S : Set ℝ) : Subring R.W.A :=
  (R.realPullbackΛ S).toSubring.comap R.W.toΛ

theorem arch_of_mem_Λsupport {f : R.W.Λ} (hf : f ∈ R.Λsupport S) :
    R.W.actArch f ∈ R.realSupport S := by
    rw [Contract.eq_realSupport]
    rw [Contract.eq_Λsupport] at hf
    exact R.program.in_real hf

theorem Λsupport_mono : Monotone R.Λsupport := by
    rw [Contract.eq_Λsupport]
    exact R.program.rational_mono

theorem Λsupport_inter (S T : Set ℝ) :
    R.Λsupport (S ∩ T) = R.Λsupport S ⊓ R.Λsupport T := by
    rw [Contract.eq_Λsupport]
    exact R.program.rational_inter S T

theorem Λsupport_comm (h : Disjoint S T)
    {f g : R.W.Λ} (hf : f ∈ R.Λsupport S)
    (hg : g ∈ R.Λsupport T) : Commute f g := by
  apply R.W.actArch_injective
  rw [map_mul, map_mul]
  exact R.realSupport_comm h (R.arch_of_mem_Λsupport hf)
    (R.arch_of_mem_Λsupport hg)

theorem mem_Asupport {f : R.W.A} :
    f ∈ R.Asupport S ↔ R.W.actArchA f ∈ R.realSupport S := Iff.rfl

theorem toΛ_mem_Λsupport {f : R.W.A} :
    R.W.toΛ f ∈ R.Λsupport S ↔ f ∈ R.Asupport S := by
    refine ⟨fun hf => R.mem_Asupport.mpr (R.arch_of_mem_Λsupport hf), fun hf => ?_⟩
    rw [mem_Asupport, Contract.eq_realSupport] at hf
    rw [Contract.eq_Λsupport]
    exact R.program.of_real (R.W.integral_actA f) hf

theorem Asupport_mono : Monotone R.Asupport :=
  fun _ _ h _ hf => R.mem_Asupport.mpr
    (R.realSupport_mono h (R.mem_Asupport.mp hf))

theorem Asupport_inter (S T : Set ℝ) :
    R.Asupport (S ∩ T) = R.Asupport S ⊓ R.Asupport T := by
  refine SetLike.ext fun f => ?_
  rw [← toΛ_mem_Λsupport, Λsupport_inter]
  exact and_congr R.toΛ_mem_Λsupport R.toΛ_mem_Λsupport

theorem Asupport_comm (h : Disjoint S T)
    {f g : R.W.A} (hf : f ∈ R.Asupport S)
    (hg : g ∈ R.Asupport T) : Commute f g := by
  apply R.W.actArchA_injective
  rw [map_mul, map_mul]
  exact R.realSupport_comm h (R.mem_Asupport.mp hf)
    (R.mem_Asupport.mp hg)

def palette : Log.Support ℝ R.W.A where
  atSet S := (R.Asupport S)
  mono _ _ h := R.Asupport_mono h
  commute h _ hf _ hg := R.Asupport_comm h hf hg

def paletteΛ : Log.Support ℝ R.W.Λ where
  atSet S := (R.Λsupport S).toSubring
  mono _ _ h := R.Λsupport_mono h
  commute h _ hf _ hg := R.Λsupport_comm h hf hg

def paletteReal : Log.Support ℝ (End R.W.arch) where
  atSet S := (R.realSupport S).toSubring
  mono _ _ h := R.realSupport_mono h
  commute h _ hf _ hg := R.realSupport_comm h hf hg

theorem realSupport_countable
    {f : End R.W.arch} (hf : f ∈ R.realSupport S) :
    ∃ U ⊆ S, U.Countable ∧ f ∈ R.realSupport U := by
    simp only [Contract.eq_realSupport] at hf ⊢
    obtain ⟨U,c,u,h⟩ := R.program.hut_small hf
    exact ⟨U,u,c,h⟩

theorem Λsupport_countable {f : R.W.Λ} (hf : f ∈ R.Λsupport S) :
    ∃ U ⊆ S, U.Countable ∧ f ∈ R.Λsupport U := by
    simp only [Contract.eq_Λsupport] at hf ⊢
    obtain ⟨U,c,u,h⟩ := R.program.rational_small hf
    exact ⟨U,u,c,h⟩

theorem Asupport_countable {f : R.W.A} (hf : f ∈ R.Asupport S) :
    ∃ U ⊆ S, U.Countable ∧ f ∈ R.Asupport U :=
  R.realSupport_countable (R.mem_Asupport.mp hf)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
