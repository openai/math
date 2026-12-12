module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.RingPrograms
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.SectorBounds

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Program depth on the base and on the boundary
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric GrowthBounds Period
open OAI.NumberTheory.Transcendence.Groups (FI)

variable {i : FI} (X : AffineSystem i)
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι] {B : BoundaryPair E ι}

def coordinateStage (d : ℕ) : Set X.H.A := stage X.H (Set.range X.coord) d

def level (B : BoundaryPair E ι) (d : ℕ) : Set B.D.A := stage B.D (Set.range B.face.X) d

lemma root_reach (h : X.Good) : Reachable X.H (Set.range X.coord) := by
  intro a
  have ha : a ∈ Algebra.adjoin X.H.E (Set.range X.coord) := by rw [h.adjoin]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact .input ha
  | algebraMap a => exact .const _
  | add _ _ _ _ h k => exact h.add k
  | mul _ _ _ _ h k => exact h.mul k

lemma reach_plain (P : Plain E ι) : Reachable P.H (Set.range P.X) := by
  intro a
  induction a using P.induction with
  | base => exact .const _
  | X => exact .input ⟨_,rfl⟩
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | inv =>
    refine Reached.inv ?_ ((mul_comm ..).trans P.inv_mul)
    induction P.poly using MvPolynomial.induction_on with
    | C k =>
      rw [P.alg_apply,MvPolynomial.aeval_C]
      exact .const _
    | add _ _ h k =>
      rw [_root_.map_add]
      exact h.add k
    | mul_X _ _ h =>
      rw [_root_.map_mul]
      exact h.mul (.input ⟨_,rfl⟩)

lemma finite_program_depth (h : X.Good) {σ : Type} [Finite σ] (a : σ → X.H.A) :
    ∃ d, ∀ i, a i ∈ coordinateStage X d := by
  let := Fintype.ofFinite σ
  choose d hd using fun i => root_reach X h (a i)
  exact ⟨Finset.univ.sup d, fun i => mono_stage (Finset.le_sup (f:=d) (Finset.mem_univ i)) (hd i)⟩

/-- Data that enters once on the face and once via pullback. -/
def ProgramBounds (j : Pass X.H B.D) (d : ℕ) (a : B.A) : Prop :=
  B.base.ψ a ∈ level B d ∧ j.ψ (B.base.ψ a) ∈ coordinateStage X d

lemma ProgramBounds.up {j : Pass X.H B.D} {a : B.A} {d k : ℕ}
    (h : ProgramBounds X j d a) (l : d ≤ k) : ProgramBounds X j k a :=
  ⟨mono_stage l h.1,mono_stage l h.2⟩

lemma programBounds_of (h : X.Good) (j : Pass X.H B.D) (t : GrowthTerm) :
    BoundExists fun u => ∀ {r} {a : B.A}, WithinBound r a t → ProgramBounds X j (u.eval r.m) a := by
  have f := farm_sale B.base.ψ
  have g := farm_sale j.ψ
  obtain ⟨l,pl⟩ := (reach_plain B.face).convert (f.bill.chain t)
  obtain ⟨k,pk⟩ := (root_reach X h).convert (g.bill.chain (f.bill.chain t))
  refine ⟨l.join k,?_⟩
  intro r a ha
  rw [GrowthTerm.eval]
  exact ⟨mono_stage (le_max_left ..) (pl (f.run ha)),
    mono_stage (le_max_right ..) (pk (g.run (f.run ha)))⟩
