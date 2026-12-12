module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AnalyticExponents
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GenericTest

/-!
# Unipotent case with given split basis
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

variable {s : P.Strip} {V : Coeff s.total.H n} {h : P.A[X]} {δ : n → ℤ} {p : P.H.Pt}

lemma Test.exists_all (t : Test s V h δ p) (good : V.Good) (l : Line p.toRingHom s.poly) :
    ∃ (R : ℂ → Matrix n n ℂ) (D : ℂ → ℂ → GL n ℂ), ∀ c, ev p.toRingHom c s.poly = 0 →
      Initial p V c (ev p.toRingHom c h) (R c) (D c) := by
  choose! R D h using t.initial good l.ne
  refine ⟨R,D,?_⟩
  simp only [ev_def]
  exact h

lemma Reg.unit {f : ℂ → GL n ℂ} {A} (r : Reg (fun z => (f z).val) A)
    (e : Ext (fun z => ((f z)⁻¹).val)) : IsUnit A := by
  obtain ⟨B,k⟩ := e
  have w : Reg (fun _ => (1 : Matrix n n ℂ)) (A * B) := by
    simpa using r.mul k
  have v : Reg (fun _ => (1 : Matrix n n ℂ)) (B * A) := by
    simpa using k.mul r
  exact ⟨⟨A,B,w.unique (Reg.const _),v.unique (Reg.const _)⟩,rfl⟩

lemma Test.ready (t : Test s V 1 δ p) (good : V.Good) (l : Line p.toRingHom s.poly) :
    Ready V 1 δ 1 1 := by
  obtain ⟨R,D,h⟩ := t.exists_all good l
  have ne c : ev p.toRingHom c 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  choose! F reg using fun c hc => (h c hc).ext (ne c)
  unfold Ready
  rw [map_one]
  have period : (V.basisChange 1).P = V.P := funext fun a => by
    change V.P a * GeneralLinearGroup.map (s.total.H.eval a) 1 = _
    rw [map_one,mul_one]
  refine ⟨MatchGrades.one _ _,⟨⟨good.sound.basisChange _,p,l,monic_one,one_dvd _,?_,
    R,(fun c z => (D c z).val),F,(fun c hc => (h c hc).toRangeSpec),?_,reg,
    Sat.of_unit (fun c hc => (reg c hc).unit ((h c hc).ext_inv (ne c)))⟩⟩⟩
  · unfold Ordinary
    rw [period]
    exact t.ordinary good
  · intro c hc
    unfold Frobenius
    rw [period]
    exact (h c hc).frob
