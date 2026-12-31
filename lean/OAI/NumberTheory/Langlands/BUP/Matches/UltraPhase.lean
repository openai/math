module
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.DSeries.DSeriesPhase
public import OAI.NumberTheory.Langlands.Price.PhaseDef
import OAI.NumberTheory.Langlands.PhaseLaw.PhaseLimit
import OAI.NumberTheory.Langlands.Price.Regular.Phase
import OAI.NumberTheory.Langlands.Price.Regular

public section

namespace OAI.NumberTheory.Langlands.BUP.Matches
open DG CategoryTheory Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {s : Series U C} [Law] [U.CI] (m : K.Matches s)

lemma τ (x : K.pre.Obj) :
    (K.price s m.priced).τ (K.ob x) = s.τ x.1 :=
  ((K.price s m.priced).phaseLaw _).unique (m.bulk.mp x.2).phaseLaw (fun p => m.r p x)

lemma phase (x : K.pre.Obj) :
    (K.price s m.priced).phase (K.ob x) = s.phase x.1 :=
  Subtype.ext (m.τ x)

lemma high (p : ℝ) (x : K.pre.Obj) :
    (K.price s m.priced).High p (K.ob x) ↔ s.High p x.1 := by
  rw [m.complete.regular.high_iff_ae, m.τ]
  rfl

lemma low (p : ℝ) (x : K.pre.Obj) :
    (K.price s m.priced).Low p (K.ob x) ↔ s.Low p x.1 := by
  rw [Price.low_iff_ae, m.τ]
  rfl

lemma ge (p : ℝ) (x : K.pre.Obj) :
    (K.price s m.priced).Ge p (K.ob x) ↔ s.Ge p x.1 := by
  rw [Price.ge_iff_ae, m.τ]
  rfl


lemma tendsto_mass (x : K.pre.Obj) :
    Tendsto (fun i => (s.d i).mass (x.1 i)) U.f
      (𝓝 ((K.price s m.priced).mass (K.ob x))) := by
  rw [m.mass]
  exact (m.bulk.mp x.2).tendsto_mass

lemma tendsto_Z (x : K.pre.Obj) :
    Tendsto (fun i => (s.d i).Z (x.1 i)) U.f
      (𝓝 ((K.price s m.priced).Z (K.ob x))) := by
  rw [m.charge]
  exact (m.bulk.mp x.2).tendsto_Z

lemma tendsto_r (p : ℝ) (x : K.pre.Obj) :
    Tendsto (fun i => (s.d i).r p (x.1 i)) U.f
      (𝓝 ((K.price s m.priced).r p (K.ob x))) := by
  rw [m.r]
  exact (m.bulk.mp x.2).tendsto_r p

lemma tendsto_phase (x : K.pre.Obj) :
    Tendsto (fun i => (s.d i).phase (x.1 i)) U.f
      (𝓝 ((K.price s m.priced).phase (K.ob x))) := by
  rw [m.phase]
  exact (m.bulk.mp x.2).tendsto_phase

end OAI.NumberTheory.Langlands.BUP.Matches
