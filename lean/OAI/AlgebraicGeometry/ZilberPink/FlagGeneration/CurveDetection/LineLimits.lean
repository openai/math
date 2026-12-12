module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineBoundary
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.GenericPunctures
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AtInfinity
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.NormalCoordinate
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PolylogGrowth

/-!
# Limits along meridians in Möbius coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter _root_.Topology Tangent

namespace MobiusBoundary

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {P : Plain E ι} (D : MobiusBoundary P)

open Coefficients LogLattice

lemma limit_zero {X : Type} {l : Filter X} {s : X → D.out.total.H.Pt}
    {p} (h : Tendsto (fun x => D.out.base.pt (s x)) l (𝓝 p))
    (k : Tendsto (fun x => s x D.out.z) l (𝓝 0)) :
    Tendsto (fun x => D.letIn.pt (s x)) l (𝓝 (D.origin.pt p)) := by
  rw [D.origin_pt,D.full.isOpenEmbedding_pair.isInducing.tendsto_nhds_iff,
    D.full.make_base,D.full.make_z]
  simpa only [Function.comp_def,D.base_pt,D.z_pt] using h.prodMk_nhds k

variable {p : P.H.Pt} {a : ℂ → D.out.total.H.Mark} {y : ℂ → ℂ}

lemma over_base (e : Over D.out p y a) :
    Tendsto (fun z => D.out.base.pt (D.out.total.H.loc (a z))) high (𝓝 p) :=
  tendsto_const_nhds.congr' (e.mono fun _ g => g.1.symm)

lemma over_zero (e : Over D.out p q a) :
    Tendsto (fun z => D.letIn.pt (D.out.total.H.loc (a z))) high (𝓝 (D.origin.pt p)) :=
  D.limit_zero (D.over_base e)
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_q).congr' (e.mono fun _ g => g.2.symm))

lemma over_infty (e : Over D.out p (fun z => (q z)⁻¹) a) :
    Tendsto (fun z => D.out.total.H.loc (a z)) high (far D.out p) :=
  (tendsto_far _).mpr ⟨D.over_base e,
    ((show Tendsto Inv.inv (𝓝[≠] (0:ℂ)) distant from le_rfl).comp tendsto_q).congr' (e.mono fun _ g => g.2.symm)⟩

lemma polylog {n : Type} [DecidableEq n] [Fintype n]
    {L : Coeff D.out.total.H n}
    (h : Gentle P.H _ D.edge L)
    (e : Over D.out p q a) (ha : ∀ᶠ z in high, ContinuousAt a z) :
    Polylog (fun z => L.P (a z)) := by
  have b := tendsto_nhds_of_tendsto_nhdsWithin tendsto_q
  have c := D.offset_zero
  refine gentle_polylog (C := D.coast) (z := fun z => z + D.offset (q z))
    h p (D.over_zero e)
    (soft_imray.add (PurePeriod.Soft.of_tendsto (c.continuousAt.tendsto.comp (b.mono_left imray_le_high))))
    ha ((b.eventually c.eventually_analyticAt).mono fun z g => continuousAt_id.add
      (g.continuousAt.comp (continuous_q.continuousAt))) ?_
  filter_upwards [e] with z hz
  rw [← hz.2]
  apply D.normal
  exact ((q_eq_exp _).symm.trans hz.2.symm)
