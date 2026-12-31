module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Harbor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Seal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Large
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Interface
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Support.Core
public import OAI.ArithmeticGeometry.Langlands.LAND.SafeRegion.API
import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Post
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.InkAlong
import OAI.NumberTheory.Langlands.BlochKato.TP.MixOps
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Restrict
import OAI.NumberTheory.Langlands.AbelRat

/-! # LAND and Script extension: inputs to the Harbor -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pillar

open ArithmeticGeometry.Langlands

open Spec Pad ED

open Spec.SE ArithmeticIntersections.Measurements in
@[expose] public def solvent (A : Type) [Ring A] : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ _ : Algebra ℚ A, Tap.NoArbitrage (Λ (Mom ι)) A

@[expose] public def Safe (L : LAND.Region) : Prop :=
  ∀ c : Script.StageCat, L c.cat → ∀ X : c.cat, 0 < len c.cat X → solvent (Mor X X)

/-- From LAND obtain a region enabling the price argument throughout.
Also a starting base within that region. -/
public theorem start [Serre.Available.{0}] [Peak.Interface]
    (land : LAND.SafeRegion) :
    ∃ L : LAND.Region, L.Closed ∧ Safe L ∧ ∃ B : Base, B.Valid ∧ L B.R.G := by
  obtain ⟨L,hL,hB,h⟩ := land
  refine ⟨L,hL,?_,hB⟩
  intro c hc X hX ι _
  exact ⟨inferInstance, Peak.Interface.noArbitrage c.cat (h c.cat hc).2 X hX _
    (RingHom.id _) ι⟩

variable [Division] [TorsionData] {K d : Type}
  [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K] [Fintype d]

/-- Core interface: the Harbor is obtained from a ready, genuine
    environment. Uses Script and the pair comparison Seal. -/
public theorem harbor [TorsionLaws] [Code.Phases] [Code.InfiniteLaws]
    {R : Rates K} {χ : Chime K d} {L : LAND.Region}
    {E : Script.Environment (BigPole K) (d → GaussRat)} {b : Join.Piers (BigPole K)}
    (spec : Support) (pad : Formation) (sp : Spike.SealAPI) (script : Script.API)
    (hsafe : Safe L)
    (hm : ∀ p, b.mass p = Poles.width p)
    (hp : ∀ a, b.pin a = BigPole.pin K a)
    (hs : χ.Sound)
    (he : E.Ready L b χ.weight)
    (hg : E.Genuine R.catalog (R.mix χ) Pole.large) :
    Harbor R χ := by
  have eng : Engine solvent := spec solvent (fun ι _ _ _ h => h ι)
  have hseal := sp (E.setup b χ.weight) he.toValid he.witness
  have hh (r : ℝ) : b.pin (r • Pin.H) = Poles.strip r := by
    rw [hp,map_smul,← BigPole.poles_H,Poles.smul_H]
  have sc : Script.Scales χ.weight :=
    ⟨fun v => hs.wt_nonneg _, χ.weight_nsmul⟩
  intro w
  obtain ⟨W,hw,hb⟩ := script eng hsafe pad hm hh hp sc he hseal.upgrade w
  have hl : (Chart.little K).Respects Pole.large (Chart.ofPoles (BigPole K)) :=
    ⟨Pole.large_inf, BigPole.poles_width_large⟩
  refine ⟨W.restrictPole hl BigPole.H_large.symm,
    hb.restrictPole hl (fun _ => rfl), ?_⟩
  exact Catalog.panels_of_post W.excellent hl (hseal.post
    (fun a t => by rw [map_add,map_smul,Chart.little_H,← BigPole.H_large,Poles.smul_H]) hg hw)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pillar
