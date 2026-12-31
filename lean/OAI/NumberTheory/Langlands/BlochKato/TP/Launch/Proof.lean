module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Orbiter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Harbor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Dye
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JetAPI.JetAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.SeamAPI.SeamAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.SlotAPI.SlotAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
import OAI.NumberTheory.Langlands.BlochKato.TP.LaunchSquare
import OAI.NumberTheory.Langlands.BlochKato.TP.Triangular
import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Algebra

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Pad Local ED Code Cap Y

theorem launchVia
    [Division] [TorsionData] [Phases] [Quartic] [Package]
    [HaveEdgeGeometry] [RadAPI] [SeamAPI] [SlotAPI]
    [JetAPI] [HaveFixtures]
    (complete : Point.Completion)
    {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
    [Fintype d]
    (R : Rates K) [R.Valid] (χ : Chime K d)
    (glow : ∀ w (W : World (Chart.little K) w χ.weight), Ready R χ w W →
      let p := W.B.dye W.E w
      p.OK ∧ Fuse (W.B.cadre W.E w) p χ R ∧ p.Face R) :
    χ.Sound → χ.Spare →
    (∃ P : Packets K, P.Feasible R ∧ P.Fast ∧ P.Compensates) →
    Harbor R χ → Orbiter R χ := by
  intro sound spare packets harbor
  classical
  obtain ⟨b, pos, small, rendered⟩ := exists_rendered
  let w : Widths := ⟨b, aperture, pos, aperture_pos⟩
  obtain ⟨W, billed, panels⟩ := harbor w
  have : W.B.Scalar :=
    ⟨fun x => (W.scroll.scalar x).1, fun x => (W.scroll.scalar x).2.2⟩
  have : SMulCommClass K0 W.E.R W.R :=
    W.B.commutes_of_scalar W.E fun z x => (W.scroll.scalar x).2.1 z
  have h : Ready R χ w W := by
    refine ready sound spare rendered small rfl R.triangular W ?_ ?_
    · exact SeamAPI.gallery W.excellent R.triangular rfl panels.panes
    · exact SlotAPI.exhibit W.excellent (Chart.little_H_nonneg _)
        (Chart.little_twins _) (fun _ => sound.wt_nonneg _) W.scroll rfl R.triangular panels
  obtain ⟨ok, fuse, face⟩ := glow w W h

  let D := W.B.cadre W.E w
  have eqp : D.Equipped R :=
    ⟨rendered, W.B.cadre_vertical _ _ W.excellent.radial.closed, h.rect⟩
  obtain ⟨P, feasible, fast, compensates⟩ := packets
  obtain ⟨L, fixture⟩ := HaveFixtures.get eqp feasible fast compensates
  have : Nonempty (Scale.Zoom D.E) :=
    complete _ _ _ _ (fun _ => (Scale.weight_pos _).ne') Scale.weight_ne_top
  obtain ⟨T⟩ := this
  let A : Aura K := ⟨D, P, L, W.B.dye W.E w, T⟩
  refine ⟨A, ⟨⟨fixture, ok⟩, fuse, face⟩, ?_⟩
  exact JetAPI.obtain_all W.excellent rfl rfl billed A.dye (fun _ _ _ _ => rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
