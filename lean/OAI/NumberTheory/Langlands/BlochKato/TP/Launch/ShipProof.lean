module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Cargo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JetAPI.JetAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.SeamAPI.SeamAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.SlotAPI.SlotAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Aquifer
import OAI.NumberTheory.Langlands.BlochKato.TP.Drench
import OAI.NumberTheory.Langlands.BlochKato.TP.LaunchSquare
import OAI.NumberTheory.Langlands.BlochKato.TP.Triangular
import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Algebra

/-!
# Shipping the cargo

Takes inputs at three stages
(Ready + Panels, Timber, Timber + Creek).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Pad Local ED Code Cap Y

public theorem ship_via
    [Division] [TorsionData] [Phases] [Quartic] [QuarticLaws] [Package]
    [HaveEdgeGeometry] [RadAPI] [SeamAPI] [SlotAPI]
    [JetAPI] [HaveFixtures]
    {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K] [Fintype d]
    (R : Rates K) [R.Valid] (χ : Chime K d)
    (mark : Light.MarkAPI R)
    (ghost : Light.GhostAPI R)
    (raw : ∀ w (W : World (Chart.little K) w χ.weight),
      Ready R χ w W →
      R.catalog.Panels (Chart.little K) w W.B W.E χ.weight W.m (R.mix χ) →
      Assembly R χ w W ∧ Refines W ∧ (W.B.dye W.E w).Sculpt R)
    (finite : ∀ w W, Timber R χ w W →
      (W.B.cadre W.E w).Ibex (W.B.dye W.E w) (W.B.resin W.E w))
    (concert : ∀ w W, Timber R χ w W →
      let D := W.B.cadre W.E w
      let p := W.B.dye W.E w
      D.Creek p →
      Nonempty (Hymn D (D.weave p) (W.B.ember W.E w) χ R) ∧ D.Scions p (W.B.resin W.E w))
    {X : Extra K} (cargo : Cargo R χ X) :
    Payload R χ X := by
  -- As in launchVia, get a World at rendered widths.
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
  let D := W.B.cadre W.E w
  have eqp : D.Equipped R :=
    ⟨rendered, W.B.cadre_vertical _ _ W.excellent.radial.closed, h.rect⟩
  obtain ⟨P, feasible, fast, compensates⟩ := packets
  obtain ⟨L, fixture⟩ := HaveFixtures.get eqp feasible fast compensates

  -- Finite gauges and creek
  let p := W.B.dye W.E w
  obtain ⟨assembly, refines, sculpt⟩ := raw w W h panels
  have timber : Timber R χ w W :=
    ⟨h, billed, panels, eqp, mark, ghost, assembly, refines, sculpt⟩
  have ibex := finite w W timber
  have cur := ibex.creek eqp
  obtain ⟨hymn, old⟩ := concert w W timber cur

  -- Wire upgraded gauges back into finite-modulus estimates
  obtain ⟨B, he, scions, i, c, pours⟩ := ibex.braid eqp assembly.oil old
  have ok := Cadre.weave_ok eqp assembly.ok pours
  have face := Cadre.weave_face cur eqp ghost sculpt
  have sc : D.Scions (D.weave p) B.sm := by rw [he]; exact scions
  have skein : Skein R χ w W B := ⟨timber, ibex, cur, ok, face, he, sc⟩
  have song : Nonempty (Song B χ R) := by rw [Song, he]; exact hymn
  obtain ⟨S⟩ := song
  obtain ⟨G, g, works, early⟩ :=
    JetAPI.early W.excellent rfl rfl billed p (fun _ _ _ _ => rfl)
  exact ⟨⟨D, D.weave p, ⟨P, L⟩, fixture, ok, face, G, g, works,
    Cadre.weave_balanced cur early, B, sc, S,
    fun d m _ => by rw [he]; exact ibex.all_sm d m⟩, cargo w W B skein⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
