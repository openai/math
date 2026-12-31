module

public import OAI.NumberTheory.Langlands.BlochKato.OrderRat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.March
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Provisions
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Festival

/-!
# March from adiabatic comparison

Using that comparison and the common provisions, obtain the equality
of orders and availability of matching trial data. This is input to
further reconstruction results.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio Crown _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [PeriodRings] [LocalWDData]
  [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]

theorem Provisions.march {R : Rates K} [R.Valid] {H : HilbRep (TimeGroup K)}
    (prov : Provisions R H)
    (upper : RatWith (· ≤ ·))
    (fest : ∀ {i : Unit} [e : Epoch i], FestivalAPI (epoch := e) R)
    (ex : ∀ {i : Unit} [e : Epoch i], Mikado.ExhibitionAPI (epoch := e)) :
    March R H := by
  refine ⟨prov.toAtmosphere, ?_⟩
  intro p _ ι V g s wt
  obtain ⟨D, J, d, _, _, _, _, _, _, _, _, n, _, U, c, W, t, u, r,
      h, ⟨C, k⟩, hd⟩ :=
    prov.find ι V g s wt (upper g s wt)
  have f := h.festal
  have hf {i : Unit} [e : Epoch i] :=
    (fest (e := e)).holds hd (k.orbiter prov.toPowered) f
  refine ⟨D, J, d, _, inferInstance, inferInstance, _, inferInstance,
    inferInstance, _, inferInstance, n, inferInstance, U, c, W, t, u, r, h, ?_, ⟨C, k⟩, ?_⟩
  · let := Epoch.standard
    rw [h.analytic, h.earned hf.1]
  · intro i e A z hz
    obtain ⟨ht, trial⟩ := hf
    obtain ⟨⟨a₀⟩, good⟩ := trial.trials hz
    refine ⟨⟨a₀⟩, ?_⟩
    filter_upwards [good, ex f.legal _ _ _ _ f.two f.other f.tRel f.cRel f.ok f.flutters
      f.plus ht hz]
    rintro S ⟨tr, s, orb, dress, j⟩ showAll
    refine ⟨tr, s, orb, dress, ?_⟩
    intro orb dress
    have jub := (j a₀).2 orb dress
    exact ⟨jub, fun a => showAll tr s a (j a).1 orb dress (jub.triumph a)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
