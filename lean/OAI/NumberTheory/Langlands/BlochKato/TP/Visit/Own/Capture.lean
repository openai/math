module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Recording
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Service
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra.Stand
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse

/-!
# Capture a recording

By the general Gait and Cascade theories, we obtain recordings
for the chosen batch size. Cascade applies because ensembles of
that size meet sparsity automatically.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open _root_.Filter Studio Scale Gait
set_option autoImplicit false

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {d : Desk K} {S : Finset (Place ℚ)}
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {B : Braid D dye}
  {T : TanShift D.E} {U : Zoom T.target}
  {R : Rates K} {I : Batch} {ℓ : LieQuotient K}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J}

local notation "radar" => rot.radar R S

theorem select : ∃ I : Batch, ∀ n, Fintype.card (I n) = n + 1 := by
  refine ⟨{ idx := fun n => Fin (n + 1)
            first := fun _ => 0
            small := ?_ }, fun n => Fintype.card_fin _⟩
  simp only [Fintype.card_fin]
  growth

private lemma small (size : ∀ n, Fintype.card (I n) = n + 1) : Concerto.small I := by
  unfold Concerto.small
  simp only [Nat.card_eq_fintype_card, size]
  growth

local notation "band" => d.orchestra B T radar
local notation "tempo" => d.tactus B T radar

theorem capture (size : ∀ n, Fintype.card (I n) = n + 1)
    (g : Gait.API R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ) (pl : d.Plays D S)
    {bat : Battery (W.aura (T.zoom U)) R ℓ S I}
    (s : (tempo).Service)
    (flow : ((band).pedal d (bat.fleet.roll rot) (d.emit B T U W R I)).Flowing tempo) :
    Recording d B T U rot bat where
  toJourney := g.journey ch sa pl B T U bat
  endorsed := B.endorsed T ch.equipped ch.ok
  performing := g.performing B T U W bat.a.toShines
  sees := pl.seats.symm ▸ ch.inf_mem
  size := size
  forest := g.forest
  palette := g.palette
  ready A := s.ready A 0.06
  test xy hx hy dr rows :=
    (s.forward flow).perform (η := 0.06) ((d.concerto B T radar).sparse (small size) _)
      rows (((band).drive_iff d).mpr ⟨xy, dr⟩) hx hy
      (dr.valid.mono fun _ v => ⟨xy, v.allowed⟩)

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
