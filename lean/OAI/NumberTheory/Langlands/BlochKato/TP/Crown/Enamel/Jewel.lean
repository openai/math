module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Orb
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Dawn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Routes
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CatalystAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.BeaconOpenAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Offers
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Carousel.Voyage
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.WalletAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.RegenAPI.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A2Law
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Response

/-!
# Jewel

Every mission with direct wind produces a request, via ticketing: A2 + Catalyst + Regen + Beacon.
Via supply, this yields production.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CX Stream Armor

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}
  {A : Aura K} {e : Court A.S} {S : Finset CMP.VPlace}

variable (K) in
structure Enamel : Prop where
  armor : A2Law
  wallet : WalletAPI K
  catalyst : CatalystAPI K
  regen : Regen.RegenAPI K
  beacon : BeaconOpenAPI K

variable [ArtinContact K] [PaletteAPI K] [Fabric.ForestTheorem]

theorem Enamel.request (kit : Enamel K) (receipt : Pixel.ReceiptAPI K)
    (wind : c.HasWind) (z : Zenith R c.χ A e) (tr : Routes c S) (a : Axes A.b)
    (f : Orb z.sound c.q S) :
    Request c a f := by
  obtain ⟨W, blow⟩ := wind
  let gx := f.fleet.game c.R c.n
  let active := fun i ↦ i ∈ a.J
  let X := z.sound.sky f.I
  let wt : Wind Unit := Wind.tate c.n
  have := kit.armor
  have := kit.wallet
  have := kit.catalyst
  have := kit.beacon
  have breeze : Breeze S W :=
    fun _ q ↦ blow.fair _ (tr.not_bad q)
  have gentle : Breeze S wt :=
    fun _ q ↦ tr.tate_blow.fair _ (tr.not_bad q)
  have x : gx.Right S X.spin W wt :=
    f.works.right tr.legal.sound tr.legal.lesser
      (fun _ q ↦ blow.xAt _ (tr.not_bad q))
      (fun _ q ↦ tr.tate_blow.xAt _ (tr.not_bad q))
  obtain ⟨gp, p2⟩ := A2Law.armory receipt e.ready A.T f.I tr.safe
    (W := W) (W' := wt) (V := c.R) (Routes.factor c)
    tr.effective_sound tr.tate_sound tr.sound
    (fun _ q ↦ blow.pAt _ (tr.not_bad q))
    (fun _ q ↦ tr.tate_blow.pAt _ (tr.not_bad q))
  refine Request.inlet z tr a f p2.archive_v p2.archive_t p2.right.league_t.glides
    x.league_t.glides (Carousel.voyage ?_)
  refine BeaconOpenAPI.openTicket (gp := gp) (gx := gx) (m := z.sound.dock p f.I) (active := active)
    A.panel_ok (z.sound.nation p f.I) p2.right x gentle
    ?_ ?_ tr.safe.arch f.long a.ne a.hu a.hz
  · exact CatalystAPI.mast A.panel_ok (z.sound.nation p f.I) tr.safe.arch f.long
      gp.r f.fleet c.effective (tr.legal.sound.twist _) blow.lesser
      ((Rotor.awake_twist_iff ..).mpr tr.legal.awake) W breeze
      p2.right.league_r p2.right.turns_r.toTraverses x.league_r x.turns_r.toTraverses
      _ (WalletAPI.valid z.sound.toShines f.I.alloySize)
      f.m f.polished.pays f.polished.copper f.guides
  · obtain ⟨g, m, bal, chord⟩ := z.bells
    refine kit.regen z.sound.toShines z.sound.toBindery bal e.L chord f.I.alloySize f.many
      breeze p2.right x ?_
    intro _ u ok
    exact ⟨p2.calm (ok.light_inks f.I Cart.empty),
      MUL.Fleet.Calm.game (f.calm _ (f.polished.inter u ok))
        tr.legal.sound tr.legal.lesser c.n⟩

theorem Enamel.manufacture [Arc.OpenSupplyAPI] (kit : Enamel K)
    (receipt : Pixel.ReceiptAPI K) :
    Production R where
  go wind := {
    go := by
      intro _ _ z _ tr a f d₀
      exact (kit.request receipt wind z tr a f).offer d₀
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
