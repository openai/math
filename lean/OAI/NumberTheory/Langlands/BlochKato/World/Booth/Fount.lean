module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Lake
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Buoyant
import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.FilmTile

/-!
# Spring construction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section ArithmeticIntersections Packet Mark

open Square Viewer MarkerBridge

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

omit [LMS.CompletionTheory] in
private theorem twitch : b.Twitch i := by
  have m : W.slots.Mobile := by
    intro g P f
    apply W.fresh.emb.injective
    exact (W.stage.slot_smul g P _).symm
  exact ⟨b.viewer.smul_bar, b.viewer.smul_triangle i m⟩

variable [Cart.WindowAPI] [Scope.SunAPI] [BT.AptAPI.{0}] [Scope.RoomAPI]
variable [LMS.JTheory.{0}]

section
variable [Fam.BasicAPI]

omit [Scope.SunAPI] [BT.AptAPI] [Scope.RoomAPI] [LMS.JTheory] in
theorem makeFleets (l : b.Lit h) (t : b.Pasture i p R) : Fleets b i p h R :=
  Cruise.fleets ⟨l,t⟩ twitch

theorem Fleets.spring (c : Fleets b i p h R) : Pasture.Spring b i p R h where
  far := c.farOK c.small_valid c.small_eq
  paired hx := c.paired (by rwa [← c.small_eq])
  symm := by
    simp only [c.small_eq]
    intro x hx z a g
    exact (c.moored_sym g ⟨hx,a⟩).2
  tensor := by
    simp only [c.small_eq]
    intro x y hx hy z w a f d
    rw [c.tensor_eq hx hy d]
    exact (c.poolPair ⟨hx,a⟩ ⟨hy,f⟩ d).2
  zero := c.zero
  wet_slot := by
    intro P f hp cf w u d
    rw [wet_iff_buoyant c.water_eq]
    exact c.buoyant_slot P hp cf w u d
  wet_sup fa fb hw := by
    simp only [wet_iff_buoyant c.water_eq]
    exact c.buoyant_sup fa fb hw
  project := by rw [c.water_eq]; exact c.pond_project
  isGeoProj := by rw [c.water_eq]; exact c.pond_stable.proj

end

omit [HaveMarker] [LMS.CompletionTheory] in
theorem pastureAux : PastureAPI where
  spring := by
    intros
    exact (makeFleets ‹_› ‹_›).spring

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
