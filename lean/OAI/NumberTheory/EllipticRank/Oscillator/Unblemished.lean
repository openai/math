module
public import OAI.NumberTheory.EllipticRank.Oscillator.Zip
public import OAI.NumberTheory.EllipticRank.Oscillator.ReplayBook
public import OAI.NumberTheory.EllipticRank.Oscillator.Raw
public import OAI.NumberTheory.EllipticRank.Desk.Album

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

/-- Restriction of a fine cut. (Cf. `Outrigger` on further restricting.) -/
def Unblemished (u : z.rawDeck.Sub) : Prop :=
  ∃ U, z.main.FineCut U ∧ z.main.restrict U hiSlot.mu = u

private theorem one_dim : (z.main.V 1).dim = 1 := by rw [z.main.dim_V (by trop), Scale.res_one]

private theorem one_volume : (z.main.V 1).volumeUnit = 1 := by
  rw [HX.Obj.volumeUnit,z.one_dim,max_eq_left]
  rtrop

theorem rawDeck_dim : z.rawDeck.dim = z.main.G.res hiSlot.mu :=
  z.main.dim_V (by trop)

theorem rawDeck_volume : z.rawDeck.volumeUnit = z.rawDeck.dim := by
  apply HX.Obj.volumeUnit_eq
  rw [z.rawDeck_dim]
  rtrop

variable {c : XTR.Concert}

private theorem norm_adjust (a : z.main.G.R) :
    z.rawDeck.volumeUnit⁻¹ * (a * z.main.G.res hiSlot.mu) =
    (z.main.V 1).volumeUnit⁻¹ * a := by
  rw [z.one_volume, inv_one, one_mul, ← z.rawDeck_dim, ← z.rawDeck_volume, mul_comm a,
    ← mul_assoc, inv_mul_cancel₀ z.rawDeck.volumeUnit_pos.ne', one_mul]

/-- Replay via restriction of fine cuts. -/
def replayAlbum (d : Album z.main c) : XTR.Replay d.book z.rawDeck where
  cut t l a := z.main.restrict (d.side t l a) hiSlot.mu
  legal := by legal
  v := by rw [z.one_volume,z.one_dim]
  w := z.rawDeck_volume.symm
  dim t l a := by
    rw [← d.cut, (d.good t l a).dim_restrict (by trop)]
    exact z.norm_adjust _
  leak t l a u k b := by
    rw [← d.cut, ← d.cut, Station.restrict_leak (d.good ..) (d.good ..) (by trop) (by trop)]
    exact z.norm_adjust _

theorem transferredAlbum [Testable (XTR.Lane c.I XTR.lanes)] (d : Album z.main c) :
    ∃ b : c.Book z.rawDeck, ∀ t l a, z.Unblemished ((b.flag t l).cut a) :=
  ⟨(z.replayAlbum d).book, fun t l a => ⟨_,d.good t l a,rfl⟩⟩

end OAI.NumberTheory.RankCircuits.Archive
