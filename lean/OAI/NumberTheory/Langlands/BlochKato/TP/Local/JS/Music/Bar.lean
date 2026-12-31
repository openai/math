module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Travel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Sticks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Sizes
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile.TileRank

/-!
# A bar of music: paired sticks at a contact
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

namespace Music
open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} {s : Scene p F}
  (m : Music s)
open _root_.NumberField
variable {e : Seam K} (he : s.zone e) (d : Paint K) {t : ℝ} (ht : 0 ≤ t)

/-- One stick at a contact, i.e., pen operations at a tile of a focused axis,
commuting with the local combined scalar action. -/
def stick {i : ℕ} (T : Tile)
    (h : Focus F (tack K i) (⊤ : Spot p) (s.window e t)) :
    Stick Intpt (s.run he d ht) T where
  pen := m.stroke h d
  laws := m.pens h d
  comm z n := m.run_comm he ht d h T.x n z

/-- A bar: pair of sticks with prescribed centers.
We use all centers paired by a given Galois element σ.
Fine tile: width 1/4 of coarse. -/
def bar (T : Tile) {L : GField} (σ : L.G) :
    Sticks Intpt (s.run he d ht) (fine T) (𝓞 L) where
  x := m.stick he d ht (fine T) (s.here he ht).left
  y := m.stick he d ht (fine T) (s.here he ht).right
  cross a b := m.commute s.ne _ _ d T.x T.x a b
  ax := xpt σ
  ay := ypt

theorem bar_read (T : Tile) {L : GField} (σ : L.G) (a : 𝓞 L) :
    (m.bar he d ht T σ).read a = m.now he d ht (ask T σ a) :=
  rfl

/-- Coarse sample rank on any scalar mask. -/
theorem sample_rk (T : Tile) (finite : E.length (s.V e d t) ≠ ⊤) (z : DuoLight p) (i : ℕ) :
    (T.count : ℝ)^2 *
      E.rk (m.now he d ht (sample T i) * s.run he d ht z : Module.End E.R (s.V e d t))
      = E.rk (s.run he d ht z) := by
  let u := m.stick he d ht T (s.here he ht).left
  let v := m.stick he d ht T (s.here he ht).right
  have comm : Commute (m.now he d ht (sample T i)) (s.run he d ht z) :=
    .mul_left (u.read_comm i z) (v.read_comm i z)
  rw [comm.eq]
  exact T.rk_pair u.laws v.laws (fun _ _ => m.commute s.ne _ _ _ _ _ _ _) _
    (fun a => (u.comm z a).symm) (fun b => (v.comm z b).symm) i i finite

end Music
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
