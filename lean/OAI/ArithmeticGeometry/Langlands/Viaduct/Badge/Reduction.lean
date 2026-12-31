module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Stability
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Elevator
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Panel.Duet
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Chain
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Forklift
import OAI.NumberTheory.Langlands.ModelProperties
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Dancing

/-!
# Close the matching argument
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open scoped CardWarp
open Spin Mosaic WireSys

section Playback

variable {S : WireSys W} [S.Complete] {r : Word → ℝ}
variable (pk : Packs S.mass) (hz : Stitches S)
variable (rh : Rhythm r) (rh' : Rhythm (swapRate r))
include pk hz rh rh'

variable {b : Panel S}

/-- Late diagonal stages match. -/
lemma migrants (h : Arrives r b.ins) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ × ℕ in atTop, Rung S ε (b.P k.1 k.1) (b.P k.2 k.2) := by
  have x : Tendsto Prod.fst (atTop (α := ℕ × ℕ)) atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have y : Tendsto Prod.snd (atTop (α := ℕ × ℕ)) atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have a := Panel.match_rows x y x h pk hz rh _ (half_pos he)
  have a' := Panel.match_rows x y y (Panel.transposed h) pk hz rh' _ (half_pos he)
  filter_upwards [a, a'] with k g g'
  exact combine b.massR b.massC g g'

lemma winds_down (h : Arrives r b.ins) : Nonempty b.Fade := by
  choose u hu using fun n : ℕ =>
    eventually_atTop.1 (migrants pk hz rh rh' h ((1/2)^n) (by positivity))
  let i (n : ℕ) := n ⊔ (u n).1 ⊔ (u (n-1)).2
  apply b.playback pk i
  · exact tendsto_atTop_mono (fun n => le_sup_left.trans le_sup_left) tendsto_id
  · intro n
    apply hu n (i n, i (n+1))
    exact ⟨le_sup_right.trans le_sup_left, le_sup_right⟩

theorem sewn {L : WireSys W} (j : S.Emb L) : Settles j r := by
  intro p h g
  obtain ⟨b, a, t⟩ := panel pk h g
  obtain ⟨d⟩ := winds_down pk hz rh rh' a
  exact ⟨d.z, d.presents a, d.flickers t⟩

end Playback

/-- Internal stabilization. -/
theorem weave {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
    [LengthComplete D] {r : Word → ℝ} {L : WireSys D}
    (h : FlexPack D) (rh : Rhythm r) (rh' : Rhythm (swapRate r))
    (j : (whole D).Emb L) : Settles j r :=
  sewn h.packs h.stitch rh rh' j

theorem reduce [HasWireRealizations.{0}] [HasWireExtensions.{0}] : Stability := by
  intro W _ B L _ _ _ _ pack tr j r μ law
  obtain ⟨m⟩ := (inferInstance : Nonempty B.Model)
  obtain ⟨n⟩ := (inferInstance : Nonempty L.Model)
  obtain ⟨s, g⟩ := m.liftModel n j
  let a := forklift m n s tr g
  have gear : FlexPack m.cat := ⟨a.packs pack, inside m.dense (tr.compresses m.len_eq)⟩
  exact a.settles pack (weave gear (dancing law) (dancing (swap_law law)) _)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
