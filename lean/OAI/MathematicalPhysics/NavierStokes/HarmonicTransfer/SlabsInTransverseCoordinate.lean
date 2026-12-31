module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField

/-!
# Slabs in a transverse coordinate

Generic intervals with margins. The dom is the fields' domain; it
includes collars beyond the actual endpoints. In the layered models,
one such interval handles an indexing coordinate (fine grid spaced η);
another the local coordinate of a strip within the cell; yet another
runs across the full layer. Compare Paper II (labels A14.2 and A16.4).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set

variable [Scale]

/-- Configuration for an active radial axis (a single slab).
`lo` and `hi` give the integration range, `margin` its ultrametric thickening
for regular extensions (the actual domain of the fields), and `radius` the cap
for derivative estimates. -/
structure Band where
  lo : 𝓡
  hi : 𝓡
  margin : ℝ
  radius : ℝ
  lo_le : lo ≤ hi
  norm_lo : ‖lo‖ ≤ 1
  norm_hi : ‖hi‖ ≤ 1
  radius_pos : 0 < radius
  radius_le : radius ≤ margin
  margin_lt : margin < 1

namespace Band

variable (b : Band)

lemma radius_lt : b.radius < 1 := b.radius_le.trans_lt b.margin_lt
lemma margin_pos : 0 < b.margin := b.radius_pos.trans_le b.radius_le

def dom := Tile.loosened b.lo b.hi b.margin

lemma mem_dom {y} :
    y ∈ b.dom ↔ ∃ z ∈ Icc b.lo b.hi, ‖y - z‖ ≤ b.margin := Iff.rfl

lemma Icc_dom : Icc b.lo b.hi ⊆ b.dom := Tile.loosened.sub b.margin_pos.le

lemma uIcc_dom : uIcc b.lo b.hi ⊆ b.dom := by
  rw [uIcc_of_le b.lo_le]
  exact b.Icc_dom

lemma lo_mem : b.lo ∈ b.dom := b.Icc_dom ⟨le_rfl, b.lo_le⟩

lemma hi_mem : b.hi ∈ b.dom := b.Icc_dom ⟨b.lo_le, le_rfl⟩

lemma move_mem {y y'} (hy : y ∈ b.dom) (h : ‖y' - y‖ ≤ b.margin) : y' ∈ b.dom :=
  Tile.loosened.shift hy h

lemma add_mem {y z} (hy : y ∈ b.dom) (hz : ‖z‖ ≤ b.margin) : y + z ∈ b.dom :=
  b.move_mem hy (by simpa using hz)

lemma norm_le {y} (hy : y ∈ b.dom) : ‖y‖ ≤ 1 :=
  Tile.loosened.norm_le hy b.norm_lo b.norm_hi b.margin_lt.le

lemma ordConnected : b.dom.OrdConnected := Tile.loosened.ordConnected

/-- Vertical axis. -/
def tile : Tile 𝓡 :=
  { Tile.onIcc _ _ _ _ b.lo_le b.radius_pos b.radius_le with dom := b.dom }

lemma isOpen_dom : IsOpen b.dom := b.tile.isOpen

@[simp] theorem tile_dom : b.tile.dom = b.dom := rfl
@[simp] theorem mem_tile_cap {v} : v ∈ b.tile.cap ↔ ‖v‖ ≤ b.radius := Iff.rfl

def len := b.hi - b.lo

theorem len_nonneg : 0 ≤ b.len := sub_nonneg.mpr b.lo_le

theorem diam {l r : 𝓡} (hl : l ∈ b.dom) (hr : r ∈ b.dom) : ‖r - l‖ ≤ 1 :=
  um_sub (b.norm_le hr) (b.norm_le hl)

theorem norm_len : ‖b.len‖ ≤ 1 := b.diam b.lo_mem b.hi_mem

/-- Collar of the boundary. -/
def rims : Set 𝓡 := {x | ‖x - b.lo‖ ≤ b.margin ∨ ‖x - b.hi‖ ≤ b.margin}

lemma lo_rim : b.lo ∈ b.rims := .inl (by simpa using b.margin_pos.le)
lemma hi_rim : b.hi ∈ b.rims := .inr (by simpa using b.margin_pos.le)

lemma move_rim {x y} (hx : x ∈ b.rims) (h : ‖y - x‖ ≤ b.margin) : y ∈ b.rims :=
  Or.imp (um_trans h) (um_trans h) hx

lemma open_rim : IsOpen b.rims :=
  (clopen_of_stable b.margin_pos (fun _ _ hx h => b.move_rim hx h.le)).isOpen

lemma rims_subset : b.rims ⊆ b.dom :=
  fun _ h => Or.elim h (b.move_mem b.lo_mem) (b.move_mem b.hi_mem)

lemma rimsOr {b : Band} {x} (hx : x ∈ b.dom) : x ∈ b.rims ∨ x ∈ Ioo b.lo b.hi := by
  rcases le_or_gt x b.lo with h | h
  · exact .inl (.inl (Tile.loosened.left hx le_rfl h))
  rcases le_or_gt b.hi x with k | k
  · exact .inl (.inr (Tile.loosened.right hx le_rfl k))
  exact .inr ⟨h, k⟩

end Band
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
