module

public import OAI.NumberTheory.HeckeWeil.AR.Register
public import OAI.NumberTheory.HeckeWeil.AR.Shift

/-!
# Tiles

Tiles are specialization (`IsSpec S`) with **both** endpoints of the
window explicit, and help keep formulas about specialization simple.
We also treat partial specialization (on rational cuts).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR

variable {L X : Type*}

section
variable [Axis X]

/-- Tile on `[a,b]` attached to a cut `x`. Reduces to the anchor at
the **left** endpoint if `b ≤ a` (same convention as `clip`). -/
def tile (S : L → ℝ → X) (a b : ℝ) (x : L) : X :=
  shift (S x (b - a)) a

lemma tile_zero (S : L → ℝ → X) (b : ℝ) (x : L) :
    tile S 0 b x = S x b := by
  rw [tile, sub_zero, shift_zero]

lemma shift_tile (S : L → ℝ → X) (a b : ℝ) (x : L) (s : ℝ) :
    shift (tile S a b x) s = tile S (a + s) (b + s) x := by
  rw [tile, shift_shift, tile, add_sub_add_right_eq_sub]

end

variable [RankLat L] [ShiftLat X] {S : L → ℝ → X} {P : L → Prop}

/-- Partial specialization; restricts the `IsSpec` laws to a domain `P`. -/
structure IsSpecOn (S : L → ℝ → X) (P : L → Prop) : Prop where
  rate : Axis.rate X = total L
  good_bot : P ⊥
  good_top : P ⊤
  nonpos {x : L} (hx : P x) {t : ℝ} (ht : t ≤ 0) : S x t = 0
  mono {x y : L} (hx : P x) (hy : P y) (h : x ≤ y) (t : ℝ) : S x t ≤ S y t
  bot (t : ℝ) : S ⊥ t = 0
  top {t : ℝ} (ht : 0 ≤ t) : S ⊤ t = anchor t
  len {x : L} (hx : P x) {t : ℝ} (ht : 0 ≤ t) : AR.len (S x t) = t * AR.len x
  inf_anchor {x : L} (hx : P x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S x t ⊓ anchor s = S x s
  sup_anchor {x : L} (hx : P x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S x t ⊔ anchor s = shift (S x (t - s)) s

lemma IsSpec.on_all (h : IsSpec S) : IsSpecOn S (fun _ => True) where
  rate := h.rate
  good_bot := trivial
  good_top := trivial
  nonpos _ := h.nonpos _
  mono _ _ := h.mono
  bot := h.bot
  top := h.top
  len _ := h.len _
  inf_anchor _ := h.inf_anchor _
  sup_anchor _ := h.sup_anchor _

lemma IsSpecOn.all (h : IsSpecOn S (fun _ => True)) : IsSpec S where
  rate := h.rate
  nonpos _ := h.nonpos trivial
  mono := h.mono trivial trivial
  bot := h.bot
  top := h.top
  len _ := h.len trivial
  inf_anchor _ := h.inf_anchor trivial
  sup_anchor _ := h.sup_anchor trivial

variable {x y : L} {a b c d : ℝ}

namespace IsSpecOn

variable (h : IsSpecOn S P)
include h

lemma tile_of_le (hx : P x) (hab : b ≤ a) : tile S a b x = anchor a := by
  rw [tile, h.nonpos hx (sub_nonpos.mpr hab)]
  rfl

lemma tile_self (hx : P x) (a : ℝ) : tile S a a x = anchor a :=
  h.tile_of_le hx le_rfl

lemma tile_bot (a b : ℝ) : tile S a b ⊥ = anchor a := by
  rw [tile, h.bot]
  rfl

lemma tile_top (hab : a ≤ b) : tile S a b ⊤ = anchor b := by
  rw [tile, h.top (sub_nonneg.mpr hab), shift_anchor, sub_add_cancel]

lemma len_tile (hx : P x) (hab : a ≤ b) :
    AR.len (tile S a b x) = (b - a) * AR.len x + total L * a := by
  rw [tile, len_shift, h.rate, h.len hx (sub_nonneg.mpr hab)]

lemma tile_le_tile (hx : P x) (hy : P y) (hxy : x ≤ y) (a b : ℝ) :
    tile S a b x ≤ tile S a b y :=
  shift_mono _ (h.mono hx hy hxy _)

lemma anchor_le_tile (hx : P x) (a b : ℝ) :
    anchor a ≤ tile S a b x :=
  (h.tile_bot a b).ge.trans (h.tile_le_tile h.good_bot hx bot_le ..)

lemma tile_le_anchor (hx : P x) (hab : a ≤ b) :
    tile S a b x ≤ anchor b :=
  (h.tile_le_tile hx h.good_top le_top a b).trans (h.tile_top hab).le

lemma inCap_tile (hx : P x) (hab : a ≤ b) :
    InCap a b (tile S a b x) :=
  ⟨h.anchor_le_tile hx .., h.tile_le_anchor hx hab⟩

lemma capped_tile (hx : P x) (a b : ℝ) : Capped (tile S a b x) := by
  rcases le_total a b with hab | hba
  · exact (h.inCap_tile hx hab).capped
  · rw [h.tile_of_le hx hba]
    exact capped_anchor _

lemma tile_inf_anchor (hx : P x) (hac : a ≤ c) (hcb : c ≤ b) :
    tile S a b x ⊓ anchor c = tile S a c x := by
  rw [tile, show (anchor c : X) = shift (anchor (c - a)) a by
    rw [shift_anchor, sub_add_cancel], ← shift_inf,
    h.inf_anchor hx (sub_nonneg.mpr hac) (sub_le_sub_right hcb a)]
  rfl

lemma tile_mono_right (hx : P x) (hbd : b ≤ d) :
    tile S a b x ≤ tile S a d x := by
  rcases le_total a b with hab | hba
  · exact (h.tile_inf_anchor hx hab hbd).ge.trans inf_le_left
  rw [h.tile_of_le hx hba]
  exact h.anchor_le_tile hx ..

lemma tile_le_anchor' (hx : P x) (hac : a ≤ c) (hbc : b ≤ c) :
    tile S a b x ≤ anchor c :=
  (h.tile_mono_right hx hbc).trans (h.tile_le_anchor hx hac)

lemma tile_sup_anchor (hx : P x) (hac : a ≤ c) :
    tile S a b x ⊔ anchor c = tile S c b x := by
  rcases le_total b c with hbc | hcb
  · rw [sup_eq_right.mpr (h.tile_le_anchor' hx hac hbc), h.tile_of_le hx hbc]
  rw [tile, show (anchor c : X) = shift (anchor (c - a)) a by
    rw [shift_anchor, sub_add_cancel], ← shift_sup,
    h.sup_anchor hx (sub_nonneg.mpr hac) (sub_le_sub_right hcb a),
    shift_shift, sub_add_cancel, sub_sub_sub_cancel_right]
  rfl

lemma tile_mono_left (hx : P x) (hac : a ≤ c) :
    tile S a b x ≤ tile S c b x :=
  le_sup_left.trans (h.tile_sup_anchor hx hac).le

lemma tile_mono (hx : P x) (hy : P y) (hac : a ≤ c) (hbd : b ≤ d) (hxy : x ≤ y) :
    tile S a b x ≤ tile S c d y :=
  (h.tile_mono_left hx hac).trans ((h.tile_mono_right hx hbd).trans (h.tile_le_tile hx hy hxy ..))

lemma clip_tile (hx : P x) (hac : a ≤ c) (hdb : d ≤ b) :
    clip (tile S a b x) c d = tile S c d x := by
  rcases le_total d c with hdc | hcd
  · rw [clip_of_le _ hdc, h.tile_of_le hx hdc]
  rw [clip, h.tile_inf_anchor hx (hac.trans hcd) hdb, h.tile_sup_anchor hx hac]

end IsSpecOn

namespace IsSpec

variable (h : IsSpec S)
include h

lemma tile_of_le (x : L) (hab : b ≤ a) : tile S a b x = anchor a :=
  h.on_all.tile_of_le (x := x) trivial hab

lemma tile_self (x : L) (a : ℝ) : tile S a a x = anchor a :=
  h.on_all.tile_self (x := x) trivial a

lemma tile_bot (a b : ℝ) : tile S a b ⊥ = anchor a :=
  h.on_all.tile_bot a b

lemma tile_top (hab : a ≤ b) : tile S a b ⊤ = anchor b :=
  h.on_all.tile_top hab

lemma len_tile (x : L) (hab : a ≤ b) :
    AR.len (tile S a b x) = (b - a) * AR.len x + total L * a :=
  h.on_all.len_tile (x := x) trivial hab

lemma tile_le_tile (hxy : x ≤ y) (a b : ℝ) :
    tile S a b x ≤ tile S a b y :=
  h.on_all.tile_le_tile (x := x) trivial trivial hxy a b

lemma anchor_le_tile (x : L) (a b : ℝ) :
    anchor a ≤ tile S a b x :=
  h.on_all.anchor_le_tile (x := x) trivial a b

lemma tile_le_anchor (x : L) (hab : a ≤ b) :
    tile S a b x ≤ anchor b :=
  h.on_all.tile_le_anchor (x := x) trivial hab

lemma inCap_tile (x : L) (hab : a ≤ b) :
    InCap a b (tile S a b x) :=
  h.on_all.inCap_tile (x := x) trivial hab

lemma capped_tile (x : L) (a b : ℝ) : Capped (tile S a b x) :=
  h.on_all.capped_tile (x := x) trivial a b

lemma tile_inf_anchor (x : L) (hac : a ≤ c) (hcb : c ≤ b) :
    tile S a b x ⊓ anchor c = tile S a c x :=
  h.on_all.tile_inf_anchor (x := x) trivial hac hcb

lemma tile_mono_right (x : L) (hbd : b ≤ d) :
    tile S a b x ≤ tile S a d x :=
  h.on_all.tile_mono_right (x := x) trivial hbd

lemma tile_le_anchor' (x : L) (hac : a ≤ c) (hbc : b ≤ c) :
    tile S a b x ≤ anchor c :=
  h.on_all.tile_le_anchor' (x := x) trivial hac hbc

lemma tile_sup_anchor (x : L) (hac : a ≤ c) :
    tile S a b x ⊔ anchor c = tile S c b x :=
  h.on_all.tile_sup_anchor (x := x) trivial hac

lemma tile_mono_left (x : L) (hac : a ≤ c) :
    tile S a b x ≤ tile S c b x :=
  h.on_all.tile_mono_left (x := x) trivial hac

lemma tile_mono (hac : a ≤ c) (hbd : b ≤ d) (hxy : x ≤ y) :
    tile S a b x ≤ tile S c d y :=
  h.on_all.tile_mono (x := x) trivial trivial hac hbd hxy

lemma clip_tile (x : L) (hac : a ≤ c) (hdb : d ≤ b) :
    clip (tile S a b x) c d = tile S c d x :=
  h.on_all.clip_tile (x := x) trivial hac hdb

end IsSpec
end OAI.NumberTheory.HeckeWeil.AR
