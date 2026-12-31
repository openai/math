module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Raw

/-!
# Gap estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

variable {μ : Type} {u : Ultrafilter ℕ} {X Y Z T : Word μ u}
variable (hu : (u : Filter ℕ) ≤ atTop) (F : GField)

lemma gapW_nonneg (hx : Fits X) (Y) : 0 ≤ gapW F X Y :=
  sub_nonneg.mpr (rate_mono F hx inf_le_left)

lemma gapW_le_rate (hx : Fits X) (Y) : gapW F X Y ≤ rate F X :=
  sub_le_self _ (rate_nonneg F (hx.mono inf_le_left))

lemma gapW_of_le (h : X ≤ Y) : gapW F X Y = 0 := by rw [gapW, inf_of_le_left h, sub_self]

lemma gapW_self (X : Word μ u) : gapW F X X = 0 := gapW_of_le F le_rfl

lemma gapW_bot (X : Word μ u) : gapW F X ⊥ = rate F X := by
  rw [gapW, inf_bot_eq, rate_bot, sub_zero]

lemma gapW_anti (hx : Fits X) (h : Y ≤ Z) : gapW F X Z ≤ gapW F X Y :=
  sub_le_sub_left (rate_mono F (hx.mono inf_le_left) (inf_le_inf le_rfl h)) _

lemma sub_rate_le_gapW (X) (hy : Fits Y) : rate F X - rate F Y ≤ gapW F X Y :=
  sub_le_sub_left (rate_mono F hy inf_le_right) _

lemma gapW_le_distW (X) (hy : Fits Y) : gapW F X Y ≤ distW F X Y :=
  le_add_of_nonneg_right (gapW_nonneg F hy X)

lemma distW_nonneg (hx : Fits X) (hy : Fits Y) : 0 ≤ distW F X Y :=
  add_nonneg (gapW_nonneg _ hx Y) (gapW_nonneg _ hy X)

lemma distW_self (X : Word μ u) : distW F X X = 0 := by rw [distW, gapW_self, zero_add]
lemma distW_comm (X Y : Word μ u) : distW F X Y = distW F Y X := add_comm ..

lemma distW_of_le (h : X ≤ Y) : distW F X Y = rate F Y - rate F X := by
  rw [distW, gapW_of_le _ h, zero_add, gapW, inf_of_le_right h]

include hu

lemma gapW_eq (hx : Legal X) (hy : Legal Y) :
    gapW F X Y = rate F (X ⊔ Y) - rate F Y := by
  unfold gapW
  linarith [rate_modular F hu hx hy]

lemma gapW_mono (hx : Legal X) (hy : Legal Y) (hz : Legal Z) (h : X ≤ Y) :
    gapW F X Z ≤ gapW F Y Z := by
  rw [gapW_eq hu F hx hz, gapW_eq hu F hy hz]
  exact sub_le_sub (rate_mono F (hy.sup hu hz).fits (sup_le_sup h le_rfl)) le_rfl

lemma gapW_triangle (hx : Legal X) (hy : Legal Y) (hz : Legal Z) :
    gapW F X Z ≤ gapW F X Y + gapW F Y Z := by
  have h₁ := gapW_anti F hx.fits (inf_le_right (a := Y) (b := Z))
  have h₂ := gapW_mono hu F (hx.inf hy) hy hz inf_le_right
  unfold gapW at h₁ h₂ ⊢
  rw [inf_assoc] at h₂
  linarith


lemma distW_triangle (hx : Legal X) (hy : Legal Y) (hz : Legal Z) :
    distW F X Z ≤ distW F X Y + distW F Y Z := by
  unfold distW
  linarith [gapW_triangle hu F hx hy hz, gapW_triangle hu F hz hy hx]

lemma gapW_diff (hx : Legal X) (hy : Legal Y) (hz : Legal Z) (ht : Legal T) :
    gapW F X Y - gapW F Z T ≤ gapW F X Z + gapW F T Y := by
  linarith [gapW_triangle hu F hx hz hy, gapW_triangle hu F hz ht hy]

lemma abs_gapW_diff (hx : Legal X) (hy : Legal Y) (hz : Legal Z) (ht : Legal T) :
    |gapW F X Y - gapW F Z T| ≤ distW F X Z + distW F Y T := by
  apply abs_sub_le_iff.mpr
  constructor
  · rw [distW_comm F Y T]
    exact (gapW_diff hu F hx hy hz ht).trans
      (add_le_add (gapW_le_distW _ _ hz.fits) (gapW_le_distW _ _ hy.fits))
  · rw [distW_comm F X Z]
    exact (gapW_diff hu F hz ht hx hy).trans
      (add_le_add (gapW_le_distW _ _ hx.fits) (gapW_le_distW _ _ ht.fits))

lemma gapW_inf_left (hx : Legal X) (hy : Legal Y) (hz : Legal Z) :
    gapW F (X ⊓ Y) (X ⊓ Z) ≤ gapW F Y Z := by
  convert gapW_mono hu F (hx.inf hy) hy hz inf_le_right using 1
  unfold gapW
  rw [← inf_assoc, inf_eq_left.mpr (inf_le_left (b := Y))]


lemma gapW_inf (hx : Legal X) (hy : Legal Y) (hz : Legal Z) (ht : Legal T) :
    gapW F (X ⊓ Y) (Z ⊓ T) ≤ gapW F X Z + gapW F Y T := by
  refine (gapW_triangle hu F (hx.inf hy) (hz.inf hy) (hz.inf ht)).trans
    (add_le_add ?_ (gapW_inf_left hu F hz hy ht))
  rw [inf_comm X, inf_comm Z]
  exact gapW_inf_left hu F hy hx hz

lemma distW_inf (hx : Legal X) (hy : Legal Y) (hz : Legal Z) (ht : Legal T) :
    distW F (X ⊓ Y) (Z ⊓ T) ≤ distW F X Z + distW F Y T := by
  unfold distW
  linarith [gapW_inf hu F hx hy hz ht, gapW_inf hu F hz ht hx hy]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
