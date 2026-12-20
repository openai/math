module

public import OAI.NumberTheory.BSD.C03.Tiles.Wall
public import OAI.NumberTheory.BSD.C03.Charge
public import OAI.NumberTheory.BSD.C03.Form.Sub
import OAI.NumberTheory.BSD.C03.Form.LatSub
import OAI.NumberTheory.BSD.C03.Place.Spec

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC

variable {A : AC}

namespace BarePlace

theorem exists_shift_embed (v : A.BarePlace) {B : A.Bundle} (L : v.Lat B) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ s X, HeckeWeil.AR.shift (v.embed t B X) s = L := by
  obtain ⟨s, hs, h, _⟩ := L.capped.common L.capped
  let t := s - -s
  have ht : 0 ≤ t := sub_nonneg.mpr ((neg_nonpos.mpr hs.le).trans hs.le)
  refine ⟨t, ht, s, v.cut t B (HeckeWeil.AR.shift L (-s)), ?_⟩
  have h' := h.shift (-s)
  rw [add_neg_cancel, show -s + -s = -t by change _ = -(s - -s); ring] at h'
  rw [embed_cut_of_bounds, shift_shift, neg_add_cancel, shift_zero]
  · rw [max_eq_left ht]
    exact h'.1
  · exact h'.2.trans_eq anchor_zero

end BarePlace

namespace Place

variable [A.Tensor] (v : A.Place) {B : A.Bundle}

/-- Local charge. See also `(v.isSpec B).specCharge_*`. -/
abbrev J (B : A.Bundle) : B.Cut → v.Lat B → ℝ :=
  specCharge (v.wall B)

theorem J_shift (U : B.Cut) (L : v.Lat B) (s : ℝ) :
    v.J B U (shift L s) = v.J B U L + s * len U :=
  (v.isSpec B).specCharge_shift U L.capped s

theorem J_eq_gap {a b : ℝ} {L : v.Lat B} (U : B.Cut) (hab : a ≤ b) (h : InCap a b L) :
    v.J B U L = b * len U - gap (v.tile B a b U) L := by
  rw [J, (v.isSpec B).specCharge_eq_gap U hab h, ← gap_shift _ _ a, shift_shift,
      neg_add_cancel, shift_zero]
  rfl

theorem J_embed {t : ℝ} (ht : 0 ≤ t) (U : B.Cut) (X : (v.R t B).Cut) :
    v.J B U (v.embed t B X) =
      A.dlen (v.spec t B U ⊓ X) / v.n - t * len U := by
  have h : InCap (-t) 0 (v.embed t B X) :=
    ⟨by simpa [max_eq_left ht] using v.anchor_le_embed t B X,
     by rw [anchor_zero]; exact v.embed_nonpos t B X⟩
  rw [v.J_eq_gap U (neg_nonpos.mpr ht) h, v.tile_neg B ht, gap_eq,
      ← BarePlace.embed_inf, BarePlace.len_embed, BarePlace.len_embed,
      v.dlen_spec, max_eq_left ht, mul_assoc, mul_div_cancel_left₀ _ v.n_ne_zero]
  ring

theorem price_J (L : v.Lat B) {U : B.Cut} (hu : B.Good U) :
    L.form.price U = B.price U + v.n * v.J B U L := by
  obtain ⟨t, ht, s, X, rfl⟩ := v.exists_shift_embed L
  rw [v.J_shift, v.J_embed ht, v.spec_eq_sp t hu,
      v.price_shift_embed t B s X hu, max_eq_left ht]
  ring

theorem deg_J (L : v.Lat B) (U : B.Cut) :
    L.form.deg U = B.deg U + ↑(v.n * v.J B U L) := by
  by_cases hu : B.Good U
  · rw [hu.deg_eq, L.form.deg_eq ((L.good_iff U).mpr hu), price_J v L hu, WithBot.coe_add]
  · rw [B.deg_of_not_good hu, L.form.deg_of_not_good (mt (L.good_iff U).mp hu), WithBot.bot_add]

end Place
end OAI.NumberTheory.BSD.AC
