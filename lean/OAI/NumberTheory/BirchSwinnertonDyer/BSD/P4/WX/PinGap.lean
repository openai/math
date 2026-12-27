module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invoice.Credit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG

/-!
The width-gap criterion for a hub-pinned star.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat LegTwist _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Invoice

variable {C : Context} {W : WX C}

variable {w : W.α → Wrd W.I}

lemma margin_same (hw : W.Valid w) {l l' : W.I → W.L} {i : W.I}
    (h : l i = l' i) : W.margins hw l i = W.margins hw l' i := by
  ext; simp [margins, h]

/-- Star seams, signed width covers margin on leaves in U,
with a positive gap where a spoke is present. -/
structure WidthGap (hw : W.Valid w) (dir : Dir) (d : W.T) (U : Set W.I) (r : W.I)
    (δ : Ctrl W.b.u ℝ) : Prop where
  hub : r ∈ U
  star (i) : i ≠ r → ∀ j, j ≠ r → d.twist.seam i j = 0
  scale : Invoice.Scale δ
  basic (i) : i ∈ U → i ≠ r → W.margins hw d.leg i ≤ dir.wt (d.twist.width i)
  gap (i) : i ∈ U → i ≠ r → ∀ a, d.twist.seam i r a ≠ 0 →
    W.margins hw d.leg i a + δ a ≤ dir.wt (d.twist.width i) a

namespace WidthGap

variable {hw : W.Valid w} {dir : Dir} {d : W.T} {U : Set W.I} {r : W.I}
    {δ : Ctrl W.b.u ℝ}

private lemma voucher (h : WidthGap hw dir d U r δ) (g : Glass C.R)
    (p : Cut W.P) (i) (n : i ≠ r) :
    ∃ c, Voucher (RΓ (W.XG g w)) dir (W.margins hw) [pinCut r p] d U r i c := by
  have pos : Position d r i (d.twist.pole i) (d.leg i) (-(d.twist.seam i r)) :=
    ⟨rfl,rfl,h.star i n,by simp⟩
  suffices ∃ c, Stamp dir (i ∈ U) (-(d.twist.seam i r)) (budget dir (W.margins hw) d i) c by
    obtain ⟨c,b⟩ := this
    exact ⟨c,.pure ((pos.corners (.pin .nil n p)).mono (fun _ q =>
      q.leaf (fun _ e => margin_same hw e) (by simpa using b)))⟩
  refine Stamp.exists_credit h.scale ?_ ?_
  · intro hi a z
    rw [Ctrl.neg_apply, neg_eq_zero] at z
    have t := h.basic i hi n a
    simpa [budget, pos.width, wt_apply,z] using t
  · intro hi a z
    rw [Ctrl.neg_apply, ne_eq, neg_eq_zero] at z
    have t := h.gap i hi n a z
    rw [pos.width,map_sub,Ctrl.sub_apply, le_sub_iff_add_le,
      add_assoc,add_comm (δ a),← le_sub_iff_add_le',wt_apply dir (mass (-_)),
      Ctrl.mass_apply] at t
    exact t

lemma upper (h : WidthGap hw .high d U r δ) (g : Glass C.R) (p : Cut W.P) :
    ((KSlot (RΓ (W.XG g w)) [pinCut r p]).obj d).IsLE (Nat.card W.I - (U.ncard : ℤ)) := by
  choose! c b using h.voucher g p
  have f := W.flex_ord g hw
  exact Invoice.upper f h.hub (.free (f.allows.free (.pin _))) b

lemma lower (h : WidthGap hw .low d U r δ) (g : Glass C.R) (p : Cut W.P) :
    ((KSlot (RΓ (W.XG g w)) [pinCut r p]).obj d).IsGE (U.ncard - (1 : ℤ)) := by
  choose! c b using h.voucher g p
  have f := W.flex_ord g hw
  exact Invoice.lower f h.hub (.free (f.allows.free (.pin _))) b

end WidthGap

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
