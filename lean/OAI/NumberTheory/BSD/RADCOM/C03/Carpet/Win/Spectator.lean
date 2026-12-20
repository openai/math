module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.LensTrial
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Sharp

/-!
# Spectator stability

The whole lens on a designated neutral (spectator) tests
the sharp winner. We deduce exact cylinder degrees by arbitrary
factors, and stability of optimum cuts when cylinderizing by
a spectator.

We only need upper control of the spectator-extended transform;
this direction is immediate from local grading and sharpness,
once we check scores in this lens can only increase.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P}
variable {W : Ballot σ} {A B H : S.Obj}

namespace Lens

structure Spectator (L : Lens W.toTrial H) : Prop where
  neutral : σ.N H
  tint : L.s = 0
  bot : L.a = ⊥
  top : L.b = ⊤

lemma spectator (W : Ballot σ) (hn : σ.N H) (hr : 0 < W.Q.rk H) :
    ∃ L : Lens W.toTrial H, L.Spectator := by
  refine ⟨⟨0, ⊥, ⊤, W.sharp_bot H, W.sharp_top H, bot_le, ?_⟩, hn, rfl, rfl, rfl⟩
  rw [len_bot_eq]
  exact hr

namespace Spectator

variable {L : Lens W.toTrial H} (p : L.Spectator)
include p

lemma zero : W.Q.total H = 0 := W.zero_total p.neutral

lemma width : L.width = W.Q.rk H := by
  rw [Lens.width, p.top, p.bot, len_bot_eq, sub_zero]

lemma pos : 0 < W.Q.rk H := p.width ▸ L.pos

lemma price : L.price = 0 := by
  rw [Lens.price, p.tint, p.top, p.bot, W.Q.dyed_deg, W.Q.dyed_deg,
    ← Carpet.total, p.zero, W.Q.deg_bot, Tint.val_zero, Tint.val_zero,
    add_zero, sub_self, zero_div]

lemma deg (x : L.Q.Cut A) :
    L.Q.deg x = W.Q.deg x.val / W.Q.rk H := by
  have raw (y : W.Q.Cut (H*A)) : (L.raw A).deg y = W.Q.deg y := by
    rw [L.raw_deg, p.price, p.tint, Tint.val_of_w_zero _ rfl, zero_mul, sub_zero, add_zero]
  rw [L.deg_eq, p.width, raw, raw, p.bot, W.Q.right_bot, W.Q.deg_bot, sub_zero]

lemma allowed (hz : W.tol = 0) : L.Allowed 0 where
  nonneg := le_rfl
  le := zero_le_one
  band {A} hn := by
    refine Neutral.band ⟨(L.total A).trans (W.zero_total hn), ?_⟩
    intro x hx
    rw [p.deg]
    exact div_nonpos_of_nonpos_of_nonneg
      ((W.neutral hz (σ.input.mul p.neutral hn)).nonpos hx) p.pos.le

lemma len_grade (z : W.Q.Cut (H*A)) : len (L.grade z) * W.Q.rk H = len z := by
  rw [← p.width, L.len_grade, p.top, p.bot, W.Q.right_top, W.Q.right_bot,
    top_inf_eq, bot_inf_eq, len_bot_eq, sub_zero]

lemma len_dot (x : W.Q.Cut A) : len (L.dot x) = len x := by
  apply mul_right_cancel₀ p.pos.ne'
  rw [dot, p.len_grade, W.Q.len_left, mul_comm]

lemma scales (A) : Scales (L.dot (A := A)) 1 := by
  apply L.scales_dot
  · intro x; rw [Orth, p.bot, W.Q.bot_box, len_bot_eq, len_bot_eq, zero_mul]
  · intro x; rw [Orth, p.top, W.Q.top_box, W.Q.len_left]

lemma isometry (A) : Isometry (L.dot (A := A)) :=
  Isometry.of_dist_eq fun x y => ((p.scales A).dist_eq x y).trans (mul_one _)

lemma grade_bound (t : Tint (W.Q.Cut A)) {z} (hz : W.Q.Reg z) :
    (W.Q.dyed (W.Q.col H t)).deg z ≤
      (L.Q.dyed (t.map L.dot)).deg (L.grade z) * W.Q.rk H := by
  have h := L.grade_ineq (t := t) (t' := t.map L.dot) hz rfl le_rfl le_rfl
  rw [p.bot, p.top, p.tint, p.price, p.width, W.Q.right_top, W.Q.right_bot,
    top_inf_eq, bot_inf_eq, (W.Q.full_joint _ _).deg_bot,
    W.Q.joint_deg, Tint.val_of_w_zero _ rfl, add_zero, sub_zero,
    zero_mul, add_zero] at h
  exact h

lemma dot_bound (t : Tint (W.Q.Cut A)) {x} (hx : W.Q.Reg x) :
    (W.Q.dyed t).deg x ≤ (L.Q.dyed (t.map L.dot)).deg (L.dot x) := by
  apply le_of_mul_le_mul_right _ p.pos
  refine le_trans ?_ (p.grade_bound t (W.reg_left hx H))
  rw [W.Q.dyed_deg, W.Q.dyed_deg, W.Q.col_left]
  have h := W.bound_left hx H
  rw [p.zero] at h
  linarith only [h]

lemma better (ok : L.Allowed 0) (i) : W.score i ≤ (L.ballot ok).score i := by
  rw [Ballot.score, Ballot.score, Ballot.objective, Ballot.objective, L.vote, p.len_dot]
  exact add_le_add (sub_le_sub
    ((p.dot_bound (W.tint _) (W.reg_vote i.req)).trans
      (add_le_add le_rfl (L.tint_le ok i.req _))) le_rfl) le_rfl

lemma upper (hw : W.Winner) (t : Tint (W.Q.Cut A)) (u : ℝ)
    {z} (hz : W.Q.Reg z) :
    (W.Q.dyed (W.Q.col H t)).score u z ≤ (W.Q.dyed t).H u * W.Q.rk H := by
  let ok := p.allowed hw.zero
  have ht : (L.Q.dyed (t.map L.dot)).score u (L.grade z) ≤ (W.Q.dyed t).H u :=
    ((L.Q.full_dyed _).score_le_H u (L.reg_grade hz)).trans
      (hw.exact_H (L.ballot ok) rfl (p.better ok)
        _ (p.isometry A) (fun _ => rfl) t u)
  rw [Deg.score, ← p.len_grade z, ← mul_assoc]
  exact (sub_le_sub (p.grade_bound t hz) le_rfl).trans
    ((sub_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right ht p.pos.le))

end Spectator
end Lens

namespace Ballot.Winner

variable (hw : W.Winner)
include hw

lemma spectator_score (t : Tint (W.Q.Cut A)) (hn : σ.N B) (u : ℝ)
    {z} (hz : W.Q.Reg z) :
    (W.Q.dyed (W.Q.row t B)).score u z ≤ (W.Q.dyed t).H u * W.Q.rk B := by
  rcases (W.Q.rk_nonneg B).eq_or_lt with hr|hr
  · have h := W.Q.len_le_rk z
    rw [W.Q.rk_mul, ← hr, mul_zero] at h
    have e : ⊥ = z := eq_of_len_eq bot_le (le_antisymm (len_mono bot_le)
      (by rw [len_bot_eq]; exact h))
    rw [← hr, ← e, Deg.score, (W.Q.full_dyed _).deg_bot, len_bot_eq, mul_zero, mul_zero, sub_zero]
  · obtain ⟨L, p⟩ := Lens.spectator W hn hr
    have mv := (W.sym.glide_braid A B).move
    have h := p.upper hw t u ((mv.reg z).mpr hz)
    rw [Deg.score, W.Q.dyed_deg, mv.deg hz, W.Q.col_braid,
      W.Q.len_map_iso (S.braid_iso ..)] at h
    exact h

lemma spectator_degree (hn : σ.N B) {x : W.Q.Cut A} (hx : W.Q.Reg x) :
    W.Q.deg (W.Q.right x B) = W.Q.deg x * W.Q.rk B := by
  have lo := W.bound_right hx B
  rw [W.zero_total hn, mul_zero, add_zero] at lo
  refine le_antisymm ?_ lo
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := exists_pos_mul_lt hε (W.Q.rk B)
  obtain ⟨t, u, h⟩ := W.Q.expose_point hx hδ
  have hi := (hw.spectator_score t hn u (W.reg_right hx B)).trans
    (mul_le_mul_of_nonneg_right h (W.Q.rk_nonneg B))
  rw [W.Q.dyed_score, W.Q.dyed_score, W.Q.row_right, W.Q.len_right] at hi
  linarith only [hi, hd]

lemma spectator_opt {t : Tint (W.Q.Cut A)} (hn : σ.N B) {u x}
    (hx : (W.Q.dyed t).Opt u x) :
    (W.Q.dyed (W.Q.row t B)).Opt u (W.Q.right x B) := by
  refine (W.Q.full_dyed _).opt_iff.mpr
    ⟨W.reg_right hx.1 B, fun z hz => (hw.spectator_score t hn u hz).trans ?_⟩
  rw [← hx.2, W.Q.dyed_score, W.Q.dyed_score, W.Q.row_right, W.Q.len_right,
    hw.spectator_degree hn hx.1]
  exact le_of_eq (by ring)

lemma right {x : W.Q.Cut A} (hx : W.Q.Reg x) (B) :
    W.Q.deg (W.Q.right x B) = W.Q.deg x * W.Q.rk B + len x * W.Q.total B := by
  obtain ⟨C, hn, f, k, g⟩ := σ.input.vary B
  have h := W.twist_right g hx
  rw [hw.spectator_degree hn hx, W.zero_total hn, ← W.Q.rk_iso g.iso] at h
  linarith only [h]

lemma cylinders : W.Q.Cylinders where
  reg_right := W.reg_right
  reg_left := W.reg_left
  right := hw.right
  left hy A := by rw [W.left_deg hy, hw.right hy]; ring

end Ballot.Winner

namespace Lens

variable (L : Lens W.toTrial H) {u v : ℝ}
variable (ha : (W.Q.dyed L.s).Opt u L.a)
variable (hb : (W.Q.dyed L.s).Opt v L.b)

include ha in
lemma price_upper : L.price ≤ u := by
  apply le_of_mul_le_mul_right _ L.pos
  rw [L.price_mul, width]
  have h := (W.Q.full_dyed _).opt_iff.mp ha |>.2 _ L.shb.reg
  rw [Deg.score, Deg.score] at h
  linarith only [h]

include hb in
lemma price_lower : v ≤ L.price := by
  apply le_of_mul_le_mul_right _ L.pos
  rw [L.price_mul, width]
  have h := (W.Q.full_dyed _).opt_iff.mp hb |>.2 _ L.sha.reg
  rw [Deg.score, Deg.score] at h
  linarith only [h]

lemma deg_sub_le {t} {x y : L.Q.Cut A}
    (hx : (W.Q.dyed (W.Q.row L.s A)).Opt t x.val) (hy : L.Q.Reg y) :
    L.Q.deg y - L.Q.deg x ≤ (t - L.price) * (len y - len x) := by
  apply le_of_mul_le_mul_right _ L.pos
  change ((L.D A).deg y - (L.D A).deg x) * _ ≤ _
  rw [sub_mul, L.deg_mul, L.deg_mul, sub_sub_sub_cancel_right, L.raw_deg, L.raw_deg,
    mul_assoc, sub_mul (len y), Cut.length_mul, Cut.length_mul]
  have h := (W.Q.full_dyed _).opt_iff.mp hx |>.2 y.val hy
  rw [W.Q.dyed_score, W.Q.dyed_score] at h
  linarith only [h]

include ha hb

lemma allowed_of_opt (hw : W.Winner) (small : u - v ≤ 1) :
    L.Allowed (u - v) := by
  have lo := L.price_lower hb
  have hi := L.price_upper ha
  refine ⟨sub_nonneg.mpr (lo.trans hi), small, fun {A} hn => ⟨?_, ?_⟩⟩
  · intro y hy
    have h := L.deg_sub_le (x := ⊥) (hw.spectator_opt hn ha) hy
    rw [L.Q.deg_bot, len_bot_eq, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl lo) (len_nonneg _))
  · intro y hy
    have h := L.deg_sub_le (x := ⊤) (hw.spectator_opt hn hb) hy
    refine sub_le_iff_le_add'.mp (h.trans ?_)
    rw [← neg_mul_neg (v - L.price), neg_sub, neg_sub]
    exact mul_le_mul_of_nonneg_right (sub_le_sub hi le_rfl)
      (sub_nonneg.mpr (L.Q.len_le_rk y))

end Lens

end OAI.NumberTheory.BSD.RADCOM.Carpet
