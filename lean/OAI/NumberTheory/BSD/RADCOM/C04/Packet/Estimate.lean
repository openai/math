module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.TestFacts
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Support
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Density
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible

/-!
# An individual packet estimate

For positive rational depth, the label is on a sufficiently fine grid
and the span can be enlarged to arrange that the chosen depth is a grid
depth. Comparison by the wall map descends regularity and cost bounds:
preimage of a packet is the desired packet by shortening; cost does not
increase since, at the width we use for costs, every bundle quotient of
the target has nonnegative degree (so we don't need to compare codimensions).

Then pass to real depth by continuity (parameter). Cost estimates give
regularity at this width as well.
-/

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet PacketGrid WallDom

variable {E : Curve} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  {q : PacketRF W P E} {s : Finset ℕ} {A : HMat ℕ} {v : QRow ℕ}
  {c K : ℝ}

public lemma level_spec (g : E.dyadic) (x : ℝ) :
    0 < level g x ∧ g.1 ∈ E.grid (2 ^ level g x) ∧
      (0 < x → 1 ≤ x * (2 ^ level g x) ^ 2) := by
  unfold level
  apply Classical.epsilon_spec (p := fun n : ℕ =>
    0 < n ∧ g.1 ∈ E.grid (2 ^ n) ∧ (0 < x → 1 ≤ x * (2 ^ n) ^ 2))
  obtain ⟨k, gk⟩ := E.mem_dyadic.mp g.property
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / x) (show (1 : ℝ) < 2 by norm_num)
  let n := k + m + 1
  refine ⟨n, Nat.succ_pos _, E.grid_mono (pow_dvd_pow _ ?_) gk, ?_⟩
  · dsimp [n]; omega
  intro hx
  rw [← pow_mul, mul_comm, ← div_le_iff₀ hx]
  exact hm.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [n]; omega))

lemma level_mul {g : E.dyadic} {a x b : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (hb : x * a ≤ b) :
    a ≤ b * (2 ^ level g x) ^ 2 := by
  calc
    a ≤ (x * (2 ^ level g x) ^ 2) * a :=
      le_mul_of_one_le_left ha ((level_spec g x).2.2 hx)
    _ = x * a * (2 ^ level g x) ^ 2 := mul_right_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)

public lemma Core.vacuous (h : q.Core s c) (a : (rat s).Valid A) (pd : ¬ A.PosDefOn s)
    (hv : PacketRow s v) :
    (q.rf A).RFPacketReg (q.packet A v) := by
  intro B w g b
  have r : (q.gS A B w).rk = 0 := by
    rw [h.rk_gS a, HMat.detP_eq_zero.mpr _, mul_zero]
    rwa [HMat.posDef_restr_iff]
  rw [show q.packet A v B w g b = ⊥ from
    le_bot_iff.mp ((h.le a hv ..).trans (by rw [Ob.rk_eq_zero.mp r]))]
  exact (q.bundle_S ..).reg_bot

variable [SlotTheory]

lemma qdeg_nonneg (q : PacketRF W P E) {B : Box} {U} (r : W.Reg (q.S A B B.mass) U) :
    0 ≤ W.qdeg (q.S A B B.mass) U :=
  (q.rf_laws A).qdeg_S_nonneg ((q.rf_laws A).maxEval.eval_epi le_rfl) r

public lemma Basic.price_nonneg' (h : q.Basic s c) {r : PRTest E} (hr : r.Valid s) :
    0 ≤ q.price s r := by
  cases r with
  | grid r => exact q.qdeg_nonneg (h.grid_reg hr)
  | db r => exact q.dbPrice_nonneg r

omit [SlotTheory] in
public lemma Core.price_zero' (h : q.Core s 0) {r : PRTest E} (hr : r.Valid s) :
    q.price s r = 0 := by
  cases r with
  | db r => exact h.dbPrice_zero hr
  | grid r =>
    change r.Valid s at hr
    have e : (q.gS r.A r.B r.B.mass).full = ⊥ := by
      rw [Ob.rk_eq_zero.mp (by rw [h.rk_gS hr.valid]; simp)]
    have e' : q.gridCut s r = (q.gS r.A r.B r.B.mass).full :=
      le_antisymm (q.gridCut_le ..) (e.trans_le bot_le)
    rw [price, gridPrice, e']
    exact W.qdeg_full _

variable [Shortening]

lemma Core.compare (h : q.Core s c) (a : (rat s).Valid A) (hv : PacketRow s v)
    (B : Box) (g : E.dyadic) (b) {t} (rt : RatReal t) (nt : 0 ≤ t) :
    let A' := A + t • v.sq
    W.Reg (q.S A' B B.mass) (q.cut A' B B.mass v g b) →
    W.Reg (q.S A B B.mass) (q.cut A B B.mass v g b) ∧
    W.qdeg (q.S A B B.mass) (q.cut A B B.mass v g b) ≤
      W.qdeg (q.S A' B B.mass) (q.cut A' B B.mass v g b) := by
  intro A' reg
  let f := (W.gv P (.slot B B.mass)).arr (q.d ⟨v, 0, t⟩ A)
  have i : W.Integral (q.S A B B.mass) (q.S A' B B.mass) f :=
    W.integral_eta (q.bundle_S ..) (q.bundle_S ..)
      ((W.vertex ..).arr_on (h.wall.laws.on a (hv.step 0 rt nt)))
  have rim := i.reg_map i.left.reg_full
  rw [f.map_full i.on.src] at rim
  rw [← h.shorten a hv rt nt]
  exact ⟨i.reg_comap reg, (le_add_of_nonneg_right (q.qdeg_nonneg (reg.sup rim))).trans
    (i.qdeg_comap reg)⟩

omit [SlotTheory] [Shortening] in
/-- Enlarge span so that depth `b` becomes grid depth at level `n`. -/
lemma Core.enlarge (h : q.Core s c) (a : (rat s).Valid A)
    (pd : A.PosDefOn s) (hv : PacketRow s v) (B : Box)
    {b} (rb : RatReal b) (hb : b ≤ A.span s v) {n : ℕ}
    (lo : A.span s v ≤ b * (2 ^ n) ^ 2) :
    ∃ t, RatReal t ∧ 0 ≤ t ∧
    let A' := A + t • v.sq
    (rat s).Valid A' ∧ A'.PosDefOn s ∧ depth (A'.span s v) n = b ∧
      (q.gS A' B B.mass).rk ≤ (q.gS A B B.mass).rk * (2 ^ n) ^ 2 := by
  let t := b * (2 ^ n) ^ 2 - A.span s v
  have nt : 0 ≤ t := sub_nonneg.mpr lo
  have rt : RatReal t := (rb.mul (((RatReal.ofNat 2).pow n).pow 2)).sub (hv.rat_span a)
  have a' := (rat_closed s).step a (hv.step 0 rt nt)
  change (rat s).Valid (A + t • v.sq) at a'
  have sub : A + t • v.sq = A - (-t) • v.sq := by simp
  have pos := hv.span_pos pd
  have lt : -t < A.span s v := (neg_nonpos.mpr nt).trans_lt pos
  refine ⟨t, rt, nt, a', ?_, ?_, ?_⟩
  · rw [sub]
    exact (pd.posDefOn_sub_iff hv.cols hv.ne).mpr lt
  · rw [sub, pd.span_sub hv.cols hv.ne lt, depth, div_eq_iff (by positivity)]
    dsimp [t]
    ring
  · rw [h.rk_gS a', sub, pd.detP_restr_sub, ← mul_assoc, ← h.rk_gS a B B.mass]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (sq_nonneg _)) (Ob.rk_nonneg _)
    rw [sub_le_comm, le_div_iff₀ pos]
    dsimp [t]
    rw [neg_sub, sub_mul, one_mul, sub_le_sub_iff_left, mul_comm _ (A.span s v)]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

public lemma Core.reg_by_tests (h : q.Core s c) (a : (rat s).Valid A)
    (pd : A.PosDefOn s) (hv : PacketRow s v) (B : Box)
    (tests : ∀ ⦃A' n⦄, (rat s).Valid A' → A'.PosDefOn s →
      0 < n → ∀ i : E.grid (2 ^ n),
        W.Reg (q.S A' B B.mass) (q.gridCut s (.point A' v B i)))
    (g : E.dyadic) {b} (rb : RatReal b) :
    W.Reg (q.S A B B.mass) (q.cut A B B.mass v g b) := by
  have fan : IsFan ⊥ (q.gS A B B.mass).full _ (q.cut A B B.mass v) :=
    (h.packet a pd hv).fan B B.mass
  rcases le_or_gt b 0 with hb | hb
  · rw [fan.of_nonpos g hb]
    exact (q.bundle_S ..).reg_full
  rcases le_total (A.span s v) b with ge | le
  · rw [fan.of_full_le g ge]
    exact (q.bundle_S ..).reg_bot
  have pos := hv.span_pos pd
  let x := b / A.span s v
  have lo := level_mul (g := g) (x := x) pos.le (div_pos hb pos)
    (div_mul_cancel₀ b pos.ne').le
  obtain ⟨t, rt, nt, a', pd', eq, _⟩ := h.enlarge a pd hv B rb le lo
  have r := tests a' pd' (level_spec g x).1 ⟨g.val, (level_spec g x).2.1⟩
  rw [h.gridCut_point a' hv, eq] at r
  exact (h.compare a hv B g b rt nt r).1

namespace Full
variable (h : q.Full s c K) (a : (rat s).Valid A) (pd : A.PosDefOn s)
    (hv : PacketRow s v) (B : Box) (g : E.dyadic)
include h a pd hv

lemma rat_bound (x : ℝ) {b} (rb : RatReal b) (le : b ≤ A.span s v)
    (lo : A.span s v ≤ b * (2 ^ level g x) ^ 2) :
    W.qdeg (q.S A B B.mass) (q.cut A B B.mass v g b) ≤
      (q.gS A B B.mass).rk *
        (K * coeff g x * B.nuLo * (B.h / B.ell + A.span s v)) := by
  obtain ⟨t, rt, nt, a', pd', eq, rk⟩ := h.enlarge a pd hv B rb le lo
  have bd := h.point_bound h.priceBound a' pd' hv (level_spec g x).1 B
    ⟨g.val, (level_spec g x).2.1⟩
  rw [eq] at bd
  refine (h.compare a hv B g b rt nt (h.reg a' hv B B.mass g rb)).2.trans (bd.trans ?_)
  have fac := mul_nonneg (mul_nonneg h.K_nonneg B.nuLo_pos.le) (Nat.cast_nonneg (α := ℝ) (level g x))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl le) fac) (Ob.rk_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right rk (mul_nonneg fac (add_nonneg
    (div_nonneg B.h_nonneg B.ell_pos.le) (hv.span_pos pd).le))).trans ?_
  unfold coeff
  exact le_of_eq (by ring)

public lemma estimate (cont : Continuous (q.cut A B B.mass v g)) {x b}
    (hb : b = x * A.span s v ∨ b ≤ 0 ∨ 0 < x ∧ x * A.span s v ≤ b) :
    W.Reg (q.S A B B.mass) (q.cut A B B.mass v g b) ∧
    W.qdeg (q.S A B B.mass) (q.cut A B B.mass v g b) ≤
      (q.gS A B B.mass).rk *
        (K * coeff g x * B.nuLo * (B.h / B.ell + A.span s v)) := by
  let X := q.S A B B.mass
  let F := q.cut A B B.mass v
  have pos := hv.span_pos pd
  have fan : IsFan ⊥ (W.η.ob X).full _ F := (h.packet a pd hv).fan B B.mass
  let t := (q.gS A B B.mass).rk * (K * coeff g x * B.nuLo * (B.h / B.ell + A.span s v))
  let Good := {U | W.Reg X U ∧ W.qdeg X U ≤ t}
  change F g b ∈ Good
  have aux (d) (rd : RatReal d) (le : d ≤ A.span s v)
      (lo : A.span s v ≤ d * (2 ^ level g x) ^ 2) : F g d ∈ Good :=
    ⟨h.reg a hv B B.mass g rd, h.rat_bound a pd hv B g x rd le lo⟩
  rcases le_or_gt b 0 with neg | pb
  · rw [fan.of_nonpos g neg]
    refine ⟨(q.bundle_S ..).reg_full, ?_⟩
    rw [W.qdeg_full]
    exact mul_nonneg (Ob.rk_nonneg _) (mul_nonneg
      (mul_nonneg (mul_nonneg h.K_nonneg (coeff_nonneg ..)) B.nuLo_pos.le)
      (add_nonneg (div_nonneg B.h_nonneg B.ell_pos.le) pos.le))
  rcases le_or_gt (A.span s v) b with ge | lt
  · rw [fan.of_full_le g ge, ← fan.full g]
    exact aux _ (hv.rat_span a) le_rfl (le_mul_of_one_le_right pos.le
      (one_le_pow₀ (one_le_pow₀ (by norm_num))))
  obtain ⟨px, bx⟩ : 0 < x ∧ x * A.span s v ≤ b := by
    rcases hb with eq | n | ok
    · exact ⟨pos_of_mul_pos_left (pb.trans_eq eq) pos.le, eq.ge⟩
    · exact (pb.not_ge n).elim
    · exact ok
  have closed : IsClosed Good := by
    simpa only [Good, Coh.qdeg, sub_le_comm (c := t)] using W.isClosed_deg_ge X (W.d X - t)
  obtain ⟨d, _, le, rat, lim⟩ := ratSeqDown lt
  apply closed.mem_of_tendsto (cont.continuousAt.tendsto.comp lim)
  exact Filter.Eventually.of_forall fun i => aux _ (rat i) (le i).2.le
    (level_mul pos.le px (bx.trans (le i).1.le))

end Full
end OAI.NumberTheory.BSD.RADCOM.PacketRF
