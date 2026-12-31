module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Faceplate
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Network

/-!
# Frequency walk on the FIN board
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local ENV

variable {p : ℕ} [Fact p.Prime] {d : Panel p} {b : Board} (h : d.Placed b) (r : b.Ready)

lemma Panel.Placed.left (h : d.Placed b) (ha : 0 < b.a) : d.l = cursor p b.a :=
  Steps.ext fun x => WithBot.coe_eq_coe.mp ((h.low x).symm.trans (ix_eq ha x))

lemma Panel.Placed.right (h : d.Placed b) (hc : 0 < b.C) : d.u = cursor p b.C :=
  Steps.ext fun x => WithBot.coe_eq_coe.mp ((h.mid x).symm.trans (ix_eq hc x))

def spotFreq (b : Board) (i : ℕ) := min (b.q i) b.C

include r in
lemma spot_first {i} (hi : i ≤ 2*b.m) : spotFreq b i = b.q i :=
  min_eq_left (r.q_first hi).le

include r in
lemma spot_pos (i) : 0 < spotFreq b i := lt_min (r.q_pos i) r.cPos

include h r in
def boardWalk : Walk d where
  n i := cursor p (spotFreq b i)
  start := by rw [spot_first r (by omega), b.q_zero,h.left r.aPos]
  mono i := cursor_mono (spot_pos r i) (min_le_min (r.q_strictMono (by omega)).le le_rfl)
  bounded i := by rw [h.right r.cPos]; exact cursor_mono (spot_pos r i) (min_le_right ..)
  finish := by
    obtain ⟨i,hi⟩ := r.q_large b.C
    exact ⟨i,by rw [spotFreq,min_eq_right hi.le,h.right r.cPos]⟩

lemma cursor_jump {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    jumpFn (cursor p a) (cursor p b) = ignite p (leg p a b) :=
  Steps.ext fun x => by
    change incQ p (jump p _ _) = incQ p (leg p a b x)
    rw [leg_apply,ix_eq ha,ix_eq hb]

lemma walk_first {i} (hi : i < 2*b.m) :
    (boardWalk h r).piece i = ignite p (leg p (b.q i) (b.q (i+1))) := by
  change jumpFn (cursor p (spotFreq b i)) (cursor p (spotFreq b (i+1))) = _
  rw [spot_first r hi.le,spot_first r (by omega),cursor_jump (r.q_pos i) (r.q_pos _)]

open Real

/-- Frequency ratio relation of two phase rays with integral alignment `t`. -/
def Pitched (x y : Ray p) (t : ℤ) (s : ℝ) :=
  (p : ℝ)^t * x.h = y.h * exp s

variable {x y : Ray p} {t : ℤ} {s : ℝ}

lemma Pitched.cursor_shift (e : Pitched x y t s) {a : ℝ} (ha : 0 < a) :
    cursor p (a * exp s) x = cursor p a y + t := by
  have pp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have cmp (i : ℤ) :
      i + t < cursor p (a * exp s) x ↔ i < cursor p a y := by
    rw [← WithBot.coe_lt_coe,← ix_eq (mul_pos ha (exp_pos s)),lt_ix]
    rw [← WithBot.coe_lt_coe,← ix_eq ha,lt_ix]
    rw [zpow_add₀ pp,mul_assoc,e,← mul_assoc,
        mul_le_mul_iff_of_pos_right (exp_pos s)]
  have := cmp (cursor p a y)
  have := cmp (cursor p a y - 1)
  omega

include r in
lemma spot_upper (i) :
    spotFreq b (i+1) ≤ spotFreq b i * exp b.τ := by
  rcases le_total (b.q i) b.C with hi|hi
  · simp only [spotFreq,min_eq_left hi,b.q_succ]; exact min_le_left ..
  · rw [show spotFreq b i = b.C from min_eq_right hi]
    exact (min_le_right ..).trans (le_mul_of_one_le_right r.cPos.le
      (one_le_exp_iff.mpr r.pos.le))


include r in
lemma spot_lower {i} (hi : 2*b.m ≤ i) :
    b.a * exp (2*b.L) ≤ spotFreq b i :=
  le_min (by rw [← b.q_initial]; exact r.q_strictMono.monotone hi) r.rows.le

lemma walk_prev (e : Pitched x y t s) (hs : |s - b.L| ≤ 1)
    {i} (hi : 2*b.m ≤ i) :
    ∀ j ∈ Finset.Ico ((boardWalk h r).n i x) ((boardWalk h r).n (i+1) x),
      j - t ∈ Finset.Ico (d.l y) ((boardWalk h r).n i y) := by
  simp only [boardWalk, Finset.mem_Ico,h.left r.aPos]
  have big := r.lBig
  rw [abs_le] at hs
  intro j hj
  rw [le_sub_iff_add_le, sub_lt_iff_lt_add,
      ← e.cursor_shift r.aPos,← e.cursor_shift (spot_pos r i)]
  have lower : b.a * exp s ≤ spotFreq b i :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith : s ≤ 2*b.L)) r.aPos.le) (spot_lower r hi)
  have upper : spotFreq b (i+1) ≤ spotFreq b i * exp s :=
    (spot_upper r i).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [r.small])) (spot_pos r i).le)
  exact ⟨(cursor_mono (mul_pos r.aPos (exp_pos s)) lower x).trans hj.1,
    hj.2.trans_le (cursor_mono (spot_pos r _) upper x)⟩

def Loaded (b : Board) := b.a * exp b.maxLag ≤ b.C

lemma loaded : ∀ᶠ b in boards, Loaded b :=
  (boards_C (fun u m a _ => a * exp (3*(m*u)+1))).mono fun _ h' => h'.le

include h r in
lemma full_align {J : Finset ℕ} (hj : J.card = 4) (g : Edge J) (ext : Loaded b)
    (e : Pitched x y t s) (hs : |s - b.center g| ≤ 1) :
    d.l y + t ≤ d.u x ∧ d.u x ≤ d.u y + t ∧ d.u y + t ≤ d.b x := by
  have pos := r.cPos.trans r.c_lt_B
  have high : d.b x = cursor p b.B x :=
    WithBot.coe_eq_coe.mp ((h.high x).symm.trans (ix_eq pos x))
  rw [h.left r.aPos,h.right r.cPos,high,← e.cursor_shift r.aPos,← e.cursor_shift r.cPos]
  rw [abs_le] at hs
  have exp : exp s ≤ exp b.maxLag :=
    Real.exp_le_exp.mpr (by unfold Board.maxLag; linarith [r.center_upper hj g])
  exact ⟨cursor_mono (mul_pos r.aPos (exp_pos s))
      ((mul_le_mul_of_nonneg_left exp r.aPos.le).trans ext) x,
    cursor_mono r.cPos (le_mul_of_one_le_right r.cPos.le
      (one_le_exp_iff.mpr (by linarith [r.lBig,r.center_lower hj g]))) x,
    cursor_mono (mul_pos r.cPos (exp_pos s))
      ((mul_le_mul_of_nonneg_left exp r.cPos.le).trans r.lift.le) x⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
