module
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Panel
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Cell
import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Active reward bound

Using the two-horizon cell bound and the placement. This part does
not need the recipe for flags or masks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Note
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Drum
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {W : Coh} [W.Here] {R : Type} [Fintype R] [AddCommGroup R]
variable (n : Note W R)

/-- The drum extended over full horizontal register. -/
def Dall := n.D.extend n.L.U

/-- Active box. -/
def box := active n.p n.c

def e := 2*n.c*n.p.T

def error := 6*n.A * (1/n.p.L^5) + n.e*n.ρ

structure Balance (F G J : ℝ → Thread W) (R₀ : R → ℝ → W.G.Back.Cut) : Prop where
  upper : n.Dall.Chord F
  nn : F 0 = n.Dall.full
  high : Ceil F (2*n.budget)
  tight (t) : n.Dall.Tight (F t)
  mean : n.Dall.mean F ≤ n.D.mean n.Z.crown + n.budget
  mask (B r) : UniformMask (W.H (n.D.S B 0)) (W.H n.L.U)
    (atZero F B) (n.L.I r) n.L.theta
  omitted : n.D.Chord G
  interlace : F ≤ bump (cyl G n.L.U) (2*n.A)
  interlace' : cyl G n.L.U ≤ bump F (2*n.A)
  lower : n.Dall.Chord J
  bright : J 0 = n.Dall.full
  horizon (r) : Ladder (W.H n.L.U).full (R₀ r)
  floor (r) : R₀ r (-(2*n.A)) = (W.H n.L.U).full
  ceil (r) : Ceil (R₀ r) (2*n.A)
  safe (r) : -(W.r n.L.U * (n.e*n.ρ)) ≤ reward (R₀ r) (n.L.I r)
  rect (r s u B) : n.Z.tier r s B 0 * R₀ r u ≤ J (s + n.budget + u) B 0

variable {n}

namespace Good
variable (h : n.Good)
include h

theorem A_pos : 0 < n.A :=
  mul_pos (mul_pos h.c n.p.T_pos) (pow_pos n.p.L_pos _)

theorem e_pos : 0 < n.e :=
  mul_pos (mul_pos (by norm_num) h.c) n.p.T_pos

theorem budget_pos : 0 < n.budget := by
  linarith only [h.budget,h.A_pos,h.ridge.nonneg]

theorem error_nonneg : 0 ≤ n.error :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.A_pos.le)
    (one_div_nonneg.mpr (pow_nonneg n.p.L_pos.le _))) (mul_nonneg h.e_pos.le h.ρ)

theorem deep : 4*n.A ≤ n.c*n.p.T*n.p.L^5 := by
  rw [mul_comm 4,pow_add n.p.L 3 2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by show 4 ≤ n.p.L^2; money) h.A_pos.le

theorem reg : W.Register n.L.U := h.lodge.register_U

variable [BackAPI]

theorem k (i) : n.L.theta ≤ n.P.k i := by
  have l := len_mono (h.placement.contains 0 i)
  rw [h.lodge.len_I, h.placement.len] at l
  exact le_of_mul_le_mul_left l h.reg.pos

theorem k_nn (i) : 0 ≤ n.P.k i := h.lodge.theta_nonneg.trans (h.k i)

theorem dall [DrumAPI] : n.Dall.Good := h.drum.extend h.reg

theorem scores [RidgePack] : n.Z.Scores n.D n.L.rel :=
  RidgePack.scores h.drum h.ridge

end Good

variable [BackAPI] [DrumAPI] [RidgePack]
variable {F G J : ℝ → Thread W} {R₀ : R → ℝ → W.G.Back.Cut}
variable {B : Box}

theorem dall_full (n : Note W R) (B w) :
    n.Dall.full B w = n.D.full B w * (W.H n.L.U).full :=
  (congrFun (congrFun (rect_full n.D n.L.U) B) w).symm

theorem dall_rank (n : Note W R) (B w) :
    W.r (n.Dall.S B w) = W.r (n.D.S B w) * W.r n.L.U :=
  W.r_mul ..

namespace Balance

variable (h : n.Good) (b : n.Balance F G J R₀)
include h b

private theorem age_rect (B) (i : Fin n.P.n) (r s u) :
    n.Z.inAge n.D B n.P.n (i.val+1) r s * R₀ r u ≤
      J (s+n.budget+u) B 0 :=
  (mul_le_mul' (h.ridge.inAge_tier h.drum
    (age_le B h.placement.pos i.isLt) r s) le_rfl).trans (b.rect ..)

private theorem basic (B) (i : Fin n.P.n) (r s) {t}
    (ht : t ≤ s+n.budget - 2*n.A) :
    n.Z.inAge n.D B n.P.n (i.val+1) r s * (W.H n.L.U).full ≤ J t B 0 := by
  rw [← b.floor r]
  exact (b.age_rect h ..).trans (b.lower.anti ht B 0)

private theorem omitted_mask {I} (i : I ≤ (W.H n.L.U).full)
    {r} (hr : len I = W.r n.L.U * r) :
    UniformMask (W.H (n.D.S B 0)) (W.H n.L.U) (atZero (cyl G n.L.U) B) I r :=
  .cylinder i (fun t => ⟨_, b.omitted.le t B 0, rfl⟩) (by rw [W.rk_H,hr])

variable (test : n.P.Tests n.L n.p n.D n.Z n.c n.budget B)
include test

private theorem good_cell (i : Fin n.P.n) (r : R)
    {s} (hs : s ∈ jumps n.Z.crown) {C}
    (cx : C ≤ n.D.full B 0)
    (above : ∀ t > s, n.Z.inAge n.D B n.P.n (i.val+1) r t ≤ C) :
    CellMatch (W.H (n.D.S B 0)) (W.H n.L.U)
      (atZero F B) (atZero (cyl G n.L.U) B) (atZero J B) (R₀ r)
      (n.P.V B 0) (n.L.I r) (n.P.B r i)
      (n.Z.inAge n.D B n.P.n (i.val+1) r s) C
      (s+n.budget) (2*n.A) n.L.theta (n.P.k i) (n.e*n.ρ) where
  upper := n.dall_full B 0 ▸ b.upper.at_zero B
  omitted := n.dall_full B 0 ▸ (b.omitted.cylinder h.drum h.reg).at_zero B
  interlace := fun _ => b.interlace _ B 0
  interlace' := fun _ => b.interlace' _ B 0
  lower := n.dall_full B 0 ▸ b.lower.at_zero B
  nn := by rw [atZero,b.bright,n.dall_full]; rfl
  horizon := b.horizon _
  floor := b.floor _
  ceil := b.ceil _
  safe := by rw [W.rk_H]; exact b.safe _
  tx := h.ridge.inAge_le h.drum ..
  cx := cx
  hs := by
    linarith only [h.scores.crown.jump_lower (h.ridge.crown_floor) hs, h.budget, h.A_pos]
  nested := h.placement.contains ..
  bind := h.placement.le ..
  len_i := by rw [W.rk_H,h.lodge.len_I]
  len_b := by rw [W.rk_H,h.placement.len]
  le := h.k _
  fi := b.mask ..
  gi := b.omitted_mask h (h.lodge.regular_I _).le (h.lodge.len_I _)
  gb := b.omitted_mask h (h.placement.le ..) (h.placement.len ..)
  rectangle := fun _ => b.age_rect h ..
  shallow := by
    obtain ⟨t,st,l⟩ := test.shallow r i s
    exact ⟨_,mul_le_mul' (above t st) le_rfl,l,b.basic h _ _ _ _ (by linarith only [st])⟩
  deep := by
    exact ⟨_,mul_le_mul' (above _ (by linarith only [h.A_pos,h.deep])) le_rfl,
      test.deep .., b.basic h _ _ _ _ (by linarith only [h.deep])⟩

variable {M : ℝ} (high : 2*n.budget ≤ M)
include high

private theorem step (i : Fin n.P.n) (r : R) {s}
    (hs : s ∈ jumps n.Z.crown) {C}
    (cx : C ≤ n.D.full B 0)
    (above : ∀ t > s, n.Z.inAge n.D B n.P.n (i.val+1) r t ≤ C) :
    let C' := C ⊔ n.Z.inAge n.D B n.P.n (i.val+1) r s
    let k := n.P.k i
    let p := fun X => capital (atZero F B) (atZero J B) (n.P.V B 0) M k (X * (W.H n.L.U).full)
    p C' - p C ≤ (W.r n.L.U * (n.error - k*(M + n.budget)) - W.r n.L.U * k * s) *
      (len C' - len C) := by
  refine ((b.good_cell h test i r hs cx above).bound
    (Chord.zero_ceil (b.high.mono high) _)).trans ?_
  rw [W.rk_H, mul_assoc _ _ s, ← mul_sub]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h.reg.pos.le)
    (sub_nonneg.mpr (len_mono le_sup_left))
  unfold error
  linarith only [mul_le_mul_of_nonneg_left (h.placement.bound i) h.A_pos.le]

private theorem bin (i : Fin n.P.n) :
    let p := fun X => margin (atZero F B) (atZero J B) M
      ((X * (W.H n.L.U).full) ⊓ n.P.V B 0)
    let g := n.D.page B n.P.n
    p (g (i.val+1)) - p (g i.val) ≤
      W.r n.L.U * (n.error - n.P.k i * M) * (len (g (i.val+1)) - len (g i.val)) := by
  have avg (j) (hj : j ≤ n.P.n) :
      reward (atZero F B) (n.D.page B n.P.n j * (W.H n.L.U).full) =
        len (n.D.page B n.P.n j) * W.r n.L.U * n.Dall.mean F := by
    rw [← W.rk_H n.L.U, Ob.rk, page, ← Cut.len_mul (h.drum.panel_le ..) le_rfl,
      ← h.drum.panel_extend]
    exact h.dall.panel_reward b.upper b.tight (age_le B h.placement.pos hj)
  have tel := h.ridge.telescope h.drum h.scores.crown.toChord h.placement.pos i
    (fun X => capital (atZero F B) (atZero J B) (n.P.V B 0) M (n.P.k i)
      (X * (W.H n.L.U).full)) _ _ (fun r s hs C cx above => b.step h test high i r hs cx above)
  unfold capital at tel
  rw [avg _ i.isLt, avg _ i.isLt.le] at tel
  have w : 0 ≤ len (n.D.page B n.P.n (i.val+1)) - len (n.D.page B n.P.n i.val) := by
    rw [h.drum.page_width h.placement.pos]
    exact div_nonneg (W.r_nonneg _) (Nat.cast_nonneg _)
  dsimp only
  linarith only [tel, mul_le_mul_of_nonneg_left b.mean
    (mul_nonneg (mul_nonneg (h.k_nn i) h.reg.pos.le) w)]

private theorem total (v : n.Dall.Stable B (n.P.V B)) :
    reward (atZero F B) (n.P.V B 0) - reward (atZero J B) (n.P.V B 0) ≤
      n.error * W.r (n.Dall.S B 0) +
      M * (len (n.P.V B 0) - W.r (n.Dall.S B 0)*(𝔼 i, n.P.k i)) := by
  have t := h.drum.telescope_pages h.placement.pos
    (fun X => margin (atZero F B) (atZero J B) M
      ((X * (W.H n.L.U).full) ⊓ n.P.V B 0))
    (fun i => W.r n.L.U * (n.error - n.P.k i * M)) (b.bin h test high)
  let : Nonempty (Fin n.P.n) := ⟨⟨0,h.placement.pos⟩⟩
  rw [← n.dall_full, inf_eq_right.mpr (v.le_full _), Cut.bot_mul_cut, bot_inf_eq,
    ← Finset.mul_expect, Finset.expect_sub_distrib, ← Finset.expect_mul,
    Finset.expect_const Finset.univ_nonempty] at t
  simp only [margin, reward_bot, Cut.len_bot] at t
  rw [n.dall_rank]
  linarith only [t]

omit high

private theorem local_rank (v : n.Dall.Stable B (n.P.V B)) :
    W.r (n.Dall.S B 0) * n.L.theta ≤ len (n.P.V B 0) := by
  have : Nonempty (Fin n.P.n) := ⟨⟨0,h.placement.pos⟩⟩
  have low : n.L.theta ≤ 𝔼 i, n.P.k i :=
    (Finset.expect_const Finset.univ_nonempty _).symm.trans_le
      (Finset.expect_le_expect fun i _ => h.k i)
  refine (mul_le_mul_of_nonneg_left low (W.r_nonneg _)).trans ?_
  by_contra! bad
  let k := W.r (n.Dall.S B 0)*(𝔼 i, n.P.k i) - len (n.P.V B 0)
  let q := n.error * W.r (n.Dall.S B 0) -
    (reward (atZero F B) (n.P.V B 0) - reward (atZero J B) (n.P.V B 0))
  obtain ⟨M,lt⟩ := exists_gt (max (2*n.budget) (q/k))
  obtain ⟨lo,hi⟩ := max_lt_iff.mp lt
  have e := (div_lt_iff₀ (show 0 < k from sub_pos.mpr bad)).mp hi
  unfold q k at e
  linarith only [e, b.total h test lo.le v]

theorem ordinary (v : n.Dall.Stable B (n.P.V B)) :
    reward (atZero F B) (n.P.V B 0) - reward (atZero J B) (n.P.V B 0) ≤
      (n.error + 2*n.c) * W.r (n.Dall.S B 0) := by
  have rank : len (n.P.V B 0) - W.r (n.Dall.S B 0)*(𝔼 i, n.P.k i) ≤
      W.r (n.Dall.S B 0) * (n.c / n.budget) := by
    rw [sub_le_iff_le_add', ← mul_add]; exact test.rank
  refine (b.total h test le_rfl v).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left rank
    (mul_nonneg (by norm_num) h.budget_pos.le)) _).trans_eq ?_
  field_simp [h.budget_pos.ne']

omit test

theorem rank :
    W.r (n.Dall.S n.box 0) * n.L.theta ≤ len (n.P.V n.box 0) := by
  apply b.local_rank h _ h.placement.splits.self
  simpa using h.placement.tests le_rfl

theorem bill_le [BackLocal] :
    n.Dall.bill n.box (atBox F n.box) (n.P.V n.box) -
      n.Dall.bill n.box (atBox J n.box) (n.P.V n.box) ≤
      n.box.nuHi * (n.error + 2*n.c) * W.r (n.Dall.S n.box 0) :=
  b.upper.bill_compare h.dall b.lower b.nn b.bright h.placement.splits
    (add_nonneg h.error_nonneg (by linarith only [h.c]))
    (fun _ hi => b.ordinary h (h.placement.tests hi) (h.placement.splits.stable hi))

end Balance
end OAI.NumberTheory.BSD.RADCOM.C14.Note
