module

public import OAI.NumberTheory.BSD.C15.Window
public import OAI.NumberTheory.BSD.C15.Drop.Drop
public import OAI.NumberTheory.BSD.C15.Independent.Detection
public import OAI.NumberTheory.BSD.C13.Change.Weight
public import OAI.NumberTheory.BSD.C06.Lex.Length
import OAI.NumberTheory.BSD.C15.Propagation.Market
import OAI.NumberTheory.BSD.C15.Mixed.Weight
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
import OAI.NumberTheory.BSD.C15.Pencil.Transfer
import OAI.NumberTheory.BSD.Cat.Neutral.Semistable
import OAI.NumberTheory.BSD.C13.CashRat

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C15.Propagation

open BSD.AC ShaFiniteness Stage HeckeWeil.AR Filter Mixed PK
open scoped HeckeWeil.AR.DualLen BSD.CashRat

variable {X : Case} {S : ArithSys} (F : Bank X S)
variable (p : Nat.Primes) (R : ℝ) (i : Fin X.a) (c : ℚ)

local notation "pair" => slot X i
local notation "line" k:arg w:arg => Pair.line (slot X i k) c w

/-- Sale at p; horizontal size and ledger; alignment and X-pencil test. -/
private def market : Market (S.place p) R where
  B k w := F.obj (line k w)
  L k w := F.saleLat p R (pair k) c w
  align k w j u := F.Aligned (line k w) (line j u) (pair k).z (pair j).z
  kill k w U a r :=
    (F.gen (line k w) U).Kill (Weier.X.weight (pair k).z) (Weier.X.pencil X.E (pair k).z a) r

local notation "M" => market F p R i c

private def beam (k N : ℕ) : Beam F i c k :=
  ⟨(M).m k N, (M).beam k N⟩

local notation "B" => beam F p R i c

private lemma unary (k : ℕ) (w : ℚ) : (line k w).Unary (pair k).z w :=
  (slot_valid ..).unary c w

private lemma join {k j : ℕ} (apart : k ≠ j) (w u : ℚ) :
    (line k w).Join (line j u) ((line k w) + (line j u)) :=
  (unary i c k w).join (unary i c j u).toValid (slot_apart_n apart).line

variable {F p R i c}
variable {W : ℚ}

private lemma shop [Sale] [PureAPI] [LexLength] [Horiz.PlainAPI] [C13.CenterLaw]
    (rate : 0 < R) (k : ℕ) {w : ℚ} (hw : 0 < w) :
    Shop R w ((M).L k w) := by
  have x := slot_valid X i k
  have neut := F.neutral_line x c w
  refine ⟨rate, Rat.cast_pos.mpr hw, neut, F.rank_line x c hw.le, S.n_place p, ?_, ?_⟩
  · exact anchor_zero.symm.trans_le (F.cap_saleLat p rate x c hw.le).1
  · refine (F.mass_sale p rate x c hw.le).trans ?_
    rw [neut.mass_zero]
    ring

private lemma Y_ne [Sale]
    (large : 0 < W) (ret : C14.Return F p R W i c)
    (sh : Shop R W ((M).L 0 W)) :
    (M).Y W ≠ ⊥ := by
  obtain ⟨Y, h⟩ := ret
  refine sh.occupied _ ?_ h.good h.ne h.fee h.gap
  exact F.saleLat_le_tile p sh.rate (slot_valid ..) c large.le _

private lemma detect [DetectionAPI] [TestAPI] [MarkAPI] [SectionsAPI] [SplitAPI]
    (large : 0 < W) (ne : (M).Y W ≠ ⊥)
    (k : ℕ) (apart : k ≠ 0) :
    ∃ a, (M).Detects k a W := by
  have lo : 0 < 2 * depth W := mul_pos (by decide) (depth_pos large)
  have hi : 30 * (2 * depth W) < W := by cash only [large] unfold [depth, δ]
  obtain ⟨a, bad⟩ := F.exists_not_kill_pencil_gen (unary i c 0 W) Weier.X lo hi ne
  refine ⟨a, ?_⟩
  intro w r _ hw U n kill align
  apply bad
  refine Bank.Aligned.transfer align (join i c apart w W)
    (unary i c k w) (unary i c 0 W).mem n kill ?_
  rw [Weier.degree_X]
  cash only [hi, hw]

private lemma dker_bound {L K : S.A.Bundle} (g : L.fiber ⟶ₒ K.fiber) :
    K.rank - L.rank ≤ len g.dker := by
  have h := (g.dmap ⊤).len_le_vol
  rw [Obj.Hom.len_dmap, gap_eq, Obj.DCut.len_top, top_inf_eq] at h
  exact sub_le_comm.mp h

private lemma long [MarkAPI] [PureAPI] [LexLength] [Horiz.PlainAPI]
    (k : ℕ) {w r : ℚ} (a : Fin 2) (hr : 0 < r) (hw : 2*r < w) :
    ∃ T : ((M).B k w).DCut, 2*(r:ℝ) ≤ len T ∧ ∀ U ≤ T, (M).kill k w U a r := by
  have hx := unary i c k w
  have sec := Weier.X.pairPK_none X.E hx.mem a
  refine ⟨_, ?_, fun _ h => F.kill_gen_of_le (sec.step hx.toValid r) sec hr h⟩
  refine le_trans ?_ (dker_bound _)
  rw [F.rank_unary hx (by cash), F.rank_unary (hx.dec_weight Weier.X r)]
  · rw [Weier.degree_X]; cash only []
  · rw [Weier.degree_X]; cash only [hw]

private lemma ready [Sale] [PureAPI] [LexLength] [Horiz.PlainAPI] [C13.CenterLaw]
    [DetectionAPI] [TestAPI] [MarkAPI] [SectionsAPI] [SplitAPI] [Drop]
    (rate : 0 < R) (small : dropCost X / R ≤ δ)
    (large : 0 < W) (ret : C14.Return F p R W i c) :
    (M).Ready W (dropCost X / R) where
  Wpos := large
  small := small
  shop := shop rate
  detect := detect large (Y_ne large ret (shop rate 0 large))
  long := long
  drop := by
    intro k j apart w₁ w₂ v₁ v₂ e p₁ p₂ s₁ s₂ he th s t d U V x y bad hd
    let deal : Trade X :=
      ⟨pair k, pair j, c, v₁, v₂, w₁, w₂, e, slot_valid .., slot_valid ..,
        slot_apart_n apart, (label_slot_u ..).trans (label_slot_u ..).symm,
        p₁, p₂, s₁, s₂, he, th⟩
    obtain ⟨Z, n, le, kill⟩ := F.drop deal rate x y hd bad
    exact ⟨ne_bot_of_le_ne_bot n le, fun _ _ _ _ k => ⟨Z, le, n, kill k⟩⟩

section

variable {penalty : ℝ} (h : (market F p R i c).Ready W penalty)
include h

private lemma beam_good {k N : ℕ} (hk : k ≠ 0) (hN : Large W N) :
    (B k N).Good R N := by
  obtain ⟨lo, hi, ne, good, fee⟩ := h.beam_good hk hN
  exact ⟨lo, hi, ne, good, fee⟩

private lemma sees [SplitAPI]
    {k j n N : ℕ} (apart : k ≠ j) (hk : k ≠ 0)
    (hN : Large W N) (hn : Allowed W n) (fit : n ≤ N) :
    (B k N).Sees j n ((M).T j n) :=
  Bank.Aligned.symm (h.align_T apart hk hN hn fit) (join i c apart _ _)

private lemma comparing [Sale]
    {k : ℕ} (hk : k ≠ 0) {w : ℚ} (hw : Large W w) :
    C14.Comparing (S.place p) R w ((M).B k w)
      (F.J (line k w) (pair k).z.row 0 (1e-8 * w)) ((M).T k w) := by
  have pos := hw.pos h.Wpos
  have sh := h.shop k pos
  refine ⟨sh.good _, ?_, sh.fee_le ?_, sh.gap_le _ ?_ _ rfl⟩
  · rw [sh.rank]
    exact h.fraction hk hw
  · cash only [] unfold [β]
  · exact F.tile_le_saleLat p sh.rate (slot_valid ..) c pos.le _

private lemma admissible [Sale]
    {k n : ℕ} (hk : k ≠ 0) (hn : Allowed W n) :
    C14.Admissible F p R i c k n ((M).T k n) := by
  have t := comparing h hk hn.large
  rw [Rat.cast_natCast] at t
  exact t

private lemma window [Sale] [SplitAPI]
    (cmp : C14.Compare F p R i c) :
    Nonempty (Window F R i c) := by
  obtain ⟨n, hn⟩ := exists_allowed W
  obtain ⟨ρ, pos, lt, cmp⟩ := cmp n hn.pos
  refine ⟨⟨n, ρ, hn.pos, pos, lt, B 3, B 4, ?_, ?_⟩⟩
  · filter_upwards [eventually_large W, eventually_ge_atTop 3] with N hN big
    refine ⟨beam_good h (by decide) hN, beam_good h (by decide) hN, ?_⟩
    exact h.align_beam (show (3:ℕ) ≠ 4 by decide) (by decide) (by decide) hN big
  · filter_upwards [cmp] with q hq
    have hn' := hn.mul q.prop.pos
    have h₁ := admissible h (k := 1) (by decide) hn
    have h₂ := admissible h (k := 2) (by decide) hn'
    filter_upwards [eventually_large W, eventually_ge_atTop n, eventually_ge_atTop (q.val*n)]
      with N hN fit fit'
    exact ⟨_, _, @hq _ _ h₁ h₂, h₁.good, h₂.good,
      h.T_ne (by decide) hn.large, h.T_ne (by decide) hn'.large,
      sees h (by decide) (by decide) hN hn fit,
      sees h (by decide) (by decide) hN hn' fit',
      sees h (by decide) (by decide) hN hn fit,
      sees h (by decide) (by decide) hN hn' fit'⟩

end

public theorem propagate [Sale] [PureAPI] [LexLength] [Horiz.PlainAPI] [C13.CenterLaw]
    [DetectionAPI] [TestAPI] [MarkAPI] [SectionsAPI] [SplitAPI] [Drop] :
    Propagate := by
  constructor
  intro X h R₀
  obtain ⟨S, F, h⟩ := h
  obtain ⟨p, R, W, _, rate, lower, large, h⟩ := h (max R₀ (dropCost X / δ))
  obtain ⟨lower, bound⟩ := max_le_iff.mp lower
  have small : dropCost X / R ≤ δ := by cash only [rate, bound] unfold [δ]
  refine ⟨R, lower, S, F, fun i => ?_⟩
  obtain ⟨c, hc, ret, cmp⟩ := h i
  refine ⟨c, ?_, window (ready rate small (zero_lt_one.trans_le large) ret) cmp⟩
  rwa [Rat.cast_intCast]

end OAI.NumberTheory.BSD.C15.Propagation
