module

public import OAI.NumberTheory.BSD.C14.Compare.Marker
public import OAI.NumberTheory.BSD.C14.Compare.Mesh
public import OAI.NumberTheory.BSD.C14.Tape.Fixed
import OAI.NumberTheory.BSD.C14.Tape.Rate
import OAI.NumberTheory.BSD.C14.Register.API
import OAI.NumberTheory.BSD.C14.Cost.PurseAPI
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.C14.Dual.Clear
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Budget for comparison

Finite lifting inequality. Construct `Tests` under the comparison bias,
using the live slot tests from Marker; this pays for the target via Mesh.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

set_option maxHeartbeats 40000

/-! ## Clean reflections

On the tape, reflection is a neutral flag. On the slot, reflection
respects band divisions and has rational levels.
-/

namespace OAI.NumberTheory.BSD.C14.Loom

variable {A : AC} [A.Tensor] [A.Ambient] [TapeResults]
  {pr : Set Nat.Primes} {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r}
  (ok : X.OK)
include ok

lemma OK.early_g_clear (f : X.Flags) (t w : ℝ) :
    (X.tape w).DClear (X.wire.g (X.early f) t w) := by
  have n := (ok.early_clear f w).neutral
  iterate 6 refine n.dclear_iInf (fun _ => ?_)
  rename_i d _ _ e a b
  exact (ok.early_clear f d).dcomap (X.trad r a ∘ᵦ X.trad p b) n

lemma OK.early_pulse_clear (f : X.Flags) (d t : ℝ) :
    (X.tape d).DClear (X.wire.pulse (X.early f) d t) := by
  have n w := (ok.early_clear f w).neutral
  rw [Wire.pulse, Wire.free, Wire.tail]
  split
  · next h =>
    exact ((ok.early_g_clear f t _).inf
      ((n _).dclear_bot.dcomap (X.trad r (sub_le_self _ h.1)) (n _))).dmap (X.trad p h.2) (n d)
  · exact (n d).dclear_bot

namespace GoodFlag

variable {f : X.Flags} (hf : X.GoodFlag f)
include hf

lemma clear_reflect (d : ℝ) (hd : 0 ≤ d) (t : ℝ) :
    (X.tape d).DClear (cut (X.reflect f (.tape d hd)) t) := by
  have h := hf.padded ok
  rw [reflect, cut_shift, (hf.raise _).cut_reflectPos_tape ok h]
  exact ok.early_pulse_clear ..

lemma dgood_level (h0 : 0 ≤ f) (B : Box) (t : ℝ) :
    (X.slot B 0).DGood ((X.antenna B).level (X.early f) t) := by
  rcases le_total t 0 with ht | ht
  · rw [Wire.Antenna.level_top _ _ ht]
    exact AC.Bundle.dgood_top _
  rw [(hf.sharp ok h0 B).level_eq ht le_rfl,
    ← ok.dgood_read_iff _ (t + (X.antenna B).m), ok.read_antenna_dcomap]
  exact (ok.early_g_clear f t _).dgood.dcomap _

lemma stable_reflect (B : Box) (t : ℝ) :
    X.Stable (cut (X.reflect f (.slot B)) t) := by
  refine ⟨hf.invariant_reflect_slot ok B t, ?_⟩
  have h := hf.padded ok
  rw [reflect, cut_shift, (hf.raise _).cut_reflectPos_slot ok h]
  exact (hf.raise _).dgood_level ok h ..

lemma split_reflect [SlotAPI] (B : Box) (t : ℝ) :
    X.Split (cut (X.reflect f (.slot B)) t) := by
  obtain ⟨σ, l⟩ := hf.len_level_reflect_slot ok t
  exact ok.split_of_rest (fun C => hf.stable_reflect ok C t)
    (fun h => (hf.rest_reflect_slot ok h t).ge) l B

end GoodFlag
end OAI.NumberTheory.BSD.C14.Loom

/-! ## Budget -/

namespace OAI.NumberTheory.BSD.C14.Loom

open Compare Wire

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} {X : Loom V p r} {B : Box}

section
variable [SlotAPI] [SharpAPI]

omit [SlotAPI] [SharpAPI] in
private lemma slope_le {a c : ℝ} (h : ∀ w : ℝ, w*a ≤ c) : a = 0 := by
  by_contra ha
  have l := h ((c+1)/a)
  rw [div_mul_cancel₀ _ ha] at l
  linarith only [l]

/-- Rate modularity by submodularity and arbitrary width. -/
lemma OK.rate_modular (ok : X.OK) {U W : X.Core B} (hu : X.Stable U) (hw : X.Stable W) :
    X.rate (U ⊓ W) + X.rate (U ⊔ W) = X.rate U + X.rate W := by
  rw [← sub_eq_zero]
  refine slope_le (c := X.fee B 0 U + X.fee B 0 W -
    (X.fee B 0 (U ⊓ W) + X.fee B 0 (U ⊔ W))) ?_
  intro w
  have f : X.fee B w (U ⊓ W) + X.fee B w (U ⊔ W) ≤ X.fee B w U + X.fee B w W := by
    rw [fee, fee, ok.read_inf, X.read_sup]
    exact (X.slot B w).fee_submod (hu.read ok _) (hw.read ok _)
  cash only [f, hu.fee_sub ok w 0, hw.fee_sub ok w 0,
    (hu.inf ok hw).fee_sub ok w 0, (hu.sup hw).fee_sub ok w 0]

end

namespace Audit

open Finset (range)

variable (a : X.Audit B)

/-- Level-test expense. -/
def expense (i : ℕ) : ℝ :=
  (X.tape a.d).fee (a.Y i)

/-- Paid by the step from the survivor at tested width. -/
def loss (i : ℕ) : ℝ :=
  X.fee B (a.w (i+1)) (a.live i) - X.fee B (a.w (i+1)) (a.live (i+1))

/-- Width growth budget. -/
def growth (i : ℕ) : ℝ :=
  a.d * X.rate (a.allowance i)

/-- Total error budget. -/
def error : ℝ :=
  (a.bias + 2 * a.d) * B.band.upper * (X.rho * B.m)

include a in
lemma project_inj [SlotAPI] {y z : ℝ} (t : ℝ) (l : y ≤ z) :
    Function.Injective (tint (V.place p) t (X.srad B r l)).dapply :=
  (a.ok.lrad_dbijective B a.ok.ne.symm t l).1

lemma fluid [A.TorsionComplete] [SlotAPI] [SharpAPI] : a.Fluid where
  project := a.project_inj
  ker hu _ hs := by
    filter_upwards [Filter.eventually_ge_atTop _] with t ht
    have l := hu.len_stop a.ok a.N hs ht
    rw [X.stop_eq _ _ _ hs] at l
    exact l
  modular := a.ok.rate_modular

lemma split_account [SlotAPI] (i : ℕ) : X.Split (a.account i) := by
  rw [account, a.cut_J]
  exact a.split.inf a.ok ((a.good.split a.ok B _).sup a.ok
    ((a.good.split a.ok B _).inf a.ok a.M.split))

variable [A.Ambient] [TapeResults]

lemma clear_H (w : ℝ) : (X.tape w).DClear (a.H w) :=
  a.ok.early_clear a.f _

lemma good_live (i : ℕ) : (X.slot B 0).DGood (a.live i) := by
  rw [← a.ok.dgood_read_iff _ (a.w i), a.read_live]
  exact (a.split.toStable.read a.ok _).inf ((a.clear_H _).dgood.dcomap _)

lemma good_read (i : ℕ) (w : ℝ) :
    (X.slot B w).DGood (X.read B w (a.live i)) :=
  (a.ok.dgood_read_iff _ w).mpr (a.good_live _)

lemma good_Z (i : ℕ) : (X.tape (a.w (i+1))).DGood (a.Z i) := by
  rw [a.Z_eq]
  exact (a.clear_H _).dgood.sup ((a.good_read ..).dmap _)

lemma good_Y (i : ℕ) : (X.tape a.d).DGood (a.Y i) := by
  rw [a.Y_eq]
  exact ((a.good_Z i).inf (a.fork i).pre.dgood_dker).dmap (a.fork i).suf

lemma joint (t : ℝ) (i : ℕ) : ((a.fork i).red (V.place p) t).Joint := by
  have n w := (a.clear_H w).neutral
  have k {y z} (f : X.tape y ⟶ᵦ X.tape z) :
      (V.place p).dspec t (X.tape z) f.fiber.dker = (tint (V.place p) t f).dker := by
    have l := (V.place p).dclear_dspec_dcomap t f (n y).dclear_bot (n z)
    rw [(V.place p).dspec_bot] at l
    exact l
  have h : (a.fork i).pre.fiber.dker ⊓ (a.fork i).suf.fiber.dker = ⊥ :=
    a.ok.wire_ok.joint (a.step i) (a.step_d i) (a.step_eq i)
  rw [Fork.Joint, ForkPair.red]
  dsimp only
  rw [← k, ← k, ← (V.place p).dclear_dspec_inf t
    ((a.fork i).pre.dclear_dker (n _) (n _)) ((a.fork i).suf.dclear_dker (n _) (n _)),
    h, (V.place p).dspec_bot]

lemma onto (t : ℝ) (i : ℕ) : Onto (V.place p) t (a.fork i).pre (a.H (a.w (i+1))) :=
  ((V.place p).dclear_dspec_dmap t _ (a.clear_H _) (a.clear_H _).neutral).symm

lemma expense_le (i : ℕ) : a.expense i ≤ (X.tape (a.w (i+1))).fee (a.Z i) := by
  rw [expense, Y_eq]
  apply ((a.fork i).suf.fee_dmap_le_of_neutral (a.clear_H _).neutral
    ((a.good_Z i).inf (a.fork i).pre.dgood_dker)).trans
  have h := (a.fork i).pre.fee_add_dmap_le (a.good_Z i)
  rw [a.pref_Z i, (a.clear_H _).fee_eq_zero, add_zero] at h
  exact h

lemma rebate (t : ℝ) (i : ℕ) : a.expense i + a.defect t i ≤ a.loss i := by
  apply (add_le_add_left (a.expense_le i) _).trans
  have r := (V.place p).rebate t (X.eval B (a.w (i+1))) (a.good_read i _)
    (a.clear_H _).dgood
  rw [V.wt_one, one_mul, AC.Place.deficit, ← a.Z_eq, ← a.live_step,
    (a.clear_H _).fee_eq_zero, add_zero] at r
  rw [loss, le_sub_iff_add_le', ← add_assoc]
  exact r

variable [SlotAPI]

lemma recovery [SharpAPI] :
    a.income + ∑ i ∈ range a.n, (a.expense i + a.leakage i) ≤
      ∑ i ∈ range a.n, a.loss i := by
  obtain ⟨t,h,w⟩ := a.fluid.win
  have le := a.leak_sum h w (a.joint t) (a.onto t) (a.project_inj t)
  have r := Finset.sum_le_sum (s := range a.n) fun i _ => a.rebate t i
  rw [Finset.sum_add_distrib] at r ⊢
  linarith only [le,r]

lemma split_allowance (i : ℕ) : X.Split (a.allowance i) :=
  a.split.inf a.ok (a.good.split_reflect a.ok ..)

lemma growth_bound :
    ∑ i ∈ range a.n, a.growth i ≤ a.income + B.m * X.rate a.U + a.error := by
  calc
    _ ≤ a.income + B.m * X.rate a.U + (a.bias + 2*a.d) * X.rate (⊤ : X.Core B) := by
      have x := Rated.sum (range a.n)
        (fun i _ => ((a.split_allowance i).rated a.ok).mul a.d)
      have y := Rated.sum (range a.n)
        (fun i _ => ((a.split_account (i+1)).rated a.ok).mul a.d)
      refine x.le ((y.add ((a.split.rated a.ok).mul B.m)).add
        (((a.ok.split_top B).rated a.ok).mul _)) ?_
      intro E h
      exact bias_mesh a.hd B.m_pos.le
        (a.cap_Λ.mono le_rfl (le_sub_iff_add_le.mpr a.large.le)) a.cap_J (a.fair h)
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [error, mul_assoc]
      apply mul_le_mul_of_nonneg_left _
        (add_nonneg a.bias_nn (mul_nonneg (by norm_num) a.hd))
      rw [← a.ok.len_top_slot B 0]
      exact ((a.ok.stable_top B).rate_bounds a.ok).2

variable [SharpAPI]

lemma live_growth (i : ℕ) :
    X.fee B (a.w (i+1)) (a.live i) - X.fee B (a.w i) (a.live i) ≤ a.growth i := by
  have h := (a.split_allowance i).toStable
  have l := a.ok.fee_sub_mono (a.good_live i) h.dgood (a.live_le i) (a.step i)
  rw [h.fee_sub a.ok, show a.w (i+1) - a.w i = a.d from tick_diff ..] at l
  exact l

lemma loss_bound :
    ∑ i ∈ range a.n, a.loss i ≤ X.fee B B.m a.U + a.income + a.error := by
  let c (i : ℕ) := X.fee B (a.w i) (a.live i)
  calc
    _ ≤ ∑ i ∈ range a.n, ((c i - c (i+1)) + a.growth i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := a.live_growth i
      unfold c loss
      linarith only [h]
    _ ≤ _ := by
      have start : c 0 = X.fee B 0 a.U := by unfold c; rw [a.live_zero, w, tick_zero]
      have stop : c a.n = 0 := by unfold c; rw [a.live_end, X.fee_bot]
      rw [Finset.sum_add_distrib, Finset.sum_range_sub', start, stop]
      linarith only [a.growth_bound, a.split.toStable.fee_sub a.ok B.m 0]

/-- Finite lifting certificate. -/
lemma tests :
    Tests (V.place p) a.T a.d (X.tape a.d) a.D
      (X.rho * X.mean a.f + len a.U) (X.fee B B.m a.U + a.error) := by
  refine ⟨_, _, a.cap_D, fun i _ => a.good_Y i, a.sum_Y, ?_⟩
  change ∑ i ∈ range a.n, (a.expense i + a.leakage i) ≤ _
  linarith only [a.recovery, a.loss_bound]

end Audit

namespace Marker
variable [A.Ambient] [TapeResults] [SlotAPI] [SharpAPI]
  {f : X.Flags} {P d T bias : ℝ} {U : X.Core B}
  {w : Word A} {K : Frames w} {purse : Purse K.B} {N : Sites A}

/-- Applying the finite lifting certificate, with padding. The purse
cost here passes through a frame from an arbitrary positive mesh d. -/
lemma pay
    (ok : X.OK) (hf : X.GoodFlag f) (hU : X.Split U)
    (hp : K.Lifted (V.place p) T purse)
    (hd : 0 < d) (e : K.Frame (X.tape d) N)
    (hP : 0 < P) (depth : T ≤ B.depthLo p P)
    (M : X.Marker B)
    (measures : ∀ c, 0 ≤ X.raise f c → M.Measures (X.raise f c))
    (hb : 0 ≤ bias) (fair : M.Fair f P U bias) :
    purse.cost (e.lift (M.target f d hd.le)) / B.m ≤
      2 / T * (X.fee B B.m U / (X.rho * B.m) + (bias + 2*d) * B.band.upper) +
        M.θ - len U / (X.rho * B.m) + d / B.m := by
  obtain ⟨l,b,hl,hu⟩ := hf.slot_bounds ok
  let c := P - l
  have above : X.Above (X.raise f c) P := by
    simpa [c] using hl.raise c
  obtain ⟨n,hn⟩ := exists_tick_gt hd (b+c+B.m)
  let a : X.Audit B :=
    { ok := ok
      f := X.raise f c
      good := hf.raise c
      M := M
      measures := measures c ((X.above_zero _).mp (above.mono hP.le))
      U := U
      split := hU
      T := T
      Tpos := hp.pos
      P := P
      Ppos := hP
      depth := depth
      above := above
      bias := bias
      bias_nn := hb
      fair := fair.raise M ok hf c
      d := d
      hd := hd.le
      n := n
      bound := b+c
      below := hu.raise _
      large := hn }
  have rank : (X.tape d).rank = X.rho * d := by rw [ok.tape_rank, max_eq_left hd.le]
  have le : len (e.lift (M.target (X.raise f c) d hd.le)) = X.mean (X.raise f c) + B.m * M.θ := by
    rw [e.len_lift, M.len_target ok (hf.raise c), inv_mul_cancel_left₀ e.pos.ne']
  rw [← hp.sound.cost_shift _ c, ← e.lift_shift, ← M.target_raise ok hf]
  exact Tests.pay a.tests hp e hd.le B.m_pos ok.pos rank le

end Marker
end OAI.NumberTheory.BSD.C14.Loom
