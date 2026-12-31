module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.PermitAPI
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Anchoring traces with sparse masks

For pricing an arbitrary pairing we insert phase-space partitions
at sparsely chosen sites. We keep a choice from each partition
without significant loss. After imposing these masks, *all viable
traces* agree at the partition sites to infinitesimal accuracy. The
masks are inexpensive enough for the Ci kernel expansion.

This is used a few times in succession: the sparse anchors can be
chosen adaptively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

public section
noncomputable section
open scoped FilterAll Ultra.Grow
open Param Ultra Set Ch Filter

open scoped FastInstances FastInstances.Normed ContDiff Topology

local notation "ly" => Budget.level YY

/-! ### Partition of a line -/

open Real (smoothTransition)

private def cutoff (N i : ℕ) (x : ℝ) : ℝ :=
  if i = 0 then 1 else if i ≤ N then smoothTransition (x-i) else 0

/-- From index 0 to N (inclusive), shoulders at the ends. -/
private def strip (N i : ℕ) (x : ℝ) : ℝ :=
  cutoff N i x - cutoff N (i+1) x

private theorem strip_sum (N : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (N+1), strip N i x = 1 := by
  unfold strip
  rw [Finset.sum_range_sub' (fun i => cutoff N i x)]
  simp [cutoff]

private theorem strip_bound (N i : ℕ) (x : ℝ) : |strip N i x| ≤ 1 := by
  have h (j : ℕ) : cutoff N j x ∈ Icc 0 1 := by
    unfold cutoff
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  exact abs_le.mpr ⟨(neg_le_sub_iff_le_add.mpr ((h _).2.trans
    (le_add_of_nonneg_left (h _).1))), (sub_le_self _ (h _).1).trans (h _).2⟩

private theorem strip_supp {N i : ℕ} {x : ℝ} (hx : x ∈ Icc 0 (N:ℝ))
    (h : strip N i x ≠ 0) : |x - i| ≤ 2 := by
  rw [abs_le]
  constructor
  all_goals by_contra! g; apply h
  · have hi : i ≠ 0 := by rintro rfl; push_cast at g; linarith [hx.1]
    unfold strip cutoff
    rw [ite_eq_right hi, ite_eq_right (Nat.succ_ne_zero _),
      Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by push_cast; linarith)]
    simp
  · have hi : i+1 ≤ N := by exact_mod_cast (show (i:ℝ)+1 ≤ N by linarith [hx.2])
    unfold strip cutoff
    rw [ite_eq_left (show i ≤ N by omega), ite_eq_left hi,
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by push_cast; linarith)]
    simp

variable [Scale]
section
variable [Fact Scale.Ok]

private theorem typed_step (x : Hy ℝ) : Typed 0 0 smoothTransition x := by
  by_cases lo : Ev (x < 0)
  · exact Typed.zero.congr (lo.mono fun h =>
      (gt_mem_nhds h).mono fun _ hy => Real.smoothTransition.zero_of_nonpos hy.le)
  by_cases hi : Ev (1 < x)
  · refine (Typed.const (c := 1) (by simp only [norm_one, Real.rpow_zero]; exact .rfl)).congr ?_
    exact hi.mono fun h =>
      (lt_mem_nhds h).mono fun _ hy => Real.smoothTransition.one_of_one_le hy.le
  have hx : Ev (x ∈ Icc 0 1) :=
    filter_all _ => ⟨le_of_not_gt ¡(ev_not.mpr lo), le_of_not_gt ¡(ev_not.mpr hi)⟩
  exact (Warm.of_compact (.const _) (.of_forall (fun h => isCompact_Icc h)) hx).typed (.const _)
    (.of_forall fun _ _ => Real.smoothTransition.contDiff.contDiffAt)

private theorem typed_cutoff (N i : Hy ℕ) (x : Hy ℝ) :
    Typed 0 0 (cutoff N i) x := by
  by_cases hi : Ev (i = 0)
  · exact (Typed.const (c := 1) (by simp only [norm_one, Real.rpow_zero]; exact .rfl)).congr
      (hi.mono fun h => .of_forall fun _ => ite_eq_left h)
  have nz := ev_not.mpr hi
  by_cases hz : Ev (i ≤ N)
  · exact (typed_step (-(i:ℝ) + x)).shift.congr <| filter_all _ => .of_forall fun y => by
      rw [cutoff, ite_eq_right ¡nz, ite_eq_left ¡hz, sub_eq_neg_add]
  exact Typed.zero.congr <| filter_all _ => .of_forall fun y => by
    rw [cutoff, ite_eq_right ¡nz, ite_eq_right ¡(ev_not.mpr hz)]

private theorem typed_strip (N i : Hy ℕ) (x : Hy ℝ) :
    Typed 0 0 (strip N i) x :=
  (typed_cutoff N i x).sub (typed_cutoff N (i+1) x)

/-! ### Seven coordinates for a mixed face of a short-step kernel -/

private abbrev Feature := Option (Fin 3 ⊕ Fin 3)

private def feature (j : Feature) (x k : V 3) : ℝ :=
  match j with
  | none => Real.log (rad k)
  | some (.inl i) => dir k i
  | some (.inr i) => x i

omit [Scale] [Fact Scale.Ok] in
private theorem warm {k : Hy (V 3)} (h : ‖k‖ ≐[ly] 1) :
    Warm (· ≠ 0) k := by
  obtain ⟨y, sy, _, g⟩ := Warm.of_lim h.1
  refine ⟨y, sy, ?_, g⟩
  by_contra e
  have d : Ev (dist k y = ‖k‖) :=
    (ev_not.mpr e).mono fun e => by rw [show y = 0 from not_not.mp e, dist_zero_right]
  exact g (by ugrow [d, h])

private theorem typed_feature (j : Feature) (z : Hy Args) {K : Hy ℝ} (pos : Ev (0 < K))
    (nz : ‖z.2.2.2‖ ≐[ly] 1) :
    Typed 0 0 (fun w : Args =>
      feature j w.2.2.1 (K • w.2.2.2) - feature j z.2.2.1 (K • z.2.2.2)) z := by
  have hz := (Typed.id_sub (p := 0) (x := z)).snd.snd
  rcases j with _ | (i|i)
  · have hlog : Typed 0 0 (fun k => Real.log (rad k)) z.2.2.2 :=
      (warm nz).typed (.const _) (.of_forall fun _ hu =>
        (contDiffAt_rad hu).log (rad_pos_iff.mpr hu).ne')
    refine ((hlog.comp_centered (f := fun w : Args => w.2.2.2) hz.snd).center).congr ?_
    have np : Ev (0 < ‖z.2.2.2‖) := by ugrow [nz]
    filter_upwards [pos, np] with _ hp np
    have uz := norm_pos_iff.mp np
    have m : ∀ᶠ w : Args in 𝓝 z, w.2.2.2 ≠ 0 :=
      continuous_snd.snd.snd.continuousAt.eventually (eventually_ne_nhds uz)
    exact m.mono fun w uw => by
      simp only [feature, rad_smul, abs_of_pos hp,
        Real.log_mul hp.ne' (rad_pos_iff.mpr uz).ne',
        Real.log_mul hp.ne' (rad_pos_iff.mpr uw).ne', add_sub_add_left_eq_sub]
  · have hd := (warm nz).typed (.const dir) (.of_forall fun _ hu => contDiffAt_dir hu)
    refine (((hd.comp_centered (f := fun w : Args => w.2.2.2) hz.snd).apply i).center).congr <|
      pos.mono fun hp => .of_forall fun w => ?_
    simp only [feature, dir_smul hp]
  · exact hz.fst.apply i

private def line (r : ℝ) (j : Feature) (x k : V 3) : ℝ :=
  r ^ 3 + r * feature j x k

/-- Mask by a strip in the chosen coordinate. -/
private def stripe (r : ℝ) (j : Feature) (N i : ℕ) : Band :=
  fun _ _ x k => strip N i (line r j x k)

omit [Scale] [Fact Scale.Ok] in
private theorem stripe_sum (r : ℝ) (j : Feature) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), stripe r j N i = 1 := by
  funext s t x k
  simp only [Finset.sum_apply, stripe, strip_sum]
  rfl

private theorem stripe_mask (j : Feature) (N i : Hy ℕ) (C : Hy Studio) :
    Band.MaskAt 0 C (stripe L j N i) where
  bounded := fun _ _ _ _ _ _ _ => .of_forall (strip_bound ..)
  typed {K e s t} {x u} h := by
    simp only [zero_mul]
    let z : Hy Args := (s,t,x,u)
    let f : Hy (Args → ℝ) := fun w => line L j w.2.2.1 (K • w.2.2.2)
    have hf : Typed 0 0 (fun w => f w - f z) z := by
      simp only [f, line, add_sub_add_left_eq_sub, ← mul_sub]
      exact (typed_feature j z h.rng.pos h.norm).const_smul scaleOk.L_sub.1
    exact (typed_strip _ _ _).comp_centered (f := f) hf

omit [Scale] [Fact Scale.Ok] in
private theorem same_rad (k : Hy (V 3)) : rad k ≐[ly] ‖k‖ := by
  have a : Ev (‖k‖ ≤ rad k) := .of_forall (norm_le_rad _)
  have b : Ev (rad k ≤ Real.sqrt (3:ℕ) * ‖k‖) := .of_forall (rad_le _)
  ugrow [a,b]

private theorem feature_bound (j : Feature) {x k : Hy (V 3)}
    (hx : Ev (‖x‖ ≤ 0.5)) (hk : Ev (1 < rad k ∧ rad k ≤ hh ^ (-2:ℝ))) :
    feature j x k ≲[ly] L := by
  rcases j with _ | (i | i) <;> simp only [feature]
  · have h : Ev (0 ≤ Real.log (rad k) ∧ Real.log (rad k) ≤ 2 * L) := by
      filter_upwards [hk, scaleOk.pos] with _ hk pos
      refine ⟨Real.log_nonneg hk.1.le, (Real.log_le_log (zero_lt_one.trans hk.1) hk.2).trans ?_⟩
      rw [Real.log_rpow pos, neg_mul, L, Real.log_inv, mul_neg]
    ugrow [h]
  · have h : Ev (|dir k i| ≤ 1) :=
      hk.mono fun hk => ((norm_le_pi_norm (dir k) i).trans (norm_le_rad _)).trans
        (rad_dir (rad_pos_iff.mp (zero_lt_one.trans hk.1))).le
    ugrow [h, scaleOk.one_strict_L]
  · have h : Ev (|x i| ≤ 0.5) := hx.mono fun h => (norm_le_pi_norm x i).trans h
    ugrow [h, scaleOk.one_strict_L]

private def rows (r : ℝ) : ℕ := ⌈2 * r ^ 3⌉₊

private theorem rows_size : ((rows L : ℕ) : ℝ) + 1 ≲[ly] L ^ 4 := by
  have e : Ev ((rows L : ℝ) ≤ 2 * L ^ 3 + 1) :=
    scaleOk.L_pos.mono fun hp => (Nat.ceil_lt_add_one (by positivity)).le
  have p : Ev (0 ≤ (rows L : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [e, p, scaleOk.one_strict_L, scaleOk.L_pos]

private theorem line_mem (j : Feature) {x k : Hy (V 3)} (h : feature j x k ≲[ly] L) :
    Ev (line L j x k ∈ Icc 0 (rows L : ℝ)) := by
  have g : Ev (|L * feature j x k| ≤ L ^ 3) := by
    ugrow [h, scaleOk.one_strict_L, scaleOk.L_pos]
  filter_upwards [g] with _ h'
  unfold line rows
  constructor
  · linarith only [abs_le.mp h']
  · exact le_trans (by linarith only [abs_le.mp h']) (Nat.le_ceil (2 * L ^ 3))

private theorem stripe_pin (j : Feature) {b : Hy ℕ} {x x' k k' : Hy (V 3)}
    (m : feature j x k ≲[ly] L) (n : feature j x' k' ≲[ly] L)
    (h : Ev (strip (rows L) b (line L j x k) ≠ 0))
    (g : Ev (strip (rows L) b (line L j x' k') ≠ 0)) :
    feature j x k - feature j x' k' ≺[ly] 1 := by
  have e : Ev (|L * (feature j x k - feature j x' k')| ≤ 4) := by
    filter_upwards [line_mem j m, line_mem j n, h, g] with _ m n h g
    have a := abs_le.mp (strip_supp m h)
    have b := abs_le.mp (strip_supp n g)
    unfold line at a b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  ugrow [e, scaleOk.one_strict_L]

section
omit [Scale] [Fact Scale.Ok]

private theorem pin_pos {x y : Hy (V 3)} (h : ∀ i : Fin 3, x i - y i ≺[ly] 1) :
    ‖x - y‖ ≺[ly] 1 := by
  have e : Ev (‖x-y‖ ≤ ∑ i, |x i - y i|) := .of_forall (by
    intro
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro
    exact Finset.single_le_sum (f := fun i => |x i - y i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
  simp only [Fin.sum_univ_three] at e
  ugrow [e, h 0, h 1, h 2]

private theorem pin_ratio {a b : Hy ℝ} (ha : Ev (0 < a)) (hb : Ev (0 < b))
    (h : Real.log a - Real.log b ≺[ly] 1) :
    a - b ≺[ly] b := by
  have e : Ev (|(a-b) / b| ≤ 2 * |Real.log a - Real.log b|) := by
    have e : Ev (|Real.log a - Real.log b| ≤ 1) := by ugrow [h]
    filter_upwards [e, ha, hb] with _ e ha hb
    have q := Real.abs_exp_sub_one_le e
    rw [sub_div, div_self hb.ne']
    rwa [Real.exp_sub, Real.exp_log ha, Real.exp_log hb] at q
  ugrow [e, h, hb]

private theorem pin_mom {k q : Hy (V 3)} (hk : Ev (k ≠ 0)) (hq : Ev (q ≠ 0))
    (d : ‖dir k - dir q‖ ≺[ly] 1)
    (h : Real.log (rad k) - Real.log (rad q) ≺[ly] 1) :
    ‖k - q‖ ≺[ly] ‖q‖ := by
  have a := pin_ratio (hk.mono rad_pos_iff.mpr) (hq.mono rad_pos_iff.mpr) h
  have b : Ev (‖k - q‖ ≤ |rad k - rad q| + rad q * ‖dir k - dir q‖) := by
    filter_upwards [hk] with _ hk
    have e : k - q = (rad k - rad q) • dir k + rad q • (dir k - dir q) := by
      rw [sub_smul, smul_sub, rad_smul_dir, rad_smul_dir]
      abel
    rw [e]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (rad_nonneg _)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
      ((norm_le_rad _).trans (rad_dir hk).le)) le_rfl
  ugrow [a, d, b, same_rad q]

end

end

/-! ### Refinement -/

variable [Clock] [Drum] [Gait]

/-- A trace surviving M. -/
@[expose] def Live (D : Hy Shot) (M : Hy Masks) (T : Hy Trace) : Prop :=
  Viable D T ∧ Ev (T.passes M)

/-- Economic refinements before computing the passage kernels. -/
structure Refinement (D : Hy Shot) (M N : Hy Masks) : Prop where
  mask : AllowsAt 0 D.C N D.G
  le : ‖D.read M‖ ≲[sub] ‖D.read N‖
  subset {T : Hy Trace} : Live D N T → Live D M T

variable {D : Hy Shot} {M N : Hy Masks}

theorem Refinement.refl (hm : AllowsAt 0 D.C M D.G) : Refinement D M M := ⟨hm, .rfl, id⟩

theorem Refinement.trans {P : Hy Masks} (e : Refinement D M N) (g : Refinement D N P) :
    Refinement D M P :=
  ⟨g.mask, e.le.trans g.le, fun l => e.subset (g.subset l)⟩

theorem Refinement.live (e : Refinement D M N) (r : Rolling D) (h : 1 ≲[powb] ‖D.read M‖) :
    ∃ T : Hy Trace, Live D N T :=
  r.viable (e.mask.mono r.ok (.of_forall (by intro; norm_num))) (h.trans (e.le.mono sub_le_powb))

theorem Live.leftFactor {T : Hy Trace} (h : Live D (M * N) T) : Live D M T :=
  ⟨h.1, h.2.mono fun e => ((T.passes_mul ..).mp e).1⟩

theorem Live.rightFactor {T : Hy Trace} (h : Live D (M * N) T) : Live D N T :=
  ⟨h.1, h.2.mono fun e => ((T.passes_mul ..).mp e).2⟩

namespace Rolling
variable (r : Rolling D)
include r

private theorem at_site {T : Hy Trace} (v : Viable D T) (j : Feature)
    {i : Hy ℕ} (hi : Ev (i ∈ D.G.steps)) :
    feature j (T.q i).1 (T.p i).2 ≲[ly] L := by
  have a := v.site hi
  obtain ⟨e, h⟩ := r.engine.walk_band v.walk a
  change Studio.Range D.C ‖(T.p i).2‖ e at h
  have : Fact Scale.Ok := ⟨r.ok⟩
  apply feature_bound
  · exact filter_all _ => (¡r.engine.χ_supp) _ ((¡v.walk).gate i ¡a).aperture
  · have u : ‖(T.p i).2‖ ≲[sub] hh ^ (-1.6:ℝ) := h.upper r.ok
    have g := (r.ok.rpow_lt_rpow (.const (-1.6)) (.const (-2))).mpr
      (.of_forall (by intro; norm_num))
    have p : Ev (0 ≤ rad (T.p i).2) := .of_forall (rad_nonneg _)
    ugrow [u, h.huge r.ok, same_rad (T.p i).2, p, level_le_sub, g, r.ok.pos]

private def Pinned (D : Hy Shot) (z : Hy (Finset ℕ)) (M : Hy Masks) (j : Feature) : Prop :=
  ∀ T T' : Hy Trace, Live D M T → Live D M T' →
    ∀ i : Hy ℕ, Ev (i ∈ z) →
      feature j (T.q i).1 (T.p i).2 - feature j (T'.q i).1 (T'.p i).2 ≺[ly] 1

variable [EngineTheory] {z : Hy (Finset ℕ)} (hz : SparseCuts z)
  (subz : Ev (z ⊆ D.G.steps))
include hz subz

private theorem pin_one (hm : AllowsAt 0 D.C M D.G) (j : Feature) :
    ∃ N : Hy Masks, Refinement D M N ∧ Pinned D z N j := by
  have : Fact Scale.Ok := ⟨r.ok⟩
  obtain ⟨P, le, atz, other⟩ := extract r.ok hz subz (Finset.range (rows L+1))
    (.of_forall ⟨_, Finset.mem_range.mpr (Nat.succ_pos _)⟩)
    (by simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]; exact rows_size)
    (fun _ => stripe L j (rows L)) (.of_forall fun _ _ => stripe_sum ..) M
  have choose (i : Hy ℕ) (hi : Ev (i ∈ z)) :
      ∃ a : Hy ℕ, Ev (P i = stripe L j (rows L) a) := by
    obtain ⟨a, e⟩ := ev_exists.mp (filter_all _ => (¡atz) i ¡hi)
    exact ⟨a, e.right⟩
  refine ⟨M * P, ⟨hm.mul r.ok ?_, le, Live.leftFactor⟩, ?_⟩
  · intro i _
    by_cases hi : Ev (i ∈ z)
    · obtain ⟨a, e⟩ := choose i hi
      exact (stripe_mask ..).congr (e.mono Eq.symm)
    · exact Band.MaskAt.one.congr
        (filter_all _ => ((¡other) i ¡(ev_not.mpr hi)).symm)
  · intro T T' v v' i hi
    obtain ⟨a, e⟩ := choose i hi
    have hs : Ev (i ∈ D.G.steps) := filter_all _ => (¡subz) ¡hi
    have pass (T : Hy Trace) (v : Live D (M * P) T) :
        Ev (strip (rows L) a (line L j (T.q i).1 (T.p i).2) ≠ 0) := by
      filter_upwards [v.rightFactor.2, e, v.1.site hs] with _ g e hi
      have p := g i hi
      rw [Trace.test, e] at p
      exact p
    exact stripe_pin j (r.at_site v.1 j hs) (r.at_site v'.1 j hs) (pass T v) (pass T' v')

private theorem pin_all (hm : AllowsAt 0 D.C M D.G) :
    ∃ N : Hy Masks, Refinement D M N ∧ ∀ j, Pinned D z N j := by
  classical
  suffices ∀ s : Finset Feature, ∃ N : Hy Masks, Refinement D M N ∧ ∀ j ∈ s, Pinned D z N j by
    simpa only [Finset.mem_univ, forall_const] using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨M, .refl hm, by simp⟩
  | insert j s h ih =>
    obtain ⟨N, e, g⟩ := ih
    obtain ⟨P, f, p⟩ := r.pin_one hz subz e.mask j
    refine ⟨P, e.trans f, fun k hk => ?_⟩
    obtain rfl|hk := Finset.mem_insert.mp hk
    · exact p
    · exact fun T T' v v' => g k hk T T' (f.subset v) (f.subset v')

end Rolling

omit [Scale] [Clock] [Drum] [Gait] in
private theorem chain {a b c d : Hy (V 3)} :
    Ev (‖a - d‖ ≤ ‖b - a‖ + (‖b - c‖ + ‖c - d‖)) := by
  apply Ev.of_forall
  intro
  rw [norm_sub_rev b a]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub ..))

namespace Rolling

private theorem pin_samples {T T' : Hy Trace} {z : Hy (Finset ℕ)}
    (pin : ∀ j, Pinned D z M j)
    (v : Live D M T') (w : Live D M T)
    {i : Hy ℕ} (hi : Ev (i ∈ Ioo D.G.lo D.G.hi))
    (hz : Ev (i ∈ z)) (hz' : Ev (i-1 ∈ z)) :
    phaseErr (T.f.freq (D.G.time i)) (T'.f (D.G.time i)) (T.f (D.G.time i)) ≺[ly] 1 := by
  obtain ⟨p, q⟩ := w.1.samples hi
  obtain ⟨p', q'⟩ := v.1.samples hi
  have hx : ‖(T'.q (i-1)).1 - (T.q (i-1)).1‖ ≺[ly] 1 :=
    pin_pos fun j => pin (.some (.inr j)) _ _ v w _ hz'
  have hd : ‖dir (T'.p i).2 - dir (T.p i).2‖ ≺[ly] 1 :=
    pin_pos fun j => pin (.some (.inl j)) _ _ v w _ hz
  have pos := w.1.travels.follows.pos p.at_time
  have pp : Ev (0 < ‖(T.p i).2‖) := by ugrow [pos, p.same w.1]
  have pp' : Ev (0 < ‖(T'.p i).2‖) := by
    ugrow [v.1.travels.follows.pos p'.at_time, p'.same v.1]
  have hk := pin_mom (pp'.mono norm_pos_iff.mp) (pp.mono norm_pos_iff.mp)
    hd (pin none _ _ v w _ hz)
  have x : ‖(T'.f (D.G.time i)).1 - (T.f (D.G.time i)).1‖ ≺[ly] 1 := by
    ugrow [q.position w.1, q'.position v.1, hx,
      chain (a := (T'.f (D.G.time i)).1) (b := (T'.q (i-1)).1)
        (c := (T.q (i-1)).1) (d := (T.f (D.G.time i)).1)]
  unfold phaseErr
  ugrow [p.momentum w.1, p'.momentum v.1, hk, pos, p.same w.1, p'.same v.1,
    same_norm_of_small hk, x,
    chain (a := (T'.f (D.G.time i)).2) (b := (T'.p i).2)
      (c := (T.p i).2) (d := (T.f (D.G.time i)).2)]

end Rolling

/-- Coherence required at some grid cut. -/
@[expose] def AtCut (u : Hy ℝ) (T T' : Hy Trace) : Prop :=
  (T.f.beam g₀ u).gap (T'.f.beam g₀ u) ≺[ly] 1 ∧
    phaseErr (T.f.freq u) (T'.f u) (T.f u) ≺[ly] 1

namespace Rolling
variable (r : Rolling D)
include r

theorem near {T : Hy Trace} (v : Viable D T) {u : Hy ℝ}
    (hu : Ev (u ∈ Icc T.s T.t)) : NearTime D.l u :=
  r.engine.valid.near_of (filter_all _ => ⟨(¡v.good.fits).lo_le.trans (¡hu).1,
    (¡hu).2.trans (¡v.good.fits).le_hi⟩)

private theorem pin_cut {T T' : Hy Trace} (v : Viable D T) (v' : Viable D T')
    {u : Hy ℝ} (hu : Ev (u ∈ Icc T.s T.t)) (hu' : Ev (u ∈ Icc T'.s T'.t))
    (g : phaseErr (T.f.freq u) (T'.f u) (T.f u) ≺[ly] 1) :
    AtCut u T T' := by
  have near := r.near v hu
  have ne := (v.travels.follows.ok hu).mono (·.1)
  have ne' := (v'.travels.follows.ok hu').mono (·.1)
  have pos := ne.mono norm_pos_iff.mpr
  refine ⟨?_, g⟩
  have same : (T.f.beam g₀ u).freq ≐[ly] ‖(T.f u).2‖ :=
    r.engine.medium.norm_cov near ne
  have pk : Ev (0 < ‖(T.f.beam g₀ u).k‖) := by
    unfold Beam.freq at same
    ugrow [pos, same]
  have d : (T'.f.beam g₀ u).diff (T.f.beam g₀ u) ‖(T.f u).2‖ ≺[ly] 1 :=
    fun bad => g (bad.trans (onRay_diff_same_time r.engine.medium near ne' ne))
  have e : Ev (0 ≤ (T.f.beam g₀ u).gap (T'.f.beam g₀ u) ∧
      (T.f.beam g₀ u).gap (T'.f.beam g₀ u) ≤
        2 * (T.f.beam g₀ u).diff (T'.f.beam g₀ u) (T.f.beam g₀ u).freq) :=
    pk.mono fun pk => ⟨Beam.gap_nonneg .., Beam.gap_le_diff _ _ (norm_pos_iff.mp pk)⟩
  simp only [Beam.diff, Beam.freq, norm_sub_rev] at d e same
  ugrow [d, e, same, pk, pos]

end Rolling

@[expose] def Slot (D : Hy Shot) (i : Hy ℕ) : Prop := Ev (i ∈ Ioo D.G.lo D.G.hi)

theorem Viable.slot {T : Hy Trace} (v : Viable D T) {i : Hy ℕ} (hi : Slot D i) :
    Ev (D.G.time i ∈ Icc T.s T.t) := (v.samples hi).1.at_time

namespace Rolling
variable (r : Rolling D)
include r

/-- At sparse interior cuts, enforce agreement in phase space. -/
theorem anchor [EngineTheory] (hm : AllowsAt 0 D.C M D.G)
    {z : Hy (Finset ℕ)} (hz : SparseCuts z) :
    ∃ N : Hy Masks, Refinement D M N ∧
      ∀ T T' : Hy Trace, Live D N T → Live D N T' →
        ∀ i : Hy ℕ, Slot D i → Ev (i ∈ z) → AtCut (D.G.time i) T T' := by
  let s : Hy (Finset ℕ) := (z ∪ z.image (· - 1)) ∩ D.G.steps
  have hs : SparseCuts s := by
    have c : Ev (0 ≤ (s.card : ℝ) ∧ (s.card : ℝ) ≤ z.card + (z.card : ℝ)) := by
      apply Ev.of_forall
      intro
      refine ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast ((Finset.card_le_card (Finset.inter_subset_left (s₂ := D.G.steps))).trans
        (Finset.card_union_le z (z.image (· - 1)))).trans
        (Nat.add_le_add_left Finset.card_image_le _)
    unfold SparseCuts at *
    ugrow [c,hz]
  obtain ⟨N, f, p⟩ := r.pin_all hs (.of_forall fun h => Finset.inter_subset_right h) hm
  refine ⟨N, f, ?_⟩
  intro T T' v v' i hi hz
  have g : Ev (i ∈ s ∧ i-1 ∈ s) := by
    unfold Slot at hi
    filter_upwards [hi, hz] with _ hi hz
    rcases hi with ⟨a,b⟩
    exact ⟨Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hz,
        D.G.mem_steps.mpr (by omega)⟩,
      Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz),
        D.G.mem_steps.mpr (by omega)⟩⟩
  exact r.pin_cut v.1 v'.1 (v.1.slot hi) (v'.1.slot hi) (pin_samples p v' v hi g.left g.right)

end Rolling

/-! ### Sparse coarse anchors

We only need agreement at interior cuts (for the entrance and exit of
through passages). Put such cuts in time buckets of width √L and
take the extremes in each nonempty bucket.
-/

section
omit [Scale] [Clock] [Drum] [Gait]

private theorem brackets {l r w : ℝ} {s : Finset ℕ} (t : ℕ → ℝ)
    (h : ∀ i ∈ s, t i ∈ Icc l r) (hw : 0 < w) :
    ∃ z : Finset ℕ, z.card ≤ (⌊(r-l)/w⌋₊ + 1) * 2 ∧
      ∀ i ∈ s, ∃ j ∈ s, ∃ k ∈ s, j ∈ z ∧ k ∈ z ∧
        t i ∈ Icc (t j) (t k) ∧ t k - t j ≤ w := by
  let idx (i : ℕ) := ⌊(t i - l)/w⌋₊
  have pair (n : ℕ) :
      ∃ z : Finset ℕ, z.card ≤ 2 ∧
        ∀ i ∈ s, idx i = n →
          ∃ j ∈ s, ∃ k ∈ s, j ∈ z ∧ k ∈ z ∧
            t i ∈ Icc (t j) (t k) ∧ t k - t j ≤ w := by
    let b := s.filter (fun i => idx i = n)
    by_cases hn : b.Nonempty
    · obtain ⟨j, hj, lo⟩ := b.exists_min_image t hn
      obtain ⟨k, hk, hi⟩ := b.exists_max_image t hn
      obtain ⟨hj, ej⟩ := Finset.mem_filter.mp hj
      obtain ⟨hk, ek⟩ := Finset.mem_filter.mp hk
      refine ⟨{j,k}, (Finset.card_insert_le ..).trans (by simp),
        fun i h₁ h₂ => ?_⟩
      have ib : i ∈ b := Finset.mem_filter.mpr ⟨h₁, h₂⟩
      refine ⟨j, hj, k, hk, by simp, by simp, ⟨lo i ib, hi i ib⟩, ?_⟩
      have a : n * w ≤ t j - l := by
        rw [← ej]
        exact (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (h j hj).1) hw.le))
      have b' : t k - l < (n + 1) * w := by
        rw [← ek]
        exact (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
      linarith only [a,b']
    · exact ⟨∅, by simp, fun i hi e => (hn ⟨i, Finset.mem_filter.mpr ⟨hi,e⟩⟩).elim⟩
  choose z small pick using pair
  refine ⟨(Finset.range (⌊(r-l)/w⌋₊ + 1)).biUnion z, ?_, fun i hi => ?_⟩
  · simpa using Finset.card_biUnion_le_card_mul (s := Finset.range (⌊(r-l)/w⌋₊ + 1))
      z 2 (fun n _ => small n)
  · have lt : idx i < ⌊(r-l)/w⌋₊ + 1 := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right (h i hi).2 l) hw.le))
    obtain ⟨j, hj, k, hk, ej, ek, g⟩ := pick _ i hi rfl
    exact ⟨j, hj, k, hk, Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr lt, ej⟩,
      Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr lt, ek⟩, g⟩

end

open scoped Real

section
variable {T : Hy Trace}

private abbrev Shot.interior (D : Shot) : Finset ℕ := Finset.Ioo D.G.lo D.G.hi

omit [Scale] [Clock] [Drum] [Gait] in
theorem slot_iff {i : Hy ℕ} : Slot D i ↔ Ev (i ∈ Ioo D.G.lo D.G.hi) := Iff.rfl

omit [Scale] [Clock] [Drum] [Gait] in
private theorem slot_mem {i : Hy ℕ} : Slot D i ↔ Ev (i ∈ D.interior) :=
  ⟨fun h => Ev.mono h Finset.mem_Ioo.mpr, fun h => h.mono Finset.mem_Ioo.mp⟩

private theorem viable_brackets (r : Rolling D) (v : Viable D T) :
    ∃ z : Hy (Finset ℕ), SparseCuts z ∧
      ∀ i : Hy ℕ, Slot D i →
        ∃ j k : Hy ℕ, Slot D j ∧ Slot D k ∧ Ev (j ∈ z) ∧ Ev (k ∈ z) ∧
          Ev (D.G.time i ∈ Icc (D.G.time j) (D.G.time k)) ∧
          Ev (D.G.time k - D.G.time j ≤ √L) := by
  have h : Ev (∀ i ∈ D.interior, D.G.time i ∈ Icc D.l D.r) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
    exact filter_all _ =>
      Icc_subset_Icc (¡v.good.fits).lo_le (¡v.good.fits).le_hi ¡(v.slot (slot_mem.mpr hi))
  have hp := r.ok.L_pos.mono Real.sqrt_pos_of_pos
  obtain ⟨z,hz⟩ := ev_exists.mp (filter_all _ => brackets D.G.time ¡h ¡hp)
  refine ⟨z, ?_, fun i hi => ?_⟩
  · have e : Ev (0 ≤ (z.card : ℝ) ∧ (z.card : ℝ) ≤ ((D.r-D.l)/√L + 1)*2) := by
      filter_upwards [hz.left, v.good.fits, hp] with _ hz f hp
      have p : 0 ≤ (D.r-D.l)/√L :=
        div_nonneg (sub_nonneg.mpr (f.lo_le.trans (f.start_le_stop.trans f.le_hi))) hp.le
      have l : (z.card : ℝ) ≤ ((⌊(D.r-D.l)/√L⌋₊ : ℝ) + 1) * 2 := by exact_mod_cast hz
      exact ⟨Nat.cast_nonneg _, l.trans (mul_le_mul_of_nonneg_right
        (add_le_add (Nat.floor_le p) le_rfl) (by norm_num))⟩
    have d : D.r-D.l ≲[ly] L := r.engine.valid.near
    unfold SparseCuts
    ugrow [e,d,hp,r.ok.L_pos,r.ok.one_strict_L]
  · obtain ⟨j,c⟩ := ev_exists.mp (filter_all _ => (¡hz).2 i ¡(slot_mem.mp hi))
    obtain ⟨k,d⟩ := ev_exists.mp c.right
    exact ⟨j,k,slot_mem.mpr c.left,slot_mem.mpr d.left,d.right.left,d.right.right.left,
      d.right.right.right.left,d.right.right.right.right⟩

/-! ### Dense second set near bad times -/

private def Shot.patch (D : Shot) (w a : ℝ) : Finset ℕ :=
  D.interior.filter fun i => |D.G.time i - a| ≤ 2 * w

omit [Scale] [Clock] [Drum] [Gait] in
private theorem span_pair {s : Finset ℕ} (h : s.Nonempty) :
    ∃ i ∈ s, ∃ j ∈ s, i ≤ j ∧ s.card ≤ j-i+1 := by
  obtain ⟨i,hi,lo⟩ := s.exists_min_image id h
  obtain ⟨j,hj,up⟩ := s.exists_max_image id h
  have g : s ⊆ Finset.Icc i j :=
    fun k hk => Finset.mem_Icc.mpr ⟨lo k hk, up k hk⟩
  refine ⟨i,hi,j,hj,lo j hj,(Finset.card_le_card g).trans ?_⟩
  rw [Nat.card_Icc]
  omega

private theorem sparse_patch (v : Viable D T) (a : Hy ℝ) :
    SparseCuts (D.patch √L a) := by
  unfold SparseCuts
  by_cases hn : Ev ((D.patch √L a).Nonempty)
  · obtain ⟨i,hi⟩ := ev_exists.mp (hn.mono span_pair)
    obtain ⟨j,hj⟩ := ev_exists.mp hi.right
    have mi := hi.left.mono Finset.mem_filter.mp
    have mj := hj.left.mono Finset.mem_filter.mp
    have si := slot_mem.mpr mi.left
    have sj := slot_mem.mpr mj.left
    have g := v.good.sparse i j <| filter_all _ => by
      rw [¡v.lo, ¡v.hi]
      exact ⟨(¡(slot_iff.mp si)).1.le, ¡hj.right.left, (¡(slot_iff.mp sj)).2.le⟩
    have d : Ev (|T.g.time j - T.g.time i| ≤ 4 * √L) := by
      filter_upwards [mi.right, mj.right, v.inner si, v.inner sj] with _ a b e f
      rw [e,f]
      rw [abs_le] at *
      constructor <;> linarith only [a,b]
    have c : Ev (0 ≤ ((D.patch √L a).card : ℝ) ∧ ((D.patch √L a).card : ℝ) ≤
        ↑(j-i : ℕ) + 1) := by
      filter_upwards [hj.right.right] with _ c
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast c⟩
    ugrow [c,d,g,v.ok.one_strict_L,v.ok.L_pos]
  · have c : Ev (((D.patch √L a).card : ℝ) = 0) :=
      (ev_not.mpr hn).mono fun h => by rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
    ugrow [c]

private theorem sparse_patches (v : Viable D T) {F : Hy (Finset ℝ)}
    (s : Std YY F.card) :
    SparseCuts (F.biUnion (D.patch √L)) := by
  have e : Ev (∃ a : ℝ, 0 ≤ ((F.biUnion (D.patch √L)).card : ℝ) ∧
      ((F.biUnion (D.patch √L)).card : ℝ) ≤ (F.card : ℝ) * (D.patch √L a).card) := by
    apply Ev.of_forall
    intro
    obtain ⟨a,_,h⟩ := (insert 0 F).exists_max_image (fun a => (D.patch √L a).card)
      (Finset.insert_nonempty ..)
    exact ⟨a, Nat.cast_nonneg _, by
      exact_mod_cast Finset.card_biUnion_le_card_mul F (D.patch √L) _
        (fun b hb => h b (Finset.mem_insert_of_mem hb))⟩
  obtain ⟨a,ha⟩ := ev_exists.mp e
  have b := sparse_patch v a
  unfold SparseCuts at *
  ugrow [ha,b,(s.map Nat.cast).level_bound]

omit [Clock] [Drum] [Gait] in
private theorem avoids (ok : Scale.Ok) {i j k : Hy ℕ}
    {F : Hy (Finset ℝ)} (hi : Slot D i)
    (ord : Ev (D.G.time i ∈ Icc (D.G.time j) (D.G.time k)))
    (span : Ev (D.G.time k - D.G.time j ≤ √L))
    (out : Ev (i ∉ F.biUnion (D.patch √L))) :
    Geo.Avoid F (D.G.time j) (D.G.time k) := by
  intro t a ht ha
  have g : Ev (√L ≤ |t - a|) := by
    filter_upwards [slot_mem.mp hi, ord, span, out, ht, ha] with _ hi ord span out ht ha
    by_contra! small
    refine out (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hi,?_⟩⟩)
    change |D.G.time i - a| ≤ 2 * √L
    apply abs_le.mpr
    constructor <;> linarith only [ord.1,ord.2,span,ht.1,ht.2,abs_lt.mp small]
  ugrow [g, ok.L_pos, ok.one_strict_L]

end

/-! ### Sparse mask selection -/

variable [Badges]

/-- Coherence wherever one surviving trace is off the horizon. -/
@[expose] def Coherent (D : Hy Shot) (M : Hy Masks) : Prop :=
  ∀ T T' : Hy Trace, Live D M T → Live D M T' →
    ∀ i : Hy ℕ, Slot D i →
      ¬ Horizon (T.f.beam g₀ (D.G.time i)) →
      (T.f.beam g₀ (D.G.time i)).gap (T'.f.beam g₀ (D.G.time i)) ≺[ly] 1

theorem Coherent.mono (h : Coherent D M) (e : Refinement D M N) :
    Coherent D N :=
  fun T T' v v' => h T T' (e.subset v) (e.subset v')

/-- Refine a nonnegligible term to enforce coherence.
First apply `anchor` at coarse brackets. Now fix a reference trace,
giving its finite set of possible breaks. Do a second refinement
dense near these breaks.

Any cut is either near a break (then coherence is clear), or
far from all breaks. There the reference trace's fusion theorem
forces coherence at the cut from agreement at surrounding coarse
brackets, which was assured by the first refinement.
-/
theorem Rolling.cohere [Built] [Ribbons] [Geo.PermitAPI] [EngineTheory]
    (r : Rolling D) (hm : AllowsAt 0 D.C M D.G) (nn : 1 ≲[powb] ‖D.read M‖) :
    ∃ N : Hy Masks, Refinement D M N ∧ Coherent D N := by
  obtain ⟨T₀,v₀⟩ := (Refinement.refl hm).live r nn
  obtain ⟨z,hz,br⟩ := viable_brackets r v₀.1
  clear v₀ T₀
  obtain ⟨P, f, coarse⟩ := r.anchor hm hz
  obtain ⟨B,b⟩ := f.live r nn
  obtain ⟨F,s,fuse⟩ := Geo.PermitAPI.sparse b.1.alive b.1.travels
  obtain ⟨N, g, dense⟩ := r.anchor f.mask (sparse_patches b.1 s)
  refine ⟨N, f.trans g, ?_⟩
  intro T T' v v' i hi good
  by_cases near : Ev (i ∈ F.biUnion (D.patch √L))
  · exact (dense _ _ v v' i hi near).1
  obtain ⟨j,k,sj,sk,hj,hk,ord,w⟩ := br i hi
  let l : Hy ℝ := D.G.time j
  let u : Hy ℝ := D.G.time i
  let r' : Hy ℝ := D.G.time k
  have st (C : Hy Trace) (a : Live D N C) :
      Geo.Stitch B.f l r' u (C.f.beam g₀ u) := by
    refine ⟨C.f,l,r',u,a.1.travels.mono (a.1.slot sj).left
      (ord.mono fun h => h.1.trans h.2) (a.1.slot sk).right,
      (coarse _ _ b (g.subset a) j sj hj).1, (coarse _ _ b (g.subset a) k sk hk).1,
      ord, ?_, .of_forall rfl⟩
    simp only [sub_self]
    ugrow []
  have q (C : Hy Trace) (a : Live D N C) :
      (B.f.beam g₀ u).gap (C.f.beam g₀ u) ≺[ly] 1 :=
    fuse ((b.1.slot sj).left.and (ord.left.and (ord.right.and (b.1.slot sk).right)))
      (avoids r.ok hi ord w (ev_not.mpr near)) (st T v) (st C a) good
  have p : (T.f.beam g₀ u).gap (B.f.beam g₀ u) ≺[ly] 1 := by
    simpa only [Beam.gap_comm] using q T v
  exact gap_trans_strict p (q T' v')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
