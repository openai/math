module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Master
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.BrauerRestriction.RankOne
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec

import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Approx
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Barrier
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.MotionCompare
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.ShoreCompress
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapData
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.ShoreEuler
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.ShoreBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Pushed
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassProd
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Vacuum
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Supply
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Correct

/-!
# Uniform geometric gap for rows

Proof of `MasterGap` using `GeometricGapLaw`. See:

* `Approx`: regularization of letter inputs,
* Part I of this file: the charged case, verifying the bad slot and comparisons,
* `Supply` and `Vacuum`: the vacuum case, including the uniform positive
  density and testing guarantees,
* `Correct`: correction for zero-weight rows.

## Order of choices

1. From supply: vacuum parameters u, m; density ρ.
2. Choose a `Fit` schedule subject to u and m. This can work for all
   sufficiently large T, all sufficiently large A after T, and finally all
   sufficiently large slot bounds. Make these choices jointly with supply
   and vacuum requirements.
3. The test parameters (margins and width), and the test itself, can now
   be obtained from `GeometricGapLaw`.
4. For each sufficiently large coding size n, we have a round:
   R, U and wc are fixed independently of level and alphabet.
   Here R = q^(s+m), U iterates Q, wc = q^s*u.
5. In a round, regularize any alphabet at any level. All rows formed
   from the result meet the gap guarantee.
-/

/-!
# Part I: The charged outer push

Given a batch (e.g. the rows after the regularization in `Approx`),
compare two pushes along a high-degree tilt:

* charged: the members of the batch twisted up by wc;
* vacuum: copies of the unit twisted up by wc + n³.

We verify the geometric conditions `ChargedData` and `Ahead` on their
outputs at the curve of thickness q*A. For `ChargedData` we assume
there is a generic Brauer obstruction for the tested charge.

* Bounded slots and a bad slot: by compression of pairs (we handle
  any small balanced word), shore compression, and the barrier (rank-one criterion).
* Ahead on slot Euler characteristic: by reducing to pre-push, passing
  to layers along the curve and framing there.
* Ahead on graph h¹: by the motion comparison theorem applied to the
  loom of the selected slots. Again this uses framing, but now on the
  surface. Here the pre-push balanced word has an effective bound,
  while any given slot might not (need not be neutral).

`Fit` records the parameters; we construct them in Part II.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Scheme Scheme.TC Surf Level

variable {k : Type} [Field k] {d q : ℕ} (B : Board k d q)

open Detection

/-- Fit of parameters for the outer push.

* A: thickness base, q*A full thickness.
* T: output graph twist.
* slot: final regularity bound on slots.
* b: output batch regularity bound (charged case).
* c: compression cost.
* d': pre-push bound per scale: after initial twist, small balanced
  looms have bound R*d'.
* β: input batch regularity bound.
* n: coding size.
* U: outer tilt, R: tilt scale.
* wc: initial twist, charged case.
-/
private structure Fit (A T : ℕ) (slot b c d' β : ℤ)
    (n : ℕ) {R : ℕ} (U : B.Tilt R) (wc : ℕ) : Prop where
  pos : 0 < A
  sync : B.Sync U.hom
  over : U.Over
  compress : B.Compress U c
  shore : U.CompressShore c
  unit : (1 : B.X.TC).Bound B.F.H β
  ready : ∀ {E : B.X.TC} {t : ℤ}, E.Bound B.F.H β → (n : ℤ) ^ 3 ≤ t → E.Ready B.F.H t
  readyD : ∀ {E}, B.Shore E β → (B.tcD 1 E).Ready (B.HD 1) ((n : ℤ) ^ 3)
  pre : ∀ {w : ℤ}, w ≤ 2 * q → β + w * (wc + (n : ℤ) ^ 3) ≤ R * d'
  post : ∀ {j : ℤ}, j ≤ 2 * q → d' + j * c ≤ b
  shift : ∀ {w : ℤ}, 0 < w → w ≤ 2 * q → B.Shift b (q * A) (w * T)
  barrier : B.Barrier b A
  thick : ∀ {E}, B.Shore E b → (B.tcD (q * A) E).Bound (B.HD (q * A)) slot

/-! ### Gauges on the thick curve -/

variable {ι ι₀ J : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₀] [DecidableEq ι₀]
    [Fintype J]

/-- Gauge on the curve realizing a class from the surface. -/
private structure On {m : ℕ} (C : (B.D m).TB ι) (D : B.X.TC) : Prop where
  neutral : C.Neutral
  eq : C.cls = B.tcD m D

variable {B}

namespace On

variable {m : ℕ} {C : (B.D m).TB ι} {D : B.X.TC}

private lemma rank (h : B.On C D) : Fintype.card ι = D.rank := by
  rw [← rank_tcMap (B.ι m), ← h.eq]
  rfl

private lemma thin (h : B.On C D) {l} (hl : l ≤ m) : B.On (B.thin hl C) D := by
  refine ⟨h.neutral.pull _, ?_⟩
  rw [Panel.thin, cls_pull, h.eq, Panel.tcD_thin]

private lemma more (h : B.On C D) (T : ℕ) :
    B.On (B.more T C) (D * tag B.F.H T) := by
  refine ⟨h.neutral.twist _, ?_⟩
  rw [Panel.more, cls_twist, h.eq, map_mul, Panel.tcD_tag, tag_natCast]

private lemma bounded (h : B.On C D) {b} (hb : (B.tcD m D).Bound (B.HD m) b) :
    B.Bounded b C :=
  ⟨h.neutral, (Bound.cls_iff.mp (h.eq.symm ▸ hb)).2⟩

private lemma dim (h : B.On C D) (i : ℤ) :
    C.sheaf.h (B.baseD m) i = B.hD m D i := by
  rw [← h_cls _ h.neutral, h.eq]
  rfl

private lemma euler (h : B.On C D) :
    C.sheaf.euler (B.baseD m) = B.eulerD m D := by
  rw [← euler_cls _ h.neutral, h.eq]
  rfl

section

variable [Nonempty ι] [Nonempty ι₀]
    {V : (B.D m).TB ι₀} {W : B.X.TC} {r : ℕ}

private lemma nh_le (h : B.On C D) (v : B.On V W)
    (hr : D.rank = r * W.rank)
    (le : r * B.hD m W 1 ≤ B.hD m D 1) :
    B.nh V 1 ≤ B.nh C 1 := by
  rw [Panel.nh, Panel.nh, v.dim, h.dim, div_le_div_iff₀ (by positivity) (by positivity),
      h.rank, v.rank, hr, Nat.cast_mul, ← mul_assoc, mul_comm _ (r : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)

private lemma neuler_le (h : B.On C D) (v : B.On V W)
    (hr : D.rank = r * W.rank)
    (le : B.eulerD m D ≤ r * B.eulerD m W) :
    B.neuler C ≤ B.neuler V := by
  rw [Panel.neuler, Panel.neuler, h.euler, v.euler,
      div_le_div_iff₀ (by positivity) (by positivity),
      h.rank, v.rank, hr, Nat.cast_mul, ← mul_assoc, mul_comm _ (r : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)

end

/-- Graph restriction forgets the level's c-correction, because c
is strictly trivial even on the thick curve. -/
private lemma graph [EtIntegralBC.{1}] [DecidableEq J]
    (L : B.Level) (G : Warp J q) (a : J → ℤ)
    {C : J → (B.D m).TB ι} {D : J → B.X.TC} (h : ∀ j, B.On (C j) (D j)) (T : ℕ) :
    B.On (B.graphBundle G (fun j => B.more T (C j)))
      (L.loom G a D * tag B.F.H (G.weight * T)) := by
  constructor
  · exact B.neutral_graphBundle G (fun j => ((h j).more T).neutral)
  rw [graphBundle, cls_tprod, ← loom_tag, loom, map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have sq : B.warpD G m j ≫ B.ι m = B.ι m ≫ B.swing (G.twist j) := by
    unfold warpD swing
    split
    · exact B.Q.onD_ι _
    · simp
  rw [wrap, map_mul, tcMap_ofTL, map_dye, map_one, mul_one, cls_pull, ((h j).more T).eq,
      Panel.tcD, ← comp_tcMap, sq, comp_tcMap]

end On

variable {A T : ℕ} {slot b c d' β : ℤ} {n R : ℕ} {U : B.Tilt R} {wc : ℕ}
    {L L' : B.Level}

local notation "wv" => ((wc : ℤ) + (n : ℤ) ^ 3)

/-! ### Motion and compression -/

section

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

/-- Motion for any balanced input word, including the initial twist. -/
private lemma move (tr : L.Transport U.hom L')
    {G : Warp J q} {a} {E : J → B.X.TC}
    (h : ∀ j, L.Weight (a j) (E j)) (bal : G.Bal a) (t : ℤ) :
    B.Motion G U.hom
      (L.loom G a E * tag B.F.H (G.weight * t))
      (L'.loom G a (fun j => U.hom.tcPush (E j * tag B.F.H t))) := by
  rw [← loom_tag]
  exact tr.motion U.tcFinite (fun j => (h j).tag _) bal

/-- Vacuum case (unit tuple). -/
private lemma move_vac (tr : L.Transport U.hom L') (G : Warp J q) (t : ℤ) :
    B.Motion G U.hom (tag B.F.H (G.weight * t))
      (L'.loom G (fun _ => 0) (fun _ => U.hom.tcPush (tag B.F.H t))) := by
  simpa only [loom_one, one_mul] using move tr (fun _ => L.weight_one) G.bal_zero t

end

namespace Fit

variable (fit : B.Fit A T slot b c d' β n U wc)
include fit

private lemma cost {w : ℤ} (pos : 0 < w) (small : w ≤ 2 * q) :
    β + |w * (wc : ℤ)| ≤ R * d' := by
  rw [abs_of_nonneg (by positivity)]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ pos.le)) (fit.pre small)
  exact le_add_of_nonneg_right (by positivity)

private lemma bound {D : B.X.TC} (h : D.Bound B.F.H β)
    {w : ℤ} (pos : 0 < w) (small : w ≤ 2 * q) :
    (D * tag B.F.H (w * wc)).Bound B.F.H (R * d') :=
  (h.tag _).mono (fit.cost pos small)

private lemma bound_vac {w : ℤ} (pos : 0 < w) (small : w ≤ 2 * q) :
    (tag B.F.H (w * wv)).Bound B.F.H (R * d') := by
  rw [← one_mul (tag ..)]
  apply (fit.unit.tag _).mono
  rw [abs_of_nonneg (by positivity)]
  exact fit.pre small

private lemma out_shore {E : B.X.TC} (h : B.Shore E β) :
    B.Shore (U.hom.tcPush (E * tag B.F.H wc)) b := by
  have small : 1 ≤ 2 * (q : ℤ) := by have := B.q_ge; omega
  have pre := fit.cost zero_lt_one small
  have post := fit.post small
  rw [one_mul] at pre post
  exact (fit.shore ((h.tag _).mono pre)).mono post

private lemma out_batch [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    (tr : L.Transport U.hom L') {α : Type}
    {a} {E : α → B.X.TC} (h : L.Batch β a E) :
    L'.Batch b a (fun i => U.hom.tcPush (E i * tag B.F.H wc)) := by
  constructor
  · exact fun i => ((h.weight i).tag _).push tr U.tcFinite
  · exact fun i => fit.out_shore (h.shore i)
  · intro J _ G sel small bal
    have pre := fit.bound (h.bound G sel small bal) G.weight_pos small
    have m := move tr (fun j => h.weight (sel j)) bal wc
    exact (fit.compress m pre).mono (fit.post (G.card_le_weight.trans small))

/-! ### Bad slot -/

private lemma charged
    {a : Pos q → ℤ} {D} (h : L'.Batch b a D)
    {x} (hx : L'.Bad x) (ha : ∀ i, a i = if i = 0 then x else -x)
    {C : Pos q → (B.D (q * A)).TB ι} (hon : ∀ i, B.On (C i) (D i)) :
    B.ChargedData A slot C := by
  constructor
  · exact fun i => (hon i).bounded (fit.thick (h.shore i))
  -- Find two opposite weights.
  let j : Pos q := ⟨q, Nat.lt_succ_self _⟩
  have hj : j ≠ 0 := fun e => B.Q.pos.ne' (congrArg Fin.val e)
  have a0 : a 0 = x := by simp [ha]
  have aj : a j = -x := by simp [ha, hj]
  -- Barrier uses a bound on the pair on X as well as their shore bounds.
  have pair := h.pair (i := 0) (j := j) (by rw [a0, aj, add_neg_cancel])
  have pos := h.weight 0
  have neg := h.weight j
  rw [a0, Weight] at pos
  rw [aj, Weight, zpow_neg] at neg
  obtain ⟨i, bad⟩ : ∃ i, B.NoSec A (D i) :=
    (fit.barrier hx pos neg (h.shore 0) (h.shore j) pair).elim
      (fun z => ⟨_, z⟩) (fun z => ⟨_, z⟩)
  refine ⟨i, fun r hr _ => ?_⟩
  rw [((hon i).thin _).dim]
  exact bad _ (Nat.le_mul_of_pos_left _ hr)

/-! ### Subframe input to graph comparison -/

private lemma subframe {D : B.X.TC} (h : D.Bound B.F.H β)
    {w : ℤ} (pos : 0 < w) :
    (D * tag B.F.H (w * wc)).Subframe (tag B.F.H (w * wv)) D.rank := by
  have le : (n : ℤ) ^ 3 ≤ w * (n : ℤ) ^ 3 := le_mul_of_one_le_left (by positivity) (by omega)
  have frame := (fit.ready h le).subframe
  rw [mul_add, add_comm, tag_add]
  exact frame.mul (neutral_tag ..)

/-! ### Comparison -/

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}] [Nonempty ι] [Nonempty ι₀]

/-- Normalized h¹ comparison for a graph word using the motions
of charged and vacuum tuples. `low` is the charged word evaluated
on the input batch (prior even to the wc twist). -/
private lemma compare_graph
    {G : Warp J q} (small : G.weight ≤ 2 * q)
    {low D W : B.X.TC} (h : low.Bound B.F.H β)
    (mc : B.Motion G U.hom (low * tag B.F.H (G.weight * wc)) D)
    (mv : B.Motion G U.hom (tag B.F.H (G.weight * wv)) W)
    {C : (B.D (q * A)).TB ι} {V : (B.D (q * A)).TB ι₀}
    (hc : B.On C (D * tag B.F.H (G.weight * T)))
    (hv : B.On V (W * tag B.F.H (G.weight * T))) :
    B.nh V 1 ≤ B.nh C 1 := by
  have pos := G.weight_pos
  have compare := hD_compare fit.sync fit.over (fit.shift pos small) fit.compress
    (fit.post (G.card_le_weight.trans small)) mc mv
    (fit.bound h pos small) (fit.bound_vac pos small) (fit.subframe h pos)
  refine hc.nh_le hv ?_ compare
  simp [mc.rank, mv.rank, mul_comm]

private lemma compare_slot
    {E} (h : B.Shore E β)
    {m : ℕ} (hm : 0 < m)
    {C : (B.D m).TB ι} {V : (B.D m).TB ι₀}
    (hc : B.On C (U.hom.tcPush (E * tag B.F.H wc)))
    (hv : B.On V (U.hom.tcPush (tag B.F.H wv))) :
    B.neuler C ≤ B.neuler V := by
  apply hc.neuler_le (r := E.rank) hv
  · rw [U.rank_tcPush, U.rank_tcPush, map_mul, rank_tag, rank_tag, mul_one, mul_one, mul_comm]
  · rw [fit.over.eulerD_push (h.calm.tag _) hm,
        fit.over.eulerD_push (B.calm_of_neutral (neutral_tag ..)) hm]
    exact Panel.eulerD_ready h.calm (fit.readyD h) _ (Nat.mul_pos U.pos hm)

private lemma ahead
    (tr : L.Transport U.hom L')
    {a : Pos q → ℤ} {E} (h : L.Batch β a E)
    {x : ℤ} (ha : ∀ i, a i = if i = 0 then x else -x)
    {V : (B.D (q * A)).TB ι₀} (hv : B.On V (U.hom.tcPush (tag B.F.H wv)))
    {C : Pos q → (B.D (q * A)).TB ι}
    (hc : ∀ i, B.On (C i) (U.hom.tcPush (E i * tag B.F.H wc))) :
    B.Ahead A T V C := by
  constructor
  · intro i r hr hrq
    exact fit.compare_slot (h.shore i) (Nat.mul_pos hr fit.pos)
      ((hc i).thin _) (hv.thin _)
  · intro J _ _ G sel small bal
    have ba : G.Bal (a ∘ sel) := by
      have bz : G.Bal (fun j => if sel j = 0 then 1 else -1) := bal
      rw [funext ha]
      simpa using! bz.mul x
    exact fit.compare_graph small (h.bound G sel small ba)
      (move tr (fun j => h.weight (sel j)) ba wc)
      (move_vac tr G wv)
      (On.graph L' G _ (fun j => hc (sel j)) T)
      (On.graph L' G _ (fun _ => hv) T)

/-- After the outer push, the charged tuple has a bad slot and is
numerically ahead as required. `F` is the curve realization of the
input batch `E` before push. -/
private theorem outer
    {a : Pos q → ℤ} {E} (h : L.Batch β a E)
    {x} (hx : L.Bad x) (ha : ∀ i, a i = if i = 0 then x else -x)
    {M : Type} [Fintype M] [DecidableEq M]
    {F : Pos q → (B.D (R * (q * A))).TB M}
    (rows : ∀ i, (F i).cls = B.tcD _ (E i))
    {V : (B.D (q * A)).TB ι₀} (hv : B.VacPush A (wc + n ^ 3) U V)
    {C : Pos q → (B.D (q * A)).TB ι}
    (hc : ∀ i, Pushed (U.totalD (q * A)) (B.more wc (F i)) (C i)) :
    B.ChargedData A slot C ∧ B.Ahead A T V C := by
  have pos := Nat.mul_pos B.Q.pos fit.pos
  have v : B.On V (U.hom.tcPush (tag B.F.H wv)) := by
    refine ⟨hv.1, ?_⟩
    simpa using Pushed.cls_more hv pos (B.calm_of_neutral neutral_one)
      (by rw [cls_one, map_one])
  have s (i) : B.On (C i) (U.hom.tcPush (E i * tag B.F.H wc)) :=
    ⟨(hc i).1, (hc i).cls_more pos (h.shore i).calm (rows i)⟩
  obtain ⟨L', tr⟩ := L.exists_transport U fit.sync
  exact ⟨fit.charged (fit.out_batch tr h) (tr.bad hx) ha s,
    fit.ahead tr h ha v s⟩

end Fit
end OAI.AlgebraicGeometry.FunctionFieldBSD.Board

end

/-! # Part II: Choices and assembly -/

open _root_.AlgebraicGeometry Filter OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Scheme Scheme.TC Surf Level BFlag Detection

variable {k : Type} [Field k] {d q : ℕ}

private lemma round_gap
    [IsAlgClosed k] [Fact (ringChar k).Prime] [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    {B : Board k d q} {A T n R wc tb w : ℕ} {U : B.Tilt R}
    {slot b c d' β vac : ℤ}
    (fit : B.Fit A T slot b c d' β n U wc)
    (ap : B.Approx n β)
    (law : B.VacuumLaw vac T A slot)
    {ρ : ℝ} (pos : 0 < ρ)
    (res : B.Reservoir vac T ρ (B.pool U (wc + n ^ 3)))
    {test : Test (Band k (Mark d) (q * A) w) q}
    (gap : B.GeometricGap A T slot tb w test) :
    B.RoundGap n A T tb w test (ρ ^ (q + 1)) U wc := by
  constructor
  · intro ι _ _ _ m hm V hv
    exact gap.detect m hm V (law res hv.shadow).1.bound
  intro L I _ _ _ G fin hg
  filter_upwards [ap L G fin hg] with e he M _ _ _ E push J _ _ size
  have thick := Nat.mul_pos U.pos (Nat.mul_pos B.Q.pos fit.pos)
  obtain ⟨L', F, bad, batch, rows⟩ := he thick E push J size
  -- Now the whole batch is ready; select rows.
  constructor
  · intro f hf
    exact correctable (fit.ready (batch.zero hf) (by simp)) thick (rows f)
  · intro x hx f hf ι₀ ι _ _ _ _ _ _ m₀ m hm₀ hm V hv C hc
    obtain ⟨chg, ahead⟩ := fit.outer (batch.reindex f) (bad x hx) hf (fun _ => rows _) hv hc
    obtain ⟨base, ev⟩ := law res hv.shadow
    exact gap.gap pos m₀ m hm₀ hm V C base ev chg ahead

/-! ### Scale selection and estimates -/

private lemma scale (hq : 1 < q) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∃ s : ℕ, n ^ 40 ≤ q ^ (s + m) ∧ q ^ (s + m) ≤ n ^ 41 ∧ n ^ 3 ≤ q ^ s := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (q * q ^ m)] with n hn hm
  obtain ⟨a, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ n ^ 40 from one_le_pow₀ hn) hq
  refine ⟨a + 1, hi.le.trans (pow_le_pow_right₀ hq.le (by omega)), ?_,
    (pow_le_pow_right₀ hn (by decide : 3 ≤ 40)).trans hi.le⟩
  rw [pow_add, pow_succ, mul_assoc, pow_succ n 40]
  exact Nat.mul_le_mul lo hm

/-- Cost estimate just before compression.

Set d' = 1 + 2q*(u+1). The outer pre-push cost of the largest word
and twist (vacuum) fits within R*d', given the scale choices. -/
private lemma pre_cost {n S R : ℕ} (u : ℕ) {c : ℤ} (hc : 0 ≤ c)
    (hs : n ^ 3 ≤ S) (hr : S ≤ R) {w : ℤ} (small : w ≤ 2 * q) :
    ((n : ℤ) ^ 3 - c) + w * ((↑(S * u) : ℤ) + (n : ℤ) ^ 3)
      ≤ R * (1 + 2 * q * ((u : ℤ) + 1)) := by
  have nr : (n : ℤ) ^ 3 ≤ R := by exact_mod_cast hs.trans hr
  calc
    _ ≤ R + (2 * q : ℤ) * (R * (u : ℤ) + (R : ℤ)) := by
      have sr : (↑(S * u) : ℤ) ≤ R * (u : ℤ) := by exact_mod_cast Nat.mul_le_mul_right u hr
      exact add_le_add ((sub_le_self _ hc).trans nr)
        (mul_le_mul small (add_le_add sr nr) (by positivity) (by positivity))
    _ = _ := by ring

variable (B : Board k d q)

private lemma shifts {b : ℤ} {T : ℕ} (ht : b ≤ T) :
    ∀ᶠ A in atTop, ∀ w ∈ Set.Ioc (0 : ℤ) (2 * q), B.Shift b (q * A) (w * T) := by
  have lim : Tendsto (fun A => q * A) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ B.Q.pos) tendsto_id
  rw [(Set.finite_Ioc ..).eventually_all]
  intro w hw
  exact lim.eventually (B.eventually_shift _ (ht.trans
    (le_mul_of_one_le_left (by positivity) (by have := hw.1; omega))))

private lemma unit_bound (c : ℤ) :
    ∀ᶠ n : ℕ in atTop, (1 : B.X.TC).Bound B.F.H ((n : ℤ) ^ 3 - c) := by
  have lim : Tendsto (fun n : ℕ => (n : ℤ) ^ 3 - c) atTop atTop :=
    tendsto_atTop_add_const_right _ (-c)
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  exact lim.eventually (neutral_one.eventually_bound B.polarized_X)

/-! ### Choosing a schedule -/

/-- For all sufficiently large choices of (T,A,slot,n), in this order,
choose s (meeting the scale bounds) and a set of fitted parameters
together with the approximation guarantee.

This is where two uniformities are important:

* the outer compression cost c is independent of scale;
* the approximation bound β = n³-c, while allowing growth in n,
  is independent even of the level and alphabet.
-/
private lemma schedule
    [EtIntegralBC.{0}] [EtIntegralBC.{1}] [Slab.RankOne]
    [IsAlgClosed k] [Fact (ringChar k).Prime]
    (u m : ℕ) :
    ∀ᶠ T in atTop, ∀ᶠ A in atTop, ∀ᶠ slot in atTop, ∀ᶠ n : ℕ in atTop,
      ∃ s : ℕ, n ^ 40 ≤ q ^ (s + m) ∧ q ^ (s + m) ≤ n ^ 41 ∧ n ^ 3 ≤ q ^ s ∧
      ∃ b c d' β, B.Fit A T slot b c d' β n (B.Q.pow (s + m)) (q ^ s * u) ∧ B.Approx n β := by
  have sync : B.Sync B.Q.hom := rfl
  -- Fix the cost constant c, also budgeting to get frames.
  obtain ⟨c, hc, cx, cd, rx, rd⟩ :=
    ((eventually_ge_atTop 0).and
      ((eventually_compress sync B.q_ge).and
        ((B.Q.eventually_compress_shore B.q_ge).and
          ((eventually_ready B.polarized_X).and
            (eventually_ready (B.polarized_D 1)))))).exists
  -- This gives a target output bound b.
  let d' : ℤ := 1 + 2 * q * ((u : ℤ) + 1)
  let b := d' + 2 * q * c
  -- Make that bound strong enough for shifting and for the barrier.
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)] with T ht
  filter_upwards [eventually_gt_atTop 0, shifts B ht, B.barrier b] with A pos shift barrier
  -- Once A is fixed, budget for thick slots.
  obtain ⟨z, _, thick⟩ := B.bound_thick (Nat.mul_pos B.Q.pos pos)
  filter_upwards [eventually_ge_atTop (b + z)] with slot hs
  -- Schedule the rounds.
  filter_upwards [scale B.q_ge m, B.eventually_approx c, unit_bound B c] with n scale ap unit
  obtain ⟨s, lo, hi, ns⟩ := scale
  refine ⟨s, lo, hi, ns, b, c, d', (n : ℤ) ^ 3 - c, ?_, ap⟩
  exact {
    pos := pos
    sync := B.Q.pow_comm _
    over := Panel.Tilt.Over.pow B.Q_over _
    compress := cx _
    shore := cd _
    unit := unit
    ready := fun h le => rx h (by rwa [sub_add_cancel])
    readyD := fun h => rd h.bound (by rw [sub_add_cancel])
    pre := fun h => pre_cost u hc ns (pow_le_pow_right₀ B.Q.pos (Nat.le_add_right ..)) h
    post := fun h => add_le_add le_rfl (mul_le_mul_of_nonneg_right h hc)
    shift := fun h le => shift _ ⟨h, le⟩
    barrier := barrier
    thick := fun h => (thick h).mono hs
  }

/-! ### Master gap -/

public instance master_gap [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    [Slab.RankOne] [GeometricGapLaw] :
    MasterGap where
  gap {k} _ _ _ {d q} B := by
    obtain ⟨u, m, vac, ρ, pos, supply⟩ := B.supply
    obtain ⟨A₀, gap⟩ := GeometricGapLaw.gap B
    -- Fit the vacuum conditions and the schedule together.
    obtain ⟨T, tpos, supply, sta⟩ := ((eventually_gt_atTop 0).and
      (supply.and (schedule B u m))).exists
    obtain ⟨A, apos, high, law, sta⟩ := ((eventually_gt_atTop 0).and
      ((eventually_ge_atTop A₀).and ((B.vacuum vac T).and sta))).exists
    obtain ⟨slot, law, sta⟩ := (law.and sta).exists
    -- Fix the test before n.
    obtain ⟨b, w, bpos, width, test, gap⟩ := gap A high T slot
    refine ⟨A, T, b, w, apos, tpos, bpos, width, test, ρ ^ (q + 1), pow_pos pos _, ?_⟩
    filter_upwards [sta] with n hn
    obtain ⟨s, lo, hi, ns, _, _, _, _, fit, ap⟩ := hn
    exact ⟨_, lo, hi, _, fit.over, _, round_gap fit ap law pos (supply s _ ns) gap⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
