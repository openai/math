module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutPick
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeForward
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeInversion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice

/-!
# Coupling by iteration at the station (EUncut)

Given finite-difference estimates for the slow map (`SlowTaylor`) and the
assembled feedback (`Feedback`), close the coupling between ribbons and
slow field, proving success and stability of `chosen` from `Pick`.

Recall that for fixed knob and periodic slow draft we already *deterministically*
have all the ribbon fields, assembled from inner solutions. The slow force
`noise` is the part that must be returned to the slow equation, which now reads
`x.acc + noise = 0`, up to negligible error in slow norms. We're free to taper
the force separately at tube boundaries (effect on final solution negligible).
We seek the draft to solve this equation, with message `msgOn` given.

The correction step:
* solve out the residual by station inversion;
* add this draft correction, then trim (retract to aligned configurations);
* Taylor-expand and use the small Lipschitz constant of feedback to see
  the new residual has gained a factor H^(-0.4).

By saturation this solves up to a negligible residual. To get stability instead
use station inversion's *left* estimate.

We work entirely with families in this step; e.g., we never require choosing
a stopping count in a standard family of iterations.

The key results are `Engines.successful` and `Engines.stable`.
The input on messages (`letters`) is proved separately in `Day`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Wedge
open scoped Accelerate FastAdditive

section Fixed
open scoped Dominance EvRW Price Sat.Tactic
variable [Epoch]

/-- Draft budget; compare `Error` for forces (`Pick`). -/
def Size (a : ℝ) (x : ℋ Draft) := spool.Small (fun _ => ε a) x

abbrev Close (x : ℋ Draft) := Size 0.60 (x - still)

/-- A possible draft on which we can put ribbons (not specifying its message). -/
structure Admits (x : ℋ Draft) : Prop where
  close : Close x
  aligned : Ev x.Aligned
  periodic : Ev x.Periodic

/-! ## Inputs -/

/-- Slow equation and trimming estimates between two drafts: near-Lipschitz
overall and small remainder relative to station velocity. -/
structure TaylorPair (a : ℝ) (x y : ℋ Draft) : Prop where
  acc_diff : Error (a - 0.001) (y.trim.acc - x.trim.acc)
  acc_rem : Error (a + 0.54) (y.trim.acc - x.trim.acc - still.dacc (y - x))
  trim_diff : Size (a - 0.001) (y.trim - x.trim)
  trim_rem : Size (a + 0.54) (y.trim - x.trim - still.dtrim (y - x))

/-- Slow equation difference estimates, using a Taylor remainder
at the *station*. -/
structure SlowTaylor : Prop where
  still_acc (a : ℝ) : Error a still.acc
  pair {a : ℝ} {x y : ℋ Draft} :
    Close x → 0.60 ≤ a → Size a (y - x) → TaylorPair a x y

open Filter Topology in
/-- Claims about the messages (`msgOn`) and their perturbing part
(`readMail`), including that the cusp vanishes in a large region. -/
structure Letters : Prop where
  cusp : Ev (∀ k : Knob, ∀ x : Draft, x.msg = msgOn k →
    ∀ y ∈ (drum 95).punct, 0.0005 * rimWidth * (drum 95).ρ y ≤ |(drum 95).v y| →
      x.host =ᶠ[𝓝 y] x.rem)
  valid : Ev (∀ k : Knob, Source.Valid (readMail k.2))
  size {k : ℋ Knob} : GoodKnob k →
    spool.Msg (fun _ => ε 0.64) (msgOn k - still.msg)
  stable {k l : ℋ Knob} : K.Negl (k - l) →
    ∀ a : ℝ, spool.Msg (fun _ => ε a) (msgOn l - msgOn k)

/-- Slow force estimates with small Lipschitz constant. -/
structure Feedback : Prop where
  size {x : ℋ Draft} {k : ℋ Knob} : GoodKnob k → Admits x →
    Error 0.75 (noise k x)
  periodic {x : ℋ Draft} {k : ℋ Knob} : GoodKnob k → Admits x →
    Ev (Cyl.Periodic (noise k x) Δ)
  diff {a : ℝ} {x y : ℋ Draft} {k l : ℋ Knob} :
    GoodKnob k → GoodKnob l → K.Negl (k - l) → Admits x → Admits y →
    0.60 ≤ a → Size a (y - x) →
    Error (a + 0.54) (noise l y - noise k x)

/-- Hypotheses for solving the coupling problem. -/
structure Engines : Prop where
  rim : Rims
  ok : spool.Ok
  forward : Forward
  inv : Inversion
  msg : Letters
  taylor : SlowTaylor
  feedback : Feedback

/-! ## Budget algebra -/

theorem ε_pos (a : ℝ) : Ev (0 < ε a) := by
  unfold ε
  dominance only

theorem ε_mono {a b : ℝ} (h : a ≤ b) : K.g.Dom (ε b) (ε a) := by
  unfold ε
  dominance only [h]

section
variable {a b : ℝ} {x y : ℋ Draft} {f g : ℋ TenF}

theorem Size.lower (h : Size b x) (h' : a ≤ b) : Size a x :=
  Spool.Small.mono h (fun _ => ε_mono h')

theorem Error.lower (h : Error b f) (h' : a ≤ b) : Error a f :=
  Split.mono h (fun _ => ε_mono h')

theorem Size.add (hx : Size a x) (hy : Size a y) : Size a (x + y) :=
  Spool.Small.add hx hy

theorem Size.sub (hx : Size a x) (hy : Size a y) : Size a (x - y) :=
  Spool.Small.sub hx hy

theorem Size.zero : Size a 0 := Spool.Small.zero

theorem Error.add (hf : Error a f) (hg : Error a g) : Error a (f + g) :=
  Split.add hf hg

theorem Error.sub (hf : Error a f) (hg : Error a g) : Error a (f - g) :=
  Split.sub hf hg

theorem Error.neg (hf : Error a f) : Error a (-f) :=
  Split.neg hf

theorem Size.congr (hx : Size a x) (e : Ev (x = y)) : Size a y := by
  evrw [← e]
  exact hx

theorem Error.congr (hf : Error a f) (e : Ev (f = g)) : Error a g := by
  evrw [← e]
  exact hf

theorem Size.trans {z : ℋ Draft} (h₁ : Size a (x - y)) (h₂ : Size a (y - z)) :
    Size a (x - z) :=
  (h₁.add h₂).congr (.all <| sub_add_sub_cancel _ _ _)

theorem Size.refl (x : ℋ Draft) : Size a (x - x) :=
  Size.zero.congr (.all <| (sub_self x).symm)

theorem close_still : Close still := Size.refl still

theorem ε_loss (a : ℝ) : K.g.Dom (slowLoss * ε a) (ε (a - 0.001)) := by
  unfold slowLoss ε
  dominance only

theorem Close.spool (h : Close x) : spool.Close x :=
  Spool.Small.mono h fun _ => by unfold ε trimSmall; dominance only

end

theorem ε_asK (b : ℝ) : K.g.Dom (ε (-b / a)) (K.val ^ b) := by
  have ha : 0 < a := Epoch.tiny_pos _
  have : a * -(-b / a) = b := by price only [ha]
  unfold ε
  dominance only [this]

section
variable {x y : ℋ Draft} {b : ℝ}

private theorem size_msg (x : ℋ (Cfg cfg)) {m n : ℋ Source.Profile}
    (h : spool.Msg (fun _ => ε b) (n - m)) : Size b ((x, n) - (x, m)) := by
  change Size b (x - x, n - m)
  simp only [sub_self]
  exact Spool.Small.mk .zero .zero h

theorem per_add (hx : Ev x.Periodic) (hy : Ev y.Periodic) : Ev (x + y).Periodic := by
  evt [hx, hy]
  exact ⟨hx.frame.add hy.frame, Function.Periodic.add hx.rem hy.rem⟩

theorem per_sub (hx : Ev x.Periodic) (hy : Ev y.Periodic) : Ev (x - y).Periodic := by
  evt [hx, hy]
  exact ⟨hx.frame.sub hy.frame, Function.Periodic.sub hx.rem hy.rem⟩

end

namespace Engines
variable (g : Engines)
include g
variable {k l : ℋ Knob} {x y : ℋ Draft} {b : ℝ}

theorem proper (h : Close x) : spool.Proper x := g.forward.proper g.ok h.spool

theorem fixed (h : Admits x) : Ev (x.trim = x) :=
  h.aligned.mp (g.proper h.close).fixed

theorem periodic_residual (h : Admits x) (hk : GoodKnob k) :
    Ev (Cyl.Periodic (residual k x) Δ) := by
  evt [h.periodic, g.fixed h, (g.proper h.close).periodic,
    g.feedback.periodic hk h] with hp he ht hn
  have ha := (ht hp).2.2.2.1
  rw [he] at ha
  exact Function.Periodic.add ha hn

/-- Rough bound at any trial close to the station. -/
theorem residual_size (hk : GoodKnob k) (hx : Admits x) (hb : 0.60 ≤ b) (hb' : b ≤ 0.75)
    (hd : Size b (x - still)) : Error (b - 0.001) (residual k x) := by
  have h := (g.taylor.pair close_still hb hd).acc_diff
  evrw [g.forward.trim, g.fixed hx] at h
  have a := (h.add (g.taylor.still_acc _)).congr (.all <| sub_add_cancel _ _)
  exact a.add ((g.feedback.size hk hx).lower (by price only [hb']))

end Engines

/-! ## Iteration -/

/-- Induction invariant. A little extra closeness is reserved to later choose
periodic regular parts. -/
structure Approx (k : ℋ Knob) (b : ℝ) (x : ℋ Draft) : Prop where
  aligned : Ev x.Aligned
  periodic : Ev x.Periodic
  close : Size 0.61 (x - still)
  msg : Ev (x.msg = msgOn k)
  residual : Error b (Studio.residual k x)

theorem Approx.admits {k : ℋ Knob} {b : ℝ} {x : ℋ Draft} (h : Approx k b x) : Admits x :=
  ⟨h.close.lower (by norm_num), h.aligned, h.periodic⟩

omit [Epoch] in
/-- Iterate a fixed gain to get arbitrarily high precision. -/
theorem climb {P : ℝ → Prop} {c δ : ℝ} (hδ : 0 < δ) (start : P c)
    (step : ∀ b, c ≤ b → P b → P (b + δ)) (a : ℝ) : ∃ b ≥ a, P b := by
  have go (n : ℕ) : P (c + n * δ) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step _ (by simp only [le_add_iff_nonneg_right]; positivity) ih
  obtain ⟨n, h⟩ := exists_nat_gt ((a - c) / δ)
  exact ⟨_, sub_le_iff_le_add'.mp ((div_le_iff₀ hδ).mp h.le), go n⟩

namespace Engines
variable (g : Engines)
include g
variable {k l : ℋ Knob} {x y : ℋ Draft} {b : ℝ}

theorem initial (hk : GoodKnob k) : ∃ x : ℋ Draft, Approx k 0.62 x := by
  let x : ℋ Draft := (still.conf, msgOn k)
  have hd : Size 0.64 (x - still) := size_msg still.conf (g.msg.size hk)
  have hx : Admits x := ⟨hd.lower (by norm_num), g.forward.aligned, g.forward.periodic⟩
  refine ⟨x, hx.aligned, hx.periodic, hd.lower (by norm_num), .all rfl, ?_⟩
  exact (g.residual_size hk hx (by norm_num) (by norm_num) hd).lower (by norm_num)

/-- Station solve with constant envelope; we don't need tangency. -/
theorem correct {f : ℋ TenF} (hf : Error b f) (hp : Ev (Cyl.Periodic f Δ)) :
    ∃ d : ℋ Draft, Size (b - 0.001) d ∧ Ev d.Periodic ∧ Ev (d.msg = 0) ∧
      Ev (Set.EqOn (still.dacc d) f (drum 100).wedge) := by
  obtain ⟨d, hs, hm, _, e, hp'⟩ := g.inv.right g.ok (.const (ε_pos b)) hf
  exact ⟨d, hs.mono (fun _ => ε_loss _), hp.mp hp', hm, e⟩

/-- The iteration. -/
theorem step (hk : GoodKnob k) (hb : 0.62 ≤ b) (h : Approx k b x) :
    ∃ y : ℋ Draft, Approx k (b + 0.4) y := by
  have hp : Ev (Cyl.Periodic (-residual k x) Δ) := by
    evt [g.periodic_residual h.admits hk] with hp
    exact fun y => congrArg Neg.neg (hp y)
  obtain ⟨d, hds, hdp, hdm, e⟩ := g.correct h.residual.neg hp
  let y : ℋ Draft := x + d
  have ed : Ev (y - x = d) := .all <| add_sub_cancel_left _ _
  have diff := hds.congr (ed.mono fun e => e.symm)
  have hxc := h.admits.close
  have hyc : Close y := (diff.lower (by price only [hb])).trans hxc
  have pair := g.taylor.pair hxc (by price only [hb]) diff
  have hx := g.fixed h.admits

  -- Use the new trial y.trim. Its distance to x is controlled by the
  -- difference estimate for trim (whose Lipschitz loss is very small).
  have dt : Size (b - 0.002) (y.trim - x) := by
    have hy := pair.trim_diff
    evrw [hx] at hy
    exact hy.lower (by price only)
  have near := (dt.lower (a := 0.61) (by price only [hb])).trans h.close
  have hyt : Admits y.trim :=
    ⟨near.lower (by norm_num), (g.proper hyc).aligned, by
      have hp : Ev y.Periodic := per_add h.periodic hdp
      exact (hp.mp (g.proper hyc).periodic).mono fun e => e.1⟩
  have msg : Ev (y.trim.msg = msgOn k) := by
    evt [hdm, h.msg] with hdm hm
    change x.msg + d.msg = _
    rw [hdm, add_zero, hm]
  refine ⟨y.trim, hyt.aligned, hyt.periodic, near, msg, ?_⟩

  -- Expand residual difference as station linear response + remainder,
  -- with a gain larger than 0.4.
  have hacc := pair.acc_rem.lower (a := b + 0.4) (by price only)
  evrw [ed, hx] at hacc
  have hkk : K.Negl (k - k) := by
    simp only [sub_self]
    dominance only
  have hn := g.feedback.diff hk hk hkk h.admits hyt (by price only [hb]) dt
  have err := hacc.add (hn.lower (by price only))

  -- Transfer the bound to the new residual: they agree on the wedge.
  have coarse := g.residual_size hk hyt le_rfl (by norm_num) hyt.close
  apply Split.reprice err (g.ok.good g.rim) coarse
  evt [e]
  intro t ht
  simp only [Pi.add_apply, Pi.sub_apply, e ht, Pi.neg_apply, residual]
  abel

/-- Iterate: solve to any tolerance in powers. -/
theorem approximate (hk : GoodKnob k) (b : ℝ) :
    ∃ x : ℋ Draft, Approx k b x := by
  obtain ⟨_, le, x, h⟩ := climb (P := fun a => ∃ x : ℋ Draft, Approx k a x)
    (by norm_num) (g.initial hk) (fun _ hb ⟨_, h⟩ => g.step hk hb h) b
  exact ⟨x, { h with residual := h.residual.lower le }⟩

end Engines

/-! ## Saturation and uniform selection -/

private theorem witness_budget [Ladder] :
    K.g.Dom (ε 0.61 * spool.R ^ ⌈nTail⌉₊) (ε 0.60) := by
  have he : nTail = root + α * srcDepth / 1000 := by
    unfold nTail Tail.order; rw [cfg_alpha]; rfl
  have hp : 0 ≤ nTail := by rw [he]; price only
  have hc := Nat.ceil_lt_add_one hp
  have ht : σI * ⌈nTail⌉₊ ≤ (0.01 : ℝ) := by
    calc
      _ ≤ σI * (nTail + 1) := mul_le_mul_of_nonneg_left hc.le (by price only)
      _ ≤ _ := by rw [he]; price only
  change K.g.Dom (ε 0.61 * RI ^ ⌈nTail⌉₊) (ε 0.60)
  unfold ε
  dominance only [ht]

private def Partial (b : ℝ) (k : ℋ Knob) (z : ℋ (Cfg cfg × TenF)) :=
  Trial (z.1, msgOn k) z.2 ∧ Error b (residual k (z.1, msgOn k))

private theorem partial_sat (b : ℝ) :
    Sat fun z : ℋ (Knob × Cfg cfg × TenF) => Partial b z.1 z.2 := by
  sati

namespace Engines
variable (g : Engines)
include g

private theorem partial_approx [Ladder] {k : ℋ Knob} (hk : GoodKnob k) (b : ℝ) :
    ∃ z : ℋ (Cfg cfg × TenF), Partial b k z := by
  obtain ⟨x, h⟩ := g.approximate hk b
  obtain ⟨B, hB, hp⟩ := Spool.Small.witness h.close g.ok g.rim
    (per_sub h.periodic g.forward.periodic)
  have e : Ev ((x.conf, msgOn k) = x) := by
    evt [h.msg] with e
    rw [← e]
  refine ⟨(x.conf, B + stillPart), ?_⟩
  change Trial (x.conf, msgOn k) (B + stillPart) ∧ Error b (residual k (x.conf, msgOn k))
  evrw [e]
  refine ⟨⟨h.aligned, h.periodic, ?_, ?_⟩, h.residual⟩
  · evt [hp, g.forward.part_periodic] with hp hp'
    exact Function.Periodic.add hp hp'
  · simp only [add_sub_cancel_right]
    exact hB.mono (fun _ => witness_budget)

/-- Coupling works: `chosen` kills the residual to all orders for all good knobs.

`Partial b`: the condition, except only requiring residual size H^(-b).
Attain it at any one good knob by finite iteration. Then saturate. The selector
works whenever a witness exists (so in particular for every good knob). -/
theorem successful [Ladder] : Successful chosen := by
  refine Classical.epsilon_spec (p := Successful) ?_
  obtain ⟨y, hy⟩ := Sat.selector (R := fun k z => ∀ n : ℕ, Partial n k z)
    (Sat.all (R := fun (n : ℕ) (z : ℋ (Knob × Cfg cfg × TenF)) => Partial n z.1 z.2)
      (fun n => partial_sat n))
  refine ⟨y, ?_⟩
  intro k hk
  have hz : ∃ z : ℋ (Cfg cfg × TenF), ∀ n : ℕ, Partial n k z := by
    apply Sat.compact_nat (P := fun n z => Partial n k z)
      (fun n => (partial_sat n).comp fun z => (k, z))
    intro n
    obtain ⟨z, h⟩ := g.partial_approx hk n
    exact ⟨z, fun i hi => ⟨h.1, h.2.lower (by exact_mod_cast hi)⟩⟩
  have h := hy k hz
  refine ⟨(h 0).1, fun a => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt a
  exact (h n).2.lower hn.le

end Engines

/-! ## Stability -/

/-- Solved to all orders, forgetting the specific regular part. -/
structure Solution (k : ℋ Knob) (x : ℋ Draft) : Prop extends Admits x where
  msg : Ev (x.msg = msgOn k)
  solved (a : ℝ) : Error a (residual k x)

theorem Trial.admits {x : ℋ Draft} {B : ℋ TenF} (h : Trial x B) : Admits x :=
  ⟨h.close.small, h.aligned, h.periodic⟩

namespace Engines
variable (g : Engines)
include g
variable {k l : ℋ Knob} {x y : ℋ Draft} {b : ℝ}

theorem solution [Ladder] (hk : GoodKnob k) : Solution k (draft k) :=
  let h := g.successful k hk
  ⟨h.1.admits, .all rfl, h.2⟩

/-- Use station left estimate when messages agree. -/
theorem improve_left (hx : Admits x) (hy : Admits y)
    (hm : Ev (y.msg = x.msg))
    (hb : 0.60 ≤ b) (hs : Size b (y - x))
    (ha : Error (b + 0.54) (y.acc - x.acc)) :
    Size (b + 0.4) (y - x) := by
  have pair := g.taylor.pair hx.close hb hs
  have ea := pair.acc_rem
  have et := pair.trim_rem
  evrw [g.fixed hx, g.fixed hy] at ea
  evrw [g.fixed hx, g.fixed hy] at et
  have ha' : Error (b + 0.54) (still.dacc (y - x)) :=
    (ha.sub ea).congr (.all <| sub_sub_cancel _ _)
  have hd := g.inv.left g.ok (per_sub hy.periodic hx.periodic)
    (hm.mono fun h => sub_eq_zero.mpr h) hs (ε_pos _) ha'
  have ht : Size (b + 0.54 - 0.001) (still.dtrim (y - x)) :=
    hd.mono (fun _ => ε_loss _)
  exact ((et.lower (by price only)).add (ht.lower (by price only))).congr
    (.all <| sub_add_cancel _ _)

/-- Same with negligible message change. Strip the message variation first. -/
theorem improve (hk : GoodKnob k) (hl : GoodKnob l) (hkl : K.Negl (k - l))
    (hx : Solution k x) (hy : Solution l y) (hb : 0.60 ≤ b) (hs : Size b (y - x)) :
    Size (b + 0.4) (y - x) := by
  -- The residual identity gains smallness on the slow equation difference.
  have hnoise := g.feedback.diff hk hl hkl hx.toAdmits hy.toAdmits hb hs
  have hacc : Error (b + 0.54) (y.acc - x.acc) :=
    (((hy.solved _).sub (hx.solved _)).sub hnoise).congr <| by
      apply Ev.all; intro
      unfold residual
      abel

  let z : ℋ Draft := (y.conf, x.msg)
  have tiny : Size (b + 1) (y - z) := by
    refine size_msg y.conf ?_
    change spool.Msg _ (y.msg - x.msg)
    evrw [hy.msg, hx.msg]
    exact g.msg.stable hkl _
  have diff : Size b (z - x) :=
    (hs.sub (tiny.lower (by price only))).congr <| by apply Ev.all; intro; abel
  have hz : Admits z :=
    ⟨(diff.lower hb).trans hx.close, hy.aligned, hy.periodic⟩
  have small := (g.taylor.pair hz.close (by price only [hb]) tiny).acc_diff
  evrw [g.fixed hz, g.fixed hy.toAdmits] at small
  have hza : Error (b + 0.54) (z.acc - x.acc) :=
    (hacc.sub (small.lower (by price only))).congr <| by apply Ev.all; intro; abel
  exact (tiny.lower (by price only)).trans
    (g.improve_left hx.toAdmits hz (.all rfl) hb diff hza)

/-- Negligible knob change gives negligible solution change. -/
theorem stable (hk : GoodKnob k) (hl : GoodKnob l) (hkl : K.Negl (k - l))
    (hx : Solution k x) (hy : Solution l y) (b : ℝ) : Size b (y - x) := by
  have start := (hy.close.sub hx.close).congr (.all <| sub_sub_sub_cancel_right _ _ _)
  obtain ⟨_, le, h⟩ := climb (P := fun a => Size a (y - x)) (by norm_num)
    start (fun _ => g.improve hk hl hkl hx hy) b
  exact h.lower le

end Engines

end Fixed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio
