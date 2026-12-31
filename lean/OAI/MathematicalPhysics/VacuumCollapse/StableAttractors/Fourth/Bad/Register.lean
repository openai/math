module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.DeepDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat

/-!
# Register for the reduction

State and transition system for EBad.1:
* `Session.Holds`: a partial solution leaving residual v.
* `Session.Load`: what the next solve needs to know about v. Usually accompanied
  by `Blank`, vanishing at certain points.
* `Session.Holds.update`: if we can erase v at targets, we can advance so that
  `Blank` holds at those targets.
* Main tasks: `First`, `Middle`, `Final`. Each uses `Session.patch`, reducing
  erasure to a localized problem at each active target (where v ≠ 0).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price Sat.Tactic

open I Set
open Ep (K)

/-- Context of a reduction: growth rate, window center, sharp past time (for rough jobs),
coupling, goal. -/
structure Session (j : Job) where
  γ : ℋ ℝ
  o : ℋ ℝ
  a : ℋ ℝ
  C : ℋ (Coupler j.shape)
  G : ℋ (Set (X 4))

variable {j : Job}

namespace Session

variable (s : Session j)

def lo [Cur] (r : ℝ) : ℝ :=
  if j.rough then max (s.o - r * length) s.a else s.o - r * length

def hi [Cur] (r : ℝ) : ℝ := s.o + r * length

def clock [Cur] (r : ℝ) : Set (X 4) :=
  {x | x 0 ∈ Icc (s.lo r) (s.hi r)}

def Plain : Prop := Ev (s.C = 0 ∧ s.G = univ)

variable [Epoch]

/-- Gate through which each erasure must pass: support constraint in terms of
clock and goal (the latter only enforced on wedge 43). -/
def gate [Cur] (r : ℝ) : Set (X 4) :=
  {x ∈ s.clock r | x ∈ Ep.wedge 43 → x ∈ s.G}

def op [Cur] : Twin j.Idx := s.C.op .interior

structure Valid : Prop where
  weight : Ep.Weight s.γ
  op : (Ep.wedgeV 50).Band j.order (100 * Ep.p) (10^5 * Ep.p) s.op
  smooth : Ev (COn ⊤ s.op (Ep.wedge 50))

def task (w x r : ℝ) (target : (ℋ (X 4)) → Prop) : Erase K j.Idx :=
  ⟨s.op, wed w s.γ, j.order, x, s.gate r, target⟩

/-- State of the remaining forcing. -/
structure Load (w x b r : ℝ) (v : ℋ j.Pair) : Prop where
  band : (wed w s.γ).Band j.order x b v
  smooth : Ev (COn ⊤ v (Ep.wedge w))
  supp : Ev (tsupport v ⊆ s.gate r)

structure Saved (w x b r : ℝ) (f v u g : ℋ j.Pair) : Prop where
  load : s.Load w x b r v
  reply : Reply j s.γ w x b r s.o s.a u g
  smooth : Ev (COn ⊤ u univ)
  equation : (wed w s.γ).Null (s.op.act u + g + v - f)

/-- Register invariant: solution and slow term with residual v.
Wedge w, cap x, cost b, window radius r. -/
def Holds (w x b r : ℝ) (f v : ℋ j.Pair) : Prop :=
  ∃ u g : ℋ j.Pair, s.Saved w x b r f v u g

end Session

section Plan

variable [Epoch]

/-- Whole erasure including application of the operator. -/
@[price_unfold] def fee (x : ℝ) : ℝ := Epoch.big 1_850_000 * x

/-- Per-chip cost. -/
@[price_unfold] def piece (x : ℝ) : ℝ := Epoch.big 1_700_000 * x

/-- Whole erasure (chips plus summation). -/
@[price_unfold] def due (x : ℝ) : ℝ := fee x - 10 * x

@[price_unfold] def transition : ℝ := Ep.a * Epoch.big 47_095_000

/-- Mild: upper tail, at or above lower barrier and not too deep
(used in the axis halo). -/
def mild [Cur] (p : X 4) : Prop :=
  let D := Ep.play Ep.chart 50
  let x := Ep.chartInv p
  D.lo (D.θ x) ≤ D.v x ∧ K.val ^ (-transition) ≤ D.ρ x

/-- Target of mild phase: wedge points in axis halo. -/
def axis (w : ℝ) (p : ℋ (X 4)) : Prop :=
  Ev (p ∈ Ep.wedge w) ∧ ¬ Ep.AxisClear p

/-- Target of deep phase. -/
def deep (p : ℋ (X 4)) : Prop :=
  axis 50 p ∧ Ev (¬ mild p)

/-- Target of macro phase: halo of axis and rulings. -/
def haze (p : ℋ (X 4)) : Prop :=
  Ev (p ∈ Ep.wedge 43) ∧ ¬ Ep.Clear p

def Blank (target : (ℋ (X 4)) → Prop) {F : Type} [Zero F] (v : ℋ (X 4 → F)) : Prop :=
  ∀ p : ℋ (X 4), target p → Ev (v p = 0)

/-- Template followed by deep erasure. -/
def First (s : Session j) : Prop :=
  s.Plain → ∀ x b : ℝ, Ep.eps0 ≤ x →
    ∀ f : ℋ j.Pair, Source j s.γ x b 0.2 s.o s.a f →
    ∃ v : ℋ j.Pair, s.Holds 50 x (b + 2 * fee x) 0.24 f v ∧ Blank deep v

/-- Mild erasure. -/
def Middle (s : Session j) : Prop :=
  s.Plain → ∀ x b : ℝ, Ep.eps0 ≤ x →
    ∀ v : ℋ j.Pair, s.Load 50 x b 0.24 v → Blank deep v →
      (s.task 47 (x + Ep.p) 0.27 (axis 47)).Can (b + due x) v

/-- Macro erasure. -/
def Final (s : Session j) : Prop :=
  ∀ x b : ℝ, Ep.eps0 ≤ x →
    ∀ v : ℋ j.Pair, s.Load 47 x b 0.27 v → Blank (axis 43) v → Admits (tsupport v) s.G →
      (s.task 43 (x + Ep.p) 0.3 haze).Can (b + due x) v

end Plan

/-! ## Support bookkeeping -/

namespace Session

variable (s : Session j) {r r' : ℝ}

lemma length_pos [Cur] : 0 < length :=
  pow_pos (Real.log_pos K.one_lt) _

lemma lo_le [Cur] {t : ℝ} :
    s.lo r ≤ t ↔ s.o - r * length ≤ t ∧ (j.rough → s.a ≤ t) := by
  unfold lo
  split
  · next rough => exact max_le_iff.trans (and_congr Iff.rfl (imp_iff_right rough).symm)
  · next not => exact ⟨fun h => ⟨h, fun r => (not r).elim⟩, And.left⟩

lemma mem_clock [Cur] {p : X 4} :
    p ∈ s.clock r ↔ |p 0 - s.o| ≤ r * length ∧ (j.rough → s.a ≤ p 0) := by
  rw [clock, mem_ofPred, mem_Icc, lo_le, hi]
  price! +props only

lemma lo_mono [Cur] (le : r ≤ r') : s.lo r' ≤ s.lo r :=
  let ⟨h, k⟩ := s.lo_le.mp (le_refl (s.lo r))
  s.lo_le.mpr ⟨by price only [le, h, length_pos], k⟩

lemma clock_mono [Cur] (le : r ≤ r') : s.clock r ⊆ s.clock r' :=
  fun _ hp => ⟨(s.lo_mono le).trans hp.1,
    hp.2.trans (by unfold hi; price only [le, length_pos])⟩

lemma gate_mono [Epoch] [Cur] (le : r ≤ r') : s.gate r ⊆ s.gate r' :=
  fun _ hp => ⟨s.clock_mono le hp.1, hp.2⟩

variable {F : Type} [Zero F] {f : ℋ (X 4 → F)}

lemma timed :
    Timed j r s.o s.a f ↔ Ev (tsupport f ⊆ s.clock r) := by
  constructor
  · rintro ⟨w, h⟩
    by_cases rou : j.rough = true
    · evt [w, h rou] with w h
      exact fun _ hp => s.mem_clock.mpr ⟨w hp, fun _ => h hp⟩
    · evt [w]
      exact fun _ hp => s.mem_clock.mpr ⟨w hp, fun h => (rou h).elim⟩
  · intro h
    constructor
    · evt [h]
      exact fun _ hp => (s.mem_clock.mp (h hp)).1
    · intro rou
      evt [h]
      exact fun _ hp => (s.mem_clock.mp (h hp)).2 rou

lemma gate_time [Epoch] (h : Ev (tsupport f ⊆ s.gate r)) : Timed j r s.o s.a f := by
  rw [s.timed]
  evt [h]
  exact fun _ hp => (h hp).1

lemma timed_mono (h : Timed j r s.o s.a f) (le : r ≤ r') : Timed j r' s.o s.a f := by
  rw [s.timed] at h ⊢
  evt [h]
  exact h.trans (s.clock_mono le)

/-- Timeline buffer: a .001 increment absorbs any fixed multiple of log K to power ≤3. -/
lemma hi_gap (r r' c : ℝ) (n : ℕ) (hr : r + 0.001 ≤ r' := by norm_num)
    (hn : n ≤ 3 := by decide) :
    Ev (s.hi r + 1 + c * Real.log K.val ^ n ≤ s.hi r') := by
  have h : Ev (1000 * (1 + |c|) ≤ Real.log K.val) :=
    K.log_tendsto.eventually (Filter.eventually_ge_atTop _)
  evt [h]
  have one : 1 ≤ Real.log K.val := by price only [h]
  have bound : Real.log K.val ^ (n+1) ≤ length :=
    pow_le_pow_right₀ one (show n+1 ≤ 100 by omega)
  rw [pow_succ] at bound
  unfold hi
  price! only [bound, one, one_le_pow₀ (n := n) one, hr, h]

lemma hi_log (r r' c : ℝ) (hr : r + 0.001 ≤ r' := by norm_num) :
    Ev (s.hi r + 1 + c * Real.log K.val ≤ s.hi r') := by
  simpa only [pow_one] using s.hi_gap r r' c 1 hr

end Session

section TwinSupport

open Twin Wave

variable {ι : Type}

lemma tsupport_join (u v : X 4 → ι → ℝ) :
    tsupport (join u v) ⊆ tsupport u ∪ tsupport v :=
  tsupport_binop_subset pack pack_zero u v

lemma join_supp {u v : ℋ (X 4 → ι → ℝ)} {S : ℋ (Set (X 4))}
    (hu : Ev (tsupport u ⊆ S)) (hv : Ev (tsupport v ⊆ S)) :
    Ev (tsupport (join u v) ⊆ S) := by
  evt [hu, hv]
  exact (tsupport_join ..).trans (union_subset hu hv)

lemma tsupport_row (a : Bool) (u : Twin.Field ι ℝ) : tsupport (row a u) ⊆ tsupport u :=
  closure_mono (fun _ hp h => hp (funext (fun i => congrFun h (a, i))))

lemma tsupport_acc [Fintype ι] (A : LinearEq ι) (u : X 4 → ι → ℝ) :
    tsupport (fun p => (A p).acc u p) ⊆ tsupport u :=
  tsupport_by_germ (fun {p} h => ((A p).acc_congr h).trans ((A p).acc_zero p))

end TwinSupport

/-! ## Invariant and patching -/

variable [Epoch]
variable {x x' b b' w w' r r' : ℝ} {s : Session j} {f v : ℋ j.Pair}

lemma wed_sub {γ : ℋ ℝ} (hw : Ev (Ep.wedge w ⊆ Ep.wedge w')) :
    (wed w γ).Sub (wed w' γ) :=
  fun _ h => ⟨(View.of_sub (K := K) hw _ h).1, .refl⟩

lemma wed_global {γ : ℋ ℝ} : (wed w γ).Sub (Ep.globalV γ) :=
  fun _ _ => ⟨trivial, .refl⟩

lemma wedge_sub (geo : Ep.Wedges)
    (l : w ∈ Ep.levels) (r : w' ∈ Ep.levels) (le : w ≤ w') :
    Ev (Ep.wedge w ⊆ Ep.wedge w') := by
  obtain ⟨_, h⟩ := geo.geom
  evt [h]
  exact h.mono l r le

lemma wedge_refl : Ev (Ep.wedge w ⊆ Ep.wedge w) :=
  Ev.all (fun h => h)

namespace Session

lemma Load.weaken (h : s.Load w x b r v)
    (hw : Ev (Ep.wedge w' ⊆ Ep.wedge w)) (hx : x ≤ x') (hb : b ≤ b') (hr : r ≤ r') :
    s.Load w' x' b' r' v where
  band := (h.band.mono le_rfl hx hb).restrict (wed_sub hw)
  smooth := by
    evt [hw, h.smooth] with hw sm
    exact fun _ hp => sm _ (hw hp)
  supp := by
    evt [h.supp] with supp
    exact supp.trans (s.gate_mono hr)

lemma Holds.weaken (h : s.Holds w x b r f v)
    (hw : Ev (Ep.wedge w' ⊆ Ep.wedge w)) (hx : x ≤ x') (hb : b ≤ b') (hr : r ≤ r') :
    s.Holds w' x' b' r' f v := by
  obtain ⟨u, g, h⟩ := h
  have sub := wed_sub (γ := s.γ) hw
  exact ⟨u, g, {
    load := h.load.weaken hw hx hb hr
    reply := {
      field := (h.reply.field.mono le_rfl hx hb).restrict sub
      slow := (h.reply.slow.grow hb).restrict sub
      timed := s.timed_mono h.reply.timed hr
      timedSlow := s.timed_mono h.reply.timedSlow hr
      delay := h.reply.delay
    }
    smooth := h.smooth
    equation := h.equation.restrict sub
  }⟩

lemma Holds.load (h : s.Holds w x b r f v) : s.Load w x b r v :=
  let ⟨_, _, h⟩ := h
  h.load

lemma start (s : Session j)
    (hf : Source j s.γ x b r s.o s.a f)
    (goal : Ev (tsupport f ∩ Ep.wedge 43 ⊆ s.G)) :
    s.Holds w x b r f f := by
  have t : Timed j r s.o s.a (0 : ℋ j.Pair) := by
    rw [s.timed]
    exact Ev.all (fun h => tsupport_zero_sub h)
  refine ⟨0, 0, {
    load := {
      band := hf.band.restrict wed_global
      smooth := ?_
      supp := ?_
    }
    reply := ⟨.zero, .zero, t, t, ?_⟩
    smooth := Ev.all (fun _ _ => contDiffAt_const)
    equation := ?_
  }⟩
  · evt [hf.smooth] with sm
    exact fun _ _ => sm.contDiffAt
  · evt [goal, s.timed.mp hf.timed] with goal t
    exact fun _ hp => ⟨t hp, fun hw => goal ⟨hp, hw⟩⟩
  · intro _
    exact ⟨1, Ev.all one_pos, (K.const_mag one_ne_zero).lo,
      Ev.all (fun h => tsupport_zero_sub h)⟩
  · simp only [Twin.act_zero, zero_add, sub_self]
    exact .zero

/-- Bookkeeping of a successful erasure. -/
lemma Holds.update [Ladder] (h : s.Holds w x b r f v) (valid : s.Valid)
    (hw : Ev (Ep.wedge w' ⊆ Ep.wedge w))
    (base : Ev (Ep.wedge w' ⊆ Ep.wedge 50))
    (hr : r ≤ r') (hx : Ep.eps0 ≤ x) (low : x ≤ x') (high : x' ≤ x + Ep.p)
    {target : (ℋ (X 4)) → Prop}
    (ok : (s.task w' x' r' target).Can (b + due x) v) :
    ∃ v' : ℋ j.Pair, s.Holds w' x' (b + fee x) r' f v' ∧ Blank target v' := by
  have pos : b ≤ b + fee x := by price only [hx]
  have le : b + due x ≤ b + fee x := by price only [hx]
  have cost : b + due x + max (10^5 * Ep.p) 0 + 2 * max x' 0 ≤ b + fee x := by
    price only [hx, high]
  obtain ⟨u, g, hu⟩ := h.weaken hw low pos hr
  obtain ⟨z, hz⟩ := ok
  have zo : (wed w' s.γ).Band j.order x' (b + due x) z := hz.band
  have po := (valid.op.restrict (View.of_sub base)).widen
    (show 100 * Ep.p ≤ x' by price only [hx, low])
  refine ⟨v - s.op.act z, ⟨u+z, g, {
    load := {
      band := hu.load.band.sub ((zo.act po).grow cost)
      smooth := ?_
      supp := ?_
    }
    reply := {hu.reply with
      field := hu.reply.field.add (zo.grow le)
      timed := ?_
    }
    smooth := ?_
    equation := hu.equation.congr ?_
  }⟩, ?_⟩
  · evt [hu.load.smooth, valid.smooth, hz.smooth, base] with vs op zs base
    exact fun p hp => (vs p hp).sub ((op p (base hp)).act ((zs p trivial).lower le_top))
  · evt [hu.load.supp, hz.supp] with vs zs
    exact (tsupport_sub ..).trans
      (union_subset vs ((s.op.tsupport_act z).trans zs))
  · rw [s.timed]
    evt [s.timed.mp hu.reply.timed, hz.supp] with us zs
    exact (tsupport_add ..).trans (union_subset us (fun _ hp => (zs hp).1))
  · evt [hu.smooth, hz.smooth] with us zs
    exact fun p hp => (us p hp).add (zs p hp)
  · evt [hu.smooth, hz.smooth] with us zs
    have e : s.op.act (u+z) = s.op.act u + s.op.act z :=
      funext fun p => s.op.act_add ((us p trivial).lower le_top) ((zs p trivial).lower le_top)
    rw [e]
    abel
  · intro p hp
    have eqn : Ev (s.op.act z p = v p) := hz.eqn p hp
    evt [eqn]
    exact sub_eq_zero.mpr eqn.symm

private lemma off_none (plain : s.Plain) : Coupled j s.C where
  band := View.Band.zero.congr (by
    evt [plain]
    rw [plain.1]
    rfl)
  smooth := by
    evt [plain]
    rw [plain.1]
    exact fun _ _ => CAt.const 0

end Session

section

variable [Ladder]

lemma order_le (j : Job) : j.order ≤ Ep.root := by
  cases j <;> simp only [Job.order] <;> price only

/-- Order of small coefficient error through chip localizations;
one order below what's given away from localization. -/
@[price_unfold] def Depth.reserve : ℕ := Ep.root - 301

lemma Depth.to_order {A : ℋ (Wave.LinearEq j.Idx)}
    (h : (Ep.wedgeV 50).Band Depth.reserve (100 * Ep.p) scar A) :
    (Ep.wedgeV 50).Band j.order (100 * Ep.p) (10^5 * Ep.p) A := by
  have diag := (h.trade Ep.root).lower (order_le j)
  have gap : Ep.root - Depth.reserve = 301 := by price only
  rw [gap] at diag
  exact diag.grow (by price only)

lemma Session.valid_of_case {A : ℝ} (D : DeepInputs Ep.chart A)
    (wt : Ep.Weight s.γ) (h : Case j s.C s.G f) : s.Valid := by
  have off : Coupled j s.C := h.elim (fun p => Session.off_none p) And.left
  refine ⟨wt, ?_, ?_⟩
  · have g := Depth.to_order ((D.actual j).lower (by price only))
    exact g.prod (off.band.mono le_rfl (by price only) (by price only))
  · evt [D.smooth j, off.smooth] with d o
    exact fun p hp => (d p hp).prodMk (o p hp)

end

/-- Suitable erasure target in this system. -/
structure Fits (w : ℝ) (t : (ℋ (X 4)) → Prop) : Prop where
  level : w ∈ Ep.levels
  inside (p : ℋ (X 4)) : t p → Ev (p ∈ Ep.wedge w)
  cosat : Sat fun p : ℋ (X 4) => ¬ t p

lemma fitsDeep : Fits 50 deep :=
  ⟨Ep.levN 50, fun _ h => h.1.1, by sati⟩

lemma fitsAxis : Fits 47 (axis 47) :=
  ⟨Ep.levN 47, fun _ h => h.1, by sati⟩

lemma fitsHaze : Fits 43 haze :=
  ⟨Ep.levN 43, fun _ h => h.1, by sati⟩

namespace Session
open scoped Est

variable {t : (ℋ (X 4)) → Prop}

lemma patch [Ladder] (geo : Ep.Wedges) (ht : Fits w t)
    (hx : Ep.eps0 ≤ x) (hf : Ev (tsupport f ⊆ s.gate r)) (hr : r ≤ 1)
    (qs : Finset ℝ) (hq : ∀ q ∈ qs, q ∈ Icc 0 (3 * Ep.p))
    (ok : ∀ p : ℋ (X 4), t p → Ev (f p ≠ 0) →
      ∃ q ∈ qs, (s.task w x' r' t).Works (b + piece x) f p q) :
    (s.task w x' r' t).Can (b + due x) f := by
  have sane : (s.task w x' r' t).Sane := ⟨by sati, ht.cosat⟩
  refine (Erase.patch (R := 1 + length) sane qs hq (X.cons s.o 0) ?_ ?_ ok).grow
    (by price only [hx])
  · unfold length
    est_core [K.log_mag.bd]
    all_goals price only
  · intro p hp nz
    obtain ⟨_, hg⟩ := geo.geom
    evt [hf, ht.inside p hp, hg, nz] with hf hw hg nz
    have tm := (s.mem_clock.mp (hf (subset_tsupport f nz)).1).1
    have space : ‖X.tail p‖ ≤ 1 :=
      (norm_le_len _).trans ((hg.level w ht.level).subset hw).1
    rw [dist_eq_norm, ← X.cons_tail p, ← X.cons_sub, X.norm_cons, sub_zero]
    price! only [hr, tm, space, length_pos]

end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
