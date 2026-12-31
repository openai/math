module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Sound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadiusAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorUtilities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthBadWedgeHarbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels

/-!
# Globalization of local tests

This takes us up to but not including restoration of feedback terms
and correction of slow errors in the linear parametrix. We use the
wave interfaces of Interior.Bridge and Interior.Local.

* Local tests on windows give 'drafts': solving on the wedge with
  a slow error and a tail, the latter controlled just at values.
  These add and localize in time; `Draft.stitch` glues.
* `Dispatch` distinguishes two ways we can get a window draft:
  it's ready for the clear solver, or we can release to a ready source.
  These options also allow requesting a saving after the release.
* `prepare_route`: globally extend and smooth the source modulo
  negligible error, with location control to arrange Dispatch.
  In the retarded case we use the (small) strict delay from smoothing,
  letting us avoid any endpoint issues.
* `get_draft`: apply window solves and stitch.
* `improve`: renew control on the tail in a draft.
* `finish`: cavity lift.
* `solver`: the resulting wave solver, meeting all the route requests.

A draft allows payment for a possible high-price piece v (in peel
decomposition); for the lift we check this piece doesn't hurt by
estimating f−D v on the full domain (`fill_cost`, D is the single
wave operator). In the coupled problem only the first component
gets lifted at this stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.Waves

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open Ep (K Weight eps0 χ)

open scoped Price

open Filter Topology
open scoped ContDiff

/-! ### Window grid

Time partition centers spaced at .35 window lengths. The supports
returned by a solve can have radius up to .4; on gluing one needs
only three consecutive centers at once.
-/

section Grid

@[price_unfold] def center [Cur] (i : ℤ) : ℝ := (0.35 * length) * i

/-- Fence falling just after halfway between centers. -/
def fence [Cur] (i : ℤ) :=
  fog {x : X 4 | x 0 ≤ center i + 0.175 * length} 1

def part [Cur] (i : ℤ) := fence i - fence (i - 1)

lemma long : Ev (1000 ≤ length) := by
  evt [K.large (Real.exp 1000)] with h
  have b := (Real.le_log_iff_exp_le K.pos).mpr h
  exact b.trans (le_self_pow₀ (by price only [b]) (by decide))

lemma left [Cur] {i : ℤ} {x : X 4}
    (h : x 0 ≤ center i + 0.175 * length) : fence i x = 1 :=
  fog_of_mem one_pos h

lemma right [Cur] {i : ℤ} {x : X 4}
    (h : center i + 0.175 * length + 2 ≤ x 0) : fence i x = 0 := by
  apply fog_eq_zero one_pos
  intro y hy
  change y 0 ≤ _ at hy
  price only [h, hy, dist_le_pi_dist x y 0]

lemma support [Cur] (len : 1000 ≤ length) (i : ℤ) :
    tsupport (part i) ⊆ {x | |x 0 - center i| ≤ 0.2 * length} := by
  apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
  intro x hx
  by_contra hn
  apply hx
  change fence i x - fence (i - 1) x = 0
  change ¬ |x 0 - center i| ≤ _ at hn
  rcases lt_abs.mp (lt_of_not_ge hn) with r | l
  · rw [right (by price only [len, r]), right (by price only [len, r]), sub_self]
  · rw [left (by price only [len, l]), left (by price only [len, l]), sub_self]

lemma near_total [Cur] (len : 1000 ≤ length) {i : ℤ} {x : X 4}
    (h : |x 0 - center i| ≤ 0.2 * length) :
    part (i-1) x + part i x + part (i+1) x = 1 := by
  simp only [part, Pi.sub_apply, add_sub_cancel_right]
  rw [left (i := i+1) (by price only [len, h]),
    right (i := i-1-1) (by price only [len, h])]
  abel

lemma nearest (t : ℋ ℝ) : ∃ i : ℋ ℤ, Ev (|t - center i| ≤ 0.175 * length) := by
  refine ⟨round (t / (0.35 * length)), ?_⟩
  evt [long] with len
  have h := abs_sub_round (t / (0.35 * length))
  have p : 0 < 0.35 * length := by price only [len]
  rw [div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p] at h
  exact h.trans (by price only)

variable {E : Type} [NormedAddCommGroup E]

def Wrap (i : ℋ ℤ) (f : ℋ (X 4 → E)) :=
  Ev (tsupport f ⊆ {x | |x 0 - center i| ≤ 0.4 * length})

lemma Wrap.add {i : ℋ ℤ} {f g : ℋ (X 4 → E)} (h : Wrap i f) (k : Wrap i g) :
    Wrap i (f + g) := by
  unfold Wrap at h k ⊢
  evt [h, k]
  exact (tsupport_add ..).trans (Set.union_subset h k)

def glue (f : ℤ → X 4 → E) (x : X 4) : E := ∑' i, f i x

lemma glue_here {f : ℋ (ℤ → X 4 → E)} (w : ∀ i : ℋ ℤ, Wrap i (f i)) (i : ℋ ℤ) :
    Ev (∀ x : X 4, |x 0 - center i| ≤ 0.2 * length →
      glue f x = f (i-1) x + f i x + f (i+1) x) := by
  have w : Ev (∀ i : ℤ, tsupport (f i) ⊆ {x | |x 0 - center i| ≤ 0.4 * length}) :=
    Ev.forall_iff.mpr w
  evt [w, long] with w len
  intro x hx
  unfold glue
  rw [tsum_eq_sum (s := {i - 1, i, i+1})]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  intro k hk
  by_contra hn
  have hk' : |x 0 - center k| ≤ 0.4 * length := w k (subset_tsupport _ hn)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have p : k ≤ i - 2 ∨ i + 2 ≤ k := by omega
  price only [hx, hk', len, p]

lemma part_band (i : ℋ ℤ) {n : ℕ} {x : ℝ} :
    (View.all K (X 4)).Band n x 0 (part i) := by
  have h (i : ℋ ℤ) : (View.all K (X 4)).Band 0 0 0 (fence i) :=
    fog_band (Ev.all one_pos) (by simpa using (K.pow_mag 0).2) _
  exact ((h i).sub (h (i - 1))).of_slow

end Grid

/-! ### Draft solutions on wedge -/

variable [Epoch]

/-- Test full-cylinder points which are not wedge points. -/
def cavity (γ : ℋ ℝ) :=
  (full 20 γ).restrict (fun y => ¬ (wed 20 γ).has y)

/-- Acceleration f (pair-valued) solved on wedge with displacement
u + v, slow error g, plus tail of cost N just at values; at width x
with cost c. In this stage we keep both rows for the triangular problem.
The start condition a need only be significant (retarded) for rough jobs;
if so we'll use this only unmarked.

Allow v (long term, for marked solutions) an expensive band. It matters
that this still has *some* fixed price so we can localize. We have
properties also on full cylinder for v, and record vanishing (in powers)
in the cavity. This last would already follow from peeling when γ=0
(as is the case in our actual marked solves); we just use an explicit
away property from the path answer. -/
structure Draft (j : Job) (γ : ℋ ℝ) (C : j.Coil) (a : Start j)
    (mark : Bool) (x c N : ℝ) (f u v g : ℋ j.Pair) : Prop where
  short : (wed 20 γ).Band j.order x c u
  peeled : ∀ i, Ep.Peeled Ep.bendRadius (fun y => v y i)
  longBand : (full 20 γ).Band j.order x (c + 3 * Ep.b) v
  off : mark = false → (full 20 γ).Null v
  away : (cavity γ).Null v
  slow : (wed 20 γ).Band j.order slowCut c g
  onU : a.On (wed 20 γ) u
  late : a.Late (wed 20 γ) g
  eqn : (wed 20 γ).Bd N ((C.op .interior).act (u + v) + g - f)

variable {j : Job} {γ : ℋ ℝ} {C : j.Coil} {a : Start j}
    {m : Bool} {x c t N : ℝ}

namespace Draft

variable {f u v g f' u' v' g' : ℋ j.Pair}

lemma total [Ground] (d : Draft j γ C a m x c N f u v g) : (wed 20 γ).Cap x (u+v) :=
  d.short.cap.add (d.longBand.cap.restrict wedge20)

lemma add [Ground] (d : Draft j γ C a m x c N f u v g) (e : Draft j γ C a m x c N f' u' v' g') :
    Draft j γ C a m x c N (f+f') (u+u') (v+v') (g+g') where
  short := d.short.add e.short
  peeled i := (d.peeled i).add (e.peeled i)
  longBand := d.longBand.add e.longBand
  off k := (d.off k).add (e.off k)
  away := d.away.add e.away
  slow := d.slow.add e.slow
  onU k := (d.onU k).add (e.onU k)
  late := d.late.add e.late
  eqn := by
    intro y h
    have b := (d.eqn y h).add (e.eqn y h)
    apply b.congr
    evt [d.total.uc y h 2 le_top, e.total.uc y h 2 le_top] with l r
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [add_add_add_comm u, Twin.act_add _ l r]
    abel

lemma input (d : Draft j γ C a m x c N f u v g) (e : (wed 20 γ).Null (f' - f)) :
    Draft j γ C a m x c N f' u v g :=
  { d with
    eqn := by
      intro y h
      apply ((d.eqn y h).sub ((e 0 N).bd y h)).congr
      exact Ev.all (sub_sub_sub_cancel_right ..) }

end Draft

/-! ### Locality and gluing

Properties of drafts are slab-local (`Draft.localize`): we can check them
using a replacement on the slab around a test point's time. For peeling
that slab covers whole test spots. For lateness of the slow error we first
get the weak start condition this way, then recover strict delay by the
replacement on a single slab, centered at the start.
-/

section Slabs

variable {E : Type} {f g : ℋ (X 4 → E)} {t : ℋ ℝ}

def Here (t : ℋ ℝ) (f g : ℋ (X 4 → E)) :=
  Ev (∀ y : X 4, |y 0 - t| ≤ 5 → f y = g y)

omit [Epoch]

lemma Here.germ {y : ℋ (X 4)} (h : Here t f g) (hy : Ev (|y 0 - t| < 5)) :
    Ev (f =ᶠ[𝓝 y] g) := by
  unfold Here at h
  evt [h, hy]
  have c : Continuous (fun y : X 4 => |y 0 - t|) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds hy)] with z hz
  exact h z hz.le

lemma Here.here {y : ℋ (X 4)} (h : Here (y 0) f g) :
    Ev (f =ᶠ[𝓝 y] g) :=
  h.germ (Ev.all (by intro; rw [sub_self, abs_zero]; norm_num))

lemma either (s t : ℋ ℝ) : Ev (s ≤ t) ∨ Ev (t ≤ s) :=
  Ev.or_iff.mp (Ev.all (le_total ..))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : View K (X 4)} {F : (ℋ ℝ) → ℋ (X 4 → E)}
    (e : ∀ t : ℋ ℝ, Here t f (F t))

include e

lemma patch_low {n : ℕ} (h : ∀ t : ℋ ℝ, D.Low n c (F t)) : D.Low n c f :=
  fun y hy => (h (y 0) y hy).congr (e _).here

lemma patch_late (h : ∀ t : ℋ ℝ, a.Late D (F t)) : a.Late D f := by
  have now : a.On D f := fun r n c => patch_low e fun t => (h t).onTime r n c
  intro r
  obtain ⟨s, gt, lo, k⟩ := h a.time r
  have clip : ∃ t : ℋ ℝ, Ev (a.time < t) ∧ K.Lo 0 (t - a.time) ∧
      Ev (t ≤ s) ∧ Ev (t ≤ a.time + 1) := by
    rcases either s (a.time+1) with l | r
    · exact ⟨s, gt, lo, Ev.all le_rfl, l⟩
    · refine ⟨a.time+1, Ev.all (lt_add_one _), ?_, r, Ev.all le_rfl⟩
      simpa using (K.pow_mag 0).2
  obtain ⟨t, gt, lo, l, p⟩ := clip
  refine ⟨t, gt, lo, fun n N y hy => ?_⟩
  rcases either (y 0) a.time with i | i
  · exact now r n N y ⟨hy.1, i⟩
  · refine (k n N y ⟨hy.1, ?_⟩).congr ((e _).germ ?_)
    · evt [hy.2, l] with h l; exact h.trans l
    · evt [hy.2, p, i] with hy p i; price! only [hy, p, i]

end Slabs

lemma inside [Ground] : Ep.W20Inside :=
  Ground.wedges.ev_punct_subset_work at20

lemma small_spot {δ : ℋ ℝ} (m : Margin δ) {x y : ℋ (X 4)} (h : (WTest.spot x).has y) :
    Ev (dist y x < δ) := by
  obtain ⟨r, l, p⟩ := exists_between (neg_neg_of_pos WTest.ampRate_pos)
  change Ev (y ∈ Metric.closedBall x WTest.radius) at h
  evt [h, m.1, m.2 r p] with h pos b
  rw [Real.norm_of_nonneg pos.1.le] at b
  exact (Metric.mem_closedBall.mp h).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt K.one_lt l).trans_le b)

lemma Draft.localize [Ground] {f u v g : ℋ j.Pair}
    (patch : ∀ t : ℋ ℝ, ∃ f' u' v' g' : ℋ j.Pair,
      Draft j γ C a m x c N f' u' v' g' ∧ Here t f f' ∧ Here t u u' ∧ Here t v v' ∧ Here t g g') :
    Draft j γ C a m x c N f u v g := by
  choose F U V G d ef eu ev eg using patch
  refine {
    short k := patch_low eu fun t => (d t).short k
    longBand k := patch_low ev fun t => (d t).longBand k
    slow k := patch_low eg fun t => (d t).slow k
    onU r k N := patch_low eu fun t => (d t).onU r k N
    late := patch_late eg fun t => (d t).late
    off h k N := patch_low ev fun t => (d t).off h k N
    away k N := patch_low ev fun t => (d t).away k N
    peeled := ?_
    eqn := ?_
  }
  · intro i
    refine Ep.Peeled.glue inside ?_
    intro x _
    refine ⟨_, (d (x 0)).peeled i, View.Null.zero.germ ?_⟩
    intro y hy
    have b : Ev (|y 0 - x 0| < 5) := by
      have m : Margin 1 := ⟨Ev.all ⟨one_pos, le_rfl⟩, by simpa using (K.pow_mag 0).2⟩
      evt [small_spot m hy.2] with p
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ _).trans_lt (p.trans (by norm_num))
    evt [(ev _).germ b] with h
    exact h.mono fun z hz => (sub_eq_zero.mpr (congrFun hz i)).symm
  · intro y hy
    apply ((d (y 0)).eqn y hy).congr
    evt [(ef (y 0)).here, (eu (y 0)).here, (ev (y 0)).here, (eg (y 0)).here] with p b k r
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [Twin.act_congr _ (b.add k), p.eq_of_nhds, r.eq_of_nhds]

def chop [Cur] (f : j.Pair) (i : ℤ) (y : X 4) := part i y • f y

/-- Solve over the whole timeline given an internal family of window
solves. On each slab we reduce to just three drafts and add. -/
lemma Draft.stitch [Ground] {f : ℋ j.Pair} {u v g : ℋ (ℤ → j.Pair)}
    (p : ∀ i : ℋ ℤ, Draft j γ C a m x c N (chop f i) (u i) (v i) (g i) ∧
      Wrap i (u i) ∧ Wrap i (v i) ∧ Wrap i (g i)) :
    Draft j γ C a m x c N f (glue u) (glue v) (glue g) := by
  apply localize
  intro t
  obtain ⟨i, hi⟩ := nearest t
  have near : Ev (∀ y : X 4, |y 0 - t| ≤ 5 → |y 0 - center i| ≤ 0.2 * length) := by
    evt [hi, long] with a len
    intro y hy
    price only [a, len, hy]
  have here {u : ℋ (ℤ → j.Pair)} (w : ∀ k : ℋ ℤ, Wrap k (u k)) :
      Here t (glue u) (u (i-1) + u i + u (i+1)) := by
    unfold Here
    evt [glue_here w i, near] with g n
    exact fun y h => g y (n y h)
  refine ⟨_, _, _, _, ((p (i-1)).1.add (p i).1).add (p (i+1)).1, ?_,
    here (fun k => (p k).2.1), here (fun k => (p k).2.2.1), here (fun k => (p k).2.2.2)⟩
  unfold Here
  evt [near, long] with n len
  intro y h
  simp only [Pi.add_apply, chop, ← add_smul]
  rw [near_total len (n y h), one_smul]

/-! ### Local solves -/

section Time

/-- Start s used in a window must be strictly later than the
actual start if that's prescribed. This lets us replace the
window support conditions by vanishing in powers on prefixes. -/
def Since {j : Job} (a : Start j) (s : ℋ ℝ) : Prop :=
  a.ret → Ev (a.time < s)

variable {i : ℋ ℤ} {s : ℋ ℝ} {u : ℋ j.Pair} {r : ℝ}

omit [Epoch] in
lemma enlarge {R : ℝ} (h : Timed j r (center i) s u) (le : r ≤ R) :
    Timed j R (center i) s u := by
  refine ⟨?_, h.past⟩
  evt [h.window, long] with k l
  intro y hy
  exact (show |_ - _| ≤ _ from k hy).trans (mul_le_mul_of_nonneg_right le (by price only [l]))

lemma null_of_past {t : ℋ ℝ} (lt : Ev (t < s))
    (p : Ev (tsupport u ⊆ {y | s ≤ y 0})) :
    ((wed 20 γ).through t).Null u := by
  refine .of_off fun y hy => ?_
  evt [lt, p, hy.2] with lt p h
  exact fun z => (h.trans_lt lt).not_ge (p z)

lemma Since.onTime (k : Since a s) (h : Timed j r (center i) s u) :
    a.On (wed 20 γ) u := fun t => null_of_past (k t) (h.past (a.ok t))

lemma Since.late (k : Since a s) (h : Delayed j s u) :
    a.Late (wed 20 γ) u := by
  intro r
  obtain ⟨δ, p, l, w⟩ := h (a.ok r)
  refine ⟨a.time + δ, p.mono fun h => lt_add_of_pos_right _ h, ?_, null_of_past ?_ w⟩
  · simpa using l
  · exact (k r).mono fun h => add_lt_add_left h _

end Time

section Local

def ClearSource (j : Job) (γ : ℋ ℝ) (m : Bool) (t : ℝ) (f : ℋ j.Pair) :=
  (∀ y : ℋ (X 4), Ev (y ∈ tsupport f) → Ep.Clear y) ∧ Path.Request j γ m t f

/-- Scheduling the window solves (given suitable size and support).
Either run the clear solver directly, or first reduce (bad solver)
with a release goal G sufficient to get the same price request.
The first option matters for interference: a bad-source solve
need not preserve phase space information like NoEntry. -/
def Dispatch (j : Job) (γ : ℋ ℝ) (C : j.Coil)
    (m : Bool) (t : ℝ) (f : ℋ (ℤ → j.Pair)) : Prop :=
  (∀ i : ℋ ℤ, ClearSource j γ m t (f i)) ∨
  ∃ G : ℋ (Set (X 4)), (∀ i : ℋ ℤ, Bad.Case j C G (f i)) ∧
    ∀ v : ℋ j.Pair, Ev (tsupport v ⊆ G) → Path.Request j γ m t v

lemma Dispatch.any {f : ℋ (ℤ → j.Pair)} (h : ∀ v : ℋ j.Pair, Path.Request j γ m t v) :
    Dispatch j γ 0 m t f :=
  .inr ⟨Set.univ, fun _ => .inl (Ev.all ⟨rfl, rfl⟩), fun _ _ => h _⟩

variable [Ground] [Ladder] {ℓ : ℝ} {f : ℋ (ℤ → j.Pair)} {s : ℋ (ℤ → ℝ)}

lemma clear_solve (w : Weight γ) (svc : Path.ClearService j γ C)
    (tar : Tariff j x ℓ) (ht : 0 ≤ t) (N : ℝ)
    (since : ∀ i : ℋ ℤ, Since a (s i))
    (src : ∀ i : ℋ ℤ,
      Path.Ready j γ (x + χ/10) (c+ℓ) m t (center i) (s i) (f i)) :
    ∃ u v g : ℋ (ℤ → j.Pair), ∀ i : ℋ ℤ,
      Draft j γ C a m (x+χ/10+χ/10) (c+ℓ+ℓ+t*Ep.b) N (f i) (u i) (v i) (g i) ∧
        Wrap i (u i) ∧ Wrap i (v i) ∧ Wrap i (g i) := by
  have p : 0 < χ := Epoch.tiny_pos _
  obtain ⟨u, v, g, h⟩ := svc _ ℓ (c+ℓ) (by price only [p, tar.1.1])
    (tar.toll (by price only [p])) m t (-N) center s f src
  refine ⟨u, v, g, fun i => ?_⟩
  have d := h i
  have sub : (wed 20 γ).Sub (wed 25 γ) :=
    Ground.wedges.wed_mono at20 (Ep.levEv 25) (Ev.all (by norm_num))
  refine ⟨⟨d.field.restrict sub, d.peeled, ?_, ?_, ?_, d.slow.restrict sub,
    (since i).onTime d.timed, (since i).late d.delay, ?_⟩,
    d.timed.window, d.longTime.window, d.timedSlow.window⟩
  · exact (d.long.restrict (full_domain w at20).sub).grow (by price only [ht])
  · exact fun k => View.Null.zero.congr ((d.off k).mono fun h => h.symm)
  · apply View.Null.of_off
    rintro y ⟨hw, hc⟩
    change Ev (y ∈ Ep.work 20) at hw
    change ¬ Ev (y ∈ Ep.wedge 20) at hc
    evt [d.away, hw, Ev.not_iff.mpr hc] with away hw hc
    exact fun z => hc (away ⟨z, hw⟩)
  · simpa only [neg_neg] using d.equation.restrict sub

/-- Run window solves, paying at most two incidentals (one per reduction
or clear solve) on top of the requested rate, independently of precision. -/
lemma window_solve (w : Weight γ) (svc : Path.ClearService j γ C)
    (reduce : Bad.Reduces j γ)
    (tar : Tariff j x ℓ) (ht : 0 ≤ t)
    (since : ∀ i : ℋ ℤ, Since a (s i))
    (src : ∀ i : ℋ ℤ, Source j γ x c 0.2 (center i) (s i) (f i))
    (dis : Dispatch j γ C m t f) :
    ∃ u v g : ℋ (ℤ → j.Pair), ∀ i : ℋ ℤ,
      Draft j γ C a m (x+χ/10+χ/10) (c+ℓ+ℓ+t*Ep.b) N (f i) (u i) (v i) (g i) ∧
        Wrap i (u i) ∧ Wrap i (v i) ∧ Wrap i (g i) := by
  have p : 0 < χ := Epoch.tiny_pos _
  rcases dis with k | ⟨G, k, ok⟩
  · refine clear_solve w svc tar ht N since (fun i => ?_)
    exact ⟨⟨((src i).band.widen (by price only [p])).grow
      (le_add_of_nonneg_right tar.nonneg), (src i).smooth, enlarge (src i).timed (by norm_num)⟩,
      (k i).1, (k i).2⟩

  -- Reduction gives a draft for f minus a clear y; add a clear solve.
  obtain ⟨u₀, g₀, y, h⟩ := reduce C x c ℓ tar.1.1 (tar.toll (by price only [p]))
    center s (fun _ => G) f src k
  obtain ⟨u, v, g, d⟩ := clear_solve (m := m) (f := y) (c := c) w svc tar ht N since
    (fun i => ⟨(h i).source, (h i).clear, ok _ (h i).goal⟩)
  refine ⟨u₀+u, v, g₀+g, fun i => ?_⟩
  obtain ⟨e, wu, wv, wg⟩ := d i
  have r := (h i).reply
  have le : (0.3 : ℝ) ≤ 0.4 := by norm_num
  refine ⟨?_, Wrap.add (enlarge r.timed le).window wu, wv,
    Wrap.add (enlarge r.timedSlow le).window wg⟩
  have first : Draft j γ C a m (x+χ/10+χ/10) (c+ℓ+ℓ+t*Ep.b) N
      (f i - y i) (u₀ i) 0 (g₀ i) := by
    have sub : (wed 20 γ).Sub (wed 40 γ) :=
      Ground.wedges.wed_mono at20 (Ep.levEv 40) (Ev.all (by norm_num))
    have le : c+ℓ ≤ c+ℓ+ℓ+t*Ep.b := by price only [tar.nonneg, ht]
    refine ⟨((r.field.restrict sub).grow le).widen (by price only [p]), fun _ => Ep.Peeled.zero,
      .zero, fun _ => .zero, .zero, (r.slow.restrict sub).grow le,
      (since i).onTime r.timed, (since i).late r.delay, ?_⟩
    apply (((h i).equation.restrict sub) 0 N).bd.congr
    evt []
    rw [add_zero]
    abel
  simpa only [sub_add_cancel, zero_add, Pi.add_apply] using first.add e

end Local

/-! ### Preparing global acceleration inputs -/

/-- Pass from f to a smooth p on the whole space, agreeing in powers,
and starting strictly later if retarded. -/
structure Prepared (j : Job) (γ : ℋ ℝ) (a : Start j) (x c : ℝ) (f p : ℋ j.Field) : Prop where
  band : (Ep.globalV γ).Band j.order x c p
  smooth : Ev (ContDiff ℝ ∞ p)
  agree : (full 20 γ).Null (f - p)
  past : a.ret → ∃ s : ℋ ℝ, Ev (a.time < s) ∧ Ev (tsupport p ⊆ {y | s ≤ y 0})

lemma prepare [Ground] {f : ℋ j.Field} (w : Weight γ)
    (b : (full 20 γ).Band j.order x c f) (h : a.On (full 20 γ) f) :
    ∃ p : ℋ j.Field, Prepared j γ a x c f p := by
  have v := full_domain w at20
  let z := max x 0 + 1
  obtain ⟨_, b, sm, e, p⟩ := v.smooth_extend b a.ret h (lt_add_one _)
  refine ⟨_, b, sm, e.symm, fun r => ⟨a.time + soften.delay z, ?_, ?_⟩⟩
  · exact (soften.delay_pos _).mono fun hp => lt_add_of_pos_right _ hp
  · exact (p r).mono fun h y hy =>
      show a.time + soften.delay z ≤ y 0 from le_of_lt (h hy)

def inject {j : Job} (p : j.Field) : j.Pair := Twin.join p 0

omit [Epoch] in
lemma chop_support [Cur] (p : j.Field) (i : ℤ) :
    tsupport (chop (inject p) i) ⊆ tsupport p := by
  refine (tsupport_smul_subset_right ..).trans ?_
  apply closure_mono
  intro y hy e
  apply hy
  change Twin.pack (p y) 0 = 0
  rw [e, Twin.pack_zero]

/-- After preparation and time cutoff we meet the requirements of window
tests as regards bounds, smoothness and timing. Put the source in the
first row only. -/
lemma Prepared.source {f p : ℋ j.Field}
    (prep : Prepared j γ a x c f p) :
    ∃ s : ℋ (ℤ → ℝ), (∀ i : ℋ ℤ, Since a (s i)) ∧
      ∀ i : ℋ ℤ, Source j γ x c 0.2 (center i) (s i) (chop (inject p) i) := by
  have win (i : ℋ ℤ) :
      Ev (tsupport (chop (inject p) i) ⊆ {y | |y 0 - center i| ≤ 0.2 * length}) :=
    long.mono fun h => (tsupport_smul_subset_left ..).trans (support h _)
  have past : ∃ s : ℋ (ℤ → ℝ), (∀ i : ℋ ℤ, Since a (s i)) ∧
      ∀ i : ℋ ℤ, Ev (tsupport (chop (inject p) i) ⊆ {y | s i ≤ y 0}) := by
    by_cases k : a.ret
    · obtain ⟨s, v, h⟩ := prep.past k
      exact ⟨fun _ => s, fun _ _ => v, fun _ => h.mono fun z => (chop_support ..).trans z⟩
    refine ⟨fun i => center i - 0.2 * length, fun _ r => (k r).elim, ?_⟩
    intro i
    evt [win i] with h
    intro y hy
    have b := h hy
    change |y 0 - center i| ≤ _ at b
    change center i - _ ≤ y 0
    price only [b]
  obtain ⟨s, v, h⟩ := past
  refine ⟨s, v, fun i => ⟨?_, ?_, win i, fun _ => h i⟩⟩
  · exact ((prep.band.twinJoin .zero).smul_left (part_band i)).grow (by rw [zero_add])
  · evt [prep.smooth] with smooth
    have k : ContDiff ℝ ∞ (inject p) := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      exact CAt.twinJoin smooth.contDiffAt contDiff_const.contDiffAt
    exact ((fog_contDiff one_pos _).sub (fog_contDiff one_pos _)).smul k

section Saving

/-! The saving route has d ∈ [0,1.3] and asks for
main cost (d + .00001) b. Either the source is located clear
and passes a NoEntry test at d, or it's located near bends with
at most d duration units (b·log K) left. See Engine.PeelDefs and Interior.SpecialDef.
-/

abbrev J := Job.nominal
variable {a : Start J} {f p : ℋ J.Field}

/-- Preparation with a cutoff around a support known in powers. -/
lemma Prepared.cut (prep : Prepared J 0 a x c f p)
    (S : ℋ (Set (X 4))) (loc : Ep.Located (fun y : ℋ (X 4) => Ev (y ∈ S)) f)
    {δ : ℋ ℝ} (pos : Ev (0 < δ)) (lo : K.Lo 0 δ) :
    ∃ q : ℋ J.Field, Prepared J 0 a x c f q ∧
      Ev (∀ y ∈ tsupport q, ∃ z ∈ S, dist y z < 2 * δ) := by
  have fb := fog_band (a := 0) pos (by rwa [neg_zero]) S
  let q : ℋ J.Field := fun y => fog S δ y • p y
  have k : (Ep.workV 20).Null (p-f) := by
    rw [← full.zero]; exact prep.agree.symm
  have pz := loc.congr k
  have qz := pz.smul (fb.cap.restrict View.of_sub_all)
  refine ⟨q, ⟨(prep.band.smul_left fb.of_slow).grow (by rw [zero_add]), ?_, ?_, ?_⟩, ?_⟩
  · exact (prep.smooth.and pos).mono fun h => (fog_contDiff h.2 _).smul h.1
  · refine prep.agree.trans ?_
    rw [full.zero]
    intro n N y hy
    by_cases m : Ev (y ∈ S)
    · have z : (Ep.workV 20).Null (0 : ℋ J.Field) := .zero
      apply (z n N y hy).congr
      evt [m, pos]
      exact (fog_eventually_one pos m (by rw [dist_self]; exact pos.le)).mono
        (by intro y h; change p y - fog S δ y • p y = 0; rw [h, one_smul, sub_self])
    · exact (View.Null.sub pz qz) n N y ⟨hy, m⟩
  · intro r; cases a.ok r
  · exact pos.mono fun h _ hy =>
      near_of_mem_tsupport_fog h (tsupport_smul_subset_left _ _ hy)

variable {d : ℝ} {g : ℋ (X 4 → ℝ)}

lemma costly_noEntry [Ladder] (h : Ep.NoEntry d g) (r : d ≤ t) : Ep.NoEntry t g := by
  rintro y hy φ ⟨w, b, v, bend, u⟩
  refine h y hy φ ⟨w, b, v, ?_, u⟩
  have p : 0 < Ep.b := by price
  evt [bend]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r p.le)
    (Real.log_nonneg K.one_lt.le)).trans bend

variable {C : J.Coil}

lemma request (hd : d ∈ Set.Icc 0 1.3) {u : ℋ J.Pair}
    (h : ∀ i, Ep.NoEntry (d+0.00001) (fun y => u y i)) :
    Path.Request J 0 false (d+0.00001) u :=
  .inr ⟨rfl, .inr (.inr ⟨Ev.all rfl, rfl, by price only [hd], h⟩)⟩

/-- Clear saving: dispatch directly. We keep clearance thanks
to a cutoff at a uniform radius; NoEntry is insensitive to
negligible changes on full cylinder and survives the time cutoff. -/
lemma save_clear [Ground] [Ladder] (prep : Prepared J 0 a x c f p)
    (hd : d ∈ Set.Icc 0 1.3) (loc : Ep.Located Ep.Clear f)
    (no : ∀ i, Ep.NoEntry d (fun y => f y i)) :
    ∃ q : ℋ J.Field, Prepared J 0 a x c f q ∧
      Dispatch J 0 C false (d+0.00001) (chop (inject q)) := by
  obtain ⟨δ, pos, lo, clearance⟩ := Ep.Located.uniform loc
  have fg : Ev (0 < δ/4) := pos.mono fun h => div_pos h (by norm_num)
  have lg : K.Lo 0 (δ/4) := by
    simpa [div_eq_mul_inv] using lo.mul (K.const_mag (x := (4 : ℝ)⁻¹) (by norm_num)).2
  obtain ⟨q, b, near⟩ := prep.cut {y | Ep.avoids Ep.haze δ y} clearance fg lg
  refine ⟨q, b, .inl (fun i => ⟨?_, request hd ?_⟩)⟩
  · intro y hy
    refine ⟨δ/4, fg, lg, ?_⟩
    evt [near, hy, pos]
    obtain ⟨z, hz, h⟩ := near y (chop_support _ _ hy)
    intro w hw
    price only [pos, h, hz w hw, dist_triangle z y w, dist_comm z y]
  · have k : (Ep.workV 20).Null (q-f) := by
      rw [← full.zero]; exact b.agree.symm
    rintro ⟨row, j⟩
    have one : Ep.NoEntry d (fun y => (inject q) y (row, j)) := by
      cases row
      · exact (no j).congr inside (k.eval j)
      · exact Ep.NoEntry.zero
    refine costly_noEntry (d := d) ?_ (by price only)
    change Ep.NoEntry d (fun y => part i y * inject q y (row, j))
    simpa only [mul_comm] using one.mul inside
      ((part_band (n := 0) i).cap.restrict View.of_sub_all)

/-- The bend goal guarantees NoEntry at our slightly increased threshold,
just by support. Indeed an entry test that far from the end of the wire
has a base point separated from this region. -/
lemma no_entry_goal (zones : Ep.BendZones) {u : ℋ J.Pair}
    (supp : Ev (tsupport u ⊆ Ep.bendGoal d)) (i : Twin.Idx J.Idx) :
    Ep.NoEntry (d+0.00001) (fun y => u y i) := by
  intro y _ φ e
  have g := zones.entryGap (d := d) e.2 (by price only)
  have gap : Ev (∀ w ∈ Ep.bendGoal d, Ep.bendRadius ≤ dist y w) := by
    evt [g]
    have eq : (Ep.testPose y φ).pt = y := Fin.cons_self_tail y
    rwa [eq] at g
  apply WTest.Quiet.ofReal_null
  refine View.Null.eval (a := u) (.of_off fun z hz => ?_) i
  evt [gap, supp, small_spot zones.margin hz] with gap supp lt
  rw [dist_comm] at lt
  exact fun m => lt.not_ge (gap z (supp m))

open Ep (bendRadius NearBend)

/-- Saving near bends: dispatch via reduction with the bend goal. We first
cut off so we truly have support near the bends with the given remaining
duration bound; then use the release geometry from Path.RadiusAPI. -/
lemma save_near [Ground] (prep : Prepared J 0 a x c f p)
    (sound : Drop.Sound C) (zones : Ep.BendZones)
    (hd : d ∈ Set.Icc 0 1.3) (loc : Ep.Located (NearBend d (4*bendRadius)) f) :
    ∃ q : ℋ J.Field, Prepared J 0 a x c f q ∧
      Dispatch J 0 C false (d+0.00001) (chop (inject q)) := by
  have pos := zones.margin.1.mono fun h => h.1
  obtain ⟨q, b, near⟩ := prep.cut {y | ∃ w ∈ Ep.bends,
    w.remaining ≤ d * Ep.b * Real.log K.val ∧ dist y w.pt ≤ 4*bendRadius}
    loc pos zones.margin.2
  refine ⟨q, b, .inr ⟨Ep.bendGoal d, ?_, fun v h => request hd (no_entry_goal zones h)⟩⟩
  intro i
  refine .inr ⟨⟨sound.band, sound.smooth⟩, zones.release ?_ ?_⟩
  · exact Ground.wedges.ev_mono_punct at20 (Ep.levEv 46) (Ev.all (by norm_num))
  · intro y hy
    unfold NearBend
    evt [pos, hy, near]
    obtain ⟨z, ⟨w, t, k, l⟩, dz⟩ := near y (chop_support _ _ hy.1)
    exact ⟨w, t, k, by price only [dz, l, pos, dist_triangle y z w.pt]⟩

end Saving

variable [Ground] [Ladder]
variable {f : ℋ j.Field}

/-- For the given route, prepare so as to meet the dispatch condition on
the whole family of chopped inputs. -/
lemma prepare_route (w : Weight γ)
    (b : (full 20 γ).Band j.order x c f) (h : a.On (full 20 γ) f)
    (sound : Drop.Sound C) (zones : Ep.BendZones) (r : Route j @γ @C m t @f) :
    ∃ q : ℋ j.Field, Prepared j γ a x c f q ∧
      Dispatch j γ C m t (chop (inject q)) := by
  obtain ⟨p, b⟩ := prepare w b h
  cases r with
  | rough k => exact ⟨_, b, .any fun _ => .inl ⟨k, rfl, rfl⟩⟩
  | nominal => exact ⟨_, b, .any fun _ => .inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
  | peel => exact ⟨_, b, .any fun _ => .inr ⟨rfl, .inr (.inl ⟨Ev.all rfl, rfl, rfl⟩)⟩⟩
  | save hd loc =>
    rcases loc with ⟨loc, no⟩ | loc
    · exact save_clear b hd loc no
    · exact save_near b sound zones hd loc

variable {ℓ : ℝ}

/-- Global wedge solve up to slow error plus (value) tail. -/
lemma get_draft (w : Weight γ)
    (svc : Path.ClearService j γ C) (reduce : Bad.Reduces j γ)
    (sound : Drop.Sound C) (zones : Ep.BendZones)
    (tar : Tariff j x ℓ) (r : Route j γ C m t f)
    (b : (full 20 γ).Band j.order x c f) (h : a.On (full 20 γ) f) (N : ℝ) :
    ∃ u v g : ℋ j.Pair,
      Draft j γ C a m (x+χ/10+χ/10) (c+ℓ+ℓ+t*Ep.b) N (inject f) u v g := by
  obtain ⟨p, k, d⟩ := prepare_route w b h sound zones r
  obtain ⟨s, i, src⟩ := k.source
  obtain ⟨u, v, g, e⟩ := window_solve (N := N) w svc reduce tar r.nonneg i src d
  refine ⟨_, _, _, (Draft.stitch e).input ?_⟩
  apply ((k.agree.restrict wedge20).twinJoin .zero).congr
  evt []
  funext y
  change Twin.pack (f y - p y) 0 = Twin.pack (f y) 0 - Twin.pack (p y) 0
  rw [← Twin.pack_sub, sub_self]

/-! ### Raising accuracy and lifting -/

omit [Ground] [Ladder] in
lemma coupled_congr {p q : ℋ j.Field} (e : (wed 20 γ).bare.Cap x C.actual)
    (b : (wed 20 γ).Cap x q) (n : (wed 20 γ).Null (p-q)) :
    (wed 20 γ).Null (coupled C p - coupled C q) := by
  have a := b.of_null n.symm
  apply (n.acc e).germ
  intro y hy
  evt [a.uc y hy 2 le_top, b.uc y hy 2 le_top] with s t
  filter_upwards [CAt.ev_nat s, CAt.ev_nat t] with z h l
  exact Wave.Coeff.acc_sub _ h l

variable {u v g : ℋ j.Pair}

open Twin (row)

def tighten (j : Job) (x N : ℝ) := N - j.order * max x 0

omit [Ground] [Ladder] in
lemma late_row (k : a.Late (wed 20 γ) g) (i : Bool) : a.Late (wed 20 γ) (row i g) := by
  intro r
  obtain ⟨s, p, l, n⟩ := k r
  exact ⟨s, p, l, n.row i⟩

/-- Set precision in values via `tighten` to ensure desired precision at
band order. We use cap bounds and renewal. Now we have the desired equations
in both rows up to the allowed error, on the wedge. -/
lemma improve (w : Weight γ) (b : CoeffBand j)
    (e : (wed 20 γ).bare.Cap x C.actual) (lo : eps0 ≤ x)
    (fc : (full 20 γ).Cap x f)
    (d : Draft j γ C a m x c (tighten j x N) (inject f) u v g) :
    WaveError j a (wed 20 γ) x c N (f - j.op (row false (u+v))) ∧
    WaveError j a (wed 20 γ) x c N (coupled C (row false (u+v)) - j.op (row true (u+v))) := by
  have sub := (wedge20 (γ := γ)).bare.trans bare55
  have diag := (b.restrict sub).cap.mono (show _ ≤ x by price only [lo])
  have coef : (wed 20 γ).bare.Cap x (C.op .interior) := diag.prod e
  have cp : (wed 20 γ).Cap x ((C.op .interior).act (u+v) + g - inject f) :=
    ((d.total.act coef).add (d.slow.cap.mono (by price only [lo]))).sub
      ((fc.restrict wedge20).twinJoin .zero)
  have tail := (((wed_domain w at20).reg.renew_bd cp d.eqn).trade j.order).grow
    (show _ ≤ N by simp [tighten])
  constructor
  · refine ⟨_, d.slow.row false, late_row d.late _, ?_⟩
    apply (tail.row false).neg.congr
    evt []
    change - (j.op (row false (u+v)) + row false g - f) = _
    rw [neg_sub, sub_add_eq_sub_sub]
  · refine ⟨_, d.slow.row true, late_row d.late _, ?_⟩
    apply (tail.row true).neg.congr
    evt []
    change - (j.op (row true (u+v)) - coupled C (row false (u+v)) + row true g - 0) = _
    abel

section Move
omit [Ground] [Ladder]

variable {d : View K (X 4)} {f g p q : ℋ j.Field}

lemma move_error {z k r : ℝ} (h : WaveError j a d x c N f) (n : d.Null (g-f))
    (xz : x ≤ z) (ck : c ≤ k) (nr : N ≤ r) : WaveError j a d z k r g := by
  obtain ⟨v, b, l, t⟩ := h
  exact ⟨v, b.grow ck, l, (n.band.add ((t.widen xz).grow nr)).congr
    (Ev.all (sub_add_sub_cancel ..))⟩

lemma swap_rhs {y : ℝ} (b : d.Cap x p) (k : d.Cap y q) :
    d.Null ((f - j.op q - j.op p) - (f - j.op (p+q))) :=
  (op_add b k).congr (Ev.all (by intro; abel))

lemma error_band (h : WaveError j a d x c N f)
    (lo : slowCut ≤ x) (le : N ≤ c) : d.Band j.order x c f := by
  obtain ⟨v, b, _, t⟩ := h
  exact ((t.grow le).add (b.widen lo)).congr (Ev.all (sub_add_cancel ..))

end Move

omit [Ground] [Ladder] in
/-- To price a full-cylinder RHS adjusted for the long piece, we
can price it on the wedge (using the equation); off the wedge,
the adjustment vanishes. -/
lemma fill_cost {l : ℋ j.Field} (coef : CoeffBand j)
    (b : (full 20 γ).Band j.order x c f)
    (away : (cavity γ).Null l)
    (k : (wed 20 γ).Band j.order x c (f - j.op l)) :
    (full 20 γ).Band j.order x c (f - j.op l) := by
  intro n y hy
  by_cases hw : (wed 20 γ).has y
  · exact k n y hw
  have sub : (cavity γ).Sub (full 20 γ) := View.restrict_sub
  have nil := coef.op_null (sub.bare.trans bare55) away
  exact ((b.restrict sub).sub nil.band) n y ⟨hy, hw⟩

/-- Lift a draft into the wave answer. Lift *only* its short part, and
only in the first row. This is where we turn the specific properties
of v (long part) into a simple exception to cost (`WithPeel`): since
it vanishes in powers in the cavity, its op cost isn't an issue for the lift. -/
lemma finish {z cost : ℝ}
    (w : Weight γ) (coef : CoeffBand j) (lift : Lifts j γ) (sound : Drop.Sound C)
    (lo : eps0 ≤ x) (hi : x ≤ Epoch.big 700000)
    (b : (full 20 γ).Band j.order x c f)
    (h : a.On (full 20 γ) f)
    (off : a.ret → m = false)
    (d : Draft j γ C a m x c (tighten j x (min N c)) (inject f) u v g)
    (width : x + Ep.p/100 ≤ z) (pay : c + fine + 2*x + liftFee x ≤ cost) :
    ∃ p : ℋ j.Field, WaveResult j γ C a m z cost N f p := by
  have sub := (wedge20 (γ := γ)).bare.trans bare55
  have extra : (wed 20 γ).bare.Cap x C.actual :=
    ((sound.band.restrict wed20_sub.bare).widen (by price only [lo])).cap
  obtain ⟨first, second⟩ := improve w coef extra lo b.cap d

  let l : ℋ j.Field := row false v
  let sh : ℋ j.Field := row false u
  have lb : (full 20 γ).Cap x l := (d.longBand.row false).cap
  have sb : (wed 20 γ).Band j.order x c sh := d.short.row false
  have lz (k : m = false) : (full 20 γ).Null l := (d.off k).row false

  -- Price the RHS for lifting sh: subtract Dl, pricing that
  -- *on the wedge* via the draft equation.
  let up := c + fine + 2*x
  have cu : c ≤ up := by unfold up; price only [lo]
  have e : WaveError j a (wed 20 γ) x up (min N c) (f - j.op l - j.op sh) :=
    move_error first (swap_rhs sb.cap (lb.restrict wedge20)) le_rfl cu le_rfl
  have nu : min N c ≤ up := (min_le_right ..).trans cu
  have rhs : (full 20 γ).Band j.order x up (f - j.op l) := by
    apply fill_cost coef (b.grow cu) (d.away.row false)
    have op := coef.op sub (by price only [lo]) sb
    exact ((error_band e (by price only [lo]) nu).add op).congr (Ev.all (sub_add_cancel ..))

  -- Starts
  have ss : a.On (wed 20 γ) sh := fun k => (d.onU k).row _
  have ds : a.On (wed 20 γ) (j.op sh) := fun k =>
    coef.op_null (fun y h => sub y h.1) (ss k)
  have ls : a.On (full 20 γ) l := fun k => (lz (off k)).restrict View.restrict_sub
  have rs : a.On (full 20 γ) (f - j.op l) := fun k =>
    (h k).sub (coef.op_null (fun y h => bare55 (γ := γ) y h.1) (ls k))

  -- Lift sh and put l back.
  obtain ⟨p, pb, ps, same, err⟩ := lift_wave lift w (by price only [lo])
    hi nu (sb.grow cu) rhs e ss ds rs
  have xz : x ≤ z := by price only [width]
  have uf : up ≤ cost := (le_add_of_nonneg_right (by price only [lo])).trans pay
  have pb' := (pb.widen width).grow pay
  refine ⟨p+l, pb'.cap.add (lb.mono xz), ?_, ?_, fun k => (ps k).add (ls k),
    move_error err (swap_rhs pb.cap lb).symm xz uf (min_le_left ..), ?_⟩
  · exact fun k => pb'.add (lz k).band
  · exact fun _ => ⟨l, fun i => d.peeled (false, i),
      pb'.congr (Ev.all (add_sub_cancel_right ..).symm)⟩

  intro k
  -- In the mixed case there's no long piece to pay for. Keep the second solution on
  -- the wedge; its equation there is unchanged by lifting.
  have full : (wed 20 γ).Band j.order x c (u+v) :=
    d.short.add ((d.off k).restrict wedge20).band
  have repl : (wed 20 γ).Null ((p+l) - row false (u+v)) :=
    same.congr (Ev.all (add_sub_add_right_eq_sub ..).symm)
  refine ⟨row true (u+v), ((full.row true).widen xz).grow (cu.trans uf),
    move_error second ?_ xz (cu.trans uf) (min_le_left ..)⟩
  exact (coupled_congr extra (full.row false).cap repl).congr
    (Ev.all (sub_sub_sub_cancel_right ..).symm)

/-- The assembled wave solver, given wave inputs (local tests, lift and
coefficient and geometric assumptions). -/
public theorem solver (w : Weight γ)
    (coef : CoeffBand j) (lift : Lifts j γ) (sound : Drop.Sound C)
    (svc : Path.ClearService j γ C) (reduce : Bad.Reduces j γ)
    (zones : Ep.BendZones) : WaveSolver j γ C := by
  intro a x ℓ tar m t c f r b h N
  let z := x + χ/10 + χ/10
  let cost := c + ℓ + ℓ + t * Ep.b
  have pχ : 0 < χ := Epoch.tiny_pos _
  have xz : x ≤ z := by unfold z; price only [pχ]
  have lo := tar.1.1.trans xz
  have zx : z ≤ x + χ := by unfold z; price only [pχ]
  have inc : c ≤ cost := by unfold cost; price only [tar.nonneg, r.nonneg]

  obtain ⟨u, v, g, d⟩ := get_draft w svc reduce sound zones tar r b h (tighten j z (min N cost))
  refine finish w coef lift sound lo (zx.trans tar.step_large) ((b.widen xz).grow inc)
    h (fun k => r.unmarked (a.ok k)) d ?_ ?_
  · unfold z
    price only
  · unfold cost
    price only [zx, tar.diff, tar.ge_fine, tar.lift zx]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.Waves
