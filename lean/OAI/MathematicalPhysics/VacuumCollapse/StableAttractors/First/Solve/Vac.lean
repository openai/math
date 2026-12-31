module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.VacDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveFreeze -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Galerkin -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Label -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveLift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Solver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Tiles -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Additional -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation

-- internal

/-!
# Vacuum perturbation

Solver portion of [V] C4, for a single disk (parameter cube).

The rough vacuum solutions come with low-level linear solvability and high-frequency
damping, enough for multipliers even at levels much higher than the regularity of
those solutions. We approximate with Lipschitz families of smooth fields, preserving
stress support and symmetry. Similarly we can individually smooth the variations
coming from linear solvability. We solve away the error with a uniform estimate only
at *medium* regularity; at higher regularity we have a separate estimate whose cost
needn't be uniform along the approximations. (As in [V], aim at high but finite
regularity within the damping range.) Lipschitz dependence follows from a lower-order
secant estimate. Linearized solvability is reobtained at the final solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

-- Price notation: ¤ and ¤[hs] for price only (optional ¤{ids} to unfold).

open scoped Budget -- internal

noncomputable section

-- begin internal

section

open Red
open scoped FastGear FastAdditive
namespace Vacuum

variable {n k : ℕ} {s ε e e' : ℝ} {f : Met}

/-! ## Approximation preserving support -/

/-- If we have a support gap, multiply the smooth approximant by a smooth cutoff. -/
lemma cut (hk : 0 < k) (h : Has k s f)
    (he : Function.support f ⊆ cone e') (gap : e < e') (pos : 0 < ε) :
    ∃ g, Test k g ∧ Function.support g ⊆ cone e ∧ Gear.Bd k s (g - f) ε := by
  obtain ⟨η, c, supp, one, _⟩ := cutoff_closed isClosed_Ici isOpen_Ioi
    (Set.Ici_subset_Ioi.mpr gap)
  let φ (x : X 4) := η (x 0 / len x)
  have per : DSS.Per k φ := by
    intro x
    have b : (0 : ℝ) < 2 ^ k := by positivity
    unfold φ
    rw [len_smul, abs_of_pos b, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ b.ne']
  have sm : COn ⊤ φ {0}ᶜ := by
    intro x hx
    exact c.contDiffAt.comp _ ((contDiff_apply _ _ _).contDiffAt.div
      (contDiffAt_len hx) (len_ne_zero.mpr hx))
  have hp := DSS.has_of_smooth per sm
  let B : ℝ →L[ℝ] Mat 4 →L[ℝ] Mat 4 := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨C, _, b⟩ := DSS.bd_bilin 4 (|s|+3) s s ¤ le_rfl ¤ ¤ B
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt pos (C * DSS.hnorm k (|s|+3) φ)
  obtain ⟨u, tu, hu⟩ := h.approx p
  have test : Test k (fun x => φ x • u x) :=
    fun t => ⟨fun x i j => congrArg (φ x * ·) ((tu t).1 x i j),
      show φ 0 • u 0 = 0 by rw [(tu t).2.1, smul_zero],
      (hp (|t|+3)).bilin (tu t).2.2 ¤ le_rfl ¤ ¤ B⟩
  refine ⟨_, test, fun x hx => ?_, ((test s).sub h).2.bd.mono ?_⟩
  · have nz : x ≠ 0 := by rintro rfl; exact hx (test s).2.1
    have a : φ x ≠ 0 := left_ne_zero_of_smul hx
    exact (le_div_iff₀ (len_pos.mpr nz)).mp (supp (subset_tsupport _ a)).le
  · rw [show (fun x => φ x • u x) - f = fun x => φ x • ((u - f) x) by
      funext x
      rw [Pi.sub_apply, Pi.sub_apply, smul_sub]
      rcases eq_or_ne (f x) 0 with z | nz
      · rw [z, smul_zero]
      have ne : x ≠ 0 := by rintro rfl; exact nz h.2.1
      have e : φ x = 1 := (one _ ((le_div_iff₀ (len_pos.mpr ne)).mpr (he nz))).self_of_nhds
      rw [e, one_smul, one_smul]]
    exact (b (hp _).bd hu.has.2.per ((hu.tap ()).ub hk)).le.trans small.le

/-- Approximate by opening a small margin at the support edge, then using a cutoff. -/
lemma patch (hk : 0 < k) (h : Has k (n + 6) f)
    (he : Function.support f ⊆ cone e) (ep : 0 ≤ e) (el : e < 1) (pos : 0 < ε) :
    ∃ g, Test k g ∧ Function.support g ⊆ cone e ∧ Gear.Bd k n (g - f) ε := by
  -- Deform by a homogeneous time shift w; control the cost by jet convergence
  -- (here k is fixed). The length changes by at most the magnitude of the shift,
  -- so the support moves inward as desired.
  let u : X 4 := Pi.single 0 1
  let w (δ : ℝ) (x : X 4) := x - (δ * len x) • u
  have c := h.2.c (n := n) ¤
  obtain ⟨δ, t, p⟩ := exists_pos_cv_zero
  have j (x : ℋ (X 4)) y (hy : y ≠ 0) (hx : Cv x y) : CvJet n (f ∘ w δ) x f y := by
    have a : CvJet n (w δ) x (fun z => z) y := by
      simpa only [zero_mul, zero_smul, sub_zero] using (CvJet.id (k := n) hx).sub
        (((CvJet.const t).mul (CvJet.fixed (contDiffAt_len hy) hx)).smul
          (CvJet.const (tendsto_const_nhds (x := u))))
    exact (CvJet.fixed (c.2 y hy) a.val).comp a
  have b : Cv (Mn k n (f ∘ w δ - f)) 0 := by
    simpa only [DSS.periodNorm_const, abs_zero, mul_zero] using! DSS.tendsto_periodNorm k
      (fun i => (DSS.stripNorm_cv_of_cvJet j DSS.window_χ i le_rfl).2)
  apply Ev.const_iff.mp
  evt [p, t.eventually (gt_mem_nhds zero_lt_one), b.eventually (ge_mem_nhds (half_pos pos))]
    with dp dl b
  let v := f ∘ w δ
  have l (x) : len x - δ * len x ≤ len (w δ x) := by
    have m := len_add_le (w δ x) ((δ * len x) • u)
    unfold w at m
    rwa [sub_add_cancel, len_smul, abs_of_nonneg (mul_nonneg dp.le (len_nonneg x)),
      show len u = 1 by simp [u], mul_one, ← sub_le_iff_le_add] at m
  have hv : Has k n v := by
    refine ⟨fun x => h.1 _, show f (w δ 0) = 0 by simpa [w] using h.2.1, DSS.has_of_cOn ?_ ?_⟩
    · intro x
      unfold v; rw [Function.comp_apply, Function.comp_apply]
      have ew : w δ ((2 : ℝ) ^ k • x) = (2 : ℝ) ^ k • w δ x := by
        unfold w
        rw [len_smul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), mul_left_comm,
          smul_sub, mul_smul]
      rw [ew, h.2.2.per]
    · intro x hx
      have ne : w δ x ≠ 0 :=
        len_pos.mp ((sub_pos.mpr (mul_lt_of_lt_one_left (len_pos.mpr hx) dl)).trans_le (l x))
      exact (c.2 _ ne).comp _ (contDiffAt_id.sub
        ((contDiffAt_const.mul (contDiffAt_len hx)).smul contDiffAt_const))
  have sp : Function.support v ⊆ cone (e + (1 - e) * δ) := by
    intro x hx
    have a := (mul_le_mul_of_nonneg_left (l x) ep).trans
      (show _ ≤ w δ x 0 from he hx)
    unfold w at a
    rw [Pi.sub_apply, Pi.smul_apply, show u 0 = 1 by simp [u], smul_eq_mul, mul_one,
      le_sub_iff_add_le] at a
    exact le_trans (show (e + (1 - e) * δ) * len x ≤ _ from le_of_eq (by ring)) a
  obtain ⟨g, tg, sg, bg⟩ := cut hk hv sp (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr el) dp))
    (half_pos pos)
  refine ⟨g, tg, sg, ?_⟩
  have a := bg.add ((hv.sub (h.lower ¤)).2.bd.mono b)
  rwa [sub_add_sub_cancel, add_halves] at a

variable {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Gear.Lawful F]

lemma smooth_top [Gear.Thin F] {v : F} (h : ∀ s, Gear.Has k s v) : Gear.C ⊤ v :=
  Gear.c_iff.mpr ⟨(h 0).rep, fun i x hx => contDiffAt_infty.mpr fun m =>
    ((h (m + 6)).c (n := m) ¤).tap i x hx⟩

lemma bd_eq {u v : F} (p : 0 < ε) (h : v = u) : Gear.Bd k s (u - v) ε := by
  rw [h, sub_self]
  exact Gear.bd_zero.mono p.le

/-- Smooth a vacuum cell. `patch` on the stress; ordinary density on metric and gauge. -/
lemma cell (hk : 0 < k) (ep : 0 ≤ e) (el : e < 1) (pos : 0 < ε)
    {x : Cell} (ax : x.Allowed true e) (hx : Gear.Has k (n + 6) x) :
    ∃ y : Cell, y.Allowed true e ∧ (∀ s, Gear.Has k s y) ∧ Gear.Bd k n (y - x) ε := by
  have h := hx.lower (show (n : ℝ) ≤ n + 6 from ¤)
  obtain ⟨g, tg, bg⟩ := Has.approx ⟨ax.1, h.1⟩ pos
  obtain ⟨S, tS, sS, bS⟩ := patch hk ⟨ax.2.sym, hx.2.2.2⟩ ax.2.supp ep el pos
  obtain ⟨v, v0, vp, vc, vb⟩ := h.2.2.1.2.approx pos
  have tv t : Gear.Has k t v := ⟨v0, DSS.has_of_smooth vp vc t⟩
  refine ⟨(g, 0, v, S), ⟨(tg 0).1, (tS 0).1, sS, fun _ => rfl⟩,
    fun t => ⟨(tg t).2, Gear.has_zero, tv t, (tS t).2⟩, ?_⟩
  have v : Gear.Bd k n (v - x.a) ε := ((tv n).sub h.2.2.1).bd.mono vb.le
  exact bg.prod ((bd_eq pos (ax.2.noGas rfl)).prod (v.prod bS))

/-! ## Approximation over a compact parameter space -/

section labels
variable {J : Type} [MetricSpace J]

def Lipschitz (k : ℕ) (s : ℝ) (f : J → F) :=
  ∃ K : ℝ, ∀ t u, Gear.norm k s (f t - f u) ≤ K * dist t u

/-- Local constant approximations glue into a global Lipschitz approximation. -/
lemma approximate [CompactSpace J] (x : J → F) (P : Submodule ℝ F)
    (pt : ∀ i, ∃ y ∈ P, Gear.Has k s y ∧ {t | Gear.Bd k s (y - x t) ε} ∈ nhds i) :
    ∃ z : J → F, Lipschitz k s z ∧ ∀ t, z t ∈ P ∧ Gear.Bd k s (z t - x t) ε := by
  choose y h r a using pt
  obtain ⟨w, hw⟩ := exists_tiles a
  obtain ⟨S, lip, b⟩ := hw.finite
  refine ⟨fun t => ∑ i ∈ S, w i t • y i, ?_, fun t =>
    ⟨P.sum_mem fun i _ => P.smul_mem _ (h i), ?_⟩⟩
  · choose K g using lip
    refine ⟨∑ i ∈ S, K i * Gear.norm k s (y i), fun t u => ?_⟩
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Gear.bd_sum fun i _ => ?_).le
    rw [← sub_smul, mul_right_comm]
    exact ((r i).bd.smul _).mono
      (mul_le_mul_of_nonneg_right ((g i).dist_le_mul t u) (Gear.norm_nonneg ..))
  · obtain ⟨e, u⟩ := b t
    have m (i) : Gear.Bd k s (w i t • (y i - x t)) (w i t * ε) := by
      by_cases n : w i t = 0
      · rw [n, zero_smul, zero_mul]
        exact Gear.bd_zero
      have l : Gear.Bd k s (y i - x t) ε := ((u i).2 n).2
      simpa only [abs_of_nonneg (u i).1] using l.smul (w i t)
    simpa only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
      e, one_smul, one_mul] using Gear.bd_sum (fun i (_ : i ∈ S) => m i)

end labels

open Filter
open scoped Topology

/-! ## Rough cube of solutions -/

abbrev Tag := ↥cube
local instance : Nonempty Tag := ⟨⟨0, show ‖(0 : X 4)‖ ≤ 1 by simp⟩⟩

local instance : CompactSpace Tag := by
  apply isCompact_iff_compactSpace.mp
  rw [show cube = Metric.closedBall 0 1 by ext; exact mem_closedBall_zero_iff.symm]
  exact isCompact_closedBall ..

/-- Reduced fields plus anchor background. -/
abbrev Data := Cell × Met

/-- Package all hypotheses: the rough disk, with ray damping up to desired height. -/
structure Disk (n k H : ℕ) where
  e : ℝ
  d : ℝ
  cells : X 4 → Cell
  backs : X 4 → Met
  hn : 10000 ≤ n
  height : n + 500 ≤ H
  rough : Rough (n + 500) k e d cells backs
  damp : ∀ t ∈ cube, Damps H (cells t).g

variable {H m : ℕ}

namespace Disk

variable (W : Disk n k H)

-- Cube data x and bg form the raw disk. `pour` extracts the actual frame from data,
-- via filling at the given anchor (`gate`); `frame` for the raw disk.

def x (t : Tag) := W.cells t
def bg (t : Tag) := W.backs t
def raw (t : Tag) : Data := (W.x t, W.bg t)
def gate (u : Data) : Anchor := ⟨W.e, W.d, u.2⟩
def pour (u : Data) := fill (W.gate u).ref u.1
abbrev base (t : Tag) := W.gate (W.raw t)
abbrev frame (t : Tag) := W.pour (W.raw t)

lemma dock (t) : ∃ K, Dock (n + 500) k (W.base t) K :=
  (W.rough.each t t.property).2.2.2.2.1

lemma gap : 0 < W.e ∧ W.e < W.d ∧ W.d < 1 := by
  obtain ⟨_, a⟩ := W.dock (Classical.ofNonempty)
  have c := one_div_pos.mpr (one_pos.trans_le a.one_le)
  exact ⟨c.trans_le a.outer, (lt_add_of_pos_right _ c).trans_le a.gap,
    a.inner.trans_lt (sub_lt_self _ c)⟩

include W in
lemma pos : 0 < k := (W.dock (Classical.ofNonempty)).choose_spec.pos

lemma reg (t) : Gear.Has k (fuel (n + 500)) (W.raw t) :=
  ⟨(W.rough.each t t.property).1, (W.dock t).choose_spec.has⟩

lemma temp (t) : Temp (W.x t).g ∧ Temp (W.bg t) :=
  ⟨(W.rough.each t t.property).2.1, (W.dock t).choose_spec.temp⟩

lemma sym (t) : (W.bg t).Symm := by
  intro x
  rcases eq_or_ne x 0 with rfl | p
  · rw [show W.bg t 0 = 0 from (W.reg t).2.1]
    exact fun _ _ => rfl
  · exact ((W.temp t).2 x p).1.1

lemma valid (t) : (W.x t).Allowed true W.e :=
  (W.rough.each t t.property).2.2.1.lower W.rough.gap.le

lemma cont (hs : s ≤ fuel (n + 500)) :
    Gear.ContinuousOn k s W.raw Set.univ := by
  refine Gear.ContinuousOn.lower (fun t _ => ?_) (fun t _ => W.reg t) hs
  rw [nhdsWithin_univ]
  exact (tendsto_nhdsWithin_iff_subtype t.property _ _).mp
    (W.rough.cont.prod W.rough.cont_bg _ t.property)

variable {t : ℋ Tag} {z : Tag}

lemma close (c : Cv t z) : Gear.o k (fuel (n + 500)) (W.raw t - W.raw z) 1 :=
  (W.cont le_rfl).toTiny (fun y _ => W.reg y) trivial c (Ev.all trivial)

lemma entry (z) : Entry (n + 500) k true (W.base z) (W.x z) :=
  ⟨⟨¤,
    Base.exists W.pos ((W.reg z).fst.fst.lower ¤{fuel}) (W.temp z).1, W.dock z,
    (W.rough.each z z.property).2.2.2.2.2.1⟩, (W.reg z).fst.lower ¤{fuel}, W.valid z, by simp⟩

lemma camp (z) : Camp (n + 500) true k (W.base z) (W.x z) := Camp.static (W.entry z)

lemma pair (z) : Gear.Has k (n + 500 : ℕ) (W.frame z, W.bg z) :=
  ⟨(W.entry z).filled_has, (W.reg z).snd.lower ¤{fuel}⟩

abbrev Highs (p : Tag → Coat) :=
  Garb false k (ladder H) W.bg (fun z => (W.x z).g) p

lemma highs : ∃ p, W.Highs p :=
  have l : (20 : ℝ) ≤ fuel (n + 500) := ¤{fuel}
  garb_exists (ladder_keys H) H (ladder_max H) W.pos
    (fun z => ⟨(W.reg z).fst.fst.lower l, (W.reg z).snd.lower l, W.temp z⟩) (by simp)
    (W.cont l).fst.fst (W.cont l).snd (fun z => W.damp z z.property)

lemma frost [Gear.Thin F] {u : ℋ F} {v : F} (p : 0 < k)
    (h : Gear.o k s (u - v) 1) (g : Gear.Has k s v)
    (l : 4 + (m : ℝ) < s) : Gear.Freeze m u v :=
  (h.uloc (Ev.all p)).stripLim.freeze (h.reg (Ev.all g)) g l

/-- At any point of the raw disk, response target (test,0) at filled frame can be
hit exactly with a variation, itself approximable by smooth variations. -/
lemma dense (z) : Lift.DensePeriodic true W.e k (W.frame z) (W.bg z) := by
  refine ⟨W.temp z, ⟨(W.pair z).periodic, ?_⟩, fun f tf => ?_⟩
  · exact (W.pair z).c (n := 5) ¤
  obtain ⟨u, au, hu, eu⟩ := (W.rough.each z z.property).2.2.2.2.2.2 f (tf 0).1
    (smooth_top fun s => (tf s).2) (tf 0).2.periodic
  have p : 20 ≤ (29 : ℕ) := by decide
  have i : Input 29 k true (W.base z).e u :=
    ⟨hu.lower ¤, hu.fst.lower ¤, au.lower W.rough.gap.le⟩
  have r := (W.entry z).lower (j := 29 + 1) (by decide) ¤
  let P := dfill (W.base z).ref (W.x z) u
  have a : P.Allowed true W.e := r.dfilled_allowed p i
  have h : Gear.Has k 29 P := r.dfilled_has p i
  refine ⟨P, (r.response p i).trans (congrArg (fun f => (f, 0)) eu), ?_⟩
  -- Approximate P by smooth Frames in H^15.
  obtain ⟨w, g, b⟩ := approx_seq (k := k) (s := (15 : ℕ)) (x := P)
    (fun w => w.Allowed true W.e ∧ Gear.Periodic k w ∧ Gear.C ⊤ w)
    (Ev.all zero_lt_one) (Ev.all fun δ j => by
      obtain ⟨v, av, hv, bv⟩ := cell (n := 15) W.pos W.gap.1.le
        (W.gap.2.1.trans W.gap.2.2) j a.1 (h.fst.lower ¤)
      have g (s) : Gear.Has k s ((v, 0) : Frame) := (hv s).prod Gear.has_zero
      exact ⟨(v, 0), ⟨⟨av, fun _ => rfl⟩, (g 0).periodic, smooth_top g⟩,
        bv.prod (bd_eq j (a.2 rfl))⟩)
  exact ⟨w, frost (m := 5) W.pos b (h.lower ¤) ¤, g⟩

/-! ## Uniform multipliers near the family -/

structure Trail (m : ℕ) (z : Tag) (u : ℋ Data) : Prop where
  camp : Camp m true k (W.gate u) u.1
  out : Gear.o k m (W.pour u - W.frame z) 1
  background : Gear.o k m (u.2 - W.bg z) 1

abbrev Line := Tag → Data

/-- Track the disk: wherever labels converge, data are valid for reduction,
with poured frame and background converging to the raw ones at the limit label. -/
def Tracks (m : ℕ) (y : ℋ Line) :=
  ∀ {z} {t : ℋ Tag}, Cv t z → W.Trail m z (y t)

variable {y : ℋ Line} {p : Tag → Coat} {L : Tag → LiftOp}

abbrev Tied (L : Tag → LiftOp) := Band false (H + 20) true k W.e L

/-- Given the high frequency prescription, complete to solver multipliers
on any disk tracking the raw one. Use `dense` for the low frequency challenge. -/
lemma band (hp : W.Highs p) (lo : 200 ≤ m) (hi : m ≤ n + 500)
    (h : W.Tracks m y) :
    ∃ L, W.Tied L ∧
      ∀ {z} {t : ℋ Tag}, Cv t z →
        Stage m true (ladder H) k (W.gate (y t)) (y t).1 (p t) (L t) := by
  have view {z} {t : ℋ Tag} (c : Cv t z) :
      Gear.Freeze 10 (W.pour (y t), (y t).2) (W.frame z, W.bg z) ∧
      Ev (Gear.Periodic k (W.pour (y t), (y t).2)) := by
    have g : Gear.o k m ((W.pour (y t), (y t).2) - (W.frame z, W.bg z)) 1 :=
      (h c).out.prod (h c).background
    have v := (W.pair z).lower (Nat.cast_le.mpr hi)
    exact ⟨frost (m := 10) W.pos g v ¤[lo],
      (g.reg (Ev.all v)).mono fun a => a.periodic⟩
  have sat : Sat fun _ : ℋ Tag => True := Sat.const _
  obtain ⟨L, b, e⟩ := choose_band (I := ladder H) (k := k) (e := W.e) (css := false) (v := true)
    sat id (fun t => W.gate (y t)) (fun t => (y t).1) p (show m ≤ H + 20 from ¤[hi, W.height])
    (fun z t _ c => by
      obtain ⟨a, v⟩ := view c
      exact ⟨⟨(h c).camp, hp.crest c (v.mono fun r => r.snd) (v.mono fun r => r.fst.fst.fst)
        a.snd.frost a.fst.fst.fst.frost (Ev.all (Or.inl rfl)), lo⟩, Ev.all le_rfl⟩)
    (fun z A D ε he => by
      obtain ⟨l, _, b, j⟩ := Lift.fixed A D he W.pos (H + 20) (W.dense z)
      refine ⟨l, load_cost b (Ev.all j.cost), by simp, fun t _ c => ?_⟩
      obtain ⟨a, v⟩ := view c
      exact j.cert _ _ (h c).camp.temporal v (a.lower (by decide)))
  exact ⟨L, b, fun c => e _ _ trivial c⟩

/-! ## Approximants -/

/-- Subspace with good regularity and support. -/
def smoothData : Submodule ℝ Data where
  carrier := {u | u.1.Allowed true W.e ∧ u.2.Symm ∧ ∀ s, Gear.Has k s u}
  zero_mem' := ⟨Cell.Allowed.zero, Met.Symm.zero, fun _ => Gear.has_zero⟩
  add_mem' u v := ⟨u.1.add v.1, u.2.1.add v.2.1, fun s => (u.2.2 s).add (v.2.2 s)⟩
  smul_mem' a _ u := ⟨u.1.smul a, u.2.1.smul a, fun s => (u.2.2 s).smul a⟩

/-- A sequence of approximate disks. Lipschitz on the cube, constants needn't be uniform. -/
structure Dawn (y : ℋ Line) : Prop where
  lip : Ev (Lipschitz k (fuel (n + 400)) y)
  good (t : ℋ Tag) : Ev (y t ∈ W.smoothData)
  close {z : Tag} {t : ℋ Tag} : Cv t z → Gear.o k (fuel (n + 400)) (y t - W.raw z) 1

lemma start : ∃ y, W.Dawn y := by
  have l : ((fuel (n + 400)) : ℝ) ≤ fuel (n + 500) := ¤{fuel}
  have r t := (W.reg t).lower l
  obtain ⟨δ, c, j⟩ := exists_pos_cv_zero
  have ex : Ev (∃ y : Line, Lipschitz k (fuel (n + 400)) y ∧
      ∀ t, y t ∈ W.smoothData ∧ Gear.Bd k (fuel (n + 400)) (y t - W.raw t) δ) := by
    evt [j]
    refine approximate _ _ fun z => ?_
    obtain ⟨v, a, g, b⟩ := cell (n := fuel (n + 400)) W.pos W.gap.1.le
      (W.gap.2.1.trans W.gap.2.2) (half_pos j) (W.valid z)
      ((W.reg z).fst.lower ¤{fuel})
    obtain ⟨w, h, m⟩ := Has.approx ⟨W.sym z, (r z).snd⟩ (half_pos j)
    refine ⟨(v, w), ⟨a, (h 0).1, fun _ => (g _).prod (h _).2⟩, (g _).prod (h _).2, ?_⟩
    have cost : Gear.Bd k _ ((v, w) - W.raw z) (δ / 2) := b.prod m
    have step := W.cont l z trivial
    rw [nhdsWithin_univ] at step
    refine (step.eventually (ge_mem_nhds (half_pos j))).mono fun t p => ?_
    have d := cost.sub (((r t).sub (r z)).bd.mono p)
    rwa [sub_sub_sub_cancel_right, add_halves] at d
  obtain ⟨y, h⟩ := Ev.exists_iff.mp ex
  refine ⟨y, h.mono And.left, fun t => h.mono fun u => (u.2 t).1, ?_⟩
  intro z t cv
  have a : Gear.O k (fuel (n + 400)) (y t - W.raw t) δ :=
    Gear.pace_big (h.mono fun u => (u.2 t).2)
  exact (a.tiny c).trans ((W.close cv).lower l)

lemma drift {a b : ℋ Anchor} {c : ℋ Cell} {d : ℋ ℝ}
    (h : Camp m true k a c)
    (e : Ev (a.e = b.e ∧ a.d = b.d))
    (g : Gear.o k (fuel m) (b.g - a.g) d) :
    Drift k m a b c d :=
  ⟨e, .inr ⟨g.uloc h.pos,
    (h.bound.snd.snd.snd.sub h.stress).global⟩⟩

variable {W}

/-- Approximate disks also track after pouring, and their reduced PDE error is small:
first change the anchor at fixed cell, then change the cell. -/
lemma Dawn.trail (h : W.Dawn y) (c : Cv t z) :
    W.Trail (n + 300) z (y t) ∧
    Gear.o k (n + 200 : ℕ) (T (W.gate (y t)).ref (y t).1) 1 := by
  let b : ℋ Anchor := W.gate (y t)
  have r := (W.camp z).lower (m := n + 400) ¤ ¤
  have g : Gear.o k (fuel (n + 400)) (b.g - (W.base z).g) 1 := (h.close c).snd
  have u := g.uloc r.pos
  have v := h.good t
  have d := drift (b := b) r (Ev.all ⟨rfl, rfl⟩) g
  have m := r.dock.stable (b := b) (Ev.all rfl) (Ev.all rfl) (v.mono fun a => a.2.1) u
  obtain ⟨s, f⟩ := d.change r (u.lower ¤{fuel}) m Gauge.Dom.refl
  have w := r.cost (Ev.all (W.rough.each z z.property).2.2.2.1) f
  have a : Ev ((y t).1.Allowed true b.e) := v.mono And.left
  have q := (h.close c).fst
  obtain ⟨camp, out⟩ := s.nearby (m := n + 300) ¤ ¤ a (q.lower ¤{fuel})
  exact ⟨⟨camp, out.trans (f.lower ¤), g.lower ¤{fuel}⟩,
    (s.ease ¤ ¤ a (q.lower ¤{fuel})).lhs (w.lower ¤)⟩

variable (W)

/-! ## Correct the error and gain high regularity -/

/-- Dawns with solver multipliers. -/
structure Day (y : ℋ Line) (p : Tag → Coat) (L : Tag → LiftOp) : Prop
    extends Dawn W y where
  highs : W.Highs p
  tied : W.Tied L
  stage {z : Tag} {t : ℋ Tag} : Cv t z →
    Stage (n + 300) true (ladder H) k (W.gate (y t)) (y t).1 (p t) (L t)

lemma day_exists : ∃ y p L, W.Day y p L := by
  obtain ⟨p, a⟩ := W.highs
  obtain ⟨y, h⟩ := W.start
  obtain ⟨L, b, f⟩ := W.band a (m := n + 300) ¤ ¤ (fun c => (h.trail c).1)
  exact ⟨y, p, L, h, a, b, f⟩

/-- The corrected data; their frames are `sol`. -/
def corrected (p : Tag → Coat) (L : Tag → LiftOp) (y : Line) (t : Tag) : Data :=
  (kick k (n + 200) H (W.gate (y t)) (y t).1 (p t) (L t), (y t).2)

abbrev sol (p : Tag → Coat) (L : Tag → LiftOp) (y : Line) (t : Tag) :=
  W.pour (W.corrected p L y t)

namespace Day
variable {W}

/-- Correction is a Shot, moreover resulting in exact solutions of high regularity. -/
lemma shot (h : W.Day y p L) (c : Cv t z) :
    Shot (n + 300) true (ladder H) k (n + 200) (W.gate (y t)) (y t).1 (y t).1 (p t) (L t)
      (W.corrected p L y t).1 ∧
    Ev (Entry H k true (W.gate (y t)) (W.corrected p L y t).1) := by
  have hi : n + 200 ≤ H := ¤[W.height]
  have r := h.stage c
  refine r.upgrade ⟨¤, ¤, ladder_mem hi⟩ hi (ladder_mem le_rfl)
    (h.toDawn.trail c).2 ?_ ((h.good t).mono fun b => (b.2.2 _).1) (h.tied.low c)
  evt [h.good t, r.dock.choose_spec] with b d
  exact Dock.exists W.pos W.gap.1 W.gap.2.1 W.gap.2.2 (b.2.2 _).2 d.temp d.pole

lemma tracks (h : W.Day y p L) : W.Tracks (n + 200) (W.corrected p L y) := by
  intro z t c
  have a := (h.toDawn.trail c).1
  have b := (h.shot c).1
  exact ⟨b.camp, b.close_fill.trans (a.out.lower ¤), a.background.lower ¤⟩

lemma close_out (h : W.Day y p L) (c : Cv t z) :
    Gear.o k n (W.sol p L y t - W.frame z) 1 :=
  (h.tracks c).out.lower ¤

lemma bounded (h : W.Day y p L) (c : Cv t z) : Gear.O k n (W.sol p L y t) 1 :=
  (h.tracks c).camp.filled.global.lower ¤

lemma change (h : W.Day y p L) {u : ℋ Tag} (c : Cv t z) (c' : Cv u z)
    {d : ℋ ℝ} (cd : Cv d 0) (l : ordinary.Dom (dist t u) d)
    (e : Gear.o k (fuel (n + 400)) (y u - y t) d) :
    Gear.o k n (W.sol p L y u - W.sol p L y t) d := by
  have r := (h.shot c).1
  have hi := W.height
  have a : Active (n + 300) (ladder H) (n + 100) :=
    ⟨¤, ¤, ladder_mem ¤[hi]⟩
  exact (r.change (h.shot c').1 a ¤ cd
    (h.tied.shift h.highs c c' e.nn l ¤[hi])
    (drift (r.toCamp.lower ¤ ¤) (Ev.all ⟨rfl, rfl⟩)
      (e.snd.lower ¤{fuel})) (e.fst.lower ¤{fuel})).lower ¤

/-- Solution frames vary Lipschitzly. -/
lemma lip_out (h : W.Day y p L) : Ev (Lipschitz k n (W.sol p L y)) := by
  obtain ⟨K, kb⟩ := Ev.exists_iff.mp h.lip
  refine Ev.exists_iff.mpr ⟨Cur.n * (1 + K), ?_⟩
  refine Ev.forall_iff.mpr fun u => Ev.forall_iff.mpr fun t => ?_
  obtain ⟨z, c⟩ := exists_cv t
  obtain ⟨z', c'⟩ := exists_cv u
  have a : Ev (Gear.Has k (fuel (n + 400)) (y u - y t)) := by
    evt [h.good u, h.good t] with a b
    exact (a.2.2 _).sub (b.2.2 _)
  have l := lip_of_small huge_index (i := u) (j := t) a ((h.bounded c').sub (h.bounded c))
    (fun d => by
      have ez : z' = z := dist_eq_zero.mp (tendsto_nhds_unique (c'.dist c) d)
      subst z'
      exact ⟨(h.close_out c').trans' (h.close_out c), fun _ => h.change c c'⟩)
  evt [l, kb]
  rw [mul_assoc, add_mul, one_mul]
  exact l.trans (mul_le_mul_of_nonneg_left (add_le_add_right (kb u t) _) (Nat.cast_nonneg _))

end Day

def Done (u : Data) :=
  Entry H k true (W.gate u) u.1 ∧ T (W.gate u).ref u.1 = 0 ∧
  ∀ f : Met, Has k n f → D u.1.g f = 0 →
    ∃ w : Frame, w.Allowed true W.e ∧ Gear.Has k n w ∧ (W.pour u).derr w = (f, 0)

/-- Use the multiplier solver again, this time *at* the corrected background. -/
lemma finish (pos : 0 < ε) :
    ∃ y : Line, Lipschitz k n (fun t => W.pour (y t)) ∧
      ∀ t, W.Done (y t) ∧ Gear.norm k n ((W.pour (y t)).g - (W.x t).g) ≤ ε := by
  obtain ⟨y, p, L, h⟩ := W.day_exists
  obtain ⟨_, _, r⟩ := W.band h.highs ¤ ¤ h.tracks
  refine Ev.const_iff.mp (Ev.exists_iff.mpr ⟨W.corrected p L y, h.lip_out.and
    (Ev.forall_iff.mpr fun t => ?_)⟩)
  obtain ⟨z, c⟩ := exists_cv t
  have e : Gear.o k n ((W.sol p L y t).g - (W.x t).g) 1 :=
    (h.close_out c).fst.fst.trans' ((W.close c).fst.fst.lower ¤{fuel})
  refine Ev.and ?_ (e.norm_cv.eventually (ge_mem_nhds pos))
  obtain ⟨b, g⟩ := h.shot c
  have a : Active (n + 200) (ladder H) n :=
    ⟨¤[W.hn], ¤, ladder_mem ¤[W.height]⟩
  obtain ⟨_, _, R, j, _⟩ := (r c).pass a
  evt [g, b.solves, j] with g s j
  exact ⟨g, s, fun f hf d => ⟨_, (j f hf).allowed,
    ((j f hf).bound _ le_rfl a.key).1.has, (j f hf).conserved s d⟩⟩

lemma disk (pos : 0 < ε) :
    ∃ v, SmoothDisk n H k W.e W.d v ∧
      ∀ t ∈ cube, Gear.norm k n ((v t).g - (W.cells t).g) ≤ ε := by
  classical
  obtain ⟨y, ⟨C, b⟩, r⟩ := W.finish pos
  let v (t : X 4) := if h : t ∈ cube then W.pour (y ⟨t, h⟩) else 0
  have e (t) (h : t ∈ cube) : v t = W.pour (y ⟨t, h⟩) := dite_eq_left h
  refine ⟨v, ⟨⟨C, fun t h u g => ?_⟩, fun t h => ?_⟩, fun t h => ?_⟩
  · rw [e t h, e u g, ← dist_eq_norm]
    exact b ⟨t, h⟩ ⟨u, g⟩
  · rw [e t h]
    obtain ⟨a, q, w⟩ := (r ⟨t, h⟩).1
    exact ⟨a.filled_has, a.base.choose_spec.temp, a.filled_allowed, a.T_zero.mp q,
      ⟨_, a.dock, a.safe⟩, fun f s u => w f ⟨s, u⟩⟩
  · rw [e t h]
    exact (r ⟨t, h⟩).2

end Disk
end Vacuum

end

-- end internal

/-- From a rough disk with damping through level H, get a smoother disk,
arbitrarily near at fixed order (metrics). -/
public theorem smooth
    {n H k : ℕ} {e d : ℝ} {x : X 4 → Cell} {bg : X 4 → Met}
    (hn : 10000 ≤ n) (hH : n + 500 ≤ H) (h : Rough (n + 500) k e d x bg)
    (hd : ∀ t ∈ cube, Damps H (x t).g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y, SmoothDisk n H k e d y ∧
      ∀ t ∈ cube, Gear.norm k n ((y t).g - (x t).g) ≤ ε := /-impl-/
  Vacuum.Disk.disk (n := n) (k := k) (H := H) ⟨e, d, x, bg, hn, hH, h, hd⟩ hε

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
