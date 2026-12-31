module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Furnace.Grid
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Furnace.Patch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Panel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Moves
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Regular

/-!
# Solver framework and partitions of unity

## Answers in ball currency

The goal postcondition with additive budget `b` is `Melt`, using
the pointwise derivative formulation `Trail`. We induct on the input
Ball, with a common wall shutter on the source to allow cancellations
outside the wall. This reduces `ThermalLaw` to `EdgeCase` and `CoreCase`.
The latter is set up to use the flat equation in place of the wall
equation: see `Liner` and `Task.ship`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Furnace

open Filter Set _root_.MeasureTheory
open scoped ContDiff Topology FastNormed FastVector FastPacket

section

abbrev Log := ℝ → R3 → R3

variable {p : CostBounds} {c : Camera p} {f : Staff} {k : ℕ} {s s' : Slot} {a : ℝ}

structure Task (f : Staff) (c : Camera p) (k : ℕ) (s s' : Slot) (a : ℝ) : Prop
    extends Staff.Primed f c where
  low : k ≤ 348
  lo : s.Ok
  hi : s'.Ok
  le : s ≤ s'
  gap : s.loss + (p.S ^ (1.128 : ℝ))⁻¹ ≤ s'.loss
  start : a ∈ f.period

def Melt (_h : Task f c k s s' a) (g : Log) (b : ℝ) : Prop :=
  ∃ u e, Ball c (k + 2) s' u (p.a 897 * b) ∧ Ball c k s' e (b / p.a 897) ∧
    c.wall.In s'.loss u ∧ c.wall.In s'.loss e ∧
    ∀ x, Trail a f.b (fun t => u t x) (fun t => f.chill p u t x + g t x + e t x)

variable {g g' : Log} {b b' : ℝ}

lemma Task.span (h : Task f c k s s' a) : Span a f.b :=
  ⟨h.start.2, by linarith [h.woven.start, h.woven.stop, h.start.1]⟩

lemma Task.ord (h : Task f c k s s' a) : k ≤ 400 :=
  h.low.trans (by decide)

lemma Task.radius (h : Task f c k s s' a) : 1 ≤ c.wall.D := h.ok.radius.1
lemma Task.rad (h : Task f c k s s' a) : 0 < c.wall.D := lt_of_lt_of_le zero_lt_one h.radius

namespace Melt

variable {h : Task f c k s s' a}

lemma congr (hg : Melt h g b) (he : ∀ t x, g' t x = g t x) : Melt h g' b :=
  (show g' = g from funext fun t => funext (he t)).symm ▸ hg

lemma weaken [p.Ready] (hg : Melt h g b) (hb : b ≤ b') : Melt h g b' := by
  obtain ⟨u, e, hu, he, hue⟩ := hg
  exact ⟨u, e, hu.weaken (mul_le_mul_of_nonneg_left hb (by spend [])),
    he.weaken (by gcongr; spend []), hue⟩

lemma add (hg : Melt h g b) (hg' : Melt h g' b') : Melt h (g + g') (b + b') := by
  obtain ⟨u, e, hu, he, wu, we, ht⟩ := hg
  obtain ⟨v, r, hv, hr, wv, wr, ht'⟩ := hg'
  rw [Melt, mul_add, add_div]
  refine ⟨_, _, hu.add' hv, he.add' hr, wu.add wv, we.add wr, fun x =>
    ((ht x).add (ht' x)).cong fun t => ?_⟩
  rw [h.chill_add (hu.good h.ok) (hv.good h.ok)]
  simp only [Pi.add_apply]; abel

lemma toss (hg : Ball c k s' g (b / p.a 897)) (wg : c.wall.In s'.loss g)
    (hb : 0 ≤ p.a 897 * b) : Melt h g b := by
  have z : f.chill p 0 = 0 := h.chill_zero
  exact ⟨0, -g, .zero' hb, hg.neg, .zero, wg.neg, fun _ => Trail.zero.cong fun t => by simp [z]⟩

lemma zero : Melt h 0 0 := toss (by rw [zero_div]; exact .zero) .zero (by simp)

lemma sum {ι : Type*} {I : Finset ι} {g : ι → Log}
    (hg : ∀ i ∈ I, Melt h (g i) b) :
    Melt h (fun t x => ∑ i ∈ I, g i t x) (I.card * b) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, CharP.cast_eq_zero, zero_mul]
    exact zero
  | @insert i I hn ih =>
    simp only [Finset.sum_insert hn, Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    rw [add_comm _ (1 : ℝ), add_mul, one_mul]
    simp only [Finset.forall_mem_insert] at hg
    exact hg.1.add (ih hg.2)

end Melt

def port (c : Camera p) (v : Gas) : Log := fun t => c.push (slice (v t) 0)

def mid (p : CostBounds) (s : Slot) := Wall.rim s.loss + (p.a 870)⁻¹

def EdgeCase (h : Task f c k s s' a) :=
  ∀ {g : Log} {b}, Strong p k g (p.a 872 * b) → c.wall.Kept (mid p s) g →
    (∀ t x, x ∈ s.core c → g t (c.e x) = 0) →
    Melt h g b

structure Bin (c : Camera p) (k : ℕ) (s : Slot) (v : Gas) (d b : ℝ) : Prop where
  low : 0 ≤ d
  high : d ≤ p.S ^ 3
  packet : Packet c k (c.w s.tier) p.M v (s.discount d * b) (p.infl d * b)
  within : Within (c.C 200) v
  zoned (t) : Zoned (v t) (s.wide c)

def CoreCase (h : Task f c k s s' a) :=
  ∀ {v d b}, Bin c k s v d b → Melt h (port c v) b

namespace Task
variable (h : Task f c k s s' a)
include h

lemma rim : 1.68 ≤ Wall.rim s.loss :=
  (by norm_num [Wall.rim] : (1.68 : ℝ) ≤ Wall.rim 0).trans (Wall.rim_mono h.lo.1)

lemma port_in {v : Gas} {i} (hi : i ≤ 1000) (hv : Within (c.C i) v) :
    c.wall.In s.loss (port c v) := by
  intro t x hx
  apply h.ok.push_vanish ((hv t).support _)
  rintro ⟨y, hy, rfl⟩
  exact hx.not_ge ((h.ok.inside (h.ok.C.mono hi hy)).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.rim]) h.rad.le))

def trim (c : Camera p) (s : Slot) := c.wall.shutter (Wall.rim s.loss) (mid p s)

variable [p.Ready]

lemma diff : (p.S ^ (1.129 : ℝ))⁻¹ ≤ s'.loss - s.loss :=
  (show _ ≤ (p.S ^ (1.128 : ℝ))⁻¹ by spend []).trans (by linarith [h.gap])

lemma room : (p.a 870)⁻¹ ≤ Wall.rim s'.loss - mid p s := by
  have hh : 200 * (p.a 870)⁻¹ ≤ s'.loss - s.loss := by spend [h.diff]
  unfold mid Wall.rim
  linarith

omit h in
lemma mid_gt : Wall.rim s.loss < mid p s := lt_add_of_pos_right _ (by spend [])

lemma restore (wg : c.wall.In s.loss g) : trim c s • g = g :=
  wg.shutter h.rad mid_gt

lemma trim_kept (g : Log) : c.wall.Kept (mid p s) (trim c s • g) :=
  (Wall.shutter_kept h.rad (le_trans (by norm_num) h.rim)
    mid_gt).smul g

lemma trim_strong : Strong p k (trim c s) (p.a 871) :=
  ⟨c.wall.shutter_good _ _, fun t =>
    ((Wall.shutter_holder h.radius ((by norm_num : (0 : ℝ) ≤ _).trans h.rim) mid_gt
      (h.ord.trans (by decide)) t).shrink (by norm_num)
      (by unfold mid; rw [add_sub_cancel_left]; spend [])).weaken (by spend [])⟩

lemma answers (ext : EdgeCase h) (core : CoreCase h)
    (wg : c.wall.In s.loss g) (hg : Ball c k s g b) : Melt h g b := by
  rw [← h.restore wg]
  clear wg
  induction hg using Ball.casesSmall (E := R3) h.ok h.lo h.ord with
  | @bad g b hg =>
    have hb : 0 ≤ b := (Ball.bad (c := c) hg).nonneg
    have w : c.wall.In s'.loss _ := (h.trim_kept g).weaken h.rad (sub_nonneg.mp (by spend [h.room]))
    refine Melt.toss (.bad ?_) w (by spend [hb])
    exact (h.trim_strong.smul hg).weaken (by spend [hb, Slot.eps_jump h.diff])
  | @ext g _ hg hv =>
    refine ext ((h.trim_strong.smul hg).weaken (by spend [hg.nonneg])) (h.trim_kept _) ?_
    intro t x hx
    change trim c s t (c.e x) • g t (c.e x) = 0
    rw [(hv x hx).self_of_nhds t, smul_zero]
  | @core v b d hd hd' hg hl hz =>
    change Melt h (trim c s • port c v) b
    rw [h.restore (h.port_in (by norm_num : (200 : ℝ) ≤ _) hl)]
    exact core (d := d) ⟨hd, hd', hg, hl, hz⟩
  | add _ _ ih ih' =>
    exact (ih.add ih').congr (fun t x => smul_add (trim c s t x) _ _)

end Task

lemma thermal_of_cases [p.Ready]
    (cases : ∀ {f} {c : Camera p} {k s s' a} (h : Task f c k s s' a), EdgeCase h ∧ CoreCase h) :
    ThermalLaw p := by
  refine ⟨fun {f c} h {k s s' a g b} hk hs hs' le gap ha wg hg => ?_⟩
  have q : Task f c k s s' a := ⟨h, hk, hs, hs', le, gap, ha⟩
  obtain ⟨ext, core⟩ := cases q
  obtain ⟨u, e, hu, he, wu, we, ht⟩ := q.answers ext core wg hg
  refine ⟨u, e, hu, he, wu, we, funext fun t => ?_⟩
  have rhs := ((q.chill_good (hu.good h.ok)).add (hg.good h.ok)).add (he.good h.ok)
  have hz : u a = 0 := funext fun x => (ht x).start
  rw [rhs.prim_eq_sub q.span.le (fun x => (ht x).dt) (fun t => funext fun x => (ht x).hold t),
    hz, sub_zero]

/-! ## Transport of flat trails -/

lemma adv_change {e : R3 → R3} (he : Differentiable ℝ e)
    {x} {u u' v v' : R3 → R3}
    (hv : ∀ᶠ y in 𝓝 x, fderiv ℝ e y (v' y) = v (e y))
    (hu : u ∘ e =ᶠ[𝓝 x] u') (hd : Differentiable ℝ u) :
    advect v u ∘ e =ᶠ[𝓝 x] advect v' u' := by
  filter_upwards [hv, hu.eventuallyEq_nhds] with y hy he'
  rw [Function.comp_apply, advect_eq_fderiv, advect_eq_fderiv,
    ← he'.fderiv_eq, fderiv_comp _ (hd _) (he _), ContinuousLinearMap.comp_apply, hy]

lemma lap_change {e : R3 → R3} (he : Differentiable ℝ e)
    {x} {u u' : R3 → R3} {W W' : R3 → Mat 3 3}
    (hv : ∀ᶠ y in 𝓝 x, fderiv ℝ e y * W' y = W (e y))
    (hu : u ∘ e =ᶠ[𝓝 x] u') (hd : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ W) :
    frameLap W u (e x) = frameLap W' u' x := by
  unfold frameLap
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy : ∀ᶠ y in 𝓝 x, fderiv ℝ e y (W' y (unitVec i)) = W (e y) (unitVec i) :=
    hv.mono fun y hy => DFunLike.congr_fun hy _
  exact (adv_change he hy (adv_change he hy hu (hd.differentiable (by simp)))
    ((contDiff_advect (hw.clm_apply contDiff_const) hd
      (by simp)).differentiable (by simp))).self_of_nhds

lemma Within.mono {Y : Type} [Zero Y] {K L} {v : ℝ → World → Y}
    (h : Within K v) (hl : K ⊆ L) : Within L v := fun t x hx => h t x (mt (@hl x) hx)

/-- Flat extension of the muted inverse frame, valid through `K`. -/
structure Liner (f : Staff) (c : Camera p) (W : Sheet) (K : Set R3) : Prop where
  closed : IsClosed K
  small : K ⊆ c.C 500
  valid (t) {x} (hx : x ∈ K) :
    ∀ᶠ y in 𝓝 x, W t (y, 0) = (f.o.F t (y, 0)).inverse

namespace Task
variable (h : Task f c k s s' a)
include h

lemma muteInv_change (t) {x} (hx : x ∈ c.C 1000) :
    fderiv ℝ c.e x * (f.o.F t (x, 0)).inverse = f.muteInv t (c.e x) := by
  have eq : f.o.F t (x, 0) = f.o.F₀ t (c.e x) * fderiv ℝ c.e x :=
    h.woven.muted.F_eq h.ok.toChartOk t 0 hx
  symm
  have hdet : (f.o.F₀ t (c.e x)).det ≠ 0 := ((h.woven.muted.moves 0).det_pos t (c.e x)).ne'
  unfold Staff.muteInv
  refine left_inv_eq_right_inv (mat_inverse_mul hdet) ?_
  rw [← mul_assoc, ← eq, mat_mul_inverse (h.woven.muted.det_ne _ _ hx)]

variable [p.Ready] {K : Set R3} {W : Sheet} {u v e : Gas}

lemma ship (l : Liner f c W K) (wu : Within K u) (we : Within K e) (wv : Within K v)
    (hu : Ball c (k + 2) s' (port c u) (p.a 897 * b))
    (he : Ball c k s' (port c e) (b / p.a 897))
    (ht : ∀ z, Trail a f.b (fun t => u t z) (fun t => lap p W u t z + v t z + e t z)) :
    Melt h (port c v) b := by
  have w {g} (wg : Within K g) : c.wall.In s'.loss (port c g) :=
    (h.port_in (by norm_num) (wg.mono l.small)).relax h.rad h.le.2
  refine ⟨_, _, hu, he, w wu, w we, fun y => ?_⟩
  by_cases hy : y ∈ c.e '' K
  · obtain ⟨x, hx, rfl⟩ := hy
    have hz : c.C 1000 ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp
      (h.ok.C.inner (by constructor <;> norm_num) (by norm_num) (l.small hx))
    have lift (g) (t) : port c g t (c.e x) = g t (x, 0) :=
      h.ok.push_e _ (mem_of_mem_nhds hz)
    simp_rw [lift]
    refine (ht (x, 0)).cong fun t => ?_
    have change : f.chill p (port c u) t (c.e x) = lap p W u t (x, 0) := by
      refine congrArg (p.ν • ·) (lap_change (h.ok.e.differentiable (by simp)) ?_ ?_
        ((hu.good h.ok).smooth t) (h.mute_good.smooth t))
      · filter_upwards [hz, l.valid t hx] with y hy he'
        simp only [slice, he']
        exact h.muteInv_change t hy
      · filter_upwards [hz] with y hy using h.ok.push_e _ hy
    rw [change]
  · have hc := h.ok.compact.of_isClosed_subset l.closed
      (l.small.trans (h.ok.C.mono (by norm_num)))
    have vanish {g} (wg : Within K g) (t) : port c g t =ᶠ[𝓝 y] 0 := by
      filter_upwards [(hc.image h.ok.e.continuous).isClosed.isOpen_compl.mem_nhds hy]
        with x hx using h.ok.push_vanish ((wg t).support _) hx
    have eq {g} (wg : Within K g) (t) : port c g t y = 0 := (vanish wg t).self_of_nhds
    simp only [eq wu, eq wv, eq we, Staff.chill, Pi.smul_apply, lap_gone (vanish wu _),
      smul_zero, add_zero]
    exact Trail.zero

end Task

end

/-!
## Finite window grids

One-dimensional partitions are made by differencing a fixed Gevrey-2
transition profile. For a periodic coordinate, instead difference a
staircase with steps at each period. The high-order QC estimates
come from applying generator strings to affine pullbacks; the affine
coordinate can be quite steep in spatial directions, but the slope
along every generator must be tiny.

* `Cover` bundles a finite partition through an area of interest,
  with larger mask equal to one through each contribution.
* `Cover.periodic`, `Cover.space`: elementary covers in one direction;
  `Cover.all`: take their product.
-/

namespace Grid

abbrev Rule := World →L[ℝ] ℝ

variable {p : CostBounds} {R : Rack p} {L : Rule} {g : ℝ → ℝ}

structure Fits (R : Rack p) (L : Rule) : Prop where
  space (x) : |L (x, 0)| ≤ p.a 892.1 * ‖x‖
  gen i : |L (R.gen i)| ≤ (p.a 700.0002)⁻¹
  quiet t z : L (probeShift t z) = L z
  blank : R.flat → ∀ x b c, L (x, b) = L (x, c)

section
variable [p.Ready]

lemma Profile.sliceJet (h : Profile g) (hf : Fits R L) (a) (l : List Gen) (hl : l.length ≤ p.T)
    (β) :
    JetBoundOn 362 1 (p.a 892.2)⁻¹
      (slice (gdirs R.gen l (fun z => g (a + L z))) β) univ 72 := by
  let G := L ∘ R.gen
  have j : JetBoundOn (362 + p.T) 1 (p.a 700.0001)⁻¹ g univ 72 :=
    ((h.jet _).lower 1).shrink (by push_cast; spend [])
  have hg i : ((362 + p.T : ℕ) : ℝ) * ‖G i‖ ≤ (p.a 700.0001)⁻¹ := by
    have hh : ‖G i‖ ≤ (p.a 700.0002)⁻¹ := hf.gen i
    push_cast; spend [hh, norm_nonneg (G i)]
  have k : JetBoundOn 362 1 (p.a 700.0001)⁻¹ (gdirs G l g) univ 72 :=
    fun x _ => jet_strings (j x trivial) (by spend []) G hg l (by omega)
  let M := L.comp (ContinuousLinearMap.inl ℝ R3 Ang)
  have mn : ‖M‖ ≤ p.a 892.1 := M.opNorm_le_bound (by spend []) hf.space
  rw [gdirs_affine _ G _ _ _ (fun _ => rfl) h.smooth]
  have eq : slice (fun z => gdirs G l g (a + L z)) β =
      fun x => gdirs G l g ((a + L (0, β)) + M x) := by
    funext x
    change gdirs G l g (a + L (x, β)) = gdirs G l g (_ + L (x, 0))
    rw [add_assoc, ← map_add]; simp
  rw [eq]
  exact k.pull _ (by spend [mn, norm_nonneg M]) (mapsTo_univ ..)

lemma Profile.mask (h : Profile g) (hf : Fits R L) (a)
    (cy : Cyclic (fun z => g (a + L z))) :
    Mask R 360 (fun _ z => g (a + L z)) (p.a 892.3) := by
  let r := fun z => g (a + L z)
  have hs : ContDiff ℝ ∞ r := h.smooth.comp (contDiff_const.add L.contDiff)
  have hr : p.V⁻¹ ≤ (p.a 892.2)⁻¹ := by spend []
  have hp : 0 < p.V⁻¹ := by spend []
  have ha : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hq : QC p (360 + 1) p.T R.gen r univ univ (p.a 892.3) := by
    refine ⟨by spend [], hs, fun l hl β _ => ?_⟩
    have hn : (1 : ℝ) ≤ l.length.factorial := by exact_mod_cast Nat.factorial_pos _
    exact (((h.sliceJet hf a l hl β).shrink hr).holder convex_univ ha hp).weaken
      (by push_cast; spend [hn])
  refine ⟨⟨.of_contDiff hs, fun _ => cy, fun h _ x b c => by rw [hf.blank h x b c],
    fun _ => (wave_zero_iff _).mpr fun _ _ => by rw [hf.quiet],
    fun _ _ => hq.eOn trivial, fun _ => hq⟩, fun i _ β => ?_⟩
  have k : JetBoundOn (360 + 1) 1 (p.a 892.2)⁻¹ (partialDeriv i (slice r β)) univ
      ((((360 + 1 : ℕ) : ℝ) + 1) * p.a 892.2 * 72) := by
    intro x _
    exact ((h.sliceJet hf a [] (by simp) β x trivial).dir (hp.trans_le hr) (unitVec i)).weaken
      (by simp [div_eq_mul_inv])
  exact ((k.shrink hr).holder convex_univ ha hp).weaken (by push_cast; spend [])

end

abbrev Screen := World → ℝ
abbrev Close := World → World → Prop

/-- A PU contribution and a slightly larger mask around it. -/
structure Tile (R : Rack p) (r : Close) (D : ℝ) (u v : Screen) : Prop where
  mask : Mask R 360 (fun _ => u) D
  outer : Mask R 360 (fun _ => v) D
  le (z) : |v z| ≤ 1
  over {z} (hz : u z ≠ 0) : v z = 1
  close {z w} (hz : v z ≠ 0) (hw : v w ≠ 0) : r z w

/-- A finite smooth partition of unity through `S`. -/
def Cover (R : Rack p) (S : Set World) (r : Close) (D : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (u v : ι → Screen),
    (Fintype.card ι : ℝ) ≤ D ∧ (∀ i, Tile R r D (u i) (v i)) ∧
    ∀ z ∈ S, ∑ i, u i z = 1

variable {S : Set World} {r s : Close} {D E : ℝ}

namespace Cover

lemma mono (h : Cover R S r D) (hle : D ≤ E) (hrs : ∀ z w, r z w → s z w) :
    Cover R S s E := by
  obtain ⟨ι, inst, u, v, hc, ht, hu⟩ := h
  exact ⟨ι, inst, u, v, hc.trans hle, fun i => ⟨(ht i).mask.weaken hle,
    (ht i).outer.weaken hle, (ht i).le, (ht i).over, fun a b => hrs _ _ ((ht i).close a b)⟩, hu⟩

lemma one : Cover R S (fun _ _ => True) 1 := by
  have h : Mask R 360 (fun _ _ => 1) 1 :=
    .time (r := fun _ => 1) (fun _ _ => continuousWithinAt_const) (by simp)
  exact ⟨Unit, inferInstance, fun _ _ => 1, fun _ _ => 1, by simp,
    fun _ => ⟨h, h, by simp, fun _ => rfl, fun _ _ => trivial⟩, by simp⟩

lemma and (h : Cover R S r D) (k : Cover R S s E) :
    Cover R S (fun z w => r z w ∧ s z w) (((p.T : ℝ) + 2) * (2 * (D * E))) := by
  obtain ⟨ι, inst, u, v, hc, ht, hu⟩ := h
  obtain ⟨κ, inst', u', v', kc, kt, ku⟩ := k
  refine ⟨ι × κ, inferInstance, fun ⟨i, j⟩ z => u i z * u' j z,
    fun ⟨i, j⟩ z => v i z * v' j z, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    spend [hc, kc, Nat.cast_nonneg (α := ℝ)
      (Fintype.card ι), Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
  · rintro ⟨i, j⟩
    refine ⟨(ht i).mask.mul (kt j).mask, (ht i).outer.mul (kt j).outer, fun z => ?_, ?_, ?_⟩
    · rw [abs_mul]
      exact ProductBound.le_one ((ht i).le _) (abs_nonneg _) ((kt j).le _)
    · simp +contextual [ (ht i).over, (kt j).over ]
    · simp +contextual [ (ht i).close, (kt j).close ]
  · intro z hz
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, ku z hz, hu z hz]

variable [p.Ready]

lemma all {ι : Type} [Fintype ι] (hι : Fintype.card ι ≤ 30) {r : ι → Close}
    (h : ∀ i, Cover R S (r i) (p.a 892.5)) :
    Cover R S (fun z w => ∀ i, r i z w) (p.a 893) := by
  classical
  have k (s : Finset ι) : Cover R S (fun z w => ∀ i ∈ s, r i z w) (p.a 892.6 ^ s.card) := by
    induction s using Finset.induction_on with
    | empty => simpa using (one (R := R) (S := S))
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      refine ((h i).and ih).mono ?_ (by simp)
      spend [pow_nonneg (show 0 ≤ p.a 892.6 by spend []) s.card]
  refine (k Finset.univ).mono ?_ (by simp)
  exact (pow_le_pow_right₀ (by spend []) (show _ ≤ 30 from hι)).trans (by spend [])

private lemma turn_cyclic {g : ℝ → ℝ} {n : ℝ} (hg : Function.Periodic g n)
    (hl : ∀ x b c, (∀ i, ∃ k : ℤ, b i = c i + (k : ℝ)) →
      ∃ k : ℤ, L (x, b) = L (x, c) + k * n)
    (a : ℝ) :
    Cyclic (fun z => g (a + L z)) := by
  intro x b c hc
  obtain ⟨k, hk⟩ := hl x b c hc
  dsimp
  rw [hk, ← add_assoc, ← zsmul_eq_mul]
  exact hg.zsmul k _

lemma periodic (hf : Fits R L) {n : ℕ} (hn : (20 : ℝ) ≤ n) (hc : (n : ℝ) ≤ p.a 892.3)
    (hl : ∀ x b c, (∀ i, ∃ k : ℤ, b i = c i + (k : ℝ)) →
      ∃ k : ℤ, L (x, b) = L (x, c) + k * (n : ℝ)) :
    Cover R S (fun z w => ∃ k : ℤ, |L w - L z + k * (n : ℝ)| ≤ 4) (p.a 892.3) := by
  refine ⟨Fin n, inferInstance, fun i z => Ring.turn n (i.val + L z),
    fun i z => Ring.outer n (i.val + L z), by simpa, fun i => ?_, fun z _ => Ring.sum n hn _⟩
  refine ⟨(Ring.ok hn).mask hf _ (turn_cyclic (Ring.per hn) hl _),
    (Ring.outer_ok hn).mask hf _ (turn_cyclic (Ring.outer_per hn) hl _),
    fun z => (Ring.outer_ok hn).le _, fun h => Ring.over hn h, fun {z w} hz hw => ?_⟩
  obtain ⟨j, hj⟩ := Ring.small hn hz
  obtain ⟨k, hk⟩ := Ring.small hn hw
  refine ⟨j - k, ?_⟩
  push_cast; rw [abs_le] at *
  constructor <;> linarith [hj.1, hj.2, hk.1, hk.2]

end Cover

variable [p.Ready] {j : Fin 3} {M : ℝ}

lemma space_mask (h : Profile g) (hm : |M| ≤ p.a 892)
    (hg : ∀ i, |M * (R.gen i).1 j| ≤ (p.a 700.0002)⁻¹) (y) :
    Mask R 360 (fun _ z => g (M * (z.1 j - y))) (p.a 892.3) := by
  let L : Rule := M • (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ..)
  have f : Fits R L := by
    refine ⟨fun x => ?_, hg, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    change |M * x j| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hm.trans (by spend [])) (PiLp.norm_apply_le x j) (abs_nonneg _) (by spend [])
  have eq : (fun z => g (M * (z.1 j - y))) = (fun z => g (-(M * y) + L z)) := by
    funext z
    change _ = g (_ + M * z.1 j)
    rw [mul_sub, sub_eq_add_neg, add_comm]
  rw [eq]
  exact h.mask f _ (fun _ _ _ _ => rfl)

lemma centers (hm : M ∈ Ioc 0 (p.a 892)) (x₀ : ℝ) :
    ∃ (n : ℕ) (y : Fin n → ℝ), (n : ℝ) ≤ p.a 892.3 ∧
      ∀ x : ℝ, |x - x₀| ≤ p.a 885 → ∑ i, cell (M * (x - y i)) = 1 := by
  obtain ⟨n, y, hn, h⟩ := centersOn hm.1 x₀ (p.a 885) (by spend [])
  exact ⟨_, y, by spend [hn, hm.1, hm.2], h⟩

lemma Cover.space (hm : M ∈ Ioc 0 (p.a 892))
    (hg : ∀ i, |M * (R.gen i).1 j| ≤ (p.a 700.0002)⁻¹)
    (x₀ : ℝ) (hS : ∀ z ∈ S, |z.1 j - x₀| ≤ p.a 885) :
    Cover R S (fun z w => |w.1 j - z.1 j| ≤ 4 / M) (p.a 892.3) := by
  obtain ⟨n, y, hn, h⟩ := centers hm x₀
  have m : |M| ≤ p.a 892 := by rw [abs_of_pos hm.1]; exact hm.2
  refine ⟨Fin n, inferInstance, fun i z => cell (M * (z.1 j - y i)),
    fun i z => bezel (M * (z.1 j - y i)), by simpa, fun i => ?_, fun z hz => h _ (hS z hz)⟩
  refine ⟨space_mask cell_ok m hg _, space_mask bezel_ok m hg _, fun _ => bezel_ok.le _,
    fun hz => bezel_one (cell_small hz), fun {z w} hz hw => ?_⟩
  obtain ⟨a, b⟩ := abs_le.mp (bezel_small hz)
  obtain ⟨c, d⟩ := abs_le.mp (bezel_small hw)
  rw [le_div_iff₀ hm.1, mul_comm, ← abs_of_pos hm.1, ← abs_mul, abs_le]
  constructor <;> linarith

end Grid

lemma Mask.order {p : CostBounds} {R : Rack p} {k l : ℕ} {r : ScaleField} {C : ℝ}
    (h : Mask R k r C) (hl : l ≤ k) : Mask R l r C :=
  ⟨h.bare.order (by omega), fun i t β => (h.mild i t β).order hl⟩

end PressureFeedback.ChamberPackets.Furnace

end

end OAI.MathematicalPhysics.NavierStokes
