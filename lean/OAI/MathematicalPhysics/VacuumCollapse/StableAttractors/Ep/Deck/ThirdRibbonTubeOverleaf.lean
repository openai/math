module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeStakes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubePassport

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

/-!
# Overleaf: the inverse maps of a build

Turning the global chart of Sheet into a whole-book inverse and the
estimates of Patch.
* Parameter stability via compactness and local invertibility.
* Quantitative local inverse cost at all scales. The anisotropic
  inverse estimate just uses the determinant and matched volume costs.
* `Etch` (riding on a loopless rail) supplies Drawn, Stakes and
  conormal bounds. Alignment of the chart follows from geodesic
  variation at the already constructed moving axes.

Uses the plotted inverse lemmas of `Passport`. We use “deep”
for the comoving version; actually valid not only far in the tail but
through the entire early arc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate
open scoped Dominance EvRW Price

open Ribbon Set Filter Function Topology

variable {n : ℕ}

/-! ## Inverse on germs

First the master version. Applies all along the drawing, even when
the master chart is very expensive, as it's not quantitative. Then
deep version obtained by factoring through refolding. -/

lemma box_compact (s : Ribbon.Span) (hi : ℝ) : IsCompact (Rig.box s hi) := by
  let R := Metric.closedBall (0 : ℝ) (10 * s.r) ×ˢ
    Metric.closedBall (0 : X 2) (2 * s.width) ×ˢ Icc (s.lo - s.width) (hi + s.width)
  let f := fun z : ℝ × X 2 × ℝ => ixt z.1 z.2.1 z.2.2
  have hc : Continuous f := (ixtCLM ℝ).continuous
  have hr : IsCompact R := (isCompact_closedBall ..).prod
    ((isCompact_closedBall ..).prod isCompact_Icc)
  suffices Rig.box s hi = f '' R from this.symm ▸ hr.image hc
  simp only [R, Metric.closedBall, dist_zero_right, Real.norm_eq_abs]
  apply le_antisymm
  · rintro x ⟨hx, hxx, ht⟩
    exact ⟨(x 0, xx x, x 3), ⟨hx, hxx, ht⟩, ixt_xx _⟩
  · rintro _ ⟨⟨u, y, t⟩, ⟨hu, hy, ht⟩, rfl⟩
    refine ⟨hu, ?_, ht⟩
    simpa only [f, xx_ixt]

lemma back_eq {s : Ribbon.Span} {hi : ℝ} {f : X 4 → X 4} {x : X 4}
    (h : InjOn f (Rig.box s hi)) (hx : x ∈ Rig.box s hi) :
    Rig.back s hi f (f x) = x := by
  obtain ⟨ha, he⟩ := Classical.epsilon_spec
    (show ∃ y ∈ Rig.box s hi, f y = f x from ⟨x, hx, rfl⟩)
  exact h ha hx he

variable [Epoch] {A : ℋ Rail} {D : Reed n} {σ : ℋ (X n → Seed)}
  {x y z : ℋ (X 4)}

/-- Hypotheses of the builder. -/
structure Etch (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) : Prop
    extends Ride D A σ where
  noLoop : NoLoop A

lemma Ride.peek (h : Ride D A σ) (hx : Box A x) :
    Look D A σ x := ⟨h, h.berth hx⟩

namespace Etch
variable [Ladder] [Steering] (h : Etch D A σ)
include h

/-- We pass even at nearby points: box still a neighborhood,
so use `Pass.of_compact` (and the stair results). -/
lemma master_near (hx : On A x)
    (hz : K.g.Dom (z - x) (A.c.s.width ^ 2)) :
    Pass (emb D A σ) (backMap D A σ) D.p z := by
  have hu : Ev (∀ᶠ y in 𝓝 z, y ∈ Rig.box A.c.s A.c.hi) := by
    have hball : Ev (∀ y : X 4, dist y z < A.c.s.width ^ 2 →
        y ∈ Rig.box A.c.s A.c.hi) := by
      refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
      have hd : K.g.Dom (y - z) (A.c.s.width ^ 2) := by
        simp only [dist_eq_norm] at hy
        dominance only [hy]
      apply h.box_close hx
      simpa only [sub_add_sub_cancel] using hd.add hz
    evt [hball, h.width_pos] with hb hp
    exact (Metric.eventually_nhds_iff_ball.mpr ⟨_, pow_pos hp 2, hb⟩)
  refine Pass.of_compact (Ev.all (fun [_] => box_compact ..)) hu
    (fun _ hx => ⟨(h.peek hx).air.high.uc, (h.peek hx).regular⟩)
    (fun _ _ hx hy => (h.peek hx).injective (h.peek hy) h.noLoop) ?_
  exact Ev.all (fun _ hi _ hx => back_eq hi hx)

lemma master (hx : On A x) :
    Pass (emb D A σ) (backMap D A σ) D.p x :=
  h.master_near hx (by simp only [sub_self]; exact .zero)

end Etch

/-- The comoving-coordinate version of the building block. Equals the
unfolded sheet on germs, see `Early.deep_eq`. -/
@[expose] def deepMap (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) :
    ℋ (X n → X 4 → X 4) := D.fwd A (tape D A σ)

@[expose] def deepBack (D : Reed n) (A : ℋ Rail) (σ : ℋ (X n → Seed)) :
    ℋ (X n → X 4 → X 4) := D.bwd A (tape D A σ)

lemma Ride.early (h : Ride D A σ) (hx : On A x) (he : Ev (x 3 ≤ A.mast)) :
    Early D A σ x :=
  ⟨h.look hx, he.mono fun he => by price only [he]⟩

namespace Early

variable [Ladder] [Steering] (h : Early D A σ x)
include h

lemma deep_eq :
    Ev (uncurry (deepMap D A σ) =ᶠ[𝓝 (D.p, x)] uncurry (front D A σ)) :=
  h.trace_chart.mono fun h => h.mono fun _ hx => hx.2

lemma deep_germ :
    Ev (deepMap D A σ D.p =ᶠ[𝓝 x] front D A σ D.p) :=
  h.deep_eq.mono fun he => (he.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id) :)

lemma deep_fast : (here D A x).Fast D.R (deepMap D A σ) :=
  h.fast.congr h.deep_eq

lemma deep_position :
    ordinary.Sym 1 (fun z => X.tail (deepMap D A σ D.p z)) x 1 1 :=
  h.position.compact.congr (h.deep_germ.mono fun he => he.fun_comp X.tail)

lemma deep_det : K.g.Dom (1 : ℋ ℝ) (jac (deepMap D A σ D.p) x).det := by
  apply (Gauge.Dom.of_ordinary h.det).congr_right
  evt [h.deep_germ] with he
  rw [jac_congr he]

lemma deep_pass (hp : Pass (emb D A σ) (backMap D A σ) D.p x) :
    Pass (deepMap D A σ) (deepBack D A σ) D.p x := by
  apply Pass.of_left h.deep_fast.high.uc
  · exact h.deep_det.ne_of_ne (Ev.all one_ne_zero)
  · evt [hp.left, h.deep_eq, h.unfold_germ] with hl he hf
    filter_upwards [hl, he, hf] with z hl he hf
    rw [hf, ← show deepMap D A σ z.1 z.2 = front D A σ z.1 z.2 from he] at hl
    exact hl

end Early

/-! ## Quantitative inverse -/

/-- Final low-order price. -/
@[expose] def mild (A : ℋ Rail) : ℋ ℝ := A.c.s.r⁻¹ ^ 6

lemma Ready.mild_cost (h : Ready D A) :
    Ev (mild A ≠ 0) ∧ K.g.Dom (mild A)⁻¹ 1 := by
  unfold mild
  constructor
  · dominance only [h.r_pos]
  · dominance only [h.coin]

/-- Margins in this tariff let us get a low-order estimate with rebate:
the first derivative bound upgrades automatically to a full
`Drift` estimate with one cost gained. -/
lemma Ready.mild_drift (h : Ready D A) {f : ℋ (X 4 → X 4)}
    (hf : K.g.Sym 100 f x (fun _ => A.c.s.r⁻¹) 1)
    (hw : ordinary.Drift 1 f x 1 1) :
    K.g.Drift 100 f x (fun _ => mild A) (mild A)⁻¹ where
  uc := hf.uc
  bound w hn hk _ := by
    unfold mild
    match w with
    | [] => contradiction
    | [i] =>
      have hh := hw.bound [i] hn le_rfl
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Pi.one_apply] at hh ⊢
      dominance only [hh, h.coin]
    | i :: j :: w =>
      have hw := Gauge.Dom.list_prod (P := K.g) (c := fun _ => A.c.s.r⁻¹)
        (c' := fun _ => A.c.s.r⁻¹ ^ 6) w (by intro _ _; dominance only [h.coin])
      apply (hf.bound _ hk).trans
      simp only [List.map_cons, List.prod_cons]
      dominance only [hw, h.coin]

/-- Pointwise quantitative data to stamp both ways. -/
structure Seal (D : Reed n) (A : ℋ Rail) (f g : ℋ (X n → X 4 → X 4))
    (x : ℋ (X 4)) (t : ℋ ℝ) : Prop
    extends Ready D A, Pass f g D.p x, Gentle 100 (mild A) (f D.p) x where
  high : K.g.Drift ⊤ (uncurry f) (D.p, x)
    (Sum.elim ((D.test A).w t) (fun _ => D.R)) D.R⁻¹ Mask.simple.left
  value : K.g.Dom (f D.p x) 1
  size : K.g.Dom x 1

variable {f g : ℋ (X n → X 4 → X 4)} {t : ℋ ℝ}

namespace Seal
variable (h : Seal D A f g x t)
include h

lemma stamp : D.Stamp A f x t :=
  ⟨h.high, (h.drift.mono h.mild_cost.2).sym h.value, h.mag (by decide)⟩

lemma backwards [Ladder] (he : Ev (f D.p x = y)) : D.Stamp A g y t := by
  have hi := h.gentle (by decide) h.mild_cost.1 h.toGentle he
  refine ⟨h.toPass.glide (h.R_pos.mono fun a => a.ne') h.high h.det he,
    (hi.drift.mono h.mild_cost.2).sym ?_, hi.mag (by decide)⟩
  evrw [← he, h.eq]
  exact h.size

end Seal

/-- To get the full patch conclusion, it suffices to give the `Seal`
at all nearby points in source (in each case charging for parameter
variation based on original tube time `x 3`).

Indeed, this gives a chart from `Gentle` on this neighborhood. To
handle a nearby `y` in the target take the corresponding preimage `z`,
and invoke `Seal` there for estimates of the inverse at `y`. -/
lemma patch [Ladder]
    (hall : ∀ z : ℋ (X 4), K.g.Dom (z - x) (A.c.s.width ^ 2) →
      Seal D A f g z (x 3)) :
    D.Patch A f g x := by
  have hs : K.g.Dom (x - x) (A.c.s.width ^ 2) := by
    simp only [sub_self]; exact .zero
  have h := hall x hs
  have c : K.g.IsChart 100 (f D.p) x (mild A) (A.c.s.width ^ 2) := by
    refine Gentle.chart (by decide) h.mild_cost.1 (by dominance only [h.width_pos]) ?_
      (fun z hz => (hall z hz).toGentle)
    unfold mild
    dominance only [Fleck.zero_iff.mp h.width, h.width_pos, h.r_pos, (Ev.and_iff.mp h.sep).2]
  refine ⟨h.stamp, h.left, ?_⟩
  intro y hy
  let z : ℋ (X 4) := localInv (f D.p) x y
  have hn : K.g.Dom (y - f D.p x) (A.c.s.width ^ 2) := by
    simp only [dist_eq_norm] at hy
    dominance only [hy]
  obtain ⟨hz, he⟩ : K.g.Dom (z - x) _ ∧ Ev (f D.p z = y) := (c.right_near hn :)
  have s := hall z hz
  refine ⟨s.backwards he, ?_⟩
  evrw [← he]
  refine ⟨s.right, ?_⟩
  evrw [s.eq]
  exact c.lower hz hs

lemma Look.size (h : Look D A σ x) : K.g.Dom x 1 := by
  apply Gauge.Dom.pi
  intro i
  cases i using tx_cases with
  | zero =>
    apply Gauge.Dom.of_ordinary
    exact (h.room_label h.room).bounded .zero
  | tx j =>
    change K.g.Dom (xx x j) _
    apply Gauge.Dom.of_ordinary
    exact ((h.room_xx h.room).coord j).bounded .zero
  | last => exact h.time h.room.reach

lemma Ready.afford (h : Ready D A) {e : ℝ} (he : 0 ≤ e) {u : ℋ ℝ}
    (ht : Fleck u t) :
    Weaker (Price D A u e) ((D.test A).w t) := by
  simpa only [Price, Real.rpow_zero, one_smul] using! weaker he (h.cost_near ht)

/-- Pointwise criterion follows from the three tiers of estimates
and the pass, as long as we have the determinant bound too. -/
lemma Look.seal (h : Look D A σ x) {e : ℝ} (he : 0 ≤ e)
    (hp : Pass f g D.p x)
    (hf : (here D A x e).Fast D.R f)
    (hd : K.g.Dom (1 : ℋ ℝ) (jac (f D.p) x).det)
    (ht : Fleck (x 3) t) :
    Seal D A f g x t where
  toReady := h.toReady
  toPass := hp
  det := hd
  size := h.size
  high := hf.glide.cost fun
    | .inl i => h.afford he ht i
    | .inr _ => Gauge.Dom.refl (a := D.R)
  value := hf.base.val
  drift := h.mild_drift (hf.base.lower (show (100 : ℕ∞) ≤ 120 by decide)) hf.wind

namespace Etch

variable [Ladder] [Steering] (h : Etch D A σ)
include h

lemma master_patch (hx : On A x) (hw : ¬ Frost A (x 3)) :
    D.Patch A (emb D A σ) (backMap D A σ) x := by
  apply patch
  intro z hz
  have hb := h.box_close hx hz
  have l := h.peek hb
  have ht := (h.wisp hz).coord 3
  apply l.seal _ (h.master_near hx hz) (h.fast hb) _ ht
  · norm_num [rig]
  · apply l.warm_det
    intro hf
    exact hw (hf.near h.κ_bd (ht.symm.diff_zero.bounded (by dominance only)))

lemma deep_patch (hx : On A x) (he : Ev (x 3 ≤ A.mast)) :
    D.Patch A (deepMap D A σ) (deepBack D A σ) x := by
  apply patch
  intro z hz
  have ht := (h.wisp hz).coord 3
  have l : Early D A σ z := by
    refine ⟨h.peek (h.box_close hx hz), ?_⟩
    evt [he, ht.ev (by norm_num : (0 : ℝ) < 0.2)] with he ht
    price only [he, ht]
  exact l.seal (by norm_num [pen]) (l.deep_pass (h.master_near hx hz)) l.deep_fast l.deep_det ht

end Etch

/-! ## Comoving tariff; tail and placement -/

lemma Ready.volume (h : Ready D A) [Cur] (x : ℋ (X 4)) :
    (∏ i, slowness D A x i) = ∏ i, D.tailCap A (x 3) i := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  change D.R * slowness D A x (tx 0) * slowness D A x (tx 1) * D.R =
    D.R * D.R * D.tailCap A (x 3) (0 : Fin 2).succ.succ *
      D.tailCap A (x 3) (1 : Fin 2).succ.succ
  rw [h.tail_cap, h.tail_cap]
  ac_rfl

lemma Ready.coinage (h : Ready D A) (x : ℋ (X 4)) :
    Weaker (here D A x).pc ((D.test A).w (x 3)) :=
  h.afford (e := pen) (by norm_num [pen]) (Fleck.refl _)

/-- In this case we only ask about costs at the point itself; once we pass,
get the inverse estimate just from price volume.

In the forward direction (second goal below) use `Early.fits`. -/
lemma Early.fitted [Ladder] [Steering] (h : Early D A σ x)
    (hp : Pass (deepMap D A σ) (deepBack D A σ) D.p x) :
    D.Fits A (deepMap D A σ) x (x 3) (slowness D A x) (D.tailCap A (x 3)) ∧
    D.Fits A (deepBack D A σ) (deepMap D A σ D.p x) (x 3)
      (D.tailCap A (x 3)) (slowness D A x) := by
  unfold Reed.Fits
  refine and_iff_left_of_imp ?_ |>.mpr ?_
  · intro hf
    apply hp.fits hf _ _ (Ev.all rfl)
    · apply Filter.eventually_all.mpr
      intro i
      change Ev (slowness D A x i ≠ 0)
      dominance only [h.R_pos, h.slow h.room.reach i]
    · simp only [@h.volume]
      dominance only [h.deep_det]
  · apply (h.fits.congr h.deep_eq).cost_left
    exact fun
      | .inl i => h.coinage x i
      | .inr i => Gauge.Dom.refl (a := slowness D A x i)

lemma Ready.gain (h : Ready D A)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℋ (X n → X 4 → F)} {s d : ℋ ℝ}
    (hv : (here D A x).Solid v s) (hs : ordinary.Dom s d) :
    D.Gain A x v d := by
  have hf := hv.mono hs
  refine ⟨hf.high.cost ?_, hf.compact, (hf.base.lower ?_).cost ?_⟩
  · exact fun
      | .inl i => h.coinage x i
      | .inr _ => Gauge.Dom.refl (a := D.R)
  · change (100 : ℕ∞) ≤ 120
    norm_num
  · intro i
    change K.g.Dom A.c.s.r⁻¹ _
    dominance only [h.coin]

/-- Full conclusions in the tail and up to mast (`Early` with buffer).
In particular, the comoving construction applies; the power gains
for motion come from the raw estimates. -/
lemma Etch.tail [Ladder] [Steering] (h : Etch D A σ) (hx : On A x)
    (he : Ev (x 3 ≤ A.mast)) :
    D.Tail A σ (tape D A σ) x := by
  have l := h.early hx he
  refine {
    patch := h.deep_patch hx he
    fits := l.fitted (l.deep_pass (h.master hx))
    map := ?_
    correction := h.gain l.motion.toSolid ?_
    transverse := h.gain l.lateral.toSolid ?_
    negative := l.sample.sign
    z_mag := l.sample.compact }
  · evt [l.deep_eq, l.unfold_germ] with hm he
    filter_upwards [hm, he] with z hm he
    simp only [uncurry, front, sheet, stage_eq] at hm he
    refine ⟨hm, he, ?_⟩
    intro ht
    unfold Reed.moving
    rw [ht]
    exact Ray.flow_self
  · simp only [@h.α_eq]
    apply h.charge l.room.reach
    have hp := l.sample.lift_pos
    change 0 < 0.3 * rates.α 0 at hp
    change _ ≤ 0.3 * rates.α 0
    price only [hp]
  · exact h.charge l.room.reach (by norm_num)

omit [Epoch] in
lemma at_on (hx : On A x) : Rail.At A (x 3) :=
  Ev.mono hx fun hx => hx.2

lemma Ride.host [Ladder] [Steering] (h : Ride D A σ) (hx : On A x) :
    Fleck (emb D A σ D.p x + A.c.offset) (A.line (x 3)) :=
  ((h.look hx).halo.add (Fleck.refl _)).trans
    (.of_eq (h.pilot.line _ (at_on hx)))

lemma Ride.placed [Ladder] [Steering] (h : Ride D A σ) (hx : On A x) :
    D.Placed A (tape D A σ) x where
  master _ := h.host hx
  deep hf := by
    have l := (h.look hx).winter hf
    exact (Fleck.of_eq l.unmap).trans (l.frozen hf)
  time := (h.look hx).time_bd
  cost i := by
    have l := h.look hx
    by_cases hf : Frost A (x 3)
    · have e := l.winter hf
      have he : Ev ((tape D A σ D.p).emb x = refold D A D.p (front D A σ D.p x)) := e.shape
      dsimp only
      evrw [he]
      exact e.gear.price i
    · exact (l.gear hf).price i

/-! ## Axis conormal identity -/

omit [Epoch] in
lemma row {a : X 4 → X 4} {x n : X 4} {B : Mat 4}
    (hi : (jac a x).mm B = Mat.one 4)
    (hc : ∀ j : Fin 4, n ⬝ᵥ pd j a x = if j = 0 then -1 else 0) :
    B 0 = -n := by
  have he : (jac a x).tp.mv (-n) = axis (X 4) 0 := by
    rw [Mat.mv_neg]
    ext j
    have h : (jac a x).tp.mv n j = n ⬝ᵥ pd j a x := by
      rw [dotProduct_comm]
      rfl
    change -_ = (Pi.single 0 1 : X 4) j
    rw [h, hc, Pi.single_apply]
    split <;> norm_num
  calc
    _ = B.tp.mv (axis (X 4) 0) := by ext; rw [Mat.mv_axis_apply]; rfl
    _ = _ := by rw [← he, ← Mat.mm_mv, ← Mat.tp_mm, hi, Mat.tp_one, Mat.one_mv]

/-- In particular, the momentum is minus the first inverse-Jacobian row:
use the `Tide` contact formula and that we pass. -/
lemma Etch.orbit [Ladder] [Steering] {u : ℋ ℝ} (h : Etch D A σ)
    (hx : On A (ax u t)) :
    D.Axis A σ (tape D A σ) u t := by
  have l := h.look hx
  refine ⟨?_, l.wire_slope.fst, l.tick_ok, l.reclock⟩
  have hp := h.master hx
  evt [hp.jac_near, slice_diff hp.fw, l.tide] with hi hd ht
  have hc := board D.p u t
  filter_upwards [hc.eventually hi, hc.eventually hd, ht] with z hi hd ht
  intro x w s
  have he : (tape D A σ z.1).emb x = w.1 := ht.base
  refine ⟨ht.sample.runs, he, ?_⟩
  rw [← he]
  exact (row hi (ht.contact hd) :)

/-- `Drawn` holds in any case (inner or outer host). -/
lemma Etch.drawn [Ladder] [Steering] (h : Etch D A σ) :
    D.Drawn A σ (tape D A σ) where
  base := Ev.all (fun _ => rfl)
  here := h.placed
  patch := h.master_patch
  tail := h.tail
  axis := h.orbit
  slope hx := (h.look hx).air.wind
  clock hx := (h.look hx).forward_ok

/-! ## Alignment

Write $V=\partial_t F$, $W=\partial_j F$ in master coordinates.
Along a ruling, $V=a G^{-1}n$ for the parallel momentum $n$;
$n(W)$ is constant by the exact contact identity of our embedding.
Consequently $n(\nabla_t W)=0$, hence
$$
  \partial_j (V\cdot V)=2a\, n(\nabla_j V)=2a\, n(\nabla_t W)=0.
$$
-/

section alignment

omit [Epoch]

variable {B : Ambient} {F : X 4 → X 4} {s : Ribbon.Span}

private def energy (B : Ambient) (F : X 4 → X 4) (i : Fin 4) (x : X 4) :=
  (B.metric (F x)).bil (pd 3 F x) (pd i F x)

private lemma H_energy (x : X 4) (i : Fin 4) :
    ScaleGeom.H s B F x 3 i =
      (1 * ixt 1 (s.ti (x 3)) 1 i / s.d (x 3)) * energy B F i x := by
  simp only [ScaleGeom.H]
  rw [← Mat.bil_axis_axis (Mat.pull _ _), Mat.pull_bil, jac_mv, jac_mv]
  rfl

private lemma align {u t : ℝ} {n : ℝ → X 4} {a : ℝ}
    (hg : MetricAt 1 B.metric (F (ax u t)))
    (hf : CAt 2 F (ax u t))
    (hn : Coord.NullAt B.metric (F ∘ ax u) n a univ t)
    (hc : ∀ᶠ r in 𝓝 t, ∀ i, n r ⬝ᵥ pd i F (ax u r) =
      if i = 0 then -1 else 0) :
    ScaleGeom.Aligned (ScaleGeom.H s B F) (ax u t) := by
  have hd := hf.diff (by decide)
  have hi (i : Fin 4) : CAt 1 (pd i F) (ax u t) := hf.pd i (by decide)
  have hv : pd 3 F (ax u t) = a • (B.metric (F (ax u t))).inv.mv (n t) :=
    (hd.hasFDerivAt.comp_hasDerivAt t (ax_t u t)).unique
      (hasDerivWithinAt_univ.mp hn.deriv)
  have hmet : (B.metric (F (ax u t))).IsMetric := ⟨hg.symm.self_of_nhds, hg.det⟩
  have pair (v : X 4) :
      (B.metric (F (ax u t))).bil (pd 3 F (ax u t)) v = a * (n t ⬝ᵥ v) := by
    rw [hv, Mat.bil_smul_left, hmet.bil_inv_mv_left, smul_eq_mul]
  have hz (i : Fin 4) (hne : i ≠ 0) : energy B F i (ax u t) = 0 := by
    rw [energy, pair, hc.self_of_nhds i, ite_eq_right hne, mul_zero]
  constructor
  · rw [H_energy, hz _ (by decide), mul_zero]
  · intro i; rw [H_energy, hz _ (tx_ne_zero _), mul_zero]
  intro i
  let j := tx i
  -- Differentiate the contact identity
  let v := axis (X 4) 3
  let w := axis (X 4) j
  have hD : n t ⬝ᵥ Coord.D B.metric F v (pd j F) (ax u t) = 0 := by
    have hcova := Coord.D_along (G := B.metric) hd (hi j).diff1
      ((ax_t u t).hasDerivWithinAt (s := univ)) rfl
    have hp : Coord.CoAt B.metric (F (ax u t)) (pd 3 F (ax u t)) n 0 univ t := by
      rw [hv]; exact hn.momentum
    have dot := hasDerivWithinAt_univ.mp (hp.dot hcova)
    rw [zero_dotProduct, zero_add] at dot
    exact dot.unique ((hasDerivAt_const t _).congr_of_eventuallyEq (hc.mono fun _ h => h j))
  have hs : Coord.D B.metric F w (pd 3 F) (ax u t) =
      Coord.D B.metric F v (pd j F) (ax u t) :=
    Coord.D_symm hf hg w v
  have he : pd j (energy B F 3) (ax u t) = 0 := by
    have eq := Coord.D_bil hd (hi 3).diff1 (hi 3).diff1 hg w
    rw [hmet.symm.bil (Coord.D _ _ _ _ _), pair, hs, hD, mul_zero, add_zero] at eq
    exact eq
  have hreg : CAt 1 (energy B F 3) (ax u t) :=
    CAt.bil (hg.reg.comp _ (hf.of_le (by norm_num))) (hi 3) (hi 3)
  have hr : DifferentiableAt ℝ (fun y : X 4 => 1 * 1 / s.d (y 3)) (ax u t) := by
    unfold Ribbon.Span.d
    fun_prop (disch := positivity)
  simp only [H_energy, ixt_last]
  rw [pd_mul j hr hreg.diff1, hz _ (by decide), he, mul_zero, mul_zero, add_zero]

private lemma align_tide {L : Launch} {σ : Seed} {u t : ℝ}
    (hm : B.metric = L.G)
    (hf : CAt 2 (Rig.embedding L s σ) (ax u t))
    (ht : ∀ᶠ r in 𝓝 t, Tide L s σ u r) :
    ScaleGeom.Aligned (ScaleGeom.H s B (Rig.embedding L s σ)) (ax u t) := by
  let w := σ.label u
  let S := σ.slide s u
  let n := fun r => L.N (S r) w
  have h := ht.self_of_nhds
  have hr := h.sample.runs
  have hn := hr.nullAt.comp (f := S) (J := univ) (t := t)
    h.diff_t.hasDerivAt.hasDerivWithinAt (mapsTo_univ ..)
  apply align (n := n) (a := deriv S t * (L.rate (L.state (S t) w))⁻¹) _ hf
  · rw [hm]
    refine hn.congr (mem_univ _) ?_ .rfl
    rw [nhdsWithin_univ]
    exact ht.mono fun _ ht => ht.base.symm
  · have hd : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ (Rig.embedding L s σ) (ax u r) := by
      have hh := hf.eventually (by decide)
      exact ((ax_t u t).continuousAt.eventually hh).mono fun _ h => h.differentiableAt (by decide)
    filter_upwards [ht, hd] with r h hd
    exact h.contact hd
  · rw [hm, h.base]
    have m := hr.endReady.metric
    exact ⟨m.reg.of_le (by norm_num), m.symm, m.det⟩

end alignment

/-- Information for ScaleGeom: pass (there on the tube even if cold),
and alignment. -/
lemma Etch.stakes [Ladder] [Steering] (h : Etch D A σ) :
    Stakes D A σ where
  toRide := h.toRide
  back _ hx := (h.master hx).back
  left _ hx := (h.master hx).left
  right _ hx := (h.master hx).right
  aligned z hz := by
    have l : Look D A σ (ax z.1 z.2) := h.look hz
    evt [local_fiber l.air.high.uc 2, l.tide] with hf ht
    filter_upwards [(board D.p z.1 z.2).eventually hf, ht.eventually_nhds] with y hy ht
    refine (align_tide (L := D.plot A y.1) (σ := σ y.1) (B := D.base A y.1)
      (s := A.c.s) (u := y.2.1) (t := y.2.2) rfl hy ?_ :)
    have hcont : Tendsto (fun t => (y.1, y.2.1, t)) (𝓝 y.2.2) (𝓝 y) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    exact hcont.eventually ht

/-! ## Axis momentum compactness

We want **first derivative** control of the inverse-Jacobian row
in axis variables. The chart itself incurs shutter costs for most
second derivatives. Instead use momentum:

* In comoving, `primary`; in master, `orbit` uses master momentum.
* We have compact estimates in comoving through the whole early band.
  The master momentum via refolding Jacobian will then be controlled
  even on unbounded timelines within the warm region.
* In the late band master momentum control is immediate from trajectory estimates.
-/

/-- Axis row control in comoving, not necessarily warm. -/
lemma Early.deep_normal [Ladder] [Steering] {u : ℋ ℝ}
    (h : Early D A σ (ax u t))
    (hp : Pass (emb D A σ) (backMap D A σ) D.p (ax u t)) :
    ordinary.Sym 1 (fun z => jac (deepBack D A σ D.p) (deepMap D A σ D.p (ax z.1 z.2)) 0)
      (u, t) 1 1 := by
  apply ((ax_fits (u, t)).postSym h.primary_sym).neg.congr
  evt [(h.deep_pass hp).jac_near, h.deep_germ, h.contact] with hi he hc
  have ht : Tendsto (Prod.mk D.p) (𝓝 (u, t)) (𝓝 (D.p, u, t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have ha : ContinuousAt (fun z => ax z.1 z.2) (u, t) :=
    (ax_smooth (u, t)).continuousAt
  have hb := (continuousAt_const (y := D.p)).prodMk ha
  filter_upwards [hb.eventually hi, ha.eventually he.eventuallyEq_nhds, ht.eventually hc]
    with z hi he hc
  rw [jac_congr he] at hi
  exact row hi hc

section needle
omit [Epoch]

lemma inv_sym {G : Gauge} {x : ℋ (X 4)} {m : ℋ (X 4 → Mat 4)}
    (hm : G.Sym 1 m x 1 1) (hd : G.Dom (1 : ℋ ℝ) (m x).det) :
    G.Sym 1 (fun y => (m y).inv) x 1 1 := by
  apply hm.mat_inv (hd.ne_of_ne (Ev.all one_ne_zero))
  simpa using hm.val.mat_inv (hd.inv_real (Ev.all one_ne_zero))

lemma needle_transport {G : Gauge} {L : ℋ Launch} {w : ℋ Wind}
    (hi : Ev (L.Deep t w))
    (hz : ordinary.Sym 2 (uncurry L.Z) (t, w) 1 1)
    (hm : G.Drift 2 L.C (perch L t w) 1 1)
    (hd : G.Dom (1 : ℋ ℝ) (jac L.C (perch L t w)).det) :
    G.Sym 1 (uncurry L.N) (t, w) 1 1 := by
  have hz₁ := hz.lower (show (1 : ℕ∞) ≤ 2 by decide)
  have hp : G.Drift 1 (uncurry (perch L)) (t, w) 1 1 :=
    (Gauge.Drift.id.fst.prodMk hz₁.fst.drift.of_ordinary).clm
      (X.consEquiv 3).toContinuousLinearMap
  have hj := hp.fits_one.postSym (inv_sym (hm.along_jac le_rfl) hd)
  have hjp := hj.tp.mv (needle_sym hi hz).of_ordinary
  simp only [one_mul] at hjp
  apply hjp.congr
  evt [hi]
  exact hi.eventually.mono fun _ h => needle_push h

end needle

/-- Axis momentum bounded in raw variables. For compact control assuming
`d` bounded below; for subpower control assuming `d` bounded below up to
subpowers. -/
lemma Look.normal [Ladder] [Steering] {u : ℋ ℝ} (h : Look D A σ (ax u t))
    {G : Gauge} (hg : G.Dom (1 : ℋ ℝ) (A.c.s.d t)) :
    G.Sym 1 (uncurry (boat D A).N) (wire A.c.s (σ D.p) (u, t)) 1 1 := by
  rcases h.region with e | l
  · have he : Ev (wire A.c.s (σ D.p) (u, t) = (t, (σ D.p).label u)) :=
      e.initial.mono fun h => Prod.ext (h.self_of_nhds.1 _ _) rfl
    evrw [he]
    apply needle_transport e.sample.calm.deep e.sample.calm.z
    · apply Gauge.Drift.of_ordinary
      simpa only [front, sheet_base] using!
        e.gear.map.1.lower (show (2 : ℕ∞) ≤ 214 by decide)
    · simpa only [front, sheet_base] using! e.refold_lower hg
  · exact (l.sample.N.compact.lower (show (1 : ℕ∞) ≤ 3 by decide)).of_ordinary

/-- First derivative bound on the inverse-Jacobian row in axis variables. -/
lemma Etch.normal [Ladder] [Steering] {u : ℋ ℝ} (h : Etch D A σ)
    (hx : On A (ax u t)) {G : Gauge}
    (hg : G.Dom (1 : ℋ ℝ) (A.c.s.d t)) :
    G.Sym 1 (fun z => jac (backMap D A σ D.p) (emb D A σ D.p (ax z.1 z.2)) 0)
      (u, t) 1 1 := by
  have l := h.look hx
  have hw : G.Drift 1 (wire A.c.s (σ D.p)) (u, t) 1 1 :=
    l.wire_slope.of_ordinary
  apply (hw.fits_one.postSym (l.normal hg)).neg.congr
  evt [(h.orbit hx).coords] with hc
  have ht : Tendsto (Prod.mk D.p) (𝓝 (u, t)) (𝓝 (D.p, u, t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hc] with z hz
  have he := hz.2.2
  rw [← hz.2.1] at he
  exact he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
