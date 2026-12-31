module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Route
import OAI.MathematicalPhysics.NewtonianGravity.Compactness
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Product
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.NewtonianGravity.Three.SlotOps

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
open Two Final Filter Metric Set NC
open scoped Topology
namespace Batch

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- C¹ persistence of a conditioned test. -/
private lemma conditioned {f : ℕ → X → Y} {g : X → Y} {x : X}
    (hf : CConv 1 atTop x f g) (hg : (fderiv ℝ g x).IsInvertible) :
    ∃ C : ℝ, ∃ r > 0, ∀ᶠ n in atTop, ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      dist (f n y) (f n z) ≤ C * dist y z ∧ dist y z ≤ C * dist (f n y) (f n z) := by
  obtain ⟨A, ha⟩ := hg
  let L := ‖(A.symm : Y →L[ℝ] X)‖ + 1
  have hl : 0 < L := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  let ε := (1 / 2 : ℝ) / L
  have he : 0 < ε := div_pos (half_pos one_pos) hl
  have heq : L * ε = 1 / 2 := mul_div_cancel₀ _ hl.ne'
  obtain ⟨si, hsi, s, hs, h⟩ := eventually_prod_iff.mp (hf.eventually_contDiffAt.and
    ((hf.fderiv (k' := 0) (by simp)).tendsto.eventually (closedBall_mem_nhds _ he)))
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp hs
  refine ⟨max (ε + ‖(A : X →L[ℝ] Y)‖) (2 * L), r, hr, ?_⟩
  filter_upwards [hsi] with n hn
  intro y hy z hz
  have H : ‖f n y - f n z - A (y - z)‖ ≤ ε * ‖y - z‖ := by
    refine (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
      (φ := (A : X →L[ℝ] Y))
      (fun w hw => (h hn (sub hw)).1.differentiableAt one_ne_zero) ?_ hz hy
    intro w hw
    rw [ha, ← dist_eq_norm]
    exact (h hn (sub hw)).2
  rw [dist_eq_norm, dist_eq_norm]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    rw [add_mul]
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add H ((A : X →L[ℝ] Y).le_opNorm _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  rw [norm_sub_rev] at H
  have hh : ‖y - z‖ ≤ L * (ε * ‖y - z‖ + ‖f n y - f n z‖) := calc
    _ = ‖A.symm (A (y - z))‖ := by rw [A.symm_apply_apply]
    _ ≤ _ := (A.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one)
        ((norm_le_norm_sub_add _ _).trans (add_le_add_left H _))
        (norm_nonneg _) hl.le)
  rw [mul_add, ← mul_assoc, heq] at hh
  linarith only [hh]

end

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {b : Batch D E} {a : Access D.d}

/-- Shrink this one radius. -/
private def small {X : Type} (x : X) : Filter (X → ℝ) :=
  comap (fun r => r x) (𝓝[>] 0)

private lemma shrink {X : Type} {Y : Type} [PseudoMetricSpace Y] {y : Y} {s : Set Y}
    (hs : s ∈ 𝓝 y) (x : X) :
    ∀ᶠ r in small x, closedBall y (r x) ⊆ s := by
  obtain ⟨d, hd, h⟩ := nhds_basis_closedBall.mem_iff.mp hs
  exact ⟨Iic d, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd),
    fun _ hr => (closedBall_subset_closedBall hr).trans h⟩

private lemma choose_small {X : Type} {p : X → (X → ℝ) → Prop}
    (h : ∀ x, ∀ᶠ r in small x, p x r) :
    ∃ r, ∀ x, p x r := by
  have ex (x : X) : ∃ d, ∀ r : X → ℝ, r x = d → p x r := by
    obtain ⟨s, hs, hx⟩ := h x
    obtain ⟨d, hd⟩ := Filter.nonempty_of_mem hs
    refine ⟨d, fun r hr => hx (show r x ∈ s from hr ▸ hd)⟩
  choose r hr using ex
  exact ⟨r, fun x => hr x r rfl⟩

private abbrev legAt (b : Batch D E) (a : Access D.d) :=
  some (b.res.leg (b.term a.out))

private abbrev spot (b : Batch D E) (a : Access D.d) : Loc D.d :=
  (b.P.p, b.band a.out, a.X)

private lemma on_patch {p : ℕ → Loc D.d → Prop}
    (h : ∀ᶠ z in atTop ×ˢ 𝓝 (b.spot a), p z.1 z.2) :
    ∀ᶠ r in small a, ∀ᶠ n in atTop, ∀ y ∈ (b.site r).patch a, p n y := by
  obtain ⟨q, hq, t, ht, h⟩ := eventually_prod_iff.mp h
  filter_upwards [shrink ht a] with r hr
  filter_upwards [hq] with n hn
  exact fun y hy => h hn (hr hy)

variable (hb : b.Valid) (ha : a.Valid b.P)

private lemma term_out (hb : b.Valid) (f : Bool) : A.out (b.term f) = f :=
  (hb.plan.ok (.inl 4) 0).out f

include hb ha in
private lemma hyper :
    Wing.EndPatch b.P 12 b.N b.H a (b.legAt a) (b.band a.out) := by
  have hc := hb.choice (term_out hb a.out)
  rw [show (!a.out) = a.recv from Bool.not_not _] at hc
  exact hb.wings.hyper a ha _ hc _ (hb.wide _)

private abbrev wingsTrip (b : Batch D E) (a : Access D.d) :=
  Wing.further b.P a.recv (b.legAt a) a.atom

include ha in
private lemma trip (r : Access D.d → ℝ) :
    (b.site r).trip a = b.wingsTrip a ∘ b.i := by
  funext n
  unfold TerminalSite.trip Function.comp wingsTrip Wing.further Wing.single
  rw [ha.src, ha.dst]
  cases a.recv <;> rfl

include ha in
private lemma longitude (r : Access D.d → ℝ) (n : ℕ) :
    (fun y => ((b.site r).read a n y).2) =
      a.longitude b.P (b.legAt a) (b.i n) ∘ Wing.seat b.P (b.legAt a) (b.i n) := by
  unfold TerminalSite.read TerminalSite.wing
  rw [trip ha]
  rfl

private abbrev labels (b : Batch D E) (a : Access D.d) (n : ℕ) (x : Loc D.d) :=
  ((b.site 0).read a n x).1

private abbrev finite (b : Batch D E) (a : Access D.d) (n : ℕ) :=
  a.finite b.P (b.legAt a) (b.i n)

private abbrev root (b : Batch D E) (n : ℕ) (x : PC D.d) : PC D.d :=
  ((b.τ n) ^ 3 • x.1, x.2)

include hb ha in
private lemma agree :
    ∀ᶠ z : ℕ × Loc D.d in atTop ×ˢ 𝓝 (b.spot a),
      b.labels a z.1 z.2 = b.finite a z.1 (z.2.1, b.root z.1 z.2.2) := by
  obtain ⟨δ, hδ, -, -, h⟩ := (hb.wings.continuation (hyper hb ha).patch).travel
  filter_upwards [tendsto_fst.eventually (hb.depth.tendsto.eventually h),
    tendsto_snd.eventually (closedBall_mem_nhds _ hδ)] with z hz hx
  unfold labels TerminalSite.read TerminalSite.wing
  rw [trip ha]
  exact congrArg a.chart.label (hz _ hx).2

/-! ## Conditioning -/

include hb in
private lemma shrink_scale : Tendsto b.τ atTop (𝓝 0) := by
  have h := size_small (x := b.k.b) (b.k.lo_pos _)
  have hh := h.const_mul b.P.M
  rw [mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h hh
    (fun n => (hb.depth.scale n).1) (fun n => (hb.depth.scale n).2)

include hb ha in
private lemma converges :
    CConv 1 atTop (a.center b.P) (b.finite a) (a.limit b.P) := by
  have ht := (shrink_scale hb).pow b.N
  have hN := hb.panel
  rw [zero_pow (by omega : b.N ≠ 0)] at ht
  have h := (hyper hb ha).label
  exact (CEst.cConv_sub (h.root.reindex hb.depth.tendsto)
    (h.smooth.of_le (by norm_num)) ht).of_le (by norm_num)

include hb in
private lemma nearby :
    Tendsto (fun z : ℕ × Loc D.d => b.root z.1 z.2.2) (atTop ×ˢ 𝓝 (b.spot a)) (𝓝 (0, a.X)) := by
  have ht := (shrink_scale hb).pow 3
  rw [zero_pow (by decide : (3 : ℕ) ≠ 0)] at ht
  have hp : Tendsto (Prod.snd (α := ℕ)) (atTop ×ˢ 𝓝 (b.spot a)) (𝓝 (b.spot a)) := tendsto_snd
  have h := (ht.comp tendsto_fst).smul hp.snd_nhds.fst_nhds
  rw [zero_smul] at h
  exact h.prodMk_nhds hp.snd_nhds.snd_nhds

include hb in
private lemma on_test {g : Loc D.d → HyperLabel D.d}
    {f lab : ℕ → Loc D.d → HyperLabel D.d}
    (hf : CConv 1 atTop (a.center b.P) f g)
    (hg : (fderiv ℝ (fun y => g (b.P.p, y)) (0, a.X)).IsInvertible)
    (he : ∀ᶠ z in atTop ×ˢ 𝓝 (b.spot a),
      lab z.1 z.2 = f z.1 (z.2.1, b.root z.1 z.2.2)) :
    ∀ᶠ r in small a, ∃ C : ℝ, ∀ᶠ n in atTop, (b.site r).Conditioned a n C (lab n) := by
  have hid : CConv 1 (atTop (α := ℕ)) (0, a.X)
      (fun _ y => (b.P.p, y)) (fun y : PC D.d => (b.P.p, y)) :=
    (cConv_const tendsto_const_nhds).prodMk cConv_id
  obtain ⟨C, d, hd, h⟩ := conditioned (CConv.comp (x := (0, a.X)) (p := fun y => (b.P.p, y)) hf hid) hg
  filter_upwards [on_patch (p := fun n y => lab n y = f n (y.1, b.root n y.2) ∧
      b.root n y.2 ∈ closedBall (0, a.X) d)
    (he.and ((nearby hb).eventually (closedBall_mem_nhds _ hd)))] with r hr
  refine ⟨C, ?_⟩
  filter_upwards [h, hr] with n hn heq
  intro x hx px y hy py
  rw [(heq x hx).1, (heq y hy).1, px, py]
  exact hn _ (heq x hx).2 _ (heq y hy).2

include hb ha in
private lemma on_label :
    ∀ᶠ r in small a, ∃ C : ℝ, ∀ᶠ n in atTop, (b.site r).Conditioned a n C (b.labels a n) :=
  on_test hb (converges hb ha) ((hb.roots D.hd hb.plant).accessJac ha).2 (agree hb ha)

include hb ha in
private lemma on_axis :
    ∀ᶠ r in small a, ∀ i, a.Axis b.P i →
      ∃ C : ℝ, ∀ᶠ n in atTop, (b.site r).Conditioned a n C ((b.site r).axisRead a n i) := by
  refine eventually_all.mpr (fun i => eventually_all.mpr fun hi => ?_)
  refine on_test hb (lab := fun n y => ((b.labels a n y).1, (b.root n y.2).1 i))
    (f := fun n y => ((b.finite a n y).1, y.2.1 i)) (g := a.split b.P i) ?_ ?_ ?_
  · have hid := cConv_id (x := a.center b.P) (l := atTop (α := ℕ)) (k := 1)
    exact (converges hb ha).fst.prodMk (hid.snd.fst.apply i)
  · let L := fderiv ℝ (fun y => a.split b.P i (b.P.p, y)) (0, a.X)
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap hi).toContinuousLinearEquiv, rfl⟩
  · filter_upwards [agree hb ha] with z hz
    rw [hz]

/-! ## Fixed-width estimates -/

include hb ha in
private lemma plaque :
    ∀ᶠ r in small a, ∃ C, ∀ x ∈ (b.site r).patch a,
      CBound 2 ((b.site r).plaque a) x C := by
  have hp : ContDiffAt ℝ (↑(2 : ℕ)) ((b.site 0).plaque a) (b.spot a) := by
    have hz : ContDiffAt ℝ (↑(2 : ℕ)) Wing.zeroY (b.spot a) :=
      contDiffAt_id.fst.prodMk (contDiffAt_const.prodMk contDiffAt_id.snd.snd)
    exact ((hyper hb ha).label.smooth.of_le (by norm_num)).comp _ hz
  filter_upwards [shrink ((cBound_jNorm hp).eventually (lt_add_one _)) a] with r hr
  exact ⟨_, fun x hx => hr hx⟩

include hb ha in
private lemma close :
    ∀ᶠ r in small a, ∃ C, ∀ᶠ n in atTop, ∀ x ∈ (b.site r).patch a,
      CBound 2 (b.labels a n - (b.site 0).plaque a) x (C * b.τ n) := by
  have he : CEst 12 atTop (fun _ => b.spot a) (fun _ => 1)
      (fun n => b.labels a n - (b.site 0).plaque a) (fun n => b.τ n ^ 3) := by
    refine ((hyper hb ha).label.plaque.reindex hb.depth.tendsto).congr ?_
    change ∀ᶠ z in near atTop (fun _ => b.spot a) (fun _ => 1), _
    rw [near_const]
    filter_upwards [agree hb ha] with z hz
    exact congrArg (· - _) hz
  obtain ⟨C, hC, h⟩ := he.bound
  rw [near_const] at h
  suffices h' : ∀ᶠ z in atTop ×ˢ 𝓝 (b.spot a),
      CBound 2 (b.labels a z.1 - (b.site 0).plaque a) z.2 (C * b.τ z.1) from
    (on_patch h').mono fun _ hr => ⟨C, hr⟩
  filter_upwards [h, tendsto_fst.eventually ((shrink_scale hb).eventually (ge_mem_nhds one_pos))]
    with z hz hτ
  apply ((cScaled_one.mp hz).of_le (by decide)).mono
  rw [abs_of_pos (pow_pos (b.tau_pos z.1) 3)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (b.tau_pos z.1).le hτ (by decide)) hC.le

/-! ## Power-width estimates -/

private abbrev cost (k : Knobs) := 0.00001 * k.A

include hb in
private lemma from_power {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
    [CompleteSpace Y] {s : ℕ → Set (Loc D.d)} {f : ℕ → Loc D.d → Y}
    (h : Wing.Power b.P b.H s f) :
    ∀ᶠ n in atTop, ∀ x ∈ s (b.i n),
      ABound (size n (-(cost b.k))) (f (b.i n)) x (size n (cost b.k)) := by
  obtain ⟨d, hd, C, hC, h⟩ := h.est.bound
  have gap : route b.k < cost b.k :=
    (hb.budget.short.trans hb.budget.compact_loss).trans hb.budget.terminal
  filter_upwards [hb.depth.tendsto.eventually (eventually_wide.mp h),
      size_gap (neg_lt_neg gap) (1 / d), size_gap gap C]
    with n hn hd' hc'
  have hw := hb.width hb.budget.wing n
  have rd : size n (-(cost b.k)) ≤ d * b.τ n ^ b.H := by
    rw [one_div, ← div_eq_inv_mul] at hd'
    exact (div_le_iff₀' hd).mp (hd'.le.trans hw)
  intro x hx
  apply ((hn x hx).shrink rd).mono
  rw [abs_of_pos (inv_pos.mpr ((size_pos _ _).trans_le hw))]
  apply le_trans _ hc'.le
  apply mul_le_mul_of_nonneg_left _ hC.le
  simpa only [one_div, size_neg, inv_inv] using one_div_le_one_div_of_le (size_pos _ _) hw

private lemma cauchy {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) {f : X → ℝ} {x : X}
    (h : ABound (size n (-c)) f x (size n c)) :
    CBound 2 f x (4 * size n (c + c + c)) := by
  have h := h.cScaled (size_pos _ _) 2
  refine ⟨h.contDiffAt, fun j hj => ?_⟩
  have hr : 1 ≤ size n c := (size_zero n).symm.trans_le (size_mono n hc)
  have hb := h.bound j hj
  rw [abs_of_pos (size_pos _ _), size_neg, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (pow_pos (size_pos _ _) _)] at hb
  norm_num at hb
  apply hb.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hj) (size_pos _ _).le).trans ?_
  simp only [sq, size, Real.rpow_add (pow_pos zero_lt_two n), mul_assoc, le_refl]

include hb ha in
private lemma turn :
    ∀ᶠ r in small a, ∀ᶠ n in atTop, ∀ x ∈ (b.site r).patch a,
      CBound 2 (fun y => ((b.site r).read a n y).2) x (size n (0.0001 * b.k.A)) := by
  obtain ⟨d, hd, -, hp, -⟩ := (hyper hb ha).longitude
  have hA : 0 < b.k.A := b.k.lo_pos _
  have hc : 0 ≤ cost b.k := mul_nonneg (by norm_num) hA.le
  have gap : cost b.k + cost b.k + cost b.k < 0.0001 * b.k.A := by
    unfold cost
    linarith only [hA]
  filter_upwards [shrink (closedBall_mem_nhds (b.spot a) hd) a] with r hr
  filter_upwards [from_power hb hp, size_gap gap 4] with n hn hg
  intro x hx
  rw [longitude ha]
  exact (cauchy hc n (hn _ (hr hx))).mono hg.le

include hb ha in
private lemma predict :
    ∀ᶠ r in small a, ∀ {ι : Type} {C : Ctx ι} {n : ι → ℕ} {x : ι → Loc D.d},
      Runs .nc C n → C.Poly n → RunsR .nc C x → Tendsto n C.l atTop →
      (∀ᶠ i in C.l, x i ∈ (b.site r).patch a) →
      RunsR .nc C (fun i => (b.site r).read a (n i) (x i)) := by
  obtain ⟨d, hd, -, hp, -⟩ := (hyper hb ha).longitude
  obtain ⟨m, hf⟩ := hp.fast
  obtain ⟨e, he, k, hg⟩ := (hyper hb ha).label.fast
  filter_upwards [shrink (closedBall_mem_nhds (b.spot a) hd) a,
    shrink (closedBall_mem_nhds (b.spot a) he) a,
    on_patch (p := fun n y => b.labels a n y = b.finite a n (y.1, b.root n y.2))
      (agree hb ha)] with r hrd hre ha'
  intro ι C n x hn pn hx tn mx
  obtain ⟨hi, pi, -⟩ := hb.depth.predict hn pn
  have ti := hb.depth.tendsto.comp tn
  have fy := hf hi pi hx ((ti.eventually (eventually_ge_atTop m)).and
    (mx.mono fun i h => hrd h))
  have gy := hg hi pi hx ((ti.eventually (eventually_ge_atTop k)).and
    (mx.mono fun i h => hre h))
  apply (gy.pair fy).congr
  filter_upwards [tn.eventually ha', mx] with i hi hm
  exact (Prod.ext (hi _ hm) (congrFun (longitude ha r (n i)) _)).symm

/-! ## Travel and continuation -/

private lemma trip_start (r : Access D.d → ℝ) (n : ℕ) :
    ((b.site r).trip a n).start a.recv = b.anchor n := by
  unfold TerminalSite.trip
  cases a.recv <;> rfl

private lemma trip_finish (r : Access D.d → ℝ) (n : ℕ) :
    ((b.site r).trip a n).finish a.recv = .base D.d a.chart.cut := by
  unfold TerminalSite.trip
  cases a.recv <;> rfl

include hb ha

private lemma slot :
    ∀ᶠ r in small a, ∃ v,
      SlotSpec b.k (cost b.k) b.S.idx b.W (fun _ => epochCrossing b.S.idx a.chart.cut)
        ((b.site r).wingMove a) v := by
  obtain ⟨d, hd, ht, -⟩ := (hb.wings.continuation (hyper hb ha).patch).travel
  filter_upwards [shrink (closedBall_mem_nhds (b.spot a) hd) a] with r hr
  let dom := fun n => (b.site r).start a n '' (b.site r).patch a
  have rt : Compact.Routed (route b.k) ((b.site r).trip a) a.recv dom := by
    rw [trip ha]
    exact hb.route_further ht (.of_forall fun _ => image_mono hr)
  obtain ⟨v, hv⟩ := (hb.slots.short rt).slot b.S.idx dom
    (.of_forall fun _ => self_subset_thickening (size_pos _ _) _)
  simp only [trip_start, trip_finish, hb.crossing.anchor_base] at hv
  exact ⟨v, hv.weaken hb.budget.terminal.le⟩

private lemma wing_est :
    ∀ᶠ r in small a, ∀ᶠ n in atTop, ∀ x ∈ (b.site r).patch a,
      ABound (size n (-0.00001 * b.k.A)) ((b.site r).wingOut a n)
        ((b.site r).start a n x) (size n (cost b.k)) := by
  obtain ⟨d, hd, ht, -⟩ := (hb.wings.continuation (hyper hb ha).patch).travel
  filter_upwards [shrink (closedBall_mem_nhds (b.spot a) hd) a] with r hr
  filter_upwards [from_power hb ht.read] with n hn
  intro x hx
  have eq : (b.site r).wingOut a n = Wing.read (b.wingsTrip a) a.recv (b.i n) := by
    calc
      _ = Wing.read ((b.site r).trip a) a.recv n := by
        unfold Wing.read
        rw [trip_finish]
        rfl
      _ = _ := by rw [trip ha]; rfl
  rw [neg_mul, eq]
  apply hn
  exact self_subset_thickening (pow_pos (b.tau_pos n) _) _ ⟨x, hr hx, rfl⟩

private lemma continued :
    ∀ᶠ r in small a, let t := b.site r
      ∃ J, IsCompact J ∧ J ⊆ a.chart.source ∧
        ∀ᶠ n in atTop, ∀ x ∈ t.patch a,
          x.1 ∈ t.plant.patch ∧
          (x.2.1, t.τ n • x.2.2) ∈ t.plant.band (t.leg a.out) (t.depth n) ∧
          (t.trip a n).Hit a.recv (t.start a n x) ((t.wing a n).eval (t.start a n x)) ∧
          (t.wing a n).eval (t.start a n x) ∈ J := by
  have hyp := hyper hb ha
  obtain ⟨d, hd, ht, -, he⟩ := (hb.wings.continuation hyp.patch).travel
  obtain ⟨e, he', -, -, J, hJ, sub, h⟩ := hyp.longitude
  filter_upwards [shrink (closedBall_mem_nhds (b.spot a) hd) a,
    shrink (closedBall_mem_nhds (b.spot a) he') a] with r hr hr'
  refine ⟨J, hJ, sub, ?_⟩
  filter_upwards [hb.depth.tendsto.eventually he, hb.depth.tendsto.eventually h,
    hb.depth.tendsto.eventually (eventually_wide.mp ht.service.safe.hit)] with n he h hhit
  intro x hx
  obtain ⟨ha', eq⟩ := he x (hr hx)
  unfold TerminalSite.wing
  rw [trip ha]
  refine ⟨ha'.1.1, ?_, hhit _ ?_, ?_⟩
  · obtain ⟨y, hy, ey⟩ := ha'.1.2
    let t := b.site r
    have e : y = (x.2.1, t.τ n • x.2.2) := (t.leg a.out).word.act_injective ey
    exact e ▸ hy
  · exact self_subset_thickening (pow_pos (b.tau_pos n) _) _ ⟨x, hr hx, rfl⟩
  · exact eq.symm ▸ h x (hr' hx)

/-! ## Booking -/

private lemma booking :
    ∀ᶠ r in small a, (b.site r).PatchSpec a b.k ∧
      (b.site r).WingSpec a b.S.idx b.k b.W := by
  have pos : ∀ᶠ r in small a, 0 < r a := ⟨Ioi 0, self_mem_nhdsWithin, Subset.rfl⟩
  filter_upwards [pos, continued hb ha, plaque hb ha, close hb ha, turn hb ha,
    predict hb ha, slot hb ha, wing_est hb ha, on_label hb ha, on_axis hb ha]
    with r hr hc hp hd ht hf hs he hl ha'
  obtain ⟨J, hJ, sub, h⟩ := hc
  refine ⟨⟨hr, (hb.roots D.hd hb.plant).accessAxis ha, ?_, hp, hd, ht, hf⟩,
    hs, ⟨J, hJ, sub, ?_⟩, he, hl, ha'⟩
  · filter_upwards [h] with n hn
    intro x hx
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hn x hx
    exact ⟨h₁, h₂, h₃, sub h₄⟩
  · exact h.mono fun _ hn x hx => (hn x hx).2.2.2

omit ha

/-- Reserve terminal patches for both terminals and all accesses. -/
public lemma Valid.terminals : b.Terminals := by
  obtain ⟨r, h⟩ := choose_small (p := fun a r => a.Valid b.P →
      (b.site r).PatchSpec a b.k ∧ (b.site r).WingSpec a b.S.idx b.k b.W)
    (fun _ => eventually_all.mpr fun ha => booking hb ha)
  refine ⟨r, ⟨hb.mass, ⟨b.P.M, .of_forall hb.depth.scale⟩, fun f => hb.leg (term_out hb f),
      fun f => interior_subset (hb.res.leg_dom _), ?_, fun a ha => (h a ha).1⟩,
    fun a ha => (h a ha).2⟩
  intro f
  refine ⟨E.score.origin (b.term f) - b.band f, fun z => ⟨?_, hb.res.leg_K _ _⟩⟩
  exact (hb.res.leg_act _ _).trans (Prod.ext rfl (add_zero _))

end Batch
end OAI.MathematicalPhysics.NewtonianGravity.Three.Lab
