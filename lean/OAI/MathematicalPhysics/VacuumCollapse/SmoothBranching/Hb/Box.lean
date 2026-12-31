module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Basic tools for the box

Elementary lemmas for coordinates, dynamics and convergence at a cell.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology
open Bichar hiding Phase
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Ends -/

namespace End

def other : End → End
  | .stable => .unstable
  | .unstable => .stable

def towards : End → Filter ℤ
  | .stable => atTop
  | .unstable => atBot

instance (s : End) : s.towards.NeBot := by
  cases s <;> unfold towards <;> infer_instance

def later (s : End) (i j : ℤ) : Prop := signed s i ≤ signed s j

lemma stable_later {i j} : stable.later i j ↔ i ≤ j := by
  simp [later, signed]

lemma unstable_later {i j} : unstable.later i j ↔ j ≤ i := by
  simp [later, signed]

lemma later_self (s : End) (i : ℤ) : s.later i i := le_rfl

lemma later.trans {s : End} {i j k} (h : s.later i j) (h' : s.later j k) : s.later i k :=
  le_trans h h'

lemma eventually_later (s : End) (i : ℤ) : ∀ᶠ j in s.towards, s.later i j := by
  cases s
  · simpa only [stable_later, towards] using eventually_ge_atTop i
  · simpa only [unstable_later, towards] using eventually_le_atBot i

lemma eventually_towards {s : End} {P : ℤ → Prop} :
    (∀ᶠ j in s.towards, P j) ↔ ∃ i, ∀ j, s.later i j → P j := by
  cases s
  · simp only [towards, eventually_atTop, stable_later]
  · simp only [towards, eventually_atBot, unstable_later]

def reach : End → ℤ → ℕ → ℤ
  | .stable, i, n => i + n
  | .unstable, i, n => i - n

variable (s : End) (i : ℤ)

@[simp] lemma reach_zero : s.reach i 0 = i := by
  cases s <;> simp [reach]

lemma reach_add (m n) : s.reach i (m + n) = s.reach (s.reach i m) n := by
  cases s <;> simp only [reach, Nat.cast_add] <;> omega

lemma later_reach (n) : s.later i (s.reach i n) := by
  cases s <;> simp only [reach, stable_later, unstable_later] <;> omega

lemma reach_mono {m n : ℕ} : s.later (s.reach i m) (s.reach i n) ↔ m ≤ n := by
  cases s <;> simp only [reach, stable_later, unstable_later] <;> omega

lemma later.exists_reach {s : End} {i j} (h : s.later i j) : ∃ n, j = s.reach i n := by
  cases s
  · rw [stable_later] at h
    exact ⟨(j-i).toNat, by rw [reach]; omega⟩
  · rw [unstable_later] at h
    exact ⟨(i-j).toNat, by rw [reach]; omega⟩

lemma map_reach : map (s.reach i) atTop = s.towards := by
  apply Filter.ext
  intro p
  rw [mem_map, mem_atTop_sets, ← eventually_mem_set, eventually_towards]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨s.reach i n, fun j hj => ?_⟩
    obtain ⟨m,rfl⟩ := ((s.later_reach i n).trans hj).exists_reach
    exact h m ((s.reach_mono i).mp hj)
  · rintro ⟨j,h⟩
    obtain ⟨k,hk,hjk⟩ := ((s.eventually_later i).and (s.eventually_later j)).exists
    obtain ⟨n,rfl⟩ := hk.exists_reach
    exact ⟨n, fun m hm => h _ (hjk.trans ((s.reach_mono i).mpr hm))⟩

lemma signed_reach (n) : signed s (s.reach i n) = signed s i + n := by
  cases s <;> simp [signed, reach, sub_eq_add_neg, add_comm]

lemma tendsto_signed : Tendsto (fun j : ℤ => signed s j) s.towards atTop := by
  rw [← s.map_reach 0, tendsto_map'_iff]
  have h : signed s 0 = 0 := by cases s <;> simp [signed]
  simpa only [Function.comp_def, signed_reach, Int.cast_zero, h, zero_add]
    using tendsto_natCast_atTop_atTop (R := ℝ)

end End

@[simp] lemma signed_zero (s) : signed s 0 = 0 := by cases s <;> simp [signed]
@[simp] lemma abs_signed (s a) : |signed s a| = |a| := by cases s <;> simp [signed]

lemma continuous_signed (s) : Continuous (signed s) := by
  cases s
  · exact continuous_id
  · exact continuous_id.neg

/-! ## Wing coordinates -/

lemma norm_bp (a p q) : ‖bp a p q‖ = max (max |a| ‖p‖) ‖q‖ := rfl

@[simp] lemma norm_wing (s a v) : ‖wing s a v‖ = max |a| ‖v‖ := by
  cases s
  · rw [wing, norm_bp, norm_zero, max_eq_left (le_max_of_le_right (norm_nonneg v))]
  · rw [wing, norm_bp, norm_zero, max_eq_left (abs_nonneg a)]

@[simp] lemma side_wing (s a v) : side s (wing s a v) = v := by cases s <;> rfl

@[simp] lemma fst_wing (s a v) : (wing s a v).1.1 = a := by cases s <;> rfl

lemma wing_zero (s a) : wing s a 0 = axis a := by cases s <;> rfl

@[simp] lemma norm_axis (a) : ‖axis a‖ = |a| := by
  rw [← wing_zero .stable a, norm_wing, norm_zero, max_eq_left (abs_nonneg _)]

namespace End

open ContinuousLinearMap

variable (s : End)

def embed : Wing →L[ℝ] BP :=
  let L : End → Wing →L[ℝ] BP
    | .stable => inl ..
    | .unstable => ((fst ..).prod 0).prod (snd ..)
  (L s).copy (fun x => wing s x.1 x.2) (by cases s <;> rfl)

def project : BP →L[ℝ] Wing :=
  let L : End → BP →L[ℝ] Wing
    | .stable => fst ..
    | .unstable => ((fst ..).comp (fst ..)).prod (snd ..)
  (L s).copy (fun x => (x.1.1, side s x)) (by cases s <;> rfl)

lemma embed_apply (x) : s.embed x = wing s x.1 x.2 := rfl

lemma project_apply (x) : s.project x = (x.1.1, side s x) := rfl

@[simp] lemma norm_embed (x) : ‖s.embed x‖ = ‖x‖ := norm_wing ..

@[simp] lemma project_embed (x) : s.project (s.embed x) = x := by cases s <;> rfl

lemma norm_project_le (u) : ‖s.project u‖ ≤ ‖u‖ := by
  cases s
  · exact norm_fst_le u
  · exact max_le ((norm_fst_le u.1).trans (norm_fst_le u)) (norm_snd_le u)

lemma embed_project_iff (u) : s.embed (s.project u) = u ↔ side s.other u = 0 := by
  obtain ⟨⟨a,p⟩,q⟩ := u
  cases s <;> simp [embed_apply, project_apply, wing, bp, side, other, eq_comm]

end End

lemma bp_dist (u v : BP) :
    dist u v = max (max |u.1.1-v.1.1| (dist u.1.2 v.1.2)) (dist u.2 v.2) := rfl

def axisL : ℝ →L[ℝ] BP :=
  End.stable.embed.comp (ContinuousLinearMap.inl ..)

lemma axisL_apply (a) : axisL a = axis a := rfl

/-! ## Chart properties -/

namespace Valid
variable {w : Window} {G : Datum} {c : Chart}
variable (h : Valid w G c)
include h

lemma step_wing {s : End} {x} (hx : ‖x‖ ≤ w.r) :
    c.step (s.embed x) = s.embed (c.f x.1, side s (c.step (s.embed x))) :=
  h.wings.next (show ‖s.embed x‖ ≤ w.r by rwa [End.norm_embed])

lemma step_axis {a} (ha : |a| ≤ w.r) : c.step (axis a) = axis (c.f a) := by
  have step (s : End) : c.step (axis a) = wing s (c.f a) (side s (c.step (axis a))) := by
    rw [← wing_zero s]
    exact h.wings.next (by rwa [wing_zero, norm_axis])
  have hfst := congrArg Prod.fst (step .unstable)
  have hsnd := congrArg Prod.snd (step .stable)
  exact Prod.ext hfst hsnd

lemma step_zero : c.step 0 = axis c.d :=
  h.step_axis (a := 0) (by simpa using h.pos.le)

lemma step_axis_cd {a} (ha : |a| ≤ w.r) : ContDiffAt ℝ 5 (fun t => c.step (axis t)) a :=
  (h.reg.cd_step (axis a) (by rwa [norm_axis])).comp a axisL.contDiff.contDiffAt

lemma cd_f {a} (ha : |a| ≤ w.r) : ContDiffAt ℝ 5 c.f a :=
  (h.step_axis_cd ha).fst.fst

lemma deriv_f_pos {a} (ha : |a| ≤ w.r) : 0 < deriv c.f a :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h.dynamics.parabola ha).1

lemma diffOn_f : DifferentiableOn ℝ c.f (Icc (-w.r) w.r) :=
  fun _ hx => ((h.cd_f (abs_le.mpr hx)).differentiableAt (by decide)).differentiableWithinAt

lemma f_mono : StrictMonoOn c.f (Icc (-w.r) w.r) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..) h.diffOn_f.continuousOn
    fun _ hx => h.deriv_f_pos (abs_le.mpr (mem_Icc.mp (interior_subset hx)))

lemma deriv_f_anti : StrictAntiOn (deriv c.f) (Icc (-w.r) w.r) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) ?_ fun _ hx =>
    lt_of_le_of_lt (h.dynamics.parabola (abs_le.mpr (mem_Icc.mp (interior_subset hx)))).2
      (by norm_num)
  intro x hx
  exact (((h.cd_f (abs_le.mpr hx)).continuousAt_fderiv (by decide)).clm_apply
    continuousAt_const).continuousWithinAt

lemma f_tangents {a b : ℝ} (ha : a ∈ Icc (-w.r) w.r)
    (hb : b ∈ Icc (-w.r) w.r) (hab : a < b) :
    (c.f b - c.f a) / (b - a) ∈ Ioo (deriv c.f b) (deriv c.f a) := by
  have hg := Icc_subset_Icc ha.1 hb.2
  have hg' := Ioo_subset_Icc_self.trans hg
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope _ hab
    (h.diffOn_f.continuousOn.mono hg) (h.diffOn_f.mono hg')
  rw [← he]
  exact ⟨h.deriv_f_anti (hg' hx) hb hx.2, h.deriv_f_anti ha (hg' hx) hx.1⟩

lemma zero_Icc : (0 : ℝ) ∈ Icc (-w.r) w.r := ⟨neg_nonpos.mpr h.pos.le, h.pos.le⟩

lemma f_lt {a} (ha : |a| ≤ w.r) (hne : a ≠ 0) : c.f a < c.d + a := by
  change _ < c.f 0 + a
  rcases hne.lt_or_gt with ha'|ha'
  · have hl := (h.f_tangents (abs_le.mp ha) h.zero_Icc ha').1
    rw [h.dynamics.linear, lt_div_iff₀ (sub_pos.mpr ha')] at hl
    linarith only [hl]
  · have hl := (h.f_tangents h.zero_Icc (abs_le.mp ha) ha').2
    rw [h.dynamics.linear, div_lt_iff₀ (sub_pos.mpr ha')] at hl
    linarith only [hl]

lemma f_le {a} (ha : |a| ≤ w.r) : c.f a ≤ c.d + a := by
  rcases eq_or_ne a 0 with rfl|hne
  · exact le_of_eq (add_zero _).symm
  exact (h.f_lt ha hne).le

lemma deriv_clock_pos {s D a} (ha : w.onClock s D a) :
    0 < deriv (c.clock s D) a := by
  apply pos_of_mul_pos_right _ (add_nonneg (sq_nonneg a) (sq_nonneg D))
  exact lt_of_lt_of_le (by norm_num) (h.clock.slope ha).1

lemma clock_mono (s D) : StrictMonoOn (c.clock s D) {a | w.onClock s D a} := by
  suffices ho : Set.OrdConnected {a | w.onClock s D a} from
    strictMonoOn_of_deriv_pos ho.convex
      (fun _ hx => (h.reg.cd_clock hx).continuousAt.continuousWithinAt)
      fun _ hx => h.deriv_clock_pos (by have hx' := interior_subset hx; exact hx')
  constructor
  intro x hx y hy z hz
  refine ⟨hx.1, abs_le.mpr ⟨(abs_le.mp hx.2.1).1.trans hz.1,
    hz.2.trans (abs_le.mp hy.2.1).2⟩, ?_⟩
  cases s
  · exact hx.2.2.imp_right fun h => h.trans_le hz.1
  · exact hy.2.2.imp_right fun h => h.trans_le (neg_le_neg hz.2)

lemma stable_bound {u} (hu : ‖u‖ ≤ w.r) : ‖(c.step u).1.2‖ ≤ ‖u.1.2‖ := by
  obtain ⟨μ,hμ,g⟩ := h.dynamics.transverse
  exact (g u hu).1.trans (mul_le_of_le_one_left (norm_nonneg _) hμ.2.le)

lemma unstable_bound {u} (hu : ‖u‖ ≤ w.r) : ‖u.2‖ ≤ ‖(c.step u).2‖ := by
  obtain ⟨μ,hμ,g⟩ := h.dynamics.transverse
  exact (g u hu).2.trans (mul_le_of_le_one_left (norm_nonneg _) hμ.2.le)

end Valid

/-! ## Convergence in boxes

Sometimes one has box convergence without controlling clocks. (Also the control on
clocks in `TendsCellAt` is meant for using a single chosen detuning sequence, and not
necessarily stable under reindexing.)
-/

/-- Convergence without clocks or parameters. -/
structure TendsBox (m : ℕ) {ι : Type} (l : Filter ι) (C : ι → Cell) (c : Cell) : Prop where
  fixed : ∀ᶠ i in l, (C i).win = c.win ∧ (C i).face = c.face
  coords : ∀ x ∈ c.win.domain, TendsCAt m l (fun i => (C i).chart.coords) c.chart.coords x
  ray : ∀ u, ‖u‖ ≤ c.win.outer → TendsCAt m l (fun i => (C i).chart.ray) c.chart.ray u
  step : ∀ u, ‖u‖ ≤ c.win.r → TendsCAt m l (fun i => (C i).chart.step) c.chart.step u
  gauge : ∀ u, ‖u‖ ≤ c.win.outer → TendsCAt m l (fun i => (C i).chart.gauge) c.chart.gauge u

namespace TendsBox

variable {m : ℕ} {ι : Type} {l : Filter ι} {C : ι → Cell} {c : Cell}

lemma of_le (h : TendsBox m l C c) {k : ℕ} (hk : k ≤ m) :
    TendsBox k l C c := by
  have hk' : (k : ℕ∞ω) ≤ m := Nat.cast_le.mpr hk
  exact ⟨h.fixed, fun _ hx => (h.coords _ hx).of_le hk', fun _ hu => (h.ray _ hu).of_le hk',
    fun _ hu => (h.step _ hu).of_le hk', fun _ hu => (h.gauge _ hu).of_le hk'⟩

lemma reindex (h : TendsBox m l C c) {κ : Type} {l' : Filter κ} {f : κ → ι}
    (hf : Tendsto f l' l) :
    TendsBox m l' (fun j => C (f j)) c :=
  ⟨hf.eventually h.fixed, fun _ hx => (h.coords _ hx).reindex hf,
    fun _ hu => (h.ray _ hu).reindex hf, fun _ hu => (h.step _ hu).reindex hf,
    fun _ hu => (h.gauge _ hu).reindex hf⟩

end TendsBox

lemma Cell.Valid.tendsBox {c p g} (hc : Cell.Valid c p g) {ι : Type} {l : Filter ι} :
    TendsBox 5 l (fun _ => c) c :=
  ⟨Eventually.of_forall fun _ => ⟨rfl,rfl⟩,
    fun _ hx => (hc.chart.reg.cd_coords _ hx).tendsCAt,
    fun _ hu => (hc.chart.reg.cd_ray _ hu).tendsCAt,
    fun _ hu => (hc.chart.reg.cd_step _ hu).tendsCAt,
    fun _ hu => (hc.chart.reg.cd_gauge _ hu).tendsCAt⟩

section

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {m : ℕ} {w : Window} {l : Filter ι}

namespace TendsChartAt

variable {C : ι → E → Chart} {C₀ : E → Chart}

lemma of_le {e} (h : TendsChartAt m w l C C₀ e) {k : ℕ} (hk : k ≤ m) :
    TendsChartAt k w l C C₀ e := by
  have hk' : (k : ℕ∞ω) ≤ m := Nat.cast_le.mpr hk
  exact ⟨fun _ hx => (h.coords _ hx).of_le hk', fun _ hu => (h.ray _ hu).of_le hk',
    fun _ hu => (h.step _ hu).of_le hk', fun _ hu => (h.gauge _ hu).of_le hk',
    fun h₁ h₂ h₃ h₄ => (h.clock h₁ h₂ h₃ h₄).of_le hk'⟩

lemma precomp {f : ι → F → E} {f₀ : F → E} {x}
    (h : TendsChartAt m w l C C₀ (f₀ x)) (hf : TendsCAt m l f f₀ x) :
    TendsChartAt m w l (fun i y => C i (f i y)) (fun y => C₀ (f₀ y)) x :=
  ⟨fun _ hx => (hf.fst'.prodMk tendsCAt_snd).andThen (h.coords _ hx),
    fun _ hu => (hf.fst'.prodMk tendsCAt_snd).andThen (h.ray _ hu),
    fun _ hu => (hf.fst'.prodMk tendsCAt_snd).andThen (h.step _ hu),
    fun _ hu => (hf.fst'.prodMk tendsCAt_snd).andThen (h.gauge _ hu),
    fun h₁ h₂ h₃ h₄ => (hf.fst'.prodMk tendsCAt_snd).andThen (h.clock h₁ h₂ h₃ h₄)⟩

end TendsChartAt

namespace TendsCellAt

variable {C : ι → E → Cell} {C₀ : E → Cell} {e : E}

lemma of_le (h : TendsCellAt m l C C₀ e) {k : ℕ} (hk : k ≤ m) :
    TendsCellAt k l C C₀ e :=
  ⟨h.fixed, h.eventually_fixed, h.chart.of_le hk⟩

lemma precomp {f : ι → F → E} {f₀ : F → E} {x}
    (h : TendsCellAt m l C C₀ (f₀ x)) (hf : TendsCAt m l f f₀ x) :
    TendsCellAt m l (fun i y => C i (f i y)) (fun y => C₀ (f₀ y)) x :=
  ⟨hf.contDiffAt.continuousAt.eventually h.fixed,
    (tendsto_fst.prodMk hf.tendsto).eventually h.eventually_fixed, h.chart.precomp hf⟩

lemma box (h : TendsCellAt m l C C₀ e) :
    TendsBox m (l ×ˢ 𝓝 e) (fun y => C y.1 y.2) (C₀ e) :=
  ⟨h.eventually_fixed,
    fun _ hx => ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
      ((h.chart.coords _ hx).reindex tendsto_fst),
    fun _ hu => ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
      ((h.chart.ray _ hu).reindex tendsto_fst),
    fun _ hu => ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
      ((h.chart.step _ hu).reindex tendsto_fst),
    fun _ hu => ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
      ((h.chart.gauge _ hu).reindex tendsto_fst)⟩

lemma boxAt (h : TendsCellAt m l C C₀ e) :
    TendsBox m l (fun i => C i e) (C₀ e) :=
  h.box.reindex (tendsto_id.prodMk tendsto_const_nhds)

lemma box₀ (h : TendsCellAt m l C C₀ e) :
    TendsBox m (𝓝 e) C₀ (C₀ e) :=
  ⟨h.fixed,
    fun _ hx => ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
      (h.chart.coords _ hx).contDiffAt.tendsCAt,
    fun _ hu => ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
      (h.chart.ray _ hu).contDiffAt.tendsCAt,
    fun _ hu => ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
      (h.chart.step _ hu).contDiffAt.tendsCAt,
    fun _ hu => ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
      (h.chart.gauge _ hu).contDiffAt.tendsCAt⟩

end TendsCellAt

/-! ### Blocks and exponent -/

lemma TendsChartAt.d {C : ι → E → Chart} {C₀ : E → Chart} {e}
    (h : TendsChartAt m w l C C₀ e) (hr : 0 ≤ w.r) :
    TendsCAt m l (fun i y => (C i y).d) (fun y => (C₀ y).d) e :=
  let hz : TendsCAt m l (fun _ _ => (0 : BP)) (fun _ => 0) e :=
    contDiffAt_const.tendsCAt
  ((tendsCAt_id.prodMk hz).andThen (h.step 0 (by simpa))).fst.fst

lemma Hyperbolic.unstable_det {b} (h : Hyperbolic b) : b.2.det ≠ 0 := by
  let L : Module.End ℝ Side := b.2.toLinearMap
  have hu : IsUnit L := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change b.2 x = 0 at hx
    by_contra hne
    have := h.unstable x hne
    rw [hx, norm_zero] at this
    exact (norm_nonneg x).not_gt this
  exact (hu.map LinearMap.det).ne_zero

lemma cd_det [FiniteDimensional ℝ E] {n : ℕ∞ω} :
    ContDiff ℝ n (fun M : E →L[ℝ] E => M.det) := by
  let b := Module.finBasis ℝ E
  let L := LinearMap.toContinuousLinearMap
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
  have h : (fun M : E →L[ℝ] E => M.det) = Matrix.det ∘ L :=
    funext fun M => (LinearMap.det_toMatrix b M.toLinearMap).symm
  rw [h]
  exact contDiff_det.comp L.contDiff

lemma Hyperbolic.cd_exponent {b} (h : Hyperbolic b) {n : ℕ∞ω} :
    ContDiffAt ℝ n exponent b := by
  unfold exponent
  simp only [Real.log_abs]
  exact ((cd_det.comp contDiff_snd).contDiffAt.log h.unstable_det).div_const _

private lemma blocks_of_step {n : ℕ}
    {C : ι → E → Chart} {C₀ : E → Chart} {e}
    (h : TendsCAt m l (fun i z => (C i z.1).step z.2)
      (fun z => (C₀ z.1).step z.2) (e,0))
    (hn : n + 1 ≤ m) :
    TendsCAt n l (fun i y => (C i y).blocks) (fun y => (C₀ y).blocks) e := by
  have hn' : (n : ℕ∞ω) + 1 ≤ m := by exact_mod_cast hn
  let k (s : End) := s.embed.comp (ContinuousLinearMap.inr ℝ ℝ Side)
  have wingStep (s : End) : TendsCAt m l (fun i (z : E × Side) => (C i z.1).step (k s z.2))
      (fun z => (C₀ z.1).step (k s z.2)) (e,0) := by
    have hw : TendsCAt m l (fun i z => (C i z.1).step z.2)
        (fun z => (C₀ z.1).step z.2) (e, k s 0) := by simpa
    exact ((tendsCAt_id (x := (e, (0 : Side)))).fst.prodMk
      (tendsCAt_snd.post (k s).contDiff.contDiffAt)).andThen hw
  let h₁ := (wingStep .stable).fst.snd
  let h₂ := (wingStep .unstable).snd
  let both := (h₁.fderiv2 hn').prodMk (h₂.fderiv2 hn')
  exact (tendsCAt_id.prodMk contDiffAt_const.tendsCAt).andThen both

lemma TendsChartAt.blocks {n : ℕ} {C : ι → E → Chart} {C₀ : E → Chart} {e}
    (h : TendsChartAt m w l C C₀ e) (hr : 0 ≤ w.r) (hn : n + 1 ≤ m) :
    TendsCAt n l (fun i y => (C i y).blocks) (fun y => (C₀ y).blocks) e :=
  blocks_of_step (h.step 0 (by simpa)) hn

lemma TendsChartAt.exponent {n : ℕ} {C : ι → E → Chart} {C₀ : E → Chart} {e} {G : Datum}
    (h : TendsChartAt m w l C C₀ e) (h₀ : Valid w G (C₀ e)) (hn : n + 1 ≤ m) :
    TendsCAt n l (fun i y => (C i y).exponent) (fun y => (C₀ y).exponent) e :=
  (h.blocks h₀.pos.le hn).post h₀.dynamics.hyper.cd_exponent

lemma TendsBox.blocks {C : ι → Cell} {c : Cell}
    (h : TendsBox m l C c) (hr : 0 ≤ c.win.r) (hm : 1 ≤ m) :
    Tendsto (fun i => (C i).chart.blocks) l (𝓝 c.chart.blocks) := by
  have hu := blocks_of_step (C := fun i _ => (C i).chart) (C₀ := fun _ => c.chart)
    (e := (0 : ℝ)) ((h.step 0 (by simpa)).snd') (n := 0) hm
  exact hu.tendsto_apply tendsto_const_nhds

end

/-! ## Addresses -/

namespace Address

lemma tendsto_iff {ι : Type*} {l : Filter ι} {A : ι → Address} {a} :
    Tendsto A l (𝓝 a) ↔ (∀ᶠ j in l, (A j).i = a.i) ∧ Tendsto (fun j => (A j).x) l (𝓝 a.x) := by
  have hm : IsInducing (fun b : Address => (b.i,b.x)) := IsInducing.induced _
  rw [hm.tendsto_nhds_iff]
  have he : ∀ᶠ z in 𝓝 a.i, z = a.i := by simp
  exact ⟨fun h => ⟨h.fst_nhds.eventually he, h.snd_nhds⟩,
    fun h => (tendsto_nhds_of_eventually_eq h.1).prodMk_nhds h.2⟩

lemma same_seam (a : Address) : ∀ᶠ b in 𝓝 a, b.i = a.i := (tendsto_iff.mp tendsto_id).1

lemma continuous_x : Continuous x :=
  continuous_iff_continuousAt.mpr fun _ => (tendsto_iff.mp tendsto_id).2

lemma continuous_mk (i : ℤ) : Continuous (mk i) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_iff.mpr ⟨.of_forall fun _ => rfl, tendsto_id⟩

lemma eventually_iff {R : Address → Prop} {a} :
    (∀ᶠ b in 𝓝 a, R b) ↔ ∀ᶠ x in 𝓝 a.x, R (mk a.i x) := by
  constructor
  · exact ((continuous_mk a.i).tendsto a.x).eventually
  · intro h
    filter_upwards [(continuous_x.tendsto a).eventually h, a.same_seam] with b hb he
    rwa [← he] at hb

variable {a : Address} {c : Cell} {p : ℝ} {g : Met} {s : End}

lemma event_time : a.event c p g s 0 = a.x.1 := rfl

lemma Valid.stays (h : a.Valid c p g s) : a.Stays c p g s := ⟨h.good, h.sign.le⟩

lemma Good.bound_fst (h : a.Good c p g s) : |a.x.2.1| < c.win.r :=
  lt_of_le_of_lt (norm_fst_le a.x.2) h.bound

lemma Good.bound_snd (h : a.Good c p g s) : ‖a.x.2.2‖ < c.win.r :=
  lt_of_le_of_lt (norm_snd_le _) h.bound

lemma Valid.onClock (h : a.Valid c p g s) {D} (hD : D ∈ Icc 0 c.win.bound) :
    c.win.onClock s D a.x.2.1 :=
  ⟨hD, h.good.bound_fst.le, .inr h.sign⟩

lemma Valid.value_eq_iff (ha : a.Valid c p g s) {b : Address} (hb : b.Valid c p g s)
    (hc : c.Valid p g) (he : a.i = b.i) {D} (hD : D ∈ Icc 0 c.win.bound) :
    a.value c p s D = b.value c p s D ↔ a.x.2.1 = b.x.2.1 := by
  rw [value, value, mul_right_inj' hc.pos.ne', he, add_left_inj]
  exact (hc.chart.clock_mono s D).injOn.eq_iff (ha.onClock hD) (hb.onClock hD)

lemma Reads.eq {D U} (h : a.Reads c p g s D U) : U (a.event c p g s) = a.value c p s D :=
  h.agree.self_of_nhds

end Address

/-! ## Pinching -/

namespace Pinched

private lemma block_nhds {a b : ℝ} {B : Block}
    (h : ∀ v, v ≠ 0 → ‖B v‖ ∈ Ioo (a * ‖v‖) (b * ‖v‖)) :
    ∀ᶠ B' in 𝓝 B, ∀ v, v ≠ 0 → ‖B' v‖ ∈ Ioo (a * ‖v‖) (b * ‖v‖) := by
  have hh : ∀ᶠ B' in 𝓝 B, ∀ v ∈ Metric.sphere (0 : Side) 1, ‖B' v‖ ∈ Ioo a b := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hv' : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
    have hgood : ‖B v‖ ∈ Ioo a b := by
      simpa [hv'] using h v (norm_pos_iff.mp (hv'.symm ▸ one_pos))
    exact ((continuous_fst.clm_apply continuous_snd).norm.tendsto _).eventually
      (isOpen_Ioo.eventually_mem hgood)
  filter_upwards [hh] with B' hB
  intro v hv
  have hv' := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0 : Side) 1 := by
    simpa [Metric.mem_sphere, u, norm_smul] using inv_mul_cancel₀ hv'.ne'
  have hm : ‖B' u‖ = ‖B' v‖ / ‖v‖ := by simp [u, norm_smul, div_eq_inv_mul]
  obtain ⟨hx,hy⟩ := hB u hu
  rw [hm] at hx hy
  exact ⟨(lt_div_iff₀ hv').mp hx, (div_lt_iff₀ hv').mp hy⟩

private lemma block_pow {u v p : ℝ} {B : Block}
    (h : ∀ z, z ≠ 0 → ‖B z‖ ∈ Ioo (Real.exp (u*p) * ‖z‖) (Real.exp (v*p) * ‖z‖))
    (k : ℕ) (hk : 0 < k) (z : Side) (hz : z ≠ 0) :
    ‖(B ^ k) z‖ ∈ Ioo (Real.exp (u*(k*p)) * ‖z‖) (Real.exp (v*(k*p)) * ‖z‖) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h z hz
  | succ k hk ih =>
    have hne : (B ^ k) z ≠ 0 :=
      norm_pos_iff.mp (lt_trans (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz)) ih.1)
    have step (r : ℝ) :
        Real.exp (r*((k+1:ℕ)*p)) * ‖z‖ = Real.exp (r*p) * (Real.exp (r*(k*p)) * ‖z‖) := by
      rw [← mul_assoc _ _ ‖z‖, ← Real.exp_add]
      push_cast
      ring_nf
    rw [pow_succ', mul_apply_eq_comp, step, step]
    obtain ⟨h₁,h₂⟩ := h _ hne
    exact ⟨lt_trans (mul_lt_mul_of_pos_left ih.1 (Real.exp_pos _)) h₁,
      lt_trans h₂ (mul_lt_mul_of_pos_left ih.2 (Real.exp_pos _))⟩

variable {rate gap p : ℝ} {b : Block × Block}

lemma isOpen (rate gap p) : IsOpen {b | Pinched rate gap p b} := by
  apply isOpen_iff_eventually.mpr
  intro b hb
  filter_upwards [(continuous_fst.tendsto b).eventually (block_nhds hb.stable),
    (continuous_snd.tendsto b).eventually (block_nhds hb.unstable)] with z h₁ h₂
  exact ⟨h₁,h₂⟩

lemma pow (hb : Pinched rate gap p b) (k : ℕ) (hk : 0 < k) :
    Pinched rate gap (k*p) (b.1 ^ k, b.2 ^ k) :=
  ⟨block_pow hb.stable k hk, block_pow hb.unstable k hk⟩

lemma hyperbolic (hb : Pinched rate gap p b) (hp : 0 < p) (hg : gap ≤ rate) : Hyperbolic b := by
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
  · let L : Module.End ℝ Side := b.1.toLinearMap
    have hu : IsUnit L := by
      rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      by_contra hne
      exact (norm_pos_iff.mp ((mul_nonneg (Real.exp_pos _).le
        (norm_nonneg _)).trans_lt (hb.stable z hne).1)) hz
    exact (hu.map LinearMap.det).ne_zero
  · refine (hb.stable z hz).2.trans_le (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hg]) hp.le
  · refine lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) ?_) (hb.unstable z hz).1
    exact Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hg) hp.le)

end Pinched

private lemma block_det_pow (B : Block) (k : ℕ) : (B ^ k).det = B.det ^ k := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_pow, map_pow]

lemma exponent_pow (b : Block × Block) (k : ℕ) :
    exponent (b.1 ^ k, b.2 ^ k) = k * exponent b := by
  simp only [exponent, block_det_pow, Real.log_abs, Real.log_pow, mul_div_assoc]

lemma Hyperbolic.pow {b} (h : Hyperbolic b) (k : ℕ) (hk : 0 < k) :
    Hyperbolic (b.1 ^ k, b.2 ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k hk ih =>
    refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
    · dsimp only
      rw [block_det_pow]
      exact pow_ne_zero _ h.stable_det
    · dsimp only
      rw [pow_succ', mul_apply_eq_comp]
      by_cases he : (b.1 ^ k) z = 0
      · rw [he, map_zero, norm_zero]
        exact norm_pos_iff.mpr hz
      exact (h.stable _ he).trans (ih.stable z hz)
    · dsimp only
      rw [pow_succ', mul_apply_eq_comp]
      have h₁ := ih.unstable z hz
      exact h₁.trans (h.unstable _ (norm_pos_iff.mp ((norm_nonneg _).trans_lt h₁)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
