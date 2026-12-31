module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Room
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Cell

/-!
# Geometry around the seam

The through passages reduce at each period to `F`. Here is the chart,
also at wings and up to cuts, with its local calibration. Radius
choice is completed (`cabin`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
open scoped Quick
open Bichar

abbrev core := tube 0.1289

lemma core_open : IsOpen core :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

lemma core_sub : core ⊆ tube 0.1327 :=
  fun x h => show rad (sp x) < 0.1327 from lt_trans (show _ < (0.1289:ℝ) from h) (by norm_num)

section
open scoped RealArith
variable [Scale] [Rig]

lemma core_metric :
    Ev (TendsCOn 12 (onFiber YY) (fun i => (@r _ _ i).g) r.ref core) :=
  raw.metric.mono fun h _ hz => h _ (core_sub hz)

lemma core_regular :
    Ev (∀ z ∈ core, ∀ᶠ y in onFiber YY ×ˢ 𝓝 z, Bichar.Regular (@r _ _ y.1).g y.2) :=
  (raw.regular.fiber YY).mono fun h _ hz =>
    (tendsto_fst.eventually h).mp ((tendsto_snd.eventually (core_open.mem_nhds hz)).mono
      fun _ e g => g _ (core_sub e))

lemma core_plots :
    Ev (∀ z ∈ core, PlotAt 12 (onFiber YY)
      (fun i _ => (@r _ _ i).g) (fun _ => r.ref) ((0:ℝ), z)) :=
  filter_all _ => fun z hz => plotAt_dummy ((¡core_metric) z hz)
    ((¡raw.regular_ref) z (core_sub hz)) ((¡core_regular) z hz) _

structure Route (p : Hy (ℝ × Phase × ℝ)) : Prop where
  std : Std YY p
  ref : Ev (p ∈ throughSet r.ref core)

variable {p : Hy (ℝ × Phase × ℝ)}

lemma Route.plot (h : Route p) :
    Plot 11 p (inputs (ray r.g)) (inputs (ray r.ref) p) := by
  refine .fiber h.std (raw.std_ref.map fun g => inputs (ray g)) ?_
  filter_upwards [h.ref, core_metric, core_regular] with i h m g
  change Through _ _ _ _ _ at h
  exact (h.lives.tends (by decide) (by decide)
    (fun _ e => m _ (h.mem _ e)) (fun _ e => g _ (h.mem _ e))).1

lemma Route.through (h : Route p) {q : Hy (ℝ × Phase × ℝ)} (hq : q ≈₀ p) :
    Ev (q ∈ throughSet r.g core) := by
  apply (fiber_ev YY).mp
  filter_upwards [h.ref, hq.fiber h.std, core_plots] with i h g plots
  change Through _ _ _ _ _ at h
  have t := tendsto_id.prodMk (tendsto_const_nhds (x := (0:ℝ)) |>.prodMk_nhds g)
  exact t.eventually (Through.eventually_param (G := fun _ => r.ref)
    (Gi := fun i _ => (@r _ _ i).g) h core_open
    fun _ e => (plots _ (h.mem _ e)).of_le (by decide))

variable {s t : Hy ℝ} {e : Hy Phase}

structure Leg (s : Hy ℝ) (e : Hy Phase) (t : Hy ℝ) : Prop where
  through : Ev (Through r.g core s e t)

lemma Leg.same (h : Leg s e t) :
    Ev (ray r.clamp s e t = ray r.g s e t) :=
  filter_all _ => (¡raw.same) _ _ _ ((¡h.through).mono core_sub)

lemma shift_seam (i : Hy ℤ) :
    Ev (Bichar.shift (r.seam i) r.g = r.g) :=
  raw.periodic.mono fun h => by
    funext z
    unfold Bichar.shift Reel.seam
    have q : (tx (i * r.P) 0 : V 4) = i • tx r.P 0 := by
      simpa only [smul_zero, Int.cast_smul_eq_zsmul] using tx_smul r.P (0 : V 3) (i : ℝ)
    rw [q]
    exact h.zsmul i z

lemma Leg.from (i : Hy ℤ) (h : Leg 0 e t) (ht : Ev (t + r.seam i = s)) :
    Leg (r.seam i) e s where
  through := by
    filter_upwards [h.through, shift_seam i, ht] with _ h p ht
    have hw : ∀ z, z ∈ core ↔ z + tx (r.seam i) 0 ∈ core :=
      fun _ => by simp [core, tube, sp_add]
    have hh := (through_shift (r.seam i) (g := r.g) hw).mp (by rw [p]; exact h)
    rwa [zero_add, ht] at hh

lemma seam_ray (i : Hy ℤ) (ht : Ev (t + r.seam i = s)) :
    Ev (ray r.g (r.seam i) e s = ray r.g 0 e t) := by
  filter_upwards [shift_seam i, ht] with _ h ht
  simpa only [h, ht, zero_add] using (ray_shift (r.seam i) r.g 0 e t).symm

/-! ## Phase coordinates -/

def Dn : Hy (BP → Phase) := r.cell.dir

section
open SmoothBranching.Extensions
variable [CellAPI]

lemma info : Ev (r.cell.Info r.P r.g) := raw.valid.mono Cell.Valid.facts
lemma base_info : Ev (r.base.Info r.P r.ref) :=
  raw.pinned.mono fun h => h.valid.facts

lemma Dn_unit (u : Hy BP) : Ev (rad (Dn u).2 = 1) := info.mono fun h => h.unit _

lemma box_limit :
    Ev (BoxConvergence 8 (onFiber YY) (fun i => (@r _ _ i).cell) r.base) :=
  filter_all _ => (¡convergence).convergence (¡raw.pinned).valid

variable [Room] {u v : Hy BP}

lemma tends_dir (hu : In 2 u) :
    Ev (TendsCAt 8 (onFiber YY) (fun i => (@r _ _ i).cell.dir) r.base.dir u) :=
  filter_all _ => (¡box_limit).dir ((¡(hu.base (by norm_num))).trans (¡raw.pinned).valid.chart.larger.le)

lemma plot_base_dir (hu : In 2 u) (hs : Std YY u) : Plot 8 u Dn (r.base.dir u) :=
  .fiber hs (raw.std_base.map Cell.dir) (tends_dir hu)

lemma plot_dir (hu : In 2 u) : Plot 8 u Dn (Dn u) := by
  obtain ⟨_,h,k,e⟩ := hu.shadow
  exact ((plot_base_dir k h).source e).image

lemma base_inside (hu : In 2 u) : Ev (r.base.inside (r.base.dir u)) :=
  filter_all _ => (¡base_info).inside_dir ¡(hu.win_lt (by norm_num))

lemma coord_dir (hu : In 2 u) : Ev (r.cell.coords (Dn u) = u) :=
  filter_all _ => (¡info).coords_dir ((¡(hu.fits (by norm_num))).trans (¡valid).larger.le)

lemma coord_F (hu : In 2 u) : Ev (r.cell.coords (Dn (F u)) = F u) :=
  filter_all _ => (¡info).coords_dir ((¡valid).step ¡(hu.fits (by norm_num))).1.le

lemma plot_coord (hu : In 2 u) : Plot 8 (Dn u) r.cell.coords u := by
  obtain ⟨v,h,k,w⟩ := hu.shadow
  have a : Plot 8 (r.base.dir v) r.cell.coords _ :=
    .fiber (by ustd [raw.std_base,h]) (raw.std_base.map Cell.coords)
      (filter_all _ => (¡box_limit).coords ¡(base_inside k))
  exact (a.source ((plot_base_dir k h).halo w)).image.target (.eq (coord_dir hu))

lemma inside (hu : In 2 u) (he : e ≈₀ Dn u) : Ev (r.cell.inside e) := by
  obtain ⟨v,h,k,w⟩ := hu.shadow
  have d : Std YY (r.base.dir v) := by ustd [raw.std_base,h]
  apply (fiber_ev YY).mp
  filter_upwards [box_limit, base_inside k,
    (he.trans ((plot_base_dir k h).halo w)).fiber d] with _ lim g h
  exact (tendsto_id.prodMk h).eventually (lim.inside g)

lemma dir_gap (hu : In 2 u) (hv : In 2 v) {c : Cut} (h : Gap c u v) :
    Gap c (Dn u) (Dn v) := by
  apply h.smaller
  have e := segment_cost fun _ hz => ((plot_dir (hu.segment hv hz)).lower 1).jet .refl
  simpa only [one_mul] using e

lemma coord_gap (hu : In 2 u) (he : e ≈₀ Dn u) {c : Cut} (h : Gap c e (Dn u)) :
    Gap c (r.cell.coords e) u :=
  ((plot_coord hu).gap he .refl h).via (coord_dir hu)

lemma pitch (hu : In 2 u) :
    Plot 7 u r.cell.pitch (r.cell.pitch u) ∧ Clear (r.cell.pitch u) := by
  obtain ⟨v,h,k,w⟩ := hu.shadow
  have a := plot_base_dir k h
  have b : Plot 7 v (fderiv ℝ Dn) (fderiv ℝ r.base.dir v) :=
    .fiber h (raw.std_base.map fun c => fderiv ℝ c.dir)
      ((tends_dir k).mono fun g => g.fderiv_right (by decide))
  have cd : ContDiff ℝ 7 (fun z : Phase × (BP →L[ℝ] Phase) =>
      taut z.1 (z.2 longitudinal)) :=
    contDiff_fst.snd.dotProduct (contDiff_snd.clm_apply contDiff_const).fst
  have ab := (a.lower 7).pair b
  have p : Plot 7 u r.cell.pitch (r.base.pitch v) :=
    (ab.source w).andThen (ab.lim.plot 7 cd)
  refine ⟨p.image, Clear.of_halo (.std ?_ ?_) p.base⟩
  · ustd [h, raw.std_base]
  · exact filter_all _ => (¡base_info).pitch_pos ¡(k.base (by norm_num))

end

/-- The geometric radius requirement (reference ray from any seam point
stays in the core). -/
class Cabin [Room] : Prop where
  roof : Ev (∀ u : BP, ‖u‖ ≤ 2 * R → Through r.ref core 0 (r.base.dir u) r.P)

lemma cabin [CellAPI] : ∃ _ : Room, Cabin := by
  let p : Hy (ℝ → Prop) := fun d => 0 < d ∧
    ∀ u : BP, ‖u‖ ≤ 2 * d → Through r.ref core 0 (r.base.dir u) r.P
  have ps : Std YY p := by unfold p; ustd [raw.std_ref, raw.std_base, raw.std_P]
  let d : Hy ℝ := Classical.epsilon p
  have ds : Std YY d := ps.map _
  have ok : Ev (p d) := by
    filter_upwards [raw.through, base_info, raw.pinned] with _ h g v
    apply Classical.epsilon_spec
    have e : Through r.ref core 0 (r.base.dir 0) r.P :=
      h.mono fun z hz => lt_trans (show rad (sp z) < 0.128 from hz) (by norm_num)
    have cd := (g.cd_dir (u := 0) (by
      rw [norm_zero]; exact (v.valid.chart.pos.trans v.valid.chart.larger).le)).continuousAt
    obtain ⟨d,p,t⟩ := Metric.eventually_nhds_iff.mp
      ((tendsto_const_nhds.prodMk_nhds (cd.tendsto.prodMk_nhds tendsto_const_nhds)).eventually
        (e.eventually core_open))
    exact ⟨d/4, by positivity, fun _ hu => t (by rw [dist_zero_right]; rarith [p,hu])⟩
  obtain ⟨_,h⟩ := room ds (ok.mono fun e => e.1)
  refine ⟨‹Room›, ⟨?_⟩⟩
  exact filter_all _ => fun _ e => (¡ok).2 _ (e.trans (mul_le_mul_of_nonneg_left ¡h (by norm_num)))

variable [Room] {u : Hy BP}

/-- A time and input near a reference ray issued at the seam. -/
def Perch (s : Hy ℝ) (u : Hy BP) :=
  ∃ (t : Hy ℝ) (v : Hy BP), Std YY t ∧ Std YY v ∧ In 2 v ∧
    Ev (Through r.ref core 0 (r.base.dir v) t) ∧ s ≈₀ t ∧ u ≈₀ v

lemma perch [Cabin] (hu : In 2 u) : Perch r.P u :=
  let ⟨v,h,k,w⟩ := hu.shadow
  ⟨_,v,raw.std_P,h,k,(filter_all _ => (¡Cabin.roof) _ ¡k.ev),.refl,w⟩

lemma Perch.halo (h : Perch s u) {v : Hy BP} (ht : t ≈₀ s) (hv : v ≈₀ u) :
    Perch t v :=
  let ⟨_,_,a,b,c,d,w,f⟩ := h
  ⟨_,_,a,b,c,d,ht.trans w,hv.trans f⟩

variable [CellAPI]

omit [Room] [CellAPI] in
lemma perching {t : Hy ℝ} (ht : Std YY t) (hu : Std YY u)
    (e : Ev (Through r.ref core 0 (r.base.dir u) t)) :
    Route (0,r.base.dir u,t) :=
  ⟨by ustd [hu,ht,raw.std_base],e⟩

lemma Perch.leg (h : Perch s u) : Leg 0 (Dn u) s :=
  let ⟨_,_,a,b,c,d,w,f⟩ := h
  ⟨(perching a b d).through (.pair .refl (((plot_base_dir c b).halo f).pair w))⟩

def fly : Hy (ℝ × BP → Phase) := fun z => ray r.g 0 (Dn z.2) z.1

lemma Perch.plot (h : Perch s u) : Plot 8 (s,u) fly (fly (s,u)) := by
  obtain ⟨t,v,a,b,c,d,w,f⟩ := h
  have q := Plot.id ((Lim.std a).pair (.std b)) 8
  have lift := (q.snd.andThen (plot_base_dir c b)).pair q.fst
  exact (((Plot.zero (k := 8)).pair lift).andThen
    ((perching a b d).plot.lower 8)).source (w.pair f) |>.image

variable {i : Hy ℤ}

lemma Perch.pass (h : Perch s u) (ht : Ev (s + r.seam i = t)) :
    Leg (r.seam i) (Dn u) t := h.leg.from i ht

lemma Perch.ray (h : Perch s u) (ht : Ev (s + r.seam i = t)) :
    Ev (ray r.clamp (r.seam i) (Dn u) t = fly (s,u)) :=
  filter_all _ => (¡((h.pass ht).same)).trans ¡(seam_ray i ht)

lemma step_dir (hu : In 2 u) : Ev (normed (fly (r.P,u)) = Dn (F u)) :=
  filter_all _ => (¡info).step ¡(hu.fits (by norm_num))

lemma clamp_dir [Cabin] (hu : In 2 u) (ht : Ev (r.P + r.seam i = t)) :
    Ev (pRay r.clamp (r.seam i) (Dn u) t = Dn (F u)) :=
  filter_all _ => (congrArg normed ¡((perch hu).ray ht)).trans ¡(step_dir hu)

end

/-! ## Gaps through short steps

Use direction together with log radius. Over bounded intervals we
charge direction error *also* for the change in log-radius increment.
-/

variable {c : Cut} {a b : Hy ℝ}

section
variable {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
variable {x y : Hy E}

lemma Lim.of_real (h : a ≲[Y] 1) : Lim a := h.abs

lemma Cut.pair {e : Hy ℝ} (hx : c.allows a) (hy : c.allows b)
    (h : e ≲[Y] |a| + |b|) : c.allows e := c.down₂ hx hy h

lemma Gap.separated {u v : Hy G} (h : Gap c x y) (lu : Lim u) (lv : Lim v)
    (g : x ≈₀ y → Gap c u v) : Gap c u v := by
  by_cases e : 1 ≲[Y] ‖x-y‖
  · exact h.smaller ((lu.sub lv).bound.trans e)
  · exact g e

lemma Gap.log (h : Gap c a b) (ha : Clear a) (hb : Clear b) :
    Gap c (Real.log a) (Real.log b) :=
  h.separated ha.log hb.log fun e => (hb.log_plot 1).gap e .refl h

lemma Gap.inv (h : Gap c a b) (ha : Clear a) (hb : Clear b) :
    Gap c a⁻¹ b⁻¹ :=
  h.separated ha.inv.lim hb.inv.lim fun e =>
    (hb.plot 1 (fun _ p => contDiffAt_id.inv p.ne')).gap e .refl h

lemma Gap.exp (h : Gap c a b) (ha : Lim a) (hb : Lim b) :
    Gap c (Real.exp a) (Real.exp b) :=
  h.separated ha.exp.lim hb.exp.lim fun e => (hb.exp_plot 1).gap e .refl h

lemma Gap.smul [NormedSpace ℝ E]
    (h : Gap c a b) (g : Gap c x y) (ha : Lim a) (hy : Lim y) :
    Gap c (a • x) (b • y) := by
  refine Gap.trans (y := a • y) (g.smaller ?_) (h.smaller ?_)
  · simp only [← smul_sub, norm_smul]; ugrow [ha.bound]
  · simp only [← sub_smul, norm_smul]; ugrow [hy.bound]

lemma Gap.mul (h : Gap c a b) {x y : Hy ℝ}
    (g : Gap c x y) (ha : Lim a) (hy : Lim y) :
    Gap c (a * x) (b * y) := h.smul g ha hy

end

lemma rad_size {n : ℕ} (x : Hy (V n)) : rad x ≐[Y] ‖x‖ := by
  have lo : Ev (‖x‖ ≤ rad x) := .of_forall (norm_le_rad _)
  have hi : Ev (rad x ≤ Real.sqrt n * ‖x‖) := .of_forall (rad_le _)
  ugrow [lo, hi, (Lim.const (Real.sqrt n)).real]

lemma Gap.rad {n : ℕ} {x y : Hy (V n)} (h : Gap c x y) :
    Gap c (rad x) (rad y) :=
  h.smaller (by
    have p : Ev (|SmoothBranching.rad x - SmoothBranching.rad y| ≤ SmoothBranching.rad (x-y)) := .of_forall (abs_rad_sub_rad_le _ _)
    ugrow [p, rad_size (x-y)])

def ℓ (e : Phase) := Real.log (rad e.2)
def Bright (e : Hy Phase) := Clear (rad e.2)

variable {e f : Hy Phase}

namespace Bright
lemma clear (h : Bright e) : Clear (rad e.2) := h
lemma ne (h : Bright e) : Ev (e.2 ≠ 0) := h.clear.pos.mono rad_pos_iff.mp
lemma norm (h : Bright e) : ‖e.2‖ ≐[Y] 1 := by ugrow [rad_size e.2, h.clear.unit]
lemma lim (h : Bright e) : Lim e.2 := h.norm.1
lemma log (h : Bright e) : Lim (ℓ e) := h.clear.log
lemma halo (h : Bright e) (g : f ≈₀ e) : Bright f := h.clear.of_halo g.snd.rad

lemma of_norm (h : ‖e.2‖ ≐[Y] 1) : Bright e := by
  refine ⟨?_,by ugrow [rad_size e.2,h]⟩
  have p : Ev (0 ≤ rad e.2) := .of_forall (rad_nonneg _)
  ugrow [rad_size e.2, p, h]

lemma unit (h : Ev (rad e.2 = 1)) : Bright e :=
  (Clear.const 1).of_halo (.eq h)

lemma normed (h : Ev (e.2 ≠ 0)) : Bright (normed e) :=
  .unit (h.mono rad_normed)
end Bright

lemma bright_dir [Scale] [Rig] [CellAPI] (u : Hy BP) : Bright (Dn u) := .unit (Dn_unit u)

lemma Gap.normed (h : Gap c e f) (he : Bright e) (hf : Bright f) :
    Gap c (normed e) (normed f) :=
  h.fst.pair ((h.snd.rad.inv he.clear hf.clear).smul h.snd he.clear.inv.lim hf.lim)

lemma Gap.ell (h : Gap c e f) (he : Bright e) (hf : Bright f) :
    Gap c (ℓ e) (ℓ f) := h.snd.rad.log he.clear hf.clear

lemma freq_eq (h : Ev (e.2 ≠ 0)) : Ev (rad e.2 = Real.exp (ℓ e)) :=
  h.mono fun g => (Real.exp_log (rad_pos_iff.mpr g)).symm

lemma radiance {e f : Hy Phase} (he : Ev (e.2 ≠ 0)) (hf : Ev (f.2 ≠ 0)) :
    Ev (rad e.2 = rad f.2 * Real.exp (ℓ e - ℓ f)) := by
  filter_upwards [freq_eq he, freq_eq hf] with _ x y
  rw [x, y, ← Real.exp_add, add_sub_cancel]

lemma momentum_gap {e f : Hy Phase} (he : Ev (e.2 ≠ 0)) (hf : Ev (f.2 ≠ 0))
    (hl : Lim (ℓ e - ℓ f)) :
    ‖e.2 - f.2‖ ≲[Y] rad f.2 * (‖normed e - normed f‖ + |ℓ e - ℓ f|) := by
  have ex : Real.exp (ℓ e - ℓ f) - 1 ≲[Y] ℓ e - ℓ f := by
    have h := (Gap.exp (c := toll (ℓ e - ℓ f)) (by
      unfold Gap; change _ ≲[Y] _; simp only [sub_zero]; ugrow []) hl .zero).bound
    simp only [Real.exp_zero] at h
    ugrow [h]
  have eq : Ev (e.2 - f.2 = rad f.2 •
      ((Real.exp (ℓ e - ℓ f) - 1) • (normed e).2 + (normed e - normed f).2)) := by
    filter_upwards [radiance he hf] with _ h
    rw [Prod.snd_sub, sub_smul, one_smul, ← add_sub_assoc, sub_add_cancel, smul_sub,
      smul_smul, ← h, normed_snd, normed_snd, rad_smul_dir, rad_smul_dir]
  vgrow [ex, eq, (Bright.normed he).norm]

lemma phase_cost (ha : Clear a) (e f : Hy Phase) : phaseErr a e f ≐[Y] ‖e - f‖ := by
  change ‖e.1-f.1‖ + ‖e.2-f.2‖/a ≐[Y] ‖(e.1-f.1,e.2-f.2)‖
  vgrow [ha.unit, ha.pos]

abbrev Short (s t : Hy ℝ) := t - s ≲[Y] 1
variable {s t v : Hy ℝ}

lemma Short.refl : Short s s := by unfold Short; simp only [sub_self]; ugrow []
lemma Short.symm (h : Short s t) : Short t s :=
  show s - t ≲[Y] 1 from by unfold Short at h; ugrow [h, show Ev (-(t-s)=s-t) from .of_forall (neg_sub _ _)]
lemma Short.trans (h : Short s t) (g : Short t v) : Short s v := by
  unfold Short at *
  ugrow [h,g, show Ev (v-s = v-t+(t-s)) from .of_forall (by intro; ring)]
lemma Gap.short (h : t ≈₀ s) : Short s t := by unfold Short; ugrow [h.tiny]

variable [Scale]

lemma now (s : Hy ℝ) : NearTime s s := by unfold NearTime; simp only [sub_self]; ugrow []

variable [Rig]

lemma Bright.ray (he : Bright e) (ht : Short s t) :
    Bright (ray r.clamp s e t) :=
  .of_norm (by ugrow [he.norm,(raw.medium s).freq (now _) ht he.ne])

lemma Gap.ray {z : Hy ℝ} (h : Gap c e f) (he : Bright e) (hf : Bright f)
    (ht : Short s t) (hv : Short s v) (hz : Short v z)
    (g : Gap c s v) (j : Gap c t z) :
    Gap c (ray r.clamp s e t) (ray r.clamp v f z) := by
  apply (h.pair (g.pair j)).smaller
  have w := (raw.medium s).lip_ray (now _) ht hz hv he.ne hf.ne
  have C : Clear ‖e.2‖ := ⟨he.ne.mono norm_pos_iff.mpr,he.norm⟩
  apply (phase_cost C _ _).2.trans
  apply w.trans
  change _ ≲[Y] ‖(e-f,s-v,t-z)‖
  vgrow [phase_cost C e f]

structure Beat (c : Cut) (s t : Hy ℝ) (w : Hy Track) : Prop where
  short : Short s t
  src : Ev ((w s).2 ≠ 0)
  dst : Ev ((w t).2 ≠ 0)
  tiny : w.err r.clamp s t ≺[Y] 1
  fee : c.allows (w.err r.clamp s t)

variable {w : Hy Track}

namespace Beat
lemma dust (h : Beat c s t w) : Beat BVP.dust s t w :=
  ⟨h.short,h.src,h.dst,h.tiny,h.tiny⟩

lemma bright (h : Beat c s t w) : Bright (w.dir s) := .normed h.src
lemma out (h : Beat c s t w) : Bright (ray r.clamp s (w.dir s) t) :=
  h.bright.ray h.short
lemma radius (h : Beat c s t w) : Ev (0 < rad (w s).2) := h.src.mono rad_pos_iff.mpr

lemma budget (h : Beat c s t w) :
    Gap c (rescale (rad (w s).2)⁻¹ (w t)) (ray r.clamp s (w.dir s) t) := by
  apply Gap.symm
  have e : Ev (‖ray r.clamp s (w.dir s) t - rescale (rad (w s).2)⁻¹ (w t)‖ ≤
      w.err r.clamp s t) := filter_all _ => by
    unfold Track.dir normed Track.err phaseErr Track.freq
    rw [ray_rescale (inv_pos.mpr ¡h.radius), Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, rescale_fst, rescale_snd,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ¡h.radius), ← div_eq_inv_mul]
    have p := norm_pos_iff.mpr ¡h.src
    refine max_le (le_add_of_nonneg_right (by positivity)) ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    gcongr
    exact norm_le_rad _
  exact c.down h.fee (by ugrow [e])

lemma reached (h : Beat c s t w) : Bright (rescale (rad (w s).2)⁻¹ (w t)) :=
  h.out.halo h.dust.budget

lemma dir (h : Beat c s t w) : Gap c (w.dir t) (pRay r.clamp s (w.dir s) t) :=
  (Gap.eq (filter_all _ => (normed_rescale (inv_pos.mpr ¡h.radius) (w t)).symm)).trans
    (h.budget.normed h.reached h.out)

lemma change (h : Beat c s t w) :
    Gap c (ℓ (w t) - ℓ (w s)) (ℓ (ray r.clamp s (w.dir s) t)) := by
  refine Gap.trans (.eq ?_) (h.budget.ell h.reached h.out)
  filter_upwards [h.radius,h.dst] with _ p q
  rw [ℓ, ℓ, ℓ, rescale_snd, rad_smul, abs_of_pos (inv_pos.mpr p), ← div_eq_inv_mul,
    Real.log_div (rad_pos_iff.mpr q).ne' p.ne']

lemma change_lim (h : Beat c s t w) : Lim (ℓ (w t) - ℓ (w s)) :=
  h.dust.change.lim h.out.log

lemma compare {w' : Hy Track} (h : Beat c s t w) (g : Beat c s t w')
    (d : Gap c (w.dir s) (w'.dir s)) :
    Gap c (w.dir t) (w'.dir t) ∧
    Gap c (ℓ (w t) - ℓ (w s)) (ℓ (w' t) - ℓ (w' s)) :=
  let e := d.ray h.bright g.bright h.short .refl h.short .refl .refl
  ⟨(h.dir.trans (e.normed h.out g.out)).trans g.dir.symm,
   (h.change.trans (e.ell h.out g.out)).trans g.change.symm⟩

lemma propagate {w' : Hy Track} (h : Beat c s t w) (g : Beat c s t w')
    (d : Gap c (w.dir s) (w'.dir s)) (l : Gap c (ℓ (w s)) (ℓ (w' s))) :
    Gap c (ℓ (w t)) (ℓ (w' t)) := by
  simpa only [sub_add_cancel] using ((h.compare g d).2.add l)
end Beat

/-! ## Frequency gain on one step -/

variable [Room] [CellAPI] [Cabin]

lemma leg_step {u : Hy BP} (hu : In 2 u) :
    Ev (ray r.clamp 0 (Dn u) r.P = fly (r.P, u)) := (perch hu).leg.same

omit [Room] [CellAPI] [Cabin] in
lemma short_period : Short 0 r.P := by
  unfold Short; simpa only [sub_zero] using period.unit.1

lemma bright_step {u : Hy BP} (hu : In 2 u) :
    Bright (fly (r.P, u)) :=
  ((bright_dir _).ray short_period).halo (Gap.eq (leg_step hu)).symm

lemma gap_step {u v : Hy BP} (hu : In 2 u) (hv : In 2 v) (g : Gap c u v) :
    Gap c (ℓ (fly (r.P, u))) (ℓ (fly (r.P, v))) := by
  apply Gap.ell _ (bright_step hu) (bright_step hv)
  refine ((Gap.eq (leg_step hu)).symm.trans ?_).via (leg_step hv)
  exact (dir_gap hu hv g).ray (bright_dir _) (bright_dir _) short_period .refl short_period .refl .refl

lemma gain_zero : ℓ (fly (r.P,0)) ≲[Y] r.D^2 := by
  have d : Gap (toll (r.D^2)) (BVP.f 0) 0 := by
    change ‖_-_‖ ≲[Y] _
    simp only [sub_zero]
    ugrow [f_zero]
  have z : In 0 (0 : Hy BP) := .zero
  have j : Gap (toll (r.D^2)) (F 0) 0 :=
    (Gap.eq (axis_step (In.zero (c := 0)))).trans (d.map axisL)
  have e := j.halo (by ugrow [raw.D])
  have k := z.halo 2 e
  have w := pitch (z.widen 2)
  have g := (w.1.andThen (w.2.log_plot 7)).gap .refl e j.symm
  have frac : Ev (rad (fly (r.P,0)).2 * r.cell.pitch (F 0) = r.cell.pitch 0) := by
    filter_upwards [info, k.fits, valid, df_zero] with _ h m v a
    have y : _ * _ * deriv (BVP.f) 0 = _ :=
      h.freq (s := .stable) (x := 0) (by simpa only [norm_zero] using v.pos) m
    rw [a, mul_one] at y
    exact y
  have l : Ev (ℓ (fly (r.P,0)) = Real.log (r.cell.pitch 0) - Real.log (r.cell.pitch (F 0))) := by
    filter_upwards [frac,(pitch k).2.ne,(bright_step (z.widen 2)).clear.ne] with _ t p q
    rw [← t, Real.log_mul q p, add_sub_cancel_right]; rfl
  ugrow [l,g.bound]

lemma gain {u : Hy BP} (hu : In 2 u) :
    ℓ (fly (r.P,u)) ≲[Y] ‖u‖ + r.D^2 := by
  vgrow! [gain_zero,(gap_step hu .zero .toll_self).bound]

variable {i : Hy ℤ} {u : Hy BP}

omit [Cabin] in
lemma Beat.perched (h : Beat c (r.seam i) t w)
    (d : Ev (w.dir (r.seam i) = Dn u)) (p : Perch s u) (ht : Ev (s + r.seam i = t)) :
    Gap c (w.dir t) (normed (fly (s,u))) ∧
    Gap c (ℓ (w t) - ℓ (w (r.seam i))) (ℓ (fly (s,u))) := by
  have eq : Ev (ray r.clamp (r.seam i) (w.dir (r.seam i)) t = fly (s,u)) := by
    filter_upwards [d,p.ray ht] with _ d e
    rwa [d]
  exact ⟨h.dir.via (eq.mono (congrArg normed)), h.change.via (eq.mono (congrArg ℓ))⟩

lemma Beat.step {z : Hy BP} (h : Beat c (r.seam i) t w) (ht : Ev (r.P + r.seam i = t))
    (d : Ev (w.dir (r.seam i) = Dn u)) (hu : In 2 u)
    (e : Ev (w.dir t = Dn z)) (hz : In 2 z) :
    Gap c z (F u) := by
  have halo : Dn (F u) ≈₀ Dn z :=
    (((Gap.eq e).symm.trans (h.dust.perched d (perch hu) ht).1).via (step_dir hu)).symm
  have g : Gap c (Dn (F u)) (Dn z) :=
    (((Gap.eq e).symm.trans (h.perched d (perch hu) ht).1).via (step_dir hu)).symm
  exact (coord_gap hz halo g).symm.via (coord_F hu)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
