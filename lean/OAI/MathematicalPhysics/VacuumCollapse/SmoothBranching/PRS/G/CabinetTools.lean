module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet.Steps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap

/-!
# Working in the completion

Elementary tools for the cap construction and threading (`Cabinet.Steps`).
In particular, describe the static part of the completion (`wedge`)
and relate the bent coordinates to isotropic static time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter TopologicalSpace
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Smooth dependence -/

namespace Through

variable {X : Type} [TopologicalSpace X] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {p : E} {f : X → E → F}

lemma eventually (h : Through f x p) : ∀ᶠ z in 𝓝 (x, p), Through f z.1 z.2 :=
  eventually_eventually_nhds.mpr h

lemma ten (h : Through f x p) :
    Tendsto (fun z => f z.1 z.2) (𝓝 (x, p)) (𝓝 (f x p)) := by
  rw [nhds_prod_eq]
  exact h.tends.tendsto

lemma graph (h : Through f x p) :
    Tendsto (fun z => (z.1, f z.1 z.2)) (𝓝 (x, p)) (𝓝 (x, f x p)) :=
  continuous_fst.continuousAt.prodMk_nhds h.ten

lemma cd (h : Through f x p) : ContDiffAt ℝ ∞ (f x) p :=
  h.tends.contDiffAt

lemma slice (h : Through f x p) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (f x) q :=
  ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually).mono fun _ hq => hq.cd

lemma const {f : E → F} (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) :
    Through (fun _ => f) x p :=
  (continuous_snd.continuousAt.eventually h).mono fun _ hq => hq.tendsCAt

lemma congr (h : Through f x p) {g : X → E → F}
    (e : ∀ᶠ z in 𝓝 (x, p), g z.1 z.2 = f z.1 z.2) :
    Through g x p := by
  filter_upwards [h, eventually_eventually_nhds.mpr e] with ⟨y, q⟩ hq eq
  apply hq.congr
  · rw [← nhds_prod_eq]
    exact eq.mono fun _ h' => h'.symm
  · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually eq] with _ h'
      using h'.symm

lemma andThen (h : Through f x p) {g : X → F → G} (hg : Through g x (f x p)) :
    Through (fun y q => g y (f y q)) x p := by
  filter_upwards [h, h.graph.eventually hg] with z hf hg using hf.andThen hg

lemma pull {f : X → V 4 → V 4} {g : X → V 4 → Mat 4 4} {p : V 4}
    (h : Through f x p) (hg : Through g x (f x p)) :
    Through (fun y => Coord.pullback (f y) (g y)) x p := by
  filter_upwards [h, h.graph.eventually hg] with z hf hg
  exact hg.coord_pullback (hf.of_le (by simp))

end Through

namespace Cabinet
open scoped RealArith

/-! ## Coordinates -/

section

variable {p : V 4} {f h : V 4 → V 4}

lemma t_cd : ContDiff ℝ ∞ (fun p : V 4 => p 0) :=
  contDiff_apply ℝ ℝ 0

lemma t_fd (p v : V 4) : fderiv ℝ (fun p => p 0) p v = v 0 := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  exact congrArg (fun M : V 4 →L[ℝ] ℝ => M v) (L.hasFDerivAt (x := p)).fderiv

lemma pull_eq {g g' : V 4 → Mat 4 4} (h : g (f p) = g' (f p)) :
    Coord.pullback f g p = Coord.pullback f g' p := by
  simp only [Coord.pullback, h]

lemma pull_germ {g g' : V 4 → Mat 4 4} (hf : ContinuousAt f p) (h : g =ᶠ[𝓝 (f p)] g') :
    Coord.pullback f g =ᶠ[𝓝 p] Coord.pullback f g' :=
  (hf.eventually h).mono fun _ => pull_eq

lemma det_of_inverse (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h (f p))
    (he : h ∘ f =ᶠ[𝓝 p] id) :
    (jacmat f p).det ≠ 0 := by
  apply right_ne_zero_of_mul (a := (jacmat h (f p)).det)
  rw [← Matrix.det_mul, ← jacmat_comp hh hf, he.jacmat_eq, jacmat_id, Matrix.det_one]
  exact one_ne_zero

end

section

variable (b : Bool)

lemma orient_cd : ContDiff ℝ ∞ (orient b) :=
  (contDiff_const.mul t_cd).tx contDiff_sp

lemma orient_da (p) : DifferentiableAt ℝ (orient b) p :=
  (orient_cd b).differentiable (by simp) p

lemma orient_true : orient true = id := by
  ext; simp [orient, sign]

lemma orient_twice (p) : orient b (orient b p) = p := by
  cases b <;> simp [orient, sign]

lemma orient_origin : orient b 0 = 0 := by
  simp [orient]

lemma orient_eq_iff {p} : orient b p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact orient_origin b⟩
  rw [← orient_twice b p, h, orient_origin]

lemma orient_tx0 (x) : orient b (tx 0 x) = tx 0 x := by
  simp [orient]

lemma orient_pull_twice (g) :
    Coord.pullback (orient b) (Coord.pullback (orient b) g) = g := by
  funext p
  rw [← Coord.pullback_comp (orient_da b _) (orient_da b _),
    show orient b ∘ orient b = id from funext (orient_twice b), Coord.pullback_id]

lemma orient_det (p) : (jacmat (orient b) p).det ≠ 0 :=
  det_of_inverse (orient_da b _) (orient_da b _) (.of_forall (orient_twice b))

end

lemma stamp_cd (m b) : ContDiff ℝ ∞ (stamp m b) :=
  (contDiff_const.mul (contDiff_const.mul t_cd)).tx contDiff_sp

lemma stamp_da (m b p) : DifferentiableAt ℝ (stamp m b) p :=
  (stamp_cd m b).differentiable (by simp) p

lemma stamp_origin (m b) : stamp m b 0 = 0 := by
  simp [stamp]

lemma stamp_tx0 (m b x) : stamp m b (tx 0 x) = tx 0 x := by
  simp [stamp]

lemma inv_stamp {m : ℝ} (hm : 0 < m) (b p) :
    stamp m⁻¹ b (stamp m b p) = p := by
  cases b <;> simp [stamp, sign, hm.ne']

lemma stamp_inv {m : ℝ} (hm : 0 < m) (b p) :
    stamp m b (stamp m⁻¹ b p) = p := by
  simpa only [inv_inv] using inv_stamp (inv_pos.mpr hm) b p

lemma stamp_eq_iff {m : ℝ} (hm : 0 < m) {b p} : stamp m b p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact stamp_origin _ _⟩
  rw [← inv_stamp hm b p, h, stamp_origin]

/-! ## The static wedge -/

open CapWing Static

variable {R : ℝ} {x : V 3} {p : V 4}

lemma outer_of_le (hR : 20000 < R) (hx : R ≤ rad x) :
    Outer 1 x := ⟨by rarith, by rarith [hR, hx]⟩

lemma height_zero (hR : 20000 < R) (hx : rad x ≤ 2 * R) :
    height R x = 0 := by
  unfold height
  split
  · rename_i h
    rw [B_eq_F (outer_of_le hR h).rad_pos hx, sub_self]
  · rfl

lemma height_outer (hR : 20000 < R) (hx : Outer 1 x) :
    height R x = B 1 R x - F 1 x := by
  unfold height
  split
  · rfl
  · rename_i h
    rw [B_eq_F hx.rad_pos (by rarith [h, hR]), sub_self]

lemma base_flat (hR : 20000 < R) (hx : rad x ≤ 2 * R) :
    base R x = tx 0 x := by
  rw [base, height_zero hR hx]

lemma base_flat_germ (hR : 20000 < R) (hx : rad x < 2 * R) :
    base R =ᶠ[𝓝 x] tx 0 :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy =>
    base_flat hR hy.le

lemma base_origin (hR : 20000 < R) : base R 0 = 0 := by
  rw [base_flat hR, tx_zero_zero]
  rw [rad_zero]
  rarith [hR]

lemma sp_base (R x) : sp (base R x) = x := sp_tx ..

lemma base_ne (R) (hx : x ≠ 0) : base R x ≠ 0 := by
  intro e; apply hx; rw [← sp_base R x, e, sp_zero]

lemma depth_base (R x) : depth R (base R x) = 0 := by
  simp [depth, base]

lemma depth_eq (h : depth R p = 0) : base R (sp p) = p := by
  rw [base, ← sub_eq_zero.mp h, tx_sp]

lemma depth_ne (hR : 20000 < R) (hp : 0 < depth R p) : p ≠ 0 :=
  fun e => hp.ne' (by rw [e, ← base_origin hR, depth_base])

lemma bend_base (hR : 20000 < R) (hx : Outer 1 x) :
    bend 1 R (base R x) = bottom 1 x := by
  simp [bend, base, height_outer hR hx, bottom]

lemma depth_outer (hR : 20000 < R) (hx : Outer 1 (sp p)) :
    depth R p = F 1 (sp p) - bend 1 R p 0 := by
  rw [depth, height_outer hR hx, bend_zero]
  rarith

lemma wedge_inner (hR : 20000 < R) (hp : p ∈ wedge R)
    (hi : rad (sp p) ≤ 2 * R) : p 0 = 0 :=
  le_antisymm hp.2.1 (by simpa [depth, height_zero hR hi] using hp.2.2.1)

section

variable [Static.API]

lemma height_bounds (hR : 20000 < R) (x) :
    height R x ∈ Icc (-3) 0 := by
  unfold height
  split
  · rename_i h
    have hx := (outer_of_le hR h).outerFacts
    exact ⟨by rarith [hx.B_lower (show 0 ≤ R by rarith [hR]), hx.F_upper],
      sub_nonpos.mpr (hx.B_le_F R)⟩
  · exact ⟨by rarith, le_rfl⟩

lemma height_cd (hR : 20000 < R) : ContDiff ℝ ∞ (height R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (rad x) R with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact (continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono fun _ hy =>
      ite_eq_right (not_le.mpr hy)
  · have hx := outer_of_le hR h
    have H := hx.outerFacts
    exact ((H.B_cd R).sub H.F_smooth.cd).congr_of_eventuallyEq
      (hx.eventually.mono fun _ => height_outer hR)

lemma base_cd (hR : 20000 < R) : ContDiff ℝ ∞ (base R) :=
  (height_cd hR).tx contDiff_id

lemma depth_cd (hR : 20000 < R) : ContDiff ℝ ∞ (depth R) :=
  t_cd.sub ((height_cd hR).comp contDiff_sp)

lemma base_wedge (hR : 20000 < R) (hx : R ≤ rad x) :
    base R x ∈ wedge R := by
  have ho := outer_of_le hR hx
  refine ⟨by rwa [sp_base], (height_bounds hR x).2, (depth_base R x).ge, ?_⟩
  rw [bend_base hR ho, bottom_zero]
  rarith [ho.outerFacts.F_lower]

lemma wedge_closed (hR : 20000 < R) : IsClosed (wedge R) := by
  simp only [wedge, ← and_assoc]
  have hc : IsClosed {p : V 4 | (R ≤ rad (sp p) ∧ p 0 ≤ 0) ∧ 0 ≤ depth R p} :=
    ((isClosed_le continuous_const (continuous_rad.comp continuous_sp)).inter
      (isClosed_le t_cd.continuous continuous_const)).inter
      (isClosed_le continuous_const (depth_cd hR).continuous)
  exact hc.isClosed_le continuousOn_const fun p hp =>
    (t_cd.continuous.continuousAt.comp (API.bend_cd R
      (outer_of_le hR hp.1.1)).continuousAt).continuousWithinAt

lemma wedge_zone (hR : 20000 < R) (hp : p ∈ wedge R) :
    Zone 1 (bend 1 R p) := by
  have ho := outer_of_le hR hp.1
  refine ⟨by rwa [sp_bend], by rarith [hp.2.2.2], ?_⟩
  rarith [depth_outer hR ho, hp.2.2.1, ho.outerFacts.F_upper]

lemma wedge_sliced (hR : 20000 < R) (hp : p ∈ wedge R) :
    Sliced (Coord.pullback (bend 1 R) (Static.h 1) p) :=
  API.sliced_bend (wedge_zone hR hp) (by rarith [hR]) hp.2.2.2 hp.2.1

lemma wedge_vacuum [Quiet.EdgeAPI] (hR : 20000 < R) (hp : p ∈ wedge R) :
    ∀ᶠ q in 𝓝 p, (Quiet.edge 1 R).Vacuum ∞ q :=
  Quiet.EdgeAPI.vacuum (by rarith [hR]) (wedge_zone hR hp) (wedge_sliced hR hp)

end

/-! ## Isotropic coordinates -/

/-- Zone for physical static formulae (both signs of depth). -/
structure Clear (R : ℝ) (p : V 4) : Prop where
  zone : Zone 1 (bend 1 R p)
  pos : 0 < bend 1 R p 0

/-- From bent to isotropic coordinates. -/
def isoChart (R : ℝ) : V 4 → V 4 := Ξ 1 ∘ bend 1 R

lemma clear_base [Static.API] (hR : 20000 < R) (hx : Outer 1 x) :
    Clear R (base R x) := by
  constructor
  · rw [bend_base hR hx]
    exact hx.outerFacts.bottom_zone
  · rw [bend_base hR hx, bottom_zero]
    rarith [hx.outerFacts.F_lower]

lemma iso_base [Static.API] (hR : 20000 < R) (hx : Outer 1 x) :
    isoChart R (base R x) = tx 0 x := by
  rw [isoChart, Function.comp_apply, bend_base hR hx, hx.bottomFacts.Ξ_bottom]

lemma iso_base_germ [Static.API] (hR : 20000 < R) (hx : Outer 1 x) :
    isoChart R ∘ base R =ᶠ[𝓝 x] tx 0 :=
  hx.eventually.mono fun _ => iso_base hR

lemma y_bend (R) (h : Outer 1 (sp p)) :
    Far.y (bend 1 R p) = bend 1 R p 0 / rad (sp p) := by
  rw [Far.y, Far.t, sp_bend, Real.exp_neg, Real.exp_log h.rad_pos, div_eq_inv_mul]

open Static.Raw (star)

private lemma star_diff {ρ a b : ℝ} (hρ : 20000 < ρ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 3) :
    b - a ≤ star 1 (ρ / a) - star 1 (ρ / b) := by
  have hbpos := ha.trans_le hab
  have h : b - a ≤ ρ / a - ρ / b := by
    rw [div_sub_div _ _ ha.ne' hbpos.ne', le_div_iff₀ (mul_pos ha hbpos)]
    have hh : a * b ≤ ρ := by rarith [mul_le_mul (hab.trans hb) hb hbpos.le (by rarith), hρ]
    rarith [hh * sub_nonneg.mpr hab]
  have h' : ρ / b - 2 * 1 ≤ ρ / a - 2 * 1 := by rarith [h, hab]
  have hpos : 0 < ρ / b - 2 * 1 :=
    sub_pos.mpr ((lt_div_iff₀ hbpos).mpr (by rarith [hb, hρ]))
  unfold Static.Raw.star
  rarith [h, Real.log_le_log hpos h']

namespace Clear

lemma outer (hp : Clear R p) : Outer 1 (sp p) := by
  simpa only [sp_bend] using hp.zone.outer

variable [Static.API]

lemma eventually (hp : Clear R p) : ∀ᶠ q in 𝓝 p, Clear R q := by
  have hc := (API.bend_cd R hp.outer).continuousAt
  filter_upwards [hc.eventually hp.zone.eventually,
    (t_cd.continuous.continuousAt.comp hc).eventually (lt_mem_nhds hp.pos)]
    with _ hz h using ⟨hz, h⟩

lemma cd (hp : Clear R p) : ContDiffAt ℝ ∞ (isoChart R) p :=
  (hp.zone.interiorFacts hp.pos).Ξ_smooth.cd.comp p (API.bend_cd R hp.outer)

lemma det (hp : Clear R p) : (jacmat (isoChart R) p).det ≠ 0 := by
  have h := hp.zone.interiorFacts hp.pos
  rw [isoChart, jacmat_comp (h.Ξ_smooth.cd.differentiableAt (by simp))
    ((API.bend_cd R hp.outer).differentiableAt (by simp)), Matrix.det_mul]
  exact mul_ne_zero h.Ξ_det (API.bend_det R hp.outer)

lemma isoFacts (hp : Clear R p) : IsoFacts 1 (isoChart R p) := by
  apply API.isoFacts
  rw [abs_one]
  exact (hp.zone.interiorFacts hp.pos).Ξ_radius

lemma pull [Quiet.EdgeAPI] (hp : Clear R p) (hR : 20000 < R) :
    (Quiet.edge 1 R).physical p = Coord.pullback (isoChart R) (iso 1) p := by
  have h := hp.zone.interiorFacts hp.pos
  rw [isoChart, Coord.pullback_comp (h.Ξ_smooth.cd.differentiableAt (by simp))
    ((API.bend_cd R hp.outer).differentiableAt (by simp)),
    Quiet.EdgeAPI.physical 1 (by rarith [hR])]
  exact pull_eq h.pull_Ξ.symm

lemma time (hp : Clear R p) :
    isoChart R p 0 = star 1 (rad (sp p) / bend 1 R p 0) -
      star 1 (rad (sp p) / F 1 (sp p)) := by
  rw [isoChart, Function.comp_apply, Ξ, tx_zero, (hp.zone.interiorFacts hp.pos).star_r,
    sp_bend, y_bend R hp.outer, one_div, inv_div, hp.outer.outerFacts.starF]
  rarith

lemma depth_le (hp : Clear R p) (hR : 20000 < R) (h : 0 ≤ depth R p) :
    depth R p ≤ isoChart R p 0 := by
  rw [depth_outer hR hp.outer] at *
  rw [hp.time]
  exact star_diff (by rarith [hp.outer.2]) hp.pos (sub_nonneg.mp h)
    (by rarith [hp.outer.outerFacts.F_upper])

lemma le_depth (hp : Clear R p) (hR : 20000 < R) (h : depth R p ≤ 0) :
    isoChart R p 0 ≤ depth R p := by
  rw [depth_outer hR hp.outer] at *
  rw [hp.time, ← neg_le_neg_iff, neg_sub, neg_sub]
  exact star_diff (by rarith [hp.outer.2]) (by rarith [hp.outer.outerFacts.F_lower])
    (sub_nonpos.mp h) (by rarith [hp.zone.2.2])

end Clear

/-! ## The physical part -/

variable {w : CapWing}

lemma zero_bulk (hw : w.Sound R) : (0 : V 4) ∈ w.bulk R :=
  base_origin hw.radius ▸ hw.base_mem 0

lemma bulk_nv (hw : w.Sound R) (hp : p ∈ w.bulk R) : p ≠ w.v :=
  fun e => hp.2.ne' (e.symm ▸ hw.shape.Ω_zero)

lemma face_deep (hw : w.Sound R) (hp : p ∈ w.face R) : 0 < depth R p := by
  refine (hw.depth_nonneg hp.1).lt_of_ne' fun e => ?_
  exact (hw.base_mem (sp p)).2.ne' (by rw [depth_eq e, hp.2])

lemma continuous_Ω (hw : w.Sound R) (hp : p ∈ w.area R) : ContinuousAt w.c.Ω p := by
  rcases eq_or_ne p 0 with rfl | h
  · exact continuousAt_const.congr_of_eventuallyEq hw.near
  exact (hw.vacuum hp h).self_of_nhds.cd_Ω.continuousAt

lemma bulk_near (hw : w.Sound R) (hp : p ∈ w.bulk R) :
    ∀ᶠ q in 𝓝 p, q ∈ w.bulk R ↔ 0 ≤ depth R q := by
  filter_upwards [hw.local_iff hp.1 (bulk_nv hw hp),
    (continuous_Ω hw hp.1).eventually (lt_mem_nhds hp.2)]
    with _ hq (h : 0 < _)
  exact ⟨fun H => (hq.mp H.1).1, fun H => ⟨hq.mpr ⟨H, h.le⟩, h⟩⟩

lemma bulk_deep [Static.API] (hw : w.Sound R) (hp : p ∈ w.bulk R) (h : 0 < depth R p) :
    ∀ᶠ q in 𝓝 p, q ∈ w.bulk R :=
  ((bulk_near hw hp).and ((depth_cd hw.radius).continuous.continuousAt.eventually
    (lt_mem_nhds h))).mono fun _ hq => hq.1.mpr hq.2.le

lemma phys_eq {c c' : Cartan.Cap} (h : c.g p = c'.g p) (e : c.Ω p = c'.Ω p) :
    c.physical p = c'.physical p := by
  simp only [Cartan.Cap.physical, h, e]

section

variable [Static.API] [Quiet.EdgeAPI]

lemma bulk_clear (hw : w.Sound R) (hp : p ∈ w.bulk R) (h : p ∈ wedge R) : Clear R p :=
  ⟨wedge_zone hw.radius h,
    (Quiet.EdgeAPI.Ω_pos_iff _ (by rarith [hw.radius]) _).mp
      ((hw.edge h).self_of_nhds.2 ▸ hp.2)⟩

/-- In the physical part of the static wedge, we pull back from the
isotropic coordinates; this holds through the boundary with the rest
of the cap. -/
lemma bulk_iso (hw : w.Sound R) (hp : p ∈ w.bulk R) (h : p ∈ wedge R) :
    w.c.physical =ᶠ[𝓝 p] Coord.pullback (isoChart R) (iso 1) := by
  filter_upwards [hw.edge h, (bulk_clear hw hp h).eventually] with q e hq
  exact (phys_eq e.1 e.2).trans (hq.pull hw.radius)

end

namespace Prepared

variable {X : Type} [TopologicalSpace X] {r : Raw X} {a : Car X}

lemma sound (ha : Prepared a r) (b x) : (a.cap b x).Sound a.R :=
  ha.ready.sound b x

lemma vacuum (ha : Prepared a r) {b x} (hp : p ∈ (a.cap b x).area a.R)
    (hne : p ≠ 0 ∨ x ∈ r.regular) :
    ∀ᶠ q in 𝓝 p, (a.cap b x).c.Vacuum ∞ q := by
  by_cases h : p = 0
  · exact (ha.ready.regular b x (hne.resolve_left (not_not.mpr h))).vacuum
      ((ha.sound b x).bent.mpr ⟨hp, by simp [h]⟩)
  exact (ha.sound b x).vacuum hp h

lemma physical (ha : Prepared a r) {b x} (hp : p ∈ (a.cap b x).bulk a.R) (hne : p ≠ 0) :
    Through (fun z => (a.cap b z).c.physical) x p := by
  have hs := (ha.ready.sweep b).scale x p hp.1
  filter_upwards [(ha.ready.sweep b).metric x p hp.1 hne, hs, hs.ten.eventually (lt_mem_nhds hp.2)]
    with _ hg ho (hpos : 0 < _)
  exact ((ho.inv hpos.ne').pow 2).smul hg

end Prepared

/-! ## Passing to physical vacuum -/

structure Solution (g : V 4 → Mat 4 4) (z : V 4) : Prop where
  metric : Coord.IsMetricAt ∞ g z
  sliced : Sliced (g z)
  ricci : Coord.ricci g z = 0

lemma solution_of_vacuum {c : Cartan.Cap} (h : c.Vacuum ∞ p) (hp : 0 < c.Ω p) :
    Solution c.physical p := by
  have hs : ∀ᶠ q in 𝓝 p, Sliced (c.physical q) := by
    filter_upwards [h.sliced, h.cd_Ω.continuousAt.eventually (lt_mem_nhds hp)]
      with q hs (h : 0 < c.Ω q) using hs.smul (pow_pos (inv_pos.mpr h) _)
  have hs' := hs.self_of_nhds
  exact ⟨⟨((h.cd_Ω.inv hp.ne').pow _).smul h.cd_g,
    hs.mono fun _ h => h.isSymm, hs'.det_ne⟩, hs', h.ricci.self_of_nhds hp.ne'⟩

lemma regular_of_solution {g : V 4 → Mat 4 4} {D : Set (V 4)}
    (ho : IsOpen D) (h : ∀ z ∈ D, Solution g z) :
    (Lor.ofSlice g).Regular ∞ D := by
  have hc : ContDiffOn ℝ ∞ g D := fun z hz =>
    (h z hz).metric.contDiffAt.contDiffWithinAt
  have hs z hz := (h z hz).sliced
  exact Lor.regular_flat.mpr ⟨Lor.goodOn_flat.mpr ⟨fun z hz => (hs z hz).good,
    hc.continuousOn.cone_ofSlice hs⟩, ho, hc⟩

variable {X : Type} [TopologicalSpace X] {r : Raw X} {a : Car X}

lemma Prepared.solution (ha : Prepared a r) {b x} (hp : p ∈ (a.cap b x).bulk a.R)
    (hne : p ≠ 0 ∨ x ∈ r.regular) :
    ∀ᶠ q in 𝓝 p, Solution (a.cap b x).c.physical q := by
  filter_upwards [ha.vacuum hp.1 hne, (continuous_Ω (ha.sound b x) hp.1).eventually
    (lt_mem_nhds hp.2)] with _ h hpos using solution_of_vacuum h hpos

lemma Prepared.solution_total (ha : Prepared a r) {b x} (hp : p ∈ (a.cap b x).bulk a.R)
    (hne : p ≠ 0) :
    ∀ᶠ z in 𝓝 (x, p), Solution (a.cap b z.1).c.physical z.2 := by
  have hs := ha.ready.sweep b
  filter_upwards [hs.vacuum x p hp.1 hne,
    (hs.scale x p hp.1).ten.eventually (lt_mem_nhds hp.2)]
    with _ h hpos using solution_of_vacuum h hpos

/-! ## The normal to the seam -/

lemma pd_vertical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V 4 → E} {v : E} (hf : DifferentiableAt ℝ F p)
    (hd : HasDerivAt (fun u => F (tx u (sp p))) v (p 0)) :
    pd 0 F p = v := by
  have hd' : HasDerivAt (fun u => tx u (sp p)) (Pi.single 0 1) (p 0) := by
    rw [show (Pi.single 0 1 : V 4) = tx 1 0 by ext j; cases j using Fin.cases <;> simp]
    exact (hasDerivAt_id' _).tx (hasDerivAt_const _ _)
  unfold pd
  have hf' := hf.hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt _ (by simpa only [tx_sp] using hf') hd').unique hd

section

variable [Static.API]

lemma pd_depth (hR : 20000 < R) (p) : pd 0 (depth R) p = 1 := by
  apply pd_vertical ((depth_cd hR).differentiable (by simp) p)
  simp only [depth, tx_zero, sp_tx]
  exact (hasDerivAt_id' _).sub_const _

lemma pd_bend (R) (h : Outer 1 (sp p)) :
    pd 0 (bend 1 R) p = -Pi.single 0 1 := by
  apply pd_vertical ((API.bend_cd R h).differentiableAt (by simp))
  simp only [bend, tx_zero, sp_tx]
  rw [show -(Pi.single 0 1 : V 4) = tx (-1) 0 by ext j; cases j using Fin.cases <;> simp]
  exact ((hasDerivAt_id' _).const_sub _).tx (hasDerivAt_const _ _)

lemma Clear.speed (hp : Clear R p) : 0 < pd 0 (fun p => isoChart R p 0) p := by
  have hi := hp.zone.interiorFacts hp.pos
  rw [pd, fderiv_apply (hp.cd.differentiableAt (by simp)), isoChart,
    fderiv_comp p (hi.Ξ_smooth.cd.differentiableAt (by simp))
      ((API.bend_cd R hp.outer).differentiableAt (by simp))]
  change 0 < fderiv ℝ (Ξ 1) _ (pd 0 (bend 1 R) p) 0
  rw [pd_bend R hp.outer, map_neg, Pi.neg_apply, neg_pos]
  exact hi.Ξ_neg

/-- A function constant on the seam differentiates there proportionally to depth. -/
lemma base_fderiv (hR : 20000 < R) {F : V 4 → ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ F (base R x))
    (he : F ∘ base R =ᶠ[𝓝 x] fun _ => c) (v) :
    fderiv ℝ F (base R x) v = pd 0 F (base R x) * fderiv ℝ (depth R) (base R x) v := by
  let G := base R ∘ sp
  have hg : DifferentiableAt ℝ G (base R x) :=
    ((base_cd hR).comp contDiff_sp).differentiable (by simp) _
  have e : G (base R x) = _ := congrArg (base R) (sp_base R x)
  have hz : (fderiv ℝ F (base R x)).comp (fderiv ℝ G (base R x)) = 0 := by
    have hs : F ∘ G =ᶠ[𝓝 (base R x)] fun _ => c :=
      he.comp_tendsto (show Tendsto sp (𝓝 (base R x)) (𝓝 x) from
        sp_base R x ▸ continuous_sp.continuousAt)
    have h := hs.fderiv_eq (𝕜 := ℝ)
    rwa [fderiv_comp _ (e.symm ▸ hf) hg, e, fderiv_const_apply] at h
  have h : (fun p => G p + depth R p • Pi.single 0 1) = id := by
    ext p j; cases j using Fin.cases <;> simp [G, base, depth]
    rfl
  have hd := (depth_cd hR).differentiable (by simp) (base R x)
  have h' := congrArg (fun g => fderiv ℝ g (base R x) v) h
  rw [fderiv_fun_add hg (hd.smul_const _), fderiv_smul_const hd, fderiv_id] at h'
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply] at h'
  conv_lhs => rw [← h']
  rw [map_add, ← ContinuousLinearMap.comp_apply, hz, map_smul]
  simp [pd, mul_comm]

lemma wedge_causal (hw : w.Sound R) (h : p ∈ wedge R) :
    (Cone.ofSlice (w.c.g p)).causal (Pi.single 0 1) := by
  have hp : p ≠ 0 := by
    intro e; have h := h.1
    rw [e, sp_zero, rad_zero] at h
    rarith [hw.radius, h]
  have hs := ((hw.vacuum (.inr h) hp).self_of_nhds.sliced).self_of_nhds
  have hd := (wedge_zone hw.radius h).zoneFacts.dn.null_Y
  refine hs.causal_iff.mpr ⟨le_of_eq ?_, by simp⟩
  rw [(hw.edge h).self_of_nhds.1]
  unfold Quiet.edge
  dsimp only
  rw [Quiet.edgeMetric, smul_bil, Coord.pullback, bil_pull, jacmat_mulVec,
    ← pd, pd_bend R (outer_of_le hw.radius h.1), bil_neg_neg, bil, single_one_dotProduct,
    Matrix.mulVec_single_one, Matrix.col_apply, hd, mul_zero]

variable [Quiet.EdgeAPI]

lemma wedge_time_pos (hw : w.Sound R) (hp : p ∈ w.bulk R) (h : p ∈ wedge R)
    (hs : Sliced (w.c.g p)) {v} (hc : (Cone.ofSlice (w.c.g p)).causal v) (hv : v ≠ 0) :
    0 < fderiv ℝ (fun p => isoChart R p 0) p v := by
  -- Otherwise interpolate with vertical (also causal) to annihilate dτ.
  let d := fderiv ℝ (fun p => isoChart R p 0) p
  let J := jacmat (isoChart R) p
  let e : V 4 := Pi.single 0 1
  have hi := bulk_clear hw hp h
  have he : 0 < d e := hi.speed
  by_contra! hneg
  let u := v + (-d v / d e) • e
  have hn := div_nonneg (neg_nonneg.mpr hneg) he.le
  have hc' := hs.good.causal_add hc ((wedge_causal hw h).smul hn)
  have hu : u ≠ 0 := by
    have ht : 0 < u 0 := by
      simpa [u, e] using add_pos_of_pos_of_nonneg (hs.causal_pos hc hv) hn
    exact fun h => ht.ne' (by rw [h]; rfl)
  have hz : d u = 0 := by
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ he.ne', add_neg_cancel]
  have hz' : (J *ᵥ u) 0 = 0 := by
    rw [jacmat_mulVec]
    unfold d at hz
    rw [fderiv_apply (hi.cd.differentiableAt (by simp))] at hz
    exact hz
  have hb : bil (w.c.physical p) u u ≤ 0 := by
    rw [Cartan.Cap.physical, smul_bil]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hs.causal_iff.mp hc').1
  rw [(bulk_iso hw hp h).eq_of_nhds, Coord.pullback, bil_pull] at hb
  have hs' := hi.isoFacts.sliced
  have hm : J *ᵥ u ≠ 0 := fun eq =>
    hu ((mulVec_injective_iff_det_ne.mpr hi.det) (eq.trans (Matrix.mulVec_zero J).symm))
  exact (hs'.causal_pos (hs'.causal_iff.mpr ⟨hb, hz'.ge⟩) hm).ne' hz'

/-- The seam is spacelike, oriented so future causal vectors point
into the cap. Here at nonzero points; near zero depth is just
the first coordinate. -/
lemma depth_positive (hw : w.Sound R) {y v} (hy : y ≠ 0)
    (hc : (Cone.ofSlice (w.c.g (base R y))).causal v) (hne : v ≠ 0) :
    0 < fderiv ℝ (depth R) (base R y) v := by
  have hp := hw.base_mem y
  have hs := (hw.vacuum hp.1 (base_ne R hy)).self_of_nhds.sliced.self_of_nhds
  rcases lt_or_ge (rad y) R with h | h
  · have e := base_flat_germ (x := y) hw.radius (by rarith [h, hw.radius])
    have he : (fun p => p 0) ∘ base R =ᶠ[𝓝 y] fun _ => 0 :=
      e.mono fun _ h => (congrFun h 0).trans (tx_zero ..)
    have hz := base_fderiv hw.radius
      (t_cd.differentiable (by simp) (base R y)) he v
    have v0 : v 0 = fderiv ℝ (depth R) (base R y) v := by simpa [pd, t_fd] using hz
    exact v0 ▸ hs.causal_pos hc hne
  · have he := iso_base_germ hw.radius (outer_of_le hw.radius h)
    have he' : (fun p => isoChart R p 0) ∘ base R =ᶠ[𝓝 y] fun _ => 0 :=
      he.mono fun _ h => (congrFun h 0).trans (tx_zero ..)
    have hw' := base_wedge hw.radius h
    have hi := bulk_clear hw hp hw'
    have ht := wedge_time_pos hw hp hw' hs hc hne
    rw [base_fderiv hw.radius ((differentiableAt_pi.mp (hi.cd.differentiableAt
      (by simp))) 0) he'] at ht
    exact pos_of_mul_pos_right ht hi.speed.le

end
end Cabinet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
