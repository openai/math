module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF.Angular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution

/-!
# The folded box

AD fold. In the full model the optical horizon marks a cut
strictly before the top. It meets the bottom section with nonzero
radial derivative. We also need the model trimmed to have
a strictly spacelike top, still retaining this geometry and
the calibration through prescribed retarded times.

The top trimming uses the given optical band. We work with both
models here to keep the null top of the given box, used for final
times, separate from the spacelike top to be used for perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cartan
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions

structure FoldPortrait (b : Box) (sec : sph 2 → ℝ) (k : ℕ∞ω) : Prop extends
    Portrait b false k, Quiet.FutureShape k b.c b.K b.w b.a where
  a_pos : 0 < b.a
  size (θ) : sec θ ∈ Ioo 0 b.R
  sec_cd : Cd (sph 2) line k sec
  floor_iff (θ : sph 2) {r : ℝ} : 0 ≤ r →
    (tx 0 (r • θ.1) ∈ b.K ∧ b.a ≤ b.w (tx 0 (r • θ.1)) ↔
      r ∈ Icc (sec θ) (10 * b.R))
  mark (θ : sph 2) {r : ℝ} : 0 ≤ r →
    (tx 0 (r • θ.1) ∈ b.K ∧ b.w (tx 0 (r • θ.1)) = b.a ↔ r = sec θ)

variable {b : Box} {sec : sph 2 → ℝ} {k j : ℕ∞ω} {u : ℝ} {x : V 3} {p : V 4}

lemma fold_portrait [Quiet.EdgeAPI] [Static.API] [Align.WarpAPI] [Align.EndAPI]
    [CEFE.BridgeAPI] {n : ℕ∞ω} {d : Data}
    (h : b.Fold n d sec) (floor : 32 ≤ k) (high : k ≤ ∞) (cost : k + 2 ≤ n) :
    FoldPortrait b sec k :=
  ⟨(startFold h floor high cost).portrait,
   { h.shape with
     optical := fun hp hu => (h.shape.optical hp hu).mono fun _ ho =>
       ⟨ho.1.of_le (le_self_add.trans cost), ho.2⟩ },
   h.a_pos, h.sec_size, h.sec_cd.of_le (le_self_add.trans cost), h.bottom, h.sec_mark⟩

lemma closed_part {X : Type*} [TopologicalSpace X] {S : Set X} (h : IsClosed S)
    (P : X → Prop) (hc : ∀ x ∈ S, ¬P x → ∀ᶠ y in 𝓝 x, ¬P y) :
    IsClosed {x ∈ S | P x} := by
  refine isClosed_iff_frequently.mpr fun x hx => ?_
  have hs := isClosed_iff_frequently.mp h x (hx.mono fun _ hy => hy.1)
  exact ⟨hs, by_contra fun hn => hx ((hc x hs hn).mono fun _ hy hy' => hy hy'.2)⟩

lemma downcross {l r a : ℝ} {f : ℝ → ℝ} (lr : l < r)
    (fl : a < f l) (fr : f r < a)
    (out : ∀ t ∈ Icc l r, a < f t → ∀ᶠ s in 𝓝 t, a < f s)
    (der : ∀ t ∈ Icc l r, f t ≤ a → ∃ d < 0, HasDerivAt f d t) :
    ∃ c ∈ Ioo l r, f c = a ∧ ∀ t ∈ Icc l r,
      (f t = a ↔ t = c) ∧ (a < f t ↔ t < c) := by
  let S := {t ∈ Icc l r | f t ≤ a}
  have hs : IsClosed S := closed_part isClosed_Icc _ fun t ht hn =>
    (out t ht (not_le.mp hn)).mono fun _ h => h.not_ge
  obtain ⟨c, hc, least⟩ :=
    (isCompact_Icc.of_isClosed_subset hs (fun _ h => h.1)).exists_isLeast
      ⟨r, ⟨lr.le, le_rfl⟩, fr.le⟩
  have hl := hc.1.1.lt_of_ne (by rintro rfl; exact fl.not_ge hc.2)
  have hit : f c = a := by
    refine hc.2.eq_or_lt.resolve_right fun hf => ?_
    obtain ⟨d, _, hd⟩ := der c hc.1 hc.2
    obtain ⟨s, hs, sl, sc⟩ :=
      (((hd.continuousAt.eventually (gt_mem_nhds hf)).filter_mono
        nhdsWithin_le_nhds).and (show ∀ᶠ s in 𝓝[<] c, s ∈ Ioo l c from
          Ioo_mem_nhdsLT hl)).exists
    exact sc.not_ge (least ⟨⟨sl.le, sc.le.trans hc.1.2⟩, le_of_lt hs⟩)
  have rest : Icc c r ⊆ S := by
    refine (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hc ?_
    rintro t ⟨ht, _, tr⟩
    obtain ⟨d, hd, dv⟩ := der t ht.1 ht.2
    filter_upwards [next_lt dv hd, Ioo_mem_nhdsGT tr] with s hf hs
    exact ⟨⟨ht.1.1.trans hs.1.le, hs.2.le⟩, hf.le.trans ht.2⟩
  refine ⟨c, ⟨hl, hc.1.2.lt_of_ne (by rintro rfl; exact fr.ne hit)⟩, hit, fun t ht =>
    ⟨⟨fun he => ?_, by rintro rfl; exact hit⟩, not_le.symm.trans (not_congr ?_ |>.trans not_le)⟩⟩
  · refine (least ⟨ht, he.le⟩).eq_or_lt.resolve_right ?_ |>.symm
    intro ct
    obtain ⟨d, hd, dv⟩ := der t ht he.le
    obtain ⟨s, hf, hs, st⟩ := ((Tide.left_gt dv hd).and (show
      ∀ᶠ s in 𝓝[<] t, s ∈ Ioo c t from Ioo_mem_nhdsLT ct)).exists
    exact hf.not_ge ((rest ⟨hs.le, st.le.trans ht.2⟩).2.trans he.ge)
  · exact ⟨fun h => least ⟨ht,h⟩, fun h => (rest ⟨h,ht.2⟩).2⟩

namespace FoldPortrait
variable (h : FoldPortrait b sec k)
include h

lemma low : k ≠ 0 := (lt_of_lt_of_le (by decide) h.floor).ne'

lemma optical' (hp : p ∈ b.K) (hw : b.w p ≤ b.a) :
    ∀ᶠ q in 𝓝 p,
      let m := full b false
      let v := Coord.gradUp m.f.g b.w q
      ContDiffAt ℝ k b.w q ∧ 0 < v 0 ∧ bil (m.f.g q) v v = 0 := by
  filter_upwards [h.optical hp hw, h.metric hp] with q hq eq
  dsimp only
  rw [Coord.gradUp, eq]
  exact hq

lemma transverse' (hp : p ∈ b.K) (hw : b.w p ≤ b.a) :
    let m := full b false
    m.f.Ω p = 0 →
    0 < p 0 ∧ bil (m.f.g p) (m.f.grad p) (Coord.gradUp m.f.g b.w p) < 0 := by
  dsimp only
  rw [Rig.grad, full_Ω, Coord.gradUp, Coord.gradUp, (h.metric hp).self_of_nhds]
  exact h.transverse hp hw

lemma outer (hr : rad x ∈ Icc b.R (10*b.R)) :
    tx 0 x ∈ b.K ∧ b.a ≤ b.w (tx 0 x) := by
  let θ : sph 2 := sph.toSph x
  have hp := (h.floor_iff θ (rad_nonneg x)).mpr ⟨(h.size θ).2.le.trans hr.1, hr.2⟩
  rwa [show rad x • θ.1 = x from sph.rad_smul_incl_toSph x] at hp

/-! ## Last times -/

section
variable [CoastAPI] [FrameAPI] [GeometryAPI] [CEFE.BridgeAPI]

lemma crossing (d : Day (full b false) u x) (hw : b.w (b.cut u x) ≤ b.a) :
    ∃ v < 0, HasDerivAt (fun t => b.w (b.cut t x)) v u := by
  have s := h.one d
  have mem := d.mem h.coast
  rw [s.cut] at hw
  have diff := (h.optical mem hw).self_of_nhds.1.differentiableAt h.low
  obtain ⟨v, hv, dv⟩ := s.outward diff (h.transverse' mem hw s.margin.scri).2
  refine ⟨v, hv, dv.congr_of_eventuallyEq ?_⟩
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
    (h.synced d)] with t st
  exact congrArg b.w st.cut

lemma down (hx : x ≠ 0) :
    b.last x ∈ Ioo b.early (b.final x) ∧
    ∀ u, b.Runs u x →
      (b.w (b.cut u x) = b.a ↔ u = b.last x) ∧ (b.a < b.w (b.cut u x) ↔ u < b.last x) := by
  have d : Day _ b.early x := Day.first h.coast hx
  have early : b.a < b.w (b.cut b.early x) := by
    rw [(h.one d).cut]
    by_contra! hw
    have ht := (h.transverse' (d.mem h.coast) hw (h.one d).margin.scri).1
    have e : land _ b.early x = (b.rim x).1 := congrArg Prod.fst (h.init hx)
    rw [e] at ht
    exact lt_irrefl _ ht
  have top : b.w (b.cut (b.final x) x) = 0 := by
    rw [h.final_eq hx]
    exact (h.top_iff hx (h.runs (Day.endDay h.coast hx rfl))).mpr rfl
  obtain ⟨c, hc, he, cross⟩ := downcross (f := fun u => b.w (b.cut u x))
    (h.early_lt_final hx) early (top.trans_lt h.a_pos) (fun t ht ha => by
      have r := (h.runs_window hx).mpr ht
      have out := h.outside (r.2.2 t ⟨ht.1, le_rfl⟩) ha
      have cd := h.cut_cd hx r
      exact (cd.continuousAt.comp (f := fun u => (u, x))
        (continuousAt_id.prodMk continuousAt_const)).eventually out)
    (fun _ ht => h.crossing (h.day hx ((h.runs_window hx).mpr ht)))
  obtain ⟨rl, el⟩ := Classical.epsilon_spec
    (p := fun u => b.Runs u x ∧ b.w (b.cut u x) = b.a)
    ⟨c, (h.runs_window hx).mpr (Ioo_subset_Icc_self hc), he⟩
  rw [show b.last x = c from (cross _ ((h.runs_window hx).mp rl)).1.mp el]
  exact ⟨hc, fun _ r => cross _ ((h.runs_window hx).mp r)⟩

lemma last_iff (hx : x ≠ 0) (r : b.Runs u x) :
    b.w (b.cut u x) = b.a ↔ u = b.last x :=
  ((h.down hx).2 u r).1

lemma last_day (hx : x ≠ 0) : Day (full b false) (b.last x) x :=
  h.day hx ((h.runs_window hx).mpr (Ioo_subset_Icc_self (h.down hx).1))

lemma hit (d : Day (full b false) u x) :
    b.w (land (full b false) u x) = b.a ↔ u = b.last x := by
  rw [← (h.one d).cut]
  exact h.last_iff d.ne (h.runs d)

lemma last_dir (hx : x ≠ 0) : b.last (dir x) = b.last x := by
  have d := h.last_day hx
  refine ((h.hit d.dir).mp ?_).symm
  rw [dir, land_smul _ _ _ (inv_pos.mpr (rad_pos_iff.mpr hx))]
  exact (h.hit d).mpr rfl

lemma last_cd (hx : x ≠ 0) : ContDiffAt ℝ k b.last x := by
  have d := h.last_day hx
  have r := h.runs d
  have e := (h.last_iff hx r).mpr rfl
  let F : V 3 × ℝ → ℝ := fun z => b.w (b.cut z.2 z.1)
  have cd : ContDiffAt ℝ k F (x, b.last x) := by
    have mem := r.2.2 _ ⟨r.1, le_rfl⟩
    have cw := (h.optical mem e.le).self_of_nhds.1
    exact (cw.comp (f := Function.uncurry b.cut) (b.last x, x) (h.cut_cd hx r)).comp
      (f := Prod.swap) (x, b.last x) (contDiffAt_snd.prodMk contDiffAt_fst)
  obtain ⟨v, hv, dv⟩ := h.crossing d e.le
  obtain ⟨g, hg, ge, graph⟩ := Tide.implicit cd h.low dv hv.ne
  have ht : Tendsto g (𝓝 x) (𝓝 (b.last x)) := ge ▸ hg.continuousAt
  obtain ⟨lo, hi⟩ := (h.down hx).1
  apply hg.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx, (tendsto_id.prodMk_nhds ht).eventually graph,
    ht.eventually (lt_mem_nhds lo),
    ht.eventually_lt (h.final_cd hx).continuousAt hi] with y hy eg h₁ h₂
  have r' := (h.runs_window hy).mpr ⟨le_of_lt h₁, h₂.le⟩
  exact ((h.last_iff hy r').mp ((eg.mpr rfl).trans e)).symm

lemma fold_calibration (cost : j + 3 ≤ k) : b.FoldCalibration j where
  toWindowCalibration := h.window_calibration cost
  last_cd hx := (h.last_cd hx).of_le (le_self_add.trans cost)
  last_between hx := (h.down hx).1
  last_iff := h.last_iff
  pre_iff hx r := ((h.down hx).2 _ r).2

end

/-! ## Section transversality -/

lemma foot (θ : sph 2) :
    tx 0 (sec θ • θ.1) ∈ b.K ∧ b.w (tx 0 (sec θ • θ.1)) = b.a :=
  (h.mark θ (h.size θ).1.le).mpr rfl

lemma spatial (hp : p ∈ b.K) (hw : b.w p ≤ b.a) :
    ∃ v : V 3, fderiv ℝ b.w p (tx 0 v) ≠ 0 := by
  let d := Coord.gradUp (full b false).f.g b.w p
  obtain ⟨_, hd, hn⟩ := (h.optical' hp hw).self_of_nhds
  have zero : fderiv ℝ b.w p d = 0 := (Tide.grad_bil (h.model.sliced p hp) b.w d).symm.trans hn
  by_contra! bad
  have eq : fderiv ℝ b.w p = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    let u := v - (v 0 / d 0) • d
    have hu : u 0 = 0 := by
      change v 0 - v 0 / d 0 * d 0 = 0
      rw [div_mul_cancel₀ _ hd.ne', sub_self]
    have e := bad (sp u)
    rw [← hu, tx_sp, hu] at e
    dsimp only [u] at e
    rwa [map_sub, map_smul, zero, smul_zero, sub_zero] at e
  unfold Coord.gradUp pd at hd
  rw [eq] at hd
  change 0 < (_ *ᵥ (0 : V 4)) 0 at hd
  rw [Matrix.mulVec_zero] at hd
  exact lt_irrefl _ hd

lemma radial_ne (θ : sph 2) :
    fderiv ℝ b.w (tx 0 (sec θ • θ.1)) (tx 0 θ.1) ≠ 0 := by
  obtain ⟨hp, he⟩ := h.foot θ
  have diff := (h.optical hp he.le).self_of_nhds.1.differentiableAt h.low
  obtain ⟨v, hv⟩ := h.spatial hp he.le
  let y := fun t : ℝ => sph.incl θ + t • v
  have dy : HasDerivAt y v 0 := by
    have d := (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at d
    exact d.const_add _
  let s := fun x : V 3 => sec (sph.toSph x) * (rad x)⁻¹
  let γ := fun t => s (y t) • tx 0 (y t)
  have y₀ : y 0 = sph.incl θ := by simp [y]
  have ne : y 0 ≠ 0 := y₀.symm ▸ sph.incl_ne_zero θ
  have s₀ : s (y 0) = sec θ := by simp only [y₀, s, sph.rad_incl, sph.toSph_incl, inv_one, mul_one]
  have γ₀ : γ 0 = tx 0 (sec θ • θ.1) := by
    dsimp only [γ]
    rw [s₀, y₀, ← tx_smul, mul_zero]
    rfl
  have eq : b.w ∘ γ =ᶠ[𝓝 0] fun _ => b.a := by
    filter_upwards [dy.continuousAt.eventually_ne ne] with t ht
    have e : dir (y t) = (sph.toSph (y t)).1 := (sph.incl_toSph ht).symm
    dsimp only [Function.comp_apply, γ, s]
    rw [← tx_smul, mul_zero, mul_smul, ← dir, e]
    exact (h.foot _).2
  have cs : ContDiffAt ℝ k (sec ∘ sph.toSph) (y 0) :=
    (cdAt_iff_contDiffAt (flat 3) line).mp
      ((h.sec_cd _).comp _ (sph.cdAt_toSph ne))
  have ds : DifferentiableAt ℝ s (y 0) :=
    (cs.differentiableAt h.low).mul ((differentiableAt_rad ne).inv (rad_pos_iff.mpr ne).ne')
  let r : ℝ := fderiv ℝ s (y 0) v
  have dγ : HasDerivAt γ (sec θ • tx 0 v + r • tx 0 θ.1) 0 := by
    have d : HasDerivAt (fun t => s (y t)) r 0 := ds.hasFDerivAt.comp_hasDerivAt 0 dy
    have d' := d.smul ((hasDerivAt_const 0 0).tx dy)
    rw [s₀, y₀] at d'
    exact d'
  rw [← γ₀] at diff
  intro bad
  have e := (diff.hasFDerivAt.comp_hasDerivAt 0 dγ).unique
    ((hasDerivAt_const 0 b.a).congr_of_eventuallyEq eq)
  rw [γ₀, map_add, map_smul, map_smul, bad, smul_zero, add_zero] at e
  exact (smul_ne_zero (h.size θ).1.ne' hv) e

lemma radial (θ : sph 2) :
    0 < fderiv ℝ b.w (tx 0 (sec θ • θ.1)) (tx 0 θ.1) := by
  obtain ⟨hp, he⟩ := h.foot θ
  have diff := (h.optical hp he.le).self_of_nhds.1.differentiableAt h.low
  have d := (hasDerivAt_id' (sec θ)).smul_const θ.1
  rw [one_smul] at d
  have de := diff.hasFDerivAt.comp_hasDerivAt (f := fun r => tx 0 (r • θ.1)) (sec θ)
    ((hasDerivAt_const _ 0).tx d)
  refine (h.radial_ne θ).lt_or_gt.resolve_left fun hn => ?_
  have hr := (h.size θ).2.trans h.large.ten
  obtain ⟨r, hf, hr⟩ := ((next_lt de hn).and (show
    ∀ᶠ r in 𝓝[>] (sec θ), r ∈ Ioo (sec θ) (10 * b.R) from Ioo_mem_nhdsGT hr)).exists
  exact hf.not_ge (he.le.trans
    ((h.floor_iff θ ((h.size θ).1.trans hr.1).le).mpr (Ioo_subset_Icc_self hr)).2)

end FoldPortrait

/-! ## Trimming the top

Replace the optical final boundary by decreasing the optical putative
barrier `w` by `δ * (1 + time)` near that boundary. Clamp above by
`a` first so we work with a continuous barrier.
-/

def clamp (b : Box) (p : V 4) := min (b.w p) b.a

def bound (b : Box) (δ : ℝ) (p : V 4) :=
  clamp b p - δ * (1 + p 0)

def trim (b : Box) (δ : ℝ) : Model :=
  { full b false with
    w := bound b δ
    K := {p ∈ b.K | 0 ≤ bound b δ p} }

variable {δ : ℝ}

structure Bite (b : Box) (δ : ℝ) : Prop where
  pos : 0 < δ
  room {p : V 4} : p ∈ b.K → δ * (1 + p 0) < b.a

lemma Bite.retain (s : Bite b δ) (hp : p ∈ b.K) (hw : b.a ≤ b.w p) :
    p ∈ (trim b δ).K ∧ 0 < (trim b δ).w p :=
  have hu : 0 < bound b δ p :=
    sub_pos.mpr (lt_min ((s.room hp).trans_le hw) (s.room hp))
  ⟨⟨hp, hu.le⟩, hu⟩

lemma tilt {g : V 4 → Mat 4 4} {f w : V 4 → ℝ}
    (hs : Sliced (g p)) (hδ : 0 < δ)
    (hw : 0 < Coord.gradUp g w p 0)
    (hn : bil (g p) (Coord.gradUp g w p) (Coord.gradUp g w p) = 0)
    (d : ∀ v, fderiv ℝ f p v = fderiv ℝ w p v - δ * v 0) :
    0 < Coord.gradUp g f p 0 ∧ bil (g p) (Coord.gradUp g f p) (Coord.gradUp g f p) < 0 := by
  have e : (fun i => pd i f p) = (fun i => pd i w p) - δ • (Pi.single 0 1 : V 4) := by
    funext i
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pd, d, pd]
    simp only [Pi.single_apply, eq_comm]
  have pos : 0 < Coord.gradUp g f p 0 := by
    rw [Coord.gradUp, e, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg hδ hs.inv_neg).trans hw)
  refine ⟨pos, ?_⟩
  rw [Tide.grad_bil hs, d, ← Tide.grad_bil hs, Tide.grad_bil_rev hs, d, ← Tide.grad_bil hs, hn]
  exact sub_neg.mpr ((sub_neg.mpr (mul_pos hδ hw)).trans (mul_pos hδ pos))

namespace FoldPortrait
variable (h : FoldPortrait b sec k)
include h

lemma clamp_cont (hp : p ∈ b.K) : ContinuousAt (clamp b) p := by
  rcases le_or_gt (b.w p) b.a with hw|hw
  · exact (h.optical hp hw).self_of_nhds.1.continuousAt.inf continuousAt_const
  · exact (continuousAt_const (y := b.a)).congr
      ((h.outside hp hw).mono fun _ hq => (min_eq_right hq.le).symm)

lemma bound_cont (hp : p ∈ b.K) : ContinuousAt (bound b δ) p :=
  (h.clamp_cont hp).sub (continuousAt_const.mul
    (continuousAt_const.add (continuous_apply 0).continuousAt))

lemma trim_top (s : Bite b δ) (hp : p ∈ b.K) (he : bound b δ p = 0) :
    let f := (full b false).f
    let d := Coord.gradUp f.g (bound b δ) p
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ k (bound b δ) q) ∧
    (0 < d 0 ∧ bil (f.g p) d d < 0) ∧
    (f.Ω p = 0 → 0 < p 0 ∧ bil (f.g p) (f.grad p) d < 0) := by
  have hw : b.w p < b.a := lt_of_not_ge fun ha => (s.retain hp ha).2.ne' he
  have op := h.optical' hp hw.le
  obtain ⟨cd, pos, null⟩ := op.self_of_nhds
  have eq : bound b δ =ᶠ[𝓝 p] fun q => b.w q - δ * (1 + q 0) := by
    filter_upwards [cd.continuousAt.eventually (gt_mem_nhds hw)] with q hq
    rw [bound, clamp, min_eq_left (le_of_lt hq)]
  have d (v) : fderiv ℝ (bound b δ) p v = fderiv ℝ b.w p v - δ * v 0 := by
    have de := (cd.differentiableAt h.low).hasFDerivAt.sub
      (((hasFDerivAt_apply 0 p).const_add 1).const_mul δ)
    rw [(de.congr_of_eventuallyEq eq).fderiv]
    rfl
  have sl := h.model.sliced p hp
  refine ⟨?_, tilt sl s.pos pos null d, fun hz => ?_⟩
  · filter_upwards [op, eq.eventuallyEq_nhds] with q hq eq
    exact (hq.1.sub (contDiffAt_const.mul
      (contDiffAt_const.add (contDiffAt_apply ℝ ℝ 0 q)))).congr_of_eventuallyEq eq
  · have tr := h.transverse' hp hw.le hz
    refine ⟨tr.1, ?_⟩
    rw [Tide.grad_bil_rev sl, d, ← Tide.grad_bil_rev sl]
    exact sub_neg.mpr (tr.2.trans (mul_pos s.pos
      (h.model.scri hp (fun e => by cases e.1) hz).1))

lemma trim_annulus (s : Bite b δ) (hr : rad x ∈ Icc b.R (10*b.R)) :
    tx 0 x ∈ (trim b δ).K ∧ 0 < (trim b δ).w (tx 0 x) :=
  s.retain (h.outer hr).1 (h.outer hr).2

lemma trim_strict (s : Bite b δ) : (trim b δ).Strict :=
  fun _ hp he => (h.trim_top s hp.1 he).2.1.2

lemma trim_valid (s : Bite b δ) : (trim b δ).Valid k where
  low := h.model.low
  high := h.model.high
  compact := by
    refine h.compact.of_isClosed_subset (closed_part h.compact.isClosed
      (fun p => 0 ≤ bound b δ p) ?_) (fun _ hp => hp.1)
    intro p hp hn
    filter_upwards [(h.bound_cont hp).eventually (gt_mem_nhds (not_le.mp hn))]
      with q hq using not_le.mpr hq
  exact_ hp := h.model.exact_ hp.1
  local_iff hp hv := by
    filter_upwards [h.model.local_iff hp.1 hv] with p e
    refine ⟨fun h' => ⟨(e.mp h'.1).1, (e.mp h'.1).2.1, h'.2⟩,
      fun ⟨ht, ho, hw⟩ => ⟨e.mpr ⟨ht, ho, ?_⟩, hw⟩⟩
    have hpos : 0 ≤ δ * (1 + p 0) := mul_nonneg s.pos.le (add_nonneg zero_le_one ht)
    have hc : 0 ≤ clamp b p := hpos.trans (sub_nonneg.mp hw)
    exact hc.trans (min_le_left _ _)
  scri hp := h.model.scri hp.1
  gap hp hw := gap_of_cont hw (h.bound_cont hp.1)
  cd_w hp hw := (h.trim_top s hp.1 hw).1
  top hp hw := let hu := (h.trim_top s hp.1 hw).2.1; ⟨hu.1, hu.2.le⟩
  transverse hp hw := (h.trim_top s hp.1 hw).2.2
  cone e := by cases e
  no_top e := by cases e
  radius := h.model.radius
  bottom hp := h.model.bottom hp.1
  rim x := ⟨fun ⟨hp,hz⟩ => (h.model.rim x).mp ⟨hp.1,hz⟩, fun hr =>
    ⟨(h.trim_annulus s ⟨h.large.ten.le.trans hr.ge, hr.le⟩).1,
     ((h.model.rim x).mpr hr).2⟩⟩
  plot_rim := h.model.plot_rim
  sleeve := h.model.sleeve

lemma trim_bottom (s : Bite b δ) :
    ∃ c > 0, ∀ x : V 3, rad x ∈ Icc (sec (sph.toSph x) - c) (10*b.R) →
      tx 0 x ∈ (trim b δ).K := by
  let F (z : ℝ × sph 2) := tx 0 ((sec z.2 - z.1) • sph.incl z.2)
  have fc : Continuous F := continuous_const.tx
    (((h.sec_cd.continuous.comp continuous_snd).sub continuous_fst).smul
      (sph.isometry_incl.continuous.comp continuous_snd))
  let m := trim b δ
  have v : m.Valid k := h.trim_valid s
  have ev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ θ ∈ univ, F (c, θ) ∈ m.K := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun θ _ => ?_
    have pt : F (0, θ) ∈ b.K ∧ b.w (F (0, θ)) = b.a := by
      simp only [F, sub_zero]
      exact h.foot θ
    obtain ⟨hp, hw⟩ := s.retain pt.1 pt.2.ge
    have ho := (v.Ω_nonneg hp).lt_of_ne (fun e =>
      lt_irrefl _ (h.transverse' pt.1 pt.2.le e.symm).1)
    have oc := (v.exact_mem hp).cd_Ω.continuousAt
    obtain ⟨r, hr, wr⟩ := v.gap hp hw
    have ct := fc.continuousAt (x := (0,θ))
    filter_upwards [ct.eventually (v.local_iff hp (fun e => by cases e.1)),
      ct.eventually (oc.eventually (lt_mem_nhds ho)), ct.eventually wr] with z e oz wz
    exact e.mpr ⟨le_rfl, le_of_lt oz, (hr.trans wz).le⟩
  obtain ⟨a, ha, ev⟩ := exists_Ico_subset_of_mem_nhds ev (exists_gt _)
  obtain ⟨c, hc, ca⟩ := exists_between ha
  refine ⟨c, hc, fun x hr => ?_⟩
  let θ : sph 2 := sph.toSph x
  have e : rad x • θ.1 = x := sph.rad_smul_incl_toSph x
  rcases le_total (sec θ) (rad x) with hu|hu
  · obtain ⟨hp, hw⟩ := (h.floor_iff θ (rad_nonneg x)).mpr ⟨hu, hr.2⟩
    rw [← e]
    exact (s.retain hp hw).1
  · have le : sec θ - rad x ≤ c := sub_le_comm.mp hr.1
    have hp := ev ⟨sub_nonneg.mpr hu, le.trans_lt ca⟩ θ trivial
    simp only [F, sub_sub_cancel] at hp
    rw [← e]
    exact hp

/-! ## Horizon in trimmed model -/

def horizon (b : Box) (p : V 4) := b.w p - b.a

omit h in
lemma dh (b : Box) (p : V 4) : fderiv ℝ (horizon b) p = fderiv ℝ b.w p :=
  fderiv_sub_const _

omit h in
lemma gradient (b : Box) (δ : ℝ) :
    Coord.gradUp (trim b δ).f.g (horizon b) =
      Coord.gradUp (full b false).f.g b.w := by
  funext p
  simp only [Coord.gradUp, pd, dh]
  rfl

omit h in
lemma skin_iff (s : Bite b δ) :
    p ∈ skin (trim b δ) (horizon b) ↔ p ∈ b.K ∧ b.w p = b.a :=
  ⟨fun hp => ⟨hp.1.1, sub_eq_zero.mp hp.2⟩, fun ⟨hp,he⟩ =>
    ⟨(s.retain hp he.ge).1, sub_eq_zero.mpr he⟩⟩

lemma skin_compact (s : Bite b δ) : IsCompact (skin (trim b δ) (horizon b)) := by
  rw [show skin (trim b δ) (horizon b) = {p ∈ b.K | b.w p = b.a} from
    Set.ext fun _ => skin_iff s]
  refine h.compact.of_isClosed_subset (closed_part h.compact.isClosed _ ?_) (fun _ hp => hp.1)
  intro p hp hn
  rcases lt_or_gt_of_ne hn with hw|hw
  · exact (h.optical hp hw.le).self_of_nhds.1.continuousAt.eventually_ne hn
  exact (h.outside hp hw).mono fun _ hq => hq.ne'

variable [CoastAPI]

lemma fits (s : Bite b δ) (hx : x ≠ 0)
    (fit : ∀ t ∈ Icc b.early u, 0 < bound b δ (land (full b false) t x)) :
    u < (trim b δ).late x := by
  by_contra! hu
  have co := CoastAPI.coast (h.trim_valid s)
  have d := Day.endDay co hx rfl
  exact (fit _ ⟨d.early, hu⟩).ne' ((d.top co rfl).mpr rfl)

section
variable [FrameAPI] [GeometryAPI] [CEFE.BridgeAPI]

lemma last_label (hx : x ≠ 0) : b.last (sph.toSph x).1 = b.last x := by
  show b.last (sph.incl _) = _
  rw [sph.incl_toSph hx, h.last_dir hx]

lemma last_lt (s : Bite b δ) (hx : x ≠ 0) : b.last x < (trim b δ).late x := by
  apply h.fits s hx
  intro t ht
  have d := (h.last_day hx).seg (Icc_subset_uIcc ht)
  refine (s.retain (d.mem h.coast) ?_).2
  rw [← (h.one d).cut]
  obtain ⟨e,l⟩ := (h.down hx).2 _ (h.runs d)
  rcases ht.2.eq_or_lt with eq|lt
  · exact (e.mpr eq).ge
  exact (l.mpr lt).le

lemma blade (s : Bite b δ) :
    Blade (trim b δ) k sec (fun θ => b.last θ.1) (horizon b) where
  compact := h.skin_compact s
  optical hp := by
    obtain ⟨mem,e⟩ := (skin_iff s).mp hp
    rw [gradient]
    exact (h.optical' mem e.le).mono fun _ ho => ⟨ho.1.sub contDiffAt_const, ho.2⟩
  scri hp hz := by
    obtain ⟨mem,e⟩ := (skin_iff s).mp hp
    have tr := h.transverse' mem e.le hz
    rw [Rig.grad, Tide.grad_bil (h.model.sliced _ mem)] at tr
    rw [gradient]
    exact tr
  before hp := by
    obtain ⟨mem,e⟩ := (skin_iff s).mp hp
    exact (s.retain mem e.ge).2
  bottom θ _ hr := (skin_iff s).trans (h.mark θ hr)
  radial θ := by rw [dh]; exact h.radial θ
  arrive x hx := by
    dsimp only
    rw [h.last_label hx, show (trim b δ).track = (full b false).track from rfl, track_tx]
    have d := h.last_day hx
    have g := h.one d
    have e := (h.hit d).mpr rfl
    have tr := h.transverse' (d.mem h.coast) e.le g.margin.scri
    refine ⟨tr.1, (skin_iff s).mpr ⟨d.mem h.coast, e⟩, ?_⟩
    rw [dh, g.track_time, map_smul, smul_eq_mul, ← Tide.grad_bil_rev g.sliced]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr g.buoy_pos) tr.2

lemma foldLens (s : Bite b δ) : FoldLens (trim b δ) k sec (fun θ => b.last θ.1) where
  window := rfl
  sec_pos θ := (h.size θ).1
  early_lt θ := (h.down (sph.incl_ne_zero θ)).1.1
  last_lt _ hx := (h.last_label hx).trans_lt (h.last_lt s hx)
  sec_cd := h.sec_cd
  last_cd θ :=
    ((cdAt_iff_contDiffAt (flat 3) line).mpr (h.last_cd (sph.incl_ne_zero θ))).comp
      θ (sph.cd_incl k θ)
  horizon := ⟨_, h.blade s⟩

end

/-! ## Retaining prescribed retarded times -/

omit [CoastAPI] in
lemma bite : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Bite b δ := by
  have e : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ b.K, δ * (1 + p 0) < b.a := by
    refine h.compact.eventually_forall_of_forall_eventually fun p _ => ?_
    have ct : ContinuousAt (fun z : ℝ × V 4 => z.1 * (1 + z.2 0)) (0, p) :=
      continuousAt_fst.mul (continuousAt_const.add
        (((continuous_apply 0).comp continuous_snd).continuousAt))
    exact ct.eventually (gt_mem_nhds ((zero_mul _).trans_lt h.a_pos))
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hd pos
  exact ⟨pos, fun hp => hd _ hp⟩

omit [CoastAPI] in
lemma room_of_cont (g : ℝ → V 3 → V 4) (cg : ContinuousAt (Function.uncurry g) (u,x))
    (mem : g u x ∈ b.K) (pos : 0 < clamp b (g u x)) :
    ∀ᶠ z in 𝓝 (((0 : ℝ), x), u),
      0 < bound b z.1.1 (g z.2 z.1.2) := by
  let F := fun z : (ℝ × V 3) × ℝ => g z.2 z.1.2
  let z : (ℝ × V 3) × ℝ := ((0,x),u)
  have cf : ContinuousAt F z :=
    cg.comp (x := z) (f := fun y : (ℝ × V 3) × ℝ => (y.2,y.1.2))
      (continuousAt_snd.prodMk continuousAt_fst.snd)
  have cb : ContinuousAt (fun y => bound b y.1.1 (F y)) z :=
    ((h.clamp_cont mem).comp (x := z) (f := F) cf).sub (continuousAt_fst.fst.mul
      (continuousAt_const.add ((continuous_apply 0).continuousAt.comp cf)))
  exact cb.eventually (lt_mem_nhds (sub_pos.mpr ((zero_mul _).trans_lt pos)))

lemma room (d : Day (full b false) u x) (lt : u < (full b false).late x) :
    ∀ᶠ z in 𝓝 (((0 : ℝ), x), u),
      0 < bound b z.1.1 (land (full b false) z.2 z.1.2) := by
  have co := h.coast
  have mem := d.mem co
  have pos : 0 < clamp b (land (full b false) u x) :=
    lt_min ((h.model.w_nonneg mem).lt_of_ne fun e => lt.ne ((d.top co rfl).mp e.symm)) h.a_pos
  obtain ⟨hf,ht⟩ := (day_iff co).mp d
  have cd : ContDiffAt ℝ k (Function.uncurry (land (full b false))) (u,x) :=
    (co.margin hf).self_of_nhds.cd_pos.comp (f := Function.uncurry (slot _)) (u,x) (cd_slot k ht)
  exact h.room_of_cont _ cd.continuousAt mem pos

lemma through (U : V 3 → ℝ)
    (dirU : ∀ x, x ≠ 0 → U (dir x) = U x)
    (cont : ∀ x, x ≠ 0 → ContinuousAt U x)
    (range : ∀ x, x ≠ 0 → U x ∈ Ico b.early ((full b false).late x)) :
    ∃ δ, Bite b δ ∧ ∀ x, x ≠ 0 → U x < (trim b δ).late x := by
  have ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x ∈ {x : V 3 | rad x = 1}, ∀ t ∈ uIcc b.early (U x),
      0 < bound b δ (land (full b false) t x) := by
    refine (isCompact_rad_eq 1).eventually_forall_of_forall_eventually fun x (hx : rad x = 1) => ?_
    have ne := rad_pos_iff.mp (hx.symm ▸ zero_lt_one : 0 < rad x)
    refine Evolution.eventually_uIcc tendsto_const_nhds
      ((cont x ne).comp (f := Prod.snd) (x := ((0 : ℝ),x)) continuousAt_snd) ?_
    obtain ⟨lo, hi⟩ := range x ne
    simp only [Function.comp_apply, uIcc_of_le lo]
    intro t ht
    rw [← nhds_prod_eq]
    have lt := ht.2.trans_lt hi
    exact h.room ⟨ne, ht.1, fun _ => lt.le⟩ lt
  obtain ⟨δ,s,hδ⟩ := (h.bite.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ,s, fun x hx => ?_⟩
  rw [← dirU x hx, ← Model.late_dir _ x]
  have hn : dir x ≠ 0 := rad_pos_iff.mp ((rad_dir hx).symm ▸ zero_lt_one)
  exact h.fits s hn fun t ht => hδ _ (rad_dir hx) t (Icc_subset_uIcc ht)

end FoldPortrait

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF
