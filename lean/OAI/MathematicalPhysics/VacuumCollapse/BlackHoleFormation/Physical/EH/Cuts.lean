module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH.Extent
import Mathlib.Analysis.Matrix.PosDef
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# The late cuts

Regular cuts of the horizon, and convergence of their metric area
densities to those of Kerr cuts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH

set_option autoImplicit false

/-! ## The graph cut at a positive time (including even the omitted point) -/

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter Topology Kerr SmoothBranching.Lor

open Area
open scoped _root_.Matrix

noncomputable def ring (d : Backdrop) (t : ℝ) (n : sph 2) : V 4 :=
  d.h.pt t (sph.incl n)

namespace Back
variable {d : Backdrop} {H L : ℝ} (h : Back d H L)
variable {t : ℝ} (ht : 0 < t)
include h ht

lemma ring_bulk (n) : ring d t n ∈ bulk :=
  h.pt_bulk ht (sph.rad_incl _)

lemma ring_gap (n) : d.h.gap (ring d t n) = 0 :=
  h.pt_gap ht.le (sph.rad_incl _)

lemma ring_ang : ang ∘ ring d t = sph.incl :=
  funext fun _ => h.pt_ang ht.le (sph.rad_incl _)

lemma ring_inj : Function.Injective (ring d t) := by
  have hi : Function.Injective (ang ∘ ring d t) := h.ring_ang ht ▸ Subtype.val_injective
  exact hi.of_comp

lemma pt_cd (n) : CdAt (flat 3) (flat 4) 3 (d.h.pt t) n :=
  cdAt_flat_iff.mpr (((Height.pt_cd (h.cd ht.le)).comp n
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide))

lemma ring_cd : Cd (sph 2) (flat 4) 3 (ring d t) :=
  fun n => (h.pt_cd ht _).comp n (sph.cd_incl _ n)

lemma ring_vec (n) (v) (hv : v ≠ 0) :
    (jac (sph 2) (flat 4) (ring d t) n *ᵥ v) 0 = 0 ∧
      jac (sph 2) (flat 4) (ring d t) n *ᵥ v ≠ 0 := by
  have hc := (h.ring_cd ht n).of_le (show 1 ≤ _ from by decide)
  constructor
  · let π : V 4 →L[ℝ] V 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0
    have e := jac_comp n (cdAt_flat_iff.mpr π.contDiff.contDiffAt) hc
    rw [show π ∘ ring d t = fun _ _ => t from rfl, jac_const] at e
    have hπ : π (jac (sph 2) (flat 4) (ring d t) n *ᵥ v) = 0 := by
      have := congrArg (· *ᵥ v) e.symm
      rwa [← Matrix.mulVec_mulVec, jac_flat_mulVec, π.fderiv, Matrix.zero_mulVec] at this
    exact congrFun hπ 0
  · intro he
    apply hv
    apply sph.frame_injective n
    have ca := cdAt_flat_iff.mpr
      (contDiffAt_ang (k := 1) (bulk_two (h.ring_bulk ht n)))
    rw [sph.frame, Matrix.mulVec_zero, ← h.ring_ang ht, jac_comp n ca hc,
      ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]

end Back

namespace Work
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Work D p d b C B H L f)

include h

lemma density_pos [Deck.API] {t : ℝ} (ht : 0 < t) (n) :
    0 < densitySq (k D) (ring d t) n := by
  apply Matrix.PosDef.det_pos
  have hs := h.sliced (h.ring_bulk ht n)
  refine posDef_iff_bil.mpr ⟨hs.isSymm.pull _, fun v hv => ?_⟩
  rw [bil_pull]
  obtain ⟨he, hn⟩ := h.ring_vec ht n v hv
  exact hs.bil_pos he hn

end Work

/-! ## Uniform convergence of cut area densities -/

section
open scoped VacuumCollapse.Extensions.Matrix
open scoped _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix

/-- Squared density with variable angular frame. -/
noncomputable def density (G : V 4 → Mat 4 4) (P : V 3 → V 4)
    (q : V 3 × Mat 3 2) : ℝ :=
  (pull (G (P q.1)) (jac (flat 3) (flat 4) P q.1 * q.2)).det

section
variable {G : ℝ → V 4 → Mat 4 4} {G₀ : V 4 → Mat 4 4}
variable {P : ℝ → V 3 → V 4} {P₀ : V 3 → V 4}
variable {q : V 3 × Mat 3 2}

lemma density_limit (hP : TendsCAt 20 atTop P P₀ q.1)
    (hG : TendsCAt 20 atTop G G₀ (P₀ q.1)) :
    Tendsto (fun z => density (G z.1) (P z.1) z.2)
      (atTop ×ˢ 𝓝 q) (𝓝 (density G₀ P₀ q)) := by
  have z : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
  have hd := ((hP.fderiv_right (m := 1) (by decide)).reindex tendsto_fst).tendsto_apply z.fst_nhds
  have hg := ((hP.andThen hG).reindex tendsto_fst).tendsto_apply z.fst_nhds
  have hj := (((matCL 4 3).symm.continuous.tendsto _).comp hd).matrix_mul z.snd_nhds
  simp only [density, jac_flat]
  exact ((hj.matrix_transpose.matrix_mul hg).matrix_mul hj).matrix_det

lemma density_close (hP : TendsCAt 20 atTop P P₀ q.1)
    (hG : TendsCAt 20 atTop G G₀ (P₀ q.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in atTop ×ˢ 𝓝 q, |density (G z.1) (P z.1) z.2 - density G₀ P₀ z.2| ≤ ε :=
  ((density_limit hP hG).sub
    (density_limit hP.contDiffAt.tendsCAt hG.contDiffAt.tendsCAt)).abs.eventually
      (ge_mem_nhds (by rwa [sub_self, abs_zero]))

end

lemma frame_bound {n : ℕ} (x : sph n) : ‖sph.frame x‖ ≤ 2 := by
  have hs (b : Bool) : |sph.sign b| = 1 := by cases b <;> simp [sph.sign]
  have hd : sph.denom (sph.side x) (sph.incl x) ≤ 2 := by
    rw [sph.denom, ← one_add_one_eq_two, add_le_add_iff_left]
    exact (le_abs_self _).trans (by rw [abs_mul, hs, one_mul]; exact sph.abs_le_one _ _)
  have h0 : 0 ≤ sph.denom (sph.side x) (sph.incl x) := zero_le_one.trans (sph.denom_side x)
  refine (Matrix.norm_le_iff (by norm_num)).mpr fun i j => le_trans ?_ hd
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) h0, sq_abs]
  calc
    _ ≤ sph.round x j j := by
      rw [sq, sph.round, Matrix.mul_apply]
      exact Finset.single_le_sum (fun k _ => mul_self_nonneg (sph.frame x k j))
        (Finset.mem_univ i)
    _ = _ := by rw [sph.round_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

noncomputable section

def P (d : Backdrop) (t : ℝ) (n : V 3) := polar 0 (d.h (t,n)) n

def P₀ (d : Backdrop) := polar 0 (Model.xPlus d.m.final)

def G {S : Scene} (D : Deck S) (t : ℝ) (z : V 4) := (k D).mat (z + tx t 0)

def pair (n : sph 2) := (sph.incl n, sph.frame n)

lemma pt_eq (d : Backdrop) (t : ℝ) : d.h.pt t = fun n => P d t n + tx t 0 := by
  ext1 n
  rw [Height.pt, P, polar, polar, ← tx_add, add_zero, zero_add]

namespace Work
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Work D p d b C B H L f)

include h

lemma profile (n) : TendsCAt 20 atTop (P d) (P₀ d) n := by
  have hg : TendsCAt 20 atTop (fun t n => d.h (t,n)) (fun _ => Model.xPlus d.m.final) n := by
    have e := ((tendsCAt_const (tendsto_const_nhds (x := (0:ℝ)))).prodMk
      tendsCAt_id).andThen (h.levels (0,n))
    simpa only [Function.comp_def, zero_add] using e
  have hc : ContDiffAt ℝ 20 (fun y : ℝ × V 3 => polar 0 y.1 y.2) (Model.xPlus d.m.final,n) :=
    contDiffAt_const.tx ((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_snd)
  exact (hg.prodMk tendsCAt_id).andThen hc.tendsCAt

lemma at_ring {t} (ht : 0 < t) (n) :
    densitySq (k D) (ring d t) n = density (G D t) (P d t) (pair n) := by
  have hp := (h.pt_cd ht (sph.incl n)).of_le (show 1 ≤ _ from by decide)
  change (pull ((k D).mat (d.h.pt t (sph.incl n)))
    (jac (sph 2) (flat 4) (d.h.pt t ∘ sph.incl) n)).det = _
  have e : jac (flat 3) (flat 4) (d.h.pt t) (sph.incl n) =
      jac (flat 3) (flat 4) (P d t) (sph.incl n) := by
    rw [pt_eq, jac_flat, fderiv_add_const, jac_flat]
  rw [jac_comp n hp (sph.cd_incl _ n), e, pt_eq]
  rfl

lemma at_limit (n) :
    (kerrCut D.R d.m.final n).det = density (kerrLimit D.R d.m.final) (P₀ d) (pair n) := by
  change (pull (kerrLimit D.R d.m.final (P₀ d (sph.incl n)))
    (jac (sph 2) (flat 4) (P₀ d ∘ sph.incl) n)).det = _
  have hp := cdAt_flat_iff.mpr ((h.profile (sph.incl n)).contDiffAt.of_le (show 1 ≤ _ from by decide))
  rw [jac_comp n hp (sph.cd_incl _ n)]
  rfl

lemma densities [Deck.API] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ n,
      |densitySq (k D) (ring d t) n - (kerrCut D.R d.m.final n).det| ≤ ε := by
  let K : Set (V 3 × Mat 3 2) := {n | rad n = 1} ×ˢ Metric.closedBall 0 2
  have hc : IsCompact K := (isCompact_rad_eq _).prod (isCompact_closedBall ..)
  have he : ∀ᶠ t in atTop, ∀ q ∈ K, |density (G D t) (P d t) q -
      density (kerrLimit D.R d.m.final) (P₀ d) q| ≤ ε := by
    refine hc.eventually_all fun q hq => density_close (h.profile q.1)
      (h.settles _ ?_) hε
    rw [P₀, x_polar _ (h.width.2.trans wallX_lt_two) hq.1]
    exact h.width
  filter_upwards [he, eventually_gt_atTop 0] with t he ht n
  rw [h.at_ring ht, h.at_limit]
  exact he _ ⟨sph.rad_incl n, mem_closedBall_zero_iff.mpr (frame_bound n)⟩

end Work
end
end

/-! ## Regular late cuts with controlled area -/

noncomputable section

def sectionMap {S : Scene} (D : Deck S) (p : Place S.N) (d : Backdrop) (t : ℝ) :=
  embed D p ∘ ring d t

def retained {S : Scene} (D : Deck S) (d : Backdrop) (t : ℝ) :=
  ring d t ⁻¹' patch D

namespace Long
variable {S : Scene} {D : Deck S} {p : Place S.N} {d : Backdrop} {b C B H L : ℝ} {f : News}
variable (h : Long D p d b C B H L f)

include h

lemma density [SurfaceAPI] {t} (ht : 0 < t) {n} (hn : n ∈ retained D d t) :
    densitySq p.g (sectionMap D p d t) n = densitySq (k D) (ring d t) n :=
  congrArg Matrix.det (SurfaceAPI.first_comp h.iso_patch.toLocalIso
    ((h.ring_cd ht n).of_le (by decide)) hn)

variable [PathTheory] [PushAPI]

lemma level {x} (hx : x ∈ embed D p '' patch D) :
    Level ((D.sky p).horizon univ) x := by
  let a := Function.invFunOn (embed D p) (patch D)
  have i := h.iso_patch.invFunOn
  have hz := (i.mapsTo hx).1
  have hg : CdAt (flat 4) line 4 d.h.gap (a x) :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr ((h.gap_cd hz).of_le (by decide))
  refine ⟨d.h.gap ∘ a, hg.comp _ ((i.cdAt hx).of_le (by decide)), ?_, ?_⟩
  · rw [jac_comp _ (hg.of_le (by decide)) ((i.cdAt hx).of_le (by decide))]
    intro e
    have he := congrArg (fun m : Mat 1 4 => m * (jac p.M (flat 4) a x)⁻¹) e
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (i.det _ hx)),
      Matrix.mul_one, Matrix.zero_mul, jac_eq_fderiv] at he
    exact h.gap_deriv hz ((map_eq_zero_iff _ (linCL (flat 4) line).symm.injective).mp he)
  · filter_upwards [i.isOpen.mem_nhds hx] with y hy
    exact ((Function.invFunOn_pos hy).2 ▸ h.horizon (i.mapsTo hy) :
      y ∈ _ ↔ d.h.gap (a y) = 0)

variable [Deck.API] {t : ℝ}

lemma cut [SurfaceAPI] (ht : 0 < t) :
    Cut p.g univ ((D.sky p).horizon univ) (retained D d t) (sectionMap D p d t) where
  domain := h.open_patch.preimage (h.ring_cd ht).continuous
  mem n hn := (h.horizon hn).mpr (h.ring_gap ht n)
  separated n hn m hm he := by
    apply h.ring_inj ht
    have nb := h.ring_bulk ht n
    have mb := h.ring_bulk ht m
    have hc := (h.sight.signal.map_causal hn.2 hm.2).mp he
    suffices eq : D.c.symm (ring d t n) = D.c.symm (ring d t m) from
      D.c.symm.injOn (h.target nb) (h.target mb) eq
    by_contra ne
    have lt := h.tick_lt (h.ok.late (bulk_half nb)) hc ne
    rw [h.tick_coord (bulk_domain nb), h.tick_coord (bulk_domain mb)] at lt
    exact lt_irrefl t lt
  cd n hn := ((h.iso_patch.cdAt hn).of_le (by decide)).comp _ (h.ring_cd ht n)
  pos n hn := by rw [h.density ht hn]; exact h.density_pos ht n
  level _ hn := h.level (mem_image_of_mem _ hn)

omit [PushAPI] in
lemma puncture (ht : 0 < t) : (retained D d t)ᶜ.Subsingleton := by
  obtain ⟨q, -, miss⟩ := h.omission
  have eq {n} (hn : n ∉ retained D d t) : ring d t n = q t :=
    ((miss _ (h.ring_bulk ht n) (h.ring_gap ht n)).mp
      (fun hr => hn ⟨h.ring_bulk ht n, hr⟩)).2
  exact fun _ hn _ hm => h.ring_inj ht ((eq hn).trans (eq hm).symm)

omit [Deck.API] in
lemma on_cut (ht : 0 < t) {y} (hy : y ∈ (D.sky p).hor) (he : tick D y = t) :
    p.e y ∈ sectionMap D p d t '' retained D d t := by
  have ht' := ht.trans_eq he.symm
  have hz := h.tick_patch hy.2 ht'
  have hl := late_of_pos ht'
  let n : sph 2 := ⟨_, ang_dot (bulk_two hz.1)⟩
  have eq : ring d t n = D.c y := by
    rw [← he, tick_late hl]
    exact Height.pt_repr (h.on_graph hy ht').2
  refine ⟨n, show ring d t n ∈ _ from eq.symm ▸ hz, ?_⟩
  change p.e (D.c.symm (ring d t n)) = _
  rw [eq, h.ok.left hl]

variable [LimitAPI] [GeoAPI] [NormalAPI] [KAPI] [Deck.SkyAPI] [SurfaceAPI]

public lemma late : Area.Late p.g univ ((D.sky p).horizon univ) (kerrCut D.R d.m.final) := by
  intro K hk hc ε hε
  obtain ⟨J, cj, sj, eq⟩ := h.sight.signal.compact_visible hc (subset_univ _)
  obtain ⟨T, bd⟩ := cj.bddAbove_image (h.tick_D.mono (sj.trans inter_subset_left))
  obtain ⟨t, ht, hT, close⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop T).and (h.densities hε))).exists
  refine ⟨_, _, h.cut ht, h.puncture ht, ?_, fun n hn => by rw [h.density ht hn]; exact close n⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := eq.symm ▸
    (show x ∈ K ∩ closure (D.sky p).visible from ⟨hx, (hk hx).1.1⟩)
  have ry := sj hy
  obtain ⟨w, hw, he, hyw⟩ := h.cross_hor ((h.sight.signal.map_horizon ry).mp (hk hx))
    ((bd (mem_image_of_mem _ hy)).trans hT)
  exact ⟨_, h.on_cut ht hw he, (h.sight.signal.map_causal ry hw.2).mpr hyw⟩

end Long
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH
