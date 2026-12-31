module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Collar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import Mathlib.Analysis.Calculus.TangentCone.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology

/-!
# AP solver

* Upgrade the ramified convergence of raw rays (`Stable.shot`) to the pack
  in the final coordinates. This means getting combined ordinary/ramified
  control on the change of coordinates. We do this by the ODE (radial
  derivative) plus the probe calculus.
* Extend through scri to get the actual solver (`solve`). This gives
  two-sided C¹ convergence, hence nondegeneracy of the coordinate change.
  So we can also verify the AP properties. This gives the stability result
  in full (`works`).
* Local version near a scri point (`local_solved`, `inactive`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set SmoothBranching.Cartan Kerr SmoothBranching.Coord Projective
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

open AP (depthVec)

/-!
## Trading radial derivatives for ordinary jets

Obtain probed convergence of the pack (including through second derivatives
of the metric) after raw change of variables.
-/
section

/-- Before extension. -/
def first (c : Cap) : Change := ⟨Y c, L c⟩

namespace Stable

variable [CurvatureAPI] {m : ℕ} {k j : ℕ∞ω} {r : Root Cap} {z : V 4}
variable (h : Stable m k r z)
include h
local notation "a₀" => anchor m z
local notation "s" => depthProbe r m z

lemma det_base : (r.ref.g (Y r.ref (power m a₀))).det ≠ 0 :=
  by rw [h.anchor_Y]; exact h.centered.self.metric.det_ne

lemma L_base : L r.ref (power m a₀) ≠ 0 :=
  by rw [h.anchor_L]; exact one_ne_zero

lemma germ :
    ∀ᶠ p in (s).loc, ∀ᶠ q in 𝓝 (power m p.2),
      HasTan q (depthVec q) (raw p.1) (G p.1 (raw p.1 q)) :=
  h.sample.eventually (h.reaches.mono fun _ a => ev_radial_raw a h.high)

lemma raw_one (hj : j+1 ≤ k) : (s).One j raw := by
  refine Upgrade.one h.pos h.good ?_ (h.shot.1.of_le hj) ?_
  · exact h.sample.eventually
      (h.reaches.mono fun _ a => cd_raw a le_rfl h.high (by decide))
  exact r.changeAt ((at_G h.shot.1 h.shot.2.1 h.det_base h.L_base).of_le (le_self_add.trans hj))
    (h.germ.mono fun _ g => g.self_of_nhds.eq.symm)

lemma radial_Y :
    ∀ᶠ p in (s).loc, K p.1 =ᶠ[𝓝 (power m p.2)] radial (Y p.1) :=
  h.germ.mono fun _ g => g.mono fun _ g => g.fst.eq.symm

-- The equation for K uses only through first metric derivatives,
-- so we can differentiate once more.

lemma radial_K_one (hj : j+1 ≤ k) :
    (s).One j (fun c => radial (K c)) := by
  have a := h.raw_one hj
  have b := (h.shot.2.1.g.lower (le_self_add.trans hj)).connection_one h.det_base
  exact ((a.pair (a.fst.comp b)).post (cd_accelOp h.L_base)).congr
    (h.germ.mono fun _ g => g.mono fun _ g => g.snd.fst.eq.symm)

lemma raw_two (hk : 5 ≤ k) (hj : j+1+1 ≤ k) :
    (s).Two j Y ∧ (s).Two j K ∧ (s).Two j L := by
  have cd : (s).Cd 2 raw := h.sample.eventually
    (h.reaches.mono fun _ a => cd_raw a (by decide) (le_trans (by decide) hk) (by decide))
  have a := h.raw_one hj
  have v := h.shot.1.of_le hj
  exact ⟨Upgrade.two h.pos h.good (cd.mono fun _ c => c.fst) v.fst
          (a.snd.fst.congr h.radial_Y),
    Upgrade.two h.pos h.good (cd.mono fun _ c => c.snd.fst) v.snd.fst (h.radial_K_one hj),
    Upgrade.two h.pos h.good (cd.mono fun _ c => c.snd.snd.fst) v.snd.snd.fst
      (a.snd.snd.snd.congr (h.germ.mono fun _ g => g.mono fun _ g => g.snd.snd.fst.eq.symm))⟩

-- Thus we have enough to transfer the metric pack (needs through
-- two derivatives of the multiplier and three of the chart).

lemma val_pack (hk : 5 ≤ k) (hj : j+4 ≤ k) :
    (s).Val j (fun c => pack ((first c).cap c)) := by
  have cd : (s).Cd 3 Y := h.sample.eventually
    (h.reaches.mono fun _ a => (cd_raw (j := 3) a (by decide) hk (by decide)).fst)
  have hj' : j+1+1+1+1 ≤ k := by simp only [add_assoc]; exact hj
  obtain ⟨y, v, l⟩ := h.raw_two hk hj'
  have d := Upgrade.third h.pos h.good cd
    ((h.shot.1.of_le (le_self_add.trans hj')).fst) (v.congr h.radial_Y)
  have e : j ≤ j+1+1 := le_self_add.trans le_self_add
  have F := h.shot.2.1
  have hj₀ := le_self_add.trans hj
  have p := Probe.fields_transfer 1 (y.lower e) d (l.lower e)
    (c := id) ⟨F.g.lower hj₀, F.d.of_le hj₀⟩
  simp only [← transfer_one]
  exact p.pack_val

lemma ref_Y : Y r.ref =ᶠ[𝓝[side] z] id :=
  h.centered.eventually.mono fun _ a => congrArg Prod.fst (raw_center a h.high)

lemma ref_L : L r.ref =ᶠ[𝓝[side] z] 1 :=
  h.centered.eventually.mono fun _ a => congrArg (fun p => p.2.2.1) (raw_center a h.high)

end Stable

lemma pack_change {z : V 4} {c : Cap} {σ τ : Change} (hz : z ∈ side)
    (hσ : ContDiffAt ℝ 3 σ.map z) (hτ : ContDiffAt ℝ 3 τ.map z)
    (lσ : ContDiffAt ℝ 2 σ.factor z) (lτ : ContDiffAt ℝ 2 τ.factor z)
    (hc : ContDiffAt ℝ 2 (fields c) (σ.map z))
    (e : σ.map =ᶠ[𝓝[side] z] τ.map) (el : σ.factor =ᶠ[𝓝[side] z] τ.factor) :
    pack (σ.cap c) =ᶠ[𝓝[side] z] pack (τ.cap c) := by
  rw [← transfer_one, ← transfer_one]
  refine pack_agree (cd_transfer 1 hσ lσ hc).fst
    (cd_transfer 1 hτ lτ ((e.self_of_nhdsWithin hz) ▸ hc)).fst ?_ ?_
  all_goals
    filter_upwards [e, el, side_first (hσ.of_le (by decide)) (hτ.of_le (by decide)) e]
      with q e l d
    have j : jacmat σ.map q = jacmat τ.map q := (matCL 4 4).injective (by
      rw [matCL_jacmat, matCL_jacmat, d])
  · simp only [transfer, pullback, j, e, l]
  · simp only [transfer, j, e, l]

lemma cap_id (c : Cap) : Change.cap ⟨id, 1⟩ c = c := by
  simp only [Change.cap, Cap.pull, id_eq, Pi.one_apply, one_pow, one_mul, one_smul, pullback_id,
    jacmat_id, pull4_one]

namespace Stable

variable [CurvatureAPI] {m : ℕ} {k j : ℕ∞ω} {r : Root Cap} {z : V 4}
variable (h : Stable m k r z)
include h

lemma reaches_ref : Along (Reached k r.ref) z :=
  ((r.focus _).eventually h.reaches).self_of_nhdsWithin h.good.1

lemma ref_pack (hk : 5 ≤ k) :
    pack ((first r.ref).cap r.ref) =ᶠ[𝓝[side] z] pack r.ref := by
  have cd := cd_raw (j := 3) h.reaches_ref (by decide) hk (by decide)
  have t := h.reaches_ref.self.2.1.cd_fields
  have v := pack_change (σ := first r.ref) (τ := ⟨id, 1⟩) h.good.1 cd.fst contDiffAt_id
    (cd.snd.snd.fst.of_le (by decide)) contDiffAt_const (t.of_le h.high₂) h.ref_Y h.ref_L
  rwa [cap_id] at v

omit [CurvatureAPI] in
lemma to_ram {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Cap → V 4 → F} {g₀ : V 4 → F}
    (cf : (depthProbe r m z).Val j f)
    (e : ∀ᶠ p in r.loc z, f p.1 p.2 = g p.1 p.2)
    (e₀ : f r.ref =ᶠ[𝓝[side] z] g₀) :
    Ram m j r.l g g₀ z :=
  Ram.of_anchor h.pos h.good (cf.congr (h.sample.eventually e)
    ((power_loc h.pos h.even h.good).eventually e₀))

end Stable

end

/-!
## Through-scri extension with C¹ convergence
-/
section

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}

section
open SmoothBranching.Seeley
variable {p : E × ℝ}

omit [NormedSpace ℝ E] in
lemma ev_touch (hp : 0 ≤ p.2) {B : ι × (E × ℝ) → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝[univ ×ˢ Ici 0] p, B z) :
    ∀ᶠ z in l ×ˢ 𝓝 p, ∀ t ∈ touch z.2.2, B (z.1, z.2.1, t) := by
  obtain ⟨I, hI, S, hS, H⟩ := mem_prod_iff.mp h
  have e : ∀ᶠ q in 𝓝 p, ∀ t ∈ touch q.2, (q.1, t) ∈ S := by
    rw [← nhdsWithin_univ, ← univ_prod_univ]
    refine eventually_touch (P := fun q => q ∈ S) ?_
    rw [touch_nonneg hp]
    rintro _ rfl
    exact hS
  filter_upwards [tendsto_fst hI, tendsto_snd.eventually e] with z hi h t ht
  exact H ⟨hi, h t ht⟩

/-- Two-sided C¹ convergence after extending, given one-sided control. -/
lemma seeley_zero [Seeley.Theory] {f : ι → E × ℝ → F} (hp : 0 ≤ p.2)
    (cd : ∀ᶠ z in l ×ˢ 𝓝[univ ×ˢ Ici 0] p, ContDiffAt ℝ 1 (f z.1) z.2)
    (t : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝[univ ×ˢ Ici 0] p) (𝓝 0))
    (d : Tendsto (fun z => fderiv ℝ (f z.1) z.2) (l ×ˢ 𝓝[univ ×ˢ Ici 0] p) (𝓝 0)) :
    TendsCAt 1 l (fun i => extend (f i)) (fun _ => 0) p := by
  let D : Set (E × ℝ) := univ ×ˢ Ici 0
  have u : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
  have c : ∀ᶠ z in l ×ˢ 𝓝 p, ContDiffAt ℝ 1 (extend (f z.1)) z.2 :=
    (ev_touch hp cd).mono fun _ h => contDiffAt_extend (by decide)
      (fun t ht => (h t ht).contDiffWithinAt)
  have n : Tendsto (fun z => jnormWithin 1 (f z.1) D z.2) (l ×ˢ 𝓝[D] p) (𝓝 0) := by
    have j := t.norm.max d.norm
    rw [norm_zero, norm_zero, max_self] at j
    refine j.congr' ?_
    filter_upwards [cd, tendsto_snd.eventually eventually_mem_nhdsWithin] with z cd hz
    rw [jnormWithin_succ' u hz, jnormWithin_zero,
        fderivWithin_eq_fderiv (u _ hz) (cd.differentiableAt one_ne_zero)]
  refine TendsCAt.of_tendsto_jnorm (k := 1) c (tendsto_order.mpr
    ⟨fun _ ha => .of_forall fun _ => ha.trans_le (jnorm_nonneg ..), ?_⟩)
  intro b hb
  obtain ⟨a, ha, e⟩ := exists_between hb
  have pos : 0 < cost 1 := zero_lt_one.trans_le (cost_one_le _)
  have d := div_pos ha pos
  filter_upwards [ev_touch hp cd, ev_touch hp (n.eventually (ge_mem_nhds d))] with z cd n
  exact (jnorm_extend_le (fun t ht => (cd t ht).contDiffWithinAt) d.le n).trans_lt
    (by rwa [mul_div_cancel₀ _ pos.ne'])

end

def readRay (p : V 4 × ℝ) := ray p.1 p.2

/-- Continue from physical side across past scri. -/
def continueFn (f : V 4 → F) (z : V 4) : F :=
  Seeley.extend (f ∘ readRay) (z, x z)

variable {z : V 4} {k : ℕ∞ω}

lemma continue_eq (f : V 4 → F) (hz : z ∈ side) : continueFn f z = f z := by
  rw [continueFn, Seeley.extend_nonneg (p := (z, x z)) hz, Function.comp_apply, readRay, ray_self]

lemma cd_read {p : V 4 × ℝ} (hp : x p.1 < 2) : ContDiffAt ℝ k readRay p :=
  cd_ray contDiffAt_fst contDiffAt_snd hp

lemma read_loc (hz : x z < 2) :
    Tendsto readRay (𝓝[univ ×ˢ Ici 0] (z, x z)) (𝓝[side] z) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact (cd_read (p := (z, x z)) (k := 0) hz).continuousAt.continuousWithinAt.tendsto.mono_right
      (by rw [readRay, ray_self])
  filter_upwards [continuousWithinAt_fst.eventually (ev_lt hz),
    continuousWithinAt_snd.eventually (gt_mem_nhds hz), eventually_mem_nhdsWithin]
    with p hx ht hp
  exact le_trans hp.2 (ray_x hx ht).ge

variable [Seeley.Theory]

lemma cd_touched (hk : k ≤ ∞) (hz : x z < 2) {f : V 4 → F}
    (cd : ∀ t ∈ Seeley.touch (x z), ContDiffAt ℝ k f (readRay (z, t))) :
    ContDiffAt ℝ k (continueFn f) z :=
  (Seeley.contDiffAt_extend hk (fun t ht =>
    ((cd t ht).comp (z, t) (cd_read hz)).contDiffWithinAt)).comp z
      (contDiffAt_id.prodMk (contDiffAt_x hz))

lemma cd_continue (hk : k ≤ ∞) (hz : x z ∈ Ico 0 2) {f : V 4 → F}
    (cd : ContDiffAt ℝ k f z) : ContDiffAt ℝ k (continueFn f) z := by
  refine cd_touched hk hz.2 ?_
  rw [Seeley.touch_nonneg hz.1]
  rintro _ rfl
  rwa [readRay, ray_self]

lemma ev_cd_continue (hk : k ≤ ∞) (hz : x z ∈ Ico 0 2) {f : V 4 → F}
    (cd : ∀ᶠ q in 𝓝[side] z, ContDiffAt ℝ k f q) :
    ∀ᶠ q in 𝓝 z, ContDiffAt ℝ k (continueFn f) q := by
  have e : ∀ᶠ p in 𝓝 (z, x z), ∀ t ∈ Seeley.touch p.2, ContDiffAt ℝ k f (readRay (p.1, t)) := by
    rw [← nhdsWithin_univ, ← univ_prod_univ]
    apply Seeley.eventually_touch (P := fun p => ContDiffAt ℝ k f (readRay p))
    rw [Seeley.touch_nonneg hz.1]
    rintro _ rfl
    exact (read_loc hz.2).eventually cd
  filter_upwards [ev_lt hz.2, (continuousAt_id.prodMk continuous_x.continuousAt).eventually e]
    with q h e using cd_touched hk h e

lemma continue_zero {f : ι → V 4 → F} (hz : x z ∈ Ico 0 2)
    (cd : ∀ᶠ p in l ×ˢ 𝓝[side] z, ContDiffAt ℝ 1 (f p.1) p.2)
    (t : Tendsto (fun p => f p.1 p.2) (l ×ˢ 𝓝[side] z) (𝓝 0))
    (d : Tendsto (fun p => fderiv ℝ (f p.1) p.2) (l ×ˢ 𝓝[side] z) (𝓝 0)) :
    TendsCAt 1 l (fun i => continueFn (f i)) (fun _ => 0) z := by
  let L := l ×ˢ 𝓝[univ ×ˢ Ici 0] (z, x z)
  have r : Tendsto (fun p => (p.1, readRay p.2)) L (l ×ˢ 𝓝[side] z) :=
    tendsto_fst.prodMk ((read_loc hz.2).comp tendsto_snd)
  have s : Tendsto Prod.snd L (𝓝 (z, x z)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have b := cd_read (p := (z, x z)) (k := 1) hz.2
  have c := s.eventually (b.eventually (by decide))
  have e := r.eventually cd
  refine (contDiffAt_id.prodMk (contDiffAt_x hz.2)).tendsCAt.andThen
    (seeley_zero (f := fun i => f i ∘ readRay) hz.1 ?_ (t.comp r) ?_)
  · filter_upwards [c, e] with p c e using e.comp _ c
  have u := (d.comp r).prodMk_nhds ((b.continuousAt_fderiv one_ne_zero).tendsto.comp s)
  refine ((continuousAt_fst.clm_comp continuousAt_snd).tendsto.comp u).congr' ?_
  filter_upwards [c, e] with p c e using
    (fderiv_comp _ (e.differentiableAt one_ne_zero) (c.differentiableAt one_ne_zero)).symm

end

/-!
## Through extension and verification of the solve
-/
section

def trivialFrame (z : V 4) := (z, (1 : ℝ))

def deviation (c : Cap) (z : V 4) := (Y c z, L c z) - trivialFrame z

def result (c : Cap) (z : V 4) := continueFn (deviation c) z + trivialFrame z

/-- The solver: the raw change with a through extension
(extend the deviation from (id, 1)). -/
public def solve (c : Cap) : Change := ⟨fun z => (result c z).1, fun z => (result c z).2⟩

variable {z : V 4} {k j : ℕ∞ω} {c : Cap}

lemma result_side (hz : z ∈ side) : result c z = (Y c z, L c z) := by
  rw [result, continue_eq _ hz, deviation, sub_add_cancel]

lemma solve_map (hz : z ∈ side) : (solve c).map z = Y c z :=
  congrArg Prod.fst (result_side hz)

lemma solve_factor (hz : z ∈ side) : (solve c).factor z = L c z :=
  congrArg Prod.snd (result_side hz)

public lemma solve_fixed (hz : x z = 0) : (solve c).map z = z ∧ (solve c).factor z = 1 :=
  ⟨(solve_map hz.ge).trans (Y_scri hz), (solve_factor hz.ge).trans (L_scri hz)⟩

lemma cd_trivial : ContDiffAt ℝ k trivialFrame z :=
  contDiffAt_id.prodMk contDiffAt_const

lemma cd_deviation (h : ContDiffAt ℝ k (raw c) z) : ContDiffAt ℝ k (deviation c) z :=
  (h.fst.prodMk h.snd.snd.fst).sub cd_trivial

lemma along_corner {P : V 4 → Prop} (hz : x z = 0)
    (h : ∀ᶠ q in 𝓝[side] z, P q) : Along P z := by
  refine ⟨⟨hz.ge, hz.trans_lt zero_lt_two⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  change ∀ᶠ q in 𝓝[side] (ray z u), _
  rwa [le_antisymm hu.2 (hz.trans_le hu.1), ray_self]

variable [Seeley.Theory]

lemma cd_result (hk : k ≤ ∞) (hz : x z ∈ Ico 0 2) (h : ContDiffAt ℝ k (raw c) z) :
    ContDiffAt ℝ k (result c) z :=
  (cd_continue hk hz (cd_deviation h)).add cd_trivial

lemma sm_result (h : Along (Reached k c) z) (hk : 3 ≤ k) (hz : x z = 0) :
    ∀ᶠ q in 𝓝 z, ContDiffAt ℝ ∞ (result c) q := by
  have g : Along (Reached ∞ c) z := by
    have t : ContinuousWithinAt (Y c) side z :=
      (cd_raw (j := 1) h le_rfl hk (by decide)).fst.continuousAt.continuousWithinAt
    apply along_corner hz
    filter_upwards [h.here, t.eventually (h.self.2.1.smooth (by rw [Y_scri hz, hz]))]
      with _ ⟨l, a, p⟩ d using
        ⟨l, {a with metric := {a.metric with contDiffAt := d.fst},
                    Ω := d.snd.fst, cd := d.snd.snd}, p⟩
  have cd := ev_cd_continue le_rfl g.1 (g.eventually.mono fun _ u =>
    cd_deviation (cd_raw u (by decide) le_rfl (by decide)))
  exact cd.mono fun _ h => h.add cd_trivial

def Fit (c : Cap) (z : V 4) : Prop :=
  (jacmat (solve c).map z).det ≠ 0 ∧
  (∀ᶠ q in 𝓝 z, (0 ≤ x ((solve c).map q) ↔ 0 ≤ x q) ∧
    (x ((solve c).map q) = 0 ↔ x q = 0))

lemma guided (h : Along (Reached k c) z) (fit : Fit c z)
    (hjk : j+1+2 ≤ k) (hj : j+1 ≤ ∞) :
    Guided j c (solve c).map (K c) (solve c).factor (vel c) z := by
  have cd := cd_result hj h.1 (cd_raw h le_add_self hjk
    (hj.trans_lt (by decide : ∞ < ω)).ne)
  have hk : 3 ≤ k := (add_le_add_left (le_add_self : 1 ≤ j+1) 2).trans hjk
  have dy := (cd.fst.of_le (le_add_self : 1 ≤ j+1)).differentiableAt one_ne_zero
  have dl := (cd.snd.of_le (le_add_self : 1 ≤ j+1)).differentiableAt one_ne_zero
  have t := (ev_radial_raw h hk).self_of_nhds
  have s : z ∈ side := h.1.1
  refine ⟨⟨cd.fst, fit.1, cd.snd.of_le le_self_add, ?_, fun hz =>
    (sm_result h hk hz).mono fun _ g => ⟨g.fst, g.snd⟩⟩,
    ⟨⟨dy, ?_⟩, ?_, ⟨dl, ?_⟩, ?_⟩, ?_, fit.2, solve_fixed, ?_⟩
  · rw [solve_factor s]; exact h.self.2.2
  · exact side_tan s (.of_diff dy) t.fst
      (eventually_mem_nhdsWithin.mono fun _ => solve_map)
  · rw [solve_map s, solve_factor s]
    exact t.snd.fst
  · exact side_tan s (.of_diff dl) t.snd.snd.fst
      (eventually_mem_nhdsWithin.mono fun _ => solve_factor)
  · rw [solve_map s, solve_factor s]
    exact t.snd.snd.snd
  · rw [solve_map s]
    exact h.self.2.1.mono (le_self_add.trans (le_self_add.trans hjk))
  · intro hz
    rw [K, vel, raw_scri hz]
    exact ⟨rfl, rfl⟩

namespace Stable

variable [CurvatureAPI] {m : ℕ} {r : Root Cap} (h : Stable m k r z)
include h

lemma through : TendsCAt 1 r.l result trivialFrame z := by
  have cd : ∀ᶠ p in r.loc z, ContDiffAt ℝ 1 (deviation p.1) p.2 :=
    h.reaches.mono fun _ a => cd_deviation (cd_raw a le_rfl h.high (by decide))
  have c0 := ((r.focus _).eventually cd).self_of_nhdsWithin h.good.1
  have e : deviation r.ref =ᶠ[𝓝[side] z] 0 := by
    filter_upwards [h.ref_Y, h.ref_L] with q e f
    rw [deviation, e, f, trivialFrame, id_eq, Pi.one_apply, sub_self]; rfl
  have a := h.raw_one (j := 0) h.high₁
  have v : (depthProbe r m z).One 0 deviation :=
    (a.fst.pair a.snd.snd.fst).sub (Probe.one_fixed (depth_conv h.good.2) cd_trivial)
  have b := power_anchor h.pos h.good.1
  have t := continue_zero h.good cd (h.limit v.val (by rw [b]; exact e.self_of_nhdsWithin h.good.1))
    (h.limit v.d (by
      rw [b, side_deriv h.good.1 (c0.differentiableAt one_ne_zero) (differentiableAt_const _) e]
      simp))
  exact (t.add cd_trivial.tendsCAt).congr (.of_forall fun _ => rfl)
    (.of_forall fun _ => zero_add _)

lemma fit : ∀ᶠ p in r.l ×ˢ 𝓝 z, Fit p.1 p.2 := by
  have t : TendsCAt 1 r.l (fun c => (solve c).map) id z := h.through.fst
  have j := (matCL 4 4).symm.continuous.continuousAt.tendsto.comp (t.tendsto_fderiv le_rfl)
  simp only [Function.comp_def, ← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply,
    jacmat_id] at j
  have sign := sign_stable h.good.2 t
    (.of_forall fun _ e => (congrArg x (solve_fixed e).1).trans e)
  rw [← nhdsWithin_univ] at sign
  have pu := puffWithin sign
  simp only [nhdsWithin_univ] at pu
  exact (j.matrix_det.eventually_ne (by rw [Matrix.det_one]; exact one_ne_zero)).and pu

lemma solved (hj : 2 ≤ j) (hj' : j+1 ≤ ∞) (hjn : j+1+2 ≤ k) :
    ∀ᶠ p in r.l ×ˢ 𝓝[side] z, Solved j (solve p.1) p.1 p.2 := by
  refine (ev_along (P := fun c => Guided j c (solve c).map (K c)
    (solve c).factor (vel c)) h.good ?_).mono fun _ => Guided.solved hj
  intro y hy
  have g := h.earlier hy
  filter_upwards [g.reaches, g.fit.filter_mono (prod_mono le_rfl nhdsWithin_le_nhds)]
    with p a f using guided a f hjn hj'

lemma ram_solve (hk : 5 ≤ k) (hj : j+4 ≤ k) :
    Ram m j r.l (fun c => pack ((solve c).cap c)) (pack r.ref) z ∧
    Ram m j r.l (fun c => (solve c).map) id z := by
  have ev : ∀ᶠ p in r.loc z, p.2 ∈ side :=
    tendsto_snd.eventually eventually_mem_nhdsWithin
  have a := h.shot.1.of_le (le_self_add.trans hj)
  refine ⟨h.to_ram (h.val_pack hk hj) ?_ (h.ref_pack hk),
    h.to_ram (f := Y) a.fst (ev.mono fun _ hp => (solve_map hp).symm) h.ref_Y⟩
  filter_upwards [ev, h.reaches] with p hp u
  have v := cd_raw (j := 3) u (by decide) hk (by decide)
  have c := cd_result (by decide) u.1 v
  exact (pack_change (σ := first p.1) hp v.fst c.fst
    (v.snd.snd.fst.of_le (by decide)) (c.snd.of_le (by decide))
    (u.self.2.1.cd_fields.of_le h.high₂)
    (eventually_mem_nhdsWithin.mono fun _ hy => (solve_map hy).symm)
    (eventually_mem_nhdsWithin.mono fun _ hy => (solve_factor hy).symm)).self_of_nhdsWithin hp

end Stable

public structure Works {ι : Type} (k m : ℕ) (l : Filter ι) (b : ι → Cap) (c : Cap) (z : V 4) :
    Prop where
  solved : ∀ᶠ p in l ×ˢ 𝓝[side] z, Solved k (solve (b p.1)) (b p.1) p.2
  pack : Ram m k l (fun i => pack ((solve (b i)).cap (b i))) (pack c) z
  map : Ram m k l (fun i => (solve (b i)).map) id z
  tends : TendsCAt 1 l (fun i => (solve (b i)).map) id z

/-- Stability for `solve`: given high order k, enough spare orders,
and convergence of admissible collars to a centered one along the radial
segment under a point, a change of variables producing AP gauge succeeds
locally at that point; and has the stated convergence. Using the same
choice at every point, so this can be combined with compactness.

Centering is only required where x≥0; convergence of maps in ordinary C¹
is even through x=0, despite allowing ramified convergence for inputs.
-/
public theorem works [CurvatureAPI] {ι : Type} {k m : ℕ} (hk : 10 ≤ k)
    (hm : 0 < m) (ev : Even m)
    {l : Filter ι} {c : Cap} {b : ι → Cap} {z : V 4} (hz : x z ∈ Ico 0 2)
    (center : ∀ y ∈ seg z, ∀ᶠ q in 𝓝[side] y, Center (k + 10) c q)
    (inputs : ∀ y ∈ seg z, ∀ᶠ p in l ×ˢ 𝓝[side] y, Admits (k + 10) (b p.1) p.2)
    (conv : ∀ y ∈ seg z, Ram m (k + 10) l (fun i => pack (b i)) (pack c) y) :
    Works k m l b c z := by
  let r := Root.adjoin l b c
  have hk₂ : 2 ≤ (k : ℕ∞ω) := by exact_mod_cast (show 2 ≤ k by omega)
  have hk₅ : 5 ≤ (k : ℕ∞ω) + 10 := (by decide : (5 : ℕ∞ω) ≤ 10).trans le_add_self
  have h : Stable m (k+10) r z := {
    pos := hm
    even := ev
    high := le_trans (by decide) hk₅
    top := by simp
    centered := ⟨hz, center⟩
    inputs := fun y hy => Root.ev_adjoin (inputs y hy)
      ((center y hy).mono fun _ h => h.toAdmits)
    conv := fun y hy p hp ht e => Root.at_adjoin (conv y hy p hp ht e) }
  have t : Tendsto b l r.l := Root.tendsto_adjoin
  obtain ⟨P, Y⟩ := h.ram_solve (j := k) hk₅ (add_le_add_right (by decide) _)
  refine ⟨?_, fun p hp ht e => (P p hp ht e).reindex t,
    fun p hp ht e => (Y p hp ht e).reindex t, (h.through.reindex t).fst⟩
  exact ((t.comp tendsto_fst).prodMk tendsto_snd).eventually
    (h.solved hk₂ (by rw [← Nat.cast_add_one]; exact WithTop.coe_le_coe.mpr le_top)
      (by rw [add_assoc]; exact add_le_add_right (by decide) _))

end

/-!
## Local success and inactivity

Without assuming proximity to a centered reference, we still
succeed locally; for local nondegeneracy we use that the initial
velocity points strictly inward.
-/
section

open SmoothBranching.Division
variable {z : V 4} {c : Cap}

/-- The oriented launch points into positive depth. -/
lemma inward_launch (hz : x z = 0) (h : ∀ᶠ q in 𝓝[side] z, Admits ∞ c q) :
    0 < fderiv ℝ x z (launch (c.g z)) := by
  have a := h.self_of_nhdsWithin hz.ge
  have e : ∀ᶠ q in 𝓝 z, x q = 0 → c.Ω q = 0 :=
    (eventually_nhdsWithin_iff.mp h).mono fun _ h e => (h e.ge).scri e
  have d := continuousAt_quot (contDiffAt_x a.lt) (a.Ω.of_le (by decide)) (dx_ne a.lt) e
  have pos : 0 ≤ quot x c.Ω z := by
    refine max_eq_left_iff.mp (side_close ⟨hz.ge, a.lt⟩ (d.max continuousAt_const) d ?_)
    filter_upwards [h] with q a hq
    apply max_eq_left
    exact (pos_of_mul_pos_left ((quot_mul a.scri).symm ▸ (a.law hq).pos) hq.le).le
  have f := a.launch_Ω hz
  rw [fderiv_eq_smul_quot (contDiffAt_x a.lt) hz (dx_ne a.lt)
    (a.Ω.differentiableAt (by decide)) e] at f
  exact pos_of_mul_pos_left (f.trans_gt zero_lt_one) pos

lemma local_fit (hz : x z = 0) (cy : ContDiffAt ℝ 1 (solve c).map z)
    (pos : 0 < fderiv ℝ x z (fderiv ℝ (solve c).map z (depthVec z))) :
    ∀ᶠ q in 𝓝 z, Fit c q := by
  let f := x ∘ (solve c).map
  have h := hz.trans_lt zero_lt_two
  have d := cy.differentiableAt one_ne_zero
  have fix := (solve_fixed (c := c) hz).1
  have sy := contDiffAt_x (k := 1) (show x ((solve c).map z) < 2 from (congrArg x fix).trans_lt h)
  have cf : ContDiffAt ℝ 1 f z := sy.comp z cy
  have e (q) (h : x q = 0) : f q = 0 := (congrArg x (solve_fixed h).1).trans h
  have cont := continuousAt_quot (contDiffAt_x h) cf (dx_ne h) (.of_forall e)
  have key (v) : fderiv ℝ x z (fderiv ℝ (solve c).map z v) =
      fderiv ℝ x z v * quot x f z := by
    have a := fderiv_eq_smul_quot (contDiffAt_x h) hz (dx_ne h)
      (cf.differentiableAt one_ne_zero) (.of_forall e) v
    unfold f at a
    rw [fderiv_comp _ (sy.differentiableAt one_ne_zero) d, fix] at a
    exact a
  rw [key, x_depthVec h, one_mul] at pos
  have det : (jacmat (solve c).map z).det ≠ 0 := by
    intro bad
    obtain ⟨v, ne, p⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
    rw [jacmat_mulVec] at p
    have hv := key v
    rw [p, map_zero] at hv
    exact ne ((scri_tan hz (eq_zero_of_ne_zero_of_mul_right_eq_zero pos.ne' hv.symm)
      (.of_diff d) (.id ..) (.of_forall fun _ h => (solve_fixed h).1)).symm.trans p)
  apply ((cy.jacmat (show 0+1 ≤ (1 : ℕ∞ω) by decide)).continuousAt.matrix_det.eventually_ne det).and
  apply Eventually.eventually_nhds
  filter_upwards [cont.eventually (lt_mem_nhds pos)] with q hq
  change (0 ≤ f q ↔ _) ∧ (f q = 0 ↔ _)
  rw [← quot_mul (e q)]
  exact ⟨mul_nonneg_iff_of_pos_left hq, mul_eq_zero_iff_left hq.ne'⟩

public lemma local_solved [Seeley.Theory] [CurvatureAPI] (hz : x z = 0)
    (h : ∀ᶠ q in 𝓝[side] z, Admits ∞ c q) :
    ∀ᶠ q in 𝓝[side] z, Solved ∞ (solve c) c q := by
  have a := h.self_of_nhdsWithin hz.ge
  have r : ray z 0 = z := by rw [← hz, ray_self]
  have hi : ContDiffAt ℝ 1 (init c) z := cd_init a.lt (by rw [r]; exact a.metric)
    (by decide : (1 : ℕ∞ω)+2 ≤ ∞)
  have hl : lives c z := by
    rw [lives, hz, init, r]
    apply (sys_good c).lives_refl
    change ContDiffAt ℝ 1 (G c ∘ Prod.snd) ((0 : ℝ), start c z)
    exact ContDiffAt.comp ((0 : ℝ), start c z)
      (cd_G a.metric zero_lt_one (by decide)) contDiffAt_snd
  have cd := cd_raw_one a.lt hi hl
  have cy : ContDiffAt ℝ 1 (solve c).map z :=
    (cd_result (by decide) ⟨hz.ge, a.lt⟩ cd).fst
  have t := radial_raw a.lt hi hl
  rw [raw_scri hz] at t
  have d : fderiv ℝ (solve c).map z (depthVec z) = launch (c.g z) :=
    side_tan hz.ge (.of_diff (cy.differentiableAt one_ne_zero)) t.fst
      (eventually_mem_nhdsWithin.mono fun _ => solve_map)
  have fit := local_fit hz cy (by rw [d]; exact inward_launch hz h)
  have reach : Along (Reached ∞ c) z := by
    apply along_corner hz
    have ty := cy.continuousAt.tendsto
    rw [(solve_fixed hz).1] at ty
    have cp : ContinuousAt (L c) z := cd.snd.snd.fst.continuousAt
    rw [eventually_nhdsWithin_iff]
    filter_upwards [fit, ev_lives hi.continuousAt hl,
      ty.eventually (eventually_nhdsWithin_iff.mp h),
      cp.eventually (lt_mem_nhds (by rw [L_scri hz]; exact zero_lt_one))]
        with q f l h p s
    exact ⟨l, (solve_map s) ▸ h (f.2.self_of_nhds.1.mpr s), p⟩
  have guided_ev :=
    (reach.eventually.and (fit.filter_mono nhdsWithin_le_nhds)).mono
      fun _ p => guided (j := ∞) p.1 p.2 le_rfl le_rfl
  exact (along_corner hz guided_ev).eventually.mono fun _ => Guided.solved (by decide)

open SmoothBranching.Seeley

public lemma inactive [CurvatureAPI] (hz : x z = 0)
    (h : ∀ᶠ q in 𝓝[side] z, Center ∞ c q) :
    ∀ᶠ q in 𝓝 z, (solve c).map q = q ∧ (solve c).factor q = 1 := by
  have a := along_corner hz h
  have e : deviation c =ᶠ[𝓝[side] z] 0 := by
    filter_upwards [a.eventually] with q h
    rw [deviation, Y, L, raw_center h (by decide)]
    exact sub_self _
  have ext : extend (deviation c ∘ readRay) =ᶠ[𝓝 (z, x z)] extend (fun _ => 0) := by
    rw [← nhdsWithin_univ, ← univ_prod_univ]
    apply extend_eventuallyEq
    rw [touch_nonneg hz.ge]
    rintro _ rfl
    exact (read_loc a.lt).eventually e
  filter_upwards [(continuousAt_id.prodMk continuous_x.continuousAt).eventually ext] with q p
  have eq : result c q = (q, 1) := by
    rw [id_eq] at p
    rw [result, continueFn, p, extend_zero, zero_add]; rfl
  exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar
