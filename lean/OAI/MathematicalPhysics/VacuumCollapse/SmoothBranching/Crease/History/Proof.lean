module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.History.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky.Build
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalVariationEinAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Diamond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar.SkyTest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PanelProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.ObstructionProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Exit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Further conclusions on the creased horizon

* Last cut: support argument for Lipschitz and nondifferentiability.
* Project through an earlier horizon slice: the two-label obstruction
  and convergent selection of arriving generators.
* Tip transmission and the constant-cap barrier for visible trapping.
* Assembly from the geometry, parametrization and sky results.

Especially compare manuscript Ii1–Ii2, Ik2 and Ij2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.History

set_option autoImplicit false

/-!
## Optical and Bondi coordinates

Derive corner regularity (compare Ii2, Ik2), given ambient achronality
and terminal data `Termini`. Each arriving generator supplies a linear
upper support test on optical labels via its terminal velocity. A
compactness property gives a uniform support angle and thus Lipschitz
control. Two different incoming directions give an obstruction to
differentiability; we include the transfer to Bondi coordinates.
-/

section
open Filter Set Topology
open scoped Matrix

local notation "Face" => line ×ᵐ sph 2

/-! ### Coordinate change -/

section
variable {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N}
  (E : F.End g h M B P D)

include E

theorem bondi_det {p} (hp : p ∈ F.dom) :
    (jac Face Face (fun y => (F.bondi y, y.2)) p).det ≠ 0 := by
  have hd := (E.frame.cd_bondi _ hp).hasJacAt le_rfl
  -- Nonzero u derivative; identity on angle.
  intro det
  obtain ⟨v, ne, ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  obtain ⟨⟨t, x⟩, rfl⟩ := (vprod 1 2).surjective v
  rw [(hd.prodMk hasJacAt_snd).jac, vstack_mulVec, sndMat_mulVec,
    ContinuousLinearEquiv.symm_apply_apply, map_eq_zero_iff _ (vprod 1 2).injective] at ker
  obtain ⟨ker, rfl⟩ := Prod.mk_eq_zero.mp ker
  have hb : HasVelAt Face (fun u => (u, p.2)) ((vprod 1 2) (1, 0)) p.1 :=
    (hasVelAt_line_iff.mpr (hasDerivAt_id _)).prodMk hasVelAt_const
  have d := hd.comp_hasVelAt (M := Face) (N := line) (f := fun u => (u, p.2)) p.1 hb
  have d := (hasVelAt_line_iff.mp d).unique (E.frame.deriv_bondi _ hp)
  have eq : (t, 0) = t 0 • ((1, 0) : V 1 × V 2) := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  rw [eq, map_smul] at ne ker
  rw [Matrix.mulVec_smul] at ker
  have tz : t 0 * F.lapse p = 0 := d ▸ congrFun ker 0
  exact ne (by rw [(mul_eq_zero.mp tz).resolve_right (E.frame.lapse_pos _ hp).ne', zero_smul])

theorem optical_differentiable {θ} (last : ∃ L, HasJacAt (sph 2) line (F.last B) L θ) :
    ∃ L, HasJacAt (sph 2) line (F.cut B) L θ := by
  have hp : (F.cut B θ, θ) ∈ F.dom := E.cut_lt θ
  have cd := (E.frame.cd_bondi _ hp).prodMk (cdAt_snd (sph.reg 2 1 _))
  obtain ⟨e, he, eq, inv⟩ := cd.local_inverse' le_rfl (bondi_det E hp)
  obtain ⟨_, J⟩ := last
  have d := (inv.hasJacAt le_rfl).comp (M := sph 2) (N := Face) (P := Face)
    (f := fun x => (F.last B x, x)) θ (J.prodMk hasJacAt_id)
  refine ⟨_, d.fst.congr_of_eventuallyEq ?_⟩
  have cont : ContinuousAt (fun x => (F.cut B x, x)) θ :=
    E.continuous_cut.continuousAt.prodMk_nhds continuousAt_id
  filter_upwards [cont (e.open_source.mem_nhds he)] with x hx
  exact congrArg Prod.fst ((congrArg e.symm (congrFun eq _)).trans (e.left_inv hx)).symm

omit E in
theorem lip_of_stereo {f : sph 2 → ℝ}
    (lip : ∀ b, LocallyLipschitz (f ∘ (sph.stereo b).symm)) :
    ∃ K, LipschitzWith K f := by
  suffices h : LocallyLipschitz f by
    obtain ⟨K, hf⟩ :=
      (locallyLipschitzOn_univ.mpr h).exists_lipschitzOnWith_of_compact isCompact_univ
    exact ⟨K, lipschitzOnWith_univ.mp hf⟩
  intro x
  let b := sph.side x
  let e := sph.stereo (n := 2) b
  have hx : x ∈ e.source := (sph 2).mem x
  obtain ⟨L, U, u, p⟩ := (sph.contDiffAt_proj b 1 hx).exists_lipschitzOnWith
  obtain ⟨K, S, v, q⟩ := lip b (e x)
  let W := e.source ∩ Subtype.val ⁻¹' U ∩ e ⁻¹' S
  have r := q.comp (p.comp (LipschitzWith.subtype_val _).lipschitzOnWith
    (s := W) (fun _ hy => hy.1.2)) (fun _ hy => hy.2)
  have w : W ∈ 𝓝 x := inter_mem (inter_mem (e.open_source.mem_nhds hx)
    (continuous_subtype_val.continuousAt u)) (e.continuousAt hx v)
  change LipschitzOnWith _ (fun y => f (e.symm (e y))) W at r
  refine ⟨K * (L * 1), W, w, fun y hy z hz => ?_⟩
  simpa only [e.left_inv hy.1.1, e.left_inv hz.1.1] using r hy hz

theorem lipschitz_both
    (lip : ∀ b, LocallyLipschitz (F.cut B ∘ (sph.stereo b).symm)) :
    (∃ K, LipschitzWith K (F.cut B)) ∧ (∃ K, LipschitzWith K (F.last B)) := by
  refine ⟨lip_of_stereo lip, lip_of_stereo fun b x => ?_⟩
  let e := sph.stereo (n := 2) b
  let y := (F.cut B (e.symm x), x)
  have c : CdAt (line ×ᵐ flat 2) Face 1 (Prod.map id e.symm) y :=
    CdAt.prodMap _ (reg_line _) ((sph.isChart b 1).symm_cdAt trivial)
  have hp : Prod.map id e.symm y ∈ F.dom := E.cut_lt _
  obtain ⟨_, U, u, p⟩ := ((cdAt_iff_contDiffAt (line ×ᵐ flat 2) line).mp
    ((E.frame.cd_bondi _ hp).comp y c)).exists_lipschitzOnWith
  obtain ⟨_, W, w, q⟩ := lip b x
  have r := q.prodMk LipschitzWith.id.lipschitzOnWith
  have eq : F.last B ∘ e.symm =
      (F.bondi ∘ Prod.map id e.symm) ∘ fun x => ((F.cut B ∘ e.symm) x, id x) := rfl
  rw [eq]
  exact ⟨_, _, inter_mem w ((r.continuousOn.continuousAt w) u),
    p.comp (r.mono inter_subset_left) (fun _ ha => ha.2)⟩

end

open Lor
/-! ### Arrival data before establishing corner regularity -/

variable {N : Mfd 4}

def Hit (g : Lor N) (P H : Set N) (x : N) (v : V 4) : Prop :=
  ∃ p, Arrival g P H p x ∧ Terminal g P p x v

/-- The geometric inputs. `compact` is a sequential compactness criterion:
some arrivals along a subsequence have terminal velocities converging
to one here. -/
structure Termini (g : Lor N) (P H : Set N) (h : Lor N)
    (F : Sky N) (B : Set N) : Prop where
  terminal : ∀ θ p,
    let x := corner F B θ
    Arrival g P H p x →
      Ici 0 ⊆ g.life P p ∧
      ∃ v, Terminal g P p x v ∧ h.causal x v ∧
        bil (h.mat x) v v = 0 ∧ F.dΩ x ⬝ᵥ v < 0
  crease : ∃ θ, Fold g P H (corner F B θ)
  compact {f : ℕ → sph 2} {θ} : Tendsto f atTop (𝓝 θ) →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ v, ∃ speeds : ℕ → V 4,
      Hit g P H (corner F B θ) v ∧ (∀ i, Hit g P H (corner F B (f (φ i))) (speeds i)) ∧
      Tendsto (fun i => (⟨corner F B (f (φ i)), speeds i⟩ : Tangent N)) atTop
        (𝓝 ⟨corner F B θ, v⟩)

/-! ### Terminal direction forces a support inequality -/

variable {F : Sky N} {g h : Lor N} {M P H B D : Set N}

-- Thus terminal velocity is also the actual derivative (limiting secant)
-- in the negative-reciprocal parameter.

theorem slope_top {f f' : ℝ → V 4} {x v : V 4}
    (hf : Tendsto f atTop (𝓝 x))
    (d : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (vel : Tendsto (fun t => t ^ 2 • f' t) atTop (𝓝 v)) :
    Tendsto (fun t => t • (x - f t)) atTop (𝓝 v) := by
  rw [tendsto_pi_nhds]
  intro i
  have a : Tendsto (fun t => x i - f t i) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := x i)).sub (tendsto_pi_nhds.mp hf i)
  have b := HasDerivAt.lhopital_zero_atTop
    (d.mono (fun t h => (hasDerivAt_pi.mp h i).const_sub (x i)))
    ((eventually_gt_atTop 0).mono (fun t ht => hasDerivAt_inv ht.ne'))
    ((eventually_gt_atTop 0).mono (fun t ht =>
      neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ht.ne'))))
    a tendsto_inv_atTop_zero (l := 𝓝 (v i))
    (by simpa [mul_comm] using tendsto_pi_nhds.mp vel i)
  simpa [mul_comm] using b

lemma Terminal.slope [GeoAPI] (reg : g.Regular 2 P) {p x v}
    (t : Terminal g P p x v) (life : Ici 0 ⊆ g.life P p) :
    Tendsto (g.pos P p) atTop (𝓝 x) ∧
    Tendsto (fun u => u • (N.chart x x - N.chart x (g.pos P p u))) atTop (𝓝 v) := by
  obtain ⟨pos, vel⟩ := (Tangent.tendsto_iff x (by exact N.mem x)).mp t
  change Tendsto (g.pos P p) _ _ at pos
  refine ⟨pos, slope_top (f' := Tangent.coord N (N.chart x) ∘ g.flow P p)
    (((N.chart x).continuousAt (N.mem x)).tendsto.comp pos) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 0, pos.eventually
      ((N.chart x).open_source.mem_nhds (N.mem x))] with u hu h
    exact (Lives.hasVelAt_pos (life hu) reg).chart (N.isChart x) h
  · simp only [Function.comp_def, Tangent.coord_smul] at vel
    simpa only [Function.comp_def, Tangent.coord, jac_chart, Matrix.one_mulVec] using vel

lemma toward {c : Cone 4} (good : c.Good) {v w} (cv : c.causal v)
    (nv : bil c.g v v = 0) (neg : bil c.g v w < 0) :
    ∃ C : ℝ, 0 < C ∧ c.time (C • v + w) := by
  obtain ⟨C, lt⟩ := exists_gt (max 0 (bil c.g w w / (-(2 * bil c.g v w))))
  obtain ⟨hC, h⟩ := max_lt_iff.mp lt
  replace h := (div_lt_iff₀ (neg_pos.mpr (by linarith only [neg]))).mp h
  have n : bil c.g (C • v + w) (C • v + w) < 0 := by
    rw [bil_add_self good.isSymm, bil_smul_left, bil_smul_left, bil_smul_right, nv]
    linarith only [h]
  exact ⟨_, hC, good.time_of_causal (good.causal_of_bil_neg cv n.le (by
    rwa [bil_add_right, bil_smul_right, nv, mul_zero, zero_add])) n⟩

noncomputable abbrev point (F : Sky N) (B : Set N) (θ : sph 2) : Face :=
  (F.cut B θ, θ)

structure Context (g h : Lor N) (M P H : Set N) (F : Sky N) (B D : Set N) : Prop where
  sky : F.End g h M B P D
  reg : g.Regular 2 P
  good : h.GoodOn univ
  achron : ∀ x ∈ H, ∀ y ∈ closure M, ¬ h.Chron univ x y
  data : Termini g P H h F B

namespace Context

variable (d : Context g h M P H F B D)
variable {θ : sph 2}

include d

lemma life {p} (a : Arrival g P H p (corner F B θ)) : Ici 0 ⊆ g.life P p :=
  (d.data.terminal _ _ a).1

lemma dom : point F B θ ∈ F.dom := d.sky.cut_lt θ

lemma test {v} (e : Hit g P H (corner F B θ) v) :
    let x := corner F B θ
    h.causal x v ∧ bil (h.mat x) v v = 0 ∧ bil (h.mat x) v (F.generator (point F B θ)) < 0 := by
  obtain ⟨p, a, t⟩ := e
  obtain ⟨-, w, u, cu, nu, neg⟩ := d.data.terminal _ _ a
  have eq : v = w := congrArg Tangent.vec (tendsto_nhds_unique t u)
  subst w
  refine ⟨cu, nu, ?_⟩
  change v ⬝ᵥ ((h.mat (F.e (point F B θ))) *ᵥ _) < 0
  rw [d.sky.frame.normalization _ d.dom, dotProduct_smul, dotProduct_comm v]
  exact mul_neg_of_pos_of_neg (d.sky.frame.lapse_pos _ d.dom) neg

variable [GeoAPI] [PathTheory]

/-- Displacement support test. Moving away from the corner with strict
negative pairing forces leaving the closure: at comparable displacement
we are timelike to the future of the approaching generator. -/
lemma support {v} (e : Hit g P H (corner F B θ) v)
    {c : ℝ → N} {w} (cx : c 0 = corner F B θ) (dc : HasVelAt N c w 0)
    (neg : bil (h.mat (corner F B θ)) v w < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∉ closure M := by
  obtain ⟨cv, nv, -⟩ := d.test e
  obtain ⟨p, a, term⟩ := e
  let x := corner F B θ
  obtain ⟨C, pos, time⟩ := toward (d.good.good x trivial) cv nv neg
  obtain ⟨U, nU, V, nV, cone⟩ := d.good.chron_displacement' univ_mem time
  have vel := dc.chart (N.isChart x) (cx.symm ▸ N.mem x)
  rw [cx, jac_chart, Matrix.one_mulVec] at vel
  have dx := (hasDerivAt_iff_tendsto_slope.mp vel).mono_left (nhdsGT_le_nhdsNE 0)
  let b (t : ℝ) := t⁻¹ / C
  have tb : Tendsto b (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.atTop_div_const pos
  obtain ⟨lim, slope⟩ := Terminal.slope d.reg term (d.life a)
  have td := ((slope.comp tb).const_smul C).add dx
  have cc : Tendsto c (𝓝[>] 0) (𝓝 (corner F B θ)) := cx ▸ dc.continuousAt.continuousWithinAt
  filter_upwards [tb.eventually (eventually_ge_atTop 0), (lim.comp tb) nU, cc nU,
    td nV, self_mem_nhdsWithin] with t hb hu hc hv ht
  have nh := a.horizon _ ⟨d.life a hb, hb⟩
  intro hm
  apply d.achron _ nh _ hm
  refine cone _ hu _ hc _ (inv_pos.mpr ht) ?_
  simp only [x, Set.mem_preimage, Function.comp_apply, slope_def_module, sub_zero, cx,
    smul_smul, b, mul_div_cancel₀ _ pos.ne', ← smul_add] at hv
  rw [add_comm, sub_add_sub_cancel] at hv
  exact hv

end Context

/-! ### Fold obstruction to differentiability -/

-- Two different incoming velocities and the velocity along Scri:
-- too many null directions orthogonal to a 2-plane in 4 dimensions.

lemma three_null {m : Mat 4 4} (sym : m.IsSymm)
    (L : V 2 →ₗ[ℝ] V 4) (inj : Function.Injective L)
    {u v w} (nu : bil m u u = 0) (nv : bil m v v = 0) (nw : bil m w w = 0)
    (uw : bil m u w < 0) (vw : bil m v w < 0) (uv : bil m u v < 0)
    (orthU : ∀ z, bil m u (L z) = 0)
    (orthV : ∀ z, bil m v (L z) = 0)
    (orthW : ∀ z, bil m w (L z) = 0) :
    False := by
  -- Two of them and the angular plane would already give a basis.
  let R : (ℝ × ℝ × V 2) →ₗ[ℝ] V 4 :=
    (LinearMap.id.smulRight u).coprod ((LinearMap.id.smulRight v).coprod L)
  have r (a b z) : R (a, b, z) = a • u + (b • v + L z) := rfl
  have p (a b z) : bil m u (R (a, b, z)) = b * bil m u v := by
    simp [r, bil_add_right, bil_smul_right, nu, orthU]
  have q (a b z) : bil m v (R (a, b, z)) = a * bil m u v := by
    simp [r, bil_add_right, bil_smul_right, nv, orthV, bil_comm sym v u]
  have surj : Function.Surjective R := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [V]),
      injective_iff_map_eq_zero]
    rintro ⟨a, b, z⟩ rz
    specialize p a b z
    specialize q a b z
    rw [rz, bil_zero_right, eq_comm, mul_eq_zero, or_iff_left uv.ne] at p q
    subst b a
    simp [r, map_eq_zero_iff L inj] at rz
    subst z; rfl
  obtain ⟨⟨a, b, z⟩, rw'⟩ := surj w
  have bp : 0 < b := pos_of_mul_neg_left ((p a b z) ▸ (rw' ▸ uw)) uv.le
  have ap : 0 < a := pos_of_mul_neg_left ((q a b z) ▸ (rw' ▸ vw)) uv.le
  have t : bil m w (R (a, b, z)) < 0 := by
    rw [r, bil_add_right, bil_add_right, orthW, add_zero,
      bil_smul_right, bil_smul_right, bil_comm sym w u, bil_comm sym w v]
    exact add_neg (mul_neg_of_pos_of_neg ap uw) (mul_neg_of_pos_of_neg bp vw)
  exact t.ne (by rw [rw', nw])

lemma generator_col (F : Sky N) (x : Face) :
    jac Face N F.e x *ᵥ (vprod 1 2 (1, 0)) = F.generator x := by
  rw [show vprod 1 2 (1, 0) = Pi.single 0 1 by ext i; fin_cases i <;> rfl,
    Matrix.mulVec_single_one]; rfl

namespace Context

variable (d : Context g h M P H F B D)
include d

variable [GeoAPI] [PathTheory]

lemma nondiff {θ : sph 2} (fold : Fold g P H (corner F B θ)) :
    ¬ ∃ L, HasJacAt (sph 2) line (F.cut B) L θ := by
  rintro ⟨L, hL⟩
  let x := point F B θ
  let m := h.mat (F.e x)
  let J := jac Face N F.e x
  let w := F.generator x
  let R : V 2 →ₗ[ℝ] V 4 :=
    J.mulVecLin ∘ₗ (vprod 1 2).toLinearMap ∘ₗ L.mulVecLin.prod LinearMap.id
  have inj : Function.Injective R := (d.sky.frame.inj_jac_e _ d.dom).comp
    ((vprod 1 2).injective.comp (fun _ _ eq => congrArg Prod.snd eq))
  have pos {u} (hu : Hit g P H (corner F B θ) u) (z) : 0 ≤ bil m u (R z) := by
    obtain ⟨c, rfl, dc⟩ := exists_hasVelAt (M := sph 2) 0 θ z
    have vel := (d.sky.frame.cd_e _ d.dom).hasJacAt le_rfl |>.comp_hasVelAt 0
      ((hL.comp_hasVelAt 0 dc).prodMk dc)
    refine le_of_not_gt fun neg => ?_
    obtain ⟨t, nt⟩ := (d.support hu rfl vel neg).exists
    exact nt ((d.sky.corner _ (d.sky.cut_lt _) _).mpr le_rfl)
  have orth {u} (hu : Hit g P H (corner F B θ) u) (z) : bil m u (R z) = 0 := by
    have n := pos hu (-z)
    rw [map_neg, bil_neg_right, neg_nonneg] at n
    exact n.antisymm (pos hu z)
  have annihilate (t) : bil m w (J *ᵥ t) = 0 := by
    dsimp only [w, J, m]
    rw [← generator_col, d.sky.frame.round _ d.dom, ContinuousLinearEquiv.symm_apply_apply]
    exact bil_zero_left ..
  have nw : bil m w w = 0 := by
    simpa only [J, generator_col] using annihilate (vprod 1 2 (1, 0))
  obtain ⟨p, q, u, v, a, b, s, t, diff⟩ := fold
  have hu : Hit g P H (corner F B θ) u := ⟨p, a, s⟩
  have hv : Hit g P H (corner F B θ) v := ⟨q, b, t⟩
  obtain ⟨cu, nu, uw⟩ := d.test hu
  obtain ⟨cv, nv, vw⟩ := d.test hv
  have good := d.good.good (F.e x) trivial
  exact three_null good.isSymm R inj nu nv nw uw vw
    (good.bil_neg_of_not_sameRay cu cv diff)
    (orth hu) (orth hv) (fun _ => annihilate _)

end Context

/-! ### Uniform one-sided supports imply Lipschitz -/

def Support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), f (x + t • v) < f x + t

-- Mean value argument. If at all points nearby we control (from
-- above) short positive secants in a ball of velocities, then the
-- control propagates the length of an entire segment.

lemma lip_of_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (cont : Continuous f)
    (sup : ∀ x, ∀ᶠ z in 𝓝 (x, (0 : E)), Support f z.1 z.2) :
    LocallyLipschitz f := by
  intro p
  obtain ⟨r, rp, s⟩ := Metric.mem_nhds_iff.mp (sup p)
  let U := Metric.ball p r
  have bound {x y} (hx : x ∈ U) (hy : y ∈ U) : f y - f x ≤ (2 / r) * dist x y := by
    by_cases he : x = y
    · simp [he]
    let L := (2 / r) * dist x y
    have dp := dist_pos.mpr he
    have lp : 0 < L := by unfold L; positivity
    let v := L⁻¹ • (y - x)
    have short : ‖v‖ < r := by
      unfold v
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr lp.le),
        inv_mul_lt_iff₀ lp, ← dist_eq_norm, dist_comm]
      dsimp only [L]
      field_simp
      linarith only [dp]
    have c : Continuous fun t : ℝ => f (x + t • v) - t := by fun_prop
    obtain ⟨t, ht, m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lp.le) c.continuousOn
    -- After subtracting t, the minimum must be at the right end,
    -- by the strict inequality in `Support`.
    have top : t = L := by
      by_contra ne
      have step : Support f (x + t • v) v := by
        apply @s (x + t • v, v)
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simpa⟩
        have rat : t / L ∈ Icc 0 1 :=
          ⟨div_nonneg ht.1 lp.le, (div_le_one lp).mpr ht.2⟩
        have h := (convex_ball p r).mapsTo_lineMap hx hy rat
        rw [AffineMap.lineMap_apply_module', div_eq_mul_inv, mul_smul, add_comm] at h
        exact h
      obtain ⟨u, lt, hu⟩ := (step.and
        (Ioo_mem_nhdsGT (sub_pos.mpr (ht.2.lt_of_ne ne)))).exists
      have w : t + u ∈ Icc 0 L := ⟨add_nonneg ht.1 hu.1.le, by linarith only [hu.2]⟩
      have b := m w
      simp only [Set.mem_ofPred_eq, add_smul, ← add_assoc] at b
      linarith only [b, lt]
    subst t
    have b := m (left_mem_Icc.mpr lp.le)
    simp [v, lp.ne'] at b
    linarith only [b]
  refine ⟨⟨2 / r, by positivity⟩, U, Metric.ball_mem_nhds _ rp, ?_⟩
  erw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by rw [dist_comm]; exact bound hy hx, bound hx hy⟩

local notation "Label" => line ×ᵐ flat 2

lemma tangent_limit {f : Label → N} {x : Label} {v : V 3}
    {z : ℕ → Label} {w : ℕ → V 3}
    (d : CdAt Label N 1 f x) (dz : ∀ n, CdAt Label N 1 f (z n))
    (zx : Tendsto z atTop (𝓝 x)) (wv : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => (⟨f (z n), jac Label N f (z n) *ᵥ w n⟩ : Tangent N)) atTop
      (𝓝 ⟨f x, jac Label N f x *ᵥ v⟩) := by
  have base := d.continuousAt.tendsto.comp zx
  let e := N.chart (f x)
  have he := N.isChart (f x)
  have hx : f x ∈ e.source := N.mem _
  have eq (y s) (dy : CdAt Label N 1 f y) (hy : f y ∈ e.source) :
      Tangent.coord N e ⟨f y, jac Label N f y *ᵥ s⟩ =
        linChart (flat 4) (fderiv ℝ (e ∘ f) y ((linChart Label).symm s)) := by
    rw [← jac_mulVec, jac_comp _ (he.cdAt hy) dy, ← Matrix.mulVec_mulVec]
    rfl
  refine (Tangent.tendsto_iff_chart he hx).mpr ⟨base, ?_⟩
  have c := (cdAt_iff_contDiffAt Label (flat 4)).mp ((he.cdAt hx).comp x d)
  have a : ContinuousAt (fun p : Label × V 3 =>
      fderiv ℝ (e ∘ f) p.1 ((linChart Label).symm p.2)) (x, v) :=
    ((c.continuousAt_fderiv one_ne_zero).comp continuousAt_fst).clm_apply
      ((linChart Label).symm.continuous.continuousAt.comp continuousAt_snd)
  have t := a.tendsto.comp (zx.prodMk_nhds wv)
  rw [eq _ _ d hx]
  refine (((linChart (flat 4)).continuous.tendsto _).comp t).congr' ?_
  filter_upwards [base.eventually (e.open_source.mem_nhds hx)] with n hn
  exact (eq _ _ (dz n) hn).symm

namespace Context

variable (d : Context g h M P H F B D)
include d

variable [GeoAPI] [PathTheory]

lemma lip {e : V 2 → sph 2} (de : ∀ x, CdAt (flat 2) (sph 2) 1 e x) :
    LocallyLipschitz (F.cut B ∘ e) := by
  let f := F.cut B ∘ e
  have ec : Continuous e := continuous_iff_continuousAt.mpr fun x => (de x).continuousAt
  have fc : Continuous f := d.sky.continuous_cut.comp ec
  let j : Label → Face := Prod.map id e
  let q := F.e ∘ j
  let testPoint (x : V 2) : Label := (f x, x)
  let testStep (w : V 2) := vprod 1 2 (1, w)
  let testVec (x w : V 2) := jac Label N q (testPoint x) *ᵥ testStep w
  have dq (x) : CdAt Label N 1 q (testPoint x) :=
    (d.sky.frame.cd_e (j (testPoint x)) d.dom).comp _ (.prodMap _ (reg_line _) (de _))
  have vel (x w : V 2) : HasVelAt N (fun t => q (f x + t, x + t • w)) (testVec x w) 0 := by
    have u : HasVelAt line (fun t => f x + t) 1 0 :=
      hasVelAt_line_iff.mpr ((hasDerivAt_id' _).const_add _)
    have v : HasVelAt (flat 2) (fun t : ℝ => x + t • w) w 0 :=
      hasVelAt_flat_iff.mpr (by simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x))
    have eq : (f x + 0, x + (0 : ℝ) • w) = testPoint x := by simp [testPoint]
    change HasVelAt N (q ∘ fun t => (f x + t, x + t • w)) _ 0
    exact HasJacAt.comp_hasVelAt 0 (by rw [eq]; exact (dq x).hasJacAt le_rfl) (u.prodMk v)
  have vertical (x) : testVec x 0 = F.generator (point F B (e x)) := by
    apply (vel x 0).unique
    rw [← generator_col]
    simp only [smul_zero, add_zero]
    change HasVelAt N (F.e ∘ fun t => (f x + t, e x)) _ 0
    refine HasJacAt.comp_hasVelAt 0 ?_
      ((hasVelAt_line_iff.mpr ((hasDerivAt_id' _).const_add _)).prodMk hasVelAt_const)
    rw [add_zero]
    exact (d.sky.frame.cd_e _ d.dom).hasJacAt le_rfl
  have sup (x w : V 2) {v} (hit : Hit g P H (corner F B (e x)) v)
      (neg : bil (h.mat (corner F B (e x))) v (testVec x w) < 0) :
      Support f x w := by
    have miss := d.support hit (by simp; rfl) (vel x w) neg
    filter_upwards [miss] with t m
    refine lt_of_not_ge fun ge => ?_
    have lt : f x + t < F.top := ge.trans_lt (d.sky.cut_lt _)
    exact m ((d.sky.corner _ lt _).mpr ge)
  apply lip_of_support fc
  intro x
  by_contra! freq
  obtain ⟨z, zx, fail⟩ := exists_seq_forall_of_frequently freq
  rw [nhds_prod_eq] at zx
  obtain ⟨φ, step, v, vs, hit, hits, limit⟩ :=
    d.data.compact ((ec.tendsto x).comp zx.fst)
  -- Variation vectors approach the generator. Apply the support
  -- test to one arriving direction there.
  have dx := zx.comp step
  let X i := (z (φ i)).1
  let W i := (z (φ i)).2
  have cx : Tendsto (testPoint ∘ X) atTop (𝓝 (testPoint x)) :=
    ((fc.tendsto x).comp dx.fst).prodMk_nhds dx.fst
  have cw : Tendsto (testStep ∘ W) atTop (𝓝 (testStep 0)) :=
    ((vprod 1 2).continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds dx.snd)
  have lim := tangent_limit (dq x) (fun _ => dq _) cx cw
  have base := (dq x).continuousAt.tendsto.comp cx
  have cone := d.good.coneLimit trivial base (.of_forall fun _ => trivial)
  have neg : bil (h.mat (corner F B (e x))) v (testVec x 0) < 0 := by
    rw [vertical]
    exact (d.test hit).2.2
  obtain ⟨i, hi⟩ := ((cone.tendsto_bil limit lim).eventually (gt_mem_nhds neg)).exists
  exact fail (φ i) (sup _ _ (hits i) hi)

end Context

/-- Support-theoretic conclusions at the last cut. -/
theorem Termini.cornerFacts [GeoAPI] [PathTheory]
    (t : Termini g P H h F B)
    (sky : F.End g h M B P D) (reg : g.Regular 2 P) (good : h.GoodOn univ)
    (achron : ∀ x ∈ H, ∀ y ∈ closure M, ¬ h.Chron univ x y) :
    CornerFacts g P H h B F := by
  have d : Context g h M P H F B D := ⟨sky, reg, good, achron, t⟩
  obtain ⟨lip, lip'⟩ := lipschitz_both sky
    (fun b => d.lip fun _ => (sph.isChart b 1).symm_cdAt trivial)
  refine ⟨lip, lip', ?_, t.terminal, t.crease,
    fun _ fold => ⟨d.nondiff fold, mt (optical_differentiable sky) (d.nondiff fold)⟩⟩
  intro θ
  obtain ⟨_, _, _, _, ⟨p, a, _⟩, _⟩ := t.compact (tendsto_const_nhds (x := θ))
  exact ⟨p, a⟩

end

/-!
## Projection through an antichain

Toward the cut crease (Ik2): feeding the corner through an earlier
physical slice of the horizon. We give a topological and compactness lemma
for this, using the parametrization already built for the physical
horizon. The input is a compact *relation* from angular labels to the
slice. Acausality — no two comparable points — and the presence of
incoming directions even at that slice are key.
-/

section
open Filter Set Topology
open Lor

variable {N : Mfd 4}

/-- A compact relation of reachability, through an antichain on the horizon.
Here `q` parametrizes the corner sphere. -/
structure Projection (g : Lor N) (P H : Set N) (q : sph 2 → N)
    (K : Set (sph 2 × N)) : Prop where
  regular : g.Regular 2 P
  sub : H ⊆ P
  achron : ∀ x ∈ H, ∀ y ∈ closure H, ¬ g.Chron P x y
  param : Param g P H
  inj : Function.Injective q
  complete : ∀ p θ, Arrival g P H p (q θ) → Ici 0 ⊆ g.life P p
  compact : IsCompact K
  through : ∀ z ∈ K, ∃ p, p.base = z.2 ∧ Arrival g P H p (q z.1)
  total : ∀ θ, ∃ x, (θ, x) ∈ K
  anti : ∀ z ∈ K, ∀ z' ∈ K, g.Causal P z.2 z'.2 → z.2 = z'.2

variable {g : Lor N} {P H : Set N} {q : sph 2 → N} {K : Set (sph 2 × N)}

lemma upperEnd_eq_atTop {S : Set ℝ} (h : Ici 0 ⊆ S) : upperEnd S = atTop := by
  rw [← upperEnd_inter_Ici (h self_mem_Ici), inter_eq_self_of_subset_right h, upperEnd_Ici]

namespace Projection

variable (d : Projection g P H q K) {p : Tangent N} {θ : sph 2}
include d

lemma starts (a : Arrival g P H p (q θ)) : p.base ∈ H :=
  pos_zero g P p ▸ a.horizon _ ⟨d.complete _ _ a self_mem_Ici, self_mem_Ici⟩

lemma reaches (a : Arrival g P H p (q θ)) : Tendsto (g.pos P p) atTop (𝓝 (q θ)) :=
  upperEnd_eq_atTop (d.complete _ _ a) ▸ a.pos

variable [GeoAPI]

lemma smul (a : Arrival g P H p (q θ)) {r : ℝ} (hr : 0 < r) :
    Arrival g P H (r • p) (q θ) := by
  have l := d.complete _ _ a
  have life : Ici 0 ⊆ g.life P (r • p) :=
    fun _ ht => d.regular.lives_smul.mpr (l (mul_nonneg hr.le ht))
  have eq (t) (ht : 0 ≤ t) : g.pos P (r • p) t = g.pos P p (r * t) :=
    (congrArg Tangent.base (Lives.flow_smul (l (mul_nonneg hr.le ht)) d.regular)).trans
      (Tangent.smul_base ..)
  refine ⟨a.base, smul_ne_zero hr.ne' a.ne,
    Cone.causal.smul a.causal hr.le, ?_, fun t ht => ?_, ?_⟩
  · rw [normSq, Tangent.smul_base, Tangent.smul_vec, bil_smul_smul]
    exact mul_eq_zero_of_right _ a.null
  · rw [eq t ht.2]
    have h := mul_nonneg hr.le ht.2
    exact a.horizon _ ⟨l h, h⟩
  · rw [upperEnd_eq_atTop life]
    refine ((d.reaches a).comp (tendsto_id.const_mul_atTop hr)).congr' ?_
    exact (eventually_ge_atTop 0).mono fun t ht => (eq t ht).symm

variable [NormalAPI]

lemma single_start (a : Arrival g P H p (q θ)) :
    ¬ g.CreaseAt H p.base ∧ ∀ v, g.Incoming H p.base v → SameRay ℝ v p.vec := by
  have s : (1 : ℝ) ∈ Ici 0 := mem_Ici.mpr zero_le_one
  have l := d.complete _ _ a s
  exact align_to_future d.regular d.sub a.ne a.causal zero_lt_one l (fun x hx =>
    d.achron _ hx _ (subset_closure (a.horizon _ ⟨l, s⟩)))

/-- Recognize another representative from a single short continuation. -/
lemma recognize (a : Arrival g P H p (q θ)) {r : Tangent N}
    (base : r.base = p.base) (ne : r.vec ≠ 0) (causal : g.IsCausal r)
    {t} (ht : 0 < t) (l : g.Lives P r t) (touch : g.pos P r t ∈ closure H) :
    Arrival g P H r (q θ) := by
  obtain ⟨v, hi⟩ := d.param.incoming _ (d.starts a)
  have first := (d.single_start a).2 v hi
  rw [← base] at hi
  have second := (align_to_future d.regular d.sub ne causal ht l
    (fun _ hx => d.achron _ hx _ touch)).2 v hi
  obtain ⟨s, pos, eq⟩ := (first.symm.trans second (fun e => (hi.ne e).elim)).exists_pos_left a.ne ne
  have : s • p = r := Tangent.ext base.symm eq
  exact this ▸ d.smul a pos

lemma same {z} (hz : z ∈ K) {z'} (hz' : z' ∈ K) (h : g.Causal P z.2 z'.2) : z = z' := by
  have eq := d.anti _ hz _ hz' h
  refine Prod.ext (d.inj ?_) eq
  obtain ⟨p, hp, a⟩ := d.through _ hz
  obtain ⟨r, hr, b⟩ := d.through _ hz'
  have s : (1 : ℝ) ∈ Ici 0 := mem_Ici.mpr zero_le_one
  have l := d.complete _ _ b s
  have c := d.recognize a (by rw [hp, hr, eq]) b.ne b.causal zero_lt_one l
    (subset_closure (b.horizon _ ⟨l, s⟩))
  exact tendsto_nhds_unique (d.reaches c) (d.reaches b)

omit d [GeoAPI] [NormalAPI] in
lemma sphere {f : sph 2 → V 2} (cf : Continuous f) : ¬ Function.Injective f := by
  let B := {x : V 3 | rad x ≤ 1}
  have b : B ∈ 𝓝 0 := continuous_rad.continuousAt (ge_mem_nhds (by simp))
  let j (x : frontier B) : sph 2 := ⟨x, by
    have h : rad x.val = 1 := frontier_le_subset_eq continuous_rad continuous_const x.2
    rw [← rad_sq, h, one_pow]⟩
  have inj : Function.Injective j := fun _ _ e => Subtype.ext (congrArg (fun x : sph 2 => x.val) e)
  have c : Continuous j := continuous_subtype_val.subtype_mk _
  exact fun h => not_injective_frontier (by decide) (isCompact_rad_le _).isBounded
    b (cf.comp c) (h.comp inj)

/-- Two unrelated ancestors of a single endpoint. -/
theorem double :
    ∃ θ p r, Arrival g P H p (q θ) ∧ Arrival g P H r (q θ) ∧
      ¬ g.Causal P p.base r.base ∧ ¬ g.Causal P r.base p.base := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp d.compact
  let fst (z : K) := z.val.1
  have n : ¬ Function.Injective fst := by
    -- Else panning the sphere once would inject it into a plane.
    let snd (z : K) := z.val.2
    have c : Continuous snd := continuous_subtype_val.snd
    have h (z : K) : snd z ∈ H ∧ ¬ g.CreaseAt H (snd z) := by
      obtain ⟨p, hp, a⟩ := d.through _ z.2
      unfold snd
      exact hp ▸ And.intro (d.starts a) (d.single_start a).1
    obtain ⟨l, cl, hl⟩ := labels d.param c (fun z => (h z).1) (fun z => (h z).2)
    have li : Function.Injective l := by
      intro x y eq
      refine Subtype.ext ?_
      exact (hl x y eq).elim (d.same x.2 y.2) (fun t => (d.same y.2 x.2 t).symm)
    have fs : Function.Surjective fst := by
      intro x
      obtain ⟨y, hy⟩ := d.total x
      exact ⟨⟨_, hy⟩, rfl⟩
    intro fi
    let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fst ⟨fi, fs⟩)
      continuous_subtype_val.fst
    exact sphere (cl.comp e.symm.continuous) (li.comp e.symm.injective)
  obtain ⟨x, y, eq, ne⟩ := Function.not_injective_iff.mp n
  obtain ⟨p, hp, a⟩ := d.through _ x.2
  obtain ⟨r, hr, b⟩ := d.through _ y.2
  change x.val.1 = y.val.1 at eq
  refine ⟨_, _, _, a, eq.symm ▸ b, ?_⟩
  rw [hp, hr]
  exact ⟨fun c => ne (Subtype.ext (d.same x.2 y.2 c)),
    fun c => ne (Subtype.ext (d.same y.2 x.2 c)).symm⟩

omit d [GeoAPI] [NormalAPI] in
lemma subseq {a : ℕ → Tangent N} {x} (ne : ∀ n, (a n).vec ≠ 0)
    (base : Tendsto (Tangent.base ∘ a) atTop (𝓝 x)) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ ∃ v : V 4, v ≠ 0 ∧
      ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
        Tendsto ((fun n => s n • a n) ∘ φ) atTop (𝓝 ⟨x, v⟩) := by
  let c := Tangent.coord N (N.chart x)
  let s n := if 0 < ‖c (a n)‖ then ‖c (a n)‖⁻¹ else 1
  refine ⟨s, fun n => ?_, ?_⟩
  · unfold s
    split <;> positivity
  have h : ∀ᶠ n in atTop, c (s n • a n) ∈ Metric.sphere 0 1 := by
    filter_upwards [base.eventually ((N.chart x).open_source.mem_nhds (N.mem x))] with n hn
    have nv : 0 < ‖c (a n)‖ := norm_pos_iff.mpr fun eq =>
      (N.isChart x).det_jac_ne hn (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, ne n, eq⟩)
    unfold s c
    rw [ite_eq_left nv, Tangent.coord_smul, Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr nv.le), inv_mul_cancel₀ nv.ne']
  obtain ⟨v, hv, φ, m, t⟩ := (isCompact_sphere 0 1).tendsto_subseq' h.frequently
  refine ⟨v, fun eq => by simp [eq] at hv, φ, m.tendsto_atTop,
    (Tangent.tendsto_iff x (N.mem x)).mpr ⟨base.comp m.tendsto_atTop, ?_⟩⟩
  rw [Tangent.coord, jac_chart, Matrix.one_mulVec]
  exact t

/-- Convergent choice along subsequences, including the starting velocities. -/
theorem follow {f : ℕ → sph 2} (h : Tendsto f atTop (𝓝 θ)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∃ p : Tangent N, Arrival g P H p (q θ) ∧
        ∃ r : ℕ → Tangent N, (∀ n, Arrival g P H (r n) (q (f (φ n)))) ∧
          Tendsto r atTop (𝓝 p) := by
  choose x hx using fun n => d.total (f n)
  obtain ⟨⟨u, y⟩, hy, φ, m, lim⟩ := d.compact.tendsto_subseq hx
  rw [nhds_prod_eq] at lim
  have eq : u = θ := tendsto_nhds_unique lim.fst (h.comp m.tendsto_atTop)
  subst u
  choose r hr ar using fun n => d.through _ (hx (φ n))
  have bases : Tendsto (Tangent.base ∘ r) atTop (𝓝 y) :=
    lim.snd.congr (fun n => (hr n).symm)
  obtain ⟨s, pos, v, ne, ψ, m', vel⟩ := subseq (fun n => (ar n).ne) bases
  let R := (fun n => s n • r n) ∘ ψ
  have arr (n) : Arrival g P H (R n) (q (f ((φ ∘ ψ) n))) :=
    d.smul (ar _) (pos _)
  refine ⟨_, m.tendsto_atTop.comp m', ⟨y, v⟩, ?_, R, arr, vel⟩
  -- Identify the limiting velocity from *one short step*. This bypasses
  -- needing uniform control of these curves out to the corner.
  obtain ⟨p, hp, a⟩ := d.through _ hy
  change p.base = y at hp
  have yp : y ∈ P := hp ▸ a.base
  have lives := (d.regular.isOpen_life ⟨y, v⟩).mem_nhds (d.regular.lives_zero yp)
  obtain ⟨t, l, ht⟩ := (eventually_nhdsWithin_of_eventually_nhds lives |>.and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine d.recognize a hp.symm ne ?_ ht l ?_
  · by_contra no
    obtain ⟨n, -, hn⟩ := (vel.eventually ((d.regular.toGoodOn.isOpen_not_causal
      d.regular.isOpen).mem_nhds ⟨yp, no⟩)).exists
    exact hn (arr n).causal
  · have c := (Lives.continuousAt_flow l d.regular).tendsto.comp
      (vel.prodMk_nhds tendsto_const_nhds)
    refine isClosed_closure.mem_of_tendsto ((Tangent.continuous_base.tendsto _).comp c)
      (.of_forall fun n => subset_closure ?_)
    have s : t ∈ Ici 0 := Ioi_subset_Ici_self ht
    exact (arr n).horizon _ ⟨d.complete _ _ (arr n) s, s⟩

end Projection
end

/-!
## Transmission via the tip

A dichotomy for excluding visible trapping, in lieu of a contact
barrier fitted to a variable cut. From any compact set in D,
either we have compact diamonds to compact sets in D, or the set
can signal timelike to every painted point of the face.

Indeed failure of compact diamonds would yield escape to the tip.
Signals use release to the rim followed by access (the Flash
property) to a long through-path, here obtained directly from
paint. Thus even though we have no such compactness a priori
outside the maximal development, we can use barriers beyond it.
-/

section
open Filter Set World World.Signal Lor

def Transmit (w : Workspace) : Prop :=
  ∀ K, IsCompact K → K ⊆ w.D →
    (∀ L, IsCompact L → L ⊆ w.D →
      IsCompact (w.h.future w.D K ∩ w.h.past w.D L)) ∨
    (∃ x ∈ K, ∀ y ∈ w.D \ w.P, y ∈ w.paint → w.h.Chron w.D x y)

section

variable {w : Workspace} (G : Geometry w) (g : w.Good) (push : w.h.PushUp w.D)
  {gi ge : V 4 → Mat 4 4} {T : ℝ} (pos : 0 < T)
  (imatch : BoxMatch w.g w.ic iCoords gi)
  (ematch : BoxMatch w.g w.ec w.ann ge)
  (rel : Release gi (Ici 0) T)
  (flash : Flash ge (Iic 0) T 0.137 0.183)
  [PathTheory]

include g pos imatch rel in
public theorem reaches_rim {x} (hx : x ∈ w.I) :
    ∃ y ∈ w.I ∩ w.E, w.h.Causal w.I x y := by
  have xi := g.ibox.mapsTo hx
  rcases (show rad (sp (w.ic x)) ≤ rim from xi.2).eq_or_lt with eq | lt
  · exact ⟨x, ⟨hx, (g.rim_I hx).mpr eq⟩, .refl hx⟩
  obtain ⟨z, hz, -, h⟩ := rel xi lt (add_nonneg xi.1 pos.le)
  have zy := g.ibox.mapsTo_symm h.right_mem
  have c := imatch.chron_symm g.ibox h
  rw [g.ibox.left_inv hx, g.same.chron] at c
  refine ⟨_, ⟨zy, (g.rim_I zy).mpr ?_⟩, c.causal (g.good_W.mono g.i_W)⟩
  rwa [g.ibox.right_inv h.right_mem]

include G g push pos ematch flash in
public theorem send_E [LimitAPI] {z y} (ze : z ∈ w.E) (early : w.t z + T < 0)
    (hy : y ∈ w.D \ w.P) (paint : y ∈ w.paint) :
    (rad (sp (w.ec z)) ≤ 0.137 → w.h.Chron w.D z y) ∧
      (0.183 ≤ rad (sp (w.ec z)) → z ∈ w.paint) := by
  have clock : 0 ≤ w.clockC y :=
    le_of_not_gt fun ht => hy.2 (g.e_phys ⟨w.clockC_neg ht, hy.1⟩)
  have span : w.t z - T ≤ w.t z + T := by linarith only [pos]
  have neg := span.trans_lt early
  obtain ⟨a, ha, ta, pa, h⟩ := g.paint_prefix paint neg (neg.le.trans clock)
  obtain ⟨b, hb, tb, through, tail⟩ :=
    g.split_clockC early h ha (ta.le.trans span) (early.le.trans clock)
  replace through := g.convex_E.causal through ha hb
  rw [← g.same.causal_rel] at through
  -- Flash to b.
  have ap := ematch.causal g.ebox through
  have zp := g.ebox.mapsTo ze
  rw [G.ann] at ap zp
  have lo := le_sub_iff_add_le.mp ta.le
  constructor
  · intro low
    have send : (ofSlice ge).Chron eCoords (w.ec z) (w.ec b) := flash.send zp low ap lo tb.ge
    have send' := ematch.chron_symm g.ebox (G.ann.symm ▸ send)
    rw [g.ebox.left_inv ze, g.ebox.left_inv hb, g.same.chron] at send'
    have d := G.past_D.causal tail hy.1
    exact push.left (G.past_D.chron g.good_W (send'.mono g.e_W) d.left_mem) d
  · intro high
    have send : (ofSlice ge).Chron eCoords (w.ec a) (w.ec z) := flash.deliver zp high ap lo tb.ge
    have send' := ematch.chron_symm g.ebox (G.ann.symm ▸ send)
    rw [g.ebox.left_inv ha, g.ebox.left_inv ze, g.same.chron] at send'
    exact w.paint_future pa ((send'.mono g.e_W).causal g.good_W)

include G g push pos imatch ematch rel flash

/-- Transmission from sufficiently deep in I. -/
public theorem send_deep [LimitAPI] {x y} (hx : x ∈ w.I) (late : T + 1 ≤ w.τ x)
    (hy : y ∈ w.D \ w.P) (paint : y ∈ w.paint) : w.h.Chron w.D x y := by
  -- Release to rim.
  obtain ⟨z, ⟨zi, ze⟩, reach⟩ := reaches_rim g pos imatch rel hx
  have early : w.t z + T < 0 := by
    rw [g.t_eq zi ze]
    linarith only [late, reach.temporal_le g.temporal_τ]
  have low : rad (sp (w.ec z)) ≤ 0.137 :=
    ((g.rim_E ze).mp zi).le.trans (by norm_num [rim])
  exact push.right (reach.mono (g.i_subset.trans g.PD))
    ((send_E G g push pos ematch flash ze early hy paint).1 low)

theorem transmit_of_flash [LimitAPI] : Transmit w := by
  intro K k hK
  by_cases ray : ∃ p, w.h.Ray w.W p ∧ p 0 ∈ K
  · right
    obtain ⟨p, rp, kp⟩ := ray
    have tip := g.exit ordConnected_Ici nonempty_Ici rp.causalOn rp.mapsTo
    rw [upperEnd_Ici] at tip
    have tip := tip.resolve_left (by rintro ⟨_, hx, h⟩; exact rp.future _ hx h)
    obtain ⟨t, ht, i, late⟩ := ((eventually_ge_atTop 0).and
      (tip.1.and (tip.2.eventually (eventually_ge_atTop (T + 1))))).exists
    have reach := G.past_D.causal (rp.causal le_rfl ht) (g.PD (g.i_subset i))
    exact ⟨_, kp, fun _ hy hp => push.right reach
      (send_deep G g push pos imatch ematch rel flash i late hy hp)⟩
  · left
    intro L l hL
    -- W diamond fits in D, also in a compact GH region.
    push Not at ray
    have kw := hK.trans g.DW
    have compact := g.good_W.isCompact_future_of_no_ray g.closed_W.isLocallyClosed k kw ray
    have sub : w.h.future w.W K ∪ L ⊆ w.W := union_subset future_subset (hL.trans g.DW)
    have gh := (g.strong.mono sub).gh_of_compact (g.good_W.mono sub) (compact.union l)
    have d : w.h.future w.W K ∩ w.h.past w.W L ⊆ w.D := by
      rintro _ ⟨-, _, hy, h⟩
      exact G.past_D h (hL hy)
    rw [← diamond_restrict_eq d g.DW, diamond_restrict_eq (fun _ h => .inl h.1) sub]
    exact gh.diamond k (fun _ hx => .inl ⟨_, hx, .refl (kw hx)⟩) l subset_union_right

end

public theorem local_flash [FlashAPI] [Chambers] [Network] :
    ∀ᶠ n in atTop, Flash (Chambers.ge n) (Iic 0) Chambers.period 0.137 0.183 := by
  filter_upwards [Network.moves, Network.tubes] with n moves tubes
  have eq : Bichar.shift 0 (Chambers.ge n) = Chambers.ge n := by
    have z : tx 0 (0 : V 3) = 0 := map_zero (txCLE 3)
    funext p
    rw [Bichar.shift, z, add_zero]
  exact eq ▸ moves.2.shift tubes.2 ordConnected_Iic (fun _ _ => trivial)

theorem transmission [PathTheory] [LimitAPI] [FlashAPI] [Chambers] [Network] :
    ∀ᶠ n in atTop, ∀ w : Workspace, Geometry w → w.Good → w.h.PushUp w.D →
      BoxMatch w.g w.ic iCoords (Chambers.gi n) → BoxMatch w.g w.ec w.ann (Chambers.ge n) →
        Transmit w := by
  filter_upwards [Network.moves, local_flash] with n moves flash w G g push i e
  exact transmit_of_flash G g push Chambers.period_pos i e moves.1 flash

/-- Companion compactness for the second alternative of `Transmit`.
To target an ordinary cap, the starting set need not lie in the
predictable region. Near a launch point which is a limit, one can
anchor a compact predictable diamond a bit to the past. -/
theorem anchor_diamond [PathTheory] {N : Mfd 4} {h : Lor N}
    {P D B : Set N} (op : IsOpen P) (gd : h.GoodOn P)
    (pd : P ⊆ D) (bd : B ⊆ D) (ps : h.PastSet D B) (gh : h.GH B)
    {K : Set N} (k : IsCompact K) (kp : K ⊆ P)
    {L : Set N} (l : IsCompact L) (lb : L ⊆ B) :
    IsCompact (h.future D K ∩ h.past D L) := by
  let S := K ∩ closure (h.past B L)
  have sb : S ⊆ B := by
    rintro x ⟨hx, hf⟩
    obtain ⟨z, cz⟩ := (gd.frequent_chron (op.mem_nhds (kp hx))).2.exists
    have freq : ∃ᶠ y in nhds x, y ∈ h.future B {z} ∩ h.past B L := by
      refine ((mem_closure_iff_frequently.mp hf).and_eventually (cz.eventually_right gd op)).mono ?_
      rintro y ⟨hy, cy⟩
      exact ⟨⟨_, rfl, ps.causal ((cy.causal gd).mono pd) (past_subset hy)⟩, hy⟩
    have zb : z ∈ B := by
      obtain ⟨_, ⟨_, rfl, c⟩, -⟩ := freq.exists
      exact c.left_mem
    have closed := (gh.diamond isCompact_singleton (singleton_subset_iff.mpr zb) l lb).isClosed
    exact past_subset (closed.closure_subset (mem_closure_iff_frequently.mpr freq)).2
  have compact := gh.diamond (k.inter_right isClosed_closure) sb l lb
  convert compact using 1
  ext x
  constructor
  · rintro ⟨⟨y, hy, yx⟩, z, hz, xz⟩
    have c := ps.causal xz (lb hz)
    have b := ps.causal yx c.left_mem
    exact ⟨⟨_, ⟨hy, subset_closure ⟨_, hz, b.trans c⟩⟩, b⟩, _, hz, c⟩
  · rintro ⟨⟨_, hy, yx⟩, _, hz, xz⟩
    exact ⟨⟨_, hy.1, yx.mono bd⟩, _, hz, xz.mono bd⟩

end

/-!
## Assembly in the creased workspace
-/

section
open World Lor Cau Filter Set Topology
open scoped ContDiff

structure Scene (w : Workspace) (F : Sky w.N) : Prop where
  geometry : Geometry w
  good : w.Good
  hot : Hot w
  vacuum : w.g.Vacuum ∞ w.P
  param : Param w.g w.P w.HC
  paint : F.Paint w.g w.h (w.preC ∩ w.P) w.preC w.P w.D
  sky : F.End w.g w.h (w.preC ∩ w.P) w.preC w.P w.D
  transmit : Transmit w

-- Common context of contracts.

set_option linter.unusedSectionVars false

variable [PathTheory] [LimitAPI] [RoughAPI] [GeoAPI] [NormalAPI] [EdgeGeoAPI]
variable {w : Workspace} {F : Sky w.N}

namespace Scene

local notation "q" => corner F w.preC
local notation "M" => w.preC ∩ w.P

variable (s : Scene w F)
include s

lemma achron : ∀ x ∈ w.HC, ∀ y ∈ closure M, ¬ w.h.Chron univ x y := by
  intro x hx y hy c
  have sub : closure M ⊆ w.W := closure_minimal
    (inter_subset_right.trans (s.good.PD.trans s.good.DW)) s.good.closed_W
  have hp := s.geometry.H_paint s.good s.hot hx
  exact s.geometry.not_closure_preC s.good hp
    (s.geometry.past_W.chron s.good.good c (sub hy))
    (closure_mono inter_subset_left hy)

lemma cut (θ) : q θ ∈ w.D \ w.P := s.sky.frame.e_mem (s.sky.cut_lt θ)

lemma continuous : Continuous q :=
  s.sky.frame.cont_e.comp_continuous (s.sky.continuous_cut.prodMk continuous_id) s.sky.cut_lt

lemma cut_paint (θ) : q θ ∈ w.paint := by
  by_contra n
  exact lt_irrefl _ ((s.sky.face _ (s.sky.cut_lt θ) θ).mp ⟨s.good.DW (s.cut θ).1, n⟩)

/-- Connect to the corner by a horizon generator. -/
lemma arrival {x θ} (hx : x ∈ w.HC) (c : w.h.Causal w.W x (q θ)) :
    ∃ p, p.base = x ∧ Arrival w.g w.P w.HC p (q θ) := by
  have u := s.sky.cut_lt θ
  have xp := s.geometry.H_paint s.good s.hot hx
  obtain ⟨p, rfl, b⟩ := s.paint.full.light hx.1 u
    (s.geometry.past_D.causal c (s.cut θ).1) (fun v h => le_of_not_gt fun hv =>
      (s.paint.past h ((s.sky.face _ (hv.trans u) θ).mpr hv)).2 xp)
  refine ⟨p, rfl, hx.1, b.ne, b.causal, b.null, fun t ht => ?_,
    upperEnd_eq_atTop b.lives ▸ b.tendsto⟩
  have hp := Lives.causal ht.1 s.good.regular b.causal ht.2
  rw [s.good.same.causal_rel] at hp
  have paint := w.paint_future xp (hp.mono (s.good.PD.trans s.good.DW))
  exact s.paint.before_corner ⟨hp.right_mem, fun h => h.1.2 paint⟩ (b.tail _ ht.2)

/-- The antichain relation: slice at a fixed early time against corner,
related by reachability. -/
lemma project : ∃ K, Projection w.g w.P w.HC q K := by
  obtain ⟨t, h⟩ := exists_lt (0 : ℝ)
  let A := {z ∈ w.HC | w.clockC z = t}
  have k : IsCompact A := s.geometry.slice s.good s.hot h
  have sub : A ⊆ w.sectorC := fun _ hz =>
    s.good.paint_sectorC (s.geometry.H_paint s.good s.hot hz.1)
  have sub' : closure w.HC ⊆ closure M :=
    closure_minimal (fun _ hx => frontier_subset_closure hx.2) isClosed_closure
  let K := {z : sph 2 × w.N | z.2 ∈ A ∧ w.h.Causal w.W z.2 (q z.1)}
  refine ⟨K, {
    regular := s.good.regular
    sub := inter_subset_left
    achron := ?_
    param := s.param
    inj := fun θ φ e => congrArg Prod.snd
      (s.sky.frame.inj_e (s.sky.cut_lt θ) (s.sky.cut_lt φ) e)
    complete := ?_
    compact := ?_
    through := fun _ h => s.arrival h.1.1 h.2
    total := ?_
    anti := ?_ }⟩
  · rw [s.good.same.chron]
    exact fun _ hx _ hy c => s.achron _ hx _ (sub' hy) (c.mono (subset_univ _))
  · intro p θ a
    obtain ⟨_, hx, hy, fit⟩ := s.paint.ok.edge _ (s.cut θ)
    exact (EdgeGeoAPI.exclusion s.good.regular s.good.same fit.«matches»
      hx hy a.base a.causal a.pos).1
  · refine (isCompact_univ.prod k).of_isClosed_subset ?_ (fun _ hz => ⟨trivial, hz.1⟩)
    exact (s.good.good_W.isCompact_causal_of_no_ray s.good.closed_W.isLocallyClosed
      k (sub.trans s.good.sectorC_W)
      (fun p hp hx => s.good.noRay_sectorC p hp (sub hx))).isClosed.preimage
      (continuous_snd.prodMk (s.continuous.comp continuous_fst))
  · intro θ
    obtain ⟨x, xe, xt, xp, paint, c⟩ :=
      s.geometry.ancestor_D s.good (s.cut θ) (s.cut_paint θ) h
    have hx := s.paint.before_corner ⟨xp, fun h => h.1.2 paint⟩ c
    exact ⟨x, ⟨hx, (w.clockC_E xe).trans xt⟩, c.mono s.good.DW⟩
  · rw [s.good.same.causal_rel]
    intro x hx y hy c
    by_contra ne
    exact (s.good.clockC_lt (sub hx.1) (c.mono (s.good.PD.trans s.good.DW))
      ne (hy.1.2.trans_lt h)).ne (hx.1.2.trans hy.1.2.symm)

/-- Constant optical barrier argument using transmission. -/
lemma trap [EdgeTrapAPI] {K} (trap : w.g.OuterTrapSet w.P K)
    {x y} (hx : x ∈ K) (hy : y ∈ w.D \ w.P) (c : w.h.Causal w.D x y) : False := by
  -- A constant-label cap can't be reached along with compact diamonds.
  let L u := range (fun θ => F.e (u, θ))
  have exclude {u a θ} (h : u < F.top) (ha : a ∈ K)
      (ac : w.h.Causal w.D a (F.e (u, θ)))
      (cpt : IsCompact (L u) → L u ⊆ w.D →
        IsCompact (w.h.future w.D K ∩ w.h.past w.D (L u))) : False := by
    have compact : IsCompact (L u) := isCompact_range
      (s.sky.frame.cont_e.comp_continuous (continuous_const.prodMk continuous_id) fun _ => h)
    have sub : L u ⊆ w.D := by
      rintro _ ⟨_, rfl⟩
      exact (s.sky.frame.e_mem h).1
    exact s.paint.full.trap_exclusion s.vacuum trap ha h sub ac (cpt compact sub)
  rcases s.transmit K trap.compact (trap.subset.trans s.good.PD) with d | ⟨a, ha, ch⟩
  · rw [← s.sky.frame.image] at hy
    obtain ⟨⟨v, θ⟩, h, rfl⟩ := hy
    exact exclude h hx c (d (L v))
  -- A point in the trap can signal timelike to every corner point.
  -- Thus it can also signal strictly earlier even on an earliest
  -- generator, giving a constant cap completely below the cut.
  obtain ⟨θ, -, low⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty s.sky.continuous_cut.continuousOn
  obtain ⟨v, hv, hi⟩ := s.paint.earlier le_rfl (ch _ (s.cut θ) (s.cut_paint θ))
  have h := hv.trans (s.sky.cut_lt θ)
  refine exclude h ha ((hi.mono s.sky.sub).causal s.sky.frame.good)
    fun k _ => anchor_diamond s.sky.frame.isOpen (s.sky.frame.good.mono s.good.PD)
      s.good.PD s.sky.sub s.paint.past s.sky.gh trap.compact trap.subset k ?_
  rintro _ ⟨φ, rfl⟩
  exact (s.sky.face _ h φ).mpr (hv.trans_le (low (mem_univ φ)))

end Scene

/-! ### Terminal data

An arrival also gives Blaze data — a limit of the Ω⁻²-scaled velocity
— and this is unique and stable by our strong collar control.
Convert this to the velocity at the corner in parameter -1/t. -/

open Cau.Plus

variable [ConnectAPI] [CurvatureAPI] [EdgeAPI] [ReshapeAPI]

section
variable {N : Mfd 4} {c : Collar N} {p r z z' : Tangent N}

/-- Multiply a Blaze target by this factor for velocity in parameter -1/t. -/
noncomputable def factor (c : Collar N) (z : Tangent N) : ℝ := (-c.dy z)⁻¹ ^ 2

lemma factor_pos (a : c.Blaze p z) : 0 < factor c z :=
  sq_pos_of_pos (inv_pos.mpr (neg_pos.mpr a.target.neg))

lemma terminal (h : c.Good) (a : c.Blaze p z) :
    Terminal c.g c.P p z.base (factor c z • z.vec) := by
  have rate := a.rate h (tendsto_const_nhdsWithin a.ray) tendsto_id
  refine ((rate.pow 2).smul a.tendsto).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  change (t * c.y (c.lift p t)) ^ 2 • _ = t ^ 2 • c.go p t
  rw [← h.lower_lift (a.live ht), Collar.lower, mul_pow, smul_smul]

lemma comparable (h : c.Strong) (a : c.Blaze p z) (b : c.Blaze r z')
    (eq : z.base = z'.base) (ray : SameRay ℝ z.vec z'.vec) :
    c.g.Causal c.P p.base r.base ∨ c.g.Causal c.P r.base p.base := by
  obtain ⟨s, pos, smul⟩ := ray.exists_pos_left a.target.light.ne b.target.light.ne
  have e : s • z = z' := Tangent.ext eq smul
  subst z'
  have col := a.smul h.toGood pos
  obtain ⟨t, hl, he⟩ := h.uniqueness col b
  rw [← he]
  rcases le_total 0 t with lt | lt
  · exact .inl (hl.causal h.regular col.ray.2.causal lt)
  · exact .inr (hl.causal_past h.regular col.ray.2.causal lt)

end

abbrev collar (w : Workspace) (F : Sky w.N) : Collar w.N :=
  ⟨w.g, w.h, F.Ω, w.P, w.D⟩

theorem Scene.termini (s : Scene w F) (hc : (collar w F).Strong) :
    Termini w.g w.P w.HC w.h F w.preC := by
  obtain ⟨_, d⟩ := s.project
  let c := collar w F
  have h : c.Good := hc.toGood
  have blaze {θ p} (a : Arrival w.g w.P w.HC p (corner F w.preC θ)) :
      ∃ v, c.Blaze p ⟨corner F w.preC θ, v⟩ := by
    obtain ⟨z, b, e⟩ := Collar.blaze_of_limit h s.paint.ok rfl
      ⟨a.causal, a.null, a.ne⟩ (d.complete _ _ a) (s.cut θ) (d.reaches a)
    exact ⟨z.vec, by rw [← e]; exact b⟩
  have finish {θ p v} (b : c.Blaze p ⟨corner F w.preC θ, v⟩) :
      Terminal w.g w.P p (corner F w.preC θ) (factor c ⟨corner F w.preC θ, v⟩ • v) :=
    terminal (c := c) (p := p) (z := ⟨corner F w.preC θ, v⟩) h b
  constructor
  · intro θ p x a
    obtain ⟨v, b⟩ := blaze a
    have target := (b.smul h (factor_pos b)).target
    exact ⟨d.complete _ _ a, _, finish b, target.light.causal, target.light.null, target.neg⟩
  · obtain ⟨θ, p, r, a, a', n, n'⟩ := d.double
    obtain ⟨v, b⟩ := blaze a
    obtain ⟨v', b'⟩ := blaze a'
    refine ⟨θ, p, r, _, _, a, a', finish b, finish b', fun ray => ?_⟩
    exact (comparable hc (b.smul h (factor_pos b)) (b'.smul h (factor_pos b'))
      rfl ray).elim n n'
  · intro f θ hf
    obtain ⟨φ, mono, p, a, r, ar, lim⟩ := d.follow hf
    obtain ⟨v, b⟩ := blaze a
    choose u bu using fun n => blaze (ar n)
    refine ⟨φ, mono, _, _, ⟨_, a, finish b⟩, (fun i => ⟨_, ar i, finish (bu i)⟩), ?_⟩
    have lim' := b.face_limit h lim (.of_forall bu)
    have dy := h.tendsto_dy b.target.face.1 lim' (.of_forall fun i => (bu i).target.face.1)
    exact ((dy.neg.inv₀ (neg_pos.mpr b.target.neg).ne').pow 2).smul lim'

variable [EdgeTrapAPI] [VarEinAPI]

theorem Scene.historical (s : Scene w F) (hc : (collar w F).Strong) :
    Historical w.g (w.preC ∩ w.P) w.P w.HC w.h w.preC w.D F := by
  have pre := s.geometry.pre s.good s.hot
  have op := pre.open_M s.good
  have ps := pre.pastSet_physical s.good
  refine ⟨(s.termini hc).cornerFacts s.sky s.good.regular s.good.good s.achron,
    (fun _ => exists_box s.vacuum.toRegular op ps), s.param.incoming, ?_, ?_⟩
  · intro x hx
    rw [← s.good.same.causal_rel]
    obtain ⟨_, o, h, b⟩ := black_near s.good.regular op ps Subset.rfl hx Subset.rfl
    exact (o.eventually_mem h).mono fun _ hy _ => b _ hy
  · intro _ _ wt x _ hy
    exact fun c => s.trap (VarEinAPI.surface_traps s.vacuum.toRegular wt).outer
      (mem_range_self x) hy c

public theorem provider [Run] [Chambers] [Worlds] [Skies] [Network] [Signal.FlashAPI]
    [FaceAPI] : API where
  trap := by
    filter_upwards [transmission] with n tr
    intro w F ready e g hot par paint sky
    have s : Scene w F := ⟨g, ready.toGood, hot, ready.vacuum, par, paint, sky,
      tr w g ready.toGood paint.push ready.i_match.boxMatch e⟩
    exact fun _ h _ hx _ hy => s.trap h hx hy
  final := by
    filter_upwards [transmission, FaceAPI.ok] with n tr hc
    intro w F ready e g hot par paint sky
    exact Scene.historical
      ⟨g, ready.toGood, hot, ready.vacuum, par, paint, sky,
        tr w g ready.toGood paint.push ready.i_match.boxMatch e⟩
      (hc ready.toGood ready.sky).1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Crease.History.provider

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.History
