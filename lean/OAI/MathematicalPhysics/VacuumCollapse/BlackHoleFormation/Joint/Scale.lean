module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.FinalSeed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.AF.AFProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Mission.ScaleBase
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.RecutCost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.VIJointNoTrapSolid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.End.Rescale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjScale

/-!
# Prescribing the energy by dilating

This proves the `Prescribe` interface of `Final.Seed`, for the energy-prescription
step in both the joint and the comparison theorem of VI §21. Here c > 0 is a
constant. We perform this step on the *post-recut* conclusions `Recut.Post`
at a pilot datum. The new energy is c times the pilot energy.

* `AF.dilate` supplies the dilation homeomorphism in the data topology in
  question; `Mission.zoom` chooses a corresponding MG. In the following
  conventions lengths are multiplied by c, so in the zoom notation
  a = 1/c. Same spacetime, metric multiplied by c², old slice labels
  obtained from new by multiplication by 1/c.
* We first handle the scaling of the preservation certificate on a spacetime.
  Keep the unphysical metric and auxiliary domains; divide Ω by c.
  Causal and nonaccumulation requirements are then easy. We have to scale
  Bondi time (including its Lipschitz last cut) by c (`frame`).
  Affine parameters on both emitters dilate by c; the emitter conditions,
  including Jacobi and curvature statements, scale by the SB
  `Reflect.Inner.End.Rescale` module (generalized there to optional winding).
* This gives `payload` and then `prototype`: past completeness is unchanged
  and no-outer-trapping transports by `NoTrap.Solid`.
* Finally `post`: use the homeomorphism to pull the neighborhood statement
  back to the original data. The cost threshold scales by c² just like area.
  No-adjoint witness also transports on data; we scale a possible kernel
  element back. Thus we can run the insertions at the new scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

section
namespace Joint
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Lor SmoothBranching.Cau.Plus SmoothBranching.ADS.End Matrix Physical Topology
sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt

namespace Scale

variable {M N : Mfd 4} {g : Lor M} {c : ℝ} (hc : 0 < c)

section
include hc

lemma cones : (g.scale (c ^ 2)).SameCones g :=
  ⟨rfl, funext fun _ => funext fun _ => propext (g.scale_causal (sq_pos_of_pos hc))⟩

lemma light {p : Tangent M} : Light (g.scale (c ^ 2)) p ↔ Light g p := by
  simp only [Cau.Plus.Light, Rescale.normSq_eq, IsCausal]
  rw [(cones hc).causal, mul_eq_zero, or_iff_right (sq_pos_of_pos hc).ne']

lemma light_smul {x : M} {v : V 4} (h : Light g ⟨x, v⟩) :
    Light g ⟨x, c • v⟩ := by
  refine ⟨Cone.causal.smul h.1 hc.le, ?_, smul_ne_zero hc.ne' h.2.2⟩
  have e : bil (g.mat x) v v = 0 := h.2.1
  simp [normSq, bil_smul_left, bil_smul_right, e]

end

/-! ## Unphysical side: keep h and scale Ω inversely -/

abbrev recollar (c : ℝ) (s : Collar N) : Collar N :=
  { s with g := s.g.scale (c ^ 2), Ω := fun x => c⁻¹ • s.Ω x }

section

variable {s : Collar N} {x : N}

lemma normal (h : s.Good) (hx : x ∈ s.D) :
    (recollar c s).normal x = c⁻¹ • s.normal x := by
  change (s.h.mat x)⁻¹ *ᵥ jac N line (fun z => c⁻¹ • s.Ω z) x 0 = _
  rw [(((h.cd x hx).hasJacAt (by decide)).const_smul c⁻¹).jac]
  exact mulVec_smul _ c⁻¹ (jac N line s.Ω x 0)

include hc

lemma chart {e} (h : s.Chart x e) : (recollar c s).Chart x e :=
  { h with
    ratio := by
      obtain ⟨f, hp, hf, he⟩ := h.ratio
      refine ⟨fun z => c⁻¹ * f z, mul_pos (inv_pos.mpr hc) hp, cdAt_const.mul hf, ?_⟩
      filter_upwards [he] with z hz
      change c⁻¹ * s.Ω z = _
      rw [hz, mul_left_comm] }

lemma sound (h : s.Sound) : (recollar c s).Sound :=
  { h with
    regular := h.regular.scale (sq_pos_of_pos hc)
    cd := fun x hx => cdAt_const.mul (h.cd x hx)
    pos := fun _ hx => mul_pos (inv_pos.mpr hc) (h.pos _ hx)
    same := ⟨h.same.time, (cones hc).causal.trans h.same.causal⟩
    conformal := fun x hx => by
      change s.h.mat x = (c⁻¹ * s.Ω x) ^ 2 • (c ^ 2 • s.g.mat x)
      rw [smul_smul, ← mul_pow, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne',
        mul_one, h.conformal x hx]
    future := fun _ hx => by
      rw [normal h.toGood hx.1]
      exact light_smul (inv_pos.mpr hc) (h.future _ hx)
    chart := fun _ hx => (h.chart _ hx).imp fun _ => chart hc
    mixed := fun _ hx => (h.mixed _ hx).imp fun _ => And.imp (chart hc) id }

lemma polished (h : Polished s) : Polished (recollar c s) :=
  ⟨sound hc h.toSound, h.holder, fun _ hx =>
    (h.chart3 _ hx).imp fun _ => And.imp (chart hc) id⟩

end

/-! ## Round frame: Bondi times dilate like lengths -/

local notation "S" => line ×ᵐ sph 2

def tick (hc : 0 < c) : S ≃ₜ S :=
  (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne')).prodCongr (Homeomorph.refl _)

lemma tick_cd : Cd S S 1 (tick hc) := fun x =>
  (cdAt_const.mul (cd_fst line.reg_one x)).prodMk (cd_snd (sph 2).reg_one x)

lemma tick_jac (p) (v : V 3) :
    jac S S (tick hc) p *ᵥ v =
      vprod 1 2 (c⁻¹ • ((vprod 1 2).symm v).1, ((vprod 1 2).symm v).2) := by
  have h : HasJacAt S S (tick hc) _ p :=
    ((hasJacAt_fst (M := line)).const_smul c⁻¹).prodMk hasJacAt_snd
  rw [h.jac, vstack_mulVec, smul_mulVec, fstMat_mulVec, sndMat_mulVec]

lemma tick_first (p) : jac S S (tick hc) p *ᵥ Pi.single 0 1 = c⁻¹ • Pi.single 0 1 := by
  rw [tick_jac]
  apply (vprod 1 2).symm.injective
  have h : ((vprod 1 2).symm (Pi.single 0 1)).2 = 0 := by
    funext i; fin_cases i <;> rfl
  simp [h, Prod.ext_iff]

def clock (hc : 0 < c) (l : sph 2 → ℝ) (b : Bondi N) : Bondi N :=
  ⟨b.e ∘ tick hc, fun x => (c * l x : ℝ), b.scale⟩

section

variable {l : sph 2 → ℝ} {b : Bondi N} (hl : ∀ x, b.last x = l x) {s : Collar N}
include hl

lemma clock_dom : (clock hc l b).dom = tick hc ⁻¹' b.dom := by
  ext p
  change (↑p.1 : WithTop ℝ) < ↑(c * l p.2) ↔ ↑(c⁻¹ * p.1) < b.last p.2
  rw [hl, WithTop.coe_lt_coe, WithTop.coe_lt_coe, inv_mul_lt_iff₀ hc]

lemma frame (hg : s.Good) (h : b.Frame s) :
    (clock hc l b).Frame (recollar c s) := by
  have m : MapsTo (tick hc) (clock hc l b).dom b.dom := by
    rw [clock_dom hc hl]
    exact mapsTo_preimage ..
  have j p (hp : p ∈ (clock hc l b).dom) :
      jac S _ (clock hc l b).e p = jac S N b.e (tick hc p) * jac S S (tick hc) p :=
    jac_comp _ (h.cd.cdAt (h.isOpen.mem_nhds (m hp))) (tick_cd hc p)
  refine {
    isOpen := by rw [clock_dom hc hl]; exact h.isOpen.preimage (tick hc).continuous
    image := ?_
    emb := h.emb.comp ((tick hc).isEmbedding.restrict m)
    cd := h.cd.comp (tick_cd hc).cdOn m
    scale_pos := fun _ hp => h.scale_pos _ (m hp)
    scale_cd := h.scale_cd
    round := ?_
    normalization := ?_ }
  · change (b.e ∘ tick hc) '' _ = s.D \ s.P
    rw [image_comp, clock_dom hc hl, image_preimage_eq _ (tick hc).surjective, h.image]
  · intro p hp v w
    dsimp only
    rw [j p hp, ← mulVec_mulVec, ← mulVec_mulVec]
    refine (h.round _ (m hp) _ _).trans ?_
    rw [tick_jac, tick_jac, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  · intro p hp
    have hmem : b.e (tick hc p) ∈ s.D \ s.P := by rw [← h.image]; exact mem_image_of_mem _ (m hp)
    rw [j p hp, ← mulVec_single_one, ← mulVec_mulVec, tick_first, mulVec_smul, mulVec_single_one,
      smul_comm]
    change c⁻¹ • b.scale (b.e (tick hc p)) • _ = (recollar c s).normal (b.e (tick hc p))
    rw [h.normalization _ (m hp), normal hg hmem.1]

end

include hc in
lemma creased {l} (h : Creased l) : Creased (fun x => c * l x) := by
  obtain ⟨h, x, hx⟩ := h
  refine ⟨fun y => ?_, x, fun A hj => hx (c⁻¹ • A) ?_⟩
  · obtain ⟨K, hk⟩ := h y
    refine ⟨c * K, ?_⟩
    filter_upwards [hk] with p hp
    rw [← mul_sub, abs_mul, abs_of_pos hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp hc.le
  · simpa only [smul_eq_mul, inv_mul_cancel_left₀ hc.ne'] using hj.const_smul c⁻¹

abbrev sky (hc : 0 < c) (l : sph 2 → ℝ) (a : Attachment M N) : Attachment M N :=
  ⟨⟨recollar c a.toCollar, a.map⟩, clock hc l a.toBondi⟩

lemma sends {l} {a : Attachment M N} (hl : ∀ θ, a.last θ = l θ) {x u θ}
    (h : a.sends x (u, θ)) : (sky hc l a).sends x (c * u, θ) := by
  have e : tick hc (c * u, θ) = (u, θ) := Prod.ext (inv_mul_cancel_left₀ hc.ne' _) rfl
  constructor
  · change (c * u, θ) ∈ (clock hc l a.toBondi).dom
    rw [clock_dom hc hl, mem_preimage, e]
    exact h.1
  · obtain ⟨y, hy, ey, hy'⟩ := h.2
    refine ⟨y, hy, ey, ?_⟩
    rw [← e] at hy'
    exact hy'

/-! ## Complete generators, auxiliary collar and emitters -/

include hc in
lemma generators {U E} (h : Generators g U E) :
    Generators (g.scale (c ^ 2)) U E := by
  intro x hx
  obtain ⟨p, e, l, life, pos⟩ := h x hx
  refine ⟨p, e, (light hc).mpr l, ?_⟩
  have hp := (sq_pos_of_pos hc).ne'
  rw [Rescale.life hp, Rescale.pos hp]
  exact ⟨life, pos⟩

section

variable (l : sph 2 → ℝ) {a : Attachment M N}

lemma shield {R} (h : a.Shield g R) :
    (sky hc l a).Shield (g.scale (c ^ 2)) R := by
  unfold Attachment.Shield
  rw [(cones hc).future]
  exact h

lemma thin {γ} (h : a.Thin γ) : (sky hc l a).Thin γ := by
  obtain ⟨x, hx, ch, f, hf⟩ := h
  refine ⟨x, hx, ch, fun z => c • f z, ?_⟩
  filter_upwards [hf] with t ht z hz hz'
  obtain ⟨neg, cd, steep⟩ := ht z hz hz'
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hc.le neg, cdAt_const.mul cd, fun v hv => ?_⟩
  change (a.g.scale (c ^ 2)).causal _ _ at hv
  rw [(cones hc).causal] at hv
  rw [Rescale.bil_eq, ← mul_neg, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    ((cd.hasJacAt le_rfl).const_smul c).jac, smul_mulVec]
  exact mul_le_mul_of_nonneg_left (steep v hv) hc.le

lemma extra {R A W} (h : a.Extra R A W) : (sky hc l a).Extra R A W := by
  refine ⟨sound hc h.sound, h.subset, h.escape, h.beyond, ?_⟩
  intro p light' life
  have hp := (sq_pos_of_pos hc).ne'
  rw [Rescale.life hp] at life
  rw [Rescale.pos hp]
  intro _ hm
  exact (h.account p ((light hc).mp light') life hm).imp_left (thin hc l)

end

include hc in
lemma emission [GeoCore] {U s γ} (h : Emission g U s γ) :
    Emission (g.scale (c ^ 2)) U (fun d => c * s d) (fun d t => c⁻¹ • γ d (c⁻¹ * t)) := by
  have h2 := sq_pos_of_pos hc
  have h4 : 0 < (c ^ 2)⁻¹ ^ 2 := by positivity
  constructor
  · intro d
    simpa only [inv_inv] using
      Rescale.emitter (h.emits d) h2 (inv_pos.mpr hc) (fun _ => by
        rw [← mul_pow, mul_inv_cancel₀ hc.ne', one_pow])
  · intro d K
    refine (Rescale.tendsto hc).frequently ((h.high d (K / (c ^ 2)⁻¹ ^ 2)).mono fun t ht => ?_)
    rw [Tangent.smul_base, inv_mul_cancel_left₀ hc.ne', Rescale.kretsch h2.ne']
    exact (div_lt_iff₀' h4).mp ht
  · intro d K
    refine (Rescale.tendsto hc).frequently ((h.low d (K / (c ^ 2)⁻¹ ^ 2)).mono fun t ht => ?_)
    rw [Tangent.smul_base, inv_mul_cancel_left₀ hc.ne', Rescale.kretsch h2.ne']
    exact (lt_div_iff₀' h4).mp ht

/-! ## The preservation payload -/

open Preserve
variable {X : Region}

abbrev region (c : ℝ) (X : Region) : Region :=
  ⟨X.M, X.g.scale (c ^ 2), X.U⟩

include hc in
lemma exterior (K : Set X.M) : Preserve.exterior (region c X) K = Preserve.exterior X K := by
  unfold Preserve.exterior region
  dsimp only
  rw [(cones hc).past, (cones hc).future]

include hc in
lemma payload [GeoCore] [Fan.ExpandsAPI] {D} (h : Payload X D) :
    Payload (region c X) D := by
  obtain ⟨a, A, W, s, γ, h⟩ := h
  obtain ⟨l, crease, hl⟩ := h.cut
  have h2 := sq_pos_of_pos hc
  refine ⟨sky hc l a, A, W, _, _, {
    id_map := h.id_map
    interior := h.interior
    equal := fun _ hx => congrArg (fun v => Cone.scale v (c ^ 2)) (h.equal hx)
    polished := polished hc h.polished
    frame := frame hc hl h.polished.toGood h.frame
    round := h.round
    cut := ⟨_, creased hc crease, fun _ => rfl⟩
    gh := h.gh
    generators := generators hc h.generators
    expands := Fan.ExpandsAPI.scale h.expands hc
    capture := by simp only [exterior hc]; exact h.capture
    shield := shield hc l h.shield
    extra := extra hc l h.extra
    open_D := h.open_D
    dark := h.dark
    protected_face := by simp only [exterior hc]; exact h.protected_face
    emission := emission hc h.emission
    access := ?_
    escape := ?_ }⟩
  · intro d θ
    refine (Rescale.tendsto hc).frequently ((h.access d θ).mono ?_)
    rintro t ⟨u, hu⟩
    rw [Tangent.smul_base, inv_mul_cancel_left₀ hc.ne']
    exact ⟨_, sends hc hl hu⟩
  · intro d K hsub hk
    rw [exterior hc]
    refine ConEscape.mono (ConEscape.scale (h.escape d K hsub hk) h2) ?_
    exact (tendsto_map.comp (Rescale.tendsto (inv_pos.mpr hc)))

include hc in
lemma past_complete {U} (h : g.PastComplete U) :
    (g.scale (c ^ 2)).PastComplete U := by
  unfold PastComplete IsCausal
  rw [(cones hc).causal, Rescale.life (sq_pos_of_pos hc).ne']
  exact h

include hc in
lemma prototype [GeoCore] [Fan.ExpandsAPI] {D} (h : Prototype X D) :
    Prototype (region c X) D :=
  ⟨payload hc h.1, past_complete hc h.2.1, h.2.2.scale (sq_pos_of_pos hc)⟩

/-! ## Data labels, balls, witness, cost -/

def old (hc : 0 < c) : V 3 ≃L[ℝ] V 3 :=
  (Units.mk0 c hc.ne')⁻¹ • ContinuousLinearEquiv.refl ℝ _

lemma old_apply (x) : old hc x = c⁻¹ • x := rfl

def ball (hc : 0 < c) (B : Ball) : Ball :=
  ⟨c • B.c, c * B.r, mul_pos hc B.pos⟩

lemma ball_c (B : Ball) : old hc (ball hc B).c = B.c :=
  inv_smul_smul₀ hc.ne' _

lemma ball_closed (B : Ball) :
    (ball hc B).closed = old hc ⁻¹' B.closed := by
  ext x
  change rad (x - c • B.c) ≤ c * B.r ↔ rad (c⁻¹ • x - B.c) ≤ B.r
  have e : c⁻¹ • x - B.c = c⁻¹ • (x - c • B.c) := by rw [smul_sub, inv_smul_smul₀ hc.ne']
  rw [e, rad_smul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc]

open Joint.Insert

lemma noAdj {d U} (h : NoAdj d U) : NoAdj (d.zoom c⁻¹) (old hc ⁻¹' U) := by
  intro y hy x hx
  have d_eq : Constraint.dilatePair c (d.zoom c⁻¹) = d := by
    change Constraint.dilatePair c (Constraint.dilatePair c⁻¹ d) = _
    rw [← Constraint.dilate_mul, mul_inv_cancel₀ hc.ne', Constraint.dilate_one]
  have pre : (c • ·) ⁻¹' (old hc ⁻¹' U) = U := by
    ext
    rw [mem_preimage, mem_preimage, old_apply, inv_smul_smul₀ hc.ne']
  have z := hy.dilate hc.ne'
  rw [mul_zero, d_eq, pre] at z
  have r := h _ z (show old hc x ∈ U from hx)
  change y (c • c⁻¹ • x) = 0 at r
  rwa [smul_inv_smul₀ hc.ne'] at r

lemma witness {d D} (h : Witness d D) : Witness (d.zoom c⁻¹) (old hc ⁻¹' D) := by
  obtain ⟨_, o, n, b, h⟩ := h
  exact ⟨_, o.preimage (old hc).continuous, n.preimage (old hc).surjective,
    preimage_mono b, noAdj hc h⟩

variable [Static.API] [SecondAPI] [AF.API]

lemma cost {A : ℝ} {K R} {p : AF} (h : Cost p.d K R (A * p.m ^ 2)) :
    Cost (AF.dilate hc p).d (old hc ⁻¹' K) (old hc ⁻¹' R)
      (A * (AF.dilate hc p).m ^ 2) := by
  rw [AF.dilate_d, AF.dilate_m, mul_pow, mul_left_comm]
  apply h.pullback hc (old hc)
  intro x _ v
  apply le_of_eq
  rw [old_apply, old_apply, bil_smul_left, bil_smul_right, sq, mul_assoc,
    mul_inv_cancel_left₀ hc.ne', mul_inv_cancel_left₀ hc.ne']
  rfl

/-! ## Assembly on a neighborhood -/

variable [GeoCore] [Fan.ExpandsAPI] [SurfaceAPI]

lemma mission {q : AF} {K}
    (h : ∃ X : Mission, X.Valid ∧ X.data = q.d ∧
      ∃ D, Prototype X.toRegion D ∧ MapsTo X.σ K D) :
    ∃ X : Mission, X.Valid ∧ X.data = (AF.dilate hc q).d ∧
      ∃ D, Prototype X.toRegion D ∧ MapsTo X.σ (old hc ⁻¹' K) D := by
  obtain ⟨X, v, e, D, p, m⟩ := h
  have hi := inv_pos.mpr hc
  refine ⟨_, v.zoom hi 0, ?_, D, prototype (inv_pos.mpr hi) p, ?_⟩
  · rw [AF.dilate_d, v.zoom_data hi, e]
    simp only [zero_add]
    rfl
  · intro x hx
    change X.σ (0 + c⁻¹ • x) ∈ D
    rw [zero_add]
    exact m hx

lemma post {A} {p : AF} (h : Recut.Post Prototype A p) :
    Recut.Post Prototype A (AF.dilate hc p) := by
  obtain ⟨⟨R, hs⟩, K, B, hk, hB, ⟨D, hd, hmiss, hw⟩, ev⟩ := h
  refine ⟨⟨_, AF.dilate_static hc hs⟩, old hc ⁻¹' K, ball hc B,
    (old hc).toHomeomorph.isCompact_preimage.mpr hk, ?_, ⟨old hc ⁻¹' D,
      (old hc).toHomeomorph.isCompact_preimage.mpr hd, ?_, ?_⟩, ?_⟩
  · rw [ball_closed]
    exact preimage_mono hB
  · rwa [mem_preimage, ball_c]
  · rw [AF.dilate_d]
    exact witness hc hw
  · rw [ball_closed, ← (AF.dilate hc).map_nhds_eq p, eventually_map]
    filter_upwards [ev] with q hq
    exact ⟨cost hc hq.1, mission hc hq.2⟩

public theorem provider : Prescribe where
  zoom {A p} h {E} hE := by
    refine ⟨_, post (div_pos hE p.pos) h, ?_⟩
    rw [AF.dilate_m, div_mul_cancel₀ _ p.pos.ne']

end Scale
end Joint
end

namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Scale.provider
end Assembly.Joint

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
