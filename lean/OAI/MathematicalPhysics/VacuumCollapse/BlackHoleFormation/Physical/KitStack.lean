module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitSeam
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.KitSouth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI

/-!
# Stacking the old slabs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter SmoothBranching.Glue
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
## Tapered fields for the truncated Past piece
-/

section

open SmoothBranching.NP SmoothBranching.Coord South

namespace Hearth
variable {a : Hearth} {x : V 4}

/-- Final chart fields in actual units. -/
structure PastFields (a : Hearth) (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) : Prop where
  fit : ∀ x ∈ a.b.past.K, ∀ᶠ y in 𝓝 x, Fit g Ω y
  north : ∀ x : V 4, 0 ≤ x 0 → ∃ r : ℝ, 0 < r ∧
    Ω x = r * a.oldΩ x ∧ g x = r ^ 2 • a.f.g x
  one : ∀ x ∈ a.launch, Ω =ᶠ[𝓝 (a.r.σ x)] fun _ => 1

structure Raw (a : Hearth) (x : V 4) : Prop where
  met : IsMetricAt ∞ a.f.g x
  sliced : Sliced (a.f.g x)
  factor : ContDiffAt ℝ ∞ a.f.Ω x
  zero : x ∈ scri → a.f.Ω x = 0
  submersion : x ∈ scri → x ≠ 0 → fderiv ℝ a.f.Ω x ≠ 0
  pos : x ∈ inside → 0 < a.f.Ω x
  vac : x ∈ inside → Vac (phys a.f.g a.f.Ω) x

namespace Valid
variable (ha : a.Valid)
include ha

lemma raw (hx : x ∈ a.b.past.K) : ∀ᶠ y in 𝓝 x, Raw a y := by
  filter_upwards [(ha.past.margin x hx).eventually_nhds] with y h
  obtain ⟨cg, s, cd, hz, hi⟩ := h.self_of_nhds
  have met : IsMetricAt ∞ a.f.g y :=
    ⟨cg, h.mono fun _ h => h.2.1.isSymm, s.det_ne⟩
  refine ⟨met, s, cd, fun hy => (hz hy).1, fun hy => (hz hy).2, fun hy => (hi hy).1,
    fun hy => ⟨⟨?_, ?_, ?_⟩, (hi hy).2⟩⟩
  · exact (((cd.inv (hi hy).1.ne').pow _).smul cg).of_le (by decide)
  · exact met.eventually_isSymm.mono fun _ h => h.smul _
  · exact (s.smul (sq_pos_of_pos (inv_pos.mpr (hi hy).1))).det_ne

lemma sign (hx : x ∈ a.b.past.K) (hne : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, (0 ≤ a.f.Ω y ↔ y ∈ cone) ∧ (0 < a.f.Ω y ↔ y ∈ inside) := by
  rcases (show rad (sp x) ≤ x 0 from ha.past_cone hx).eq_or_lt with hs | hi
  · have hs' : x ∈ scri := ⟨hs, ha.past_time hx⟩
    have h := (ha.raw hx).self_of_nhds
    exact Disk.sign hs' hne (h.factor.of_le (by decide)) (h.submersion hs' hne)
      ((ha.raw hx).mono fun _ h => h.zero)
      ((ha.raw hx).mono fun _ h hy => (h.pos hy).le)
  · filter_upwards [Disk.open_inside.mem_nhds ⟨hi, ha.past_time hx⟩, ha.raw hx] with y hy h
    exact ⟨iff_of_true (h.pos hy).le hy.1.le, iff_of_true (h.pos hy) hy⟩

lemma fill [CurvatureAPI] :
    ∃ g Ω, (∀ x : V 4, 0 ≤ x 0 → g x = a.f.g x ∧ Ω x = a.f.Ω x) ∧
      ∀ x ∈ a.b.past.K, ∀ᶠ y in 𝓝 x, Fit g Ω y := by
  have hz := ha.raw ha.shape.past.vertex.1
  have h := hz.self_of_nhds
  obtain ⟨g, Ω, eq, h0⟩ := South.fill (Wedge.Apex.mk_pd
      (h.factor.of_le (by decide)) (hz.mono fun _ h => h.zero) ha.past.critical ha.past.hessian)
    (h.met.of_le (by decide)) h.sliced (hz.mono fun _ h => h.vac)
  refine ⟨_, _, eq, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hne
  · exact h0
  have ht := Disk.time (ha.past_cone hx) hne
  filter_upwards [ha.raw hx, ha.sign hx hne,
    ((continuous_apply _).continuousAt.eventually (le_mem_nhds ht)).eventually_nhds]
    with y hr hs he
  have eg : g =ᶠ[𝓝 y] a.f.g := he.mono fun _ h => (eq _ h).1
  have ev : Ω =ᶠ[𝓝 y] a.f.Ω := he.mono fun _ h => (eq _ h).2
  exact ⟨(hr.met.contDiffAt.of_le (by decide)).congr_of_eventuallyEq eg,
    eg.self_of_nhds.symm ▸ hr.sliced,
    (hr.factor.of_le (by decide)).congr_of_eventuallyEq ev,
    fun hp => (hr.vac (hs.2.mp (hp.trans_eq ev.self_of_nhds))).congr (phys_congr eg ev)⟩

omit ha in
lemma taper {Ω : V 4 → ℝ} {S : Set (V 4)} (hs : IsClosed S)
    (hi : S ⊆ interior {x | 0 < Ω x}) :
    ∃ D : V 4 → ℝ, (∀ x, 0 < D x) ∧
      (∀ x, ContDiffAt ℝ 2 Ω x → ContDiffAt ℝ 2 D x) ∧
      ∀ x ∈ S, ∀ᶠ y in 𝓝 x, D y * Ω y = 1 := by
  obtain ⟨f, cd, b, one, supp⟩ := (flat 4).exists_cutoff hs hi
  have pos x : 0 < 1 - f x + f x * Ω x := by
    rcases (b x).1.eq_or_lt with h | h
    · rw [← h, sub_zero, zero_mul, add_zero]; exact one_pos
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (b x).2)
        (mul_pos h (supp (subset_tsupport f h.ne')))
  refine ⟨_, fun x => inv_pos.mpr (pos x), fun x hx => ?_, fun x hx => ?_⟩
  · have cf : ContDiffAt ℝ 2 f x :=
      (cdAt_iff_contDiffAt (flat 4) line).mp (cd.cdAt (reg_flat x) (by decide))
    exact ((contDiffAt_const.sub cf).add (cf.mul hx)).inv (pos x).ne'
  · filter_upwards [one x hx, mem_interior_iff_mem_nhds.mp (hi hx)] with y e hy
    rw [e, Pi.one_apply, sub_self, one_mul, zero_add, inv_mul_cancel₀ (show 0 < Ω y from hy).ne']

lemma rescale {g : V 4 → Mat 4 4} {Ω D : V 4 → ℝ}
    (hd : ∀ x, 0 < D x) (cd : ContDiffAt ℝ 2 D x) (h : Fit g Ω x) :
    Fit (fun y => (D y * a.M) ^ 2 • g y) (fun y => D y * Ω y) x := by
  refine ⟨(((cd.of_le (by decide)).mul contDiffAt_const).pow _).smul h.cd,
    h.sliced.smul (sq_pos_of_pos (mul_pos (hd x) ha.mass)), cd.mul h.factor, fun hp => ?_⟩
  have hv := h.vac (pos_of_mul_pos_right hp (hd x).le)
  apply (hv.smul (sq_pos_of_pos ha.mass).ne').congr
  exact Eventually.of_forall fun y => by
    rw [phys, Pi.smul_apply, phys, smul_smul, smul_smul, ← mul_pow, ← mul_pow]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (hd y).ne', mul_comm]

lemma past_fields [CurvatureAPI] : ∃ g Ω, PastFields a g Ω := by
  obtain ⟨g, Ω, eq, h⟩ := ha.fill
  obtain ⟨D, hd, cd, one⟩ := taper (Ω := Ω)
    (ha.compact_launch.image ha.rig.cd_σ.continuous).isClosed (by
      rintro _ ⟨x, hx, rfl⟩
      have hi := ha.rig.σ_inside x
      have hp := ((ha.raw hx).self_of_nhds.pos hi).trans_eq
        (eq _ (Disk.time_inside hi).le).2.symm
      exact mem_interior_iff_mem_nhds.mpr
        ((h _ hx).self_of_nhds.factor.continuousAt (lt_mem_nhds hp)))
  refine ⟨_, _, fun x hx => (h x hx).mono (fun _ h => ha.rescale hd (cd _ h.factor) h),
    fun x ht => ⟨_, mul_pos (hd x) ha.mass, ?_, by rw [(eq _ ht).1]⟩,
    fun _ hx => one _ (mem_image_of_mem _ hx)⟩
  rw [(eq _ ht).2, oldΩ, mul_assoc, mul_div_cancel₀ _ ha.mass.ne']

end Valid
end Hearth

end

/-!
## Producing a flat tab from chart fields
-/

section

open South

abbrev sheet (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) : Tab :=
  ⟨flat 4, Lor.ofSlice g, Ω⟩

variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ}

lemma sheet_g {x : V 4} (hp : 0 < Ω x) :
    (sheet g Ω).g.cone x = Cone.ofSlice (phys g Ω x) := by
  rw [Tab.g_cone, ite_eq_left (show 0 < (sheet g Ω).Ω x from hp), phys,
    Cone.ofSlice_smul (sq_pos_of_pos (inv_pos.mpr hp)), inv_pow]
  rfl

lemma sheet_margin [Lor.PushAPI] {S : Set (V 4)} (hc : IsClosed S)
    (h : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, Fit g Ω y) :
    (sheet g Ω).Margin 0 40 S ∧ Warm (sheet g Ω) S := by
  let U := interior {x | Fit g Ω x}
  have o : IsOpen U := isOpen_interior
  have sub : S ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  have fit : ∀ x ∈ U, Fit g Ω x := fun _ hx => interior_subset hx
  have hr : (Lor.ofSlice g).Regular 1 U :=
    Lor.regular_ofSlice (fun x hx => (fit x hx).sliced) o
      (fun x hx => (fit x hx).cd.contDiffWithinAt)
  refine ⟨Tab.Ok.margin ⟨by decide, by decide, reg_flat, o, hr.toGoodOn, hr.pushOn,
    fun x hx => (cdAt_iff_contDiffAt (flat 4) line).mpr (fit x hx).factor, ?_⟩ sub hc,
    fun _ hx => ⟨U, sub hx, hr⟩⟩
  let P := U ∩ Ω ⁻¹' Ioi 0
  have op : IsOpen P := (show ContinuousOn Ω U from
    fun x hx => (fit x hx).factor.continuousAt.continuousWithinAt).isOpen_inter_preimage o isOpen_Ioi
  have hv : ∀ x ∈ P, Vac (phys g Ω) x := fun x hx => (fit x hx.1).vac hx.2
  have reg : (Lor.ofSlice (phys g Ω)).Regular 40 P :=
    Lor.regular_ofSlice
      (fun x hx => (fit x hx.1).sliced.smul (sq_pos_of_pos (inv_pos.mpr hx.2))) op
      (fun x hx => (hv x hx).met.contDiffAt.contDiffWithinAt)
  refine Lor.einstein_zero.mpr ⟨reg.congr (fun _ hx => sheet_g hx.2), fun x hx => ?_⟩
  have eq : (sheet g Ω).g.mat =ᶠ[𝓝 x] phys g Ω :=
    (show ∀ᶠ y in 𝓝 x, y ∈ P from op.mem_nhds hx).mono fun _ hy =>
      congrArg Cone.g (sheet_g hy.2)
  exact (congrFun (Mfd.ricci_flat _) x).trans ((Coord.ricci_congr eq).trans (hv x hx).ric)

end

/-!
## Past tab and launch data
-/

section

open SmoothBranching.World SmoothBranching.World.Panel Pulse.Old

/-! ## Two mundane helpers for seams -/
variable {X : Tab} {m : V 3 → X.N} {x : V 3}

lemma surface_data {K : Set X.N} {A : Set (V 3)} {d : Data}
    (hc : IsCompact A) (maps : MapsTo m A K) (inj : InjOn m A)
    (data : ∀ x ∈ A, X.DataAt m d x) : X.Surface K m A where
  maps := maps
  cd x hx := (data x hx).cd.of_le (by decide)
  space x hx := by
    have hp := (data x hx).space
    unfold Lor.first Mfd.pullback Lor.mat at hp
    rw [Tab.g_eq (data x hx).one] at hp
    exact hp
  proper x _ S h := by
    have cont : ContinuousOn m A :=
      fun _ hx => (data _ hx).cd.continuousAt.continuousWithinAt
    have h' := (hc.inter_right (isClosed_closure (s := S))).image_of_continuousOn
      (cont.mono inter_subset_left)
    obtain ⟨y, hy, eq⟩ := closure_minimal
      (image_mono (inter_subset_inter_right A subset_closure)) h'.isClosed h
    exact ⟨y, hy.1, eq, hy.2⟩
  inj := inj

lemma data_scale [SurfaceAPI] {U : Set X.N} (ok : X.Ok 0 40 U) (hu : m x ∈ U)
    (cd : CdAt (flat 3) X.N 30 m x) (one : X.Ω =ᶠ[𝓝 (m x)] fun _ => 1)
    (hp : (X.g.first (flat 3) m x).PosDef)
    {L : ℝ} (hl : 0 < L) (g : Lor X.N)
    (eq : g.cone =ᶠ[𝓝 (m x)] (X.g.scale (L⁻¹ ^ 2)).cone) :
    X.DataAt m ((g.data m).scale L) x := by
  have d : X.DataAt m (X.g.data m) x := ⟨cd, one, hp, .refl _ _⟩
  refine ⟨cd, one, hp, ?_⟩
  filter_upwards [d.eventually ok hu, cd.continuousAt (ok.isOpen.mem_nhds hu),
    cd.continuousAt eq.eventually_nhds] with y dy hy he
  have h : g.data m y = (X.g.scale (L⁻¹ ^ 2)).data m y :=
    Prod.ext (Lor.first_congr (M := flat 3) he (.refl _ _))
      (Lor.dataK_congr (M := flat 3) he (.refl _ _))
  rw [Lor.scale_data (ok.einstein.good _ (dy.region hy)) dy.space (inv_pos.mpr hl)] at h
  rw [Data.scale_congr h, Data.scale_inv_scale _ hl.ne']

namespace Hearth

def launchData (a : Hearth) := (a.f.launch a.r).scale a.M

open SmoothBranching.NP
namespace PastFields
variable {a : Hearth} {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {z : V 4}
  (h : PastFields a g Ω) (ha : a.Valid)
include h ha
local notation "P" => sheet g Ω

lemma margin [Lor.PushAPI] : (P).Margin 0 40 a.b.past.K :=
  (sheet_margin ha.shape.past.compact.isClosed h.fit).1

lemma warm [Lor.PushAPI] : Warm P a.b.past.K :=
  (sheet_margin ha.shape.past.compact.isClosed h.fit).2

lemma cone (hz : z ∈ a.b.past.K) :
    ∃ r : ℝ, 0 < r ∧ (P).h.cone z = (a.pastRaw.cone z).scale r := by
  obtain ⟨r, hr, -, e⟩ := h.north z ((rad_nonneg _).trans (ha.past_cone hz))
  refine ⟨_, sq_pos_of_pos hr, ?_⟩
  change Cone.ofSlice (g z) = _
  rw [e, Cone.ofSlice_smul (sq_pos_of_pos hr)]
  rfl

lemma pos (hr : Raw a z) (hi : z ∈ inside) : 0 < Ω z := by
  obtain ⟨_, hp, e, -⟩ := h.north z (Disk.time_inside hi).le
  rw [e]
  exact mul_pos hp (div_pos (hr.pos hi) ha.mass)

omit ha in
lemma zero (hr : Raw a z) (hs : z ∈ scri) : Ω z = 0 := by
  obtain ⟨_, -, e, -⟩ := h.north z ((rad_nonneg _).trans_eq hs.1)
  rw [e, oldΩ, hr.zero hs, zero_div, mul_zero]

lemma side (hz : z ∈ a.b.past.K) (hne : z ≠ 0) :
    ∀ᶠ y in 𝓝 z, 0 ≤ Ω y ↔ y ∈ NP.cone := by
  have ht := Disk.time (ha.past_cone hz) hne
  filter_upwards [ha.sign hz hne, (continuous_apply _).continuousAt.eventually (le_mem_nhds ht)]
    with y hy ht
  obtain ⟨_, hp, e, -⟩ := h.north y ht
  rw [e, oldΩ, mul_nonneg_iff_of_pos_left hp, le_div_iff₀ ha.mass, zero_mul]
  exact hy.1

lemma phys (hr : Raw a z) (hi : z ∈ inside) : (P).g.cone z = a.pastG.cone z := by
  obtain ⟨r, hp, e, eg⟩ := h.north z (Disk.time_inside hi).le
  rw [sheet_g (h.pos ha hr hi), South.phys, e, eg, smul_smul, ← mul_pow,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  rfl

local notation "p" => a.r.σ x
local notation "n" => -(fun i => pd i a.r.F (p))

omit h ha in
lemma dot_freq (v : V 4) : n ⬝ᵥ v = -fderiv ℝ a.r.F (p) v := by
  rw [neg_dotProduct, dotProduct_comm, fderiv_apply_eq_sum_pd]
  rfl

lemma temporal (hx : x ∈ a.launch) : ((P).h.cone (p)).temporal n := by
  obtain ⟨r, hr, e⟩ := h.cone ha hx
  rw [e, Cone.scale_temporal _ hr]
  exact ha.past.temporal _ hx (ha.rig.σ_mem _).2

omit h in
lemma cd (hx : x ∈ a.launch) : ContDiffAt ℝ 1 a.r.F (p) :=
  (ha.rig.cd_F _ (ha.rig.sub (ha.past_rig hx))).of_le (by decide)

lemma clock (hx : x ∈ a.launch) : (P).Clock a.r.σ x (-a.r.F) := by
  refine ⟨⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (cd ha hx).neg, fun v hv hn => ?_⟩,
    Eventually.of_forall fun y => neg_eq_zero.mpr (ha.rig.σ_mem y).2⟩
  have ht := h.temporal ha hx v hv hn
  rw [dot_freq] at ht
  erw [jac_mulVec (flat 4) line, fderiv_neg]
  exact ht

lemma space (hx : x ∈ a.launch) : ((P).g.first (flat 3) a.r.σ x).PosDef := by
  have good : ((P).h.cone (p)).Good := (h.fit _ hx).self_of_nhds.sliced.good
  have hk := good.temporal_spacelikeKer (h.temporal ha hx)
  unfold Lor.first Mfd.pullback Lor.mat
  rw [Tab.g_eq (h.one x hx).self_of_nhds]
  refine posDef_iff_bil.mpr ⟨good.isSymm.pull _, fun v hv => ?_⟩
  erw [bil_pull, jac_mulVec (flat 3) (flat 4)]
  apply hk (v := fderiv ℝ a.r.σ x v)
  · rw [dot_freq, neg_eq_zero]
    have e : a.r.F ∘ a.r.σ = fun _ => 0 := funext fun y => (ha.rig.σ_mem y).2
    have d := fderiv_comp x ((cd ha hx).differentiableAt one_ne_zero)
      (ha.rig.cd_σ.contDiffAt.differentiableAt (by decide))
    rw [e, fderiv_fun_const] at d
    exact DFunLike.congr_fun d.symm v
  · exact fun e => hv (ha.rig.rank x (e.trans (map_zero _).symm))

variable [SurfaceAPI] [Lor.PushAPI]

lemma data (hx : x ∈ a.launch) : (P).DataAt a.r.σ a.launchData x := by
  obtain ⟨U, ok, sub, -⟩ := h.margin ha
  refine data_scale ok (sub hx) (cdAt_flat_iff.mpr (ha.rig.cd_σ.contDiffAt.of_le (by decide)))
    (h.one _ hx) (h.space ha hx) ha.mass (Lor.ofSlice (South.phys a.f.g a.f.Ω)) ?_
  filter_upwards [ha.raw hx, Disk.open_inside.mem_nhds (ha.rig.σ_inside x)] with y hr hi
  change Cone.ofSlice (South.phys _ _ y) = ((P).g.cone y).scale _
  rw [h.phys ha hr hi]
  change _ = (Cone.ofSlice (South.phys _ _ y)).scale _
  rw [← Cone.ofSlice_smul (sq_pos_of_pos (inv_pos.mpr ha.mass)), South.phys, South.phys,
    oldΩ, smul_smul, ← mul_pow, inv_div, ← mul_div_assoc, inv_mul_cancel₀ ha.mass.ne', one_div]

lemma below : (P).Below a.b.past.K a.r.σ a.launch where
  toSurface := surface_data ha.compact_launch (fun _ hx => hx)
    ha.rig.embedding.injective.injOn (fun _ hx => h.data ha hx)
  clock _ hx := ⟨_, h.clock ha hx, Eventually.of_forall fun _ hy => neg_nonpos.mpr (ha.past_F hy)⟩

end PastFields
end Hearth

end

/-!
## The upper slab in actual units
-/

section

open SmoothBranching.World SmoothBranching.World.Panel Pulse.Old

namespace Hearth
open South

abbrev up (a : Hearth) := sheet (a.M ^ 2 • a.f.G) (fun _ => 1)

def foldData (a : Hearth) := (Coord.sliceData a.f.G 0).scale a.M

lemma up_g (a : Hearth) : a.up.g = a.futureG :=
  Tab.g_eq_of_one fun _ => rfl

namespace Valid
variable {a : Hearth} (ha : a.Valid)
include ha

lemma up_fit (z : V 4) (hz : z ∈ a.b.late.K) :
    ∀ᶠ y in 𝓝 z, Fit (a.M ^ 2 • a.f.G) (fun _ => 1) y := by
  filter_upwards [(ha.matchAP.future.vacuum hz).eventually_nhds] with y h
  obtain ⟨cd, s, ric⟩ := h.self_of_nhds
  have v : Vac a.f.G y :=
    ⟨⟨cd.of_le (by decide), h.mono fun _ h => h.2.1.isSymm, s.det_ne⟩, ric⟩
  have v' := v.smul (sq_pos_of_pos ha.mass).ne'
  exact ⟨v'.met.contDiffAt.of_le (by decide), s.smul (sq_pos_of_pos ha.mass), contDiffAt_const,
    fun _ => v'.congr (Eventually.of_forall fun _ => by simp [phys])⟩

lemma up_margin [Lor.PushAPI] : a.up.Margin 0 40 a.b.late.K :=
  (sheet_margin ha.shape.late.compact.isClosed ha.up_fit).1

lemma fold_nonempty : a.fold.Nonempty := by
  let x := rim • angle 0
  have h : radClock x = 0 := by
    rw [radClock_eq_zero, rad_smul, abs_of_pos rim_pos, rad_angle, mul_one]
  exact ⟨_, (ha.fold_leg h.ge).mpr (ha.disk_launch (h.le.trans (by norm_num)))⟩

section
variable [SecondAPI] [SurfaceAPI]

lemma fold_data (x : V 3) (hx : x ∈ a.fold) : a.up.DataAt (tx 0) a.foldData x := by
  rw [foldData, ← Coord.sliceData_smul ha.mass]
  have h := ha.up_fit (tx 0 x) hx
  have eq : a.up.g.data (tx 0) =ᶠ[𝓝 x] Coord.sliceData (a.M ^ 2 • a.f.G) 0 := by
    rw [up_g]
    exact ((continuousAt_const.tx continuousAt_id).eventually h).mono
      fun _ h => (Coord.sliceData_eq_induced h.sliced).symm
  refine ⟨cdAt_flat_iff.mpr (contDiffAt_const.tx contDiffAt_id), .refl _ _, ?_, eq⟩
  change ((a.up.g.data (tx 0) x).1).PosDef
  rw [eq.self_of_nhds]
  exact h.self_of_nhds.sliced.sliceMetric_posDef

public theorem fold_space (x : V 3) (hx : x ∈ a.fold) :
    (a.futureG.first (flat 3) (tx 0) x).PosDef := by
  rw [← up_g]
  exact (ha.fold_data x hx).space

lemma fold_above : a.up.Above a.b.late.K (tx 0) a.fold where
  toSurface := surface_data ha.compact_fold (fun _ hx => hx)
    (fun _ _ _ _ he => by simpa using congrArg sp he) ha.fold_data
  clock x hx := by
    refine ⟨fun z : V 4 => z 0,
      ⟨Lor.temporalAt_proj_iff.mpr ((ha.up_fit _ hx).self_of_nhds.sliced.temporal),
        Eventually.of_forall fun _ => rfl⟩, ?_⟩
    filter_upwards [ha.shape.late.local_iff hx] with z hz hy
    refine ⟨(hz.mp hy).1, fun he => ?_⟩
    have e : tx 0 (sp z) = z := by rw [← he, tx_sp]
    exact ⟨_, show tx 0 (sp z) ∈ a.b.late.K from e.symm ▸ hy, e⟩

end

variable {x : V 3}

lemma scale {d d' : Data} (h : d =ᶠ[𝓝 x] d'.scale a.M⁻¹) :
    d.scale a.M =ᶠ[𝓝 x] d' :=
  h.mono fun _ he => by rw [Data.scale_congr he, Data.scale_inv_scale _ ha.mass.ne']

lemma launch_disk (hd : x ∈ baseDisk) : a.launchData =ᶠ[𝓝 x] a.c.d :=
  scale ha (ha.joins.launch ((small_disk hd).le.trans (by norm_num)))

lemma fold_disk (hx : x ∈ a.fold) (hd : x ∈ baseDisk) :
    a.foldData =ᶠ[𝓝 x] a.c.fold :=
  scale ha (ha.joins.fold hx ((small_disk hd).trans (by norm_num)))

lemma fold_outer (hx : x ∈ a.fold) (hd : x ∉ baseDisk) : a.foldData =ᶠ[𝓝 x] a.launchData := by
  rcases le_or_gt (rad x) 0.13 with h | h
  · have lt : rad x < 0.14 := h.trans_lt (by norm_num)
    exact ((scale ha (ha.joins.fold hx lt)).trans
      (ha.fuel.payload.eventually_leg (leg_of_not_disk hd))).trans
      (scale ha (ha.joins.launch lt.le)).symm
  · exact (ha.joins.outer hx h).mono fun _ he => Data.scale_congr he _

end Valid
end Hearth

end

/-!
## Assembling the two old slabs with central panel

Here without the tile hypotheses on the Past part, and through a second splice.
-/

open SmoothBranching.World SmoothBranching.World.Panel Pulse.Old

namespace Hearth
variable {a : Hearth} {x : V 3}

abbrev walls (a : Hearth) := bed a.c.gi a.c.repaired

namespace Valid
variable (ha : a.Valid)
include ha

lemma walls_margin : a.walls.Margin 0 40 a.room := ha.fuel.payload.margin

lemma walls_clock (hd : x ∈ baseDisk) : a.walls.Clock (tx 0) x tau :=
  ⟨ha.fuel.payload.inner (ha.slice_room hd) (by rwa [radius_tx]),
    .of_forall fun _ => tau_tx ..⟩

lemma walls_above : a.walls.Above a.room (tx 0) baseDisk where
  toSurface := surface_data compact_baseDisk (fun _ => ha.slice_room)
    (fun _ _ _ _ he => by simpa using congrArg sp he) ha.fuel.payload.bottom
  clock _ hd := ⟨_, ha.walls_clock hd, Eventually.of_forall fun _ hq =>
    ⟨ha.trimmed.extent.tau_core hq, ha.trimmed.extent.slice_label hq⟩⟩

lemma roof_clock [Lor.PathTheory] (hx : x ∈ a.fold) (hd : x ∈ baseDisk) :
    a.walls.Clock mark x roof :=
  have hl := radClock_of_mem_labels a.trim.ann_subset (ha.fold_iff.mp hx).1
  ⟨ha.fuel.payload.roof_zero (ha.mark_room hx hd) (roof_mark hl.le), eventually_roof_mark hl⟩

end Valid

variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {X : Tab} {s : Seat X}

structure Front (a : Hearth) (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (s : Seat X) : Prop where
  valid : a.Valid
  fields : a.PastFields g Ω
  ok : X.Ok 0 40 univ
  raw : ∀ z ∈ s.past.source, a.Raw z
  splice : Splice (sheet g Ω) a.walls X 40 a.b.past.K a.room a.r.σ (tx 0) baseDisk s.past s.panel

namespace Front

lemma make [SpliceAPI] [Lor.PushAPI] [SurfaceAPI] (ha : a.Valid) (hf : a.PastFields g Ω) :
    ∃ X, ∃ s : Seat X, Front a g Ω s := by
  obtain ⟨X, p, b, ok, h⟩ := SpliceAPI.splice (hf.margin ha) ha.walls_margin
    ((hf.below ha).subset ha.disk_launch (inter_subset_left.trans compact_baseDisk.isClosed.closure_subset))
    ha.walls_above ⟨_, zero_baseDisk⟩ (fun x hd => ⟨_,
      (hf.data ha (ha.disk_launch hd)).congr (.refl _ _) (ha.launch_disk hd).symm,
      ha.fuel.payload.bottom x hd⟩)
  let U := interior {z | a.Raw z}
  have sub : a.b.past.K ⊆ U := fun _ hz => mem_interior_iff_mem_nhds.mpr (ha.raw hz)
  refine ⟨X, ⟨p.restrOpen U isOpen_interior, b, b⟩, ha, hf, ok, fun _ hz => interior_subset hz.2,
    ⟨?_, h.right, h.maps, h.match_germ, h.inter⟩⟩
  exact ⟨h.left.toCopy.restrOpen U isOpen_interior, subset_inter h.left.source sub, h.left.closed⟩

variable (h : Front a g Ω s)
include h

lemma attached : s.Attached a :=
  ⟨h.valid, h.splice.left.source, h.splice.right.source, h.splice.match_germ, h.splice.inter⟩

lemma margin : X.Margin 0 40 (s.dawn a ∪ s.chamber a) :=
  h.ok.margin (subset_univ _) (h.splice.left.closed.union h.splice.right.closed)

variable [SurfaceAPI] [Lor.PushAPI]

lemma data (x) (hx : x ∈ a.fold) : X.DataAt (s.mark a) a.foldData x := by
  by_cases hd : x ∈ baseDisk
  · obtain ⟨U, ok, sub, -⟩ := h.valid.walls_margin
    have dq := h.valid.mark_room hx hd
    exact ((h.valid.fuel.payload.top x (h.valid.fold_iff.mp hx).1 hd).map
      h.splice.right.toCopy (h.splice.right.source dq) ok (sub dq)).congr
      (h.attached.mark_germ hd) (h.valid.fold_disk hx hd)
  obtain ⟨U, ok, sub, -⟩ := h.fields.margin h.valid
  have hl := (h.valid.fold_iff.mp hx).2
  exact ((h.fields.data h.valid hl).map
    h.splice.left.toCopy (h.splice.left.source hl) ok (sub hl)).congr
    (s.eventually_mark_leg a (leg_of_not_disk hd)) (h.valid.fold_outer hx hd)

variable [Lor.PathTheory]

lemma past : X.Below (s.dawn a) (s.past ∘ a.r.σ) a.launch :=
  (h.fields.below h.valid).map h.splice.left.toCopy h.splice.left.source

variable [SpliceAPI]

lemma roof_past {q} (hq : q ∈ a.room) :
    ∀ᶠ y in 𝓝 (s.panel q), y ∈ s.dawn a → roof (s.panel.symm y) ≤ 0 := by
  by_cases hdawn : s.panel q ∈ s.dawn a
  · have hz := (h.attached.panel_dawn hq).mp hdawn
    obtain ⟨z, hd, rfl⟩ := h.valid.trimmed.extent.slice_label hq hz
    have hl := h.valid.disk_launch hd
    rw [← h.attached.launch_eq hd]
    have ht := ((h.valid.walls_clock hd).map h.splice.right.toCopy (h.splice.right.source hq)
      (h.valid.fuel.payload.bottom z hd).cd.continuousAt).congr (h.splice.match_germ z hd)
    obtain ⟨t, hc, hs⟩ := h.past.clock z hl
    have sign := SpliceAPI.clock_sign hc ht (h.past.cd z hl) (h.past.space z hl)
      (h.ok.good.good _ (mem_univ _))
    filter_upwards [hs, sign] with y hy he hmem
    exact (roof_le_tau _).trans (he.1.mp (hy hmem))
  filter_upwards [h.splice.left.closed.isOpen_compl.mem_nhds hdawn] with y hy hm
  exact (hy hm).elim

lemma below : X.Below (s.dawn a ∪ s.chamber a) (s.mark a) a.fold where
  toSurface := surface_data h.valid.compact_fold h.attached.maps_mark h.attached.inj_mark h.data
  clock x hx := by
    by_cases hd : x ∈ baseDisk
    · have hq := h.valid.mark_room hx hd
      have dt := h.valid.fuel.payload.top x (h.valid.fold_iff.mp hx).1 hd
      refine ⟨_, ((h.valid.roof_clock hx hd).map h.splice.right.toCopy
        (h.splice.right.source hq) dt.cd.continuousAt).congr (h.attached.mark_germ hd), ?_⟩
      rw [h.attached.mark_disk hd]
      filter_upwards [h.roof_past hq] with y hy
      rintro (hy' | ⟨p, hp, rfl⟩)
      · exact hy hy'
      · erw [Function.comp_apply, s.panel.left_inv (h.attached.source_panel hp)]
        exact h.valid.trimmed.extent.roof_core hp
    have hl := (h.valid.fold_iff.mp hx).2
    have he := s.eventually_mark_leg a (leg_of_not_disk hd)
    obtain ⟨t, ht, hs⟩ := h.past.clock x hl
    refine ⟨t, ht.congr he, ?_⟩
    rw [he.self_of_nhds]
    filter_upwards [hs, h.splice.right.closed.isOpen_compl.mem_nhds
      ((h.attached.σ_chamber hl).not.mpr hd)] with y hy hn hm
    exact hy (hm.resolve_right hn)

end Front

structure Stack (a : Hearth) (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (s : Seat X) : Prop
    extends Front a g Ω s where
  late : a.up.Patch X 40 a.b.late.K s.future
  seam : ∀ x ∈ a.fold, s.mark a =ᶠ[𝓝 x] s.future ∘ tx 0
  inter : (s.dawn a ∪ s.chamber a) ∩ s.upstairs a = s.mark a '' a.fold

namespace Stack

lemma make [SpliceAPI] [Lor.PathTheory] [Lor.PushAPI] [SurfaceAPI] [SecondAPI]
    (ha : a.Valid) (hf : a.PastFields g Ω) :
    ∃ X, ∃ s : Seat X, Stack a g Ω s := by
  obtain ⟨X, s, h⟩ := Front.make ha hf
  obtain ⟨Y, e, f, ok, sp⟩ := SpliceAPI.splice h.margin ha.up_margin
    h.below ha.fold_above ha.fold_nonempty (fun x hx => ⟨_, h.data x hx, ha.fold_data x hx⟩)
  let t : Seat Y := ⟨s.past.trans e, s.panel.trans e, f⟩
  have eq : t.mark a = e ∘ s.mark a := by
    funext z
    rw [Function.comp_apply, Seat.mark, Seat.mark]
    split <;> rfl
  have img : t.dawn a ∪ t.chamber a = e '' (s.dawn a ∪ s.chamber a) := by
    rw [image_union, Seat.dawn, Seat.chamber, Seat.dawn, Seat.chamber, ← image_comp, ← image_comp]
    rfl
  exact ⟨Y, t, ⟨ha, hf, ok, fun _ hz => h.raw _ hz.1,
      h.splice.trans sp.left Subset.rfl⟩, sp.right,
    fun x hx => by rw [eq]; exact sp.match_germ x hx,
    by rw [eq, img]; exact sp.inter⟩

variable (h : Stack a g Ω s)
include h

lemma warm [Lor.PushAPI] : Warm X (s.K a) :=
  ((Warm.patch (h.fields.warm h.valid) h.splice.left h.ok.reg).union
    (Warm.patch (warm_of_one h.valid.walls_margin (fun _ => rfl)) h.splice.right h.ok.reg)).union
    (Warm.patch (warm_of_one h.valid.up_margin (fun _ => rfl)) h.late h.ok.reg)

lemma seatOK : s.OK a where
  source_past := h.splice.left.source
  source_panel := h.splice.right.source
  source_future := h.late.source
  closed_chamber := h.splice.right.closed
  chart_past := ⟨h.splice.left.symm.iso.cd, h.splice.left.iso.cd⟩
  chart_panel := ⟨h.splice.right.symm.iso.cd, h.splice.right.iso.cd⟩
  chart_future := ⟨h.late.symm.iso.cd, h.late.iso.cd⟩
  side_past z hz := by
    erw [h.splice.left.omega z hz]
    exact ⟨h.fields.pos h.valid (h.raw z hz), h.fields.zero (h.raw z hz)⟩
  local_side z hz hn := by
    filter_upwards [s.past.open_source.mem_nhds (h.splice.left.source hz),
      h.fields.side h.valid hz hn] with y hy he
    erw [h.splice.left.omega y hy]
    exact he
  cone_past z hz := by
    obtain ⟨r, hr, e⟩ := h.fields.cone h.valid hz
    exact ⟨_, hr, (h.splice.left.iso.cone z (h.splice.left.source hz)).trans e⟩
  iso_past := by
    have i := h.splice.left.phys.mono (s.past.open_source.inter Disk.open_inside)
      inter_subset_left (mapsTo_univ ..)
    exact ⟨⟨i.isOpen, i.mapsTo, i.cd, fun z hz =>
      (i.cone z hz).trans (h.fields.phys h.valid (h.raw z hz.1) hz.2), i.det⟩, i.injOn⟩
  positive_panel z hz := (h.splice.right.omega z hz).symm ▸ one_pos
  positive_future z hz := (h.late.omega z hz).symm ▸ one_pos
  iso_panel := by
    erw [fire, ← bed_g]
    exact h.splice.right.phys.maps (mapsTo_univ ..)
  iso_future := by
    erw [← up_g]
    exact h.late.phys.maps (mapsTo_univ ..)
  seam_launch := h.splice.match_germ
  inter_launch := h.splice.inter
  seam_fold := h.seam
  inter_fold := h.inter

end Stack

public theorem old_stack [SpliceAPI] [Lor.PathTheory] [Lor.PushAPI] [SurfaceAPI]
    [SecondAPI] [CurvatureAPI] (ha : a.Valid) :
    ∃ X, ∃ s : Seat X, X.Ok 0 40 univ ∧ s.OK a ∧ Warm X (s.K a) := by
  obtain ⟨g, Ω, hf⟩ := ha.past_fields
  obtain ⟨X, s, h⟩ := Stack.make ha hf
  exact ⟨X, s, h.ok, h.seatOK, h.warm⟩

end Hearth

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
