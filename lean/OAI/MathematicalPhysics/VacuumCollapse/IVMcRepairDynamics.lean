module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMixedGround
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair.SmoothOps
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair.Incident
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpaceFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceMore
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Vacuum jets of patched metrics

Deterministic facts about families and the interior of the patch. We
use the Banach formulation of the physical gravitational operator to
control family regularity and the linearization in singleton slots.
In the interior, its slots agree locally with those of a global extension
of the small chamber stress. Covariance is needed only at order zero in the
family: we transfer in the interior pointwise before taking compared
parameter jets.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

public section

/-!
## Physical gauge facts

Banach and mixed-derivative interface for echoing C^k gauges.
Also a boundedness criterion useful for maps of raw fields in general.
-/

open Stabilization.Branching

open Filter SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.EAlg Stabilization.Branching.EAlg
open Stabilization Stabilization.McRepair
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace SmoothBranching.Gauge

/-- Sequential closed-graph criterion. -/
theorem Strong.op_closed
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge E} {q : Gauge F} (hp : p.Strong) (hq : q.Strong)
    (L : E →ₗ[ℝ] F)
    (h : ∀ ⦃x⦄, p.mem x → q.mem (L x))
    (g : ∀ {u : ℕ → E} {x y}, p.Tendsto u atTop x → q.Tendsto (L ∘ u) atTop y → y = L x) :
    (p.op q).mem L := by
  let := hp.normed
  let := hq.normed
  have := hp.completeSpace
  have := hq.completeSpace
  let M : hp.valid.Space →ₗ[ℝ] hq.valid.Space :=
    { toFun := fun x => ⟨L x.val, h x.mem⟩
      map_add' := fun x y => Valid.Space.ext (map_add L ..)
      map_smul' := fun c x => Valid.Space.ext (map_smul L ..) }
  have hc : Continuous M :=
    M.continuous_of_seq_closed_graph fun _ _ _ hu hy =>
      Valid.Space.ext (g (hp.valid.tendsto_iff.mp hu) (hq.valid.tendsto_iff.mp hy))
  let N : hp.valid.Space →L[ℝ] hq.valid.Space := ⟨M, hc⟩
  refine ⟨‖N‖, norm_nonneg _, fun x r hx => ?_⟩
  let y : hp.valid.Space := ⟨x, _, hx⟩
  change q (N y).val _
  rw [Valid.Space.ball_iff]
  exact N.le_opNorm_of_le (Valid.Space.ball_iff.mp hx)

end SmoothBranching.Gauge

variable {p k n : ℕ}

namespace Stabilization.McRepair

theorem phys_solid : Solid (Phys p k) := cdGauge_solid.loopsG p

theorem phys_strong : (Phys p k).Strong :=
  ⟨phys_solid.valid, phys_solid.separated, phys_solid.complete⟩

variable {g : Tensor}

theorem phys_cd (h : (Phys p k).mem g) : IsCd k g :=
  let ⟨_, h⟩ := h
  h.2.1

theorem phys_mem (hp : 0 < p) (he : Echo p g) (hc : IsCd k g) :
    (Phys p k).mem g :=
  mem_loopsG.mpr ⟨(loops_field _).mpr he, he.cd_mem hp hc⟩

private theorem eval (x : V 4) :
    ((Phys p k).op Gauge.ofNorm).mem (LinearMap.proj x : Tensor →ₗ[ℝ] Ten ℝ) :=
  ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ CdBall.eval h.2 x⟩

end Stabilization.McRepair

namespace SmoothBranching.Gauge.CdAt

variable {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {f : A → Tensor} {a : A} {v : ι → A} {S : Finset ι}

theorem phys_contDiffAt (h : (Phys p k).CdAt n f a) (x : V 4) :
    ContDiffAt ℝ n (fun t => f t x) a :=
  h.contDiffAt_map _ (McRepair.eval x)

theorem phys_mixG (h : (Phys p k).CdAt n f a) (hs : S.card ≤ n) :
    (Phys p k).mixG v f a S = mixMap v f a S :=
  funext fun x => (h.mixD_map (v := v) _ (McRepair.eval x) hs).symm

end SmoothBranching.Gauge.CdAt

end

namespace Stabilization.McRepair
open Stabilization.Branching

open Set Filter SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground Matrix Stabilization.Branching.Ha.Mantle
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Patch from expanding chamber to physical space

We taper across physical latitudes corresponding to expanding radii in
(0.1275, 0.128), with identity overlap range near 0.128. The linear patch
works both for metric components and normalized stresses; we prove its
boundedness by closed graph. For the metric we also need the nonlinear
operation, including compatibility at singleton slots.
-/

@[expose] public section
open SmoothBranching.Extensions

local notation "N" => Mat 10 10
local notation "U" => Ground (Ten ℝ)

variable {p k : ℕ} {x y : V 4}

def taper (x : V 4) : ℝ := X.indicator (fun _ => 1) x - mask 0.1277 0.1278 x

private theorem taper_eq (hx : x ≠ 0) :
    taper x = 1 - mask 0.1277 0.1278 x := by
  rw [taper, indicator_of_mem (show x ∈ X from hx)]

theorem taper_zero : taper 0 = 0 := by
  rw [taper, mask_origin, indicator_of_notMem (show 0 ∉ X from fun h => h rfl), sub_self]

private theorem taper_cd (hx : x ≠ 0) : ContDiffAt ℝ k taper x :=
  (contDiffAt_const.sub (mask_cd (n := k) (by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top)) hx)).congr_of_eventuallyEq
    ((isOpen_X.eventually_mem hx).mono fun _ h => taper_eq h)

private theorem taper_echo (p : ℕ) : Echo p taper := by
  intro x
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [taper_eq hx, taper_eq ((dy_eq_zero _).not.mpr hx), mask_dy]

theorem taper_hi (hy : 0.1278 ≤ radF (sp y)) : taper (ofF y) = 1 := by
  rw [taper_eq (ofF_ne _), mask_zero (by norm_num) (by norm_num) (ofF_ne _)
    ((le_lat_ofF (by norm_num) (by norm_num)).mpr hy), sub_zero]

private theorem outside_iff {r : ℝ} (h : 0.126 ≤ r) (h' : r ≤ 0.14) :
    x ∈ outside r ↔ x ≠ 0 ∧ lat x < Cyl.cut r := by
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨hx, lt_of_not_ge fun he => ?_⟩
    have hd := mem_domD_of_cut_le he
    apply (hx' hd).not_ge
    rwa [← le_lat_ofF h h', ofF_toF hd]
  · rintro ⟨hx, hx'⟩
    refine ⟨hx, fun hd => lt_of_not_ge ?_⟩
    rw [← le_lat_ofF h h', ofF_toF hd]
    exact hx'.not_ge

theorem outside_open {r : ℝ} (h : 0.126 ≤ r) (h' : r ≤ 0.14) : IsOpen (outside r) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨hx, hx'⟩ := (outside_iff h h').mp hx
  have hc := (contDiffAt_lat (k := 0) hx).continuousAt
  exact mem_of_superset (inter_mem (isOpen_X.mem_nhds hx) (hc (gt_mem_nhds hx')))
    (fun _ hw => (outside_iff h h').mpr hw)

theorem taper_lo (hx : x ∈ outside 0.1277) : taper x = 0 := by
  obtain ⟨hx, h⟩ := (outside_iff (by norm_num) (by norm_num)).mp hx
  rw [taper_eq hx, mask_one (by norm_num) (by norm_num) hx h.le, sub_self]

theorem either_side {c : ℝ} (hx : x ≠ 0) :
    x ∈ outside c ∨ (∃ y, ofF y = x ∧ c ≤ radF (sp y)) := by
  by_cases h : x ∈ domD
  · rcases lt_or_ge (radF (sp (toF x))) c with hr | hr
    · exact .inl ⟨hx, fun _ => hr⟩
    · exact .inr ⟨_, ofF_toF h, hr⟩
  · exact .inl ⟨hx, fun h' => (h h').elim⟩

structure Frame (f : V 4 → N) : Prop where
  cd : ContDiff ℝ ∞ f
  det (y : V 4) : (f y).det ≠ 0
  shift (y : V 4) (t : ℝ) : f (y + tx t 0) = f y

def patch (f : V 4 → N) : (U × Tensor) →ₗ[ℝ] Tensor where
  toFun z x := z.2 x + taper x •
    ((f (toF x))⁻¹ *ᵥ z.1.uncurry (toF x) - z.2 x)
  map_add' u v := by
    funext x
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Ground.uncurry, mulVec_add,
      add_sub_add_comm, smul_add]
    exact add_add_add_comm ..
  map_smul' a u := by
    funext x
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, Ground.uncurry, mulVec_smul,
      ← smul_sub, RingHom.id_apply, smul_add]
    rw [smul_comm (taper x) a]

variable {f : V 4 → N} {z : U × Tensor}

theorem patch_apply (f : V 4 → N) (z : U × Tensor) (x : V 4) : patch f z x =
    z.2 x + taper x • ((f (toF x))⁻¹ *ᵥ z.1.uncurry (toF x) - z.2 x) := rfl

theorem patch_chart (f : V 4 → N) (z : U × Tensor) (y : V 4) : patch f z (ofF y) =
    z.2 (ofF y) + taper (ofF y) • ((f y)⁻¹ *ᵥ z.1.uncurry y - z.2 (ofF y)) := by
  rw [patch_apply, toF_ofF]

theorem patch_off (h : taper x = 0) : patch f z x = z.2 x := by
  rw [patch_apply, h, zero_smul, add_zero]

theorem patch_hi (hy : 0.1278 ≤ radF (sp y)) :
    patch f z (ofF y) = (f y)⁻¹ *ᵥ z.1.uncurry y := by
  rw [patch_chart, taper_hi hy, one_smul, add_sub_cancel]

private theorem le_inf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top)

private theorem patch_cd (hf : Frame f)
    (ha : ContDiff ℝ k z.1.uncurry) (hb : IsCd k z.2) :
    IsCd k (patch f z) where
  at_zero := (patch_off taper_zero).trans hb.at_zero
  contDiffAt {x} hx := by
    have h := hb.contDiffAt hx
    rcases either_side (c := 0.1277) hx with hor | ⟨y, rfl, _⟩
    · exact h.congr_of_eventuallyEq
        (((outside_open (by norm_num) (by norm_num)).eventually_mem hor).mono
          fun _ ht => patch_off (taper_lo ht))
    · have t := (contDiffAt_toF (ofF_mem y)).of_le (le_inf k)
      exact h.add ((taper_cd hx).smul
        (((((hf.cd.of_le (le_inf k)).contDiffAt.comp _ t).matrix_inv (hf.det _)).matrix_mulVec
          (ha.contDiffAt.comp _ t)).sub h))

private theorem patch_echo (hf : Frame f)
    (ha : Function.Periodic z.1 (shift p)) (hb : Echo p z.2) :
    Echo p (patch f z) := by
  intro x
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [patch_apply, patch_apply, taper_echo p x, hb x]
  rcases either_side (c := 0.1277) hx with hor | ⟨y, rfl, _⟩
  · rw [taper_lo hor, zero_smul, zero_smul]
  · have e : dy p (ofF y) = ofF (y + tx (shift p) 0) := by
      rw [ofF_shift, exp_shift]; rfl
    rw [e, toF_ofF, toF_ofF, hf.shift]
    rw [Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, ha]
    rfl

theorem patch_bound (hf : Frame f) (hp : 0 < p) :
    (((Cyclic (shift p) (k+1)).prod (Phys p k)).op (Phys p k)).mem (patch f) := by
  refine (cyclic_strong.prod phys_strong).op_closed phys_strong _ ?_ ?_
  · rintro z ⟨r, ha, hb⟩
    exact phys_mem hp (patch_echo hf ha.1.2 hb.1.echo)
      (patch_cd hf (contDiff_iff_contDiffAt.mpr fun _ =>
        (cyclic_class ⟨r, ha⟩ (by omega)).at trivial) hb.2.1)
  · intro u z w hu hw
    funext x
    have h : Tendsto (fun n => (u n).2 x) atTop (𝓝 (z.2 x)) := by
      apply tendsto_pi_nhds.mp (phys_solid (p := p) (k := k) |>.tendsto _) x
      exact fun _ h => (hu _ h).mono fun _ hy => hy.2
    have g (y) : Tendsto (fun n => (u n).1.uncurry y) atTop (𝓝 (z.1.uncurry y)) := by
      refine Metric.tendsto_nhds.mpr fun ε he => (hu _ (half_pos he)).mono fun n hy => ?_
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (Iso_eval hy.1.2 trivial _) (half_lt_self he)
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp (phys_solid.tendsto hw) x)
    exact h.add (tendsto_const_nhds.smul
      ((((f _)⁻¹).mulVecLin.continuous_of_finiteDimensional.tendsto _ |>.comp (g (toF x))).sub h))

def exportStress (u : U) : Tensor := patch (stressFrame .f) (u, 0)

def body (u : U) : U := fun t x => ten (Reduced.decode (u t x))

def dress (u : U) (g : Tensor) : Tensor := patch (metricFrame .f) (body u, g)

theorem stress_smooth (hp : 0 < p) :
    (Cyclic (shift p) (k+1)).SmoothNear (Phys p k) 5 exportStress 0 := by
  have i := Gauge.SmoothNear.id (d := 5) cyclic_valid
    (show (Cyclic (shift p) (k+1)).mem (0 : U) from ⟨_, cyclic_valid.zero⟩)
  exact (i.pair (.const cyclic_valid phys_strong.valid i.mem ⟨_, phys_strong.valid.zero⟩)).map
    phys_strong.valid _ (patch_bound ⟨stressFrame_cd _, stressFrame_det _, stressFrame_shift _⟩ hp)

theorem export_zero : exportStress 0 = 0 := (patch _).map_zero

theorem dress_smooth (hp : 0 < p) (hz : ((Cyclic (shift p) (k+1)).prod (Phys p k)).mem z) :
    ((Cyclic (shift p) (k+1)).prod (Phys p k)).SmoothNear (Phys p k) 5
      (fun q => dress q.1 q.2) z := by
  have h : ContDiff ℝ ∞ (fun a => ten (Reduced.decode a)) :=
    ten.contDiff.comp (contDiff_iff_contDiffAt.mpr fun _ => Reduced.decode_cd contDiffAt_id)
  have i := Gauge.SmoothNear.id (d := 5) (cyclic_valid.prod phys_strong.valid) hz
  have j := i.fst cyclic_valid
  exact (((smoothNear_cyclic h j.apply_mem).comp j (by decide)).pair (i.snd phys_strong.valid)).map
    phys_strong.valid _ (patch_bound ⟨metricFrame_cd _, metricFrame_det _, metricFrame_shift _⟩ hp)

variable {u : U} {g : Tensor}

theorem dress_lo (hx : x ∈ outside 0.1277) : dress u g x = g x :=
  patch_off (taper_lo hx)

theorem dress_hi (hy : 0.1278 ≤ radF (sp y)) : geP (dress u g) y = Ha.met u y := by
  rw [geP, ← metricFrame_mul, place_f, dress, patch_hi hy, mv_inv (metricFrame_det _ _)]
  change mat (ten (Reduced.decode (u.uncurry y))) = Reduced.decode (u.uncurry y)
  rw [Reduced.decode]
  simp only [map_smul, ten_mat]

/-- Identification in the patching zone. -/
theorem frame_eq (g : Tensor) (y : V 4) :
    (metricFrame .f y)⁻¹ *ᵥ ten (geP g y) = g (ofF y) := by
  rw [geP, ← metricFrame_mul, ten_mat, inv_mv (metricFrame_det _ _), place_f]

theorem dress_center (h : ∀ y, 0.123 ≤ radF (sp y) → Ha.met u y = geP g y) :
    dress u g = g := by
  funext x
  obtain rfl | hx := eq_or_ne x 0
  · exact patch_off taper_zero
  rcases either_side (c := 0.1277) hx with hor | ⟨y, rfl, hy⟩
  · exact dress_lo hor
  have e : (body u).uncurry y = ten (geP g y) :=
    congrArg ten (h y (le_trans (by norm_num) hy))
  rw [dress, patch_chart, e, frame_eq, sub_self, smul_zero, add_zero]

theorem match_zero {w : U}
    (h : dmet u w y = geP g y) (hw : w.uncurry y = 0) : g (ofF y) = 0 := by
  change (fderiv ℝ Reduced.decode _) (w.uncurry y) = _ at h
  rw [← frame_eq g y, ← h, hw, map_zero, map_zero, mulVec_zero]

theorem dress_congr {u' : U} {g' : Tensor} (hu : u.uncurry y = u'.uncurry y)
    (hg : g (ofF y) = g' (ofF y)) : dress u g (ofF y) = dress u' g' (ofF y) := by
  have h : (body u).uncurry y = (body u').uncurry y :=
    congrArg (fun t => ten (Reduced.decode t)) hu
  simp only [dress, patch_chart, h, hg]

/-- In the exterior the patch preserves singleton slots under linearized
matching. The two family arguments may each be nonlinear. -/
theorem dress_singleton {A ι : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {v : ι → A} {i : ι} {G : A → U} {H : A → Tensor} {w : U} {h : Tensor}
    (hg : ∀ y, DifferentiableAt ℝ (fun a => (G a).uncurry y) 0)
    (hh : ∀ x, DifferentiableAt ℝ (fun a => H a x) 0)
    (eg : mixMap₂ v G 0 {i} = w) (eh : mixMap v H 0 {i} = h)
    (e : ∀ y, radF (sp y) ∈ Ioo 0.1275 0.128 → dmet (G 0) w y = geP h y)
    (hx : x ∈ outside 0.128) :
    mixMap v (fun a => dress (G a) (H a)) 0 {i} x = h x := by
  rcases either_side (c := 0.1277) hx.1 with ho | ⟨y, rfl, hy⟩
  · rw [mixMap, show (fun a => dress (G a) (H a) x) = _ from
      funext fun _ => dress_lo ho]
    exact congrFun eh x
  have hyr := hx.2 (ofF_mem y)
  rw [toF_ofF] at hyr
  let g a := (G a).uncurry y
  let l a := H a (ofF y)
  have dg : fderiv ℝ g 0 (v i) = w.uncurry y :=
    (mixD_singleton i).symm.trans (congrArg (fun z => Ground.uncurry z y) eg)
  have dl : fderiv ℝ l 0 (v i) = h (ofF y) :=
    (mixD_singleton i).symm.trans (congrFun eh _)
  let L := ((metricFrame .f y)⁻¹).mulVecLin.toContinuousLinearMap.comp ten
  let D := fderiv ℝ Reduced.decode (g 0)
  have key : L (D (w.uncurry y)) = h (ofF y) := by
    change (metricFrame .f y)⁻¹ *ᵥ ten (dmet (G 0) w y) = _
    rw [e y ⟨lt_of_lt_of_le (by norm_num) hy, hyr⟩, frame_eq]
  have dec : HasFDerivAt Reduced.decode D (g 0) :=
    ((Reduced.decode_cd (n := 1) contDiffAt_id).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun a => L (Reduced.decode (g a)))
      (L.comp (D.comp (fderiv ℝ g 0))) 0 :=
    L.hasFDerivAt.comp _ (dec.comp _ (hg y).hasFDerivAt)
  have hd' : HasFDerivAt l (fderiv ℝ l 0) 0 := (hh _).hasFDerivAt
  have full := hd'.add ((hd.sub hd').const_smul (taper (ofF y)))
  rw [mixMap, mixD_singleton]
  simp only [dress, patch_chart]
  change fderiv ℝ (l + taper (ofF y) • ((fun a => L (Reduced.decode (g a))) - l)) 0 (v i) = _
  rw [full.fderiv]
  change fderiv ℝ l 0 (v i) + taper (ofF y) •
    (L (D (fderiv ℝ g 0 (v i))) - fderiv ℝ l 0 (v i)) = _
  rw [dg, key, dl, sub_self, smul_zero, add_zero]

end

/-! ## Vacuum jets of patched metrics -/

section

local notation "U" => Ground (Ten ℝ)

variable {p k : ℕ} {g : Tensor} {x y : V 4}

public theorem grav_local {h : Tensor} (e : g =ᶠ[𝓝 x] h) :
    grav g x = grav h x :=
  grav_congr e

public theorem gravLin_local {h h' : Tensor} (e : h =ᶠ[𝓝 x] h') :
    gravLin g h x = gravLin g h' x :=
  gravLin_congr .rfl e

section Family
open scoped SmoothBranching.FastInstances.Normed

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {T : A → Tensor}

private theorem cd_iff :
    (Phys p k).CdAt 4 T 0 ↔
    ∃ W : A → Cyc p k (Ten ℝ), ContDiffAt ℝ 4 W 0 ∧ (fun a => (W a).val) =ᶠ[𝓝 0] T := by
  have e : Phys p k = Cyc.gauge p k :=
    Gauge.ext fun _ _ => and_congr (loops_field _) Iff.rfl
  have hq := e ▸ (phys_strong (p := p) (k := k))
  rw [e]
  let := hq.normed
  constructor
  · intro h
    refine ⟨_, Cyc.spaceEquiv.symm.contDiff.contDiffAt.comp _ h.cd, ?_⟩
    filter_upwards [h.lifts] with a ha
    exact Cyc.val_spaceEquiv_symm _ |>.trans ha
  · rintro ⟨W, hW, h⟩
    refine hq.of_lift (Cyc.spaceEquiv.contDiff.contDiffAt.comp _ hW) ?_
    filter_upwards [h] with a ha
    exact (Cyc.val_spaceEquiv _).trans ha

private theorem singleton {ι : Type} (w : A → Cyc p k (Ten ℝ))
    (hw : DifferentiableAt ℝ w 0) (e : (fun a => (w a).val) =ᶠ[𝓝 0] T)
    (v : ι → A) (i : ι) :
    mixMap v T 0 {i} = (fderiv ℝ w 0 (v i)).val := by
  funext x
  have eq : (fun a => T a x) =ᶠ[𝓝 0] (Cyc.eval x ∘ w) := by
    filter_upwards [e] with a ha
    rw [Function.comp_apply, Cyc.eval_apply, ha]
  rw [mixMap, mixD_congr eq, mixD_singleton,
    ((Cyc.eval x).hasFDerivAt.comp _ hw.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, Cyc.eval_apply]

public theorem gravity_slots (hp : 0 < p) (h : (Phys p (k+2)).CdAt 4 T 0)
    (hg : Good (T 0)) :
    (Phys p k).CdAt 4 (grav ∘ T) 0 ∧
      ∀ {ι : Type} (v : ι → A) (i : ι), mixMap v (grav ∘ T) 0 {i} =
        gravLin (T 0) (mixMap v T 0 {i}) := by
  obtain ⟨w, hw, e⟩ := cd_iff.mp h
  have e0 : (w 0).val = T 0 := e.self_of_nhds
  have hg' : Good (w 0).val := e0.symm ▸ hg
  have hc := (gravCyc_cd hp hg').of_le (show 4 ≤ ∞ by decide)
  have cd := hc.comp 0 hw

  have eq : (fun a => ((gravCyc k ∘ w) a).val) =ᶠ[𝓝 0] grav ∘ T := by
    filter_upwards [hw.continuousAt.eventually (eventually_gravCyc_val hp hg'), e]
      with a ha ea
    exact ha.trans (congrArg grav ea)
  refine ⟨cd_iff.mpr ⟨_, cd, eq⟩, ?_⟩
  intro ι v i
  have dw := hw.differentiableAt (by decide)
  rw [singleton _ (cd.differentiableAt (by decide)) eq, singleton _ dw e,
    fderiv_comp _ (hc.differentiableAt (by decide)) dw, ContinuousLinearMap.comp_apply,
    fderiv_gravCyc_val hp hg', e0]

end Family

/-! ## Physical comparison -/

variable [CovarianceAPI] {γ : ℕ} {P : ℝ} {u : U} {s : Setup}

/-- Local comparison, as in `Through`, here for just the expanding chart. -/
private theorem compare
    (hc : IsCd 2 g)
    (hd : (mat (g (ofF y))).det ≠ 0)
    (hu : ContDiffAt ℝ 2 u.uncurry y)
    (hm : geP g =ᶠ[𝓝 y] Ha.met u) :
    weft .e u y = stressFrame .f y *ᵥ grav g (ofF y) := by
  rw [grav_physical (ofF_ne y), stressFrame, place_f, smul_mulVec, mulVec_smul,
    inv_smul_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr (ofF_ne y)).ne'), weft]
  exact ein_overlap ((contDiff_place .f).of_le (by decide)).contDiffAt
    (jac_place_det _ _) (hc.contDiffAt (ofF_ne y)) (gland_cd _ hu) hd
    (subset_closure (mem_interior_iff_mem_nhds.mpr hm))
    (fun z hz => (gland_raw_iff .f g u z).mpr hz) 0

omit [CovarianceAPI] in
private theorem deep {d : ℝ} (h : d < radF (sp y)) :
    ∀ᶠ z in 𝓝 y, d ≤ radF (sp z) :=
  (continuous_radF.comp continuous_sp).continuousAt.eventually (le_mem_nhds h)

variable [ClipAPI] [WardAPI]

private theorem interior (h : Room γ P k s u)
    (hc : IsCd 2 g)
    (hd : (mat (g (ofF y))).det ≠ 0)
    (hm : ∀ z, 0.1278 ≤ radF (sp z) → geP g z = Ha.met u z)
    (hy : 0.1278 < radF (sp y)) :
    grav g (ofF y) = exportStress (stress s u) (ofF y) := by
  have hz : 0.1276 < depth y := lt_of_lt_of_le (lt_trans (by norm_num) hy) (le_torRadF _)
  rw [exportStress, patch_hi hy.le, stress_eq h.right h.no_alloc (h.desk y) hz,
    compare hc hd ((cyclic_class h.mem (j := 2) (by omega)).at trivial) ((deep hy).mono hm),
    inv_mv (stressFrame_det _ _)]

public theorem interior_mix {A ι : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (v : ι → A) (S : Finset ι)
    {T : A → Tensor} {G : A → U}
    (hg : Good (T 0))
    (hc : (Phys p 2).CdAt 4 T 0)
    (hu : ∀ᶠ a in 𝓝 0, Room γ P k s (G a))
    (hm : ∀ a z, 0.1278 ≤ radF (sp z) → geP (T a) z = Ha.met (G a) z)
    (hy : 0.128 ≤ radF (sp y)) :
    mixMap v (grav ∘ T) 0 S =ᶠ[𝓝 (ofF y)]
      mixMap v (fun a => exportStress (stress s (G a))) 0 S := by
  have i : Tendsto toF (𝓝 (ofF y)) (𝓝 y) := by
    simpa using (contDiffAt_toF (ofF_mem y)).continuousAt.tendsto
  filter_upwards [isOpen_domD.eventually_mem (ofF_mem y),
    i.eventually (deep (d := 0.1279) (lt_of_lt_of_le (by norm_num) hy))]
    with x hx hx'
  obtain ⟨z, rfl, hz⟩ : ∃ z, ofF z = x ∧ 0.1278 < radF (sp z) :=
    ⟨_, ofF_toF hx, lt_of_lt_of_le (by norm_num) hx'⟩
  have hd := (mat.continuous.matrix_det.continuousAt.comp
    (hc.phys_contDiffAt (ofF z)).continuousAt).eventually_ne (det_ne_of_good hg (ofF_ne z))
  apply mixD_congr
  filter_upwards [hd, hc.around, hu] with a hd ha room
  exact interior room (phys_cd ha) hd (hm a) hz

/-- Base physical vacuum implies exact zero of the chamber trial's base
residual in the relevant interior. -/
public theorem Room.resid_zero [Taylor.API]
    (h : Room γ P k s u) (hg : Good g) (hc : IsCd 2 g) (hv : grav g = 0)
    (hm : ∀ y, 0.123 ≤ radF (sp y) → Ha.met u y = geP g y)
    (hz : (scene s).C u = 0) : resid s u = 0 := by
  have hz' (y) (hy : 0.123 < radF (sp y)) : ((scene s).F u).uncurry y = 0 := by
    have e : weft .e u y = 0 := by
      rw [compare hc (det_ne_of_good hg (ofF_ne y))
        ((cyclic_class h.mem (j := 2) (by omega)).at trivial)
        ((deep hy).mono fun _ h => (hm _ h).symm), hv, Pi.zero_apply, mulVec_zero]
    apply (NE_eq_zero (h.desk y).good).mp
    rw [(h.desk y).ward, e, hz, Scene.B_zero,
      Scene.alloc_eq_zero (show (scene s).setup.na = 0 from h.no_alloc)]
    change 0 + 0 - 0 = (0 : Ten ℝ)
    simp
  funext t x
  change χ (torRadF x) • ((scene s).F u t x) = 0
  rcases le_or_gt (torRadF x) 0.12755 with lo | hi
  · rw [χ_lo lo, zero_smul]
  obtain ⟨i, _, hi'⟩ := torRadF_cube x
  rw [← (cyclic_mem.mp h.smooth_F.apply_mem).1 t trivial x i,
    ← uncurry_tx ((scene s).F u), hz', smul_zero]
  rw [sp_tx, ← hi']
  exact lt_trans (by norm_num) hi

end

end Stabilization.McRepair

end

end OAI.MathematicalPhysics.VacuumCollapse
