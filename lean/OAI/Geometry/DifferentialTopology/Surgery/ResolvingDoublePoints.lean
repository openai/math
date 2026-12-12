import OAI.Geometry.DifferentialTopology.Surgery.PinchedSurfaces

/-!
Replace the crossing sheets at a double point by an annulus and glue it to the unchanged part of the
pinched surface.
-/

/-! A smooth local two-sheet resolution. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

structure ResolutionProfile (t : ℝ) (ρ : ℝ→ℝ) : Prop where
 width_pos : t > 0
 smoothAt : ∀x, SmoothAt ρ x
 pos : ∀x, 0 < ρ x
 at_zero : ρ 0 = t
 eq_abs:∀x,t≤|x|→ρ x= |x|
 le_add : ∀x,ρ x≤|x|+t

variable {t : ℝ}

lemma exists_resolutionProfile (h : 0 < t) : ∃ρ, ResolutionProfile t ρ := by
 obtain ⟨b,f,m,n⟩:=exists_smoothCutoff (K:={(0:ℝ)}) isCompact_singleton (p:=fun x=> |x|<t)
   (by
     simpa using continuous_norm.continuousAt (x := (0 : ℝ)) |>.eventually
       (eventually_lt_nhds (by simpa using h:‖(0:ℝ)‖<t)))
 have b0:∀ᶠx in 𝓝 0,b x=1:=by simpa using m
 refine ⟨fun x=>‖x‖+ b x * (t-‖x‖), h, fun x => ?_, fun x => ?_, ?_, fun x p => ?_, fun x => ?_⟩
 · by_cases e : x = 0
   · cases e
     exact (SmoothAt.away _ t).congr (b0.mono fun _ j => by simp [j])
   have g := f.smoothAt
   fun_prop (disch := assumption)

 · rcases (f.range_subset x).1.eq_or_lt with e|v
   · have g:x≠0:=by intro r;rw [r,b0.self_of_nhds] at e;norm_num at e
     rw [←e];simpa using norm_pos_iff.mpr g
   nlinarith [mul_pos v h, (f.range_subset x).2, norm_nonneg x]
 · simp [b0.self_of_nhds]
 · rw [image_eq_zero_of_notMem_tsupport (fun e => p.not_gt (n _ e))]
   simp
 rw [←Real.norm_eq_abs]
 nlinarith [(f.range_subset x).1, (f.range_subset x).2, norm_nonneg x]

open Classical in
def smoothingProfile (t : ℝ) : ℝ→ℝ := if h : 0 < t then (exists_resolutionProfile h).choose else abs

lemma smoothingProfile_resolutionProfile {t} (h : 0 < t) :
    ResolutionProfile t (smoothingProfile t) :=
 (show smoothingProfile t = (exists_resolutionProfile h).choose from dite_eq_left h).symm ▸
   (exists_resolutionProfile h).choose_spec

def resolvedAnnulus (t : ℝ) (x : CylinderModel) : ComplexPlanePair :=
  (smoothingProfile t x.2 • x.1.val, x.2 • x.1.val)

def resolutionTube (t : ℝ) (y : CylinderModel× ℂ) : ComplexPlanePair :=
   ((smoothingProfile t y.1.2 * (1-y.2.re)) • y.1.1.val,
     complexMk y.1.2 y.2.im * y.1.1.val)

def waistCircle (t : ℝ) (z : ℂ) : ComplexPlanePair :=
   (t • z, 0)

private def normalAngle (z : ComplexPlanePair) : ℂ := z.2 * ((direction z.1).val)⁻¹

def resolutionCoords (t : ℝ) (z : ComplexPlanePair) : CylinderModel × ℂ :=
 ((direction z.1, (normalAngle z).re),
   complexMk (1-‖z.1‖ * (smoothingProfile t (normalAngle z).re)⁻¹) (normalAngle z).im)

@[simp] lemma resolutionTube_axis{y : CylinderModel} :
    resolutionTube t (y, 0) = resolvedAnnulus t y := by
  simp[resolvedAnnulus, resolutionTube]

@[simp] lemma waistCircle_edge (h : 0 < t) (z : ℂ) :
    resolutionTube t ((direction z, 0), (1-(‖z‖ : ℂ))) = waistCircle t z := by
  simp only [resolutionTube, waistCircle]
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_sub_cancel, mul_smul, scale_direction,
     (smoothingProfile_resolutionProfile h).at_zero]
  simp

lemma resolutionCoords_left (h : 0 < t) {y : CylinderModel× ℂ} (u : y.2.re < 1) :
    resolutionCoords t (resolutionTube t y) = y := by
 rcases y with ⟨⟨x, d⟩, z⟩
 let m := smoothingProfile t d*(1-z.re)
 have n : 0 < m := mul_pos ((smoothingProfile_resolutionProfile h).pos _) (sub_pos.mpr u)
 have e : direction (resolutionTube t ((x, d), z)).1 = x := direction_ofPolar (q := (x, m)) n
 have r : ‖(resolutionTube t ((x, d), z)).1‖ = m := norm_ofPolar (q := (x, m)) n.le
 have j : normalAngle (resolutionTube t ((x, d), z)) = complexMk d z.im := by
    simp only [normalAngle]
    rw [e];exact mul_inv_cancel_right₀ (UnitSphere.coe_ne_zero x) _
 unfold resolutionCoords
 rw[e, r, j, complexMk_re, complexMk_im, show m = smoothingProfile t d*(1-z.re) from rfl,
     mul_comm (smoothingProfile t d) (1-z.re),
    mul_inv_cancel_right₀ ((smoothingProfile_resolutionProfile h).pos _).ne', sub_sub_cancel, complexMk_pair]

private lemma smoothAt_resolutionCoords (h : 0 < t) {z : ComplexPlanePair} (n : z.1 ≠ 0) :
    SmoothAt (resolutionCoords t) z := by
 have q := smoothingProfile_resolutionProfile h
 have g : SmoothAt normalAngle z := by
   have e := UnitSphere.coe_ne_zero (direction z.1)
   unfold normalAngle;fun_prop (disch := assumption)
 have r := q.smoothAt
 have m : (smoothingProfile t (normalAngle z).re) ≠ 0 := (q.pos _).ne'
 suffices ∀f : ComplexPlanePair→ℂ, SmoothAt f z→ SmoothAt (fun u => ((direction u.1, (f u).re),
      complexMk (1-‖u.1‖*(smoothingProfile t (f u).re)⁻¹) (f u).im)) z from this _ g
 intro f w
 have v : smoothingProfile t (f z).re ≠ 0 := (q.pos _).ne'
 fun_prop (disch := assumption)

lemma resolutionTube_thickeningAt (h : 0 < t) (x) :
    ThickeningAt (resolutionTube t) (resolvedAnnulus t) x := by
 have v : (SmoothLeftInverseAt (resolutionTube t) (resolutionCoords t) (x, 0)) := by
   constructor
   · have a := (smoothingProfile_resolutionProfile h).smoothAt
     unfold resolutionTube;fun_prop
   · rw [resolutionTube_axis]
     exact smoothAt_resolutionCoords h (smul_ne_zero ((smoothingProfile_resolutionProfile h).pos
           _).ne' (UnitSphere.coe_ne_zero _))
   exact ((Complex.continuous_re.comp continuous_snd).continuousAt.eventually
     (eventually_lt_nhds (by simp)) |>.mono fun y n=>resolutionCoords_left h n)
 exact ⟨v.immersionAt.regular_of_dim
     (by simp [localDim_split, localDim_unitCircle, localDim_low, Complex.finrank_real_complex]),
    Eventually.of_forall fun _ => resolutionTube_axis⟩

lemma resolvedAnnulus_injectiveImmersionOn (h : 0 < t) :
    InjectiveImmersionOn (resolvedAnnulus t) univ := by
 have r : Function.LeftInverse (fun z => (resolutionCoords t z).1) (resolvedAnnulus t) := by
   intro x
   conv => lhs; dsimp; rw[←resolutionTube_axis, resolutionCoords_left h (by simp)]
 exact ⟨fun x _ => (resolutionTube_thickeningAt h x).immersionAt, r.injective.injOn⟩

@[fun_prop] lemma smoothAt_waistCircle (s x) : SmoothAt (waistCircle s) x := by
  unfold waistCircle;fun_prop

lemma waistCircle_injectiveImmersionOn (h : 0 < t) : InjectiveImmersionOn (waistCircle t) univ := by
 have u (x) : SmoothLeftInverseAt (waistCircle t) (fun z => t⁻¹ • z.1) x :=
   ⟨smoothAt_waistCircle .., by fun_prop, Eventually.of_forall fun _ => inv_smul_smul₀ h.ne' _⟩
 exact ⟨fun x _ => (u x).immersionAt, (show LeftInverse (fun z : ComplexPlanePair => t⁻¹ • z.1)
       (waistCircle t) from fun x => (u x).left_apply).injective.injOn⟩

lemma waist_intersection (h : 0 < t) {x z} (e : resolvedAnnulus t x = waistCircle t z) :
    x.2 = 0 ∧ z = x.1.val := by
 rcases x with ⟨u, d⟩
 rw[←resolutionTube_axis] at e
 have m := congrArg Prod.snd e
 have n:d=0:=by exact (smul_eq_zero.mp
     (show d • u.val=0 by simpa [waistCircle,resolutionTube] using m)).resolve_right (UnitSphere.coe_ne_zero u)
 subst d
 exact ⟨rfl,by simpa [resolutionTube,(smoothingProfile_resolutionProfile h).at_zero,waistCircle,h.ne'] using
                      congrArg Prod.fst e.symm⟩

lemma norm_resolvedAnnulus_le (h:0<t)(x):‖resolvedAnnulus t x‖≤ |x.2|+t:=by
 simp only [resolvedAnnulus, Prod.norm_def, norm_smul, Real.norm_eq_abs, UnitSphere.unit, mul_one]
 rw [abs_of_pos ((smoothingProfile_resolutionProfile h).pos _)]
 exact max_le ((smoothingProfile_resolutionProfile h).le_add _) (le_add_of_nonneg_right h.le)

lemma norm_waistCircle_le (h : 0 < t) {z} (u : z ∈ closedUnitDisk) : ‖waistCircle t z‖ ≤ t := by
 simp only [waistCircle, Prod.norm_def, norm_smul, Real.norm_eq_abs, norm_zero]
 rw[abs_of_pos h]
 exact max_le (by nlinarith [mem_closedUnitDisk.mp u]) h.le

lemma smoothingProfile_zero : smoothingProfile 0 = abs := by
  rw [smoothingProfile, dite_eq_right (not_lt.mpr le_rfl)]

lemma resolvedAnnulus_of_cone {z:CylinderModel}(h:0<t)(v:t≤|z.2|):resolvedAnnulus t z=resolvedAnnulus 0 z:=by
  simp [resolvedAnnulus, (smoothingProfile_resolutionProfile h).eq_abs _ v, smoothingProfile_zero]

def diagonalChange(z : ComplexPlanePair) : ComplexPlanePair := ((z.1+z.2)/2, (z.1-z.2)/2)

lemma diagonalChange_regularAt(x : ComplexPlanePair) : RegularAt diagonalChange x := by
   exact (show SmoothLeftInverseAt diagonalChange (fun z => (z.1+z.2, z.1-z.2)) x from
     ⟨by unfold diagonalChange;fun_prop (disch:=norm_num),
       by fun_prop,Eventually.of_forall fun z=>by
         simp only [Function.comp_apply, diagonalChange]
         apply Prod.ext<;> simp only [id_eq] <;>ring⟩).immersionAt.regular_of_dim (by simp)

@[simp] lemma diagonalChange_zero : diagonalChange 0 = 0 := by simp[diagonalChange]

lemma diagonalChange_right{d : ℝ} (u) (h : 0 ≤ d) :
    diagonalChange (resolvedAnnulus 0 (u, d)) = (d•u.val, 0) := by
  simp [resolvedAnnulus, diagonalChange, smoothingProfile_zero, abs_of_nonneg h]

lemma diagonalChange_left{d : ℝ} (u) (h : d ≤ 0) :
    diagonalChange (resolvedAnnulus 0 (u, d)) = (0, -d•u.val) := by
  simp [resolvedAnnulus, diagonalChange, smoothingProfile_zero, abs_of_nonpos h];ring

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Isolating collars in source and target for a simultaneous local resolution. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {C : PuncturedDisk} {f : C.Surface→ComplexPlanePair} {χ : DiskPatch→ChartMap}
  {U : Set ComplexPlanePair} {p q : DiskPatch}

/-- Resolve two sheets inside a prescribed neighborhood. -/
structure PinchedSurface (f : C.Surface→ComplexPlanePair) (χ : DiskPatch→ChartMap)
    (U : Set ComplexPlanePair) :
    Prop where
  immersion : InjectiveImmersionOn f C.slitsᶜ
  regular_at_nodes : ∀p ∈ C.patches, RegularAt (χ p) 0
  inj_nodes : InjOn (fun p => χ p 0) C.patches
  avoids_nodes : ∀p ∈ C.patches, ∀x ∉ C.slits, f x ≠ χ p 0
  mem_nhds : ∀p ∈ C.patches, U∈𝓝 (χ p 0)
  local_model : ∀p ∈ C.patches, ∀ᶠr in 𝓝 (0 : ℝ), ∀u : UnitCircle, r ≠ 0→f (C.cylinderChart p (u, r)) = χ p (resolvedAnnulus 0 (u, r))

def closestRegion (C : PuncturedDisk) (χ : DiskPatch→ChartMap) (p : DiskPatch) :
    Set ComplexPlanePair :=
  {z|∀r∈C.patches,r≠p→dist z (χ p 0)<dist z (χ r 0)}

lemma disjoint_localCharts {z} (i : p ∈ C.patches) (j : q ∈ C.patches)
    (u : z ∈ closestRegion C χ p)(v : z ∈ closestRegion C χ q) : p = q := by
 by_contra n
 exact (u q j (Ne.symm n)).not_gt (v p i n)

lemma PinchedSurface.mem_nhds_zero (a : PinchedSurface f χ U) (i : p ∈ C.patches) :
      closestRegion C χ p ∈ 𝓝 (χ p 0) :=
  (eventually_all_finite C.finite).mpr fun _r j =>
  by
   by_cases n : _r ≠ p
   · have u : dist (χ p 0) (χ p 0) < dist (χ p 0) (χ _r 0) := by
       rw[dist_self];exact dist_pos.mpr (fun e => n (a.inj_nodes j i e.symm))
     exact ((isOpen_lt (continuous_id.dist continuous_const)
           (continuous_id.dist continuous_const)).eventually_mem u).mono
          fun _ x _ => x
   filter_upwards;tauto

abbrev closedStrip (r:ℝ): Set CylinderModel:={t| |t.2|≤r}

abbrev openStrip (r:ℝ): Set CylinderModel:={t| |t.2|<r}

lemma isCompact_closedStrip (r : ℝ) : IsCompact (closedStrip r) := by
   rw [show closedStrip r = univ×ˢIcc (-r) r from Set.ext fun _ => by simp [closedStrip, abs_le]]
   exact isCompact_univ.prod isCompact_Icc

lemma openStrip_open(r) : IsOpen (openStrip r) :=
  isOpen_lt (continuous_abs.comp continuous_snd) continuous_const

structure ResolutionCollars (f : C.Surface→ComplexPlanePair) (χ : DiskPatch→ChartMap)
    (U : Set ComplexPlanePair) (r : ℝ) :
    Prop where
  small : r < 1/4
  charts : ∀p ∈ C.patches, InjectiveRegularOn (χ p) (closedBall 0 (r+r))
  local_model : ∀p ∈ C.patches, ∀x ∈ closedStrip r, cylinderParam x ∈ OpenPuncturedTorus ∧ (x.2 ≠ 0→f (C.cylinderChart p x) = χ p (resolvedAnnulus 0 x))
  mapsTo : ∀p ∈ C.patches, MapsTo (χ p) (closedBall 0 (r+r)) (closestRegion C χ p∩U)

variable {r t : ℝ}

lemma PinchedSurface.exists_radius (m : PinchedSurface f χ U) :
   ∃r > 0, ResolutionCollars f χ U r := by
 obtain ⟨d, y, w⟩ := nhds_basis_closedBall.eventually_iff.mp (cylinderParam_mem.and
      ((eventually_all_finite C.finite).mpr m.local_model))
 have a : ∀ᶠ r in 𝓝 (0 : ℝ), ResolutionCollars f χ U r := by
    have b : ∀ᶠr in 𝓝 (0 : ℝ), ∀p ∈ C.patches,
      InjectiveRegularOn (χ p) (closedBall 0 (r+r)) ∧ MapsTo (χ p) (closedBall 0 (r+r))
       (closestRegion C χ p∩U) := (eventually_all_finite C.finite).mpr fun p i => by
         have j := m.regular_at_nodes _ i
         obtain ⟨V, o, s, g⟩ := (show InjectiveRegularOn (χ p) {0} from
          ⟨by simpa using j,injOn_singleton ..⟩).exists_open_extension isCompact_singleton
         obtain ⟨e, n, c⟩ := nhds_basis_closedBall.mem_iff.mp
              (inter_mem (o.mem_nhds (s (mem_singleton 0)))
                (j.smoothAt.cont (inter_mem (m.mem_nhds_zero i) (m.mem_nhds _ i))))
         filter_upwards [eventually_lt_nhds (_root_.half_pos n)] with r hr
         have k :=
           closedBall_subset_closedBall (x := (0 : ComplexPlanePair)) (show r+r ≤ e by linarith)
         exact ⟨g.mono (fun _ u => (c (k u)).1), fun _ u => (c (k u)).2⟩

    filter_upwards [b, eventually_lt_nhds y, eventually_lt_nhds
        (by norm_num: (0:ℝ)<1/4)] with r t e c
    refine ⟨c, fun _ i => (t _ i).1, ?_, fun _ i => (t _ i).2⟩
    rintro p i ⟨u,a⟩ (v : |a| ≤r)
    have k := w (mem_closedBall_zero_iff.mpr (by simpa using v.trans e.le : ‖a‖ ≤ d))
    exact ⟨(k.1 u).1, k.2 p i u⟩
 obtain ⟨r, t, e⟩ := ((show ∀ᶠr in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds a)).exists
 exact ⟨r, t, e⟩

namespace ResolutionCollars
variable (s : ResolutionCollars f χ U r)
include s

lemma coords_injective (i : p ∈ C.patches) (j : q ∈ C.patches) {x y}
    (a : x ∈ closedStrip r)(b : y ∈ closedStrip r)
    (e : C.cylinderChart p x = C.cylinderChart q y) : p = q ∧ x = y :=
  have g := C.torusChart_eq i j (s.local_model _ i x a).1 (s.local_model _ j y b).1 e
  have n := s.small
  have d := congrArg Prod.fst g.2
  have e := congrArg Prod.snd g.2
  ⟨g.1, Prod.ext d ((circleParam_eq_of_close
     (show |x.2-y.2|<1 from abs_lt.mpr (by
       rcases abs_le.mp (show |x.2|≤r from a) with ⟨_,_⟩;rcases abs_le.mp (show |y.2|≤r from b) with ⟨_,_⟩
       constructor<;>linarith))).mp e)⟩

lemma regularOn_collar (i : p ∈ C.patches) :
    InjectiveRegularOn (C.cylinderChart p) (closedStrip r) :=
 ⟨fun x a => (cylinderParam_regularAt _).compWith ((C.regular_torusChart i).regularAt _
       (s.local_model _ i x a).1),
   fun _ a _ b e => (s.coords_injective i i a b e).2⟩

lemma mapsTo_collar(i : p ∈ C.patches) : MapsTo (C.cylinderChart p) (closedStrip r) C.interior :=
 fun _ u => C.torusChart_in i (s.local_model _ i _ u).1

end ResolutionCollars

def PuncturedDisk.outsideCollars (C : PuncturedDisk) (r : ℝ) : Set C.Surface :=
  (⋃p ∈ C.patches, C.cylinderChart p '' openStrip r)ᶜ

lemma ResolutionCollars.isCompact_compl(s : ResolutionCollars f χ U r) :
    IsCompact (C.outsideCollars r) :=
  (isOpen_biUnion fun _ i => ((s.regularOn_collar i).mono
     (show openStrip r ⊆ closedStrip r from fun x (u : |x.2| < r)=>u.le)).image
       (openStrip_open r)).isClosed_compl.isCompact

lemma PuncturedDisk.outsideCollars_off(C : PuncturedDisk) (h : 0 < r) :
    C.outsideCollars r ⊆ C.slitsᶜ := by
 rw[C.slits_range]
 apply compl_subset_compl.mpr
 exact iUnion₂_mono fun _ _ => by
   rintro _ ⟨x, rfl⟩
   exact ⟨_, show (x, (0 : ℝ)) ∈
       openStrip r from by simpa [openStrip] using h, cylinderChart_zero ..⟩

structure IsolatedResolution (f : C.Surface→ComplexPlanePair) (χ : DiskPatch→ChartMap)
    (U : Set ComplexPlanePair) (r t : ℝ)
    : Prop extends ResolutionCollars f χ U r where
 pos : 0 < t
 lt_radius : t < r
 avoids : ∀p ∈ C.patches, ∀x ∈ C.outsideCollars r, ∀z, ‖z‖ ≤ t+t→f x ≠ χ p z
 immersion : InjectiveImmersionOn f C.slitsᶜ

lemma PinchedSurface.isolatedResolution (m : PinchedSurface f χ U) :
    ∃r t, IsolatedResolution f χ U r t := by
 obtain ⟨r, u, b⟩ := m.exists_radius
 have k :=
   (b.isCompact_compl.image_of_continuousOn (m.immersion.mono (C.outsideCollars_off u)).cont)
 have a : ∀ᶠt in 𝓝 (0 : ℝ), ∀p ∈ C.patches, ∀x ∈ C.outsideCollars r, ∀z, ‖z‖ ≤ t+t → f x ≠ χ p z :=
   (eventually_all_finite C.finite).mpr fun p i => by
     have n : χ p 0 ∉ f '' C.outsideCollars r :=
       fun ⟨x, v, e⟩ => m.avoids_nodes p i x (C.outsideCollars_off u v) e
     obtain ⟨e, h, w⟩ := nhds_basis_closedBall.mem_iff.mp ((m.regular_at_nodes _ i).smoothAt.cont
        (k.isClosed.isOpen_compl.mem_nhds n))
     exact (eventually_lt_nhds (_root_.half_pos h)).mono fun t d _x v z g y =>
        w (mem_closedBall_zero_iff.mpr (g.trans
          (by linarith))) (y ▸ mem_image_of_mem _ v)
 obtain ⟨t, d, v, w⟩ := ((show ∀ᶠt in 𝓝[>] 0, (0 : ℝ) < t from self_mem_nhdsWithin).and
     (nhdsWithin_le_nhds ((eventually_lt_nhds u).and a))).exists
 exact ⟨_, t, b, d, v, w, m.immersion⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace IsolatedResolution
variable {C : PuncturedDisk} {f : C.Surface→ComplexPlanePair} {χ : DiskPatch→ChartMap}
  {U : Set ComplexPlanePair} {p q : DiskPatch} {r t : ℝ}
variable (a : IsolatedResolution f χ U r t)

def collars (C : PuncturedDisk) (t : ℝ) : Set C.Surface :=
  ⋃p ∈ C.patches, C.cylinderChart p '' closedStrip t

open Classical in
def resolvedMap (_a : IsolatedResolution f χ U r t) (x : C.Surface) : ComplexPlanePair :=
 if h : ∃y : DiskPatch× CylinderModel, y.1 ∈ C.patches ∧ y.2 ∈ closedStrip t ∧
   C.cylinderChart y.1 y.2 = x then χ h.choose.1 (resolvedAnnulus t h.choose.2) else f x

def capMap (_a : IsolatedResolution f χ U r t) (p : DiskPatch) : ℂ→ComplexPlanePair :=
  χ p ∘ waistCircle t

include a

lemma radius_pos : 0 < r := a.pos.trans a.lt_radius

lemma subset_openStrip:closedStrip t⊆openStrip r:=fun x (h: |x.2|≤t)=>h.trans_lt a.lt_radius

lemma subset_closedStrip:closedStrip t⊆ closedStrip r:=fun x (h: |x.2|≤t)=>h.trans a.lt_radius.le

lemma isCompact_collars : IsCompact (collars C t) :=
 C.finite.isCompact_biUnion fun _p i => (isCompact_closedStrip t).image_of_continuousOn
   ((a.regularOn_collar i).cont.mono a.subset_closedStrip)

lemma no_collars : C.outsideCollars r ⊆ (collars C t)ᶜ := compl_subset_compl.mpr
 (iUnion₂_mono fun _ _ => image_mono a.subset_openStrip)

variable {x : C.Surface} {b : CylinderModel} {z : ℂ}

lemma off_collars (u : x ∉ collars C t) : a.resolvedMap=ᶠ[𝓝 x]f :=
 (a.isCompact_collars.isClosed.isOpen_compl.eventually_mem u).mono fun _ y => dite_eq_right
   (fun ⟨_, i, j, e⟩ => y (mem_iUnion₂.mpr ⟨_, i, _, j, e⟩))

lemma avoids_slits (u : x ∉ collars C t) : x ∉ C.slits :=
 C.outsideCollars_off a.pos (compl_subset_compl.mpr
    (show (⋃p ∈ C.patches, C.cylinderChart p '' openStrip t) ⊆ collars C t from
      iUnion₂_mono fun _ _=> image_mono (fun x (v: |x.2|<t)=>v.le)) u)

lemma local_eq (i : p ∈ C.patches) (h : b ∈ closedStrip r) :
    a.resolvedMap (C.cylinderChart p b) = χ p (resolvedAnnulus t b) := by
 unfold resolvedMap
 split
 next m =>
    obtain ⟨k, l, e⟩ := m.choose_spec
    obtain ⟨r, s⟩ := a.coords_injective k i (a.subset_closedStrip l) h e
    rw [r, s]
 next n =>
    have v:t < |b.2|:=lt_of_not_ge fun w=>n ⟨(p,b),i,w,rfl⟩
    rw[(a.local_model _ i _ h).2 (abs_pos.mp (a.pos.trans v)), resolvedAnnulus_of_cone a.pos v.le]

omit a in lemma openStrip_sub : openStrip r ⊆ closedStrip r:= fun x (v:|x.2|<r)=>v.le
lemma eventuallyEq_localModel(i : p ∈ C.patches) (u : b ∈ openStrip r) :
   a.resolvedMap ∘ C.cylinderChart p=ᶠ[𝓝 b] χ p∘resolvedAnnulus t :=
 ((openStrip_open _).eventually_mem u).mono fun _ y => a.local_eq i (openStrip_sub y)

lemma annulus_mem (h : b ∈ closedStrip r) : resolvedAnnulus t b ∈ closedBall 0 (r+r) :=
 mem_closedBall_zero_iff.mpr ((norm_resolvedAnnulus_le a.pos _).trans (add_le_add h a.lt_radius.le))

lemma waist_mem(h : z ∈ closedUnitDisk) : waistCircle t z ∈ closedBall 0 (r+r) :=
 mem_closedBall_zero_iff.mpr
    ((norm_waistCircle_le a.pos h).trans (by linarith [a.pos, a.lt_radius]))

lemma immersionAt(x : C.Surface) : ImmersionAt a.resolvedMap x := by
 by_cases u : x ∈ collars C t
 · obtain ⟨p, i, b, d, rfl⟩ := mem_iUnion₂.mp u
   have h : ImmersionAt (a.resolvedMap ∘ C.cylinderChart p) b :=
    (((resolvedAnnulus_injectiveImmersionOn a.pos).immersionAt b trivial).compWith
       ((a.charts _ i).regularAt _ (a.annulus_mem (a.subset_closedStrip d))).toImmersionAt).congr
           (a.eventuallyEq_localModel i (a.subset_openStrip d))
   obtain ⟨g, j⟩ := ((a.regularOn_collar i).regularAt _ (a.subset_closedStrip d)).smoothInverseAt
   exact (j.flip.immersionAt.compWith (j.left_apply.symm ▸ h : ImmersionAt (a.resolvedMap ∘ C.cylinderChart p) _)).congr
        (j.right.mono fun _ e => congrArg a.resolvedMap e.symm)
 exact (a.immersion.immersionAt x (a.avoids_slits u)).congr (a.off_collars u)

lemma exists_coords (i : p ∈ C.patches) {w} (m : ‖w‖ ≤ t+t) (e : a.resolvedMap x = χ p w) :
    ∃b, x = C.cylinderChart p b ∧ resolvedAnnulus t b = w := by
 have v : x ∉ C.outsideCollars r :=
   fun h => a.avoids _ i _ h _ m ((a.off_collars (a.no_collars h)).eq_of_nhds.symm.trans e)
 obtain ⟨q, j, b, h, rfl⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp v)
 have n := a.annulus_mem (openStrip_sub h)
 have u := mem_closedBall_zero_iff.mpr (m.trans (add_le_add a.lt_radius.le a.lt_radius.le))
 rw[a.local_eq j (openStrip_sub h)] at e
 cases disjoint_localCharts j i (a.mapsTo _ j n).1 (e.symm ▸ (a.mapsTo _ i u).1)
 exact ⟨_, rfl, (a.charts _ j).inj n u e⟩

lemma injective {y : C.Surface} (v : y ∈ collars C t) (e : a.resolvedMap x = a.resolvedMap y) :
    x = y := by
 obtain ⟨p, i, b, d, rfl⟩ := mem_iUnion₂.mp v
 obtain ⟨_, rfl, s⟩ := a.exists_coords i ((norm_resolvedAnnulus_le a.pos b).trans
     (add_le_add d le_rfl)) (e.trans (a.local_eq i (a.subset_closedStrip d)))
 cases (resolvedAnnulus_injectiveImmersionOn a.pos).inj trivial trivial s
 rfl

lemma injectiveImmersionOn : InjectiveImmersionOn a.resolvedMap univ := by
 refine ⟨fun x _ => a.immersionAt x, ?_⟩
 intro x _ y _ e
 by_cases v : x ∈ collars C t
 · exact (a.injective v e.symm).symm
 by_cases u : y ∈ collars C t
 · exact a.injective u e
 rw[(a.off_collars v).eq_of_nhds, (a.off_collars u).eq_of_nhds] at e
 exact a.immersion.inj (a.avoids_slits v) (a.avoids_slits u) e

lemma boundary_intersection(i : p ∈ C.patches) (h : z ∈ closedUnitDisk)
    (e : a.resolvedMap x = a.capMap p z) :
  ∃u:UnitCircle,x=C.axisLoop p .first u ∧ z=u.val:=by
 obtain ⟨⟨u, s⟩, rfl, g⟩ :=
   a.exists_coords i ((norm_waistCircle_le a.pos h).trans (le_add_of_nonneg_right a.pos.le)) e
 obtain ⟨w, d⟩ := waist_intersection a.pos g
 change s = 0 at w
 subst s
 exact ⟨_, C.cylinderChart_zero p u, d⟩

lemma cap(i : p ∈ C.patches) : InjectiveImmersionOn (a.capMap p) closedUnitDisk :=
   ((waistCircle_injectiveImmersionOn a.pos).mono (subset_univ _)).compWith
     ((a.charts _ i).toInjectiveImmersionOn)
     (fun _ => a.waist_mem)

lemma cap_mapsTo(i : p ∈ C.patches) : MapsTo (a.capMap p) closedUnitDisk (closestRegion C χ p∩U) :=
 fun _ u => a.mapsTo _ i (a.waist_mem u)

lemma disjoint_caps : C.patches.PairwiseDisjoint (fun p => a.capMap p '' closedUnitDisk) :=
 fun _ i _ j w => disjoint_left.mpr fun _ ⟨_, h, e⟩ ⟨_, k, g⟩ =>
   w (disjoint_localCharts i j (e ▸ (a.cap_mapsTo i h).1) (g ▸ (a.cap_mapsTo j k).1))

lemma thickeningAt (i : p ∈ C.patches) :
    ∃j:C.Surface× ℂ→ComplexPlanePair,(∀u,ThickeningAt j a.resolvedMap (C.axisLoop p .first u)) ∧
      ∀z:ℂ,j (C.axisLoop p .first (direction z), ↑(1-‖z‖))=a.capMap p z:=by
 obtain ⟨g, h⟩ :=
   (a.regularOn_collar i).toInjectiveImmersionOn.smoothLeftInverseAt (isCompact_closedStrip _)
 let u(v:UnitCircle): (v,(0:ℝ))∈openStrip r:=by simpa [openStrip] using a.radius_pos
 have e(v) : SmoothInverseAt (C.cylinderChart p) g (v, 0) :=
   (h _ (openStrip_sub (u v))).partner (C.cylinderChart_app p i v).dim_eq
 refine ⟨(χ p ∘ resolutionTube t)∘ Prod.map g id, fun v => ?_, ?_⟩
 · rw [←C.cylinderChart_zero]
   have x := ((resolutionTube_thickeningAt a.pos (v, 0)).compWith
      ((a.charts _ i).regularAt _ (a.annulus_mem (openStrip_sub (u v))))).first (a.eventuallyEq_localModel i (u v)).symm
   have w:Prod.map g id (C.cylinderChart p (v,0),0)= ((v,0),(0:ℂ)):=by simp only [Prod.map_apply,(e v).left_apply,id]
   refine ⟨(RegularAt.prodMap (e v).flip.regularAt (RegularAt.id _)).compWith
       (w.symm ▸ x.regularAt), ?_⟩
   have s : Tendsto g (𝓝 (C.cylinderChart p (v, 0))) (𝓝 (v, 0)) :=
        by simpa only [(e v).left_apply] using (e v).flip.smoothAt.cont.tendsto
   filter_upwards [s.eventually x.restrict_zero, (e v).right] with y h d
   exact h.trans (congrArg a.resolvedMap d)

 intro z
 simp only [comp_apply, Prod.map_apply, id_eq, ←C.cylinderChart_zero, (e (direction z)).left_apply, Complex.ofReal_sub, Complex.ofReal_one, waistCircle_edge a.pos];rfl

end IsolatedResolution

variable {C : PuncturedDisk}

structure ResolvedSheets (f : C.Surface→ComplexPlanePair) (U : Set ComplexPlanePair)
    (g : C.Surface→ComplexPlanePair)
    (d : DiskPatch→ℂ→ComplexPlanePair) : Prop where
 injective_immersion : InjectiveImmersionOn g univ
 caps : ∀p ∈ C.patches, InjectiveImmersionOn (d p) closedUnitDisk
 disjoint : C.patches.PairwiseDisjoint (fun p => d p '' closedUnitDisk)
 meets : ∀p∈C.patches,∀x,∀z∈closedUnitDisk,g x=d p z → ∃u:UnitCircle,x=C.axisLoop p .first u ∧ z=u.val
 thickening : ∀p∈C.patches, ∃j:C.Surface× ℂ→ComplexPlanePair,(∀u,ThickeningAt j g (C.axisLoop p .first u)) ∧
      ∀z:ℂ,j (C.axisLoop p .first (direction z), ↑(1-‖z‖))=d p z
 exterior_eq : ∀x ∉ C.interior, g=ᶠ[𝓝 x]f
 interior : ∀x ∈ C.interior, (g x ∈ U) ∨ (x ∉ C.slits ∧ g x = f x)
 caps_subset : ∀p ∈ C.patches, MapsTo (d p) closedUnitDisk U

variable {f : C.Surface→ComplexPlanePair} {χ : DiskPatch→ChartMap} {U : Set ComplexPlanePair}

lemma PinchedSurface.exists_resolvedSurface (m : PinchedSurface f χ U) :
    ∃g d, ResolvedSheets f U g d := by
 obtain ⟨_, t, a⟩ := m.isolatedResolution
 refine ⟨a.resolvedMap, a.capMap, a.injectiveImmersionOn, fun _ => a.cap, a.disjoint_caps,
     fun _ i _ _ => a.boundary_intersection i,
    fun _ => a.thickeningAt, fun x e => a.off_collars (fun h => e ?_), ?_,
    fun _ i _ v => (a.cap_mapsTo i v).2⟩
 · obtain ⟨p, i, z, k, rfl⟩ := mem_iUnion₂.mp h
   exact a.mapsTo_collar i (a.subset_closedStrip k)
 intro x _
 by_cases e : x ∈ IsolatedResolution.collars C t
 · obtain ⟨p, i, z, k, rfl⟩ := mem_iUnion₂.mp e
   rw[a.local_eq i (a.subset_closedStrip k)]; exact Or.inl (a.mapsTo _ i (a.annulus_mem (a.subset_closedStrip k))).2
 exact Or.inr ⟨a.avoids_slits e, (a.off_collars e).eq_of_nhds⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
