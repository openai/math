import OAI.Geometry.DiskEmbedding.CircleHomeomorphisms

/-!
Narrow a finite family of disjoint solid tori. A framed meridian thickens to a shrinkable plug
for the narrower torus.
-/

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open DifferentialTopology OAI.Topology.InvarianceOfDomain Replication TowerReduction HandleStages

lemma open_circleParam : IsOpenMap circleParam := by
 have t : IsOpenMap squareParam := squareCircleHomeo.symm.isOpenMap.comp
     (turnHomeo.isOpenMap.comp QuotientAddGroup.isOpenMap_coe)
 convert! squareCircleHomeo.isOpenMap.comp t using 1
 ext s : 1; unfold comp; rw[param_eq_inverse]
 exact (squareCircleHomeo.apply_symm_apply _).symm

lemma circle_manifoldPoint (x : DifferentialTopology.UnitCircle) : ManifoldPoint 1 x := by
 obtain ⟨s, rfl⟩ := circleParam_surj x
 let k : ℝ≃ₜIoo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
 let g(r : ℝ) : ℝ := s+(1/4)*(k r).val
 have e : IsOpenEmbedding g := (Homeomorph.addLeft s).isOpenEmbedding.comp
     ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
       (Units.mk0 (1/4:ℝ) (by norm_num))).toHomeomorph.isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp k.isOpenEmbedding))
 have a : IsOpenEmbedding (circleParam ∘ g) := by
   refine .of_continuous_injective_isOpenMap (continuous_circleParam.comp e.continuous) ?_
      (open_circleParam.comp e.isOpenMap)
   intro u v j
   apply e.injective
   exact (circleParam_eq_of_close (show |g u-g v|<1 by
     unfold g; rw[abs_lt]; constructor<;>linarith[(k u).prop.1, (k u).prop.2, (k v).prop.1, (k v).prop.2])).mp j

 have h := ManifoldPoint.of_model (n := 1) (by simp) a (k.symm ⟨0, by norm_num⟩)
 simpa [g] using h

lemma squareCircle_manifoldPoint (x : Topology.Cell.SquareCircle) : ManifoldPoint 1 x :=
 squareCircleHomeo.symm_apply_apply x ▸ (circle_manifoldPoint (squareCircleHomeo x)).transport _
   squareCircleHomeo.symm.isOpenEmbedding

theorem torusChart_manifoldPoint (x : TorusChart) : ManifoldPoint 3 x :=
  ManifoldPoint.prod (m := 2) (ManifoldPoint.of_finrank (by simp) _)
    (squareCircle_manifoldPoint _)

theorem collarChart_manifoldPoint (x : CollarChart) : ManifoldPoint 4 x :=
  ManifoldPoint.prod (n := 1) (torusChart_manifoldPoint _)
    (ManifoldPoint.of_finrank (by simp) _)

end

end OAI.Geometry.DiskEmbedding

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication OAI.Topology.InvarianceOfDomain

structure TorusFamily (ι : Type) where
  e : ι→TorusChart→TorusChart
  mapsTo (i) : MapsTo (e i) solidTorus (interior solidTorus)
  inj (i) : InjOn (e i) solidTorus
  cont (i) : ContinuousOn (e i) solidTorus
  disjoint : Pairwise (Disjoint on fun i => e i '' solidTorus)

def solidImage (f : TorusChart→TorusChart) := f '' solidTorus

def openSolidImage (f : TorusChart→TorusChart) := f '' interior solidTorus

variable {ι : Type} [Finite ι]
namespace TorusFamily
variable (p : TorusFamily ι) (i : ι)

omit [Finite ι] in
lemma interior_solidImage : interior (solidImage (p.e i)) = openSolidImage (p.e i) :=
    ManifoldPoint.interior_image torusChart_manifoldPoint torusChart_manifoldPoint
      compact_solidTorus (p.cont i) (p.inj i)

def complement := solidTorus \ ⋃i, openSolidImage (p.e i)

omit [Finite ι] in
lemma compact_complement : IsCompact p.complement :=
  compact_solidTorus.inter_right (isOpen_iUnion fun i =>
   (p.interior_solidImage i) ▸ isOpen_interior).isClosed_compl

omit [Finite ι] in
lemma boundary_subset_complement : boundaryTorus ⊆ p.complement := by
 rw [←diff_interior]
 intro x h
 refine ⟨h.1, ?_⟩
 intro k
 obtain ⟨j, _, u, rfl⟩ := mem_iUnion.mp k
 exact h.2 (p.mapsTo _ (interior_subset u))

omit [Finite ι] in
lemma index_unique {x : TorusChart} (u : x ∈ solidTorus) {j} (v : p.e i x ∈ solidImage (p.e j)) :
    i = j :=
 Classical.byContradiction fun n => disjoint_left.mp (p.disjoint n) (mem_image_of_mem _ u) v

omit [Finite ι] in
lemma index_point_unique {x y : TorusChart} (u : x ∈ solidTorus) (v : y ∈ solidTorus) {j}
    (h : p.e i x = p.e j y) :
    i = j ∧ x = y := by
 obtain rfl := p.index_unique (j := j) i u ⟨y, v, h.symm⟩
 exact ⟨rfl, p.inj i u v h⟩

omit [Finite ι] in
lemma mem_complement_iff {x : TorusChart} (u : x ∈ solidTorus) :
    p.e i x ∈ p.complement ↔ x ∈ boundaryTorus := by
 rw [← diff_interior]
 constructor
 · intro h
   exact ⟨u, fun t => h.2 (mem_iUnion.mpr ⟨i, _, t, rfl⟩)⟩
 intro h; refine ⟨interior_subset (p.mapsTo _ u), fun j => ?_⟩
 obtain ⟨_, _, v, e⟩ := mem_iUnion.mp j
 obtain ⟨-, rfl⟩ := p.index_point_unique i u (interior_subset v) e.symm
 exact h.2 v

omit [Finite ι] in
lemma maps_boundary : MapsTo (p.e i) boundaryTorus p.complement :=
  fun _ b => (p.mem_complement_iff i (boundaryTorus_subset b)).mpr b

end TorusFamily

/-- A radial compression that halves distances to the origin on the unit ball. -/
def compressPlane (x : Topology.Cell.Plane) : OAI.Topology.Cell.Plane := (max 2 (1+‖x‖))⁻¹•x

@[fun_prop] lemma continuous_compressPlane : Continuous compressPlane := by
  unfold compressPlane;fun_prop (disch := intros; positivity)

lemma norm_compressPlane_lt_one (x) : ‖compressPlane x‖ < 1 := by
 rw [compressPlane, norm_smul_of_nonneg (by positivity)]
 rw [← div_eq_inv_mul]
 exact (div_lt_one (by positivity)).mpr (lt_max_of_lt_right (by linarith))

lemma compressPlane_eq_half {x} (h : ‖x‖ ≤ 1) : compressPlane x = (1/2 : ℝ)•x := by
 rw [compressPlane, max_eq_left (by linarith), one_div]

lemma compressPlane_injective : Injective compressPlane := by
 intro x y u
 have e := congrArg Norm.norm u
 rw [compressPlane, compressPlane, norm_smul_of_nonneg (by positivity),
     norm_smul_of_nonneg (by positivity),
   ←div_eq_inv_mul, ←div_eq_inv_mul,
   div_eq_div_iff (by positivity) (by positivity)] at e
 have h : ‖x‖ = ‖y‖ := by
   rcases le_total 2 (1+‖x‖) with h|h
   · rw[max_eq_right h] at e
     rcases le_total 2 (1+‖y‖) with k|k
     · rw[max_eq_right k] at e; linarith
     rw[max_eq_left k] at e
     nlinarith
   cases le_total 2 (1+‖y‖) <;>simp_all; nlinarith
 rw [compressPlane, compressPlane, h] at u
 exact smul_right_injective _ (by positivity : (max 2 (1+‖y‖))⁻¹ ≠ 0) u

namespace TorusFamily

def compress : TorusChart→ TorusChart := Prod.map compressPlane id

lemma compress_mem_solid (x) : compress x ∈ solidTorus :=
  (mem_solidTorus _).mpr (norm_compressPlane_lt_one _).le

variable (p : TorusFamily ι)

def narrowEmbedding (i : ι) : TorusEmbedding where
  e := p.e i ∘ compress
  embeds := by
    have c : Continuous (p.e i ∘ compress) := (p.cont _).comp_continuous
        (by unfold compress; fun_prop) compress_mem_solid
    have j : Injective (p.e i ∘ compress) := fun _ _ h =>
        (compressPlane_injective.prodMap injective_id) (p.inj i (compress_mem_solid _) (compress_mem_solid _) h)
    exact .of_continuous_injective_isOpenMap c j
       (fun A => ManifoldPoint.isOpen_image torusChart_manifoldPoint torusChart_manifoldPoint c.continuousOn j.injOn (subset_univ A))

def narrow : DisjointTori ι where
  embedding := p.narrowEmbedding
  inside _ := by rintro _ ⟨x,b,rfl⟩;exact p.mapsTo _ (compress_mem_solid x)
  disjoint i j k := by
    intro p' a b
    exact p.disjoint k
       (a.trans (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, compress_mem_solid x, rfl⟩))
       (b.trans (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, compress_mem_solid x, rfl⟩))

omit [Finite ι] in
lemma narrow_apply (i : ι) (x : TorusChart) (h : x ∈ solidTorus) :
   (p.narrow.embedding i).e x = p.e i ((1/2 : ℝ)•x.1, x.2) :=
  congrArg (p.e i) (Prod.ext (compressPlane_eq_half ((mem_solidTorus x).mp h)) rfl)

def inner : Set TorusChart := closedBall 0 (1/2) ×ˢ univ

def collar : Set TorusChart := {x|‖x.1‖ ∈ Icc (1/2) 1}

@[simp] lemma mem_inner (x) : x ∈ inner ↔ ‖x.1‖ ≤ 1/2 := by simp [inner]

@[simp] lemma mem_collar (x) : x ∈ collar ↔ 1/2 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1 := by simp [collar]

lemma interior_inner : interior inner = ball 0 (1/2) ×ˢ univ := by
 rw[inner, interior_prod_eq, interior_closedBall _ (by norm_num), interior_univ]

@[simp] lemma mem_interior_inner (x) : x ∈ interior inner ↔ ‖x.1‖ < 1/2 := by simp[interior_inner]

lemma inner_sub : inner ⊆ solidTorus :=
  fun _ i => (mem_solidTorus _).mpr (le_trans ((mem_inner _).mp i) (by norm_num))

lemma collar_sub : collar ⊆ solidTorus := fun _ i => (mem_solidTorus _).mpr ((mem_collar _).mp i).2

lemma inner_compact : IsCompact inner := (isCompact_closedBall ..).prod isCompact_univ

omit [Finite ι] in
lemma image_narrow (i : ι) : (p.narrow.embedding i).solid = p.e i '' inner := by
 apply Subset.antisymm
 · rintro _ ⟨x, h, rfl⟩
   rw[p.narrow_apply _ _ h]
   exact ⟨_, (mem_inner _).mpr (by dsimp; rw[norm_smul_of_nonneg (by norm_num)];linarith [(mem_solidTorus _).mp h]), rfl⟩
 rintro _ ⟨x, h, rfl⟩
 let y : TorusChart := ((2 : ℝ)•x.1, x.2)
 have u : y ∈ solidTorus := (mem_solidTorus y).mpr (by dsimp only[y]; rw[norm_smul_of_nonneg (by norm_num)];linarith [(mem_inner x).mp h])
 exact ⟨y, u, (p.narrow_apply _ _ u).trans (congrArg (p.e i) (Prod.ext (by dsimp only [y]; match_scalars;norm_num) rfl))⟩

omit [Finite ι] in
lemma interior_narrow (i : ι) :
    interior (p.narrow.embedding i).solid = p.e i '' interior inner := by
 rw[p.image_narrow];exact ManifoldPoint.interior_image torusChart_manifoldPoint torusChart_manifoldPoint inner_compact
   ((p.cont i).mono inner_sub) ((p.inj i).mono inner_sub)

omit [Finite ι] in
lemma complement_subset_narrow : p.complement ⊆ p.narrow.complement :=
 sdiff_subset_sdiff_right (iUnion_mono fun i => by rw[p.interior_narrow]; exact image_mono (interior_mono inner_sub))

omit [Finite ι] in
lemma mem_narrow_complement {x : TorusChart} (i : ι) (h : x ∈ solidTorus) :
  p.e i x ∈ p.narrow.complement ↔ x ∈ collar := by
  rw [mem_collar, and_iff_left ((mem_solidTorus x).mp h)]

  unfold DisjointTori.complement
  simp_rw [interior_narrow]
  constructor
  · intro u; exact le_of_not_gt fun g => u.2 (mem_iUnion.mpr ⟨i, x, (mem_interior_inner x).mpr g, rfl⟩)
  intro u;refine ⟨interior_subset (p.mapsTo _ h), fun k => ?_⟩
  obtain ⟨_, y, v, r⟩ := mem_iUnion.mp k
  obtain ⟨-, rfl⟩ := p.index_point_unique i h (inner_sub (interior_subset v)) r.symm
  exact not_lt_of_ge u ((mem_interior_inner _).mp v)

omit [Finite ι] in
theorem complement_narrow : p.narrow.complement = p.complement ∪ ⋃i, p.e i '' collar := by
 apply Subset.antisymm
 · intro x h
   by_cases k : x ∈ ⋃i, openSolidImage (p.e i)
   · obtain ⟨i, y, u, rfl⟩ := mem_iUnion.mp k
     exact Or.inr (mem_iUnion.mpr ⟨i, y, (p.mem_narrow_complement _ (interior_subset u)).mp h, rfl⟩)
   exact Or.inl ⟨h.1, k⟩
 exact union_subset p.complement_subset_narrow
    (iUnion_subset fun i => by rintro _ ⟨x, d, rfl⟩; exact (p.mem_narrow_complement _ (collar_sub d)).mpr d)

end TorusFamily

end

end OAI.Geometry.DiskEmbedding

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication OAI.Topology.Shrinking TowerReduction

def leftCollarPoint (r s : ℝ) : OAI.Topology.Cell.Plane := (4*r-3, s)

structure FramedMeridian (e : TorusChart→TorusChart) where
  tube : Topology.Cell.Space3 → TorusChart
  cont : ContinuousOn tube (Topology.Cell.unitBox Topology.Cell.Space3)
  inj : InjOn tube (Topology.Cell.unitBox Topology.Cell.Space3)
  mapsTo : MapsTo tube (Topology.Cell.unitBox Topology.Cell.Space3) (interior solidTorus)
  collar_eq {r s} : r∈Icc (1/2:ℝ) 1 → |s|≤1 → ∀ y:Topology.Cell.SquareCircle, tube (r•circleVec y,s)=e (leftCollarPoint r s,y)

namespace FramedMeridian
variable {e : TorusChart→TorusChart} (h : FramedMeridian e)

include h in
theorem postcomp {f g : TorusChart→TorusChart}
   (w : ContinuousOn f (interior solidTorus))
   (p : MapsTo f (interior solidTorus) (interior solidTorus))
   (i : InjOn f (interior solidTorus))
   (k : EqOn g (f ∘ e) solidTorus) : Nonempty (FramedMeridian g) :=
  ⟨f ∘ h.tube, w.comp h.cont h.mapsTo, i.comp h.inj h.mapsTo, p.comp h.mapsTo,
   by
    intro r s j l y
    have a : (leftCollarPoint r s, y) ∈ solidTorus := (mem_solidTorus _).mpr (max_le
       (by dsimp only [leftCollarPoint]; rw [Real.norm_eq_abs,abs_le];constructor<;>linarith [j.1,j.2]) l)
    rw[comp_apply, h.collar_eq j l y, k a];rfl⟩

private def coreDisk : Set ProductPlane := {x | ‖x.1‖ ≤ 5/8 ∧ x.2=0}

private def thickAnnulus : Set ProductPlane := {x| ‖x.1‖∈Icc (5/8) (7/8) ∧ ‖x.2‖≤1/2}

private def cappedAnnulus : Set (Topology.Cell.Ball ProductPlane):= {x|x.val∈coreDisk∪thickAnnulus}

private lemma subset_openBall : coreDisk∪thickAnnulus⊆ball 0 1:= fun _ u=> mem_ball_zero_iff.mpr <|
   match u with
   | Or.inl l => max_lt (lt_of_le_of_lt l.1 (by norm_num)) (by rw [l.2];simp)
   | Or.inr l => max_lt (lt_of_le_of_lt l.1.2 (by norm_num)) (lt_of_le_of_lt l.2 (by norm_num))

private lemma profile : DiskCollapse.Profile cappedAnnulus (5/8) := by
 refine ⟨?_, fun x a => (Topology.Cell.not_mem_ballBoundary_iff x).mpr
     (mem_ball_zero_iff.mp (subset_openBall a)), fun _ a b => Or.inl ⟨a, b⟩,
   fun _ b n => (b.resolve_left (fun d => n d.2)).1.1, ?_⟩
 · have c : IsClosed coreDisk := (isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
   have i : IsClosed thickAnnulus := (isClosed_Icc.preimage continuous_fst.norm).inter
         (isClosed_le continuous_snd.norm continuous_const)
   exact ((c.union i).preimage continuous_subtype_val).isCompact
 intro x y b t a d u v

 have s : ‖y.val.1‖ ≤ ‖x.val.1‖ := by
   rw[u, norm_smul_of_nonneg t.prop.1]
   exact mul_le_of_le_one_left (norm_nonneg _) t.prop.2
 have w : ‖y.val.2‖ ≤ ‖x.val.2‖ := by
   rw[v, norm_smul_of_nonneg b.prop.1]
   exact mul_le_of_le_one_left (norm_nonneg _) b.prop.2
 rcases a with x|x
 · exact Or.inl ⟨s.trans x.1, by rw[v, x.2];simp⟩
 exact Or.inr ⟨⟨d, s.trans x.1.2⟩, w.trans x.2⟩

private def heightInterval : HeightInterval := ⟨-(1/2), 1/2, by norm_num⟩

private def thickenTube (x : ProductPlane) : CollarChart := (h.tube (x.1, x.2.1), x.2.2)

private lemma mem_cylinder {x : ProductPlane} (p : x ∈ Topology.Cell.unitBox ProductPlane) :
    (x.1, x.2.1) ∈ Topology.Cell.unitBox OAI.Topology.Cell.Space3 := by
 simp only[mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at p ⊢
 exact ⟨p.1, p.2.1⟩

private lemma continuousOn_thickenTube :
    ContinuousOn h.thickenTube (Topology.Cell.unitBox ProductPlane) :=
  (h.cont.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ => mem_cylinder)).prodMk
     continuous_snd.snd.continuousOn

private lemma injOn_thickenTube : InjOn h.thickenTube (Topology.Cell.unitBox ProductPlane) := by
 intro x a y b k
 have u := h.inj (mem_cylinder a) (mem_cylinder b) (congrArg Prod.fst k)
 have t := congrArg Prod.snd k;rcases Prod.ext_iff.mp u with ⟨a, b⟩; exact Prod.ext a (Prod.ext b t)

private def restrictTube := (Topology.Cell.unitBox ProductPlane).domRestrict h.thickenTube

private lemma isEmbedding_restrictTube : IsEmbedding h.restrictTube :=
  ((continuousOn_iff_continuous_domRestrict.mp h.continuousOn_thickenTube).isClosedEmbedding
      (fun x y u => Subtype.ext (h.injOn_thickenTube x.prop y.prop u))).isEmbedding

private lemma isOpen_image_interior :
    IsOpen (h.restrictTube '' (Topology.Cell.ballBoundaryᶜ :
          Set (Topology.Cell.Ball ProductPlane))) := by
 convert! Topology.InvarianceOfDomain.ManifoldPoint.isOpen_image (Topology.InvarianceOfDomain.ManifoldPoint.of_finrank dimension) collarChart_manifoldPoint h.continuousOn_thickenTube h.injOn_thickenTube
   (ball_subset_closedBall (ε := 1)) isOpen_ball using 1
 apply Subset.antisymm
 · rintro _ ⟨x, d, rfl⟩;exact ⟨_, mem_ball_zero_iff.mpr ((Topology.Cell.not_mem_ballBoundary_iff x).mp d), rfl⟩
 rintro _ ⟨x, d, rfl⟩
 exact ⟨⟨x, ball_subset_closedBall d⟩,
    (Topology.Cell.not_mem_ballBoundary_iff _).mpr (mem_ball_zero_iff.mp d), rfl⟩

private lemma image_cappedAnnulus :
    h.restrictTube '' cappedAnnulus = h.thickenTube '' (coreDisk ∪ thickAnnulus) := by
 exact Subset.antisymm (by rintro _ ⟨x, a, rfl⟩;exact ⟨x.val, a, rfl⟩)
     (by rintro _ ⟨x, a, rfl⟩;exact ⟨⟨x, ball_subset_closedBall (subset_openBall a)⟩, a, rfl⟩)

private lemma image_thickAnnulus :
    h.thickenTube '' thickAnnulus = (e '' TorusFamily.inner)×ˢheightInterval.full := by
 apply Subset.antisymm
 · rintro _ ⟨⟨v, w⟩, d, rfl⟩
   let r:=‖v‖
   have k : r ∈ Icc (5/8 : ℝ) (7/8) := d.1
   have p:0<r:=by linarith[k.1]
   let z : Topology.Cell.SquareCircle :=
     squareSphereHomeo.symm (Topology.Cell.RadialHomeomorphism.dir (show v ≠
           0 from norm_pos_iff.mp p))
   have u : v = r•circleVec z := Topology.Cell.RadialHomeomorphism.norm_smul_dir (norm_pos_iff.mp p)
   have a:|w.1|≤1/2 ∧ |w.2|≤1/2:=max_le_iff.mp d.2
   change (h.tube (v, w.1), w.2) ∈ _
   refine ⟨?_, abs_le.mp a.2⟩
   rw[u, h.collar_eq (by exact ⟨by linarith[k.1], by linarith[k.2]⟩) (by linarith [a.1]) z]
   exact ⟨_, (TorusFamily.mem_inner _).mpr (max_le
    (by rw [leftCollarPoint,Real.norm_eq_abs]; dsimp;rw[abs_le]; constructor<;>linarith [k.1,k.2]) a.1),
    rfl⟩
 rintro ⟨_, t⟩ ⟨⟨⟨⟨a, s⟩, y⟩, i, rfl⟩, v⟩
 have l: |a| ≤ 1/2 ∧ |s| ≤ 1/2:=max_le_iff.mp ((TorusFamily.mem_inner _).mp i)
 let r := (a+3)/4

 have p : r ∈ Icc (5/8 : ℝ) (7/8) := by
   unfold r;constructor<;>linarith[(abs_le.mp l.1).1, (abs_le.mp l.1).2]
 refine ⟨(r•circleVec y, s, t), ⟨?_, max_le l.2 (abs_le.mpr v)⟩, ?_⟩
 · dsimp
   rwa[norm_smul_of_nonneg (by linarith[p.1]), norm_circleVec, mul_one]
 unfold thickenTube; dsimp
 rw [h.collar_eq (by constructor <;> linarith[p.1, p.2]) (by linarith[l.2])]
 unfold leftCollarPoint
 rw [show 4*r-3 = a by unfold r;ring]

variable {ι : Type}[Finite ι]

include h
omit [Finite ι] in

theorem exists_plug {C : DisjointTori ι} {i : ι} (p : (C.embedding i).solid =
      e '' TorusFamily.inner) :
    Nonempty (TorusPlug C i) := by
 have eq :
     h.restrictTube '' cappedAnnulus = h.thickenTube '' coreDisk ∪
       ((C.embedding i).solid×ˢheightInterval.full) := by
    rw[h.image_cappedAnnulus, image_union, h.image_thickAnnulus, p]
 refine ⟨heightInterval, cappedAnnulus,
     5/8, by norm_num, by norm_num, profile, h.restrictTube, h.isEmbedding_restrictTube, h.isOpen_image_interior, eq.symm ▸ subset_union_right, ?_, ?_, ?_⟩
 · rw[h.image_cappedAnnulus]
   rintro _ ⟨v, a, rfl⟩
   exact ⟨h.mapsTo (mem_cylinder (ball_subset_closedBall (subset_openBall a))), trivial⟩
 · rw[←(C.embedding i).frontier_solid]
   obtain ⟨y, q⟩ : (frontier (C.embedding i).solid).Nonempty :=
     (C.embedding i).frontier_solid.symm ▸ (connected_boundaryTorus.nonempty.image
         (C.embedding i).e :
      (C.embedding i).boundary.Nonempty)
   refine ⟨(y, 1/4), ⟨q, ?_⟩, subset_closure ?_, ?_⟩
   · exact ⟨by change -(1/2 : ℝ) < _;norm_num, by change _ < (1/2 : ℝ);norm_num⟩
   · rw[eq];exact Or.inr ⟨(C.embedding i).compact_solid.isClosed.frontier_subset q,
        ⟨by change -(1/2:ℝ)≤_;norm_num,by change _≤ (1/2:ℝ);norm_num⟩⟩

   intro u
   rw [eq, mem_interior_iff_mem_nhds] at u
   apply q.2; rw[mem_interior_iff_mem_nhds]
   refine (((Continuous.prodMk_left (1/4 : ℝ)).tendsto y).eventually u).mono ?_
   rintro x (⟨t,d,k⟩|k)
   · have p : (0 : ℝ) = 1/4 := ((congrArg Prod.snd d.2).symm.trans (congrArg Prod.snd k))
     norm_num at p
   exact k.1
 intro j
 refine (finite_singleton (0 : ℝ)).subset ?_
 rintro _ ⟨a, ⟨-, m, n⟩, rfl⟩
 rw [eq] at m
 obtain ⟨t, d, rfl⟩ := m.resolve_right n
 exact congrArg Prod.snd d.2

end FramedMeridian

end

end OAI.Geometry.DiskEmbedding
