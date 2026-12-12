import OAI.Geometry.DifferentialTopology.Surgery.ParallelFillings

/-!
Parametrize disjoint detours around a crossing in a normal coordinate square and lift them along the
torus axes.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def signedParameter : ℝ→Bool→ℝ := fun x =>
 fun v => if v then x else -x

@[simp] lemma signedParameter_true(x) : signedParameter x true = x := rfl

@[simp] lemma signedParameter_false(x) : signedParameter x false=-x := rfl

lemma signedParameter_pos_eq {x y} {u v : Bool} (s : 0 < x) (t : 0 < y)
    (e : signedParameter x u = signedParameter y v) :
    x = y ∧ u = v := by
 cases u<;>cases v<;>simp at *<;>linarith

namespace CollaredGrope
variable {V D W T R : Set ComplexPlanePair} {t : CollaredGrope V} {q : HeightShift} {P : CircleMap}

lemma hasParallelFillings {x : ℝ→ComplexPlanePair} {L : ℝ→Set ComplexPlanePair} {U : Set ℝ}
 (o : U∈𝓝[>] 0)(pos : U ⊆ Ioi 0)
 (l : ∀δ ∈ U, ProtectedFilling V W (x δ) (L δ) (fun i => q.step (signedParameter δ i)∘P))
 (a : U.PairwiseDisjoint L)
 (c : ∀δ ∈ U, x δ ∈ R ∧ L δ ⊆ D ∧ Disjoint (L δ) t.collar.collar)
 (f : ∀δ ∈ U, ∀i, L δ∩ q.step (signedParameter δ i) '' T = range (q.step (signedParameter δ i) ∘P))
 (y : ∀δ ∈ U, ∀i, Disjoint (q.step (signedParameter δ i) '' T) t.collar.collar)
 (k : ∀δ ∈ U, ∀r ∈ U, δ ≠ r→ ∀i, Disjoint (L δ) (q.step (signedParameter r i) '' T)) :
 t.HasParallelFillings W R T D P q := by
 intro J _ A h
 set M:= U ∩ A ∩ {x|-x∈A}
 have m : M.Infinite := by
   obtain ⟨r, i, j⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (show M∈𝓝[>] 0 from inter_mem (inter_mem o (nhdsWithin_le_nhds h))
      (nhdsWithin_le_nhds ((continuous_neg.tendsto' _ _ neg_zero) h)))
   exact (Ioo_infinite i).mono j
 obtain ⟨d, b, w⟩ :=
   choose_distinct_avoiding (s := (univ : Set J)) finite_univ (fun _ _ => m) finite_empty
 have p j : d j ∈ U := (w j trivial).1.1.1
 have n j : 0 < d j := pos (p j)
 refine ⟨fun i => signedParameter (d i.1) i.2, x∘d, L∘d,
    ⟨fun _ => l _ (p _), fun i j n => a (p _) (p _) (fun w => n (b trivial trivial w)),
     fun _ _ => f _ (p _) _, fun j i n => k _ (p _) _ (p _) (fun w => n (b trivial trivial w))⟩,
     fun i j h => ?_, fun i => ⟨?_, ?_, y _ (p _) _⟩, fun j => c _ (p _)⟩
 · exact Prod.ext (b trivial trivial (signedParameter_pos_eq (n _) (n _) h).1)
     (signedParameter_pos_eq (n _) (n _) h).2
 · obtain ⟨i,_|_⟩:=i;exact (w _ trivial).1.2;exact (w _ trivial).1.1.2
 obtain ⟨i,_|_⟩:=i;simp[(n i).ne'];exact (n i).ne'

end CollaredGrope

variable {W A L V : Set ComplexPlanePair} {f : RealPlane→ComplexPlanePair} {p : Bool→CircleMap}
  {x : ComplexPlanePair}

lemma BoundsIn.rotate {u : CircleMap} (h : BoundsIn L u) (a : ℝ) :
    BoundsIn L (fun v => u (circleParam a * v)) := by
 have w : DifferentialTopology.HomotopicOn (fun v => u (circleParam a * v)) u univ L :=
    (HomotopicOn.intro (f := u) (U := L) (g := fun v => u (circleParam a * v))
     (fun z => u (circleParam (z.1*a) * z.2)) ((h.continuous.comp (by fun_prop)).continuousOn)
     (fun _ _=>h.mem _) (fun _ _=>by simp) (fun _ _=>by simp)).swap
 exact BoundsIn.from w h

lemma PuncturedSquare.fillable_of_center {c : UnitCircle→ℝ→ComplexPlanePair}
    (e : ∀z, f z = c (circleParam z.1) z.2)
    (l : BoundsIn A (fun v => c v halfRange.left))
    (r : BoundsIn A (fun v => c v halfRange.right)) :
    KillsMeridiansAt A f := by
 refine fillable_of_cylinder (c := fun v => c (circleParam (-1/2)*v)) ?_ (BoundsIn.rotate l _)
   (BoundsIn.rotate r _)
 intro v;rw[e, centeredCircleParam, ←circleParam_add]
 ring_nf

lemma ProtectedFilling.of_cylinder {c : UnitCircle→ℝ→ComplexPlanePair}
  (o : IsOpen V)(a : IsOpen (V\W))(s : RegularSheetAt W x)
  (d : IsCompact L)(w : KillsNearbyLoops V L)
  (h : PuncturedSquare W x f)
  (e : ∀z, f z = c (circleParam z.1) z.2)
  (u : MapsTo f centeredSquare L)
  (y : L∩W ⊆ f '' centeredSquare)
  (lo : (fun v => c v halfRange.left) = p false)
  (hi : (fun v => c v halfRange.right) = p true) :
  ProtectedFilling V W x L p := by
 refine ⟨d, w, fun K m k b v z => h.meridianFilling s o a (u.mono_right m) k b
    (fun _ i => y ⟨by_contra fun n => disjoint_left.mp v ⟨i.1, n⟩ i.2, i.2⟩) (PuncturedSquare.fillable_of_center e ?_ ?_)⟩
 · exact lo ▸ z _
 exact hi ▸ z _

/-- Cylinder notation. -/
def band(I : Set ℝ) : Set (UnitCircle×ℝ) := univ×ˢI

def pullbackSign(c : UnitCircle×ℝ→ComplexPlanePair) (t : ℝ) : CircleMap := fun v => c (v, t)

lemma isCompact_band(a b : ℝ) : IsCompact (band (Icc a b)) := isCompact_univ.prod isCompact_Icc

lemma homotopic_in_band {X : Type}[TopologicalSpace X] {K : Set X} {a b : ℝ}
   {u : X→UnitCircle}{f g : X→ℝ}
   (t : ContinuousOn u K)
   (h : ContinuousOn f K)(i : ContinuousOn g K)
   (m : MapsTo f K (Icc a b))(n : MapsTo g K (Icc a b)) :
   DifferentialTopology.HomotopicOn (fun x => (u x, f x)) (fun x => (u x, g x)) K
     (band (Icc a b)) := by
 refine HomotopicOn.intro (fun z => (u z.2, f z.2 + z.1*(g z.2-f z.2))) ?_
    (fun _ l => ⟨trivial, (convex_Icc _ _).add_smul_sub_mem (m l.2) (n l.2) l.1⟩)
    (by intro; simp)
    (by intro; simp)
 have r : MapsTo Prod.snd (timeInterval×ˢK) K := fun _ l => l.2
 exact ContinuousOn.prodMk (t.comp continuous_snd.continuousOn r)
   ((h.comp continuous_snd.continuousOn r).add (continuous_fst.continuousOn.mul
    ((i.comp continuous_snd.continuousOn r).sub (h.comp continuous_snd.continuousOn r))))

variable {c : UnitCircle×ℝ→ComplexPlanePair} {a b t r : ℝ}

lemma homotopic_slices
   (u : t ∈ Icc a b)(l : r ∈ Icc a b)
   (h : ContinuousOn c (band (Icc a b))) :
   DifferentialTopology.HomotopicOn (pullbackSign c t) (pullbackSign c r) univ
     (c '' band (Icc a b)) := by
 exact (homotopic_in_band continuousOn_id continuousOn_const continuousOn_const (fun _ _ => u)
   (fun _ _ => l)).compWith h (mapsTo_image ..)

lemma band_killsNearbyLoops
   (o : IsOpen V)
   (u : t ∈ Icc a b)
   (i : InjOn c (band (Icc a b)))
   (h : ContinuousOn c (band (Icc a b)))
   (m : MapsTo c (band (Icc a b)) V)
   (v : BoundsIn V (pullbackSign c t)) :
   KillsNearbyLoops V (c '' band (Icc a b)) := by
 have q := (homotopic_in_band (K := band (Icc a b)) continuous_fst.continuousOn
      continuous_snd.continuousOn continuousOn_const
    (fun _ i => i.2) (fun _ _ => u)).compWith h m
 exact KillsNearbyLoops.by_end (isCompact_band _ _) o i q ((v.killsNearbyLoops o <|
    fun j k e=>Prod.mk.inj (i ⟨trivial,u⟩ ⟨trivial,u⟩ e)|>.1).mono_source (by
     rintro _ ⟨z, _, rfl⟩
     exact ⟨z.1, rfl⟩))

lemma band_smoothDimLE (h : ∀x ∈ band (Icc a b), SmoothAt c x) :
    SmoothDimLE 2 (c '' band (Icc a b)) := by
 refine smoothDimLE_source _ h ?_
 rintro ⟨x, y⟩ _
 simp [localDim_split, localDim_low, localDim_unitCircle]

lemma band_killsCompactLoops (e : a ≤ b)
   (o : IsOpen V)
   (i : InjOn c (band (Icc a b)))
   (h : ContinuousOn c (band (Icc a b)))
   (m : MapsTo c (band (Ioc a b)) V)
   (v : BoundsIn V (pullbackSign c b)) :
   KillsCompactLoops V (c '' band (Ioc a b)) := by
 intro X f k
 have g : band (Ioc a b) ⊆ band (Icc a b) := prod_mono Subset.rfl Ioc_subset_Icc_self
 set B := band (Icc a b) ∩ c ⁻¹' X
 rcases X.eq_empty_or_nonempty with rfl|⟨x,w⟩
 · exact KillsNearbyLoops.mono_source (v.killsNearbyLoops o (fun x y h => Prod.mk.inj
         (i ⟨trivial, e, le_rfl⟩ ⟨trivial, e, le_rfl⟩ h) |>.1)) (empty_subset _)
 obtain ⟨z, e, rfl⟩ := f w
 have q : IsCompact B := (isCompact_band a b).of_isClosed_subset
     (h.preimage_isClosed_of_isClosed (isCompact_band a b).isClosed k.isClosed) inter_subset_left
 obtain ⟨y, d, j⟩ := q.exists_isMinOn (show B.Nonempty from ⟨z, g e, w⟩) continuous_snd.continuousOn
 obtain ⟨_, u, h'⟩ := f d.2
 rw[i (g u) d.1 h'] at u
 have p : band (Icc y.2 b) ⊆ band (Ioc a b) :=
   fun _ t => ⟨trivial, lt_of_lt_of_le u.2.1 t.2.1, t.2.2⟩
 refine KillsNearbyLoops.mono_source (band_killsNearbyLoops o
     (show b ∈ Icc y.2 b from ⟨u.2.2, le_rfl⟩) (i.mono (p.trans g)) (h.mono (p.trans g)) (m.mono_left p) v) ?_
 intro v n; obtain ⟨_, a, rfl⟩ := f n; exact ⟨_, ⟨trivial, j ⟨g a, n⟩, a.2.2⟩, rfl⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def coordinateSquare(r:ℝ):Set ℂ:= {z | |z.re|≤r ∧ |z.im|≤r}

/-- The normal arc from (-r,-η) to (-r,η). -/
def detourArc(r η s : ℝ) : ℂ := complexMk (-r+(2*r+η)*(1-(2*s)^2)) (η*(2*s))

@[fun_prop] lemma smoothAt_detourArc(r η s) : SmoothAt (detourArc r η) s := by
 unfold detourArc
 fun_prop

variable {δ r η θ s t : ℝ}

@[simp] lemma detourArc_zero : detourArc r η 0 = r+η := by
 unfold detourArc;simp;ring

def rangeEnd : Bool→ℝ := fun c => if c then halfRange.right else halfRange.left

@[simp] lemma paramLoop_mem (c) : rangeEnd c ∈ Icc halfRange.left halfRange.right := by
  cases c <;>norm_num [rangeEnd, halfRange]

lemma detourArc_end(c) : detourArc r η (rangeEnd c) = complexMk (-r) (signedParameter η c) := by
 cases c <;> simp [rangeEnd, halfRange, detourArc, signedParameter]

lemma detourArc_real (h : 0 < η) (m : (detourArc r η s).im = 0) : s = 0 := by
  simpa [detourArc, h.ne'] using m

lemma detourArc_avoids_ray (e : 0 < r) (h : 0 < η) :
    0 < (detourArc r η s).re ∨ (detourArc r η s).im ≠ 0 := by
  by_cases v : (detourArc r η s).im = 0
  · left;rw [detourArc_real h v, detourArc_zero];simp;linarith
  exact Or.inr v

lemma detourArc_ne (e : 0 < r) (h : 0 < η) : detourArc r η s ≠ 0 := by
 intro d
 rcases detourArc_avoids_ray (s:=s) e h with v|v <;> simp_all

lemma detourArc_fit
  (h : s ∈ Icc halfRange.left halfRange.right)(e : 0 < η)(p : η ≤ r) :
  (detourArc r η s).re∈ Icc (-r) (r+η) ∧ |(detourArc r η s).im|≤η := by
 simp only[halfRange, mem_Icc] at h
 simp only[detourArc, complexMk_re, complexMk_im, abs_le, mem_Icc]
 have w: (2*s)^2 ≤ 1:=by nlinarith
 have r': 0<r:=by linarith
 constructor
 · constructor
   · have := mul_nonneg (show 0 ≤ 2*r+η by linarith) (sub_nonneg.mpr w)
     linarith
   nlinarith [mul_nonneg (show 0 ≤ 2*r+η by linarith) (sq_nonneg (2*s))]
 constructor <;> nlinarith

lemma detourArc_endpoint (e : 0 < η) (p : η ≤ r) (m : (detourArc r η s).re = -r) :
  ∃i, s = rangeEnd i := by
 have x:2*r+η≠0:=by linarith
 have : 1-(2*s)^2 = 0 := (mul_eq_zero.mp (add_eq_left.mp m)).resolve_left x
 rcases eq_or_ne s halfRange.right with d|d
 · exact ⟨true, d⟩
 refine ⟨false, ?_⟩;change s = -(1/2);change s ≠ 1/2 at d
 have := (mul_eq_zero.mp
    (show (s-1/2)*(s+1/2)=0 by nlinarith)).resolve_left (sub_ne_zero.mpr d)
 linarith

lemma detourArc_ne_of_exterior
    (u : 0 < r)(e : 0 < η)(p : η < θ)
    (w : s ∈ Icc halfRange.left halfRange.right) :
    detourArc r η s ≠ detourArc r θ t := by
 intro j
 have l := congr_arg Complex.re j
 have h := congr_arg Complex.im j
 simp only[detourArc, complexMk_re, complexMk_im] at l h

 have n : |2*t|≤ |2*s|:= (mul_le_mul_iff_right₀ (show 0<θ by linarith)).mp (by
   rw[←abs_of_pos (a:=θ) (by linarith),←abs_mul,←h,abs_mul];gcongr)
 have g: |2*t|<1:=by
   have v: |2*s|≤1:=by simp only[halfRange,mem_Icc] at w;rw[abs_le];constructor <;>linarith
   apply (mul_lt_mul_iff_right₀ (show 0 < θ by linarith)).mp
   conv_lhs => rw[←abs_of_pos (a := θ) (by linarith), ←abs_mul, ←h, abs_mul, abs_of_pos e]
   nlinarith
 have o: 0<1-(2*t)^2:= by nlinarith[sq_lt_sq.mpr (show |2*t|< |1| by simpa using g)]
 have q : (2*r+η)*(1-(2*s)^2) < (2*r+θ)*(1-(2*t)^2) :=
   (mul_le_mul_of_nonneg_left (sub_le_sub_left (sq_le_sq.mpr n) (1 : ℝ)) (by positivity : 0 ≤ 2*r+η)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith : 2*r+η < 2*r+θ) o)
 linarith

lemma detourArc_inj (e : 0 < η) : Injective (detourArc r η) := by
 intro _ _ j
 have := congr_arg Complex.im j
 simp only[detourArc, complexMk_im] at this
 exact mul_left_cancel₀ (by norm_num: (2:ℝ)≠0) <|mul_left_cancel₀ e.ne' this

lemma detourArc_unique_height
    (u : 0 < r)(e : 0 < η)(p : 0 < θ)
    (x : s ∈ Icc halfRange.left halfRange.right) (y : t ∈ Icc halfRange.left halfRange.right)
    (j : detourArc r η s = detourArc r θ t) :
    η = θ := by
 by_contra n
 rcases lt_or_gt_of_ne n with w|w
 · exact detourArc_ne_of_exterior u e w x j
 exact detourArc_ne_of_exterior u p w y j.symm

lemma detourArc_edge
  (e : 0 < η)(h : η ≤ r)(p : 0 < θ)
  (x : s ∈ Icc halfRange.left halfRange.right)
  (m : t ≥ r)
  (v : Bool)
  (j : detourArc r η s = complexMk (-t) (signedParameter θ v)) :
  η = θ ∧ t = r ∧ s = rangeEnd v := by
 have w := (detourArc_fit x e h).1.1
 rw[j, complexMk_re] at w
 obtain rfl : t=r:=by linarith
 obtain ⟨i, rfl⟩ := detourArc_endpoint e h (by rw[j, complexMk_re])
 rw[detourArc_end] at j
 have := congrArg Complex.im j
 obtain ⟨rfl, rfl⟩ := signedParameter_pos_eq e p this
 exact ⟨rfl, rfl, rfl⟩

lemma isCompact_coordinateSquare(r) : IsCompact (coordinateSquare r) := by
 refine (isCompact_closedBall (0 : ℂ) (r+r)).of_isClosed_subset
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)) ?_
 exact fun z h => mem_closedBall_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add h.1 h.2))

lemma eventually_on_small_square {X : Type}[TopologicalSpace X] {K : Set X}
   (k : IsCompact K){p : X × ℂ→Prop}
   (v : ∀x ∈ K, ∀ᶠy in 𝓝 (x, 0), p y) :
   ∀ᶠr in 𝓝 (0 : ℝ), ∀y ∈ K×ˢcoordinateSquare r, p y := by
 have h : ∀ᶠz in 𝓝 (0 : ℂ), ∀x ∈ K, p (x, z) :=
    (OAI.Topology.Compactness.eventually_forall_of_prod_nhds k) fun x w => continuous_swap.continuousAt.eventually (v _ w)
 obtain ⟨r, u, o⟩ := Metric.eventually_nhds_iff.mp h
 filter_upwards[eventually_lt_nhds (_root_.half_pos u)] with t d y h
 exact o (show dist y.2 (0 : ℂ) < r from by
   rw[dist_zero_right]; exact lt_of_le_of_lt ((Complex.norm_le_abs_re_add_abs_im _).trans
        (add_le_add h.2.1 h.2.2)) (by linarith)) _ h.1

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Crossing coordinates along a seam. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def detourSurface(r η : ℝ) (z : UnitCircle×ℝ) : TwoTorus × ℂ := ((1, z.1), detourArc r η z.2)

def detourParam(r η : ℝ) (z : RealPlane) : TwoTorus × ℂ := detourSurface r η (circleParam z.1, z.2)

def crossingCoordsAt(p : TwoTorus × ℂ) : RealPlane := (angle (-(1/2)) p.1.2, p.2.im)

variable {r η u : ℝ} {p : TwoTorus × ℂ}

@[fun_prop] lemma smoothAt_detourSurface r η z : SmoothAt (detourSurface r η) z := by
 unfold detourSurface;fun_prop

@[fun_prop] lemma smoothAt_detourParam r η z : SmoothAt (detourParam r η) z := by
 unfold detourParam;fun_prop

lemma angle_eq_zero_iff(v) : angle (-(1/2)) v = 0 ↔ v = 1 := by
 constructor
 · intro h;exact (circleParam_angle ..).symm.trans ((congr_arg circleParam h).trans circleParam_zero)
 rintro rfl
 exact show angle _ 1 = 0 from by
    conv_lhs => arg 2;rw[←circleParam_zero]
    exact angle_circleParam ⟨by norm_num, by norm_num⟩

lemma crossingCoordsAt_iff : crossingCoordsAt p = 0 ↔ p.1.2 = 1 ∧ p.2.im = 0 := by
  simp[crossingCoordsAt, ←angle_eq_zero_iff _]

@[simp] lemma detourParam_zero : detourParam r η 0 = ((1, 1), ((r+η : ℝ) : ℂ)) := by
  simp[detourParam, detourSurface]

lemma smoothAt_crossingCoordsAt (e : p.1.2 = 1) : SmoothAt crossingCoordsAt p := by
 have j : p.1.2 ≠ circleParam (-(1/2)) := by
    rw[e]; intro h; exact (ne_of_lt <| show -((1:ℝ)/2)< 0 by norm_num)
      ((circleParam_eq_of_close (by norm_num)).mp (h.symm.trans circleParam_zero.symm))
 unfold crossingCoordsAt;fun_prop

lemma regularAt_crossingCoordsAt (e : 0 < η) : RegularAt (crossingCoordsAt∘detourParam r η) 0 := by
 let f := crossingCoordsAt ∘ detourParam r η
 have b : SmoothLeftInverseAt f (fun z => (z.1, z.2/(η*2))) 0 :=
   ⟨(smoothAt_detourParam ..).compWith (smoothAt_crossingCoordsAt <| by simp),by fun_prop (disch:=positivity),by
      filter_upwards[continuousAt_fst.eventually
       (show ∀ᶠx in 𝓝 (0 : ℝ), x ∈ Ico (-(1/2)) (-(1/2)+1) from
         Ico_mem_nhds (by norm_num) (by norm_num))] with z m
      simp [f, crossingCoordsAt, detourParam, detourSurface, detourArc]
      field_simp;rw[angle_circleParam m]⟩
 exact b.immersionAt.regular_of_dim ((localDim_low _).trans (localDim_low _).symm)

lemma PuncturedSquare.detour
 {χ : TwoTorus × ℂ→ ComplexPlanePair} {W : Set ComplexPlanePair}
 (a : 0 < η)
 (S : RegularAt χ (detourParam r η 0))
 (c : ContinuousOn (χ ∘ detourParam r η) centeredSquare)
 (e : MapsTo (χ∘detourParam r η) (puncturedPlane centeredSquare) Wᶜ)
 (v : ∀ᶠy in 𝓝 (detourParam r η 0), χ y ∈ W ↔ y.1.2 = 1 ∧ y.2.im = 0) :
 PuncturedSquare W (χ (detourParam r η 0)) (χ ∘ detourParam r η) :=
   ⟨c, rfl, e, (smoothAt_detourParam ..).compWith S.smoothAt,
    PuncturedSquare.attachingMap_on S (by simp_rw [crossingCoordsAt_iff]; exact v) (smoothAt_detourParam ..)
      (smoothAt_crossingCoordsAt (by simp)) (crossingCoordsAt_iff.mpr (by simp)) (regularAt_crossingCoordsAt a)⟩

lemma detourSurface_inj (e : 0 < η) : Injective (detourSurface r η) := fun _ _ h => Prod.ext
  (Prod.mk.inj (Prod.mk.inj h).1).2 (detourArc_inj e (Prod.mk.inj h).2)

lemma turn_eq_zero {z : RealPlane} (m : z ∈ centeredSquare) (w : circleParam z.1 = 1) :
    z.1 = 0 := by
  have a : z.1 ∈ Icc halfRange.left halfRange.right := m.1
  simp only[halfRange, mem_Icc] at a
  exact (circleParam_eq_of_close (show |z.1-0|<1 by rw[abs_lt];constructor <;>linarith)).mp (w.trans circleParam_zero.symm)

end

end OAI.Geometry.DifferentialTopology.Surgery
