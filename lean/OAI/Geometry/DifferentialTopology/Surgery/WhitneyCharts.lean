import OAI.Geometry.DifferentialTopology.LocalHomeomorphisms
import OAI.Geometry.DifferentialTopology.Surgery.MeridianTori
import OAI.Geometry.DifferentialTopology.Surgery.WhitneyModel

/-!
Match the two sheet arcs of a Whitney bigon at their corner points and construct a thickened chart
along the boundary.
-/

/-! Separate the sheets across finitely many bigons. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

variable {N : Type}

def IdentifiesSheets (A B D : Set M) (J : ComplexPlanePair→M) (x : ComplexPlanePair) : Prop :=
    (J x ∈ A ↔ UpperSheet x) ∧ (J x ∈ B ↔ LowerSheet x) ∧ J x ∉ D

structure BigonSystem (A B D : Set M) (J : N→ComplexPlanePair→M) (U : Set ComplexPlanePair) :
    Prop where
 localHomeos : ∀i, InjectiveLocalHomeoOn (J i) U
 adapted : ∀i, ∀ᶠx in 𝓝ˢ U, IdentifiesSheets A B D (J i) x
 disjoint : Pairwise (Disjoint on fun i => J i '' U)
 covers_intersections : A∩B ⊆ D ∪ ⋃i, (range ((J i) ∘ vertex))

structure BigonCharts (A B D : Set M) (J : N→ComplexPlanePair→M) : Prop where
 bigons : BigonSystem A B D J (Whitney.zeroSection boundary)
 regular : ∀i, InjectiveRegularOn (J i) (Whitney.zeroSection boundary)

variable {A B D : Set M} {J : N→ComplexPlanePair→M} {K L : Set ComplexPlanePair}
omit [SmoothRetract M] in lemma BigonSystem.mono (c:BigonSystem A B D J K)(v:L⊆K):BigonSystem A B D J L:=
  ⟨fun _ => (c.localHomeos _).mono v,
    fun _ => (c.adapted _).filter_mono (nhdsSet_mono v),
    fun _ _ n => (c.disjoint n).mono (image_mono v) (image_mono v), c.covers_intersections⟩

variable [Finite N]

lemma BigonSystem.extend_to_open (c : BigonSystem A B D J K) (k : IsCompact K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ BigonSystem A B D J U := by
 obtain ⟨O, m, a⟩ :=
   disjoint_open_supersets (fun i => k.image_of_continuousOn (c.localHomeos i).cont) c.disjoint
 choose V o v g using fun i => (c.localHomeos i).exists_open_extension k

 have h : ∀ᶠx in 𝓝ˢ K, ∀i, IdentifiesSheets A B D (J i) x ∧ J i x ∈ O i ∧ x ∈ V i := by
   rw[eventually_all]
   intro i
   refine (c.adapted i).and (Eventually.and ?_ ((o i).mem_nhdsSet.mpr (v i)))
   exact eventually_nhdsSet_iff_forall.mpr fun x s =>
     ((c.localHomeos i).localHomeoAt _ s).cont.eventually ((m i).1.eventually_mem <| (m i).2 (mem_image_of_mem _ s))
 obtain ⟨U, z, w, r⟩ := mem_nhdsSet_iff_exists.mp h
 exact ⟨U, z, w, fun i => (g i).mono (fun _ e => (r e i).2.2),
    fun i => mem_of_superset (z.mem_nhdsSet.mpr Subset.rfl) (fun _ e => (r e i).1),
    fun _ _ t => (a t).mono (image_subset_iff.mpr (fun _ e => (r e _).2.1))
       (image_subset_iff.mpr (fun _ e => (r e _).2.1)),
    c.covers_intersections⟩

def SeparatesExcept (A B D : Set M) (k : M≃ₜM) : Prop :=
   ⇑k =ᶠ[𝓝ˢ D] id ∧ A∩k '' B ⊆ D

lemma BigonSystem.exists_separating_homeomorph [CompactSpace M]
    (c : BigonSystem A B D J (Whitney.zeroSection bigon)) :
    ∃ k, SeparatesExcept A B D k := by
 obtain ⟨U, o, b, g⟩ := c.extend_to_open isCompact_bigon
 obtain ⟨ε, v, (p : 0 < ε), l⟩ :=
   ((supportRegion_small (o.mem_nhdsSet.mpr b)).filter_mono nhdsWithin_le_nhds
     |>.and ((show ∀ᶠt in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
 obtain ⟨h, f, z⟩ := injectiveLocalHomeoOn_push (h := fun _ => pushAcross ε)
   (fun _ => o) g.localHomeos g.disjoint (fun _ => isCompact_supportRegion l) (fun _ => v)
   (fun _ => continuous_pushAcross p) (fun _ => pushAcross_bij p) (fun _ _ => pushAcross_invertiblesFixing p)

 have safe : ∀ᶠx in 𝓝ˢ D, x∉⋃i, J i '' supportRegion ε := by
   have m : IsClosed (⋃i, J i '' supportRegion ε) :=
     (isCompact_iUnion fun i => (isCompact_supportRegion l).image_of_continuousOn
     ((g.localHomeos i).cont.mono v)).isClosed
   apply m.isOpen_compl.mem_nhdsSet.mpr
   intro x a r
   obtain ⟨i, y, t, rfl⟩ := mem_iUnion.mp r
   exact ((g.adapted i).self_of_nhdsSet _ (v t)).2.2 a
 refine ⟨h, safe.mono f, ?_⟩
 rintro _ ⟨m, y, r, rfl⟩
 by_cases u : y∈⋃i, J i '' U
 · obtain ⟨i, x, a, rfl⟩ := mem_iUnion.mp u
   have l : MapsTo (pushAcross ε) U U := fun x m => by_contra fun j =>
      j (Eq.rec m (Eq.symm ((pushAcross_bij p).1 <| pushAcross_invertiblesFixing p <|fun w=>j (v w))))
   rw[z i x a] at m
   exact (pushAcross_separates p (((g.adapted i).self_of_nhdsSet _ a).2.1.mp r)
       (((g.adapted i).self_of_nhdsSet _ (l a)).1.mp m)).elim

 rw[f y (fun z => u (iUnion_mono (fun _ => image_mono v) z))] at m ⊢
 exact Or.resolve_right (c.covers_intersections ⟨m, r⟩) fun w => by
   obtain ⟨i, s, rfl⟩ := mem_iUnion.mp w
   exact u <| mem_iUnion.mpr ⟨i,_,b (boundary_sub (vertex_mem s).1),rfl⟩

lemma BigonCharts.extend_to_open
   (c : BigonCharts A B D J) :
    ∃ U, IsOpen U ∧ Whitney.zeroSection boundary ⊆ U ∧ BigonSystem A B D J U ∧ ∀i,
      InjectiveRegularOn (J i) U := by
 obtain ⟨V, o, d, t⟩ := c.bigons.extend_to_open isCompact_boundary
 choose W p e r using fun i => (c.regular i).exists_open_extension isCompact_boundary
 exact ⟨_, o.inter (isOpen_iInter_of_finite p), subset_inter d (subset_iInter e),
    t.mono inter_subset_left,fun i=>(r i).mono (inter_subset_right.trans <| iInter_subset W i)⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

/-! Local coordinates at the corners. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def normalPair (x : ComplexPlanePair) : ComplexPlanePair :=
  (complexMk (x.1.im-x.1.re^2) x.2.re, complexMk (1-x.1.im) x.2.im)

variable {x : ComplexPlanePair}

lemma upperSheet_iff_snd_zero : UpperSheet x ↔ (normalPair x).2 = 0 := by
  simp [UpperSheet, normalPair, Complex.ext_iff]
  intro _;constructor<;>intro <;> linarith

lemma lowerSheet_iff_fst_zero : LowerSheet x ↔ (normalPair x).1 = 0 := by
  simp [LowerSheet, normalPair, Complex.ext_iff, sub_eq_zero]

@[simp] lemma normalPair_vertex(s) : normalPair (vertex s) = 0 := by
  ext <;> simp[normalPair, vertex]

lemma direction_eq_one_iff{z : ℂ} (p : 0 < ‖z‖) : direction z = 1 ↔ 0 < z.re ∧ z.im = 0 := by
  constructor
  · intro e
    nth_rw 1 2 [←scale_direction z]
    rw [e]
    simp [p]
  rintro ⟨a, b⟩
  have : z = z.re • (1 : UnitCircle).val := Complex.ext (by simp) (by simp [b])
  rw[this, direction_smul a, direction_at]

lemma positiveRays_iff{r : ℝ} (h : normalPair x ∈ puncturedBidisk r) :
    positiveRays (normalPair x) ↔ x ∈ Whitney.zeroSection interior := by
 rw [positiveRays, direction_eq_one_iff h.1.1, direction_eq_one_iff h.2.1]
 simp [mem_zeroSection, interior, Complex.ext_iff, normalPair, sub_pos];tauto

def cornerChart (s : Bool) (z : ComplexPlanePair) : ComplexPlanePair :=
    (complexMk (side s * Real.sqrt (1-z.1.re-z.2.re)) (1-z.2.re),
      complexMk z.1.im z.2.im)

@[simp] lemma cornerChart_zero(s) : cornerChart s 0 = vertex s := by simp [cornerChart, vertex]

lemma smoothLeftInverseAt_cornerChart(s) : SmoothLeftInverseAt (cornerChart s) normalPair 0 := by
   refine ⟨?_, by unfold normalPair;fun_prop, ?_⟩
   · have :0<1-(0:ComplexPlanePair).1.re-(0:ComplexPlanePair).2.re:=by norm_num
     unfold cornerChart;fun_prop (disch:=first|assumption|positivity)
   filter_upwards [(by fun_prop : ContinuousAt (fun z : ComplexPlanePair => 1-z.1.re-z.2.re) 0).eventually
      (eventually_ge_nhds (b:=(0:ℝ)) (by norm_num))] with z h
   ext<;>simp[cornerChart, normalPair, mul_pow, Real.sq_sqrt h]

lemma cornerChart_regularAt(s) : RegularAt (cornerChart s) 0 :=
  (smoothLeftInverseAt_cornerChart s).immersionAt.regular_of_dim (by simp)

lemma normalPair_regularAt(s) : RegularAt normalPair (vertex s) := by
 rw [←cornerChart_zero]
 exact ((RegularAt.id _).congr (smoothLeftInverseAt_cornerChart s).left).of_comp_regular
   (cornerChart_regularAt s)

lemma eventually_subset_nhds{U} (h : U∈𝓝 (0 : ComplexPlanePair)) :
    ∀ᶠr in 𝓝[>] 0, puncturedBidisk r ⊆ U := by
 obtain ⟨u, w, q⟩ := Metric.mem_nhds_iff.mp h
 filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds w)]
   with r p
 exact fun x h => q (mem_ball_zero_iff.mpr ((show ‖x‖ < r by
   rw[Prod.norm_def]
   exact max_lt h.1.2 h.2.2).trans p))

lemma eventually_on_bidisk{P : ComplexPlanePair→Prop} (h : ∀ᶠx : ComplexPlanePair in 𝓝 0, P x) :
     ∀ᶠr in 𝓝[>] 0, ∀x ∈ puncturedBidisk r, P x := (eventually_subset_nhds h).mono fun _ e _ h => e
       h

lemma cornerChart_on_frontier(s) {r} (p : 0 < r) :
   ∀ᶠd in 𝓝[>] 0, ∀z ∈ puncturedBidisk d,
    ¬UpperSheet (cornerChart s z) ∧ ¬LowerSheet (cornerChart s z) ∧
    (cornerChart s z ∈ Whitney.openCollar r ↔ positiveRays z) ∧
    cornerChart s z ∉ collarChart r '' rootCircle := by

 have j : IsClosed (collarChart r '' Surgery.zeroSection closedUnitDisk) :=
   ((isCompact_zeroSection isCompact_closedUnitDisk).image_of_continuousOn (injectiveRegularOn_collarChart p _).cont).isClosed
 have y : vertex s ∉ collarChart r '' Surgery.zeroSection closedUnitDisk := by
   rintro ⟨x, _, e⟩
   exact (vertex_mem s).1.1.2 (e ▸ collarChart_fst_mem x)
 filter_upwards [eventually_on_bidisk ((smoothLeftInverseAt_cornerChart s).left.and
    ((cornerChart_regularAt s).smoothAt.cont.eventually
        (j.isOpen_compl.eventually_mem <| show cornerChart s 0∉_ from (cornerChart_zero s).symm ▸ y)))]
     with d k
 intro z w
 obtain ⟨l, m⟩ := k z w

 have a : normalPair (cornerChart s z) = z := l
 have t := positiveRays_iff (x := cornerChart s z) (r := d) (by rwa [a])
 rw[a] at t
 rw[upperSheet_iff_snd_zero, lowerSheet_iff_fst_zero, a, t]
 refine ⟨norm_pos_iff.mp w.2.1, norm_pos_iff.mp w.1.1, ?_, fun w => m ?_⟩
 · rw [openCollar_side, mem_zeroSection]
   exact ⟨fun l => ⟨l.2, l.1.2⟩, fun l =>
      ⟨Or.resolve_right (show _ ∨ _ from (collarChart_bigon p).ge ⟨interior_bigon l.1, l.2⟩) m, l.1⟩⟩
 exact image_mono (t := Surgery.zeroSection closedUnitDisk)
   (fun x h => ⟨mem_closedUnitDisk.mpr (rootCircle_iff.mp h).1.le, (rootCircle_iff.mp h).2⟩) w

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def interval := Set.range (fun t : Icc (-1 : ℝ) 1 => (complexMk t.val 0))

lemma isCompact_interval : IsCompact interval := isCompact_range (by unfold complexMk;fun_prop)

lemma isPreconnected_interval : IsPreconnected interval :=
 letI := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1))
 isPreconnected_range (by unfold complexMk;fun_prop)

lemma mem_interval {z} : z ∈ interval ↔ z.re ∈ Icc (-1 : ℝ) 1 ∧ z.im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩;exact ⟨t.2, rfl⟩
  exact fun ⟨w, t⟩ => ⟨⟨z.re, w⟩, Complex.ext rfl t.symm⟩

def endpoint(s) := complexMk (side s) 0

lemma endpoint_interval s:endpoint s∈interval:= mem_interval.mpr <| by cases s<;> simp [endpoint, side]

def upperChart (x : ComplexPlanePair) : ComplexPlanePair :=
   (complexMk x.1.re (1-x.2.re), complexMk x.1.im x.2.im)

def upperCoords (x : ComplexPlanePair) : ComplexPlanePair :=
   (complexMk x.1.re x.2.re, complexMk (1-x.1.im) x.2.im)

@[simp] lemma upperCoords_upperChart x : upperCoords (upperChart x) = x := by
  simp[upperChart, upperCoords]

@[simp] lemma upperChart_upperCoords x : upperChart (upperCoords x) = x := by
  simp[upperChart, upperCoords]

@[fun_prop] lemma smoothAt_upperChart x : SmoothAt upperChart x := by unfold upperChart;fun_prop

@[fun_prop] lemma smoothAt_upperCoords x : SmoothAt upperCoords x := by unfold upperCoords;fun_prop

lemma smoothInverseAt_upperChart x : SmoothInverseAt upperChart upperCoords x :=
   ⟨⟨smoothAt_upperChart _, smoothAt_upperCoords _, Eventually.of_forall upperCoords_upperChart⟩,
       Eventually.of_forall upperChart_upperCoords⟩

/-- The two arcs. -/
def arcImage (p : ComplexPlanePair→ComplexPlanePair) := (fun x : ℂ => p (x, 0)) '' interval

lemma isCompact_arcImage {p q} (h : ∀x, SmoothInverseAt p q x) : IsCompact (arcImage p) :=
 isCompact_interval.image (((continuous_iff_continuousAt.mpr fun x => (h x).smoothAt.cont).comp
       (by fun_prop : Continuous fun x : ℂ => (x, (0 : ℂ)))))

@[simp] lemma upperChart_endpoint(s) : upperChart (endpoint s, 0) = vertex s := by
  simp[upperChart, endpoint, vertex]

@[simp] lemma lowerChart_endpoint(s) : lowerChart (endpoint s, 0) = vertex s := by
  simp[lowerChart, endpoint, vertex]

@[simp] lemma upperSheet_upperChart {x} : UpperSheet (upperChart x) ↔ x.2 = 0 := by
  simp[upperChart, UpperSheet, Complex.ext_iff]

@[simp] lemma lowerSheet_lowerChart {x} : LowerSheet (lowerChart x) ↔ x.2 = 0 := by
  simp[lowerSheet_iff]

lemma upperSheet_boundary : Whitney.zeroSection boundary ∩ {z|UpperSheet z}= arcImage upperChart := by
 ext x;constructor

 · rintro ⟨⟨⟨⟨b, _⟩, _⟩, d⟩, ⟨h, _⟩⟩
   exact ⟨complexMk x.1.re 0, mem_interval.mpr ⟨⟨by simp; nlinarith, by simp; nlinarith⟩, rfl⟩,
     Prod.ext (Complex.ext rfl (by simp[upperChart,h])) (by simp [upperChart,show x.2=0 from d])⟩
 rintro ⟨z, h, rfl⟩
 obtain ⟨⟨m, l⟩, q⟩ := mem_interval.mp h
 simp[mem_zeroSection, upperChart, UpperSheet, q, boundary, bigon, interior]
 rw[abs_le];exact ⟨m, l⟩

lemma lowerSheet_boundary : Whitney.zeroSection boundary ∩ {z|LowerSheet z}= arcImage lowerChart := by
 ext x;constructor
 · rintro ⟨⟨⟨⟨b, v⟩, _⟩, d⟩, ⟨h, _⟩⟩
   exact ⟨complexMk x.1.re 0, mem_interval.mpr ⟨⟨by simp; nlinarith, by simp; nlinarith⟩, rfl⟩,
     Prod.ext (Complex.ext rfl (by simp[lowerChart,h])) (by simp [lowerChart,show x.2=0 from d])⟩
 rintro ⟨z, h, rfl⟩
 obtain ⟨⟨m, l⟩, q⟩ := mem_interval.mp h
 simp[mem_zeroSection, lowerChart, LowerSheet, q, boundary, bigon, interior]
 rw[abs_le];exact ⟨m, l⟩

lemma boundary_arcImage :
    Whitney.zeroSection boundary = arcImage upperChart ∪ arcImage lowerChart := by
 rw[←upperSheet_boundary, ←lowerSheet_boundary]
 exact le_antisymm (fun x h => Or.imp (fun i => ⟨h, i⟩) (fun i => ⟨h, i⟩)
     (upper_or_lower_of_boundary h))
    (union_subset inter_subset_left inter_subset_left)

lemma arcImage_vertex {x} (a : x ∈ arcImage upperChart) (b : x ∈ arcImage lowerChart) :
    ∃s, x = vertex s := by
 rw [←upperSheet_boundary] at a;rw [←lowerSheet_boundary] at b
 obtain ⟨t, s⟩ := a.2
 have z := (mem_zeroSection.mp b.1).2
 have r : x.1.re^2 = 1 := (show LowerSheet x from b.2).1.symm.trans t

 rcases le_total x.1.re 0 with h|h
 · exact ⟨false, Prod.ext (Complex.ext (by simp[vertex, side];nlinarith) t) z⟩
 exact ⟨true, Prod.ext (Complex.ext (by simp[vertex, side];nlinarith) t) z⟩

-- Charts with specified axes.
def rootBranch (s : Bool) (z : ℂ) : ℂ := complexMk (side s * Real.sqrt (1-z.re)) z.im

@[simp] lemma rootBranch_zero s : rootBranch s 0 = endpoint s := by simp [rootBranch, endpoint]

lemma rootBranch_regularAt (s) : RegularAt (rootBranch s) 0 := by
 have a:0<1-(0:ℂ).re:= by simp
 refine (show SmoothLeftInverseAt (rootBranch s) (fun z => complexMk (1-z.re^2) z.im) 0 from
    ⟨by unfold rootBranch;fun_prop(disch:=positivity),by fun_prop,?_⟩).immersionAt.regular_of_dim (by simp)
 filter_upwards[((continuous_const.sub Complex.continuous_re).tendsto 0).eventually
        (eventually_ge_nhds a)] with z t
 change 0 ≤ 1-z.re at t
 simp [rootBranch, mul_pow, Real.sq_sqrt t]

def inverseCorner (s) := Prod.map (rootBranch s) (rootBranch s) ∘ normalPair

lemma inverseCorner_regularAt (s) : RegularAt (inverseCorner s) (vertex s) :=
 (normalPair_regularAt s).compWith <| by rw [normalPair_vertex];exact (rootBranch_regularAt s).prodMap (rootBranch_regularAt s)

@[simp] lemma inverseCorner_vertex (s) : inverseCorner s (vertex s) = (endpoint s, endpoint s) := by
  simp [inverseCorner, normalPair, vertex]

private lemma eventual_rootBranch (s) :
     ∀ᶠz in 𝓝 (endpoint s), rootBranch s (complexMk (1-z.re^2) z.im) = z := by
 have l(z:ℂ)(h:0<side s*z.re):complexMk (side s * |z.re|) z.im=z:=
    Complex.ext (by
       simp
       cases s
       · rw[abs_of_neg];simp [side]
         unfold side at h;norm_num at h; linarith
       rw[abs_of_pos];simp[side]; unfold side at h;norm_num at h; linarith)
       rfl

 filter_upwards[((continuous_const.mul Complex.continuous_re).tendsto (endpoint s)).eventually
        (eventually_gt_nhds <| show 0<side s * (endpoint s).re by cases s<;>norm_num [endpoint, side])]
     with z u
 simpa [rootBranch, Real.sqrt_sq_eq_abs] using l z u

lemma inverseCorner_upperChart(s) :
    ∀ᶠz in 𝓝 (endpoint s), inverseCorner s (upperChart (z, 0)) = (z, endpoint s) := by
 filter_upwards [eventual_rootBranch s] with z h
 simp [inverseCorner, upperChart, normalPair, h]

lemma inverseCorner_lowerChart(s) :
    ∀ᶠz in 𝓝 (endpoint s), inverseCorner s (lowerChart (z, 0)) = (endpoint s, z) := by
 filter_upwards [eventual_rootBranch s] with z h
 simp [inverseCorner, lowerChart, normalPair, h]

def modelOrientation : Orientation ComplexPlanePair ComplexPlanePair :=
  (Orientation.std ℂ).prod (.std ℂ)

def reflectReal : ℂ→L[ℝ] ℂ := (-1 : ℝ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

lemma invertible_reflectReal : reflectReal.IsInvertible :=
   invertible_smul (invertible_invertible _) (by norm_num)

lemma detSign_reflectReal : detSign reflectReal = -1 := by
 rw [← detSign_conj]
 unfold detSign
 rw [show reflectReal.det = _ from
    (LinearMap.det_smul (-1 : ℝ)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap)]
 rw[Complex.finrank_real_complex];rw [show (-1 : ℝ)^2 = 1 by norm_num, one_mul]

lemma reflectReal_regularAt x : RegularAt reflectReal x := by
 refine RegularAt.of_invertible (by fun_prop) ?_
 rw[ambientDeriv_lin];exact invertible_reflectReal

lemma localSign_normalPair :
    localSign Whitney.modelOrientation Whitney.modelOrientation normalPair (vertex false) =
      -localSign Whitney.modelOrientation Whitney.modelOrientation normalPair (vertex true) := by
 let m := Prod.map (⇑reflectReal) (@id ℂ)
 have h : (normalPair ∘ m) = normalPair := by
   funext x
   simp [normalPair, m, reflectReal]
 have b:m (vertex false)=vertex true:=by ext <;> simp [m,reflectReal,vertex,side,Complex.ext_iff]
 have t : RegularAt m (vertex false) := (reflectReal_regularAt _).prodMap (RegularAt.id _)
 have c : localSign Whitney.modelOrientation Whitney.modelOrientation m (vertex false) = -1 := by
     have := localSign_prod (.std _) (.std _) (.std _) (.std _)
        (reflectReal_regularAt (vertex false).1) (RegularAt.id (vertex false).2)
     rw[localSign_id, mul_one, localSign_euclideanRetract (reflectReal_regularAt _),
         ambientDeriv_lin, detSign_reflectReal] at this
     exact this
 rw [← h, localSign_compWith Whitney.modelOrientation Whitney.modelOrientation Whitney.modelOrientation t (by rw[b];exact normalPair_regularAt ..), c, b, h, neg_one_mul]

lemma localSign_inverseCorner s :
    localSign Whitney.modelOrientation Whitney.modelOrientation (inverseCorner s) (vertex s) =
      localSign Whitney.modelOrientation Whitney.modelOrientation normalPair (vertex s) := by
  rw [inverseCorner, localSign_compWith Whitney.modelOrientation Whitney.modelOrientation
      Whitney.modelOrientation (normalPair_regularAt s)
     (by rw [normalPair_vertex];exact (rootBranch_regularAt s).prodMap (rootBranch_regularAt s)),normalPair_vertex]
  erw [localSign_prod (.std _) (.std _) (.std _) (.std _) (rootBranch_regularAt s)
      (rootBranch_regularAt s),
     Int.units_mul_self, mul_one]

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

/-! Framed loop around a model bigon. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

/-- Extension of thickening germs at two ends. -/
lemma interpolate_thickened_arc{f : ℂ→M} {i : ComplexPlanePair→M} (p : ∀z ∈ interval,
      ThickeningAt i f z)
   {j : Bool→ComplexPlanePair→M}(h : ∀s, ThickeningAt (j s) f (endpoint s))
   (b : Orientation M ComplexPlanePair)
   (t : localSign Whitney.modelOrientation b (j true) (endpoint true, 0) =
       localSign Whitney.modelOrientation b (j false) (endpoint false, 0)) :
 ∃ k, (∀z ∈ interval, ThickeningAt k f z) ∧
       ∀s, k=ᶠ[𝓝 (endpoint s, 0)] j s := by
  obtain ⟨k, l, m, n⟩ :=
    interpolate_frames_of_localSign isCompact_interval isPreconnected_interval p isCompact_singleton
      isCompact_singleton
     (singleton_subset_iff.mpr (endpoint_interval false)) (singleton_subset_iff.mpr (endpoint_interval true))
     (mem_singleton _) (mem_singleton _)
     (by norm_num [endpoint, side, Complex.ext_iff])
     (HomotopicOn.refl continuousOn_const (fun _ _ => mem_singleton _) |>.congr (fun _ _ => rfl)
       (by simp)) (HomotopicOn.refl continuousOn_const (fun _ _=>mem_singleton _) |>.congr (fun _ _=>rfl)
       (by simp))
     (by simpa using h false) (by simpa using h true)
     Whitney.modelOrientation b t
  exact ⟨k,l,fun | false=>m _ rfl| true=>n _ rfl⟩

lemma extend_corner_thickenings{f : ℂ→M} {i : ComplexPlanePair→M} (p : ∀z ∈ interval,
      ThickeningAt i f z)
   {r q} (a : ∀x : ComplexPlanePair, SmoothInverseAt r q x) (v : ∀s, r (endpoint s, 0) = vertex s)
   {j : Bool→ComplexPlanePair→M}(h : ∀s, ThickeningAt (j s ∘ r) f (endpoint s))
   (b : Orientation M ComplexPlanePair)
   (t : localSign Whitney.modelOrientation b (j true) (vertex true) =
       localSign Whitney.modelOrientation b (j false) (vertex false)) :
  ∃ k, (∀z ∈ interval, ThickeningAt (k ∘ r) f z) ∧ ∀s, k=ᶠ[𝓝 (vertex s)] j s := by
  have u (s) : RegularAt (j s) (vertex s) := by
    rw[←v];exact (h _).regularAt.of_comp_regular (a ..).regularAt
  have w :
      localSign Whitney.modelOrientation b (j true ∘ r) (endpoint true, 0) =
        localSign Whitney.modelOrientation b (j false ∘ r) (endpoint false, 0) := by
     rw[localSign_compWith Whitney.modelOrientation Whitney.modelOrientation b (a _).regularAt
         (v true ▸ u true),
        localSign_compWith Whitney.modelOrientation Whitney.modelOrientation b (a _).regularAt (v false ▸ u false),
        v true, v false, t,
        localSign_constant Whitney.modelOrientation Whitney.modelOrientation isPreconnected_univ (fun _ _ => (a _).regularAt)
           (mem_univ (endpoint true, 0)) (mem_univ (endpoint false, 0))]
  obtain ⟨k, c, e⟩ := interpolate_thickened_arc p h b w
  refine ⟨k ∘ q, fun z w => (c z w).congr ?_, fun s => ?_⟩

  · exact (a _).left.mono fun _ h => congr_arg k h
  rw [←v s]
  have p : Tendsto q (𝓝 (r (endpoint s, 0))) (𝓝 (endpoint s, 0)) :=
     by simpa only [(a (endpoint s,0)).left_apply] using (a (endpoint s,0)).flip.smoothAt.cont.tendsto
  exact (EventuallyEq.comp_tendsto (e s) p).trans
    ((a _).right.mono fun _ h => congr_arg (j s) h)

lemma smoothInverseAt_lowerChart (x) : SmoothInverseAt lowerChart lowerCoords x := by
 simpa using (smoothInverseAt_lowerCoords (lowerChart x)).flip

lemma congr_thickening{f : ℂ→M} {j k : ComplexPlanePair→M} {p q}
   (a : ∀x : ComplexPlanePair, SmoothInverseAt p q x)
   (v : ∀z ∈ interval, ThickeningAt (j ∘ p) f z)
   (e : k =ᶠ[𝓝ˢ (arcImage p)] j) :
     ∀z ∈ interval, ThickeningAt (k ∘ p) f z :=
   fun _ m => (v _ m).congr ((a _).smoothAt.cont.eventually
      (e.filter_mono (nhds_le_nhdsSet <| mem_image_of_mem (fun x:ℂ=>p (x,0)) m)))

structure ThickenedBigon (f g : ℂ→M) (j : ComplexPlanePair→M) : Prop where
 left : ∀z ∈ interval, ThickeningAt (j ∘ upperChart) f z
 right : ∀z ∈ interval, ThickeningAt (j ∘ lowerChart) g z

/-- A thickened bigon with corner charts parametrized by the two transverse sheets. -/
lemma exists_thickenedBigon {f g : ℂ→M} {i l : ComplexPlanePair→M}
  (a : ∀z ∈ interval, ThickeningAt i f z)
  (d : ∀z ∈ interval, ThickeningAt l g z)
  {q : Bool→ComplexPlanePair→M}
  (t : ∀s, RegularAt (q s) (endpoint s, endpoint s) ∧
       (∀z, q s (z, endpoint s) = f z) ∧ ∀z, q s (endpoint s, z) = g z)
  (b : Orientation M ComplexPlanePair)
  (r : localSign Whitney.modelOrientation b (q false) (endpoint false, endpoint false) =
      -localSign Whitney.modelOrientation b (q true) (endpoint true, endpoint true)) :
  ∃j, ThickenedBigon f g j := by
 let n s := q s ∘ inverseCorner s
 have A s : RegularAt (n s) (vertex s) :=
     (inverseCorner_regularAt s).compWith <| by rw[inverseCorner_vertex]; exact (t _).1
 have L s : ThickeningAt (n s ∘ upperChart) f (endpoint s) :=
     ⟨(smoothInverseAt_upperChart _).regularAt.compWith <|by rw[upperChart_endpoint]; exact A s,
       (inverseCorner_upperChart s).mono fun _ e => (congr_arg (q s) e).trans ((t s).2.1 _)⟩

 have R s : ThickeningAt (n s ∘ lowerChart) g (endpoint s) :=
     ⟨(smoothInverseAt_lowerChart _).regularAt.compWith <|by rw[lowerChart_endpoint]; exact A s,
       (inverseCorner_lowerChart s).mono fun _ e => (congr_arg (q s) e).trans ((t s).2.2 _)⟩
 have e(s) :
     localSign Whitney.modelOrientation b (n s) (vertex s) = localSign Whitney.modelOrientation
       Whitney.modelOrientation normalPair (vertex s) * localSign Whitney.modelOrientation b (q s)
       (endpoint s, endpoint s) := by
   unfold n
   rw [localSign_compWith Whitney.modelOrientation Whitney.modelOrientation b
       (inverseCorner_regularAt s) (inverseCorner_vertex s ▸ (t s).1),
         inverseCorner_vertex, localSign_inverseCorner]

 have h :
     localSign Whitney.modelOrientation b (n true) (vertex true) =
       localSign Whitney.modelOrientation b (n false) (vertex false) := by
   rw[e true, e false, localSign_normalPair, r, neg_mul_neg]

 obtain ⟨u, w, U⟩ :=
   extend_corner_thickenings a smoothInverseAt_upperChart upperChart_endpoint L b h
 obtain ⟨v, z, V⟩ :=
   extend_corner_thickenings d smoothInverseAt_lowerChart lowerChart_endpoint R b h
 obtain ⟨k, Ku, Kv⟩ :=
   glue_germs (f := u) (g := v) (isCompact_arcImage smoothInverseAt_upperChart)
     (isCompact_arcImage smoothInverseAt_lowerChart)
     fun x t => by
       obtain ⟨s, rfl⟩ := arcImage_vertex t.1 t.2
       exact (U _).trans (V s).symm
 exact ⟨_, congr_thickening smoothInverseAt_upperChart w Ku,
     congr_thickening smoothInverseAt_lowerChart z Kv⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

def ParametrizesSheet(f : ℂ→M) (A : Set M) : Prop :=
   ∀x, f x ∈ A ∧ ∀U∈𝓝 x, ∀ᶠv in 𝓝 (f x), v ∈ A→v ∈ f '' U

variable {N : Type} {A B D : Set M} {f g : ℂ→M} {i j : ComplexPlanePair→M}

lemma ParametrizesSheet.near (a : ParametrizesSheet f A) {x} (t : ThickeningAt i f x) :
   ∀ᶠv in 𝓝 (x, 0), i v ∈ A ↔ v.2 = 0 := by

 obtain ⟨_, r⟩ := t.regularAt.smoothInverseAt
 have b := ((a x).2 _
     (t.eventually.and ((continuousAt_id.prodMk_nhds continuousAt_const).eventually r.left)))

 filter_upwards [r.left, t.regularAt.smoothAt.cont.eventually
    (t.apply_zero.symm ▸ b), continuousAt_fst.eventually t.eventually] with z h c m
 constructor
 · intro e
   obtain ⟨y, ⟨u, v⟩, l⟩ := c e
   simp only [comp_apply, id_eq] at h v
   rw [←h, ← l, ←u.apply_zero, v]
 · intro e
   rw [show i z = f z.1 by rw[←m.apply_zero, e.symm]];exact (a _).1

lemma ThickenedBigon.upper_eq (a : ThickenedBigon f g j) {x} (v : x ∈ interval) :
    j (upperChart (x, 0)) = f x :=
  (a.left _ v).apply_zero

lemma ThickenedBigon.lower_eq (a : ThickenedBigon f g j) {x} (v : x ∈ interval) :
    j (lowerChart (x, 0)) = g x :=
  (a.right _ v).apply_zero

lemma ThickenedBigon.left_endpoint (a : ThickenedBigon f g j) (s) :
    f (endpoint s) = j (vertex s) := by
  rw [←a.upper_eq (endpoint_interval s), upperChart_endpoint]

lemma ThickenedBigon.right_endpoint (a : ThickenedBigon f g j) (s) :
    g (endpoint s) = j (vertex s) := by
  rw [←a.lower_eq (endpoint_interval s), lowerChart_endpoint]

lemma ThickenedBigon.lifts_left (c : ThickenedBigon f g j) (a : ParametrizesSheet f A) {z}
  (e : z ∈ arcImage upperChart) : ∀ᶠx in 𝓝 z, j x ∈ A ↔ UpperSheet x := by
 obtain ⟨x, h, rfl⟩ := e
 have r := a.near (c.left _ h)
 have m : ContinuousAt upperCoords (upperChart (x, 0)) := (smoothAt_upperCoords _).cont
 filter_upwards[m.eventually (by simpa using r)] with x s
 rw [← upperChart_upperCoords x, upperSheet_upperChart];exact s

lemma ThickenedBigon.lifts_right (c : ThickenedBigon f g j) (a : ParametrizesSheet g A) {z}
  (e : z ∈ arcImage lowerChart) : ∀ᶠx in 𝓝 z, j x ∈ A ↔ LowerSheet x := by
 obtain ⟨x, h, rfl⟩ := e
 have r := a.near (c.right _ h)
 have m : ContinuousAt lowerCoords (lowerChart (x, 0)) := (smoothAt_lowerCoords _).cont
 filter_upwards[m.eventually (by simpa using r)] with x s
 rw [← lowerChart_lowerCoords x, lowerSheet_lowerChart];exact s

lemma ThickenedBigon.regular_boundary (c : ThickenedBigon f g j) {x}
    (m : x ∈ Whitney.zeroSection boundary) :
    RegularAt j x := by
 rw [boundary_arcImage] at m
 rcases m with (⟨_,a,rfl⟩|⟨_,d,rfl⟩)
 · exact (c.left _ a).regularAt.of_comp_regular (smoothInverseAt_upperChart _).regularAt
 exact (c.right _ d).regularAt.of_comp_regular (smoothInverseAt_lowerChart _).regularAt

structure SheetArc (A B D : Set M) (f : ℂ→M) : Prop where
  on_sheet : ParametrizesSheet f A
  meets_at_tips : ∀x ∈ interval, f x ∈ B → ∃s, x = endpoint s
  avoids : ∀x ∈ interval, f x ∉ D

lemma upperSheet_closed:IsClosed {z|UpperSheet z}:=by
 rw [show UpperSheet = (fun x => (upperCoords x).2 = 0) from funext (fun x => propext (by nth_rw 1[← upperChart_upperCoords x];exact upperSheet_upperChart))]
 exact isClosed_eq ((continuous_iff_continuousAt.mpr fun x => (smoothAt_upperCoords x).cont).snd)
    continuous_const

lemma lowerSheet_closed:IsClosed {z|LowerSheet z}:= by
 rw [show LowerSheet = (fun x => (lowerCoords x).2 = 0) from funext
     (fun x => propext lowerSheet_iff)]
 exact isClosed_eq cont_lowerCoords.snd continuous_const

lemma ThickenedBigon.eventually_adapted (c : ThickenedBigon f g j) (u : IsClosed A) (v : IsClosed B)
    (w : IsClosed D)
  (a : SheetArc A B D f)(b : SheetArc B A D g) : ∀ᶠx in 𝓝ˢ (Whitney.zeroSection boundary),
    IdentifiesSheets A B D j x := by

 rw[eventually_nhdsSet_iff_forall]
 intro x r
 have d : ContinuousAt j x := (c.regular_boundary r).smoothAt.cont
 apply Eventually.and
 · by_cases h : UpperSheet x
   · exact c.lifts_left a.on_sheet (by rw[←upperSheet_boundary];exact ⟨r, h⟩)
   have m : j x ∉ A := by
     intro k
     rw[boundary_arcImage, mem_union] at r
     rcases r with (i|⟨y,m,rfl⟩)
     · rw [←upperSheet_boundary] at i;exact h i.2
     obtain ⟨s, rfl⟩ := b.meets_at_tips _ m (c.lower_eq m ▸ k)
     simp only [lowerChart_endpoint] at h
     exact h (vertex_mem _).2.1
   filter_upwards [upperSheet_closed.isOpen_compl.eventually_mem h,
        d.eventually (u.isOpen_compl.eventually_mem m)] with z g k using iff_of_false k g
 apply Eventually.and
 · by_cases h : LowerSheet x
   · exact c.lifts_right b.on_sheet (by rw[←lowerSheet_boundary];exact ⟨r, h⟩)
   have m : j x ∉ B := by
     intro k
     rw[boundary_arcImage, mem_union] at r
     rcases r with (⟨y,m,rfl⟩|i)
     · obtain ⟨s, rfl⟩ := a.meets_at_tips _ m (c.upper_eq m ▸ k)
       simp only [upperChart_endpoint] at h
       exact h (vertex_mem _).2.2
     rw [←lowerSheet_boundary] at i;exact h i.2
   filter_upwards [lowerSheet_closed.isOpen_compl.eventually_mem h,
        d.eventually (v.isOpen_compl.eventually_mem m)] with z g k using iff_of_false k g

 refine d.eventually (w.isOpen_compl.eventually_mem ?_)
 rw [boundary_arcImage] at r
 rcases r with (⟨_,h,rfl⟩|⟨_,h,rfl⟩)
 · exact (c.upper_eq h).symm ▸ a.avoids _ h
 exact (c.lower_eq h).symm ▸ b.avoids _ h

variable {F G : N→ℂ→M} {J : N→ComplexPlanePair→M}

structure DisjointSheetArcs (A B D : Set M) (F : N→ℂ→M) : Prop where
 arcs : ∀n, SheetArc A B D (F n)
 disjoint : ∀{x}, x ∈ interval→∀{y}, y ∈ interval→∀{n m}, F n x = F m y → n = m ∧ x = y

lemma common_vertex {x y : ℂ} (l : x ∈ interval) (r : y ∈ interval)
   {n m : N} (h : DisjointSheetArcs A B D F)(t : DisjointSheetArcs B A D G)(c : ∀n,
       ThickenedBigon (F n) (G n) (J n))
   (e : J n (upperChart (x, 0)) = J m (lowerChart (y, 0))) :
    n = m ∧ upperChart (x, 0) = lowerChart (y, 0) := by
  rw [(c n).upper_eq l, (c m).lower_eq r] at e
  obtain ⟨s, rfl⟩ := (t.arcs m).meets_at_tips _ r (e ▸ ((h.arcs n).on_sheet x).1)
  obtain ⟨rfl,rfl⟩:= h.disjoint l (endpoint_interval s) (e.trans <| (c m).right_endpoint s|>.trans ((c m).left_endpoint s).symm)
  simp [upperChart_endpoint, lowerChart_endpoint]

lemma bigonCharts (c : ∀n, ThickenedBigon (F n) (G n) (J n)) (u : IsClosed A) (v : IsClosed B)
    (w : IsClosed D)
  (h : DisjointSheetArcs A B D F)(t : DisjointSheetArcs B A D G)
  (full : A∩B ⊆ D ∪ ⋃n, range (F n ∘ endpoint)) :
  BigonCharts A B D J := by
  have m(n n' : N)(x y)(d : x ∈ Whitney.zeroSection boundary)(f : y ∈
        Whitney.zeroSection boundary)(e : J n x = J n' y) :
      n = n' ∧ x = y := by
    rw [boundary_arcImage] at d f
    rcases d with (⟨x,z,rfl⟩|⟨x,z,rfl⟩)<;> rcases f with (⟨y,q,rfl⟩|⟨y,q,rfl⟩)
    · obtain ⟨rfl,rfl⟩:=h.disjoint z q <| ((c n).upper_eq z).symm.trans (e.trans <| (c n').upper_eq q)
      simp
    · exact common_vertex z q h t c e
    · exact (common_vertex q z h t c e.symm).imp Eq.symm Eq.symm
    obtain ⟨rfl,rfl⟩:=t.disjoint z q <| ((c n).lower_eq z).symm.trans (e.trans <| (c n').lower_eq q)
    simp
  have a (n : N) : InjectiveRegularOn (J n) (Whitney.zeroSection boundary) :=
     ⟨fun _ e => (c _).regular_boundary e, fun _ i _ j b => (m _ _ _ _ i j b).2⟩

  refine ⟨⟨fun _ => (a _).injectiveLocalHomeoOn, fun _ => (c _).eventually_adapted u v w (h.arcs _)
        (t.arcs _),
      fun _ _ z => disjoint_left.mpr ?_, ?_⟩, a⟩
  · rintro _ ⟨x, p, rfl⟩ ⟨y, j, e⟩
    exact z (m _ _ x y p j e.symm).1
  simpa only [show ∀n, F n ∘ endpoint = J n ∘ vertex from
     fun n => funext (fun s => (c _).left_endpoint s)] using full

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney
