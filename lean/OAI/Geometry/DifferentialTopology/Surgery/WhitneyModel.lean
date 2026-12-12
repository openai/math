import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.Geometry.DifferentialTopology.Surgery.SurfaceLoops

/-!
Give explicit coordinates for a Whitney bigon and its collars. A localized rotation adjusts the
normal directions along its boundary.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def bigon : Set ℂ:= {z|z.re^2≤z.im ∧ z.im≤1}

def interior : Set ℂ:= {z|z.re^2<z.im ∧ z.im<1}

def boundary := bigon\interior

def zeroSection (s : Set ℂ) : Set ComplexPlanePair := s ×ˢ {0}

def UpperSheet (z : ComplexPlanePair) : Prop := z.1.im = 1 ∧ z.2.im = 0

def LowerSheet (z : ComplexPlanePair) : Prop := z.1.im = z.1.re^2 ∧ z.2.re = 0

def side : Bool→ℝ
 | false=> -1
 | true=>1

@[simp] lemma pow_side (s) : side s ^2 = 1 := by cases s<;>simp[side]

def vertex (s : Bool) : ComplexPlanePair := (complexMk (side s) 1, 0)

lemma isOpen_interior : IsOpen interior :=
  (isOpen_lt (Complex.continuous_re.pow _) Complex.continuous_im).inter
 (isOpen_lt Complex.continuous_im continuous_const)

lemma interior_bigon : interior ⊆ bigon := fun _ e => ⟨e.1.le, e.2.le⟩

lemma mem_zeroSection{x : ComplexPlanePair} {s : Set ℂ} :
    x ∈ Whitney.zeroSection s ↔ x.1 ∈ s ∧ x.2 = 0 := Iff.rfl

lemma boundary_sub : Whitney.zeroSection boundary ⊆ Whitney.zeroSection bigon :=
  prod_mono sdiff_subset Subset.rfl

lemma vertex_mem (s) :
    vertex s ∈ Whitney.zeroSection boundary ∧ UpperSheet (vertex s) ∧ LowerSheet (vertex s) := by
 simp [mem_zeroSection, vertex, bigon, interior, boundary, UpperSheet, LowerSheet]

def supportRegion (ε:ℝ):Set ComplexPlanePair:={z| z.1.re^2≤1+ε∧z.1.im∈Icc (z.1.re^2-ε) (1+2*ε)∧ ‖z.2‖≤ε}

lemma supportRegion_closed : IsClosed {p:ℝ×ComplexPlanePair|p.2∈supportRegion p.1}:=by
  exact IsClosed.inter (isClosed_le (f := fun p : ℝ×ComplexPlanePair => p.2.1.re^2) (by fun_prop)
       (g:=fun p:ℝ×ComplexPlanePair=> 1+p.1) (by fun_prop))
    (.inter (.inter (isClosed_le (f := fun p : ℝ×ComplexPlanePair => p.2.1.re^2-p.1) (by fun_prop)
      (g:=fun p:ℝ×ComplexPlanePair=>p.2.1.im) (by fun_prop))
        (isClosed_le (g:=fun p:ℝ×ComplexPlanePair=> 1+2*p.1) (f:=fun p:ℝ×ComplexPlanePair=>p.2.1.im) (by fun_prop) (by fun_prop)))
      (isClosed_le (f:=fun p:ℝ×ComplexPlanePair=> ‖p.2.2‖) (by fun_prop) continuous_fst))

lemma supportRegion_zero : supportRegion 0 = Whitney.zeroSection bigon := by
 ext
 simp [mem_zeroSection, bigon, supportRegion]
 intros; rw [abs_le]; constructor <;> nlinarith

lemma supportRegion_bound {ε} (h : ε ≤ 1) :
    supportRegion ε ⊆ closedBall (0 : ComplexPlanePair) 6 := by
 rintro z ⟨a, ⟨l, r⟩, v⟩
 rw[mem_closedBall_zero_iff, Prod.norm_def]
 have u:|z.1.re|≤2:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩
 have w:|z.1.im|≤4:=abs_le.mpr ⟨by nlinarith,by linarith⟩
 exact max_le ((z.1.norm_le_abs_re_add_abs_im).trans <| by linarith) (by linarith)

lemma isCompact_supportRegion {ε} (h : ε ≤ 1) : IsCompact (supportRegion ε) :=
  (isCompact_closedBall ..).of_isClosed_subset
 (supportRegion_closed.preimage <| continuous_const.prodMk continuous_id) (supportRegion_bound h)

lemma isCompact_bigon : IsCompact (Whitney.zeroSection bigon) :=
  supportRegion_zero ▸ isCompact_supportRegion (by norm_num : (0 : ℝ) ≤ 1)

lemma isCompact_boundary : IsCompact (Whitney.zeroSection boundary) := by
 have :=
   isCompact_bigon.inter_right ((isOpen_interior.preimage (continuous_fst (Y := ℂ))).isClosed_compl)
 rwa[show Whitney.zeroSection boundary = Whitney.zeroSection bigon∩(Prod.fst ⁻¹' interior)ᶜ by ext x;simp[mem_zeroSection, boundary];tauto]

lemma supportRegion_small {U} (h : U∈𝓝ˢ (Whitney.zeroSection bigon)) :
    ∀ᶠr in 𝓝 (0 : ℝ), supportRegion r ⊆ U := by
 have k : ∀ᶠr : ℝ in 𝓝 0, ∀x ∈ closedBall (0 : ComplexPlanePair) 6, x ∈ supportRegion r→x ∈ U :=
   (OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_closedBall ..)) fun x _ => by
    by_cases w : x ∈ supportRegion 0
    · rw [supportRegion_zero] at w
      filter_upwards [continuousAt_snd.eventually (show U∈𝓝 ((0 : ℝ), x).2 from nhds_le_nhdsSet w
            h)]
        with _ v using fun _ => v
    exact (supportRegion_closed.isOpen_compl.eventually_mem (x := (0, x)) w).mono fun _ e
      m => (e m).elim
 filter_upwards[k, eventually_le_nhds zero_lt_one] with r m b using fun _ v => m _
   (supportRegion_bound b v) v

def cutoffParabola (ε t : ℝ) := max 0 (1+ε-t^2)

def liftAmount (ε t : ℝ) (z : ℂ) := cutoffParabola ε t * max 0 (1-‖z‖/ε)

def liftHeight (ε t:ℝ)(z:ℂ)(s:ℝ):=max s <|min
   (s+liftAmount ε t z + (liftAmount ε t z/ε)*(s-t^2))
   (s+liftAmount ε t z - (liftAmount ε t z/(ε+cutoffParabola ε t))*(s-t^2))

variable {ε : ℝ}

lemma lt_liftAmount (t z) (p : 0 < ε) :
    0 ≤ liftAmount ε t z ∧ liftAmount ε t z < ε+cutoffParabola ε t := by
 have w : 0 ≤ cutoffParabola ε t := le_max_left ..
 have v:max 0 (1-‖z‖/ε)≤1:=max_le zero_le_one <|sub_le_self _ (by positivity)
 exact ⟨mul_nonneg w (le_max_left ..), lt_of_le_of_lt
   ((mul_le_mul_of_nonneg_left v w).trans_eq <| mul_one _)
   (lt_add_of_pos_left _ p)⟩

lemma strictMono_liftHeight (p : 0 < ε) (t z) : StrictMono (liftHeight ε t z) := by
 obtain ⟨a, b⟩ := lt_liftAmount t z p
 have u := div_nonneg a p.le
 have w : liftAmount ε t z/(ε+cutoffParabola ε t) < 1 := (div_lt_one (a.trans_lt b)).mpr b
 intro _ _ h
 exact max_lt_max h (min_lt_min (by nlinarith) (by nlinarith))

def pushAcross (ε : ℝ) (x : ComplexPlanePair) : ComplexPlanePair :=
  (complexMk x.1.re (liftHeight ε x.1.re x.2 x.1.im), x.2)

lemma continuous_pushAcross (p : 0 < ε) : Continuous (pushAcross ε) := by
 have i (x):ε+max 0 (1+ε-x^2)≠0:=ne_of_gt <| add_pos_of_pos_of_nonneg p (le_max_left ..)
 unfold pushAcross liftHeight liftAmount cutoffParabola complexMk
 fun_prop (disch := simp[i])

lemma pushAcross_invertiblesFixing {z} (p : 0 < ε) (h : z ∉ supportRegion ε) :
   pushAcross ε z = z := by

 suffices liftHeight ε z.1.re z.2 z.1.im=z.1.im by simp [pushAcross,this]
 by_cases k : liftAmount ε z.1.re z.2 = 0
 · simp [liftHeight, k]
 have a : z.1.re^2 < 1+ε := by
    contrapose! k; unfold liftAmount cutoffParabola;rw [max_eq_left (by linarith), zero_mul]
 have b : ‖z.2‖ ≤ ε := by
    contrapose! k
    unfold liftAmount; rw[max_eq_left, mul_zero]
    exact sub_nonpos.mpr ((one_le_div₀ p).mpr k.le)
 refine max_eq_left ?_
 obtain ⟨d, e⟩ := lt_liftAmount z.1.re z.2 p

 by_cases u : z.1.im < z.1.re^2-ε
 · exact min_le_of_left_le <| by
       nlinarith [div_mul_cancel₀ (liftAmount ε z.1.re z.2) p.ne',
                  mul_le_mul_of_nonneg_left u.le (div_nonneg d p.le)]
 have v : 1+2*ε < z.1.im := lt_of_not_ge fun w => h ⟨a.le, ⟨not_lt.mp u, w⟩, b⟩
 apply min_le_of_right_le
 nlinarith [div_mul_cancel₀ (liftAmount ε z.1.re z.2) (d.trans_lt e).ne',
    mul_le_mul_of_nonneg_left
      (show ε+cutoffParabola ε z.1.re ≤ z.1.im-z.1.re^2 by rw[cutoffParabola, max_eq_right (by linarith)];linarith)
      (div_nonneg d (d.trans e.le))]

lemma pushAcross_bij (p : 0 < ε) : Bijective (pushAcross ε) := by
 constructor
 · intro x y e
   have b := congr_arg Prod.snd e
   change x.2 = y.2 at b
   have c := congr_arg (Complex.re ∘ Prod.fst) e
   change x.1.re = y.1.re at c
   exact Prod.ext (Complex.ext c <| (strictMono_liftHeight p x.1.re x.2).injective
    ((show liftHeight ε x.1.re x.2 x.1.im = liftHeight ε y.1.re y.2 y.1.im from
          congr_arg (Complex.im ∘ Prod.fst) e).trans (by rw [b,c]))) b
 intro z

 let g (s : ℝ) : ComplexPlanePair := (complexMk z.1.re s, z.2)
 let a := min z.1.im (-(ε+1))
 let b := max z.1.im (2+2*ε)
 have : g a ∉ supportRegion ε := fun h => by
   have := h.2.1.1
   change z.1.re^2-ε ≤ min z.1.im (-(ε+1)) at this
   nlinarith [min_le_right z.1.im (-(ε+1))]
 have v : g b ∉ supportRegion ε := fun h => by
   have : b ≤ 1+2*ε := h.2.1.2
   exact (not_le.mpr (by linarith : 1+2*ε < 2+2*ε)
      ((le_max_right ..).trans this))
 have c : Continuous (fun s => (pushAcross ε (g s)).1.im) := Complex.continuous_im.comp
    (continuous_fst.comp <| (continuous_pushAcross p).comp (by unfold g complexMk;fun_prop))
 obtain ⟨r, e⟩ := intermediate_value_univ a b c
   (show z.1.im ∈ _ by rw[pushAcross_invertiblesFixing p this, pushAcross_invertiblesFixing p v];exact ⟨min_le_left .., le_max_left ..⟩)
 exact ⟨g r, Prod.ext (Complex.ext (z := (pushAcross ε (g r)).1) (w := z.1) rfl e) rfl⟩

lemma pushAcross_separates {z} (p : 0 < ε) (b : LowerSheet z):¬ UpperSheet (pushAcross ε z) := by
 rintro ⟨a, w⟩
 have v : z.2 = 0 := Complex.ext b.2 w
 have h : 1 < liftHeight ε z.1.re z.2 z.1.im := by
   simp only [v, b.1, liftHeight, liftAmount, cutoffParabola, norm_zero, zero_div, sub_zero,
       sub_self, mul_zero]
   rw[max_eq_right (zero_le_one), mul_one, add_zero, min_self]
   exact lt_max_of_lt_right (by linarith [le_max_right 0 (1+ε-z.1.re^2)])
 exact h.ne a.symm

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

/-! Diffeomorphism of the plane onto the open lens, product over its first coordinate. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def sigmoid (x : ℝ) := Real.exp x / (1+Real.exp x)

def logit (x : ℝ) := Real.log (x/(1-x))

@[simp] lemma logit_sigmoid(x) : logit (sigmoid x) = x := by
 unfold logit sigmoid
 rw[show _/(1- _) = Real.exp x by field_simp;ring, Real.log_exp]

lemma sigmoid_logit{x : ℝ} (h : x ∈ Ioo 0 1) : sigmoid (logit x) = x := by
 unfold sigmoid logit
 have v : 0 < 1-x := sub_pos.mpr h.2
 rw[Real.exp_log (div_pos h.1 v)]
 field_simp
 ring

lemma sigmoid_mem(x) : sigmoid x ∈ Ioo 0 1 :=
 ⟨by unfold sigmoid;positivity,(div_lt_one (by positivity)).mpr <|lt_add_of_pos_left _ one_pos⟩

@[simp] lemma sigmoid_zero : sigmoid 0 = 1/2 := by unfold sigmoid;norm_num

@[fun_prop] lemma smoothAt_sigmoid (x) : SmoothAt sigmoid x :=
  SmoothAt.of_contDiff (by unfold sigmoid;fun_prop (disch := intros;positivity))

@[fun_prop] lemma smoothAt_logit {x} (h : x ∈ Ioo 0 1) : SmoothAt logit x :=
  smoothAt_euclidean_iff.mpr
   ((isOpen_Ioo.eventually_mem h).mono fun z ht => by
      have p := sub_pos.mpr ht.2
      have := ht.1
      unfold logit;fun_prop (disch := positivity))

def sigmoidSymm(x : ℝ) := 2*sigmoid x-1

def intervalLogit(t : ℝ) := logit ((1+t)/2)

@[simp] lemma sigmoidSymm_zero : sigmoidSymm 0 = 0 := by simp [sigmoidSymm]

lemma sigmoidSymm_sq_lt_one(x) : sigmoidSymm x ^2 < 1 := by
 have i := sigmoid_mem x
 unfold sigmoidSymm; nlinarith [i.1, i.2]

lemma sigmoidSymm_rootBranch{t} (h : t^2 < 1) : sigmoidSymm (intervalLogit t) = t := by
 unfold sigmoidSymm intervalLogit;rw[sigmoid_logit ⟨by nlinarith, by nlinarith⟩];ring

@[simp] lemma rootBranch_sigmoidSymm(x) : intervalLogit (sigmoidSymm x) = x := by
  simp [intervalLogit, sigmoidSymm]

def relativeHeight (z : ℂ) := (z.im-z.re^2)/(1-z.re^2)

def bigonParam (x : ℂ) :=
  complexMk (sigmoidSymm x.re) ((sigmoidSymm x.re)^2+(1-(sigmoidSymm x.re)^2)*sigmoid x.im)

def bigonCoords (z : ℂ) := complexMk (intervalLogit z.re) (logit (relativeHeight z))

lemma relativeHeight_in {z} (h : z ∈ interior) : relativeHeight z ∈ Ioo 0 1 := by
 obtain ⟨a, b⟩ := h
 have v := sub_pos.mpr (a.trans b)
 exact ⟨div_pos (sub_pos.mpr a) v, (div_lt_one v).mpr (by linarith)⟩

lemma bigonParam_in(x) : bigonParam x ∈ interior := by
 simp only [bigonParam, interior, mem_ofPred_eq, complexMk_im, complexMk_re]
 have h := sigmoid_mem x.im
 constructor
 · exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr (sigmoidSymm_sq_lt_one _)) h.1)
 have := mul_lt_mul_of_pos_left h.2 (sub_pos.mpr (sigmoidSymm_sq_lt_one x.re));linarith

@[simp] lemma relativeHeight_bigonParam(x) : relativeHeight (bigonParam x) = sigmoid x.im := by

 simp [relativeHeight, bigonParam, mul_div_cancel_left₀ _
     (sub_pos.mpr (sigmoidSymm_sq_lt_one x.re)).ne']

@[simp] lemma bigonCoords_bigonParam(x) : bigonCoords (bigonParam x) = x := by
 simp only [bigonCoords, relativeHeight_bigonParam, logit_sigmoid]
 simp [bigonParam]

lemma bigonParam_bigonCoords {z} (h : z ∈ interior) : bigonParam (bigonCoords z) = z := by
 have l := h.1.trans h.2
 apply Complex.ext
 · simp [bigonParam, bigonCoords, sigmoidSymm_rootBranch l]
 simp [bigonParam, bigonCoords, sigmoidSymm_rootBranch l, sigmoid_logit (relativeHeight_in h)]
 unfold relativeHeight
 have := sub_pos.mpr l
 field_simp
 ring

@[fun_prop] lemma smoothAt_sigmoidSymm(x) : SmoothAt sigmoidSymm x := by unfold sigmoidSymm;fun_prop

@[fun_prop] lemma smoothAt_bigonParam(x) : SmoothAt bigonParam x := by unfold bigonParam;fun_prop

lemma smoothAt_intervalLogit{t} (h : t^2 < 1) : SmoothAt intervalLogit t :=
   (SmoothAt.compWith (f:=fun t=>(1+t)/2) (by fun_prop (disch:=norm_num)) <|
         smoothAt_logit (show (1+t)/2∈Ioo 0 1 from ⟨by nlinarith,by nlinarith⟩))

@[fun_prop] lemma smoothAt_bigonCoords{z} (h : z ∈ interior) : SmoothAt bigonCoords z := by
 have v : SmoothAt relativeHeight z := by
   have : 1-z.re^2 ≠ 0 := (sub_pos.mpr (h.1.trans h.2)).ne'
   unfold relativeHeight
   fun_prop (disch := assumption)
 exact smoothAt_complexMk ((show SmoothAt Complex.re z by fun_prop).compWith
     (smoothAt_intervalLogit (h.1.trans h.2)))
       (v.compWith (smoothAt_logit (relativeHeight_in h)))

lemma injectiveRegularOn_bigonParam(K) : InjectiveRegularOn bigonParam K :=
 ⟨fun x _ => SmoothLeftInverseAt.immersionAt (g := bigonCoords) (f := bigonParam) (x := x)
     ⟨smoothAt_bigonParam _, smoothAt_bigonCoords (bigonParam_in _),

   Eventually.of_forall bigonCoords_bigonParam⟩|>.regular_of_dim (by simp),
  (show LeftInverse bigonCoords bigonParam from bigonCoords_bigonParam).injective.injOn⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

/-! Collars approaching the boundary of the bigon. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def truncatedBigon (r:ℝ):Set ComplexPlanePair:=Whitney.zeroSection (bigon \ {x|x∈interior ∧ ‖bigonCoords x‖<r})

variable {r : ℝ}

lemma truncatedBigon_sub : truncatedBigon r ⊆ Whitney.zeroSection bigon :=
  prod_mono sdiff_subset Subset.rfl

lemma boundary_truncatedBigon : Whitney.zeroSection boundary ⊆ truncatedBigon r :=
  prod_mono (sdiff_subset_sdiff Subset.rfl (fun _ x => x.1)) Subset.rfl

lemma isOpen_inner_disk (r:ℝ):IsOpen {x|x∈interior ∧ ‖bigonCoords x‖<r}:=by
 exact isOpen_iff_mem_nhds.mpr (fun _ h => inter_mem
  (isOpen_interior.mem_nhds h.1) (((smoothAt_bigonCoords h.1).cont.norm).eventually <| gt_mem_nhds h.2))

lemma isCompact_truncatedBigon(r) : IsCompact (truncatedBigon r) := by
 suffices truncatedBigon r=Whitney.zeroSection bigon\Prod.fst ⁻¹' {x|x∈interior ∧ ‖bigonCoords x‖<r} by
   rw[this]; exact isCompact_bigon.inter_right ((isOpen_inner_disk r).preimage continuous_fst).isClosed_compl
 ext
 simp[mem_zeroSection, truncatedBigon];tauto

lemma truncatedBigon_subset_nhds {U} (v : U∈𝓝ˢ (Whitney.zeroSection boundary)) :
    ∀ᶠr : ℝ in atTop, truncatedBigon r ⊆ U := by
 obtain ⟨V, o, e, b⟩ := mem_nhdsSet_iff_exists.mp v
 have j : ∀z ∈ (Whitney.zeroSection bigon ∩ Vᶜ), z.1 ∈ interior := by
   rintro _ ⟨⟨u, w⟩, p⟩
   exact by_contra fun q=>p <|e ⟨⟨u,q⟩,w⟩
 obtain ⟨a, h⟩ := (isCompact_bigon.inter_right o.isClosed_compl).exists_bound_of_continuousOn
   (f := bigonCoords ∘ Prod.fst) (fun _ l => ((smoothAt_bigonCoords (j _ l)).cont.comp continuousAt_fst).continuousWithinAt)
 exact (eventually_gt_atTop a).mono fun _ w=>fun z x=>b <|by_contra fun q=>
   let v := And.intro (truncatedBigon_sub x) (show z ∈ Vᶜ from q)
   x.1.2 ⟨j _ v, (h _ v).trans_lt w⟩

def collarChart (r : ℝ) : ChartMap := Prod.map bigonParam id ∘ scaleBase r

def collarCoords (r : ℝ) : ChartMap := scaleBase r⁻¹ ∘ Prod.map bigonCoords id

variable {x : ComplexPlanePair}

lemma collarChart_fst_mem(x) : (collarChart r x).1 ∈ interior := bigonParam_in _

@[simp] lemma bigonCoords_collarChart(x) : bigonCoords (collarChart r x).1 = r • x.1 :=
  bigonCoords_bigonParam _

lemma collarCoords_collarChart(p : 0 < r) (x) : collarCoords r (collarChart r x) = x := by

 refine Prod.ext ?_ rfl
 change r⁻¹ • bigonCoords (collarChart r x).1 = _
 rw[bigonCoords_collarChart, inv_smul_smul₀ p.ne']

lemma collarChart_collarCoords(p : 0 < r) (h : x.1 ∈ interior) :
    collarChart r (collarCoords r x) = x := by
 refine Prod.ext ?_ rfl
 change bigonParam (r • r⁻¹ • bigonCoords x.1) = _
 rw [smul_inv_smul₀ p.ne', bigonParam_bigonCoords h]

lemma injectiveRegularOn_collarChart(p : 0 < r) (K) : InjectiveRegularOn (collarChart r) K :=
 InjectiveRegularOn.compWith (f := scaleBase r) ⟨fun _ _ => scaleBase_regularAt p.ne' _,
     (scaleBase_invertible p.ne').injective.injOn⟩
   ((injectiveRegularOn_bigonParam univ).prodMap (InjectiveRegularOn.id univ))
     (fun _ _ => ⟨trivial, trivial⟩)

lemma smoothInverseAt_collarChart(p : 0 < r) (x) :
    SmoothInverseAt (collarChart r) (collarCoords r) x := by
 exact ⟨⟨(injectiveRegularOn_collarChart p univ).smoothAt _ trivial, by
     have := collarChart_fst_mem (r := r) x
     exact (show SmoothAt (Prod.map bigonCoords id) _ by change SmoothAt (fun x : ComplexPlanePair => (bigonCoords x.1, x.2)) _; fun_prop (disch := assumption)).compWith (SmoothAt.lin _ _),
   Eventually.of_forall <| collarCoords_collarChart p⟩,
   Eventually.mono ((isOpen_interior.preimage continuous_fst).eventually_mem
     (x := collarChart r x) (collarChart_fst_mem _)) (fun _ => collarChart_collarCoords p)⟩

lemma collarChart_truncatedBigon(p : 0 < r) :
    collarChart r x ∈ truncatedBigon r ↔ 1 ≤ ‖x.1‖ ∧ x.2 = 0 := by
   simp [truncatedBigon, mem_zeroSection, interior_bigon (collarChart_fst_mem _),
       collarChart_fst_mem,
      abs_of_pos p, le_mul_iff_one_le_right p]
   exact fun _ => Iff.rfl

lemma boundary_iff{x : ComplexPlanePair} (w : x ∈ truncatedBigon r) :
    x ∈ Whitney.zeroSection boundary ↔ x.1 ∉ interior := ⟨fun y => y.1.2,
        fun h => ⟨⟨w.1.1, h⟩, w.2⟩⟩

lemma collarChart_side(p : 0 < r) :
    MapsTo (collarChart r) rootCircle (truncatedBigon r) := fun _ x =>
    (collarChart_truncatedBigon p).mpr ⟨(rootCircle_iff.mp x).1.ge, (rootCircle_iff.mp x).2⟩

lemma collarChart_bigon(p : 0 < r) :
    truncatedBigon r ∪ collarChart r '' Surgery.zeroSection closedUnitDisk =
      Whitney.zeroSection bigon := by
 apply Subset.antisymm
 · exact union_subset truncatedBigon_sub (image_subset_iff.mpr fun _ x =>
     ⟨interior_bigon (collarChart_fst_mem _), x.2⟩)
 intro x h
 by_cases b : x ∈ truncatedBigon r
 · exact .inl b
 have w:x.1∈interior:=by_contra fun e=>b (boundary_truncatedBigon <| ⟨⟨h.1,e⟩,h.2⟩)
 have j := collarChart_collarCoords p w
 rw [←j, collarChart_truncatedBigon p] at b
 have v : (collarCoords r x).2 = 0 := h.2
 exact .inr ⟨_, ⟨mem_closedUnitDisk.mpr (le_of_not_ge fun e => b ⟨e, v⟩), v⟩, j⟩

def openCollar (r : ℝ) := truncatedBigon r\Whitney.zeroSection boundary

lemma openCollar_eq(p : 0 < r) :
     openCollar r=collarChart r '' Whitney.zeroSection {x|1≤‖x‖}:=by

  apply Subset.antisymm
  · intro x h
    have w := collarChart_collarCoords p (by_contra fun q => h.2 ((boundary_iff h.1).mpr q))
    exact ⟨_, (collarChart_truncatedBigon p).mp (w.symm ▸ h.1), w⟩
  rintro _ ⟨z, h, rfl⟩
  exact ⟨(collarChart_truncatedBigon p).mpr h,
    fun y => y.1.2 (collarChart_fst_mem z)⟩

def outsideCircle:Set ComplexPlanePair:=Whitney.zeroSection {x|1<‖x‖}

lemma near_openCollar(p : 0 < r) :
    openCollar r = (collarChart r '' rootCircle)∪ (collarChart r '' outsideCircle) := by
 rw [openCollar_eq p, ←image_union]
 congr 1
 ext x;simp [mem_zeroSection, rootCircle_iff, outsideCircle];grind

lemma isPreconnected_outsideCircle : IsPreconnected outsideCircle := by
  let f(t : ℝ×UnitCircle) : ℂ := t.1 • t.2.val
  have : {x:ℂ|1<‖x‖}=f '' (Ioi (1:ℝ) ×ˢ univ):=by
     apply Subset.antisymm
     · exact fun x w => ⟨(‖x‖, direction x), ⟨w, trivial⟩, scale_direction x⟩
     rintro _ ⟨⟨a, z⟩, ⟨h, -⟩, rfl⟩
     have w : 1 < a := h
     simpa [f, norm_smul, abs_of_pos (zero_lt_one.trans w)] using w
  rw[outsideCircle, Whitney.zeroSection, this]
  exact IsPreconnected.prod
     ((isPreconnected_Ioi.prod isPreconnected_univ).image _ (by unfold f;fun_prop))
     isPreconnected_singleton

lemma outer_openCollar(p : 0 < r) :
    openCollar r \ collarChart r '' rootCircle = collarChart r '' outsideCircle := by
 rw[near_openCollar p, union_sdiff_left]
 exact Disjoint.sdiff_eq_left <|disjoint_left.mpr fun x=>by
   rintro ⟨u, b, rfl⟩ ⟨v, d, e⟩
   obtain rfl := (injectiveRegularOn_collarChart p univ).inj trivial trivial e
   exact (rootCircle_iff.mp d).1.not_gt b.1

lemma openCollar_side {x} : x ∈ openCollar r ↔ x ∈ truncatedBigon r ∧ x.1 ∈ interior :=
  and_congr_right fun w => by rw[boundary_iff w, not_not]

lemma collarChart_openCollar(p : 0 < r) : collarChart r x ∈ openCollar r ↔ 1 ≤ ‖x.1‖ ∧ x.2 = 0 := by
 rw[openCollar_side, and_iff_left (collarChart_fst_mem _), collarChart_truncatedBigon p]

lemma interior_avoids_sheets {x} (h : x.1 ∈ interior) :
    ¬UpperSheet x ∧ ¬LowerSheet x := ⟨fun z => ne_of_lt h.2 z.1, fun z => ne_of_lt h.1 z.1.symm⟩

lemma upper_or_lower_of_boundary{x} (h : x ∈ Whitney.zeroSection boundary) :
    UpperSheet x ∨ LowerSheet x := by
 have v : x.2 = 0 := h.2
 by_cases b : x.1.re^2 = x.1.im
 · exact .inr ⟨b.symm, by simp[v]⟩
 exact .inl ⟨h.1.1.2.eq_or_lt.resolve_right fun w => h.1.2
   ⟨h.1.1.1.lt_of_ne b, w⟩,
   by simp [v]⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def lowerCoords : ComplexPlanePair→ComplexPlanePair := fun z =>
 (complexMk z.1.re z.2.im, complexMk (z.1.im-z.1.re^2) z.2.re)

def lowerChart : ComplexPlanePair→ComplexPlanePair := fun z =>
 (complexMk z.1.re (z.1.re^2+z.2.re), complexMk z.2.im z.1.im)

@[simp] lemma lowerChart_lowerCoords (z) : lowerChart (lowerCoords z) = z := by
  simp [lowerCoords, lowerChart]

@[simp] lemma lowerCoords_lowerChart (z) : lowerCoords (lowerChart z) = z := by
  simp [lowerCoords, lowerChart]

@[fun_prop] lemma smoothAt_lowerCoords z : SmoothAt lowerCoords z := by unfold lowerCoords;fun_prop

@[fun_prop] lemma smoothAt_lowerChart z : SmoothAt lowerChart z := by unfold lowerChart;fun_prop

@[fun_prop] lemma cont_lowerCoords : Continuous lowerCoords :=
  continuous_iff_continuousAt.mpr fun _ => (smoothAt_lowerCoords _).cont

@[fun_prop] lemma cont_lowerChart : Continuous lowerChart :=
  continuous_iff_continuousAt.mpr fun _ => (smoothAt_lowerChart _).cont

lemma smoothInverseAt_lowerCoords(z) : SmoothInverseAt lowerCoords lowerChart z :=
 ⟨⟨smoothAt_lowerCoords _, smoothAt_lowerChart _, Eventually.of_forall lowerChart_lowerCoords⟩,
     Eventually.of_forall lowerCoords_lowerChart⟩

lemma regular_lowerCoords(K) : InjectiveRegularOn lowerCoords K :=
  ⟨fun _ _ => (smoothInverseAt_lowerCoords _).regularAt,
      (show LeftInverse lowerChart lowerCoords from lowerChart_lowerCoords).injective.injOn⟩

lemma regular_lowerChart(K) : InjectiveRegularOn lowerChart K :=
  ⟨fun _ _ => by
     simpa using (smoothInverseAt_lowerCoords (lowerChart _)).flip.regularAt,
    (show LeftInverse lowerCoords lowerChart from lowerCoords_lowerChart).injective.injOn⟩

@[simp] lemma lowerChart_zero : lowerChart 0 = 0 := by ext <;> simp[lowerChart]

lemma lowerSheet_iff{x} : LowerSheet x ↔ (lowerCoords x).2 = 0 := by
  simp[LowerSheet, lowerCoords, Complex.ext_iff, sub_eq_zero]

lemma zero_mem_boundary : (0 : ComplexPlanePair) ∈ Whitney.zeroSection boundary := by
  simp [mem_zeroSection, boundary, interior, bigon]

def twistDomain (δ:ℝ):Set ComplexPlanePair:=ball 0 δ ∪ (closedBall (0:ComplexPlanePair) δ)ᶜ ∪ {z|δ/2 < |z.1.re|}

lemma isOpen_twistDomain(δ) : IsOpen (twistDomain δ) := by
 exact (isOpen_ball.union isClosed_closedBall.isOpen_compl).union
   (isOpen_lt (f:=fun _:ComplexPlanePair=>δ/2) (g:=fun z=>|z.1.re|) continuous_const (by fun_prop))

variable {δ : ℝ}

lemma lowerCoords_mem{z : ComplexPlanePair} (a : 0 < δ) (b : z ∈ Whitney.zeroSection boundary)
    (f:¬UpperSheet z) :
    lowerCoords z ∈ twistDomain δ := by
  have : ‖lowerCoords z‖=|z.1.re|:=by
     rw [Prod.norm_def, lowerSheet_iff.mp ((upper_or_lower_of_boundary b).resolve_left f),
         norm_zero]
     have : z.2 = 0 := b.2
     simp[lowerCoords, this]

  by_cases u : ‖lowerCoords z‖ < δ
  · exact .inl (.inl (mem_ball_zero_iff.mpr u))
  exact Or.inr (show δ/2< |z.1.re| by linarith)

lemma exists_lower_neighborhood {U : Set ComplexPlanePair} (h : IsOpen U)
    (v : Whitney.zeroSection boundary ⊆ U) :
  ∃δ, 0 < δ ∧ δ < 1/2 ∧
  ∀z ∈ closedBall (0 : ComplexPlanePair) δ, lowerChart z ∈ U ∧ ¬UpperSheet (lowerChart z) := by
  have j : ∀ᶠz in 𝓝 (0 : ComplexPlanePair), lowerChart z ∈ U ∧ ¬UpperSheet (lowerChart z) := by
    apply Eventually.and
    · exact cont_lowerChart.continuousAt.eventually (h.eventually_mem (by rw [lowerChart_zero];exact v zero_mem_boundary))
    exact ((Complex.continuous_im.comp (cont_lowerChart.fst)).tendsto 0 |>.eventually
      (eventually_lt_nhds (b:=1) (by simp))).mono fun _ a t=>a.ne t.1
  obtain ⟨r, p, s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp j
  exact ⟨min r (1/4),by positivity,(min_le_right _ _).trans_lt (by norm_num),
       fun z w => s (closedBall_subset_closedBall (min_le_left ..) w)⟩

def rotateNormal (f : ℝ→UnitCircle) (z : ComplexPlanePair) : ComplexPlanePair :=
 (z.1, rotation (f z.1.re) z.2)

lemma rotateNormal_regularAt {f} (h : ∀z, SmoothAt f z) (x) : RegularAt (rotateNormal f) x := by
   let r (z) := (rotation (f z)).inverse
   have v(z):SmoothAt r z:=((h z).compWith (rotation_smoothAt _)).compWith <| smoothAt_inv_invertible (invertible_rotation _)
   exact (show SmoothLeftInverseAt (rotateNormal f) (fun y => (y.1, r y.1.re y.2)) x from
      ⟨by unfold rotateNormal;fun_prop,by fun_prop,Eventually.of_forall fun _=>Prod.ext rfl
         ((invertible_rotation _).inverse_apply_self _)⟩).immersionAt.regular_of_dim (by simp)

@[simp] lemma rotateNormal_norm(f z) : ‖rotateNormal f z‖ = ‖z‖ := by
 rw[Prod.norm_def, Prod.norm_def z, rotateNormal, rotation_apply, norm_mul, UnitSphere.unit,
     one_mul]

open scoped Classical in
def localizedRotation (δ : ℝ) (f : ℝ→UnitCircle) (z : ComplexPlanePair) : ComplexPlanePair :=
 if z ∈ ball 0 δ then rotateNormal f z else z

variable {f : ℝ→UnitCircle}

def LocalizedTwist(δ : ℝ) (f : ℝ→UnitCircle) : Prop :=
 (∀z,SmoothAt f z) ∧ ∀z,δ/2< |z|→f z=1

lemma localizedRotation_apart(h : LocalizedTwist δ f) {z : ComplexPlanePair} (g : z ∈ twistDomain δ)
    (m : z ∉ ball 0 δ) :
    localizedRotation δ f=ᶠ[𝓝 z] id := by
 rcases g with ((u|u)|u)
 · exact (m u).elim

 · filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem u] with z y
   exact ite_eq_right fun j => y (ball_subset_closedBall j)
 have t:IsOpen {z:ComplexPlanePair|δ/2< |z.1.re|}:=isOpen_lt continuous_const
    ((Complex.continuous_re.comp continuous_fst).abs)
 filter_upwards [t.eventually_mem u] with z y
 unfold localizedRotation
 split
 · simp [rotateNormal, h.2 z.1.re y]
 rfl

lemma localizedRotation_at(f : ℝ→UnitCircle) {z : ComplexPlanePair} (m : z ∈ ball 0 δ) :
    localizedRotation δ f=ᶠ[𝓝 z] rotateNormal f := by
 filter_upwards[isOpen_ball.eventually_mem m] with z u using ite_eq_left u

lemma injectiveRegularOn_localizedRotation(h : LocalizedTwist δ f) :
    InjectiveRegularOn (localizedRotation δ f) (twistDomain δ) := by
 refine ⟨fun x m => by
       by_cases v : x ∈ ball 0 δ
       · exact (rotateNormal_regularAt h.1 x).congr (localizedRotation_at _ v)
       exact (RegularAt.id _).congr (localizedRotation_apart h m v),
    ?_⟩
 intro x hx y hy b
 unfold localizedRotation at b; split at b <;>split at b
 · have : x.1 = y.1 := (Prod.mk.inj b).1
   exact Prod.ext this <| (invertible_rotation _).injective (Eq.trans (Prod.mk.inj b).2 (by rw [this]))
 · subst y
   rename_i p n
   exact (n (mem_ball_zero_iff.mpr (by rw [rotateNormal_norm];exact mem_ball_zero_iff.mp p))).elim
 · subst x
   rename_i p n
   exact (n (mem_ball_zero_iff.mpr (by rw [rotateNormal_norm];exact mem_ball_zero_iff.mp p))).elim
 exact b

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney
