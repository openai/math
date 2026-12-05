module

public import OAI.DifferentialTopology.Handles.AttachingCircle

namespace OAI

@[expose] public section

/-! The model bigon. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

def closedBigon : Set ℂ := {z|z.re^2 ≤ z.im ∧ z.im ≤ 1}
def openBigon : Set ℂ := {z|z.re^2<z.im ∧ z.im<1}
def bigonBoundary := closedBigon\openBigon
def inFirstPlane (s : Set ℂ) : Set complexTwoSpace := s ×ˢ {0}
-- sheets
def OnUpperSheet (z : complexTwoSpace) : Prop := z.1.im = 1 ∧ z.2.im = 0
def OnLowerSheet (z : complexTwoSpace) : Prop := z.1.im = z.1.re^2 ∧ z.2.re = 0

def endpointSign : Bool → ℝ
 | false => -1
 | true => 1
@[simp] lemma pow_endpointSign (s) : endpointSign s ^2 = 1 := by cases s<;>simp[endpointSign]

def cornerPoint (s : Bool) : complexTwoSpace := (toComplex (endpointSign s) 1, 0)

lemma isOpen_openBigon : IsOpen openBigon :=
    (isOpen_lt (Complex.continuous_re.pow _) Complex.continuous_im).inter
 (isOpen_lt Complex.continuous_im continuous_const)
lemma openBigon_closedBigon : openBigon ⊆ closedBigon := fun _ e => ⟨e.1.le, e.2.le⟩

lemma mem_inFirstPlane {x : complexTwoSpace} {s : Set ℂ} :
    x ∈ inFirstPlane s ↔ x.1 ∈ s ∧ x.2 = 0 := Iff.rfl
lemma boundary_subset_bigon : inFirstPlane bigonBoundary ⊆ inFirstPlane closedBigon :=
    prod_mono sdiff_subset Subset.rfl
lemma corner_mem_both_sheets (s) : cornerPoint s ∈ inFirstPlane bigonBoundary ∧ OnUpperSheet
    (cornerPoint s) ∧ OnLowerSheet (cornerPoint s) := by
 simp [mem_inFirstPlane, cornerPoint, closedBigon, openBigon, bigonBoundary, OnUpperSheet, OnLowerSheet]

def pushRegion (ε : ℝ) : Set complexTwoSpace :=
    {z| z.1.re^2 ≤ 1+ε ∧ z.1.im ∈ Icc (z.1.re^2-ε) (1+2*ε) ∧ ‖z.2‖ ≤ ε}

lemma pushRegion_closed : IsClosed {p : ℝ×complexTwoSpace|p.2 ∈ pushRegion p.1} := by
  exact IsClosed.inter (isClosed_le (f := fun p : ℝ×complexTwoSpace => p.2.1.re^2) (by fun_prop)
       (g := fun p : ℝ×complexTwoSpace => 1+p.1) (by fun_prop))
    (.inter (.inter (isClosed_le (f := fun p : ℝ×complexTwoSpace => p.2.1.re^2-p.1) (by fun_prop)
      (g := fun p : ℝ×complexTwoSpace => p.2.1.im) (by fun_prop))
        (isClosed_le (g := fun p : ℝ×complexTwoSpace => 1+2*p.1) (f := fun p : ℝ×complexTwoSpace => p.2.1.im) (by fun_prop) (by fun_prop)))
      (isClosed_le (f := fun p : ℝ×complexTwoSpace => ‖p.2.2‖) (by fun_prop) continuous_fst))

lemma pushRegion_zero : pushRegion 0 = inFirstPlane closedBigon := by
 ext
 simp [mem_inFirstPlane, closedBigon, pushRegion]
 intros; rw [abs_le]; constructor <;> nlinarith

lemma pushRegion_bound {ε} (h : ε ≤ 1) : pushRegion ε ⊆ closedBall (0 : complexTwoSpace) 6 := by
 rintro z ⟨a, ⟨l, r⟩, v⟩
 rw[mem_closedBall_zero_iff, Prod.norm_def]
 have u :|z.1.re| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
 have w :|z.1.im| ≤ 4 := abs_le.mpr ⟨by nlinarith, by linarith⟩
 exact max_le ((z.1.norm_le_abs_re_add_abs_im).trans <| by linarith) (by linarith)

lemma isCompact_pushRegion {ε} (h : ε ≤ 1) : IsCompact (pushRegion ε) :=
    (isCompact_closedBall ..).of_isClosed_subset
 (pushRegion_closed.preimage <| continuous_const.prodMk continuous_id) (pushRegion_bound h)
lemma isCompact_planarBigon : IsCompact (inFirstPlane closedBigon) :=
    pushRegion_zero ▸ isCompact_pushRegion (by norm_num : (0 : ℝ) ≤ 1)
lemma isCompact_planarBoundary : IsCompact (inFirstPlane bigonBoundary) := by
 have := isCompact_planarBigon.inter_right ((isOpen_openBigon.preimage (continuous_fst (Y := ℂ))).isClosed_compl)
 rwa[show inFirstPlane bigonBoundary = inFirstPlane closedBigon ∩ (Prod.fst ⁻¹' openBigon)ᶜ by ext x; simp[mem_inFirstPlane, bigonBoundary]; tauto]

lemma pushRegion_small {U}(h:U∈𝓝ˢ (inFirstPlane closedBigon)):∀ᶠr in 𝓝 (0:ℝ),pushRegion r⊆U:=by
 have k:∀ᶠr:ℝ in 𝓝 0,∀x∈closedBall (0:complexTwoSpace) 6,x∈pushRegion r→x∈U:=
   (isCompact_closedBall ..).eventually_uniform_on_compact fun x _ => by
    by_cases w : x ∈ pushRegion 0
    · rw [pushRegion_zero] at w
      filter_upwards [continuousAt_snd.eventually (show U ∈ 𝓝 ((0 : ℝ), x).2 from nhds_le_nhdsSet w h)]
        with _ v using fun _ => v
    exact (pushRegion_closed.isOpen_compl.eventually_mem (x := (0, x)) w).mono fun _ e m => (e m).elim
 filter_upwards[k, eventually_le_nhds zero_lt_one] with r m b using fun _ v => m _ (pushRegion_bound b v) v

def verticalDisplacement (ε t : ℝ) := max 0 (1+ε-t^2)
def localizedDisplacement (ε t : ℝ) (z : ℂ) := verticalDisplacement ε t * max 0 (1-‖z‖/ε)
def newHeight (ε t : ℝ) (z : ℂ) (s : ℝ) := max s <|min
   (s+localizedDisplacement ε t z + (localizedDisplacement ε t z/ε)*(s-t^2))
   (s+localizedDisplacement ε t z - (localizedDisplacement ε t z/(ε+verticalDisplacement ε t))*(s-t^2))
variable {ε : ℝ}
lemma lt_localizedDisplacement (t z) (p : 0<ε) :
    0 ≤ localizedDisplacement ε t z ∧ localizedDisplacement ε t z<ε+verticalDisplacement ε t := by
 have w : 0 ≤ verticalDisplacement ε t := le_max_left ..
 have v : max 0 (1-‖z‖/ε) ≤ 1 := max_le zero_le_one <|sub_le_self _ (by positivity)
 exact ⟨mul_nonneg w (le_max_left ..), lt_of_le_of_lt
   ((mul_le_mul_of_nonneg_left v w).trans_eq <| mul_one _)
   (lt_add_of_pos_left _ p)⟩

lemma strictMono_newHeight (p : 0<ε) (t z) : StrictMono (newHeight ε t z) := by
 obtain ⟨a, b⟩ := lt_localizedDisplacement t z p
 have u := div_nonneg a p.le
 have w : localizedDisplacement ε t z/(ε+verticalDisplacement ε t)<1 := (div_lt_one (a.trans_lt b)).mpr b
 intro _ _ h
 exact max_lt_max h (min_lt_min (by nlinarith) (by nlinarith))

def pushMap (ε : ℝ) (x : complexTwoSpace) : complexTwoSpace :=
    (toComplex x.1.re (newHeight ε x.1.re x.2 x.1.im), x.2)
lemma continuous_pushMap (p : 0<ε) : Continuous (pushMap ε) := by
 have i (x) : ε+max 0 (1+ε-x^2) ≠ 0 := ne_of_gt <| add_pos_of_pos_of_nonneg p (le_max_left ..)
 unfold pushMap newHeight localizedDisplacement verticalDisplacement toComplex
 fun_prop (disch := simp[i])

lemma pushMap_fixed {z} (p : 0<ε) (h : z ∉ pushRegion ε) :
   pushMap ε z = z := by

 suffices newHeight ε z.1.re z.2 z.1.im = z.1.im by simp [pushMap, this]
 by_cases k : localizedDisplacement ε z.1.re z.2 = 0
 · simp [newHeight, k]
 have a : z.1.re^2<1+ε := by
    contrapose! k; unfold localizedDisplacement verticalDisplacement; rw [max_eq_left (by linarith), zero_mul]
 have b :‖z.2‖ ≤ ε := by
    contrapose! k
    unfold localizedDisplacement; rw[max_eq_left, mul_zero]
    exact sub_nonpos.mpr ((one_le_div₀ p).mpr k.le)
 refine max_eq_left ?_
 obtain ⟨d, e⟩ := lt_localizedDisplacement z.1.re z.2 p

 by_cases u : z.1.im<z.1.re^2-ε
 · exact min_le_of_left_le <| by
       nlinarith [div_mul_cancel₀ (localizedDisplacement ε z.1.re z.2) p.ne',
                  mul_le_mul_of_nonneg_left u.le (div_nonneg d p.le)]
 have v : 1+2*ε<z.1.im := lt_of_not_ge fun w => h ⟨a.le, ⟨not_lt.mp u, w⟩, b⟩
 apply min_le_of_right_le
 nlinarith [div_mul_cancel₀ (localizedDisplacement ε z.1.re z.2) (d.trans_lt e).ne',
    mul_le_mul_of_nonneg_left
      (show ε+verticalDisplacement ε z.1.re ≤ z.1.im-z.1.re^2 by rw[verticalDisplacement, max_eq_right (by linarith)]; linarith)
      (div_nonneg d (d.trans e.le))]

lemma pushMap_bij (p : 0<ε) : Bijective (pushMap ε) := by
 constructor
 · intro x y e
   have b := congr_arg Prod.snd e
   change x.2 = y.2 at b
   have c := congr_arg (Complex.re ∘ Prod.fst) e
   change x.1.re = y.1.re at c
   exact Prod.ext (Complex.ext c <| (strictMono_newHeight p x.1.re x.2).injective
    ((show newHeight ε x.1.re x.2 x.1.im = newHeight ε y.1.re y.2 y.1.im from
          congr_arg (Complex.im ∘ Prod.fst) e).trans (by rw [b, c]))) b
 intro z

 let g (s : ℝ) : complexTwoSpace := (toComplex z.1.re s, z.2)
 let a := min z.1.im (-(ε+1))
 let b := max z.1.im (2+2*ε)
 have : g a ∉ pushRegion ε := fun h => by
   have := h.2.1.1
   change z.1.re^2-ε ≤ min z.1.im (-(ε+1)) at this
   nlinarith [min_le_right z.1.im (-(ε+1))]
 have v : g b ∉ pushRegion ε := fun h => by
   have : b ≤ 1+2*ε := h.2.1.2
   exact (not_le.mpr (by linarith : 1+2*ε<2+2*ε)
      ((le_max_right ..).trans this))
 have c : Continuous (fun s => (pushMap ε (g s)).1.im) := Complex.continuous_im.comp
    (continuous_fst.comp <| (continuous_pushMap p).comp (by unfold g toComplex; fun_prop))
 obtain ⟨r, e⟩ := intermediate_value_univ a b c
   (show z.1.im ∈ _ by rw[pushMap_fixed p this, pushMap_fixed p v]; exact ⟨min_le_left .., le_max_left ..⟩)
 exact ⟨g r, Prod.ext (Complex.ext (z := (pushMap ε (g r)).1) (w := z.1) rfl e) rfl⟩

lemma avoids_opposite_sheet {z} (p : 0<ε) (b : OnLowerSheet z) :¬ OnUpperSheet (pushMap ε z) := by
 rintro ⟨a, w⟩
 have v : z.2 = 0 := Complex.ext b.2 w
 have h : 1<newHeight ε z.1.re z.2 z.1.im := by
   simp only [v, b.1, newHeight, localizedDisplacement, verticalDisplacement, norm_zero, zero_div, sub_zero, sub_self, mul_zero]
   rw[max_eq_right (zero_le_one), mul_one, add_zero, min_self]
   exact lt_max_of_lt_right (by linarith [le_max_right 0 (1+ε-z.1.re^2)])
 exact h.ne a.symm

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
