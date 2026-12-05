module

public import OAI.DifferentialTopology.Handles.SurfaceSpine.StripIsotopies

namespace OAI

@[expose] public section

/-! An increasing function with simple reciprocals as tails. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

variable {c : ℝ} {f g : ℝ → ℝ}

def piecewiseAt (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if x<c then f x else g x

lemma increasingAt_piecewise (a :∀ x, x ≤ c → DifferentialTopology.IncreasingAt f x)
    (b :∀ x, c ≤ x → DifferentialTopology.IncreasingAt g x)
    (e:f=ᶠ[𝓝 c]g)(x:ℝ):
    DifferentialTopology.IncreasingAt (piecewiseAt c f g) x := by
 rcases lt_trichotomy x c with h|h|h
 · exact (a x h.le).congrNear ((gt_mem_nhds h).mono fun _ q => ite_eq_left q)
 · exact (b x h.ge).congrNear ((h.symm ▸ e: f=ᶠ[𝓝 x]g).mono (fun _ q=>by unfold piecewiseAt;split <;>simp_all))
 exact (b x h.le).congrNear ((lt_mem_nhds h).mono fun _ q => ite_eq_right q.not_gt)

def affineProfile (x : ℝ) := 1/2+ 1/64*x
lemma increasingAt_affineProfile (x) : DifferentialTopology.IncreasingAt affineProfile x :=
    DifferentialTopology.IncreasingAt.aff (by norm_num) ..

def upperTail (x : ℝ) := 1-x⁻¹
def lowerTail (x : ℝ) := -x⁻¹

lemma increasingAt_sub_inv (a : ℝ) {x : ℝ} (n : x ≠ 0) : DifferentialTopology.IncreasingAt
    (fun t => a - t⁻¹) x := by
 refine ⟨by fun_prop,?_⟩
 simp[differentialProc]
 positivity

lemma increasingAt_upperTail {x : ℝ} (n : x ≠ 0) :
    DifferentialTopology.IncreasingAt upperTail x := increasingAt_sub_inv 1 n
lemma increasingAt_lowerTail {x : ℝ} (n : x ≠ 0) :
    DifferentialTopology.IncreasingAt lowerTail x := by change DifferentialTopology.IncreasingAt (fun t => -t⁻¹) _; simpa using increasingAt_sub_inv 0 n

structure IncreasingProfile where
 profile : ℝ → ℝ
 increasingAt :∀ x, DifferentialTopology.IncreasingAt profile x
 upperTail :∀ x, 8 ≤ x → profile x = upperTail x
 central :∀ x,|x| ≤ 2 → profile x = affineProfile x
 lowerTail :∀ x, x ≤ -8 → profile x = lowerTail x

instance : Nonempty IncreasingProfile := by
 obtain ⟨v, s, w, q⟩ := increasingAt_pair (increasingAt_lowerTail (x :=-8) (by norm_num)) (increasingAt_affineProfile (-3))
    (by norm_num) (by norm_num[lowerTail, affineProfile])
 obtain ⟨u, t, m, n⟩ := increasingAt_pair (increasingAt_affineProfile (3)) (increasingAt_upperTail (x := 8) (by norm_num))
    (by norm_num) (by norm_num[affineProfile, upperTail])
 let g := piecewiseAt (-8) lowerTail v
 have a := increasingAt_piecewise (fun x k => increasingAt_lowerTail (x := x) (by linarith)) (fun _ _ => s.increasingAt _) w.symm
 let l := piecewiseAt 8 u upperTail
 have b := increasingAt_piecewise (fun _ _ => t.increasingAt _) (fun x k => increasingAt_upperTail (x := x) (by linarith)) n
 have c:g=ᶠ[𝓝 (-3)]affineProfile:=by
    filter_upwards[q, lt_mem_nhds (by norm_num : (-8 : ℝ)< -3)] with _ d y
    simp[g, piecewiseAt, d, y.not_gt]
 have e := increasingAt_piecewise (fun _ _ => a _) (fun _ _ => increasingAt_affineProfile _) c

 have h:piecewiseAt (-3) g affineProfile =ᶠ[𝓝 3] l:=by
    filter_upwards[m, lt_mem_nhds (by norm_num : (-3 : ℝ)<3), gt_mem_nhds (by norm_num : (3 : ℝ)<8)] with _ d y z
    simp[piecewiseAt, y.not_gt, l, d, z]
 refine ⟨⟨_, increasingAt_piecewise (fun _ _ => e _) (fun _ _ => b _) h,?_,?_,?_⟩⟩
 · intro x d
   simp[piecewiseAt, not_lt.mpr d, not_lt.mpr (by linarith : 3 ≤ x)]
 · intro x d
   simp[piecewiseAt, (by linarith[(abs_le.mp d).2] : x<3),
      not_lt.mpr (by linarith[(abs_le.mp d).1] :-3 ≤ x)]
 intro x d
 simp[piecewiseAt, (by linarith : x < 3), (by linarith : x < -3)]
 intro j; rw [le_antisymm d j, w.eq_of_nhds]

abbrev chosenProfile := (Classical.arbitrary IncreasingProfile).profile
lemma strictMono_profile : StrictMono chosenProfile :=
    IncreasingAt.increasing (Classical.arbitrary IncreasingProfile).increasingAt
lemma profile_eq_upperTail (x) : 8 ≤ x → chosenProfile x = upperTail x :=
    (Classical.arbitrary IncreasingProfile).upperTail _
lemma profile_eq_lowerTail (x) : x ≤ -8 → chosenProfile x = lowerTail x :=
    (Classical.arbitrary IncreasingProfile).lowerTail _
lemma localDiffeoAt_profile (x) : LocalDiffeoAt chosenProfile x :=
    ((Classical.arbitrary IncreasingProfile).increasingAt x).localDiffeoAt

lemma profile_mem_Ioo (x) : chosenProfile x ∈ Ioo (0 : ℝ) 1 := by
 obtain ⟨t, u⟩ := exists_lt (min (-8 : ℝ) x)
 obtain ⟨r, v⟩ := exists_gt (max 8 x)
 rw[lt_min_iff] at u; rw[max_lt_iff] at v
 have y := strictMono_profile u.2; rw[profile_eq_lowerTail _ u.1.le] at y
 have z := strictMono_profile v.2; rw[profile_eq_upperTail _ v.1.le] at z
 unfold lowerTail at y; unfold upperTail at z
 exact ⟨(by linarith [inv_neg''.mpr (by linarith[u.1] : t<0)]), by linarith[inv_pos.mpr (by linarith[v.1] : 0<r)]⟩

lemma profile_surjOn_Ioo {y : ℝ} (d : y ∈ Ioo (0 : ℝ) 1) :∃ t, chosenProfile t = y := by
 obtain ⟨x, h⟩ := exists_gt (max 8 (max y⁻¹ (1-y)⁻¹))
 simp only [max_lt_iff] at h
 have z : 0<x := by linarith[h.1]
 refine intermediate_value_univ (-x) x (continuous_iff_continuousAt.mpr fun _ =>
     (localDiffeoAt_profile _).smoothAt.continuousAt) ?_

 rw [profile_eq_lowerTail _ (by linarith[h.1]), profile_eq_upperTail _ h.1.le, upperTail, lowerTail, inv_neg, neg_neg]
 exact ⟨((inv_lt_comm₀ z d.1).mpr h.2.1).le, by linarith[(inv_lt_comm₀ z (sub_pos.mpr d.2)).mpr h.2.2]⟩

def torusParam := fun z : ℂ => (circleParam (chosenProfile z.re), circleParam (chosenProfile z.im))

lemma localDiffeoAt_torusParam (z) : LocalDiffeoAt torusParam z :=
  (LocalDiffeoAt.lin Complex.equivRealProdCLM z).join (LocalDiffeoAt.prodMap
    ((localDiffeoAt_profile _).join (localDiffeoAt_circleParam _)) ((localDiffeoAt_profile _).join (localDiffeoAt_circleParam _)))

lemma injective_torusParam : Injective torusParam := by
  have e : InjOn circleParam (Ioo (0 : ℝ) 1) :=
     (circleParam_inj_Ico 0).mono (by simpa using Ioo_subset_Ico_self)
  exact fun _ _ h => Complex.ext
    (strictMono_profile.injective (e (profile_mem_Ioo _) (profile_mem_Ioo _) (congrArg Prod.fst h)))
    (strictMono_profile.injective (e (profile_mem_Ioo _) (profile_mem_Ioo _) (congrArg Prod.snd h)))

lemma torusParam_avoids_axes (x) : torusParam x ∉ axes :=
    not_or.mpr ⟨circleParam_ne_one_of_interior (profile_mem_Ioo _), circleParam_ne_one_of_interior (profile_mem_Ioo _)⟩
lemma exists_torusParam_off_axes {t : twoTorus} (n : t ∉ axes) :∃ z, torusParam z = t := by
  obtain ⟨p, q⟩ := not_or.mp n
  obtain ⟨x, e⟩ := profile_surjOn_Ioo (by simpa using argumentLift_gt (a := 0) (by simpa using p))
  obtain ⟨y, f⟩ := profile_surjOn_Ioo (by simpa using argumentLift_gt (a := 0) (by simpa using q))
  exact ⟨⟨x, y⟩, Prod.ext (by simp [torusParam, e]) (by simp [torusParam, f])⟩

lemma torusParam_on_disk {x} (m :‖x‖ ≤ 2) : torusParam x = diskInTorus x := by
  simp [torusParam, show chosenProfile x.re = affineProfile x.re from
      (Classical.arbitrary IncreasingProfile).central _ ((Complex.abs_re_le_norm x).trans m),
      show chosenProfile x.im = affineProfile x.im from
      (Classical.arbitrary IncreasingProfile).central _ ((Complex.abs_im_le_norm x).trans m),
      affineProfile, diskInTorus, DifferentialTopology.Handles.torusParam, ScaledDisk.parametrize]

lemma circleParam_profile_eventually {x:ℝ}(n:x≠0): ∀ᶠt in 𝓝 (0:ℝ),
    t ≠ 0 → circleParam (chosenProfile (t⁻¹*x)) = circleParam (t*(-x⁻¹)) := by
 filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds
      (show |(0 : ℝ)| < |x|/8 by simp; positivity))] with t q p
 have r : 8 ≤|t⁻¹*x| := by
    rw[abs_mul, abs_inv, mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
 rcases le_abs.mp r with u|u
 · rw[profile_eq_upperTail _ u, upperTail, sub_eq_add_neg, circleParam_add, circleParam_one, one_mul]
   simp [mul_comm]
 rw[profile_eq_lowerTail _ (by linarith), lowerTail]
 simp[mul_comm]

lemma extends_circleParam_profile (x : ℝ) : ∃ f : ℝ → unitCircle, SmoothAt f 0 ∧
    (x ≠ 0 → ImmersionAt f 0 ∧ f 0 = 1) ∧
      ∀ᶠt in 𝓝 0, t≠0 → circleParam (chosenProfile (t⁻¹*x))=f t:=by
 by_cases n : x = 0
 · exact ⟨fun _ => circleParam (chosenProfile 0), SmoothAt.const .., fun m => (m n).elim,
        Eventually.of_forall fun _ _ => by rw[n, mul_zero]⟩
 have a : ImmersionAt (fun t => t*(-x⁻¹)) (0 : ℝ) :=
     LeftInverseGerm.immersionAt (g := fun y => y*(-x)) ⟨by fun_prop, by fun_prop, Eventually.of_forall
      (by intro t; simp[n])⟩
 have u := a.join (localDiffeoAt_circleParam _).toImmersionAt
 exact ⟨_, u.smoothAt, fun _ => ⟨u, by simp⟩, circleParam_profile_eventually n⟩

lemma extends_torusParam_radially {x : ℂ} (n : x ≠ 0) : ∃ f :
    ℝ → twoTorus, ImmersionAt f 0 ∧ f 0 ∈ axes ∧
    ∀ᶠt in 𝓝 0, t≠0→ torusParam (t⁻¹•x)=f t:=by
 obtain ⟨g, u, gu, e⟩ := extends_circleParam_profile x.re
 obtain ⟨h, v, hv, r⟩ := extends_circleParam_profile x.im
 have y : x.re ≠ 0 ∨ x.im ≠ 0 := or_iff_not_imp_left.mpr (fun y z =>
     n (Complex.ext (not_not.mp y) z))
 refine ⟨fun z => (g z, h z),?_, y.imp (fun n => (gu n).2) (fun n => (hv n).2),?_⟩
 · rcases y with m|m
   · obtain ⟨l, z⟩ := (gu m).1.exists_leftInverseGerm
     exact LeftInverseGerm.immersionAt (g := l ∘ Prod.fst) ⟨u.mk v, (SmoothAt.fst _).thenComp z.inverseSmoothAt, z.leftInverseNear⟩
   obtain ⟨l, z⟩ := (hv m).1.exists_leftInverseGerm
   exact LeftInverseGerm.immersionAt (g := l ∘ Prod.snd) ⟨u.mk v, (SmoothAt.snd _).thenComp z.inverseSmoothAt, z.leftInverseNear⟩
 filter_upwards[e, r] with t r y m
 simp [torusParam, r m, y m]

end DifferentialTopology.Handles.SurfaceSpine

end

end

end OAI
