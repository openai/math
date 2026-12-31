module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlur
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewAccess
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlur -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate

-- internal

/-!
# Smoothing estimates in powers

The local approximation lemma `blur_error` pays the highest derivative
bound times the n-th power of the width; differentiate the error with a
loss of inverse width per derivative. It uses moment cancellation to
arbitrary fixed order. In particular on cap smaller than the inverse
width, the approximation error vanishes in powers.

With `Access` to samples, `Low.blur_band` is the cap gain with no loss
of derivatives. The window can depend on scale, as can the scales
themselves (`K` uses its own loss gauge).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open MeasureTheory Filter Topology
open scoped ContDiff

variable {d : ℕ} {K : Scale} {w : ℋ (BlurWindow d)}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {f : ℋ (X d → F)} {h s : ℋ ℝ} {n m : ℕ}

namespace Scale.Blurry

open Gauge -- internal

variable {x : ℋ (X d)}

/-- Differentiate smoke: derivatives cost inverse width. -/
lemma blur_sym (hw : K.Blurry w) (hh : Ev (0 < h))
    (hc : Ev (ContinuousOn f (w.reads h x)))
    (hb : ∀ y : ℋ (X d), Ev (y ∈ w.reads h x) → K.g.Dom (f y) s) :
    K.g.Sym ⊤ (K.blur w h f) x (fun _ => h⁻¹) s := /-impl-/ by
  refine ⟨fun i hi => ?_, fun v _ _ => ?_⟩
  · evt [hw.1, hh, hc] with hw hh hc
    exact (K.blur_cAt hw hh hc).lower hi
  have hd := average hw v (a := fun y => f (x+h • y)) (fun y hy =>
    hb _ (hy.mono fun hy => ⟨_, hy, rfl⟩))
  have hs : K.g.Dom ((-h⁻¹)^v.length) (h⁻¹^v.length) :=
    Dom.of_le (by evt []; simp)
  refine ((hs.smul hd).congr_right ?_).congr ?_
  · evt []; simp [mul_comm]
  · evt [hw.1, hh, hc] with hw hh hc
    exact (K.pds_blur_kernel hw hh v hc).symm

/-- Differentiate the input: same bounds as the input. -/
lemma blur_preserve (hw : K.Blurry w) (hh : Ev (0 < h))
    {k : ℕ∞} {r : ℋ (Fin d → ℝ)}
    (hf : ∀ y : ℋ (X d), Ev (y ∈ w.reads h x) →
      K.g.Sym k f y r s) :
    K.g.Sym k (K.blur w h f) x r s := /-impl-/ by
  have hr (i : ℕ) (hi : i ≤ k) : Ev (COn i f (w.reads h x)) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => (hf y hy).uc _ hi
  refine ⟨fun i hi => ?_, fun v hv _ => ?_⟩
  · evt [hw.1, hh, hr i hi] with hw hh hr
    exact (K.blur_cAt hw hh hr.continuousOn).lower le_top
  refine (average hw [] (a := fun y => pds v f (x+h • y)) (fun y hy =>
    (hf _ (hy.mono fun hy => ⟨_, hy, rfl⟩)).bound _ hv)).congr ?_
  evt [hw.1, hh, hr _ hv] with hw hh hr
  exact (K.pds_blur hw hh v hr).symm

-- begin internal

/-- Exact cancellation against the Taylor polynomial. -/
private lemma integral_remainder (m : ℕ) (hw : K.Blurry w)
    (hf : Ev (COn (m+1 : ℕ) f (w.reads h x))) :
    Ev ((∫ y, K.smoke w y • (f (x+h • y) - radPoly (m+1) f x (h • y)))
      = K.blur w h f x - f x) := by
  evt [hw.1, hf, K.reproduce (d := d) (F := F) m] with hw hf hp
  have hc : Continuous (fun y => radPoly (m+1) f x (h • y)) := by
    unfold radPoly
    fun_prop
  simp_rw [smul_sub]
  rw [integral_sub (K.blur_integrable hw hf.continuousOn)
    (K.int_prod hw (fun _ _ => hc.continuousAt)), hp w hw _ hc]
  · change K.blur w h f x - _ = _
    congr 1
    rw [smul_zero, show (0 : X d) = (0:ℝ) • (0 : X d) from (zero_smul _ _).symm,
      radPoly_smul, Fin.sum_univ_succ]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, Fin.val_succ, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_smul, Finset.sum_const_zero, add_zero]
    rfl
  · intro u
    have hcomm (t : ℝ) : h • t • u = t • h • u := smul_comm ..
    simp_rw [hcomm]
    exact ⟨_, radPoly_smul _ f x _⟩

private lemma val_error (hw : K.Blurry w)
    (hf : ∀ y : ℋ (X d), Ev (y ∈ w.reach h x) →
      K.g.Sym n f y (fun _ => 1) s) :
    K.g.Dom (K.blur w h f x - f x) (s * h^n) := by
  cases n with
  | zero =>
    simp only [pow_zero, mul_one]
    refine Dom.sub (average hw [] (a := fun y => f (x+h • y)) ?_)
      (hf x (hw.1.mono fun h => h.center)).val
    exact fun y hy => (hf _ (hy.mono fun h => BlurWindow.reads_reach ⟨_, h, rfl⟩)).val
  | succ m =>
    have hc : Ev (COn (m+1 : ℕ) f (w.reads h x)) :=
      Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy =>
        (hf y (hy.mono fun h => BlurWindow.reads_reach h)).uc _ le_rfl
    refine (average hw [] (a := fun y => f (x+h • y) - radPoly (m+1) f x (h • y))
      (fun y hy => ?_)).congr ?_
    · refine TopBound.taylor (fun t ht => (hf _ ?_).topBound) ?_
      · evt [hy, ht]
        exact ⟨_, ⟨_, hy, rfl⟩, 1-t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel .., by module⟩
      · have hd : K.g.Dom y 1 :=
          Dom.of_const (C := 2) (by
            evt [hy, hw.1] with hy hw
            simpa using hw.stencil_bound hy)
        apply (Box.iso (Ev.all one_ne_zero)).mpr
        simpa using (Dom.refl (a := h)).smul hd
    · exact hw.integral_remainder m hc

private lemma jet_error (hw : K.Blurry w) (hh : Ev (0 < h))
    (hf : ∀ y : ℋ (X d), Ev (y ∈ w.reach h x) →
      K.g.Sym n f y (fun _ => 1) s)
    (v : List (Fin d)) (hv : v.length ≤ n) :
    K.g.Dom (pds v (K.blur w h f - f) x) (s * h^(n-v.length)) := by
  refine (hw.val_error (x := x) (f := pds v f) ?_).congr ?_
  · intro y hy
    simpa using (hf y hy).pds v (l := (n-v.length : ℕ))
      (by exact_mod_cast (Nat.sub_add_cancel hv).le)
  · have hc : Ev (COn v.length f (w.reach h x)) :=
      Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => (hf y hy).uc _ (by exact_mod_cast hv)
    evt [hw.1, hh, hc] with hw hh hc
    have hd : COn v.length f (w.reads h x) :=
      fun y hy => hc y (BlurWindow.reads_reach hy)
    rw [← K.pds_blur hw hh v hd]
    exact (pds_sub v ((K.blur_cAt hw hh hd.continuousOn).lower le_top) (hc x hw.center)).symm

-- end internal

lemma blur_error (hw : K.Blurry w) (hh : Ev (0 < h))
    (hf : ∀ y : ℋ (X d), Ev (y ∈ w.reach h x) →
      K.g.Sym n f y (fun _ => 1) s) :
    K.g.Sym n (K.blur w h f - f) x (fun _ => h⁻¹) (s * h^n) := /-impl-/ by
  have hp := hw.blur_preserve hh (fun y hy => hf y (hy.mono fun h => BlurWindow.reads_reach h))
  refine ⟨(hp.sub (hf x (hw.1.mono fun h => h.center))).uc, fun v hv _ => ?_⟩
  have hv : v.length ≤ n := by exact_mod_cast hv
  refine (hw.jet_error hh hf v hv).congr_right ?_
  evt [hh]
  rw [pow_sub₀ _ hh.ne']
  · simp [mul_assoc]
  exact hv

end Scale.Blurry

/-! ## In the view algebra -/

namespace View

variable {D U : View K (X d)} {x a b : ℝ}

lemma Access.of_reach (ha : U.Access D (w.reach h)) :
    U.Access D (w.reads h) := /-impl-/
  ha.shrink (Ev.all fun _ => BlurWindow.reads_reach)

-- begin internal

omit [CompleteSpace F] in
private lemma low_access (hf : D.Low n b f)
    {S : ℋ (X d → Set (X d))} (ha : U.Access D S)
    (y : ℋ (X d)) (hy : U.has y)
    (z : ℋ (X d)) (hz : Ev (z ∈ S y)) :
    K.g.Sym n f z (fun _ => 1) (U.w y * K.val ^ b) :=
  (hf z (ha y hy z hz).1).mono ((ha y hy z hz).2.mul_right _)

private lemma cAt (hf : D.Low n b f)
    (hw : K.Blurry w) (hh : Ev (0 < h)) (y : ℋ (X d))
    (ha : ∀ z : ℋ (X d), Ev (z ∈ w.reads h y) → D.has z) :
    Ev (CAt ⊤ (K.blur w h f) y) := by
  have hc : Ev (COn n f (w.reads h y)) :=
    Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr fun hz => (hf z (ha z hz)).uc _ le_rfl
  evt [hw.1, hh, hc] with hw hh hc
  exact K.blur_cAt hw hh hc.continuousOn

-- end internal

lemma Low.blur_cAt (hf : D.Low n b f)
    (hw : K.Blurry w) (hh : Ev (0 < h))
    (ha : U.Access D (w.reads h))
    (y : ℋ (X d)) (hy : U.has y) :
    Ev (CAt ⊤ (K.blur w h f) y) := /-impl-/
  cAt hf hw hh y fun z hz => (ha y hy z hz).1

lemma Low.blur_smooth (hf : D.Low n b f)
    (hw : K.Blurry w) (hh : Ev (0 < h))
    (ha : (all K (X d)).Access D.bare (w.reads h)) :
    Ev (ContDiff ℝ ∞ (K.blur w h f)) := /-impl-/ by
  simp_rw [contDiff_iff_contDiffAt]
  exact Ev.forall_iff.mpr fun y => cAt hf hw hh y fun z hz => (ha y trivial z hz).1

lemma Low.blur (hf : D.Low n b f)
    (hw : K.Blurry w) (hh : Ev (0 < h))
    (ha : U.Access D (w.reads h)) :
    U.Low n b (K.blur w h f) := /-impl-/
  fun y hy => hw.blur_preserve hh (low_access hf ha y hy)

lemma Band.blur (hf : D.Band n x b f)
    (hw : K.Blurry w) (hh : Ev (0 < h))
    (ha : U.Access D (w.reads h)) :
    U.Band n x b (K.blur w h f) := /-impl-/
  fun i => (hf i).blur hw hh ha

lemma Cap.blur (hf : D.Cap x f)
    (hw : K.Blurry w) (hh : Ev (0 < h))
    (ha : U.Access D (w.reads h)) :
    U.Cap x (K.blur w h f) := /-impl-/ by
  obtain ⟨_, hf⟩ := hf
  exact ⟨_, hf.blur hw hh ha⟩

lemma Null.blur (hf : D.Null f)
    (hw : K.Blurry w) (hh : Ev (0 < h))
    (ha : U.Access D (w.reads h)) :
    U.Null (K.blur w h f) := /-impl-/
  fun _ _ => (hf _ _).blur hw hh ha

-- begin internal

private lemma smooth_jet (hf : D.Low n b f)
    (hw : K.Blurry w) (hh : Ev (0 < h)) (hl : K.Lo (-x) h)
    (ha : U.Access D (w.reads h)) (v : List (Fin d)) (hv : v.length ≤ n) :
    U.Band 0 x b (pds v (K.blur w h f)) := by
  refine Band.of_sym (fun y hy => ?_)
  have hc := (hf.lower hv).cOn_reads ha y hy
  have hd : K.Bd x h⁻¹ := by simpa using hl.inv
  have he : Ev (pds v (K.blur w h f) =ᶠ[𝓝 y] K.blur w h (pds v f)) := by
    evt [hw.1, hh, hc] with hw hh hc
    exact K.pds_blur_germ hw hh v hc
  refine Gauge.Sym.congr ((hw.blur_sym hh ?_ ?_).cost (fun _ => hd.dom)) he
  · evt [hc]
    exact (hc.pds v (l := 0) (by simp)).continuousOn
  · intro z hz
    simpa using (low_access hf ha y hy z hz).bound v (by exact_mod_cast hv)

-- end internal

/-- Width ≥ K^{-x} in powers: the result has cap x and keeps the input
estimate (n derivatives in reserve). Indeed the derivatives through order
n commute with blur; so apply `blur_sym` to differentiated input. -/
lemma Low.blur_band (hf : D.Low n b f)
    (hw : K.Blurry w) (hh : Ev (0 < h)) (hl : K.Lo (-x) h)
    (ha : U.Access D (w.reads h)) :
    U.Band n x b (K.blur w h f) := /-impl-/ by
  have hj := smooth_jet hf hw hh hl ha
  refine Band.intro (hj [] n.zero_le).uc (fun v => ?_)
  have hu : (v.take (v.length-n)).length = v.length - n := by simp
  have hv : (v.drop (v.length-n)).length ≤ n := by simp only [List.length_drop]; omega
  simpa only [← pds_append, List.take_append_drop, hu, Nat.sub_zero] using
    (hj _ hv).jet (v.take (v.length-n))

/-- Width ≤ K^{-x} in powers: pay reserve for approximation quality. -/
lemma Low.blur_error (hf : D.Low n b f)
    (hw : K.Blurry w) (hh : Ev (0 < h))
    (hx : 0 ≤ x) (hb : K.Bd (-x) h)
    (ha : U.Access D (w.reach h)) (hm : m ≤ n) :
    U.Low m (b - ((n : ℝ)-m) * x) (K.blur w h f - f) := /-impl-/ by
  refine Low.intro (fun y hy i hi =>
    (hw.blur_error hh (low_access hf ha y hy)).uc i
      (hi.trans (by exact_mod_cast hm))) (fun v hv y hy => ?_)
  refine (hw.jet_error hh (low_access hf ha y hy) v (hv.trans hm)).trans ?_
  have hp : K.Bd (b - ((n:ℝ)-m)*x) (K.val ^ b * h^(n-v.length)) := by
    refine ((K.pow_mag b).bd.mul (hb.pow _)).mono ?_
    rw [Nat.cast_sub (hv.trans hm)]
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hv) hx]
  simp_rw [mul_assoc]
  exact hp.dom.mul_left _

/-- Blurring at a strictly finer scale: error vanishes. -/
lemma Cap.blur_error (hf : D.Cap x f)
    (hw : K.Blurry w) (hh : Ev (0 < h))
    (hx : max x 0 < a) (hb : K.Bd (-a) h)
    (ha : U.Access D (w.reach h)) :
    U.Null (K.blur w h f - f) := /-impl-/ by
  obtain ⟨b, hf⟩ := hf
  intro m c
  obtain ⟨k, hk⟩ := exists_nat_gt ((b + m * max x 0 - c) / (a-max x 0))
  have hp := (le_max_right ..).trans hx.le
  refine ((hf (m+k)).blur_error hw hh hp hb ha (Nat.le_add_right m k)).grow ?_
  rw [Nat.sub_zero, Nat.cast_add]
  linarith only [(div_lt_iff₀ (sub_pos.mpr hx)).mp hk]

lemma Cap.blur_tiny_error (hf : D.Cap x f)
    (hw : K.Blurry w) (hh : Ev (0 < h))
    (hb : K.Negl h) (ha : U.Access D (w.reach h)) :
    U.Null (K.blur w h f - f) := /-impl-/
  hf.blur_error hw hh (lt_add_one _) (hb _) ha

end View

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
