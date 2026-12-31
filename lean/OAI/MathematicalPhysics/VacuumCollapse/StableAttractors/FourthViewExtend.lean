module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewAccess
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Harbor extension estimates

Exact CK extension with closed domain and local bounds in views.
Cones pointing into the past support prefix regularity and growth weights.
The `Access` predicate expresses which sampling points are covered by
the input view, with their weights.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set

variable {d : ℕ}

namespace Harbor

variable {H : Harbor d} {x : X d}

lemma Valid.shrink (hv : H.Valid) {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ H.δ) :
    (H.shrink δ).Valid := /-impl-/ by
  refine ⟨hv.closed, hδ, hs.trans hv.le_one, fun x hx => ?_⟩
  obtain ⟨v, hn, ha, hp⟩ := hv.allows x hx
  exact ⟨v, hn, fun y hy hy' w hw t ht =>
    ha y hy (hy'.trans hs) w (hw.trans hs) t ⟨ht.1, ht.2.trans hs⟩,
    fun i hi => (hp i hi).trans (neg_le_neg hs)⟩

lemma Valid.picks_self (hv : H.Valid) (hx : x ∈ H.D) :
    x ∈ H.picks x := /-impl-/
  ⟨hx, by simpa using hv.pos.le, fun _ _ => le_rfl⟩

lemma pastAperture_le (s : Set (X (d+1))) : pastAperture s ≤ 0.01 := /-impl-/
  min_le_left ..

-- begin internal

private lemma apertures (s : Set (X (d+1))) :
    BddAbove {δ | Valid ⟨s, δ, some 0⟩} :=
  ⟨1, fun _ h => Valid.le_one h⟩

-- end internal

lemma bestPast_valid {s : Set (X (d+1))} {δ : ℝ}
    (h : Valid ⟨s, δ, some 0⟩) : (bestPast s).Valid := /-impl-/ by
  let t := {δ | Valid ⟨s, δ, some 0⟩}
  have hp : 0 < sSup t := h.pos.trans_le (le_csSup (apertures s) h)
  have hlt : pastAperture s < sSup t :=
    lt_of_le_of_lt (min_le_right ..) (half_lt_self hp)
  obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup ⟨δ, h⟩ hlt
  exact Valid.shrink ha (lt_min (by norm_num) (half_pos hp)) hlt.le

lemma le_pastAperture {s : Set (X (d+1))} {δ : ℝ}
    (h : Valid ⟨s, δ, some 0⟩) : min 0.01 (δ/2) ≤ pastAperture s := /-impl-/
  min_le_min le_rfl (by gcongr; exact le_csSup (apertures s) h)

/-! ## Inward cones and `CKCones`

CK requires a direction even near the domain. Shrink aperture and
pick one from the domain. Far away a past direction suffices.
-/

-- begin internal

private lemma dirs_of_close {w v : X d} (hw : dist w v ≤ H.δ)
    (hp : ∀ i ∈ H.past, v i ≤ -H.δ) :
    w ∈ H.dirs := by
  intro i hi
  rw [dist_eq_norm] at hw
  have : w i - v i ≤ H.δ :=
    (le_abs_self _).trans ((norm_le_pi_norm (w-v) i).trans hw)
  linarith [hp i hi]

private lemma Valid.inward (h : H.Valid) (hx : x ∈ H.D)
    {u v : X d} (hv : H.Allows x v) (hn : ‖v‖ ≤ 1)
    (hu : dist u v ≤ H.δ) {t : ℝ} (ht : 0 ≤ t) (hsmall : t < H.δ/4) :
    x + t • u ∈ H.picks x := by
  have hp := h.pos
  rcases ht.eq_or_lt with rfl | ht'
  · rw [zero_smul, add_zero]
    exact h.picks_self hx
  refine ⟨interior_subset (hv.1 x (subset_closure hx) (by simpa using hp.le) u hu
    t ⟨ht', by linarith⟩), ?_, fun i hi => ?_⟩
  · have tri : ‖u‖ ≤ dist u v + ‖v‖ := by simpa using dist_triangle u v 0
    have h2 : ‖u‖ ≤ 2 := by linarith [h.le_one]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left h2 ht).trans (by linarith)
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht
      (dirs_of_close hu hv.2 i hi))

private lemma Valid.cones (hv : H.Valid) :
    CKCones H.D H.dirs (H.δ/4) (H.δ/4) := by
  have hp := hv.pos
  have hb := hv.le_one
  have hs : H.δ/4 ≤ H.δ := by linarith
  refine ⟨by positivity, by positivity, hs.trans hb, hs.trans hb, fun x => ?_⟩
  by_cases h : ∃ y ∈ closure H.D, dist y x ≤ H.δ/4
  · obtain ⟨z, hz, hz'⟩ := h
    rw [hv.closed.closure_eq] at hz
    obtain ⟨v, hn, ha, hp'⟩ := hv.allows z hz
    refine ⟨v, hn, fun w hw => ⟨dirs_of_close (hw.trans hs) hp', fun y hy hy' t ht =>
      ha y hy ?_ w (hw.trans hs) t ⟨ht.1, ht.2.trans hs⟩⟩⟩
    linarith [dist_triangle_right y z x]
  · refine ⟨fun _ => -1, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => by simp),
      fun w hw => ⟨dirs_of_close (hw.trans hs) (fun _ _ => neg_le_neg hb),
        fun y hy hy' => (h ⟨y, hy, hy'⟩).elim⟩⟩

private lemma Valid.reads (hv : H.Valid) :
    ckReads H.D H.dirs (H.δ/4) x ⊆ H.picks x := by
  rintro y ⟨hy, hd, t, ht, v, h, rfl⟩
  refine ⟨interior_subset hy, hd.trans (by linarith [hv.pos]), fun i hi => ?_⟩
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1.le (h i hi))

-- end internal

namespace Valid
variable (hv : H.Valid) {k : ℕ∞}
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {f g : X d → F}
include hv

/-! ## Local properties of exact extension -/

lemma extend_eq (f : X d → F) (hx : x ∈ H.D) :
    H.extend f x = f x := /-impl-/
  hv.cones.ckExtend_eqOn f (subset_closure hx)

lemma extend_congr (he : EqOn f g (H.picks x)) :
    H.extend f x = H.extend g x := /-impl-/ by
  by_cases hx : x ∈ H.D
  · rw [hv.extend_eq _ hx, hv.extend_eq _ hx]
    exact he (hv.picks_self hx)
  · exact hv.cones.ckExtend_congr (by rwa [hv.closed.closure_eq]) (he.mono hv.reads)

lemma extend_translate {z : X d} (hz : ∀ y, y + z ∈ H.D ↔ y ∈ H.D)
    (f : X d → F) (x : X d) :
    H.extend f (x + z) = H.extend (fun y => f (y + z)) x := /-impl-/
  hv.cones.ckExtend_period hz f x

lemma extend_periodic {z : X d} (hz : ∀ y, y + z ∈ H.D ↔ y ∈ H.D)
    (hf : Function.Periodic f z) :
    Function.Periodic (H.extend f) z := /-impl-/ by
  intro x
  rw [hv.extend_translate hz, funext hf]

lemma extend_zero : H.extend (0 : X d → F) = 0 := /-impl-/
  hv.cones.ckExtend_zero

lemma extend_zero_if (hf : ∀ y ∈ H.picks x, f y = 0) :
    H.extend f x = 0 := /-impl-/ by
  calc
    H.extend f x = H.extend 0 x := hv.extend_congr (fun {y} hy => hf y hy)
    _ = 0 := by rw [hv.extend_zero]; rfl

lemma extend_cAt (hf : COn k f (H.picks x)) : CAt k (H.extend f) x := /-impl-/ by
  have finite (n : ℕ) (hn : n ≤ k) : CAt n (H.extend f) x := by
    refine hv.cones.ckExtend_cAt (fun hx => ?_) (hf.continuousOn.mono hv.reads)
    rw [hv.closed.closure_eq] at hx
    exact ((hf x (hv.picks_self hx)).lower hn).ckAt H.D
  cases k with
  | top => exact contDiffAt_infty.mpr fun n => finite n le_top
  | coe n => exact finite n le_rfl

lemma extend_pds (hf : COn k f (H.picks x)) (hx : x ∈ H.D)
    (v : List (Fin d)) (hv' : v.length ≤ k) :
    pds v (H.extend f) x = pds v f x := /-impl-/ by
  refine pds_eq_boundary (s := H.D) ?_ ?_ v
    ((hv.extend_cAt hf).lower hv') ((hf x (hv.picks_self hx)).lower hv')
  · rwa [hv.cones.lipDomain.closure_interior, hv.closed.closure_eq]
  · filter_upwards [self_mem_nhdsWithin] with z hz using hv.extend_eq f hz

/-! ## Linearity -/

lemma extend_clm
    (hf : ContinuousOn f (H.picks x)) (L : F →L[ℝ] G) :
    H.extend (fun y => L (f y)) x = L (H.extend f x) := /-impl-/
  hv.cones.ckExtend_clm (hf.mono hv.reads) L

lemma extend_smul
    (hf : ContinuousOn f (H.picks x)) (a : ℝ) :
    H.extend (fun y => a • f y) x = a • H.extend f x := /-impl-/
  hv.cones.ckExtend_smul (hf.mono hv.reads) a

lemma extend_add
    (hf : ContinuousOn f (H.picks x)) (hg : ContinuousOn g (H.picks x)) :
    H.extend (fun y => f y + g y) x = H.extend f x + H.extend g x := /-impl-/
  hv.cones.ckExtend_add (hf.mono hv.reads) (hg.mono hv.reads)

lemma extend_sub
    (hf : ContinuousOn f (H.picks x)) (hg : ContinuousOn g (H.picks x)) :
    H.extend (fun y => f y - g y) x = H.extend f x - H.extend g x := /-impl-/
  hv.cones.ckExtend_sub (hf.mono hv.reads) (hg.mono hv.reads)

end Valid
end Harbor

variable {K : Scale} {H : ℋ (Harbor d)}

/-! ## Power estimates -/

namespace View

lemma picks_access : (all K (X d)).Access (of K H.D) H.picks := /-impl-/
  all_access_of (Ev.all fun _ _ hy => hy.1)

lemma picks_self_access : (of K H.D).Access (of K H.D) H.picks := /-impl-/
  of_access (Ev.all fun _ _ _ hy => hy.1)

lemma picks_before {H : ℋ (Harbor (d+1))} (hp : Ev (H.past = some 0)) :
    Ev (∀ x, ∀ y ∈ H.picks x, y 0 ≤ x 0) := /-impl-/
  hp.mono fun hp _ _ hy => hy.2.2 _ hp

lemma bestPast_before (s : ℋ (Set (X (d+1)))) :
    Ev (∀ x, ∀ y ∈ (Harbor.bestPast s).picks x, y 0 ≤ x 0) := /-impl-/
  picks_before (Ev.all rfl)

end View

namespace Scale

lemma safe_bestPast {s : ℋ (Set (X (d+1)))} {δ : ℋ ℝ}
    (h : K.Safe ⟨s, δ, some 0⟩) : K.Safe (Harbor.bestPast s) := /-impl-/ by
  refine ⟨h.1.mono fun hv => Harbor.bestPast_valid hv, ?_⟩
  change K.Lo 0 (Harbor.pastAperture s)
  have hlo : K.Lo 0 (δ * 0.01) :=
    (h.2.mul (K.const_mag (by norm_num : (0.01:ℝ) ≠ 0)).lo).mono (by norm_num)
  refine hlo.mono_left ?_
  evt [h.1] with hv
  have hp : 0 < δ := hv.pos
  have hb : δ ≤ 1 := hv.le_one
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ δ * 0.01)]
  exact le_trans (le_min (by linarith) (by linarith))
    ((Harbor.le_pastAperture hv).trans (le_abs_self _))

lemma Safe.shrink (h : K.Safe H) {δ : ℋ ℝ}
    (hs : Ev (δ ∈ Ioc 0 H.δ)) (hδ : K.Lo 0 δ) :
    K.Safe (H.shrink δ) := /-impl-/
  ⟨(h.1.and hs).mono fun h => h.1.shrink h.2.1 h.2.2, hδ⟩

-- begin internal

private lemma fourth (h : K.Safe H) : K.Lo 0 (H.δ/4) := by
  simp_rw [div_eq_mul_inv]
  exact (h.2.mul (K.const_mag (by norm_num : (4:ℝ)⁻¹ ≠ 0)).lo).mono (by norm_num)

-- end internal

/-- On a safe domain with self-access to the picked samples,
views are regular (at any cap). -/
lemma Safe.reg_of_access {U : View K (X d)} {a : ℝ}
    (h : K.Safe H) (hu : ∀ x : ℋ (X d), U.has x → Ev (x ∈ H.D))
    (ha : U.Access U H.picks) :
    U.Reg a := /-impl-/ by
  intro x hx
  have hx' := hu x hx
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp ((h.1.and hx').mono fun h => h.1.allows x h.2)
  refine ⟨v, H.δ, Bd.of_le (by simpa using hv.mono fun h => h.1),
    h.1.mono (fun h => h.pos), h.2, fun u hu r hr t ht ht' => ha x hx _ ?_⟩
  have hr' : -r < 0 := neg_neg_of_pos ((le_max_right ..).trans_lt hr)
  evt [h.1, hx', hv, hu, ht', ht.ev_lt (fourth h) hr'] with h hx hv hu ht hsmall
  have hp := h.pos
  rw [Real.norm_of_nonneg ht, Real.norm_of_nonneg (by positivity)] at hsmall
  exact h.inward hx hv.2 hv.1 hu ht hsmall

lemma Safe.reg (h : K.Safe H) {a : ℝ} : (View.of K H.D).Reg a := /-impl-/
  h.reg_of_access (fun _ h => h) View.picks_self_access

lemma Safe.extend_sym {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k : ℕ∞} {f : ℋ (X d → F)} {x : ℋ (X d)} {r s : ℋ ℝ}
    (h : K.Safe H) (hr : K.Lo 0 r)
    (hf : ∀ y : ℋ (X d), Ev (y ∈ H.picks x) →
      K.g.Sym k f y (fun _ => r) s) :
    K.g.Sym k (H.extend f) x (fun _ => r) s := /-impl-/ by
  have hb : K.Bd 0 (H.δ/4)⁻¹ := by simpa using (fourth h).inv
  refine Gauge.sym_ckExtend (h.1.mono fun h => h.cones) (hb.dom_of_lo hr)
    (Bd.zero_iff.mp hb) (fun hx j hj => ?_) (fun y hy => hf y ?_)
  · have hx' : Ev (x ∈ H.picks x) := by
      evt [hx, h.1] with hx hv
      rw [hv.closed.closure_eq] at hx
      exact hv.picks_self hx
    exact ((hf x hx').uc j hj).mono fun h => h.ckAt _
  · exact (h.1.and hy).mono fun h => h.1.reads h.2

end Scale

namespace View

variable {D U : View K (X d)}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : ℋ (X d → F)} {n : ℕ} {a b : ℝ}

/-- Simultaneous C^k extension preserves local `Low` bounds. -/
lemma Low.ck_extend (hf : D.Low n b f)
    (h : K.Safe H) (ha : U.Access D H.picks) :
    U.Low n b (H.extend f) := /-impl-/ by
  intro x hx
  refine h.extend_sym (K.const_mag one_ne_zero).lo (fun y hy => ?_)
  obtain ⟨hy, hw⟩ := ha x hx y hy
  exact (hf y hy).mono (hw.mul_right _)

lemma Band.ck_extend (hf : D.Band n a b f)
    (h : K.Safe H) (ha : U.Access D H.picks) :
    U.Band n a b (H.extend f) := /-impl-/
  fun m => (hf m).ck_extend h ha

lemma Cap.ck_extend (hf : D.Cap a f)
    (h : K.Safe H) (ha : U.Access D H.picks) :
    U.Cap a (H.extend f) := /-impl-/ by
  obtain ⟨b, hf⟩ := hf
  exact ⟨b, hf.ck_extend h ha⟩

lemma Null.ck_extend (hf : D.Null f)
    (h : K.Safe H) (ha : U.Access D H.picks) :
    U.Null (H.extend f) := /-impl-/
  fun n b => (hf n b).ck_extend h ha

lemma Low.ck_extend_error (hf : D.Low n b f)
    (h : K.Safe H) (ha : U.Access D H.picks)
    (hu : ∀ x : ℋ (X d), U.has x → Ev (x ∈ H.D)) :
    U.Low n a (H.extend f - f) := /-impl-/ by
  intro x hx
  have hr := hf.cOn_reads ha x hx
  have hs := (h.1.and hr).and (hu x hx)
  refine ⟨fun k hk => hs.mono fun ⟨⟨hv, hr⟩, hx⟩ =>
    ((hv.extend_cAt hr).lower hk).sub ((hr x (hv.picks_self hx)).lower hk),
    fun w hw _ => Gauge.Dom.zero.congr ?_⟩
  evt [hs] with hs
  obtain ⟨⟨hv, hr⟩, hx⟩ := hs
  symm
  exact (pds_sub w ((hv.extend_cAt hr).lower hw)
    ((hr x (hv.picks_self hx)).lower hw)).trans
    (sub_eq_zero.mpr (hv.extend_pds hr hx w hw))

lemma Cap.ck_extend_error (hf : D.Cap a f)
    (h : K.Safe H) (ha : U.Access D H.picks)
    (hu : ∀ x : ℋ (X d), U.has x → Ev (x ∈ H.D)) :
    U.Null (H.extend f - f) := /-impl-/ by
  obtain ⟨_, hf⟩ := hf
  exact fun n _ => (hf n).ck_extend_error h ha hu

end View

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
