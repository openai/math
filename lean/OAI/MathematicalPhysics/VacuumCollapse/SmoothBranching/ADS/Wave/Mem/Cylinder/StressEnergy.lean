module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cylinder.StressAzimuth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc

/-!
# Energy on the cylinder

Reflecting proof, ADS hcell, stress expansion. Here we obtain the thin-band
estimates, in particular `Copy.side` and `Copy.axial`. The leading stresses
will be the circle longitudinal interaction of two marginals (axial) and
the leading tilt asymmetry test (horizontal). We control both errors by
estimating the potential on the sphere in altitude coordinates, factorizing
its Laplace equation using the absolute-frequency multiplier on the circle.

* Energy estimate: `Test.energy`; the vertical derivative and circle
  multiplier of the potential have explicit predictions, `vertical` and
  `horizontal`.
* Axial stresses: `Test.stamp_two` uses the gain on a longitudinal derivative.
* Horizontal stresses: `Test.stamp_zero` leading test with the actual
  profiles (see Azimuth for conversion to asymmetry).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cylinder

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZPatch KArith

section
open ZoomCalc Set Dens
open scoped ZFast
variable [Zoom]

/-! ## Cylinder regularity and the circle multiplier -/

theorem normalize (φ : K) :
    ∃ m, IntK m ∧ φ - 2*K.pi*m ∈ Icc 0 (2*K.pi) := by
  have hp := mul_pos zero_lt_two K.pi_pos
  obtain ⟨m, hm, h₁, h₂⟩ := IntK.exists_floor (φ/(2*K.pi))
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  exact ⟨m,hm,by karith [h₁],by karith [h₂]⟩

variable [GenericTheory]

/-- Common height radius on one circle. -/
lemma patch_height {f : K → K → K} {s y}
    (h : PatchZ (Function.uncurry f) (s ×ˢ univ)) (per : ∀ y, PeriodicAngle (f y))
    (hy : y ∈ s) :
    ∃ p, ∀ φ, Hol (fun z => f z φ) (disc p y) := by
  obtain ⟨p,k⟩ := h ((CompactZ.singleton y).prod (KModel.compactZ_Icc 0 (2*K.pi)))
    (prod_mono (singleton_subset_iff.mpr hy) (subset_univ _))
  refine ⟨p,fun φ => ?_⟩
  obtain ⟨m,hm,e⟩ := normalize φ
  rw [← show (fun z => f z (φ-2*K.pi*m)) = _ from funext fun z => (per z).sub_period φ hm]
  exact (k.hol (y,φ-2*K.pi*m) ⟨rfl,e⟩).comp (.pair .id (.const _))
    fun _ ht => mem_kBall_prod.mpr ⟨ht,mem_kBall⟩

variable [ArcTheory] [KmanTheory] [ElemTheory]
variable {p : KS2 → K} (h : PatchZ p univ) (ell : K)
include h

omit [KmanTheory] [ArcTheory] [ElemTheory] in
lemma lifts_slice : Lifts (Function.uncurry (slice p ell)) :=
  (lifts_loc ell).post h.lifts

lemma uniform_angle : ∃ b, ∀ y φ, Hol (slice p ell y) (disc b φ) := by
  obtain ⟨b,k⟩ := h.comp patch_orbit (mapsTo_univ ..)
    ((compactZ_ksph _).prod (KModel.compactZ_Icc 0 (2*K.pi))) (subset_univ _)
  refine ⟨b,fun y φ => ?_⟩
  obtain ⟨m,hm,e⟩ := normalize φ
  have eqn : (fun w => p (orbit (loc ell y 0) (w - 2*K.pi*m))) = slice p ell y :=
    funext fun w => by rw [orbit_loc,(loc_periodic ell y).sub_period w hm]; rfl
  rw [← eqn]
  apply (k.hol (loc ell y 0,φ - 2*K.pi*m) ⟨trivial,e⟩).comp
    (.pair (.const (loc ell y 0)) (.sub .id (.const (2*K.pi*m))))
  intro w hw
  refine mem_kBall_prod.mpr ⟨mem_kBall,?_⟩
  change High b ((w-2*K.pi*m)-(φ-2*K.pi*m))
  rwa [sub_sub_sub_cancel_right]

lemma edge_slice (y : K) : Edge (slice p ell y) where
  smooth := by
    obtain ⟨b,k⟩ := uniform_angle h ell
    exact ⟨b, ((LiftsOn.const y).pair .id).post (lifts_slice h ell), fun φ _ => k y φ⟩
  periodic := slice_periodic _ _ _

lemma lifts_slice_drum [FourierTheory] [IntegrationTheory] :
    Lifts (Function.uncurry fun y => drum (slice p ell y)) := by
  obtain ⟨_,k⟩ := uniform_angle h ell
  exact lifts_drum (lifts_slice h ell) (slice_periodic _ _) k

omit h

end

/-! ## Hear and drill estimates -/

section
open ZoomCalc Set Dens
open scoped ZFast

variable [Zoom] {p q : ℝ} {f g : K → K}

lemma beat_delta (f g f' g' : K → K) :
    beat f g - beat f' g' = beat (f-f') g + beat f' (g-g') := by
  change hear _ (drum _) - hear _ (drum _) =
    hear _ (drum _) + hear _ (drum (g-g'))
  rw [drum_sub, hear_sub, sub_hear, sub_add_sub_cancel]

variable [IntegrationTheory] [KmanTheory] [ArcTheory]

lemma parts (hf : Edge f) (hg : Edge g) : hear f (slope g) = - hear (slope f) g :=
  neg_eq_iff_eq_neg.mp (hf.parts hg).symm

variable [FourierTheory]

omit [ArcTheory] [KmanTheory] in
lemma roll (hf : Edge f) (hg : Edge g) : hear f (drum g) = hear (drum f) g :=
  (hf.beat_comm hg).trans (hear_comm ..)

lemma plays_drum (hf : Edge f) :
    Plays p (drum f) ↔ Plays p (slope f) :=
  ⟨fun h => ⟨hf.deriv.lifts,hf.span_drum ▸ h.cost⟩,
   fun h => ⟨hf.thrum.lifts,hf.span_drum.symm ▸ h.cost⟩⟩

omit [ArcTheory] [KmanTheory] in
lemma beat_const (c : K) : beat f (fun _ => c) = 0 := by
  rw [beat,drum_const]
  simp [integralZ_zero]

variable [GenericTheory]

lemma beat_cost (hf : Plays p f) (hg : Edge g) (dh : Plays q (slope g)) :
    Price (p+q) (beat f g) :=
  hf.hears ((plays_drum hg).mpr dh)

lemma beat_price (hf : Edge f) (hg : Edge g)
    (df : Price p (Dens.slope f)) (dg : Price q (Dens.slope g)) :
    Price (p+q) (beat f g) := by
  let C : K → K := fun _ => f 0
  have hc : Edge C := .const _
  have e : beat (f-C) g = beat f g := by
    change hear _ (drum g) = _
    rw [sub_hear,show hear C (drum g) = 0 from (hc.beat_comm hg).trans (beat_const _),
      sub_zero]
    rfl
  rw [← e]
  refine beat_cost (.uniform (hf.sub hc).lifts ?_) hg (.uniform hg.deriv.lifts dg)
  intro φ
  obtain ⟨m,hm,hφ⟩ := normalize φ
  change Price p (f φ - f 0)
  rw [← hf.periodic.sub_period φ hm]
  rcases hφ.1.eq_or_lt with z|z
  · rw [← z,sub_self]; exact .zero
  obtain ⟨x,_,eqn⟩ := mean_valueZ z (hf.lifts.restrict _) (fun x _ => hf.has x)
  have cheap : Price 0 (φ - 2*K.pi*m) :=
    (show Price 0 (2*K.pi) by simpa using (Price.ofNat 2).mul Price.pi_const).of_abs_le
      (by rw [abs_of_pos z]; exact hφ.2.trans (le_abs_self _))
  rw [eqn,sub_zero]
  simpa using (df x).mul cheap

end

/-! ## Column estimates -/

section
namespace Ink
open ZoomCalc Set Dens
open scoped ZFast
variable [Zoom] [GenericTheory] [KmanTheory]
variable {Y : K} {n : ℝ} {f : K → K → K} (hf : Ink Y n f)
include hf

lemma edge (y : K) : Edge (f y) :=
  ⟨smooth_periodic (patch_row hf.smooth y) (hf.per y),hf.per y⟩

variable [IntegrationTheory]

lemma plays (y : K) : Plays 0 (f y) :=
  .uniform (hf.edge y).lifts (hf.value y)

lemma plays_slope [ArcTheory] (y : K) : Plays n (Dens.slope (f y)) :=
  .uniform (hf.edge y).deriv.lifts (hf.slope y)

lemma edge_col (l r : K) : Edge (col f l r) :=
  ⟨smooth_periodic (by zpatch [patch_col hf.smooth]) (per_col hf.per _ _),
    per_col hf.per _ _⟩

variable {p : ℝ}

lemma plays_col {l r : K} (hl : Price p l) (hr : Price p r) : Plays p (col f l r) :=
  .uniform (hf.edge_col _ _).lifts fun φ => by
    simpa using price_col hf.smooth.lifts hf.value hl hr φ

lemma plays_cross (w : Price p Y) {y : K} (hy : |y| ≤ Y) : Plays p (crosscut Y f y) :=
  (hf.plays_col w.neg (price_in w hy)).sub (hf.plays_col (price_in w hy) w)

variable [ArcTheory]

omit [ArcTheory] in
lemma slope_col {l r : K} (hl : Price p l) (hr : Price p r) :
    Price (n+p) (Dens.slope (col f l r)) := by
  intro φ
  rw [Dens.slope,(east_col hf.smooth _ _ _).difZ,add_comm]
  exact price_col (patch_eastward hf.smooth).lifts hf.slope hl hr _

lemma drum_col [FourierTheory] {l r : K} (hl : Price p l) (hr : Price p r) :
    Plays (n+p) (drum (col f l r)) :=
  (plays_drum (hf.edge_col _ _)).mpr
    (.uniform (hf.edge_col _ _).deriv.lifts (hf.slope_col hl hr))

end Ink
end

/-! ## Factorization -/

section
namespace Test
open ZoomCalc Set Dens
open scoped ZFast
variable [Zoom] (t : Test)

/-- Potential slice. -/
def F := slice t.p t.ell

/-- Conformal vertical derivative. -/
def J := slice (tide t.p) t.ell

/-- Source integral, measured to side `e`. -/
def G (e y : K) := (2:K) • col t.q y (e*t.Y)

/-- Corrected first derivative. Its energy will grow towards side `e`
except for a thin error from `G`. -/
def E (e y : K) :=
  t.J y + e • drum (t.F y) + (fun _ => (t.ell*y-e)*t.μ) + t.G e y

/-- Its derivative. -/
def dE (e y : K) :=
  (e*rate t.ell y) • (drum (t.E e y) - drum (t.G e y))

variable {e y : K}

lemma height : t.Y < t.ell⁻¹ := by
  rw [← one_div,lt_div_iff₀ t.ell_pos,mul_comm]
  exact (abs_lt.mp (t.aisle_mem (abs_of_pos t.Y_pos).le)).2

lemma aisle_of (hy : |y| < t.ell⁻¹) : y ∈ aisle t.ell := by
  rw [← one_div,lt_div_iff₀ t.ell_pos,mul_comm] at hy
  change |_ * _| < _
  rwa [abs_mul,abs_of_pos t.ell_pos]

lemma wing_G (he : |e| = 1) (hy : t.Y ≤ e*y) : t.G e y = 0 := by
  have h : col t.q y (e*t.Y) = 0 := by
    funext φ
    unfold col
    simp only [Pi.zero_apply]
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    rw [boxZ_set_k]
    intro z hz
    apply t.q_ink.out
    rcases abs_eq (zero_le_one : (0:K) ≤ 1) |>.mp he with rfl|rfl
    · rw [one_mul] at hy hz
      exact ((uIcc_of_ge hy ▸ hz).1).trans (le_abs_self z)
    · rw [neg_one_mul] at hy hz
      have := (uIcc_of_le (show y ≤ -t.Y by karith [hy]) ▸ hz).2
      karith [this,neg_le_abs z]
  rw [G,h,smul_zero]

variable [IntegrationTheory] [GenericTheory] [KmanTheory]

lemma edge_G (e y : K) : Edge (t.G e y) :=
  (t.q_ink.edge_col _ _).smul _

omit [KmanTheory] in
lemma patch_G (e : K) : PatchZ (Function.uncurry (t.G e)) univ := by
  change PatchZ (fun x : K × K => 2 * col t.q x.1 (e*t.Y) x.2) univ
  zpatch [patch_col t.q_ink.smooth]

variable [ArcTheory] [ElemTheory]

omit [IntegrationTheory] in
lemma edge_F (y : K) : Edge (t.F y) :=
  edge_slice t.smooth _ _

omit [IntegrationTheory] in
lemma edge_J (y : K) : Edge (t.J y) :=
  edge_slice (patch_tide t.smooth) _ _

variable [FourierTheory]

lemma edge_E (e y : K) : Edge (t.E e y) :=
  (((t.edge_J y).add ((t.edge_F y).thrum.smul _)).add (.const _)).add (t.edge_G ..)

lemma lifts_E (e : K) : Lifts (Function.uncurry (t.E e)) :=
  (((lifts_slice (patch_tide t.smooth) t.ell).add
    ((LiftsOn.const e).mul (lifts_slice_drum t.smooth t.ell))).add
    ((((LiftsOn.const t.ell).mul (.fst .id)).sub (.const _)).mul (.const _))).add
    (t.patch_G e).lifts

omit [GenericTheory] [KmanTheory] [ArcTheory] [ElemTheory] in
lemma pole (he : |e| = 1) : t.E e (e*t.ell⁻¹) = 0 := by
  have h : t.ell * (e*t.ell⁻¹) = e := by
    rw [mul_left_comm,mul_inv_cancel₀ t.ell_pos.ne',mul_one]
  have sqh : (t.ell * (e*t.ell⁻¹))^2 = 1 := by rw [h,← sq_abs,he,one_pow]
  rw [E,t.wing_G he (by rw [turn_turn he]; exact t.height.le),J,F,pole_tide t.p sqh,
    pole_slice t.p sqh,drum_const,h,sub_self,zero_mul,smul_zero]
  simp only [← Pi.zero_def,add_zero]

omit [IntegrationTheory] [FourierTheory] [KmanTheory] in
lemma height_F (hy : y ∈ aisle t.ell) : ∃ p, ∀ φ, Hol (fun z => t.F z φ) (disc p y) :=
  patch_height (patch_slice t.smooth _) (slice_periodic _ _) hy

lemma hol_E (e : K) (hy : y ∈ aisle t.ell) :
    ∃ p, ∀ φ, Hol (fun z => t.E e z φ) (disc p y) := by
  obtain ⟨p,hp⟩ := t.height_F hy
  obtain ⟨q,hq⟩ := patch_height (patch_slice (patch_tide t.smooth) _)
    (slice_periodic _ _) hy
  have hG := (t.patch_G e).mono (subset_univ (aisle t.ell ×ˢ univ))
  obtain ⟨r,hr⟩ := patch_height hG (fun z => (t.edge_G e z).periodic) hy
  refine ⟨max (max p q) r,fun φ _ hc m => ?_⟩
  exact (((hq _ hc (fun _ ht => disc_anti (by exact le_max_of_le_left (le_max_right ..))
    (m ht))).add ((Arc.const e).mul (arc_drum (fun _ _ => t.edge_F _)
    (fun _ => hp _ hc (fun _ ht => disc_anti (le_max_of_le_left (le_max_left ..)) (m ht))) φ))).add
    ((((Arc.const t.ell).mul hc).sub (.const _)).mul (.const _))).add
    (hr φ hc fun _ ht => disc_anti (le_max_right ..) (m ht))

omit [IntegrationTheory] [FourierTheory] in
lemma axial (hy : y ∈ aisle t.ell) :
    slice (kRderiv 2 t.p) t.ell y = Dens.slope (t.F y) :=
  funext fun φ => (east t.smooth hy φ).difZ.symm

lemma equation (he : |e| = 1) (hy : y ∈ aisle t.ell) (φ : K) :
    HasDifZ (fun z => t.E e z φ) y 1 (t.dE e y φ) := by
  obtain ⟨_,hp⟩ := t.height_F hy
  have d := has_drum (fun _ _ => t.edge_F _) hp
    ((t.edge_J y).smul (rate t.ell y)) (north t.smooth hy) φ
  have g := col_slope_left t.q_ink.smooth.lifts (e*t.Y) y φ
  apply ((((north_tide t.smooth hy φ).add ((HasDifZ.const e).mul d)).add
    (((has_height t.ell y).sub (.const e)).mul (.const t.μ))).add
    ((HasDifZ.const 2).mul g)).congr_value
  have f₂ : slice (kRderiv 2 (kRderiv 2 t.p)) t.ell y φ =
      Dens.slope (Dens.slope (t.F y)) φ := by
    rw [← t.axial hy]
    exact (east (patch_rotate t.smooth 2) hy φ).difZ.symm
  have l : t.ell * slice (KS2.lap t.p) t.ell y φ = _ := t.lap φ hy
  rw [f₂, eq_neg_of_add_eq_zero_left (t.edge_F y).slope_slope_add,l]
  simp only [dE,E,drum_add,drum_const,drum_smul,Pi.add_apply,Pi.zero_apply,
    Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,smul_eq_mul]
  have he' : e^2 = 1 := by rw [← sq_abs,he,one_pow]
  karith [he' * (rate t.ell y * drum (drum (t.F y)) φ)]

lemma derivative (he : |e| = 1) (hy : y ∈ aisle t.ell) :
    HasDifZ (fun z => hear (t.E e z) (t.E e z)) y 1
      (2 * hear (t.E e y) (t.dE e y)) := by
  obtain ⟨p,h⟩ := t.hol_E e hy
  have k := hasDifZ_integralZ_finite_hol (μ := circleZ)
    (fun φ _ c hc m => (h φ hc m).mul (h φ hc m))
    (fun z _ => ((t.edge_E e z).lifts.mul (t.edge_E e z).lifts).restrict _)
    (show NearZ y (disc p y) from ⟨p,.rfl⟩) 1
  rw [hear, ← integralZ_const_mul]
  exact k.congr_value (integralZ_congr' fun φ _ => ((t.equation he hy φ).mul
    (t.equation he hy φ)).difZ.trans (by karith))

lemma damping (he : |e| = 1) (hy : y ∈ aisle t.ell) :
    0 ≤ e * (2 * hear (t.E e y) (t.dE e y)) +
      2 * rate t.ell y * hear (t.E e y) (drum (t.G e y)) := by
  rw [dE,hear_smul,hear_sub]
  convert mul_nonneg (mul_nonneg zero_le_two (rate_pos t.ell_pos hy).le)
    (show 0 ≤ hear (t.E e y) (drum (t.E e y)) from (t.edge_E e y).beat_nonneg) using 1
  have he' : e^2 = 1 := by rw [← sq_abs,he,one_pow]
  karith [he' * (2 * rate t.ell y *
    (hear (t.E e y) (drum (t.E e y)) - hear (t.E e y) (drum (t.G e y))))]

lemma energy (he : |e| = 1) (hy : |y| ≤ t.Y) : Plays (t.r-2*t.a) (t.E e y) := by
  rw [show t.r-2*t.a = (t.r-t.a)+-t.a by ring]
  refine from_pole t.Y_pos.le t.height t.width he (t.lifts_E e) (t.pole he)
    (fun _ h => t.derivative he (t.aisle_of h)) ?_ ?_ y hy
  · intro z h hwing
    have g := t.damping he (t.aisle_of h)
    rw [t.wing_G he hwing,show drum 0 = 0 from drum_const 0] at g
    simpa [hear] using g
  · intro z h
    have hz := t.aisle_mem h
    have pos := mul_nonneg zero_le_two (rate_pos t.ell_pos hz).le
    have b : Plays (-t.a) (drum (t.G e z)) := by
      rw [G, drum_smul]
      exact ((t.q_ink.drum_col (price_in t.width h) (price_in t.width
        (end_mem he t.Y_pos.le))).smul (Price.ofNat _)).mono (by linarith only [t.gain])
    refine ⟨_, (((Price.ofNat 2).mul (t.cost_rate h)).mul b.cost).mono (by simp), ?_⟩
    rw [mul_assoc _ (span _), mul_comm (span _)]
    exact (neg_le_iff_add_nonneg'.mpr (t.damping he hz)).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cs (t.edge_E e z).lifts b.lifts)) pos)

lemma vertical (hy : |y| ≤ t.Y) : Plays (t.r-2*t.a) (t.J y - crosscut t.Y t.q y) := by
  have e : t.J y - crosscut t.Y t.q y =
      (2:K)⁻¹ • (t.E 1 y + t.E (-1) y) - fun _ => t.ell*y*t.μ := by
    rw [crosscut,col_symm t.q_ink.smooth.lifts (-t.Y) y]
    funext φ
    simp only [E,G,one_mul,neg_one_mul,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
      Pi.sub_apply,Pi.neg_apply]
    karith
  rw [e]
  refine (((((t.energy abs_one hy).add (t.energy (by simp) hy)).smul
    (show Price 0 (2:K)⁻¹ from ?_)).mono (by simp)).sub
      (.const (((t.cost_height hy).mul t.mass).mono (by linarith))))

  exact Price.one.of_abs_le (by norm_num)

lemma horizontal (hy : |y| ≤ t.Y) :
    Plays (t.r-2*t.a) (drum (t.F y) - (fun _ => t.μ) + stack t.Y t.q) := by
  have e : drum (t.F y) - (fun _ => t.μ) + stack t.Y t.q =
      (2:K)⁻¹ • (t.E 1 y - t.E (-1) y) := by
    rw [stack,← col_chain t.q_ink.smooth.lifts (-t.Y) y,col_symm t.q_ink.smooth.lifts (-t.Y) y]
    funext φ
    simp only [E,G,one_mul,neg_one_mul,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
      Pi.sub_apply,Pi.neg_apply]
    karith
  rw [e]
  have b : Price 0 (2:K)⁻¹ := Price.one.of_abs_le (by norm_num)
  exact (((t.energy abs_one hy).sub (t.energy (by simp) hy)).smul b).mono (by simp)

lemma plays_J (hy : |y| ≤ t.Y) : Plays (-t.a) (t.J y) := by
  have h := ((t.vertical hy).mono (by linarith only [t.thin])).add
    (t.q_ink.plays_cross t.width hy)
  rwa [sub_add_cancel] at h

lemma plays_slope_F (hy : |y| ≤ t.Y) : Plays (-t.a) (slope (t.F y)) := by
  have h := (((t.horizontal hy).mono (by linarith only [t.thin])).sub
    (t.q_ink.plays_col t.width.neg t.width)).add (Plays.const t.mass)
  rw [stack,add_sub_cancel_right,sub_add_cancel] at h
  exact (plays_drum (t.edge_F y)).mp h

end Test
end

/-! ## Sideways stress -/

section
namespace Test
open ZoomCalc Set Dens
open scoped ZFast
variable [Zoom] (t : Test) {y : K}

def flux (y : K) := K.sin * Dens.slope (t.F y) + (t.ell*y) • (K.cos * t.J y)

lemma twist_eq (y : K) :
    integralZ circleZ (twist t.Y t.q t.u t.v y) =
      2 * hear (t.v y) (K.sin * t.q y) -
      hear (Dens.slope (t.u y)) (K.sin * crosscut t.Y t.q y) := by
  rw [hear,hear, ← integralZ_const_mul, ← integralZ_sub]
  apply integralZ_congr'
  intro φ _
  simp only [twist,eastward,Pi.mul_apply,Dens.slope]
  karith

variable [ArcTheory] [GenericTheory] [KmanTheory] [ElemTheory]

omit [ArcTheory] in
lemma sine : Edge K.sin :=
  ⟨smooth_periodic (by zpatch) .sin,.sin⟩

omit [ArcTheory] in
lemma cosine : Edge K.cos :=
  ⟨smooth_periodic (by zpatch) .cos,.cos⟩

lemma edge_flux (y : K) : Edge (t.flux y) :=
  (sine.mul (t.edge_F y).deriv).add ((cosine.mul (t.edge_J y)).smul _)

variable [IntegrationTheory]

lemma sideways (hy : y ∈ aisle t.ell) :
    rim t.ell y * t.stamp 0 y - integralZ circleZ (twist t.Y t.q t.u t.v y) =
      rate t.ell y * hear (Dens.slope (t.v y)) (t.flux y)
      - t.ell*t.μ * hear (t.v y) K.sin
      + (t.ell*y) * hear (Dens.slope (t.u y)) (K.cos * Dens.slope (t.F y))
      - hear (Dens.slope (t.u y)) (K.sin * (t.J y - crosscut t.Y t.q y)) := by
  let s := slice (kRderiv 0 t.p) t.ell
  have e : rim t.ell y • (s y) = K.sin * t.J y - (t.ell*y) • (K.cos * Dens.slope (t.F y)) := by
    funext φ
    rw [← t.axial hy]
    simp only [Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,smul_eq_mul,J]
    rw [← mul_assoc (t.ell*y)]
    exact side t.smooth hy φ
  have f : rim t.ell y • (fun φ => difZ (fun z => s z φ) y 1) =
      (2:K) • (K.sin * t.q y) - (t.ell*t.μ) • K.sin - rate t.ell y • Dens.slope (t.flux y) := by
    funext φ
    simp only [s,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,smul_eq_mul,side_stress t.smooth hy]
    have l : t.ell * slice (KS2.lap t.p) t.ell y φ = _ := t.lap φ hy
    rw [l,Dens.slope,flux,← t.axial hy]
    -- Match grouping under derivative.
    simp only [Pi.add_def,Pi.smul_def,Pi.mul_def,J,smul_eq_mul,
      mul_assoc (t.ell*y)]
    karith
  have es : Edge (s y) := edge_slice (patch_rotate t.smooth 0) _ y
  change _ * (hear (t.u y) (Dens.slope (s y)) +
    hear _ (fun φ => difZ (fun z => s z φ) y 1)) - _ = _
  rw [twist_eq,mul_add,parts (t.u_ink.edge y) es,mul_neg,← hear_smul,e,
    ← hear_smul (t.v y),f,mul_sub K.sin]
  simp only [hear_sub,hear_smul,parts (t.v_ink.edge y) (t.edge_flux y)]
  karith

omit [ElemTheory] in
lemma twist_cost (hy : |y| ≤ t.Y) :
    Price (-t.a) (integralZ circleZ (twist t.Y t.q t.u t.v y)) := by
  rw [twist_eq]
  exact (((Price.ofNat _).mul ((t.v_ink.plays y).hears (t.q_ink.plays y).sin)).mono
    (by linarith only [t.a_nonneg])).sub
    (((t.u_ink.plays_slope y).hears (t.q_ink.plays_cross t.width hy).sin).mono
      (by linarith only [t.gain]))

variable [FourierTheory]

lemma plays_flux (hy : |y| ≤ t.Y) : Plays (-t.a) (t.flux y) :=
  (t.plays_slope_F hy).sin.add
    (((t.plays_J hy).cos.smul (t.cost_height hy)).mono (by linarith only [t.thin]))

lemma stamp_zero (hy : |y| ≤ t.Y) :
    Price (t.r-2*t.a) (t.stamp 0 y - integralZ circleZ (twist t.Y t.q t.u t.v y)) := by
  let T := integralZ circleZ (twist t.Y t.q t.u t.v y)
  let h := rim t.ell y
  have p : Price (t.r-2*t.a) (h*t.stamp 0 y - T) := by
    unfold h T
    rw [t.sideways (t.aisle_mem hy)]
    have s : Plays 0 K.sin := .uniform sine.lifts fun _ => .sin _
    refine ((((t.cost_rate hy).mul ((t.v_ink.plays_slope y).hears
      (t.plays_flux hy))).mono ?_).sub
      (((t.cost.mul t.mass).mul ((t.v_ink.plays y).hears s)).mono ?_) |>.add
      (((t.cost_height hy).mul ((t.u_ink.plays_slope y).hears (t.plays_slope_F hy).cos)).mono
        ?_)).sub
      (((t.u_ink.plays_slope y).hears (t.vertical hy).sin).mono ?_)
    all_goals linarith only [t.a_nonneg,t.gain]
  have q := (t.cost_rim hy).inv.1.mul (p.sub (((t.cost_rim_sub hy).mul
    (t.twist_cost hy)).mono (by linarith only)))
  change Price _ (h⁻¹ * (_ - (h-1)*T)) at q
  have e : h*t.stamp 0 y - T - (h-1)*T = h * (t.stamp 0 y - T) := by karith
  rwa [e,inv_mul_cancel_left₀ (show h ≠ 0 from (t.cost_rim hy).ne_zero), neg_zero, zero_add] at q

/-! ## Axial stress -/

lemma axial_rate (hy : y ∈ aisle t.ell) :
    t.stamp 2 y - beat (t.u y) (stack t.Y t.q) =
    -(hear (drum (t.u y)) (drum (t.F y) - (fun _ => t.μ) + stack t.Y t.q)
      + rate t.ell y * hear (slope (t.v y)) (t.J y)) := by
  have e : (fun φ => difZ (fun z => slice (kRderiv 2 t.p) t.ell z φ) y 1) =
      rate t.ell y • Dens.slope (t.J y) :=
    funext fun φ => by
      rw [(north_east t.smooth hy φ).difZ, ← (east (patch_tide t.smooth) hy φ).difZ]
      rfl
  have u := t.u_ink.edge y
  have f := t.edge_F y
  have z := roll u (.const t.μ)
  rw [show hear (t.u y) (drum (fun _ => t.μ)) = 0 from beat_const _] at z
  have d : hear (drum (t.u y)) (drum (t.F y)) =
      hear (slope (t.u y)) (slope (t.F y)) := u.dirichlet f
  have b : beat (t.u y) (stack t.Y t.q) = _ := roll u (t.q_ink.edge_col (-t.Y) t.Y)
  simp only [stamp,e]
  change hear _ (slope (slice (kRderiv _ t.p) _ y)) + _ - _ = _
  rw [t.axial hy,hear_smul,b,parts u f.deriv,parts (t.v_ink.edge y) (t.edge_J y),
    hear_add,hear_sub,← z,d,stack]
  karith

lemma stamp_two (hy : |y| ≤ t.Y) :
    Price (t.n+t.r-2*t.a) (t.stamp 2 y - beat (t.u y) (stack t.Y t.q)) := by
  rw [t.axial_rate (t.aisle_mem hy)]
  have p := (plays_drum (t.u_ink.edge y)).mpr (t.u_ink.plays_slope y)
  exact (((p.hears (t.horizontal hy)).mono (by linarith only)).add
    (((t.cost_rate hy).mul ((t.v_ink.plays_slope y).hears (t.plays_J hy))).mono
      (by linarith only [t.a_nonneg]))).neg

omit [ArcTheory] [ElemTheory] in
lemma integrate :
    t.stress 2 - beat (stack t.Y t.u) (stack t.Y t.q) =
      ∫ᶻ y in -t.Y..t.Y, t.stamp 2 y - beat (t.u y) (stack t.Y t.q) := by
  rw [stress,integralZ_sub]
  unfold beat
  congr 1
  rw [integralZ_swap_finite]
  · simp only [integralZ_mul_const,stack,col]
  · exact t.u_ink.smooth.lifts.restrict _ |>.mul
      (LiftsOn.id.snd.post (t.q_ink.edge_col _ _).thrum.lifts)

lemma axial_error :
    Price (t.n+t.r-3*t.a) (t.stress 2 - beat (stack t.Y t.u) (stack t.Y t.q)) := by
  rw [t.integrate]
  refine (t.fee ((t.lifts_stamp 2).sub (LiftsOn.integralZ_finite ?_))
    (fun _ => t.stamp_two)).mono (by linarith only)
  exact t.u_ink.smooth.lifts.restrict _ |>.mul
    (LiftsOn.id.snd.post (t.q_ink.edge_col _ _).thrum.lifts)

lemma axial_size (h : t.n ≤ t.r) :
    Price (2*t.n-3*t.a) (t.stress 2) := by
  have b := beat_price (t.u_ink.edge_col _ _) (t.q_ink.edge_col _ _)
    (t.u_ink.slope_col t.width.neg t.width) (t.q_ink.slope_col t.width.neg t.width)
  have a := (t.axial_error.mono (show 2*t.n-3*t.a ≤ _ by linarith only [h])).add
    (b.mono (by linarith only [t.a_nonneg]))
  unfold stack at a
  rwa [sub_add_cancel] at a

end Test
end

open ZoomCalc Set Dens
open scoped ZFast

variable [Zoom] [IntegrationTheory] [GenericTheory] [KmanTheory]

omit [GenericTheory] [IntegrationTheory] [KmanTheory] in
lemma stack_sub (Y : K) (f g : K → K → K) : stack Y (f-g) = stack Y f - stack Y g := by
  funext φ
  simp only [stack,col,Pi.sub_apply,integralZ_sub]

lemma Ink.stack_diff {f g : K → K → K} {Y : K} {n d p : ℝ}
    (hf : Ink Y n f) (hg : Ink Y n g) (w : Price p Y)
    (diff : ∀ y φ, Price d (f y φ - g y φ)) :
    Plays (p+d) (stack Y f - stack Y g) := by
  refine Plays.uniform ((hf.edge_col _ _).lifts.sub (hg.edge_col _ _).lifts) ?_
  rw [← stack_sub]
  exact price_col (f := f-g) (hf.smooth.lifts.sub hg.smooth.lifts) diff w.neg w

namespace Copy
variable [ArcTheory] [ElemTheory] [FourierTheory]
variable {t : Test} (k : Copy t)

lemma side :
    Price (k.d+k.g-3*t.a) (t.stress 0 - traceTest k.C k.U k.V) :=
  (k.compare_trace (p := k.d+k.g-2*t.a) (by linarith only [t.a_nonneg])
    (fun _ h => (t.stamp_zero h).mono (by linarith only [k.cap]))).mono (by linarith only)

lemma axial :
    Price (k.d+t.n-3*t.a) (t.stress 2 - beat (stack' k.u) (stack' k.q)) := by
  rw [k.u_ink.stack_eq t.Y_pos.le,k.q_ink.stack_eq t.Y_pos.le]
  refine (t.axial_error.mono (by linarith only [k.cap,k.g_nonneg])).sub_trans ?_
  unfold stack
  rw [beat_delta,(k.u_ink.edge_col _ _).beat_comm
    ((t.q_ink.edge_col _ _).sub (k.q_ink.edge_col _ _))]
  exact ((beat_cost (t.u_ink.stack_diff k.u_ink t.width k.du) (t.q_ink.edge_col _ _)
    (.uniform (t.q_ink.edge_col _ _).deriv.lifts
      (t.q_ink.slope_col t.width.neg t.width))).add
    (beat_cost (t.q_ink.stack_diff k.q_ink t.width k.dq) (k.u_ink.edge_col _ _)
      (.uniform (k.u_ink.edge_col _ _).deriv.lifts
        (k.u_ink.slope_col t.width.neg t.width)))).mono
    (by linarith only [t.a_nonneg])

end Copy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cylinder
