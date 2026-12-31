module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-!
# Operator laws and tube preservation

First, differentiate the exact operator covariance (via `Dial`) to
get Ward identities. We package the global laws (`detail`) pending
tube preservation.

Then, unwrap the operator integral in latitude coordinates. On a tube
with angular momentum of size d^(-b), b > p (bandwidth), we get exact
cancellation for an operator regularized at d^g angle scale,
p ≤ g < b. For this, do the longitude integral first; use a translating
window and the FilmHol condition to force Fourier support near G. Thus
we can subtract such a coarse regularization, leaving only an operator
with support at angular jumps smaller than the bandwidth range.

On this residual:
* Unwrap near the strip (input latitude near equator, output near it
  as well), no period issues.
* Energy support also propagates on the tube scale: the time test signal
  has frequency cutoff after trimming away irrelevant late/early times.
* FilmHol propagates: hold angular and energy jumps fixed and use that
  the chord squared still behaves regularly even at very small scales.

Pass to limit to obtain the tube theorem and thus `TideDetail`. These
ingredients through coarse cancellation will also be used for the more
specific normal-symbol calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped ZoomCalc.ZMove

section
open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

-- Carry common background through the internal analytic lemmas.

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [FourierTheory] [KAreaRender] [KAreaSym] [SpinTheory] [PolarTheory] [KGeom]
set_option linter.unusedSectionVars false
variable [TubeTheory] [MomentTheory] [KPolarAPI]

open Tide
attribute [local instance] actualTide

section
variable [Zoom] {m p : ℝ} {x y : Rad} {χ : Signal}

lemma test_price (h : Test p χ) : ∃ m, Price m χ := by
  have b : PhaseBand 0 p χ :=
    ⟨h.reg.liftsOn, fun _ ht => (h.cut ht).mono (neg_zero.le), fun t => h.reg.hol t trivial⟩
  exact b.exists_price

lemma lifts_tide (h : Test p χ) : Lifts (tideOnly χ) :=
  h.reg.liftsOn.pair (.const _)

lemma price_tide (h : Price m χ) : Price m (tideOnly χ) :=
  fun t => ⟨h t, .zero⟩

lemma dial_time (hp : 0 ≤ p) (h : Test p χ) (hm : Price m χ) :
    Dial p m (fun t u => tideOnly χ (u-t)) (-tideOnly (Tide.grad χ)) where
  radius := hp
  lifts t _ := (lifts_tide h).comp (.sub .id (.const _)) (fun _ _ => trivial)
  price t _ u := price_tide hm _
  hol u _ hs hd :=
    (h.reg.hol u trivial (.sub (.const _) hs) (by
      intro t ht
      change High p (_ - _)
      rw [sub_sub_cancel_left]
      apply High.neg
      simpa only [disc, Set.mem_ofPred_eq, sub_zero] using hd ht)).pair (.const _)
  has u := by
    have g : HolAt χ (u-0) := (h.reg.hol _ trivial).at_disc mem_disc_self
    have f := (HasDifZ.sub (HasDifZ.const u)
      (HasDifZ.id (x:=0) (v:=1))).comp g
    rw [zero_sub, g.difZ_eq_smul, neg_one_smul, sub_zero] at f
    change HasDifZ _ _ _ ((-_,-(0:V)))
    rw [neg_zero]
    exact f.pair (.const _)

lemma ward_time (hp : 0 ≤ p) (h : Test p χ) (hx : RadBand p x) :
    (kip2 x (op (Tide.grad χ) x)).re =
      2 * (kip2 (op χ x) (KC.I • mADens 1 x)).re := by
  obtain ⟨m, hm⟩ := test_price h
  have hz : (fun u => tideOnly χ (u-0)) = tideOnly χ := by simp only [sub_zero]
  have gen z (hz : RadBand p z) := hasDifZ_rshift ⟨_,hz.band⟩
  have w := (dial_time hp h hm).ward hp hx rfl rshift (KC.I • mADens 1) (rshift_zero _)
    (fun _ ht => (tight_rshift (ht.price.mono hp)).rad hp hx)
  rw [hz] at w
  refine w ?_ ?_ gen (wash_shift hx (lifts_tide h))
  · apply closed_radBand
    intro q
    obtain ⟨r, hs⟩ := gen x hx q
    let t := mon (max r 0)
    have s := hs t ((Price.mon _).mono (le_max_left ..)) (mon_firm _).ne
    simp only [smul_eq_mul, mul_one, zero_add, rshift_zero] at s
    exact ⟨_, (((tight_rshift ((Price.mon _).mono (le_max_right ..))).rad hp hx).sub hx).smulK _,
      by rw [← neg_sub]; exact s.neg⟩
  · intro z hz
    rw [Pi.smul_apply, Pi.smul_apply, kip2_smul_right, kip2_smul_left, KC.conj_I,
      dens_laws.adj (w := 1) (.const _) ⟨_,hz⟩ ⟨_,hx⟩, star_one, neg_mul, neg_neg]

section Rotor

lemma cross_swap (v w : V) : cross3 v w = -cross3 w v := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

def crossB : V →ₗ[K] V →ₗ[K] V :=
  LinearMap.mk₂ K cross3 (fun _ _ _ => cross3_add ..) (fun _ _ _ => cross3_smul ..)
    (by intro w x y; rw [cross_swap, cross3_add, cross_swap x, cross_swap y, neg_add, neg_neg, neg_neg])
    (fun _ _ _ => cross3_smul_right ..)

def axle (v : V) (r : K) (u : V) : V :=
  let d := r • v + crossB u v
  (-(u ⬝ᵥ v)) • (-u) + r • d + crossB d (-u)

lemma axle_spec (q : KS3) (i j) :
    q.rotate i j = axle (Pi.single j 1) q.z q.xyz i := by
  simp only [KS3.rotate, of_apply, KS3.adj, kmulQ, KS3.val_inv, kconjQ, imQ_packQ, reQ_packQ,
    mul_zero, zero_sub, zero_smul, add_zero]
  rfl

lemma axle_unit (v : V) : axle v 1 0 = v := by simp [axle]

lemma rotate_unit : KS3.rotate 1 = 1 := by
  ext i j; rw [axle_spec, KS3.z_one, KS3.xyz_one, axle_unit, Pi.single_apply, one_apply]

lemma axle_has {r : K → K} {u : K → V} {a : V}
    (hr : HasDifZ r 0 1 0) (hu : HasDifZ u 0 1 ((1/2 : K) • a))
    (hr0 : r 0 = 1) (hu0 : u 0 = 0) (v : V) :
    HasDifZ (fun t => axle v (r t) (u t)) 0 1 (cross3 a v) := by
  let L : V →ₗ[K] K :=
    ⟨⟨(· ⬝ᵥ v), fun _ _ => add_dotProduct ..⟩, fun c x => smul_dotProduct c x v⟩
  have hv : HasDifZ (fun _ : K => v) 0 1 0 := .const _
  have d := (hr.smul hv).add (hu.bilinear hv crossB)
  have k := (((hu.linear L).neg.smul hu.neg).add (hr.smul d)).add (d.bilinear hu.neg crossB)
  simp only [hr0, hu0, map_zero, LinearMap.zero_apply, neg_zero, zero_smul, smul_zero,
    add_zero, one_smul, zero_add, map_neg, map_smul, LinearMap.smul_apply] at k
  rw [show crossB v a = -crossB a v from cross_swap .., smul_neg, neg_neg,
    ← add_smul, add_halves, one_smul] at k
  simp only [axle, map_neg]; exact k

def cork (a : V) (t : K) := KS3.exp ((t/2) • a)

lemma cork_zero (a) : cork a 0 = 1 := by rw [cork, zero_div, zero_smul, KS3.exp_zero]

lemma skax_swap (a : V) (i j) : Lab.skewAxle a i j = - Lab.skewAxle a j i := by
  fin_cases i <;> fin_cases j <;> simp [Lab.skewAxle, cross3]

lemma cork_has (a : V) :
    HasDifZ (fun t => (cork a t).rotateᵀ) 0 1 (-Lab.skewAxle a) := by
  have f : HasDifZ (fun t => (cork a t).1) 0 1 (packQ ((1/2 : K) • a) 0) := by
    have g := KS3.hasDifZ_exp_zero ((1/2 : K) • a)
    simp only [HasDifZ, zero_add, smul_smul, mul_one_div] at g
    simp only [HasDifZ, smul_eq_mul, mul_one, zero_add, cork, zero_div, zero_smul]
    exact g
  have r : HasDifZ (fun t => (cork a t).z) 0 1 0 := f.apply 3
  have u : HasDifZ (fun t => (cork a t).xyz) 0 1 ((1/2 : K) • a) :=
    hasDifZ_pi_iff.mpr (by
      intro i
      fin_cases i
      exact f.apply 0
      exact f.apply 1
      exact f.apply 2)
  apply hasDifZ_pi_iff.mpr
  intro i; apply hasDifZ_pi_iff.mpr
  intro j
  simp only [transpose_apply, axle_spec]
  change HasDifZ _ _ _ (-Lab.skewAxle a i j)
  rw [← skax_swap a j i]
  exact (axle_has r u (by rw [cork_zero, KS3.z_one]) (by rw [cork_zero, KS3.xyz_one]) _).apply _

lemma arc_rotate {q : K → KS3} (hq : Arc q) : Arc (fun t => (q t).rotateᵀ) := by
  intro i j
  simp only [transpose_apply, axle_spec]
  simp only [axle, show ∀ x y, crossB x y = cross3 x y from fun _ _ => rfl]
  unfold KS3.z reQ KS3.xyz imQ
  zmove [hq]

lemma price_rotate (q : KS3) : Price 0 q.rotateᵀ := by
  intro i
  have h : (q.rotateᵀ * q.rotate) i i = 1 := by rw [rot_orth, one_apply_eq]
  let v : KS2 := ⟨q.rotateᵀ i, h⟩
  exact KSph.price_zero v

lemma hol_cork (a : V) : ∃ r, 0 ≤ r ∧ Hol (cork a) (disc r 0) := by
  obtain ⟨b,hb⟩ := exists_price a
  refine ⟨max 0 (-b), le_max_left .., fun g hg hd => ?_⟩
  have g' : Arc (fun t => (g t / 2) • a) := by simp only [div_eq_mul_inv]; zmove [hg]
  refine KS3.regularZ_exp.hol 0 trivial g' (fun t ht => ?_)
  have h : High _ (g t-0) := hd ht
  change High 0 (_-0)
  rw [sub_zero] at h ⊢
  zprice [h,hb]

end Rotor

lemma dial_cork (a : V) (h : Test p χ) (hm : Price m χ) :
    ∃ r, Dial r m (fun t => tideOnly (rot (cork a t) χ)) (-tideOnly (dTilt a χ)) := by
  obtain ⟨r, hr, hh⟩ := hol_cork a
  refine ⟨_,hr,fun t _ =>
    (Spectrum.liftsOn_observe (.const _) h.reg.liftsOn).pair (.const _),
    fun _ _ u => ⟨Spectrum.price_observe (price_rotate _) (hm u),.zero⟩,
    fun u g hg hd => (Spectrum.arc_observe (arc_rotate (hh hg hd)) (.const _)).pair (.const _),
    fun u => ?_⟩
  have v := (cork_has a).comp (Spectrum.holAt_observe (χ u) _)
  rw [cork_zero, rotate_unit, transpose_one] at v
  change HasDifZ _ _ _ (Spectrum.dObs (-Lab.skewAxle a) _) at v
  rw [← neg_one_smul K (Lab.skewAxle a), Spectrum.dObs_smul_left, neg_one_smul] at v
  change HasDifZ _ _ _ (-_, -(0 : V))
  rw [neg_zero]
  refine v.pair (.const _)

lemma wash_spin_tide (hx : RadBand p x) (q : KS3) (χ : Signal) :
    wash (tideOnly (rot q χ)) (rspin q x) = rspin q (wash (tideOnly χ) x) := by
  rw [← wash_spin hx]
  simp only [tideOnly, whirl, mulVec_zero]
  rfl

lemma ward_tilt (a : V) (hp : 0 ≤ p) (h : Test p χ) (hx : RadBand p x) :
    (kip2 x (op (dTilt a χ) x)).re =
      2 * (kip2 (op χ x) (-KC.I • rang a x)).re := by
  obtain ⟨m, hm⟩ := test_price h
  obtain ⟨_, d⟩ := dial_cork a h hm
  have hz : rot (cork a 0) χ = χ := by
    funext t; simp only [cork_zero, rot, rotate_unit, transpose_one, Spectrum.observe_one]
  have w := d.ward hp hx rfl (fun t => rspin (cork a t)) (-KC.I • rang a)
    (by rw [cork_zero, rspin_one]) (fun _ _ => (rspin_laws _).rad hp hx)
    ((ang_laws.rad hx _).smul _)
  rw [hz] at w
  refine w ?_ (fun _ h => hasDifZ_rspin ⟨_,h.band⟩ a) (fun _ => wash_spin_tide hx ..)
  intro z hz
  rw [Pi.smul_apply, Pi.smul_apply, kip2_smul_right, kip2_smul_left,
    ang_laws.adj ⟨_,hz.band⟩ ⟨_,hx.band⟩, map_neg, KC.conj_I, neg_neg, neg_mul]

lemma lifts_pole (v : V) : Lifts (poleOnly v) := LiftsOn.const _

lemma price_pole {v : V} (h : Price m v) : Price m (poleOnly v) := fun _ => ⟨.zero,h⟩

lemma whirl_pole (v : V) (q : KS3) :
    poleOnly (q.rotate *ᵥ v) = fun t => whirl q.rotate (poleOnly v t) := by
  unfold poleOnly whirl
  simp only [Spectrum.observe_zero]

end

attribute [local irreducible] wash

theorem detail (tube : ∀ [Zoom] {p : ℝ} {χ : Tune} {s x},
    0 < p → RegularZ p χ Set.univ → Impact p s → Tube p s x → Tube p s (wash χ x)) :
    TideDetail where
  op_add _ _ _ := wash_add ..
  op_smul _ _ _ := wash_smul ..
  add_op χ η x := by
    change wash (tideOnly (χ+η)) _ = wash _ _ + wash _ _
    rw [← add_wash, show tideOnly (χ+η) = tideOnly χ + tideOnly η from funext fun _ =>
      Prod.ext rfl (add_zero _).symm]
  smul_op c χ x := by
    change wash (tideOnly (c • χ)) _ = _ • wash _ _
    rw [← smul_wash, show tideOnly (c • χ) = c • tideOnly χ from funext fun _ =>
      Prod.ext rfl (smul_zero c).symm]
  op_adjoint hp h hx hy := wash_adjoint hp.le hx hy (lifts_tide h)
  op_price hp h hx hm hn :=
    (wash_price hp.le hx (lifts_tide h) (price_tide hm) hn).mono (by zprice [hp])
  op_flip _ _ hx := wash_flip hx
  op_spin q _ _ hx := wash_spin_tide hx q _
  op_shift _ h hx _ := wash_shift hx (lifts_tide h) _
  op_tube hp h := tube hp (h.reg.pair (.const _))
  op_lifts hp _ hx hm hn l k :=
    lift_wash hp.le hx (fun i j => price_tide (hm i j)) hn k (l.pair (.const _))

  spin_add _ _ _ := wash_add ..
  spin_smul _ _ _ := wash_smul ..
  add_spin v w x := by
    change wash (poleOnly (v+w)) _ = wash _ _ + wash _ _
    rw [← add_wash, show poleOnly (v+w) = poleOnly v + poleOnly w from funext fun _ =>
      Prod.ext (add_zero _).symm rfl]
  smul_spin c v x := by
    change wash (poleOnly (c • v)) _ = _ • wash _ _
    rw [← smul_wash, show poleOnly (c • v) = c • poleOnly v from funext fun _ =>
      Prod.ext (smul_zero c).symm rfl]
  spin_adjoint hp hx hy := wash_adjoint hp.le hx hy (lifts_pole _)
  spin_price hp hx hm hn :=
    (wash_price hp.le hx (lifts_pole _) (price_pole hm) hn).mono (by zprice [hp])
  spin_flip _ hx := wash_flip hx
  spin_spin q _ hx := by
    change wash (poleOnly _) _ = _
    rw [whirl_pole, wash_spin hx]
    rfl
  spin_shift _ hx _ := wash_shift hx (lifts_pole _) _
  spin_tube hp := tube hp (.const _)
  spin_lifts hp hx hm hn l k :=
    lift_wash hp.le hx (fun i j => price_pole (hm i j)) hn k
      (.pair (.const _) (l.comp (.fst .id) (fun _ h => h.1)))

  ward_time hp := ward_time hp.le
  ward_tilt a hp := ward_tilt a hp.le
  op_band hp h hx := wash_band hp.le hx (lifts_tide h)
  spin_band hp hx := wash_band hp.le hx (lifts_pole _)

end

open scoped ZoomCalc.ZMove.Side ZoomCalc.ZReel
open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

variable [Zoom]

-- Carry common background through the internal analytic lemmas.

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
  [FourierTheory] [KAreaRender] [KAreaSym] [SpinTheory] [PolarTheory] [KGeom]
set_option linter.unusedSectionVars false
variable [TubeTheory] [MomentTheory] [KPolarAPI]

open Tide

/-- Situation on the strip. F and G have price −b, strictly below −p. -/
structure Strip (p b : ℝ) (s : RayRow) : Prop extends Impact p s where
  pos : 0 < p
  firm : Firm (-b) (s.F 0)
  lt : p < b
  le : b ≤ 2*p

variable {p b : ℝ} {s : RayRow} {x : Rad}

lemma exists_strip (hp : 0 < p) (hs : Impact p s) : ∃ b, Strip p b s := by
  obtain ⟨a,ha⟩ := exists_firm (hs.positive 0)
  exact ⟨-a, hs, hp, by rwa [neg_neg], by zprice [ha,hs.lower], by zprice [ha,hs.upper]⟩

namespace Strip
section

variable (h : Strip p b s)
include h

lemma firmF (φ) : Firm (-b) (s.F φ) :=
  ⟨h.positive _, by zprice [h.firm,h.sizeF φ]⟩

lemma lowG (φ) : Low (-b) (s.G φ) := by zprice [h.firm,h.far φ]

lemma band (hx : Tube p s x) : RadBand p x := hx.rad h.toRowGood

lemma sails (hx : Tube p s x) : Sails p (load x) := sails_load (h.band hx)

lemma strip (hx : Tube p s x) {e φ z} (hn : polar s.r x (e,φ,z) ≠ 0) :
    Firm (-b) e ∧ High 0 z := by
  obtain ⟨he,hz⟩ := hx.support _ _ _ hn
  exact ⟨(h.firmF _).change (he.high (neg_lt_neg h.lt)), by zprice [h.firm,h.lt,hz]⟩

end
end Strip

/-! Latitude geometry on the equatorial strip. -/
section
variable {φ z φ' z' ψ w : K} {g : ℝ} {r : KS3}

lemma price_lat_iff :
    Price g (jump (latS r φ z) (latS r φ' z')) ↔
      Price g ((KS2.longitude φ' z').val - (KS2.longitude φ z).val) := by
  rw [jump, spot_latS, spot_latS, ← mulVec_sub]
  generalize (KS2.longitude φ' z').val - (KS2.longitude φ z).val = v
  have h : chord2 (r.rotate *ᵥ v) = chord2 v := r.rotate_dot v v
  constructor <;> intro a <;> zprice [a,h]

lemma price_lat (hz : High 0 z) (hz' : High 0 z') (hφ : Price g (φ'-φ)) (hw : Price g (z'-z)) :
    Price g (jump (latS r φ z) (latS r φ' z')) :=
  price_lat_iff.mpr (KS2.price_longitude_sub hz' hz hφ hw)

abbrev ringZ := boxZ (-K.pi) K.pi

lemma price_offsets (hg : 0 < g) (hz' : High 0 (z+w)) (hψ : ψ ∈ ringZ.set)
    (h : Price g (jump (latS r φ z) (latS r (φ+ψ) (z+w)))) :
    Price g ψ ∧ Price g w := by
  obtain ⟨a,m,hm,t⟩ := KS2.price_of_longitude_sub hz' hg (price_lat_iff.mp h).sub_symm
  have hi : |_ - _| < K.pi :=
    ((t.high hg).abs_lt (show Low 0 K.pi by zprice [])).trans_le (abs_of_pos K.pi_pos).le
  rw [abs_lt] at hi
  rw [ringZ, boxZ_set_k, Set.uIcc_of_le (neg_le_self K.pi_pos.le)] at hψ
  have : m = 0 := by
    rcases lt_trichotomy m 0 with u | u | u
    · linarith only [mul_nonpos_of_nonpos_of_nonneg (hm.add_one_le .zero u) K.pi_pos.le,
        hψ.2,hi.2]
    · exact u
    · linarith only [mul_le_mul_of_nonneg_right (IntK.zero.add_one_le hm u) K.pi_pos.le,
        hψ.1,hi.1]
  rw [this, zero_mul, sub_zero] at t
  exact ⟨by simpa using t.sub_symm, by simpa using a.sub_symm⟩

lemma arc_lat {φ z : K → K} (hφ : Arc φ) (hz : Arc z)
    (h : ∀ t ∈ delta, High 0 (φ t - φ 0))
    (he : ∀ t ∈ delta, High 0 (z t)) :
    Arc (fun t => latS r (φ t) (z t)) :=
  arc_spin (.const _) (arc_lonSp hφ hz h
    (fun t ht => KS2.equator_abs_lt_one (he t ht))
    (p := 0) (fun t ht => by zprice [he t ht]))

end

lemma arc_sash_lat {φ z : K → K} {ψ w : K} {r : KS3} {g : ℝ} {H : K}
    (hg : 0 < g) (hH : ExactPrice g H) (hψ : ψ ∈ ringZ.set)
    (hw : High 0 w) (hp : High 0 ψ)
    (hz : ∀ t ∈ delta, High 0 (z t))
    (ho : Arc (fun t => latS r (φ t) (z t)))
    (hi : Arc (fun t => latS r (φ t+ψ) (z t+w))) :
    Arc (fun t => sash H (gap (latS r (φ t) (z t)) (latS r (φ t+ψ) (z t+w)))) := by
  have o : ∃ a, 0 < a ∧ Price a (ψ,w) ∧ (a < g → Low a (ψ,w)) := by
    by_cases c : Price g (ψ,w)
    · exact ⟨g,hg,c,fun e => (lt_irrefl _ e).elim⟩
    obtain ⟨a, ha⟩ := exists_exact (show (ψ,w) ≠ 0 by rintro e; rw [e] at c; exact c .zero)
    exact ⟨_, by zprice [hp,hw,ha], ha.price, fun _ => ha.low⟩
  obtain ⟨a, ha, u, v⟩ := o
  apply arc_sash (a:=a+a) hH (by unfold gap jump; zmove [ho,hi]) (fun _ _ => gap_nn ..)
  · intro t ht
    have k : Price a (jump (latS r (φ t) (z t)) (latS r (φ t+ψ) (z t+w))) :=
      price_lat (hz t ht) ((hz t ht).add hw)
        (by simpa using u.1) (by simpa using u.2)
    unfold gap
    zprice [k]
  · intro e
    let d := jump (latS r (φ 0) (z 0)) (latS r (φ 0+ψ) (z 0+w))
    have k : Low a d := by
      intro h
      obtain ⟨c, hc, hc'⟩ := h
      exact v (by zprice [e]) ⟨c,hc,price_offsets (ha.trans hc)
        ((hz _ zero_mem_delta).add hw) hψ hc'⟩
    change Low _ (chord2 d)
    zprice [k]

/-! Polar unwrapping -/

variable {R : K → K} {T e f : K} {q q' : KS3} {D : Bell} {y : Sail}

lemma note_twist (hy : Sails p y) (θ : K) :
    note R T e f q (twist θ q') D (y f (twist θ q')) =
      note R T e f q q' D (y f q') := by
  rw [note,note, gap_swap, gap_twist, gap_swap, raw,raw]
  apply congrArg; apply congrArg; apply congrArg
  funext i; simp only [mulVec,dotProduct]; refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [face_twist', hy.turns, mul_mul_mul_comm, KC.conj_phase, ← KC.phase_add, neg_add_cancel,
    KC.phase_zero, one_mul]

lemma coat_strip {F : KS3 → Hel} (hf : Lifts F)
    (ht : ∀ θ u, F (twist θ u) = F u) (r : KS3)
    (hz : ∀ φ z, F (latS r φ z) ≠ 0 → High 0 z) (φ z : K) :
    (4*K.pi) • integralZ kProb3 F =
      ∫ᶻ ψ, (∫ᶻ w, F (latS r (φ+ψ) (z+w))) ∂ringZ := by
  have l : Lifts (fun ψ => ∫ᶻ v in -1..1,
      F (latS (r * KS3.az (φ-K.pi)) ψ v)) := by
    change LiftsOn _ _
    zreel [0]
    · zmove [hf,lift_latS]; zside
    · exact fun _ _ _ _ _ => trivial
  have k := boxZ_translate (a := -K.pi) (b := K.pi) (t := K.pi) (l.restrict _)
  rw [neg_add_cancel, ← two_mul] at k
  rw [coat hf ht (r * KS3.az (φ-K.pi)), smul_smul, mul_inv_cancel₀, one_smul, ← k]
  swap; · exact mul_ne_zero (by norm_num) K.pi_pos.ne'
  refine integralZ_congr' (fun ψ _ => ?_)
  have rot v : latS (r * KS3.az (φ-K.pi)) (ψ+K.pi) v = latS r (φ+ψ) v := by
    apply Subtype.ext
    simp only [polarUnit,spin_mul,spin_az_lonSp]
    rw [show ψ+K.pi+(φ-K.pi) = φ+ψ by abel]
  simp_rw [rot]
  have l : Lifts (fun v => F (latS r (φ+ψ) v)) := by
    zmove [hf,lift_latS]; zside
  rw [← volumeZ_eq_boxZ l]
  · exact shift z (integrableZ_volumeZ.mpr ⟨l,_,fun _ hn => (hz _ _ hn).price⟩)
  · exact fun _ => neg_le_self (zero_le_one' K)
  · intro v hv
    rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self zero_le_one)]
    exact abs_le.mp (KS2.equator_abs_lt_one (hz _ _ hv)).le

lemma stroke_strip (h : Strip p b s) (hx : Tube p s x) (hR : Coat R) (φ z : K) :
    (4*K.pi) • stroke R T D (load x) e q =
      ∫ᶻ ψ, (∫ᶻ w, ∫ᶻ f, note R T e f q (latS s.r (φ+ψ) (z+w)) D
        (load x f (latS s.r (φ+ψ) (z+w)))) ∂ringZ := by
  have l := h.sails hx
  refine coat_strip ?_ (fun _ _ => integralZ_congr' (fun _ _ => note_twist l _)) s.r ?_ φ z
  · change LiftsOn _ _
    zreel [-2*p]
    · zmove [at_note hR l]
    · exact fun _ _ _ _ => note_cut l
  · intro _ _ hn; obtain ⟨_,_,hn⟩ := hit hn
    exact (h.strip hx ((polar_load ..).trans_ne (note_hit hn).in_ne)).2

lemma film_arc (h : Strip p b s) (hx : Tube p s x)
    {e φ z : K → K} (ae : Arc e) (af : Arc φ) (az : Arc z)
    (ge : ∀ t ∈ delta, High p ((e t - e 0) / s.F 0))
    (gf : ∀ t ∈ delta, High p (φ t - φ 0))
    (gz : ∀ t ∈ delta, High p (z t - z 0)) (α : K) (gn : Price p (φ 0 - α)) (c : K) :
    Arc (fun t => KC.phase (-s.τ * e t - s.G α * φ t + c) •
      load x (e t) (latS s.r (φ t) (z t))) := by
  have f := hx.hol (e 0,φ 0,z 0) (ae.pair (af.pair az))
    (fun t ht => ⟨ge t ht,(gf t ht).pair (gz t ht)⟩)
  have v := h.oscG gn
  have k : Arc (fun t => KC.phase (c + (s.G (φ 0) - s.G α) * φ t)) := by
    refine (Arc.add (.const _) (.mul (.const _) af)).phase (fun t ht => ?_)
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    zprice [v,gf t ht]
  refine (k.smul' f).congr (fun t _ => ?_)
  dsimp only
  rw [smul_smul, ← KC.phase_add, polar_load]
  congr 2
  ring

section Coarse

abbrev softener (p : ℝ) (t : K) := cap p t * cap p t

lemma soft_cut {t : K} (h : softener p t ≠ 0) : Price p t :=
  cap_support (left_ne_zero_of_mul h)

lemma soft_pos (p : ℝ) : 0 < ∫ᶻ t, softener p t :=
  volumeZ_pos
    (integrableZ_volumeZ.mpr
      ⟨(lift_cap p .id).mul (lift_cap p .id), _, fun _ => soft_cut⟩)
    (fun _ => mul_self_nonneg _)
    (x := 0) (by rw [softener,cap_one .zero,one_mul]; exact zero_lt_one)

variable {g : ℝ} {H : K}
  (h : Strip p b s) (hx : Tube p s x)
  (hH : ExactPrice g H) (pg : p ≤ g) (gb : g < b)
include h hx hH pg gb

lemma coarse_inner (ψ z : K) :
    (∫ᶻ t, softener p t • note (sash H) T e f q (latS s.r (t+ψ) z) D
      (load x f (latS s.r (t+ψ) z))) = 0 := by
  let j t := note (sash H) T e f q (latS s.r (t+ψ) z) D (load x f (latS s.r (t+ψ) z))
  let u t := softener p t • KC.phase (-s.G ψ*t) • j t
  suffices w : Width g u by
    by_contra n
    have l := w.test (ξ := -s.G ψ) 0 (fun t => by
      rw [smul_comm, smul_smul, ← KC.phase_add, sub_add_cancel, KC.phase_zero, one_smul]) n
    zprice [l,h.lowG ψ,gb]
  refine ⟨?_,⟨_,fun _ n => soft_cut (smul_ne_zero_iff.mp n).1⟩,?_⟩
  · unfold u softener j
    zmove [at_note (coat_sash _) (h.sails hx),lift_latS]
  intro v av hv
  have hp t ht := (hv t ht).mono pg
  have φ := av.add (.const ψ)
  have gφ t (ht : t ∈ delta) : High g ((v t+ψ)-(v 0+ψ)) := by
    rw [add_sub_add_right_eq_sub]; exact hv t ht
  apply arc_supp
  intro i hi hn
  have s₀ := soft_cut (smul_ne_zero_iff.mp hn).1
  have n := note_hit (smul_ne_zero_iff.mp (smul_ne_zero_iff.mp hn).2).2
  obtain ⟨hf,hz⟩ := h.strip hx ((polar_load ..).trans_ne n.in_ne)
  unfold u
  have a := arc_cap av (fun t ht => (hp t ht).price)
  refine (a.mul a).smul ?_
  unfold j
  simp_rw [← note_smul]
  unfold note
  have al : Arc (fun t => latS s.r (v t+ψ) z) :=
    arc_lat φ (.const _) (fun t ht => (gφ t ht).mono (h.pos.le.trans pg)) (fun _ _ => hz)
  refine (Arc.const _).smul' (Arc.smul ?_ (arc_raw (.const _) (.const _) (.const _)
    al (.const _) ?_ (fun _ _ => n.back hf) (fun _ _ => hf)))
  · unfold gap
    refine arc_sash_chord2 hH ?_ (fun t ht => ?_)
    · unfold jump; zmove [al]
    unfold jump
    rw [sub_sub_sub_cancel_right]
    exact price_lat hz hz (gφ t ht).price (by rw [sub_self]; exact .zero)
  · refine (film_arc h hx (.const f) φ (.const z) ?_
      (fun t ht => (gφ t ht).mono pg) ?_ ψ ?_ (s.τ*f+s.G ψ*ψ)).congr ?_
    · intro t ht; rw [sub_self,zero_div]; exact .zero
    · intro t ht; rw [sub_self]; exact .zero
    · rw [add_sub_cancel_right]; zprice [s₀,hp i hi]
    · intro t ht; dsimp only; congr 2; ring

lemma coarse_stroke : stroke (sash H) T D (load x) e q = 0 := by
  suffices (∫ᶻ t, softener p t • ((4*K.pi) • stroke (sash H) T D (load x) e q)) = 0 by
    rw [integralZ_smul_const] at this
    by_contra n
    exact (smul_ne_zero (soft_pos p).ne' (smul_ne_zero (mul_ne_zero (by norm_num)
      K.pi_pos.ne') n)) this
  have one t := stroke_strip (T:=T) (D:=D) (e:=e) (q:=q) h hx (coat_sash H) t 0
  rw [integralZ_congr' (fun t _ => congrArg (softener p t • ·) (one t))]
  simp only [zero_add, ← integralZ_smul]
  change _ = (0 : Hel)
  zreel [p,0,0,-2*p] => [2,3,4]
  · unfold softener
    zmove [at_note (coat_sash _) (h.sails hx),lift_latS]
  · intro _ _ n
    obtain ⟨t,k⟩ := smul_ne_zero_iff.mp n
    exact ⟨soft_cut t,trivial,
      (h.strip hx ((polar_load ..).trans_ne (note_hit k).in_ne)).2.price,
      note_cut (h.sails hx) k⟩
  · simp only [coarse_inner h hx hH pg gb, integralZ_zero]

lemma coarse_voyage (χ : Tune) (R : K → K) :
    voyage R χ (load x) = voyage (R-sash H) χ (load x) := by
  rw [voyage_sub_coat]
  funext e q
  simp only [voyage, Pi.sub_apply, coarse_stroke h hx hH pg gb, integralZ_zero,
    smul_zero, sub_zero]

end Coarse

/-- Close-angle profile. -/
structure Fringe (g : ℝ) (R : K → K) : Prop where
  coat : Coat R
  jump {q q' : KS3} : R (gap q q') ≠ 0 → Price g (jump q q')

lemma fringe_sub {a g : ℝ} {H H' : K} (hH : ExactPrice g H) (hH' : ExactPrice a H')
    (ha : g ≤ a) : Fringe g (sash H' - sash H) :=
  ⟨(coat_sash H').sub (coat_sash H),
    fun hn => support_sash hH hH' ha (Ne.symm (sub_ne_zero.mp hn))⟩

/-- Centered integrand in polar representation. -/
def hem (R : K → K) (χ : Tune) (r : KS3) (x : Rad)
    (Y : Polar) (T ψ w f : K) : Hel :=
  let b := latS r (Y.2.1+ψ) (Y.2.2+w)
  note R T Y.1 f (latS r Y.2.1 Y.2.2) b (χ T) (load x f b)

section
variable {χ : Tune} (h : Strip p b s) (hx : Tube p s x)
include h hx

lemma polar_launch (hR : Coat R) (Y : Polar) :
    polar s.r (launch R χ x) Y =
      ∫ᶻ T, ∫ᶻ ψ, (∫ᶻ w, ∫ᶻ f, hem R χ s.r x Y T ψ w f) ∂ringZ := by
  obtain ⟨e,φ,z⟩ := Y
  rw [polar_load,load_launch (h.band hx), voyage, ← integralZ_smul]
  exact integralZ_congr' (fun _ _ => stroke_strip h hx hR φ z)

lemma at_hem {A B : Type} [Reps A B] {S : Set A}
    (hR : Coat R) (hχ : Lifts χ)
    {Y T ψ w f} (hy : LiftsOn Y S) (ht : LiftsOn T S) (hp : LiftsOn ψ S)
    (hw : LiftsOn w S) (hf : LiftsOn f S) :
    LiftsOn (fun i => hem R χ s.r x (Y i) (T i) (ψ i) (w i) (f i)) S := by
  unfold hem
  zmove [at_note hR (h.sails hx),lift_latS,hχ,hy,ht,hp,hw,hf]
  zside

end

structure Clip (p b g : ℝ) (s : RayRow) (Y : Polar) (ψ w f : K) : Prop where
  sweep : Price g ψ
  rise : Price g w
  firm : Firm (-b) Y.1
  firm' : Firm (-b) f
  energy : Price (-p) (f - s.F Y.2.1)
  strip : Price (-p) (s.F 0 * Y.2.2)

section
variable {χ : Tune} {g : ℝ} (h : Strip p b s) (hx : Tube p s x)
  (pg : p ≤ g)
include h hx pg

lemma clip (hr : Fringe g R) {Y : Polar} {ψ w} (hψ : ψ ∈ ringZ.set)
    (hn : hem R χ s.r x Y T ψ w f ≠ 0) :
    Clip p b g s Y ψ w f := by
  have c := note_hit hn
  have n := (polar_load ..).trans_ne c.in_ne
  obtain ⟨hf,hz⟩ := h.strip hx n
  obtain ⟨he,hi⟩ := hx.support _ _ _ n
  obtain ⟨hs,hw⟩ := price_offsets (h.pos.trans_le pg) hz hψ (hr.jump (note_coat hn))
  refine ⟨hs,hw,c.back hf,hf, ?_,?_⟩
  · rw [← sub_add_sub_cancel f (s.F (Y.2.1 + ψ))]
    exact he.add (h.oscF (by rw [add_sub_cancel_left]; exact hs.mono pg))
  · rw [mul_add] at hi
    rw [← add_sub_cancel_right (s.F 0 * Y.2.2) (s.F 0 * w)]
    exact hi.sub (by zprice [pg,h.upper,hw])

end

lemma trim_width {χ : Tune} (hp : 0 < p) (hr : RegularZ p χ Set.univ)
    (i : K → K) (a : Arc i) (k : ∀ t ∈ delta, High p (i t - i 0)) :
    Arc (fun t => trim p χ (i t)) :=
  (arc_cap a (fun t ht => (k t ht).price.mono (by zprice [hp]))).smul
    (hr.hol _ trivial a k)

lemma trim_cut {χ : Tune} (hn : trim p χ T ≠ 0) : Price (-(2*p)-1) T :=
  cap_support (smul_ne_zero_iff.mp hn).1

lemma note_time {χ : Tune} (hp : 0 < p) (hr : RegularZ p χ Set.univ) {u : Hel}
    (hn : (∫ᶻ T, note R T e f q q' (trim p χ T) u) ≠ 0) : Price (-p) (f-e) := by
  have k : Width p (fun t => note R 0 e f q q' (trim p χ t) u) := by
    refine ⟨?_,⟨_,fun _ n => trim_cut (note_hit n).test⟩,?_⟩
    · unfold note raw
      zmove [lift_trim p hr.liftsOn]
    intro i a k
    unfold note raw
    zmove [trim_width hp hr i a k]
  exact k.test 0 (fun t => by rw [note_phase, zero_sub, ← neg_mul, neg_sub, ← mul_sub, mul_comm t]) hn

section
variable {g : ℝ} {χ : Tune}
  (h : Strip p b s) (hx : Tube p s x) (pg : p ≤ g)
  (hc : RegularZ p χ Set.univ)
include h hx pg hc

lemma flip_top (hr : Fringe g R) (Y : Polar) :
    polar s.r (launch R (trim p χ) x) Y =
      ∫ᶻ ψ, (∫ᶻ w, ∫ᶻ f, ∫ᶻ T, hem R (trim p χ) s.r x Y T ψ w f) ∂ringZ := by
  rw [polar_launch h hx hr.coat]
  zreel [-(2*p)-1,0,g,-b] => [2,3,4]
  · zmove [at_hem h hx hr.coat (lift_trim p hc.liftsOn)]
  · intro i hi hn
    have k := clip h hx pg hr hi.2.1 hn
    exact ⟨trim_cut (note_hit hn).test,trivial,k.rise,k.firm'.2.price⟩
  · rfl

lemma cut_top (hr : Fringe g R) (e φ z : K)
    (hn : polar s.r (launch R (trim p χ) x) (e,φ,z) ≠ 0) :
    Price (-p) (e - s.F φ) ∧ Price (-p) (s.F 0 * z) := by
  rw [flip_top h hx pg hc hr] at hn
  obtain ⟨_,hp,n⟩ := hit hn
  obtain ⟨_,_,n⟩ := hit n
  obtain ⟨f,_,n⟩ := hit n
  obtain ⟨_,_,m⟩ := hit n
  have k := clip h hx pg hr hp m
  rw [← sub_add_sub_cancel e f]
  exact ⟨(note_time h.pos hc n).sub_symm.add k.energy,k.strip⟩

lemma pivot_top (hr : Fringe g R) (Y : Polar) :
    polar s.r (launch R (trim p χ) x) Y =
      ∫ᶻ ψ, (∫ᶻ w, ∫ᶻ ω, ∫ᶻ T, hem R (trim p χ) s.r x Y T ψ w (Y.1+ω)) ∂ringZ := by
  rw [flip_top h hx pg hc hr]
  refine integralZ_congr' (fun ψ hp => integralZ_congr' (fun w _ => shift Y.1 ?_))
  zreel [-b,-(2*p)-1]
  · zmove [at_hem h hx hr.coat (lift_trim p hc.liftsOn)]
  · intro _ _ n
    exact ⟨(clip h hx pg hr hp n).firm'.2.price,trim_cut (note_hit n).test⟩

end

lemma diagonal_hem (χ : Tune)
    (h : Strip p b s) (hx : Tube p s x)
    {g a : ℝ} {H H' : K} (hH : ExactPrice g H) (hH' : ExactPrice a H')
    (ha : g ≤ a) (pg : p ≤ g)
    {y : K → Polar} (ay : Arc y)
    (e : ∀ t ∈ delta, High p (((y t).1 - (y 0).1) / s.F 0))
    (l : ∀ t ∈ delta, High p ((y t).2 - (y 0).2))
    (α : K) (ha' : Price p ((y 0).2.1 - α))
    {ψ : K} (hψ : ψ ∈ ringZ.set) (w ω : K) :
    Arc (fun t => KC.phase (-s.τ * (y t).1 - s.G α * (y t).2.1) •
      hem (sash H' - sash H) χ s.r x (y t) T ψ w ((y t).1+ω)) := by
  apply arc_supp
  intro i hi n
  have c := clip h hx pg (fringe_sub hH hH' ha) hψ (smul_ne_zero_iff.mp n).2
  have f := ay.fst.add (.const ω)
  have φ := ay.snd.fst.add (.const ψ)
  have z := ay.snd.snd.add (.const w)
  have φ' t (ht : t ∈ delta) : High p ((y t).2.1+ψ-((y 0).2.1+ψ)) := by
    rw [add_sub_add_right_eq_sub]; exact (l t ht).fst
  have g₀ := h.pos.trans_le pg
  have w₀ := c.rise.high g₀
  have v := c.sweep.high g₀
  have hz t (ht : t ∈ delta) : High 0 (y t).2.2 := by
    have zi : High 0 (y i).2.2 := by zprice [c.strip,h.firm,h.lt]
    have k := ((l t ht).sub (l i hi)).mono h.pos.le
    rw [sub_sub_sub_cancel_right] at k
    exact sub_add_cancel (y t).2.2 (y i).2.2 ▸ (k.snd.add zi)
  have a₀ := arc_lat (r := s.r) ay.snd.fst ay.snd.snd
    (fun t ht => (l t ht).fst.mono h.pos.le) hz
  have a₁ := arc_lat (r := s.r) φ z (fun t ht => (φ' t ht).mono h.pos.le)
    (fun t ht => (hz t ht).add w₀)
  simp only [hem, ← note_smul]
  simp only [note, sub_add_eq_sub_sub, sub_self]
  refine (Arc.const _).smul' (((arc_sash_lat (g₀.trans_le ha) hH' hψ w₀ v hz a₀ a₁).sub
    (arc_sash_lat g₀ hH hψ w₀ v hz a₀ a₁)).smul
      (arc_raw ay.fst f a₀ a₁ (.const _) ?_
        (firm_walk ay.fst hi c.firm ?_) (firm_walk f hi c.firm' ?_)))
  · refine (film_arc h hx f φ z ?_ φ' ?_ α ?_ (s.τ*ω+s.G α*ψ)).congr ?_
    · intro t ht; rw [add_sub_add_right_eq_sub]; exact e t ht
    · intro t ht; rw [add_sub_add_right_eq_sub]; exact (l t ht).snd
    · rw [add_sub_right_comm]; exact ha'.add (c.sweep.mono pg)
    · intro t ht; dsimp only; congr 2; ring
  · intro t ht; zprice [h.firm,e t ht,h.pos]
  · intro t ht; rw [add_sub_add_right_eq_sub]; zprice [h.firm,e t ht,h.pos]

theorem tube_gap (h : Strip p b s) (hx : Tube p s x)
    {g a : ℝ} {H H' : K} (hH : ExactPrice g H) (hH' : ExactPrice a H')
    (ha : g ≤ a) (pg : p ≤ g)
    {χ : Tune} (hc : RegularZ p χ Set.univ) :
    Tube p s (launch (sash H' - sash H) (trim p χ) x) := by
  have r := fringe_sub hH hH' ha
  have l := lift_trim p hc.liftsOn
  have v := launch_band r.coat (h.band hx) l
  refine ⟨⟨⟨_,v.band⟩,v.helic⟩,cut_top h hx pg hc r,?_⟩
  intro Y y ay hy
  simp only [pivot_top h hx pg hc r, ← integralZ_csmul]
  zreel [0,g,-b,-(2*p)-1]
  · intro t _
    zmove [at_hem h hx r.coat l]
  · intro t _ i hi n
    have j := (smul_ne_zero_iff.mp n).2
    have c := clip h hx pg r hi.1 j
    exact ⟨trivial,c.rise, (by simpa using c.firm'.2.price.sub c.firm.2.price),
      trim_cut (note_hit j).test⟩
  · rintro ⟨ψ,w,ω,t⟩ hi
    have u := hy zero_mem_delta
    refine diagonal_hem _ h hx hH hH' ha pg ay ?_ ?_ _ u.2.fst.price hi.1 _ _
    · intro t ht
      have v := (hy ht).1.sub u.1
      rwa [← sub_div, sub_sub_sub_cancel_right] at v
    · intro t ht
      have v := (hy ht).2.sub u.2
      rwa [sub_sub_sub_cancel_right] at v

lemma tube_regOp (h : Strip p b s) (hx : Tube p s x)
    {a : ℝ} {H' : K} (hH' : ExactPrice a H') (ha : p ≤ a)
    {χ : Tune} (hc : RegularZ p χ Set.univ) :
    Tube p s (regOp H' χ x) := by
  unfold regOp launch
  rw [voyage_trim (coat_sash _) (h.sails hx),
    coarse_voyage h hx (.mon p) le_rfl h.lt]
  exact tube_gap h hx (.mon _) hH' ha le_rfl hc

open Filter

lemma tube_wash {χ : Tune} (hp : 0 < p) (hc : RegularZ p χ Set.univ)
    (hs : Impact p s) (hx : Tube p s x) :
    Tube p s (wash χ x) := by
  obtain ⟨_, h⟩ := exists_strip hp hs
  exact h.toRowGood.tubeRules.closed.limZ
    ((eventually_ge_atTop p).mono (fun _ ha => tube_regOp h hx (.mon _) ha hc))
    (wash_lim hp.le (h.band hx) hc.liftsOn)

omit [Zoom] [KAreaRender] [KAreaSym] [KGeom] in
theorem detail_provider [KBridgeTheory] [KmanTheory] : @TideDetail actualTide :=
  detail tube_wash

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Mult.detail_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mult
