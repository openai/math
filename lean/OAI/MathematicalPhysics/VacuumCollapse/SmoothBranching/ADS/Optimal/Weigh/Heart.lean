module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh.Grain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Selecting free realizations for rough data

Use TT approximation on a single time-slice to select a calibrated
free field (in CEFE form). Read off a nonnegative energy and interpolate
with it.

* `purchase`: under the weak bounds (`Fabric`), get a free
  comparison and its energy estimate.
* `Dressed`: ultrapower application, controlling actual curvature
  via that comparison.
* `dressed`: establish those weak bounds starting from `Scale` by
  doubling the chiral matrix.
* `crossing`: summary, taking the last piece of wall algebra
  (`Fixed`) as input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open _root_.Set
open _root_.Filter hiding map₂
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open Reflection Years Ultra KV MeasureTheory
open Soft Soft.Geo Soft.Charge

-- Inner proofs use a common ambient context per section.

set_option linter.unusedSectionVars false
open scoped Real
open scoped FastInstances.Euclidean ComplexConjugate
open ADS.Wave CEFE.Wave Wave.WStable
open TT

section

variable [Request] [Design]

/-! ## Amplitude packing and charge -/

section Keys
variable [Moment]

/-- Frequencies through the medium cutoff. -/
def front : Finset GMode := Finset.univ.image (fun i : Cal => i.tone.2)

lemma front_mem (k) : k ∈ front ↔ (k.freq : ℝ) ≤ mid := by
  rw [front, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩; exact i.le
  · exact fun d => ⟨⟨(.pos, k), d⟩, Finset.mem_univ _, rfl⟩

lemma keys {E : Type} [AddCommMonoid E] (u : Tone → E) :
    ∑ i : Cal, u i.tone = ∑ k ∈ front, (u (.pos, k) + u (.neg, k)) := by
  calc
    _ = ∑ i ∈ Finset.univ ×ˢ front, u i :=
      Finset.sum_bij' (fun i _ => i.tone)
        (fun j d => ⟨j, (front_mem _).mp (Finset.mem_product.mp d).2⟩)
        (fun i _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, (front_mem _).mpr i.le⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    _ = _ := by
      rw [Finset.sum_product_right, show Finset.univ = ({.pos, .neg} : Finset Sense) by decide]
      simp

variable (c : GMode → ℂ)

def dye : Tone → ℂ
  | (.neg, k) => c k
  | (.pos, k) => conj (c k)

/-- Calibrating amplitude for the chosen approximation. -/
def litany : Tune := WithLp.toLp 2 fun i => dye c i.tone

lemma litany_real : Tune.real (litany c) := by
  unfold Tune.real
  ext i : 1
  rw [Tune.rev_apply]
  rcases i with ⟨⟨s, k⟩, _⟩
  cases s
  · rfl
  · exact starRingEnd_self_apply _

lemma jm (x : Tune) (i) : Tune.J (Tune.cardLie 1 0 x) i = i.vol * x i := by
  rw [Tune.J_apply, Tune.cardLie_time]
  have s : (i.sign.val : ℂ) ^ 2 = 1 := by
    exact_mod_cast (show i.sign.val ^ 2 = 1 by rw [← sq_abs, Sense.abs_val, one_pow])
  rw [show (i.freq : ℂ) = (i.sign.val : ℂ) * i.vol by exact_mod_cast i.freq_real, Complex.ofReal_one]
  calc
    _ = (-Complex.I ^ 2) * ((i.sign.val : ℂ) ^ 2) * (i.vol * x i) := by ring
    _ = _ := by rw [Complex.I_sq, s, neg_neg, mul_one, one_mul]

lemma blue (x : Tune) :
    WGeo.blue x 1 0 = ∑ i : Cal, i.vol * ‖x i‖ ^ 2 := by
  rw [WGeo.blue, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [jm, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma litany_blue :
    WGeo.blue (litany c) 1 0 = 2 * energySum front c := by
  rw [blue]
  change ∑ i : Cal, i.tone.2.freq * ‖dye c i.tone‖ ^ 2 = _
  rw [keys (fun j => j.2.freq * ‖dye c j‖ ^ 2), energySum, Finset.mul_sum]
  simp [dye, two_mul]

end Keys

/-! ## Eye algebra -/

def encode (x : CM 3) := packEye (x.map Complex.re) (x.map Complex.im)

lemma pack_add (a b c d) : packEye (a + c) (b + d) = packEye a b + packEye c d := by
  refine Prod.ext (funext fun i => Prod.ext ?_ ?_) (funext fun i => Prod.ext ?_ ?_)
  · exact neg_add (a.col i) (c.col i)
  · exact neg_add (b.col i) (d.col i)
  · exact neg_add (b.col i) (d.col i)
  · rfl

lemma encode_lin : IsLinearMap ℝ encode where
  map_add x y := by
    unfold encode
    rw [← pack_add]
    rfl
  map_smul c x := by
    have a (z : ℂ) : -(c • z).re = c • -z.re := by simp
    have b (z : ℂ) : -(c • z).im = c • -z.im := by simp
    have d (z : ℂ) : (c • z).re = c • z.re := by simp
    exact Prod.ext (funext fun i => Prod.ext (funext fun j => a (x j i)) (funext fun j => b (x j i)))
      (funext fun i => Prod.ext (funext fun j => b (x j i)) (funext fun j => d (x j i)))

def enL := encode_lin.mk'.toContinuousLinearMap

def encodePair (f : Linen) (q) := encode ((f + TT.dual f) q)

lemma encodePair_add (f g : Linen) (q) : encodePair (f + g) q = encodePair f q + encodePair g q := by
  rw [encodePair, dual_add, add_add_add_comm, Pi.add_apply, encode_lin.map_add]
  rfl

def encodePairHom (q : S3) : Linen →+ Two LorAlg :=
  AddMonoidHom.mk' (fun f => encodePair f q) (fun _ _ => encodePair_add _ _ _)

lemma encodePair_mode (k : GMode) (c : ℂ) (t : ℝ) (q : S3) :
    encodePair (c • mode (-t) k) q =
      eyeOne (.pos, k) (conj c) (t, q) + eyeOne (.neg, k) c (t, q) := by
  let u := mode (-t) k q
  let v := TT.mirror (mode (-t) k) q
  let D := (c • v).map (starRingEnd ℂ)
  let E := (2 : ℂ)⁻¹ • (u + v)
  let B := (Complex.I / 2) • (u - v)
  rw [encodePair, TT.dual, mirror_smul, encode, eyeOne, eyeOne, ← pack_add]
  congr 1
  · change (c • u + D).map Complex.re =
      (conj c • E.map (starRingEnd ℂ)).map Complex.re + (c • E).map Complex.re
    ext i j
    simp [E, D]
    ring
  · change (c • u + D).map Complex.im =
      (conj c • -(B.map (starRingEnd ℂ))).map Complex.re + (c • -B).map Complex.re
    ext i j
    simp [B, D, div_eq_mul_inv, map_ofNat]
    ring

lemma fabric_encode [Moment] (t : ℝ) (c) (q) :
    encode (fabricSum (-t) front c q) = eyeMix (litany c) (t, q) := by
  change encodePairHom q (packet (-t) front c) =
    ∑ i : Cal, eyeOne i.tone (dye c i.tone) (t, q)
  rw [packet, map_sum, keys (fun i => eyeOne i (dye c i) (t, q))]
  exact Finset.sum_congr rfl (fun _ _ => encodePair_mode ..)

/-! ## Free comparison at an arbitrarily large cutoff

This is an ordinary existence lemma about a single field on a single
slice. To prove it we can instantiate the charge calibration at a
sufficiently late index.
-/

lemma front_large [Scene] (B : ℝ) : Ev (B ≤ mid) := by
  unfold mid
  have k : Ev (0 < M ∧ M < d) := .of_forall ⟨M_pos, M_lt_h.trans h_lt_d⟩
  price [chi_pos, d_small, k]

structure Purchase (f : Linen) (bill rip t : ℝ) (v : Script) : Prop where
  plain : Plain {t} v
  sign : 0 ≤ fee t v
  near : ∃ g, Continuous g ∧ mass (f - g) ≤ 13 * rip ∧
    ∀ q, (t, q) ∈ ESU.half → fOf v (t, q) = encode (g q)
  value : ∃ b : ℝ, 2 * Charge.scale * b ^ 2 ≤ powerScale * fee t v ∧
    mass f ^ 2 ≤ 2 * (bill * b) + mass f * (13 * rip)

variable [TT.Theory] {f : Linen} {bill rip : ℝ} {t : ℝ}

lemma purchase_note [Moment] (p : Fabric f bill rip) (l : Calibration) {c}
    (k : mass (f - fabricSum (-t) front c) ≤ 13 * rip) :
    ∃ v, Purchase f bill rip t v := by
  obtain ⟨v, e⟩ := l.play (litany c)
  have z : fee t v = Charge.scale * (2 * energySum front c) := by
    rw [fee, l.value (litany_real c) e, litany_blue]
  refine ⟨v, e.slice _, ?_, ⟨_, fabricSum_cont .., k, ?_⟩, ⟨_, ?_, p.interpolate _ _ _ k⟩⟩
  · rw [z]
    have s := Charge.scale_pos
    unfold energySum
    positivity
  · intro q d
    rw [fabric_encode]
    exact e.field _ d
  · refine (mul_le_mul_of_nonneg_left (divided_cost ..)
      (mul_nonneg (by norm_num) Charge.scale_pos.le)).trans ?_
    rw [z]; apply le_of_eq; ring

variable [Scene] [SecMetric] [Compass] [Duet] [TractorAPI] [PairingAPI]
  [GeoExterior] [GeoCart] [EulerLagrangeAPI]

lemma purchase (p : Fabric f bill rip) (t) : ∃ v, Purchase f bill rip t v := by
  obtain ⟨B, b⟩ := p.approx (-t)
  obtain ⟨i, l, e⟩ := (calibration.and (front_large B)).exists
  obtain ⟨c, k⟩ := b front (fun m d => (front_mem m).mpr (d.le.trans e))
  exact purchase_note p l k

def Carries (f : Linen) (r : ESU → Two LorAlg) (t : ℝ) :=
  ∀ q, (t, q) ∈ ESU.half → r (t, q) = encode (f q)

variable {r : ESU → Two LorAlg}

lemma Carries.supply (h : Carries f r t) (c : Continuous f) :
    northL2 t r ≤ ‖enL‖ * mass f := by
  rw [north_congr (g := fun p => enL (f p.2)) ?_]
  swap
  · rintro ⟨s, q⟩ ⟨e, d⟩
    change s = t at e; subst s
    exact h q d
  rw [northL2, Real.sqrt_le_iff, mul_pow, sq_mass c]
  refine ⟨mul_nonneg (norm_nonneg _) (mass_nonneg _), ?_⟩
  refine (integral_mono_measure (Measure.restrict_le_self)
      (.of_forall (fun _ => sq_nonneg _)) (S3.ci ((enL.continuous.comp c).norm.pow 2))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (ip_bound_sq c) (sq_nonneg _))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _))
    ((S3.ci (c.norm.pow 2)).const_mul _) (.of_forall (fun q => ?_))
  change ‖enL (f q)‖ ^ 2 ≤ ‖enL‖ ^ 2 * ‖f q‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (enL.le_opNorm _) _

lemma Purchase.close {v} (d : Purchase f bill rip t v) (h : Carries f r t) (c : Continuous f) :
    northL2 t (r - fOf v) ≤ ‖enL‖ * (13 * rip) := by
  obtain ⟨g, e, k, z⟩ := d.near
  have i : Carries (f - g) (r - fOf v) t := by
    intro q y; rw [Pi.sub_apply, h q y, z q y, Pi.sub_apply, encode_lin.map_sub]
  exact (i.supply (c.sub e)).trans (mul_le_mul_of_nonneg_left k (norm_nonneg _))

/-! ## Returning to the ultrapower -/

section Traverse
variable [Adapter.SplitAPI] [Atlas] [EdgeAPI] [StillAPI]
variable {a b x ε : Hy ℝ} {g : Hy Reel}

/-- Passing to a chiral field with the costs needed for a
cubic error in the final charge. -/
structure Dressed (x ε : Hy ℝ) (g : Hy Reel) (f : Hy Linen) (bill rip : Hy ℝ) : Prop where
  woven : Ev (Fabric f bill rip)
  carries : Ev (Carries f (pureR g) x)
  price_bill : bill ≲ ε
  price_rip : rip ≲ ε ^ 2

lemma Small.cont_lift (z : Small a b x ε g) :
    Ev (ContinuousOn (pureR g) (Charge.slice x) ∧ ContinuousOn (weyl g) (Charge.slice x)) := by
  apply ev_and.mpr
  refine ⟨ev_forall.mpr (fun p => ev_imp.mpr fun h =>
    (z.pure_cost h).cd.mono fun c => c.continuousAt.continuousWithinAt),
    z.live.mono fun l => (cm_weyl l.smooth).continuous.continuousOn⟩

namespace Dressed
variable {u : Hy Linen} {toll loss : Hy ℝ} {v : Hy Script}
  (p : Dressed x ε g u toll loss) (z : Small a b x ε g)
  (d : Ev (Purchase u toll loss x v))
include p z d

lemma pass :
    northL2 x (weyl g - fOf v) ≲ ε ^ 2 := by
  have e : Ev (0 ≤ northL2 x (weyl g - fOf v) ∧ northL2 x (weyl g - fOf v) ≤
      ‖enL‖ * (13 * loss) + northL2 x (pureR g - weyl g)) := by
    filter_upwards [d, z.cont_lift, p.woven, p.carries] with _ d l w h
    refine ⟨north_nonneg, ?_⟩
    have m := (regF (plain_paper d.plain).reg).cont
    refine (Across.north_trim (l.1.sub m) (l.2.sub m)).trans (add_le_add (d.close h w.cont) ?_)
    exact le_of_eq (congrArg _ (sub_sub_sub_cancel_right ..))
  price [e, p.price_rip, z.gap_norm]

lemma stiffness :
    mass u ^ 4 ≲ ε ^ 2 * (fee x v + ε ^ 3) := by
  obtain ⟨k, e⟩ := ev_exists.mp (d.mono Purchase.value)
  have s : Ev (0 ≤ fee x v) := d.mono Purchase.sign
  price [e, s, p.price_bill, p.price_rip, z.pos, z.tiny, Charge.scale_pos]

lemma through : Across x ε g v := by
  have e : Ev (0 ≤ Small.size x g ∧ Small.size x g ≤
      ‖enL‖ * mass u + northL2 x (pureR g - weyl g)) := by
    filter_upwards [z.cont_lift, p.woven, p.carries] with _ l w h
    exact ⟨north_nonneg, (Across.north_trim l.1 l.2).trans (add_le_add (h.supply w.cont) le_rfl)⟩
  have s : Ev (0 ≤ fee x v) := d.mono Purchase.sign
  refine ⟨d.mono Purchase.plain, s, p.pass z d, ?_⟩
  price [e, p.stiffness z d, z.gap_norm, s, z.pos, z.tiny]

omit d in
theorem across : ∃ w : Hy Script, Across x ε g w := by
  obtain ⟨v, e⟩ := ev_exists.mp (p.woven.mono fun i => purchase i x)
  exact ⟨v, p.through z e⟩

end Dressed
end Traverse

end

/-!
## The chiral matrix and its reflection

Read off Weyl data from the spatial two-form slots. Use the
flat-leg constraint and compare with the TT conventions.
-/

open _root_.Matrix
variable {r : Two LorAlg}

def chiralRow (a : LorAlg) : CV 3 := fun j => ⟨a.2 j, -a.1 j⟩

/-- Electric + i magnetic, read from the spatial-spatial slots. -/
def chiral (r : Two LorAlg) : CM 3 := of fun i => chiralRow (r.2 i)

lemma chiralRow_linear : IsLinearMap ℝ chiralRow := by
  constructor
  · intro x y; funext i; apply Complex.ext
    · rfl
    · exact neg_add (x.1 i) (y.1 i)
  intro c x; funext i; change _ = c • chiralRow x i
  apply Complex.ext
  · rw [Complex.real_smul, Complex.re_ofReal_mul]; rfl
  rw [Complex.real_smul, Complex.im_ofReal_mul]
  exact (mul_neg c (x.1 i)).symm

lemma chiral_linear : IsLinearMap ℝ chiral where
  map_add x y := Matrix.ext fun i j => congrFun (chiralRow_linear.map_add (x.2 i) (y.2 i)) j
  map_smul c x := Matrix.ext fun i j => congrFun (chiralRow_linear.map_smul c (x.2 i)) j

def skewVec (x : Mat 3 3) : V 3 := ![x 2 1 - x 1 2, x 0 2 - x 2 0, x 1 0 - x 0 1]
def elSlots (r : Two LorAlg) : Mat 3 3 := of fun i => (r.2 i).2
def magSlots (r : Two LorAlg) : Mat 3 3 := of fun i => -(r.2 i).1

lemma wedgeSlots (r) : hWedge flatLegs r 0 =
    (CEFE.join (-(magSlots r).trace) (skewVec (elSlots r)),
     CEFE.join (-(elSlots r).trace) (-skewVec (magSlots r))) := by
  unfold magSlots elSlots skewVec
  vring

lemma skewVec_zero {x} (e : skewVec x = 0) : xᵀ = x := by
  have a : x 2 1 = x 1 2 := sub_eq_zero.mp (congrFun e 0)
  have b : x 0 2 = x 2 0 := sub_eq_zero.mp (congrFun e 1)
  have c : x 1 0 = x 0 1 := sub_eq_zero.mp (congrFun e 2)
  ext i j; rw [transpose_apply]; fin_cases i <;> fin_cases j <;> simp [a, b, c]

lemma chiral_stf (h : Charge.Pure r) : IsSTF (chiral r) := by
  have e := (wedgeSlots r).symm.trans (congrFun h 0)
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  have tc : (magSlots r).trace = 0 := neg_eq_zero.mp (congrFun a 0)
  have th : (elSlots r).trace = 0 := neg_eq_zero.mp (congrFun b 0)
  have x : skewVec (elSlots r) = 0 := by
    funext i; fin_cases i
    · exact congrFun a 1
    · exact congrFun a 2
    · exact congrFun a 3
  have y : -skewVec (magSlots r) = 0 := by
    funext i; fin_cases i
    · exact congrFun b 1
    · exact congrFun b 2
    · exact congrFun b 3
  constructor
  · exact Matrix.ext fun i j => Complex.ext
      (congrArg (· i j) (skewVec_zero x)) (congrArg (· i j) (skewVec_zero (neg_eq_zero.mp y)))
  rw [Matrix.trace]; apply Complex.ext
  · rw [Complex.re_sum]; exact th
  · rw [Complex.im_sum]; exact tc

lemma chiral_encode (h : Charge.Pure r) : encode (chiral r) = r := by
  rw [← (chiral_stf h).1]
  have m (i : Fin 3) : -((chiral r)ᵀ.map Complex.im).col i = (r.2 i).1 :=
    neg_neg _
  refine Prod.ext (funext fun i => ?_) (funext fun i => Prod.ext (m i) rfl)
  rw [← h.dual]
  exact Prod.ext rfl (m i)

/-! ## Reflection -/

lemma chiral_turn_row (q : S3) (r) (i : Fin 3) :
    chiral (turnTwo turnLor q r) i =
      ∑ j, Reflection.rot q j i • chiralRow (-turnLor q (r.2 j)) := by
  change chiralRow (turnTwo turnLor q r |>.2 i) = _
  let L := chiralRow_linear.mk'
  rw [turnTwo, Sym.pull₂_spatial, ← Finset.sum_neg_distrib]
  change L (∑ j, -(Reflection.rot q j i • turnLor q (r.2 j))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [← smul_neg, L.map_smul]
  rfl

lemma chiralRow_turn (q : S3) (x) (i) :
    chiralRow (-turnLor q x) i =
      conj (∑ j, chiralRow x j * Reflection.rot q j i) := by
  apply Complex.ext
  · rw [Complex.conj_re, Complex.re_sum]
    change -(-(rotT q *ᵥ x.2)) i = _
    rw [Pi.neg_apply, neg_neg]
    unfold mulVec dotProduct
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_comm (chiralRow x j), Complex.re_ofReal_mul]; rfl
  · rw [Complex.conj_im, Complex.im_sum, ← Finset.sum_neg_distrib]
    change -(-(rotT q *ᵥ x.1)) i = _
    rw [Pi.neg_apply, neg_neg]
    unfold mulVec dotProduct
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_comm (chiralRow x j), Complex.im_ofReal_mul]
    exact (neg_eq_iff_eq_neg.mpr (mul_neg _ _)).symm

lemma chiral_turn (q : S3) (r) :
    chiral (turnTwo turnLor q r) = (mirrorPoint q (chiral r)).map (starRingEnd ℂ) := by
  ext i j : 1
  rw [chiral_turn_row, Finset.sum_apply, Matrix.map_apply]
  simp only [mirrorPoint, Matrix.mul_assoc]
  rw [mul_apply, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Pi.smul_apply, chiralRow_turn, map_mul, transpose_apply, Matrix.map_apply,
    Complex.conj_ofReal, Complex.real_smul]
  rfl

lemma chiral_wall {f : Linen} {q} (z : S3.z q = 0) (e : f q = chiral r)
    (t : turnTwo turnLor q r = r) : f q = TT.dual f q := by
  rw [TT.dual, bar, mirror, S3.mirror_eq_self_iff.mpr z, e, ← chiral_turn, t]

/-! ## North branch

Use an extension smooth everywhere on ESU. Only its restriction
at one time is used in the bounds.
-/

def lock (A : Mat 4 4) := Real.smoothTransition (4 * A.det - 1) • A⁻¹

lemma cd_lock : ContDiff ℝ ∞ lock := by
  apply contDiff_iff_contDiffAt.mpr
  intro A
  by_cases h : A.det < 1 / 4
  · apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.matrix_det.eventually (gt_mem_nhds h)] with B t
    change B.det < 1 / 4 at t
    rw [lock, Real.smoothTransition.zero_of_nonpos (by linarith only [t]), zero_smul]
  exact ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id.matrix_det).sub contDiff_const)).contDiffAt).smul
    (contDiffAt_id.matrix_inv (by change A.det ≠ 0; linarith only [h]))

def mount (g : Reel) (p) := (page g p).solder

/-- Smooth extension via clipped inverse solder. -/
def tower (g : Reel) (p) := chiral (pull₂ (lock (mount g p)) (weyl g p))

variable [Adapter.SplitAPI] [GeoExterior] [Atlas] [TractorAPI] [EdgeAPI] [PairingAPI]
  [GeoCart] [EulerLagrangeAPI] [StillAPI]

lemma mount_cm {g : Reel} (c : Cm ESU ∞ g) : Cm ESU ∞ (mount g) := by
  rw [show mount g = fun p => 1 + legPart (conn g p) from funext fun p => by
    rw [mount, PairingAPI.solder_eq, page_a]]
  exact cm_const.add ((cm_conn c).postcomp Small.leg_map.mk'.toContinuousLinearMap.contDiff)

lemma tower_cm {g : Reel} (c : Cm ESU ∞ g) : Cm ESU ∞ (tower g) := by
  have k : ContDiff ℝ ∞ (fun x : Mat 4 4 × Two LorAlg => pull₂ x.1 x.2) := by poly_fam
  exact ((((mount_cm c).postcomp cd_lock).prodMk (cm_weyl c)).postcomp k).postcomp
    chiral_linear.mk'.toContinuousLinearMap.contDiff

variable {a b t ε : Hy ℝ} {g : Hy Reel} {p : Hy ESU}

lemma Small.tower_agree (h : Small a b t ε g) (z : At t p) :
    Ev (tower g =ᶠ[𝓝 p] chiral ∘ pureR g) := by
  have d : Ev (1 / 2 < (mount g p).det) :=
    ((h.near z).map_nhds continuousAt_id.matrix_det).ev (lt_mem_nhds (by norm_num))
  filter_upwards [d, h.live] with _ d c
  filter_upwards [(mount_cm c.smooth).continuous.continuousAt.matrix_det.eventually (lt_mem_nhds d)] with q y
  change 1 / 2 < (mount g q).det at y
  rw [tower, lock, Real.smoothTransition.one_of_one_le (by linarith only [y]), one_smul,
    Function.comp_apply, pureR, prism, page_F, mount]

/-! ## First-order budgets across the seam -/

section Ferry

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma fee_prod {x : Hy E} {y : Hy F} (a : ‖x‖ ≲ ε) (b : ‖y‖ ≲ ε) :
    ‖(x, y)‖ ≲ ε := by
  change max ‖x‖ ‖y‖ ≲ ε
  price [a, b]

lemma fee_fin [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] {x : Hy (ι → E)} (h : ∀ i : ι, ‖x i‖ ≲ ε) :
    ‖x‖ ≲ ε := by
  classical
  refine fee_congr (.of_forall (Finset.univ_sum_single _).symm)
    (fee_sum _ (fun i => fee_lim (L := Pi.single i) ?_ (h i)))
  exact (ContinuousLinearMap.single ℝ (fun _ => E) i).isLinear

lemma ferry [FiniteDimensional ℝ E] {x : Hy E} {q : Hy S3}
    (L : S3 → E → F)
    (c : Continuous (Function.uncurry L))
    (s : ∀ a r u, L a ((r : ℝ) • u) = r • L a u)
    (h : ‖x‖ ≲ ε) :
    ‖L q x‖ ≲ ε := by
  obtain ⟨C, b⟩ := (isCompact_univ.prod (isCompact_closedBall 0 1)).exists_bound_of_continuousOn c.continuousOn

  have k (a u) : ‖L a u‖ ≤ ‖u‖ * C := by
    by_cases z : u = 0
    · subst u
      have y : L a 0 = 0 := by simpa using s a 0 0
      simp [y]
    have n := norm_pos_iff.mpr z
    let v := ‖u‖⁻¹ • u
    have y : ‖L a v‖ ≤ C := b (a, v) ⟨mem_univ _, by
      simp [v, norm_smul, inv_mul_cancel₀ n.ne']⟩
    have e := mul_le_mul_of_nonneg_left y n.le
    rwa [← Real.norm_of_nonneg n.le, ← norm_smul, ← s,
      show ‖u‖ • v = u from smul_inv_smul₀ n.ne' _, Real.norm_of_nonneg n.le] at e
  have y : Ev (‖L q x‖ ≤ ‖x‖ * C) := .of_forall (k ..)
  price [h, y]

end Ferry

abbrev FieldM := ESU → M3
abbrev jetData (u : FieldM) (p : ESU) := (u p, TT.jet u p)
def divField (u : FieldM) (p : ESU) := (TT.d 0 u p).2

/-- Pointwise, through one derivative including time for simplicity. -/
structure Tag (ε : Hy ℝ) (u : Hy FieldM) (p : Hy ESU) : Prop where
  stf : Ev (IsSTF (u p))
  cost : ‖jetData u p‖ ≲ ε
  div : ‖divField u p‖ ≲ ε ^ 2

lemma divField_sum (u : FieldM) (p : ESU) :
    divField u p = ∑ i : Fin 3, Ederiv i.succ u p i :=
  funext fun _ => by rw [Finset.sum_apply]; rfl

lemma Small.tower_deriv (h : Small a b t ε g) (z : At t p) (i) :
    Ev (Ederiv i (tower g) p = chiral (Ederiv i (pureR g) p)) := by
  filter_upwards [h.tower_agree z, (h.pure_cost z).cd] with _ e c
  exact (frD_congr _ i e).trans (frD_clm _ c chiral_linear.mk'.toContinuousLinearMap i)

lemma Small.tag (h : Small a b t ε g) (z : At t p) :
    Tag ε (tower g) p := by
  constructor
  · filter_upwards [h.tower_agree z, h.pure, z] with _ e d z
    rw [e.self_of_nhds]
    exact chiral_stf (d _ z)
  · refine fee_prod (fee_congr ((h.tower_agree z).mono fun e => e.self_of_nhds)
      (fee_lim chiral_linear (h.pure_cost z).val))
      (fee_fin fun i => fee_congr (h.tower_deriv z i) (fee_lim chiral_linear ((h.pure_cost z).der i)))
  refine fee_congr ?_ (fee_lim chiralRow_linear (h.pay_div z))
  filter_upwards [eventually_all.mpr (h.tower_deriv z)] with _ e
  rw [divField_sum, traceD]
  let L := chiralRow_linear.mk'
  change _ = L _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [e]; rfl)

attribute [local instance] S3.topGroup

lemma cont_O : Continuous flipO := by
  unfold flipO
  simp only [rot_eq]
  exact (((S3.cm_rotate (k := 0)).continuous.comp continuous_inv).neg).matrix_map Complex.continuous_ofReal

abbrev JetData := M3 × (Fin 4 → M3)

/-- Jet transformation in TT reflection. -/
def castJet (q : S3) (w : JetData) : JetData :=
  (WCart.pullC (flipO q) w.1, WCart.pullDC (flipO q) w.1 w.2)

lemma cont_cast : Continuous (Function.uncurry castJet) := by
  have o : Continuous (fun x : S3 × JetData => flipO x.1) := cont_O.comp continuous_fst
  unfold Function.uncurry castJet
  unfold WCart.pullDC WCart.pullC
  apply Continuous.prodMk
  · exact (o.matrix_transpose.matrix_mul continuous_snd.fst).matrix_mul o
  have d (j) : Continuous (fun x : S3 × JetData => x.2.2 j) :=
    (continuous_apply _).comp continuous_snd.snd
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => exact (o.matrix_transpose.matrix_mul (d 0)).matrix_mul o
  | succ i =>
    have h : Continuous (fun x : S3 × JetData => WCart.pullO (flipO x.1) i) :=
      (o.matrix_det.sub continuous_const).smul (o.matrix_mul continuous_const)
    exact (((h.matrix_transpose.matrix_mul continuous_snd.fst).matrix_mul o).add
      ((o.matrix_transpose.matrix_mul (continuous_finsetSum _ fun j _ =>
        (o.matrix_elem j i).smul (d j.succ))).matrix_mul o)).add
      ((o.matrix_transpose.matrix_mul continuous_snd.fst).matrix_mul h)

lemma cast_scale (q) (t : ℝ) (w : JetData) : castJet q (t • w) = t • castJet q w := by
  apply Prod.ext
  · simp [castJet, WCart.pullC]
  funext j
  cases j using Fin.cases with
  | zero => simp [castJet, WCart.pullDC, WCart.pullC]
  | succ i =>
    simp only [castJet, WCart.pullDC, Fin.cases_succ, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
    simp only [smul_comm (_ : ℂ) t, ← Finset.smul_sum,
      Matrix.mul_smul, Matrix.smul_mul, smul_add]

variable [TT.Theory] {u : Hy FieldM}

lemma Tag.flip (d : Tag ε u (ESU.mirror p)) (c : Ev (Cm ESU ∞ u)) :
    Tag ε (TT.flip u) p := by
  constructor
  · exact d.stf.mono fun e => mirror_stf (f := fun _ => u (ESU.mirror p)) (fun _ => e) p.2
  · refine fee_congr ?_ (ferry (q := p.2) _ cont_cast cast_scale d.cost)
    filter_upwards [c] with _ c
    exact Prod.ext rfl (TT.Theory.jet_flip c.cmAt)
  refine fee_congr ?_ (ferry (q := p.2) (fun q v => (flipO q)ᵀ *ᵥ v) ?_ ?_ d.div)
  · filter_upwards [c, d.stf] with _ c e
    have k := TT.Theory.d_flip c.cmAt e 0
    rw [neg_zero] at k
    exact congrArg Prod.snd k
  · exact (cont_O.comp continuous_fst).matrix_transpose.matrix_mulVec continuous_snd
  · exact fun _ _ _ => Matrix.mulVec_smul ..

lemma stf_bar {x : M3} (h : IsSTF x) : IsSTF (barL x) := by
  constructor
  · exact congrArg barL h.1
  have e := congrArg (starRingEnd ℂ) h.2
  rw [Matrix.trace, map_sum, map_zero] at e
  exact e

lemma jet_bar_lin : IsLinearMap ℝ (fun z : JetData => (barL z.1, fun i => barL (z.2 i))) where
  map_add _ _ := Prod.ext (barL.map_add ..) (funext fun _ => barL.map_add ..)
  map_smul _ _ := Prod.ext (barL.map_smul ..) (funext fun _ => barL.map_smul ..)

lemma vec_bar_lin : IsLinearMap ℝ (fun x : CV 3 => star x) := ⟨star_add, fun _ _ => by simp⟩

lemma Tag.bar (d : Tag ε u p) (c : Ev (Cm ESU ∞ u)) :
    Tag ε (bar u) p := by
  constructor
  · exact d.stf.mono fun e => stf_bar e
  · refine fee_congr ?_ (fee_lim jet_bar_lin d.cost)
    exact c.mono fun i => Prod.ext rfl (funext fun j => frD_clm _ i.cmAt.one barL j)
  refine fee_congr ?_ (fee_lim vec_bar_lin d.div)
  filter_upwards [c] with _ c
  rw [divField_sum, divField_sum, star_sum]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun x : M3 => x j)
    (frD_clm _ c.cmAt.one barL j.succ))

lemma fabric_cm {f : FieldM} (c : Cm ESU ∞ f) (t : ℝ) :
    Cm S3 ∞ (TT.slice t f) := fun _ => c.cmAt.slice_right S3.reg

lemma face {r s t : ℝ} {q : S3} {f : FieldM} (c : Cm ESU ∞ f) (i : IsSTF (f (t, q)))
    (h : ‖jetData f (t, q)‖ ≤ r) (d : ‖divField f (t, q)‖ ≤ s) :
    GoodFace r s (TT.slice t f) q := by
  have e : (fun i => Qderiv i (TT.slice t f) q) =
      TT.jet f (t, q) ∘ Fin.succ :=
    funext fun i => (Ederiv_space c.cmAt.one i).symm
  refine ⟨i, ?_, ?_⟩
  · rw [TT.row, e]
    refine le_trans (max_le_max le_rfl ?_) h
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (TT.jet f (t, q)) i.succ
  rw [TT.div, e]; exact d

lemma face_uniform (A : S3 → Prop) (s : Ev (0 < (ε : ℝ))) (c : Ev (Cm ESU ∞ u))
    (h : ∀ q : Hy S3, Ev (A q) → Tag ε u (t, q)) :
    ∃ D : ℝ, 0 < D ∧ Ev (∀ r ≥ D, ∀ q, A q →
      GoodFace (r * ε) (r * ε ^ 2) (TT.slice t u) q) := by
  obtain ⟨B, b, x⟩ := uniform A (fun q => ‖jetData u (t, q)‖) fun _ d => (h _ d).cost
  obtain ⟨C, k, y⟩ := uniform A (fun q => ‖divField u (t, q)‖) fun _ d => (h _ d).div

  have m : Ev (∀ q, A q → IsSTF (u (t, q))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun d => (h _ d).stf
  refine ⟨max B C, by positivity, ?_⟩
  filter_upwards [s, c, x, y, m] with _ s c x y m r z q d
  obtain ⟨l, v⟩ := max_le_iff.mp z
  refine face c (m q d) (le_trans ?_ (mul_le_mul_of_nonneg_right l s.le))
    (le_trans ?_ (mul_le_mul_of_nonneg_right v (sq_nonneg _)))
  · simpa only [abs_norm, abs_of_pos s] using x q d
  · simpa [abs_of_pos s] using y q d

/-- Reflection algebra at the equator. -/
def Fixed : Prop :=
  ∀ (p : ESU) (r : Two LorAlg), ESU.z p = 0 → Charge.Pure r → traceTwo p r →
    turnTwo turnLor p.2 r = r

def start (t) (g) := TT.slice t (tower g)

namespace Small
variable (h : Small a b t ε g)
include h

lemma bulk_agree : Ev (∀ p ∈ Charge.slice t, tower g p = chiral (pureR g p)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun z => (h.tower_agree z).mono fun e => e.self_of_nhds

lemma carries : Ev (Carries (quilt (start t g)) (pureR g) t) := by
  filter_upwards [h.bulk_agree, h.pure] with _ e y q z
  rw [quilt, splice, ite_eq_left (show 0 ≤ S3.z q from z), start, TT.slice,
    e _ ⟨rfl, z⟩, chiral_encode (y _ ⟨rfl, z⟩)]

lemma matched (d : Fixed) : Ev (Matched (start t g) (TT.dual (start t g))) := by
  filter_upwards [h.bulk_agree, h.pure, h.pure_edge] with _ e y l q z
  have k : (t, q) ∈ Charge.slice t := ⟨rfl, z.ge⟩
  exact chiral_wall (f := start t g) z (e _ k) (d (t, q) _ z (y _ k) (l _ k z))

lemma panel (d : Fixed) :
    ∃ C : ℝ, 0 < C ∧ Ev (Panel (C * ε) (C * ε ^ 2) (start t g) (TT.dual (start t g))) := by
  have x : Ev (Cm ESU ∞ (tower g)) := h.live.mono fun l => tower_cm l.smooth
  have y : Ev (Cm ESU ∞ (TT.flip (tower g))) :=
    x.mono fun c _ => TT.Theory.cmAt_flip c.cmAt
  have k : Ev (Cm ESU ∞ (bar (TT.flip (tower g)))) :=
    y.mono fun c => c.postcomp barL.contDiff
  obtain ⟨A, m, n⟩ := face_uniform (t := t) (fun q => 0 ≤ S3.z q) h.pos x
    (fun _ e => h.tag (e.mono fun z => ⟨rfl, z⟩))
  obtain ⟨B, u, v⟩ := face_uniform (t := t) (fun q => S3.z q < 0) h.pos k (by
    intro q e
    have z : At t (ESU.mirror (t, q)) := e.mono fun r =>
      ⟨rfl, by change 0 ≤ ESU.z _; rw [ESU.z_mirror]; exact neg_nonneg.mpr r.le⟩
    exact ((h.tag z).flip x).bar y)
  refine ⟨max A B, by positivity, ?_⟩

  filter_upwards [x, n, v, h.matched d] with _ x n v e
  have c : Cm S3 ∞ (start t g) := fabric_cm x t
  exact ⟨c, cm_dual c, e, n _ (le_max_left ..), v _ (le_max_right ..)⟩

lemma dressed (d : Fixed) :
    ∃ f : Hy Linen, ∃ bill rip : Hy ℝ, Dressed t ε g f bill rip := by
  obtain ⟨C, c, z⟩ := h.panel d
  refine ⟨_, billC * (C * ε), ripC * (C * ε ^ 2), ?_, h.carries, by price [], by price []⟩
  filter_upwards [h.pos, z] with _ s k
  exact k.fabric (by positivity) (by positivity)

end Small

theorem crossing [Request] [Design] [Scene] [SecMetric] [Compass] [Duet]
    (d : Fixed) : Crossing := by
  intro _ _ _ _ _ h
  obtain ⟨_, _, _, z⟩ := h.dressed d
  exact z.across h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh
