module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CartMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Polar phase dictionary proofs

This implements the change of variables convention between Plate
and the polar tubes around the photon region (cf. ADS roptic).
`CartTheory` covers algebraic identities, holomorphic regularity
and raw models; `CartMore` covers the deck fibers and price estimates.
For the inverse on a disc with moving angular origin we actually use
the chart centered at the fixed angle; see `Side.localEq`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

noncomputable section
section
open ZoomCalc hiding shiftZ
open Ultra AxK
open Plate hiding dt rot
open scoped Matrix

namespace CartProof
open scoped KArith

variable [Zoom]

open ZoomCalc.K (sin cos)

/-! ## Algebra (not restricted to the working belt) -/

def forward (x : KV 4) := Matrix.mulVec ((polarJac x)⁻¹ᵀ)
def pull (x : KV 4) := Matrix.mulVec ((polarJac x)ᵀ)

variable {x : KV 4} {z : Pt K}

lemma pull_zero (x v) : pull x v 0 = v 0 := by
  simp [pull, Matrix.mulVec, dotProduct, Fin.sum_univ_four, polarJac]

lemma dt_pull (x : KV 4) : pull x dt = dt := by
  apply ext4
  · exact pull_zero ..
  all_goals simp [pull, dt, Matrix.mulVec, dotProduct, Fin.sum_univ_four, polarJac]

lemma zooms (r z) : toCart (Plate.zoom r z) = Plate.zoom r (toCart z) := by
  have e := (ktx_smul r 0 z.2)
  rw [mul_zero] at e
  simp only [toCart, zoom, e, Matrix.mulVec_smul, ksp_smul]

section
variable [AxK.Theory]

lemma unitJ (h : x ∈ polarDom) : IsUnit (polarJac x).det := by
  rw [det_polarJac]
  exact (mul_pos (pow_pos h.1 2) (cos_pos h)).ne'.isUnit.neg

lemma pull_forward (h : x ∈ polarDom) (v) : pull x (forward x v) = v := by
  rw [pull, forward, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (unitJ h), Matrix.transpose_one, Matrix.one_mulVec]

lemma forward_pull (h : x ∈ polarDom) (v) : forward x (pull x v) = v := by
  rw [pull, forward, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (unitJ h), Matrix.transpose_one, Matrix.one_mulVec]

lemma mom (h : z.1 ∈ polarDom) :
    ktx 0 (toCart z).2 = forward z.1 (ktx 0 z.2) := by
  refine ktx_ext ?_ (by rw [ksp_ktx]; rfl)
  rw [← pull_zero z.1 (forward _ _), pull_forward h]
  rfl

lemma back (h : z.1 ∈ polarDom) :
    pull z.1 (ktx 0 (toCart z).2) = ktx 0 z.2 := by rw [mom h, pull_forward h]

lemma left (a : K) (z : Pt K) (h : z.1 ∈ polarPatch a) : toPolar a (toCart z) = z := by
  have e : polarInv a (toCart z).1 = z.1 := polarInv_polar h
  apply Prod.ext e
  change ksp (pull (polarInv a (toCart z).1) _) = _
  rw [e, back h.1, ksp_ktx]

lemma right (a : K) (z : Pt K) (h : z.1 ∈ polarTarget a) : toCart (toPolar a z) = z := by
  have e : ktx 0 (toPolar a z).2 = pull (polarInv a z.1) (ktx 0 z.2) := by
    refine ktx_ext ?_ (by rw [ksp_ktx]; rfl)
    rw [pull_zero]
    rfl
  refine Prod.ext (polar_polarInv h) ?_
  change ksp (forward (polarInv a z.1) (ktx 0 (toPolar a z).2)) = _
  rw [e, forward_pull (polarInv_maps h).1, ksp_ktx]

omit [AxK.Theory] in
lemma pair (x : KV 4) (g : KMat 4 4) (v w) :
    let g' := (polarJac x)ᵀ * g * polarJac x
    v ⬝ᵥ (g'⁻¹ *ᵥ w) = forward x v ⬝ᵥ (g⁻¹ *ᵥ forward x w) := by
  dsimp only
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  rfl

lemma dt_pair (g : KMat 4 4) : dt ⬝ᵥ (g *ᵥ dt) = g 0 0 := by
  rw [dt_dotProduct, dt_eq, Matrix.mulVec_single_one]
  rfl

public theorem coefficients (h : z.1 ∈ polarDom) (g : KMat 4 4) :
    let g' := (polarJac z.1)ᵀ * g * polarJac z.1
    let p := ktx 0 (toCart z).2
    let v := ktx 0 z.2
    (g.det ≠ 0 → g'.det ≠ 0) ∧ g'⁻¹ 0 0 = g⁻¹ 0 0 ∧
      (g'⁻¹ *ᵥ v) 0 = (g⁻¹ *ᵥ p) 0 ∧
      v ⬝ᵥ (g'⁻¹ *ᵥ v) = p ⬝ᵥ (g⁻¹ *ᵥ p) := by
  dsimp only
  have fdt := forward_pull h dt
  rw [dt_pull] at fdt
  refine ⟨fun d => ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (unitJ h).ne_zero d) (unitJ h).ne_zero
  · rw [← dt_pair (_⁻¹), pair, fdt, dt_pair]
  · rw [← dt_dotProduct (_ *ᵥ _), pair, fdt, dt_dotProduct, mom h]
  · rw [pair, mom h]

lemma root (h : z.1 ∈ polarDom) (g : KMat 4 4) :
    OpticK.root g (toCart z).2 =
      OpticK.root ((polarJac z.1)ᵀ * g * polarJac z.1) z.2 := by
  obtain ⟨_,a,b,c⟩ := coefficients h g
  unfold OpticK.root
  dsimp only
  rw [a,b,c]

def sweep (r y : K) (v : KV 4) :=
  vec4 (v 0) (r * cos y * v 2)
    (cos y * v 1 + sin y * v 3) (r * (-sin y * v 1 + cos y * v 3))

omit [AxK.Theory] in
lemma formula (x v) : pull x v = sweep (x 2) (x 3) (rot (-(x 1)) v) := by
  apply ext4
  · rw [pull_zero]; rfl
  all_goals
    simp [pull, Matrix.mulVec, dotProduct, polarJac, Fin.sum_univ_four, sweep, rot]
    karith

lemma turns (h : z.1 ∈ polarDom) (θ : K) :
    toCart (shiftZ θ z.1, z.2) = Plate.rot θ (toCart z) := by
  refine Prod.ext (polar_shiftZ θ z.1) ?_
  change ksp (forward (shiftZ θ z.1) _) = ksp (rot θ _)
  have e : pull (shiftZ θ z.1) (rot θ (ktx 0 (toCart z).2)) = ktx 0 z.2 := by
    refine Eq.trans ?_ (back h)
    rw [formula, formula]
    simp only [shiftZ, vec4_2, vec4_3, vec4_1, ← rot_add]
    rw [neg_add, add_assoc, neg_add_cancel, add_zero]
  exact congrArg ksp ((congrArg (forward _) e.symm).trans
    (forward_pull ((polarDom_shiftZ _).mpr h) _))

lemma shifts (t z) : toCart (Plate.shift t z) = Plate.shift t (toCart z) := by
  have eq x : shiftT t x = x + Pi.single 0 t := by
    rw [shiftT_eq_add_smul, dt_eq]
    simp [← Pi.single_smul]
  simp only [Plate.shift, toCart, ← eq, polar_shiftT]
  rfl

def roll (z : Pt K) := rot (-(z.1 1)) (ktx 0 (toCart z).2)

lemma sweep_roll (h : z.1 ∈ polarDom) : sweep (z.1 2) (z.1 3) (roll z) = ktx 0 z.2 :=
  (formula _ _).symm.trans (back h)

lemma angular (h : z.1 ∈ polarDom) :
    (toCart z).1 1 * (toCart z).2 1 - (toCart z).1 2 * (toCart z).2 0 = z.2 0 := by
  refine Eq.trans ?_ (congrFun (sweep_roll h) 1)
  rw [show (toCart z).1 = polar z.1 from rfl, polar_eq]
  change _ = z.1 2 * cos (z.1 3) *
    (sin (-z.1 1) * (toCart z).2 0 + cos (-z.1 1) * (toCart z).2 1)
  simp only [vec4_1, vec4_2, K.sin_neg, K.cos_neg]
  karith

lemma radial (h : z.1 ∈ polarDom) :
    ksp (toCart z).1 ⬝ᵥ (toCart z).2 = z.1 2 * z.2 1 := by
  have e := congrFun (sweep_roll h) 2
  change cos _ * (cos _ * (toCart z).2 0 - sin _ * (toCart z).2 1) +
    sin _ * (toCart z).2 2 = z.2 1 at e
  rw [← e, K.sin_neg, K.cos_neg, show (toCart z).1 = polar z.1 from rfl]
  simp [polar, dotProduct, Fin.sum_univ_three, unit]
  karith

lemma norm_sq (h : z.1 ∈ polarDom) :
    (toCart z).2 ⬝ᵥ (toCart z).2 = z.2 1 ^ 2 + ((toTS z).I / z.1 2) ^ 2 := by
  let r := z.1 2
  let y := z.1 3
  let v := roll z
  have e : z.2 0 / cos y = r * v 2 :=
    (div_eq_iff (cos_pos h).ne').mpr (by
      rw [mul_right_comm]
      exact (congrFun (sweep_roll h) 1).symm)
  have f : cos y * v 1 + sin y * v 3 = z.2 1 := congrFun (sweep_roll h) 2
  have g : r * (-sin y * v 1 + cos y * v 3) = z.2 2 := congrFun (sweep_roll h) 3
  have ei : (toTS z).I ^ 2 = (z.2 0 / cos y)^2 + z.2 2 ^ 2 :=
    K.sq_sqrt (by positivity)
  calc
    _ = srad (ktx 0 (toCart z).2) ^ 2 := by
      rw [srad_sq, dotProduct, Fin.sum_univ_three, sq, sq, sq]
      rfl
    _ = srad v ^ 2 := by rw [show v = roll z from rfl, roll, srad_rot]
    _ = _ := by
      rw [srad_sq, div_pow, ei, e, ← f, ← g, mul_pow, mul_pow,
        ← mul_add, mul_div_cancel_left₀ _ (pow_ne_zero _ h.1.ne')]
      karith [K.sin_sq_add_cos_sq y * ((v 1)^2 + (v 3)^2)]

end

/-! ## Working charts -/

lemma pi : 314 / 100 < K.pi := by
  have h : 314 / 100 < Real.pi := by karith [Real.pi_gt_d2]
  simpa [map_ofNat, K.pi] using K.real_strictMono h

lemma cosBound {t : K} (ht : |t| < 1.56) : 0.005 ≤ cos t := by
  suffices K.real (1 / 200) ≤ cos t by
    simp only [map_div₀, map_one, map_ofNat] at this
    karith [this]
  have hr := Reads.rep t
  apply (Reads.real _).le hr.cos
  have ht' : |t| < K.real (156 / 100) := by
    rw [map_div₀, map_ofNat, map_ofNat]
    karith [ht]
  refine (hr.abs.ev_lt (Reads.real _) ht').mono ?_
  intro a ha
  rw [← Real.cos_abs]
  refine le_trans ?_ (Real.one_sub_mul_le_cos (abs_nonneg _) (by karith [ha, Real.pi_gt_d2]))
  rw [le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  karith [ha, Real.pi_gt_d2]

lemma beltDom (h : z ∈ phaseBelt) : z.1 ∈ polarDom :=
  ⟨by karith [h.1.1], by karith [pi, h.2]⟩

open scoped Matrix.Norms.Elementwise in
lemma readInv {M : KMat 4 4} {N : Hy (Mat 4 4)} (h : Reads M N) (g : M.det ≠ 0) :
    Reads M⁻¹ N⁻¹ :=
  ((DrawsAt.id (a := M)).matrix_inv g).reads h

lemma readTr {M : KMat 4 4} {N : Hy (Mat 4 4)} (h : Reads M N) :
    Reads Mᵀ Nᵀ := fun i j => h.entry j i

lemma models [AxK.Theory] : ModelsOn toCart toCartR phaseBelt := by
  intro z hz u hu
  have l := readInv (model_polarJac (Set.mem_univ _) hu.fst) (unitJ (beltDom hz)).ne_zero
  exact (model_polar (Set.mem_univ _) hu.fst).pair
    ((readTr l).mulVec (.ktx .zeroK hu.snd)).ksp

lemma sideTarget {a} (h : (a, z) ∈ phaseSide) : z.1 ∈ polarTarget a := by
  change 0 < _
  have b : 0.001 ≤ rot (-a) z.1 1 := h.2
  karith [b]

lemma modelsInv [AxK.Theory] :
    ModelsOn (Function.uncurry toPolar) (Function.uncurry toPolarR) phaseSide := by
  intro q hq u hu
  have l := model_polarInv (show (q.1, q.2.1) ∈ _ from sideTarget hq) (hu.fst.pair hu.snd.fst)
  exact l.pair ((readTr (model_polarJac (Set.mem_univ _) l)).mulVec
    (.ktx .zeroK hu.snd.snd)).ksp

lemma period_rot {k} (hk : IntK k) (v) : rot (k * (2 * K.pi)) v = v := by
  rw [mul_comm]
  have h := hk.wave_eq_one
  have c := congrArg KC.re h
  have s := congrArg KC.im h
  simp [KC.wave] at c s
  simp [rot, c, s]

lemma patchSelf (h : x ∈ polarDom) : x ∈ polarPatch (x 1) :=
  ⟨h, by rw [sub_self, abs_zero]; karith [pi]⟩

lemma deck [AxK.Theory] {y} (hz : z ∈ phaseBelt) (hy : y ∈ phaseBelt) (e : toCart z = toCart y) :
    ∃ φ, IntK (φ/(2 * K.pi)) ∧ y = (shiftZ φ z.1, z.2) := by
  obtain ⟨k, hk, ey⟩ := (polar_eq_polar_iff (beltDom hz) (beltDom hy)).mp (congrArg Prod.fst e)
  refine ⟨k * (2 * K.pi), ?_, ?_⟩
  swap
  · show y = (shiftZ (k * (2 * K.pi)) z.1, z.2)
    have eb := turns (beltDom hz) (k * (2 * K.pi))
    rw [Plate.rot, period_rot hk, period_rot hk, ksp_ktx, e, ← ey] at eb
    rw [← ey]
    have et := congrArg (toPolar (y.1 1)) eb
    change _ = toPolar _ (toCart y) at et
    have hp := patchSelf (beltDom hy)
    exact ((left _ y hp).symm.trans et.symm).trans (left _ _ hp)
  · rwa [mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) K.pi_ne_zero)]

/-! ## Regularity, first in the forward direction -/

lemma small {x : K} (h : High 0 x) : |x| < 1 / 100000 := by
  have lo : Low 0 ((1 : K) / 100000) := by
    simpa [map_ofNat] using (ExactPrice.real (c := 1 / 100000) (by karith)).low
  exact (h.abs_lt lo).trans_eq (abs_of_pos (by karith))

lemma lo {x : K} (h : 0.0001 ≤ x) : Low 0 x :=
  fun g => by karith [h, (le_abs_self x).trans_lt (small g)]

lemma cheap {x : K} (h : |x| ≤ 10) : Price 0 x :=
  (Price.ofNat 10).of_abs_le (h.trans (le_abs_self _))

lemma vecPrice {a b c d : K} (ha : Price 0 a) (hb : Price 0 b)
    (hc : Price 0 c) (hd : Price 0 d) :
    Price 0 (vec4 a b c d) := by
  intro i
  fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

lemma priceJ (r : Price 0 (x 2)) : Price 0 (polarJac x) := by
  have m {a b : K} (ha : Price 0 a) (hb : Price 0 b) : Price 0 (a * b) := by
    simpa using ha.mul hb
  intro i
  fin_cases i <;> simp [polarJac]
  · exact vecPrice .one .zero .zero .zero
  · exact vecPrice .zero (m (m r (.cos _)) (.sin _)).neg
      (m (.cos _) (.cos _)) (m (m r (.sin _)) (.cos _)).neg
  · exact vecPrice .zero (m (m r (.cos _)) (.cos _))
      (m (.cos _) (.sin _)) (m (m r (.sin _)) (.sin _)).neg
  · exact vecPrice .zero .zero (.sin _) (m r (.cos _))

section
variable [AxK.Theory]

structure Belt (x : KV 4) : Prop where
  dom : x ∈ polarDom
  r : ExactPrice 0 (x 2)
  det : ExactPrice 0 (polarJac x).det

lemma belt (hz : z ∈ phaseBelt) (hx : x ∈ disc 0 z.1) : Belt x := by
  have close i : |x i - z.1 i| < 1 / 100000 := small (High.apply hx i)
  have h := abs_lt.mp (close 2)
  have r : ExactPrice 0 (x 2) := ⟨cheap (abs_le.mpr
    ⟨by karith [h, hz.1.1], by karith [h, hz.1.2]⟩), lo (by karith [h, hz.1.1])⟩
  have d : |x 3| < 1.56 := by karith [close 3, hz.2, abs_sub_abs_le_abs_sub (x 3) (z.1 3)]
  have c : ExactPrice 0 (cos (x 3)) := ⟨.cos _, lo (by karith [cosBound d])⟩
  refine ⟨⟨by karith [h, hz.1.1], by karith [pi, d]⟩, r, ?_⟩
  rw [det_polarJac, sq]
  simpa using ((r.mul r).mul c).neg

lemma priceMom (hz : Belt z.1) {p} : Price p (toCart z).2 ↔ Price p z.2 := by
  have j := priceJ hz.r.price
  constructor
  · intro hc
    have pc : Price p (pull z.1 (ktx 0 (toCart z).2)) := by
      simpa [pull] using j.transposeZ.mulVec (Price.ktx .zero hc)
    rw [back hz.dom] at pc
    simpa using pc.ksp
  · intro hc
    have ji : Price 0 (polarJac z.1)⁻¹ := by simpa using j.matrix_invZ hz.det.low
    simpa [toCart] using (ji.transposeZ.mulVec (Price.ktx .zero hc)).ksp

lemma band (hz : z ∈ phaseBelt) : toCart z ∈ Plate.band ↔ z ∈ Plate.band := by
  have bz := belt hz mem_disc_self
  constructor
  · rintro ⟨p, l⟩
    exact ⟨(priceMom bz).mp p, fun ⟨q, hq, h⟩ => l ⟨q, hq, (priceMom bz).mpr h⟩⟩
  · rintro ⟨p, l⟩
    exact ⟨(priceMom bz).mpr p, fun ⟨q, hq, h⟩ => l ⟨q, hq, (priceMom bz).mp h⟩⟩

lemma polarPrice (hz : z ∈ phaseBelt) (hx : x ∈ disc 0 z.1) :
    Price 0 (polar x - polar z.1) := by
  have c {y} (hy : Belt y) : Price 0 (ksp (polar y)) := by
    rw [← price_srad_iff, srad_polar hy.dom]
    exact hy.r.price
  rw [← ktx_ksp (polar x - polar z.1), ksp_sub, Pi.sub_apply, polar_zero, polar_zero]
  exact .ktx ((High.apply hx 0).price)
    ((c (belt hz hx)).sub (c (belt hz mem_disc_self)))

end

lemma cheapSub [ArcTheory]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {x y : A} {f : A → B} (h : Hol f (disc 0 x))
    (hp : ∀ t ∈ disc 0 x, Price 0 (f t - f x))
    (hy : y ∈ disc 0 x) {p} (hd : Price p (y - x)) : Price p (f y - f x) := by
  simpa using (h.sub (.const (f x))).price_sub_disc hp hy mem_disc_self hd

lemma cheapMom {z y : Pt K} (p : Price 0 z.2) (hy : y ∈ disc 0 z) : Price 0 y.2 := by
  rw [← sub_add_cancel y.2 z.2]
  exact (High.snd hy).price.add p

lemma holMom {X : Type} [Arcs X] {m : X → KMat 4 4} {f : X → KV 3} {U}
    (hm : Hol m U) (hf : Hol f U) :
    Hol (fun x => ksp ((m x)ᵀ *ᵥ ktx 0 (f x))) U :=
  fun _ hx hs => ((hm hx hs).transposeZ.mulVecZ (.ktx (.const _) (hf hx hs))).ksp

section
variable [AxK.Theory] [ArcTheory]

lemma hol (hz : z ∈ phaseBelt) : Hol toCart (disc 0 z) := by
  have m : Set.MapsTo Prod.fst (disc 0 z) (disc 0 z.1) := fun _ h => High.fst h
  exact ((hol_polar _).comp Hol.id.fst m).pair (holMom
    (((hol_polarJac _).matrix_invZ (fun _ h => (belt hz h).det)).comp Hol.id.fst m)
    Hol.id.snd)

lemma price (hz : z ∈ phaseBelt) (pm : Price 0 z.2)
    (y) (hy : y ∈ disc 0 z) (p) (hd : Price p (y - z)) :
    Price p (toCart y - toCart z) := by
  refine cheapSub (hol hz) ?_ hy hd
  have c t (ht : t ∈ disc 0 z) : Price 0 (toCart t).2 :=
    (priceMom (belt hz (High.fst ht))).mpr (cheapMom pm ht)
  exact fun t ht => ⟨polarPrice hz (High.fst ht), (c t ht).sub (c z mem_disc_self)⟩

omit [AxK.Theory] [ArcTheory] in
lemma dot (v : KV 3) (x : KV 4) : v ⬝ᵥ ksp x = ktx 0 v ⬝ᵥ x := by
  simpa using (ktx_dotProduct 0 (x 0) v (ksp x)).symm

lemma contact (hz : z ∈ phaseBelt) (v) :
    (toCart z).2 ⬝ᵥ ksp (difZ toCart z v).1 = z.2 ⬝ᵥ ksp v.1 := by
  have hc : HasDifZ (fun y : Pt K => polar y.1) z v (difZ polar z.1 v.1) :=
    HasDifZ.id.fst.comp ((hol_polar _).atZ (.disc ..))
  have e := ((((hol hz).atZ (.disc ..)).hasDifZ v).fst.uniq hc).trans (difZ_polar _ _)
  rw [e, dot, dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact congrArg (· ⬝ᵥ v.1) (back (beltDom hz))

end

/-! ## Inverse -/

section
variable [AxK.Theory] {a : K}

/-- Smaller buffered sector containing the disc around any side point. -/
structure Side (a : K) (x : KV 4) : Prop where
  radius : srad x ≤ 7
  facing : 0.0005 ≤ rot (-a) x 1

omit [AxK.Theory] in
lemma Side.target (h : Side a x) : x ∈ polarTarget a :=
  lt_of_lt_of_le (by karith) h.facing

lemma side (hz : (a, z) ∈ phaseSide) (hx : x ∈ disc 0 z.1) : Side a x := by
  obtain ⟨p, hp, hd⟩ := mem_disc.mp hx
  have r := small ((price_srad_sub hd).high hp)
  have hy := price_rot (-a) hd
  rw [← rotM_mulVec, Matrix.mulVec_sub, rotM_mulVec, rotM_mulVec] at hy
  have h : Price p (rot (-a) x 1 - rot (-a) z.1 1) := hy.apply 1
  have u : 0.001 ≤ rot (-a) z.1 1 := hz.2
  have ry : srad z.1 ≤ 6 := hz.1
  exact ⟨by karith [ry, abs_lt.mp r], by karith [u, abs_lt.mp (small (h.high hp))]⟩

lemma face (a : K) (x : KV 4) :
    rot (-a) (polar x) 1 = x 2 * cos (x 3) * cos (x 1 - a) := by
  rw [← polar_shiftZ, polar_eq, sub_eq_add_neg, mul_assoc]
  rfl

lemma Side.localEq (h : Side a x) {b} (hb : b ∈ disc 0 a) :
    polarInv b x = polarInv a x := by
  have e := polar_polarInv h.target
  let y := polarInv a x
  have ⟨dom, lt⟩ := polarInv_maps h.target
  have c : y 2 * cos (y 3) ≤ 7 :=
    (mul_le_of_le_one_right dom.1.le ((le_abs_self _).trans (K.abs_cos_le_one _))).trans h.radius
  have cn := (mul_pos dom.1 (cos_pos dom)).le
  have d : 1 / 100000 ≤ cos (y 1 - a) := by
    have m := face a y
    rw [e] at m
    by_contra! g
    karith [h.facing, m, c, mul_le_mul_of_nonneg_left g.le cn]
  have g := K.abs_cos_sub_cos_le (y 1 - a) (K.pi / 2)
  have j := K.abs_cos_sub_cos_le (y 1 - a) (-(K.pi / 2))
  have hlt : |y 1 - a| < K.pi / 2 := lt
  obtain ⟨l, u⟩ := abs_lt.mp hlt
  rw [K.cos_pi_div_two, sub_zero, abs_of_neg (sub_neg.mpr u)] at g
  rw [K.cos_neg, K.cos_pi_div_two, sub_zero, abs_of_pos (sub_pos.mpr l)] at j
  have patch : y ∈ polarPatch b :=
    ⟨dom, abs_lt.mpr ⟨by karith [d, (le_abs_self _).trans j, abs_lt.mp (small hb)],
      by karith [d, (le_abs_self _).trans g, abs_lt.mp (small hb)]⟩⟩
  simpa only [y, e] using polarInv_polar patch

lemma Side.priceR (h : Side a x) : Price 0 ((polarInv a x) 2) := by
  change Price 0 (srad x)
  refine cheap ?_
  rw [abs_of_nonneg (srad_nonneg x)]
  karith [h.radius]

lemma Side.cheapSpace (h : Side a x) :
    Price 0 ((polarInv a x) 1 - a) ∧ Price 0 ((polarInv a x) 3) := by
  have ⟨⟨_, lat⟩, lon⟩ := polarInv_maps h.target
  have c {t} (ht : |t| < K.pi / 2) : Price 0 t :=
    Price.pi_const.of_abs_le (ht.le.trans ((show K.pi / 2 ≤ K.pi by karith [pi]).trans
      (le_abs_self _)))
  exact ⟨c lon, c lat⟩

lemma invPrice (hz : (a, z) ∈ phaseSide) (hx : x ∈ disc 0 z.1) :
    Price 0 (polarInv a x - polarInv a z.1) := by
  have s := side hz hx
  have t := side hz mem_disc_self
  intro i
  fin_cases i
  · exact (High.apply hx 0).price
  · change Price 0 ((polarInv a x) 1 - (polarInv a z.1) 1)
    simpa using s.cheapSpace.1.sub t.cheapSpace.1
  · exact s.priceR.sub t.priceR
  · exact s.cheapSpace.2.sub t.cheapSpace.2

lemma center (hz : z ∈ phaseBelt) :
    (z.1 1, toCart z) ∈ phaseSide ∧ toPolar (z.1 1) (toCart z) = z ∧
    ∀ y ∈ disc 0 (toCart z), toCart (toPolar (z.1 1) y) = y := by
  have dom := beltDom hz
  have hs : (z.1 1, toCart z) ∈ phaseSide := by
    change srad (polar z.1) ≤ 6 ∧ 0.001 ≤ rot (-(z.1 1)) (polar z.1) 1
    rw [srad_polar dom, face, sub_self, K.cos_zero, mul_one]
    have c : 0.005 ≤ cos (z.1 3) := cosBound (by karith [hz.2])
    exact ⟨by karith [hz.1.2],
      by karith [hz.1.1, mul_le_mul_of_nonneg_left c dom.1.le]⟩
  exact ⟨hs, left _ _ (patchSelf dom), fun y hy => right _ _ (side hs (High.fst hy)).target⟩

variable [ArcTheory]

lemma holFixed (hz : (a, z) ∈ phaseSide) : Hol (toPolar a) (disc 0 z) := by
  have l := hol_polarInv (lo (le_trans (by karith) hz.2))
  have m : Set.MapsTo (polarInv a) (disc 0 z.1) (disc 0 (polarInv a z.1)) := by
    intro y hy
    obtain ⟨p, hp, hd⟩ := mem_disc.mp hy
    exact (cheapSub l (fun _ => invPrice hz) hy hd).high hp
  have b : Set.MapsTo Prod.fst (disc 0 z) (disc 0 z.1) := fun _ h => High.fst h
  have jm := (hol_polarJac _).comp l m
  exact (l.comp Hol.id.fst b).pair (holMom (jm.comp Hol.id.fst b) Hol.id.snd)

lemma holInv (q) (h : q ∈ phaseSide) :
    Hol (Function.uncurry toPolar) (disc 0 q) := by
  obtain ⟨a, z⟩ := q
  have b : Set.MapsTo Prod.snd (disc 0 (a, z)) (disc 0 z) := fun _ h => High.snd h
  refine ((holFixed h).comp Hol.id.snd b).congr ?_
  intro u hu
  have e := (side h (High.fst (b hu))).localEq (High.fst hu)
  change toPolar a u.2 = toPolar u.1 u.2
  simp only [toPolar, e]

lemma priceInv (hz : (a, z) ∈ phaseSide) (pm : Price 0 z.2)
    (y) (hy : y ∈ disc 0 z) (p) (hd : Price p (y - z)) :
    Price p (toPolar a y - toPolar a z) := by
  refine cheapSub (holFixed hz) ?_ hy hd
  have c t (ht : t ∈ disc 0 z) : Price 0 (toPolar a t).2 := by
    simpa [toPolar] using ((priceJ (side hz (High.fst ht)).priceR).transposeZ.mulVec
      (Price.ktx .zero (cheapMom pm ht))).ksp
  exact fun t ht => ⟨invPrice hz (High.fst ht), (c t ht).sub (c z mem_disc_self)⟩

end
end CartProof

open CartProof

public theorem cart [AxK.Theory] [ArcTheory] : CartTheory where
  laws := {
    models := models
    lifts := ⟨_, models⟩
    hol := fun _ => hol
    inv_models := modelsInv
    inv_lifts := ⟨_, modelsInv⟩
    inv_hol := holInv
    left := left
    right := right
    turns := fun _ => turns
    shifts := shifts
    zooms := zooms
    contact := fun _ => contact
    root := fun _ => root
    angular := fun _ => angular
    radial := fun _ => radial
    norm_sq := fun _ => norm_sq
    band := fun _ => CartProof.band
  }

public theorem cartMore [AxK.Theory] [ArcTheory] : CartMore where
  deck := fun _ _ => deck
  price := fun _ => price
  priceInv := fun _ _ => priceInv
  center := fun _ => center

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.cart SmoothBranching.ADS.Ext.RSky.cartMore

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
