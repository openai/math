module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PlanarDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.Two.SliceDefs

/-!
# Cut algebra and slice interface

Some identities and the main result (stated as `PlanarSpec`) for
the planar cuts near central configurations.
-/

/-!
## Planar frame and cut algebra

Linear identities for the unitary frame; some cut identities independent of
dynamics. In particular kinetic energy, angular momentum and the pairing in
the frame have their usual expressions as sums over X and Y. Rotation is
complex multiplication in both the frame and original coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple
open scoped ComplexConjugate RealInnerProductSpace

/-! ### Hermitian product and conversion -/

lemma herm_conj (x y) : conj (herm x y) = herm y x := by
  simp only [herm, map_add, map_mul, starRingEnd_self_apply]
  rw [mul_comm x.1, mul_comm x.2]

lemma herm_add (x y z) : herm x (y + z) = herm x y + herm x z := by
  simp only [herm, Prod.fst_add, Prod.snd_add, mul_add]
  exact add_add_add_comm ..

lemma herm_smul (x) (a : ℂ) (y) : herm x (a • y) = a * herm x y := by
  simp only [herm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add]
  rw [mul_left_comm _ a, mul_left_comm (conj x.2)]

lemma add_herm (x y z) : herm (x + y) z = herm x z + herm y z := by
  rw [← herm_conj, herm_add, map_add, herm_conj, herm_conj]

lemma smul_herm (a : ℂ) (x y) : herm (a • x) y = conj a * herm x y := by
  rw [← herm_conj, herm_smul, map_mul, herm_conj]

lemma re_conj_mul (x y : ℂ) : (conj x * y).re = ⟪x, y⟫ := by
  rw [mul_comm]
  rfl

lemma re_herm (x y) : (herm x y).re = ⟪x.1, y.1⟫ + ⟪x.2, y.2⟫ := by
  rw [herm, Complex.add_re, re_conj_mul, re_conj_mul]

lemma herm_self (x) : herm x x = (↑‖x.1‖ : ℂ) ^ 2 + (↑‖x.2‖ : ℂ) ^ 2 := by
  rw [herm, Complex.conj_mul', Complex.conj_mul']

lemma pairing_cartQ (x y) : pairing 2 (cartQ x) (cartQ y) = (herm x y).re := by
  rw [pairing, Symp.prodForm_apply, cartQ_apply, cartQ_apply, re_herm]
  exact congrArg₂ (· + ·) (cart.inner_map_map ..) (cart.inner_map_map ..)

lemma wedge_cart (x y) : wedge (cart x) (cart y) 0 = (conj x * y).im := by
  rw [wedge_two, cart_zero, cart_one, cart_one, cart_zero, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_eq_add_neg]

lemma J_cartQ (x y) : J (cartQ x, cartQ y) 0 = (herm x y).im := by
  rw [cartQ_apply, cartQ_apply, herm, Complex.add_im, ← wedge_cart, ← wedge_cart]
  rfl

/-! ### Unitary frame -/

namespace PFrame

variable (o : PFrame)

lemma full_eq : o.full = cartQ o.e := by
  rw [full, push_apply, one_smul, zero_smul, add_zero]

lemma adjoint_push (z) (q : Q 2) :
    herm (cartQ.symm (o.push z)) (cartQ.symm q) = herm z (o.pull q) := by
  rw [push_apply, cartQ.symm_apply_apply, add_herm, smul_herm, smul_herm, pull_apply]
  rfl

namespace Unitary

variable {o} (h : o.Unitary)
include h

lemma fe : herm o.f o.e = 0 := by
  rw [← herm_conj, h.ef, map_zero]

lemma pull_push (z) : o.pull (o.push z) = z := by
  rw [pull_apply, push_apply, cartQ.symm_apply_apply]
  simp only [herm_add, herm_smul, h.ee, h.ef, h.fe, h.ff, mul_one, mul_zero, add_zero,
    zero_add, Prod.mk.eta]

lemma push_injective : Function.Injective o.push := Function.LeftInverse.injective h.pull_push

lemma push_surjective : Function.Surjective o.push :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := o.push.toLinearMap)
    cartQ.toLinearEquiv.finrank_eq).mp h.push_injective

lemma push_pull (q) : o.push (o.pull q) = q := by
  obtain ⟨z, rfl⟩ := h.push_surjective q
  rw [pull_push h]

lemma pull_injective : Function.Injective o.pull := Function.LeftInverse.injective h.push_pull

lemma herm_push (x y) :
    herm (cartQ.symm (o.push x)) (cartQ.symm (o.push y)) = herm x y := by
  rw [adjoint_push, h.pull_push]

lemma pairing_push (x y) :
    pairing 2 (o.push x) (o.push y) = ⟪x.1, y.1⟫ + ⟪x.2, y.2⟫ := by
  rw [← re_herm, ← h.herm_push, ← pairing_cartQ, cartQ.apply_symm_apply,
    cartQ.apply_symm_apply]

lemma J_push (x y) : J (o.push x, o.push y) 0 = (herm x y).im := by
  rw [← h.herm_push, ← J_cartQ, cartQ.apply_symm_apply, cartQ.apply_symm_apply]

lemma K_push (v) : K (o.push v) = (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / 2 := by
  rw [K]
  simp only [← real_inner_self_eq_norm_sq, ← h.pairing_push v v]
  rfl

end Unitary

end PFrame

/-! ### Plane transformations -/

lemma perp_cart (x) : perp (cart x) = cart (Complex.I * x) := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [perp_zero, cart_one, cart_zero, Complex.I_mul_re]
  · rw [perp_one, cart_zero, cart_one, Complex.I_mul_im]

/-- Multiplication by a complex scalar. -/
@[no_expose] def cmul (a : ℂ) : V 2 →L[ℝ] V 2 :=
  cart.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ a).comp cart.symm.toLinearIsometry.toContinuousLinearMap)

lemma cmul_cart (a x) : cmul a (cart x) = cart (a * x) := by
  change cart (a * (cart.symm (cart x))) = _
  rw [cart.symm_apply_apply]

lemma cmul_I : cmul Complex.I = perp := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := cart.surjective v
  rw [cmul_cart, perp_cart]

lemma norm_cmul (a v) : ‖cmul a v‖ = ‖a‖ * ‖v‖ := by
  obtain ⟨x, rfl⟩ := cart.surjective v
  rw [cmul_cart, cart.norm_map, cart.norm_map, norm_mul]

lemma cmul_cartQ (a z) : mapQ (cmul a) (cartQ z) = cartQ (a • z) := by
  rw [cartQ_apply, cartQ_apply]
  exact Prod.ext (cmul_cart ..) (cmul_cart ..)

lemma PFrame.cmul_push (o : PFrame) (a z) : mapQ (cmul a) (o.push z) = o.push (a • z) := by
  rw [o.push_apply, o.push_apply, cmul_cartQ, smul_add, smul_smul, smul_smul]
  rfl

lemma PFrame.pull_cmul (o : PFrame) (a q) : o.pull (mapQ (cmul a) q) = a • o.pull q := by
  obtain ⟨z, rfl⟩ := cartQ.surjective q
  rw [cmul_cartQ, o.pull_apply, o.pull_apply, cartQ.symm_apply_apply, cartQ.symm_apply_apply,
    herm_smul, herm_smul]; rfl

private lemma north2 : north 2 = EuclideanSpace.single 0 1 := by
  rw [north, axis, axis, dite_eq_left (show 0 < 2 by decide), dite_eq_left (show 1 < 2 by decide)]
  exact wedge_single 0

lemma azimuth_cart (θ : ℝ) (x) :
    azimuth 2 θ (cart x) = cart (Complex.exp (θ * Complex.I) * x) := by
  rw [Complex.exp_ofReal_mul_I, add_mul, mul_assoc, ← Complex.real_smul, ← Complex.real_smul,
    map_add, map_smul, map_smul, ← perp_cart]
  rw [azimuth, north2]
  change cart x + Real.sin θ • perp (cart x)
    + (1 - Real.cos θ) • perp (perp (cart x)) = _
  rw [perp_perp, smul_neg, sub_smul, one_smul, neg_sub, add_right_comm, add_sub_cancel]

lemma azimuth_eq_cmul (θ : ℝ) : azimuth 2 θ = cmul (Complex.exp (θ * Complex.I)) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := cart.surjective v
  rw [azimuth_cart, cmul_cart]

lemma PFrame.azimuth_push (o : PFrame) (θ : ℝ) (z) :
    mapQ (azimuth 2 θ) (o.push z) = o.push (Complex.exp (θ * Complex.I) • z) := by
  rw [azimuth_eq_cmul, o.cmul_push]

lemma PFrame.pull_azimuth (o : PFrame) (θ : ℝ) (q) :
    o.pull (mapQ (azimuth 2 θ) q) = Complex.exp (θ * Complex.I) • o.pull q := by
  rw [azimuth_eq_cmul, o.pull_cmul]

lemma PFrame.IsReal.map_star {o : PFrame} (h : o.IsReal)
    (A : V 2 →L[ℝ] V 2) (hA : ∀ x, A (cart x) = cart (conj x)) (z) :
    mapQ A (o.push z) = o.push (star z) := by
  have e (v) : mapQ A (cartQ v) = cartQ (star v) := by
    rw [cartQ_apply, cartQ_apply]
    exact Prod.ext (hA _) (hA _)
  rw [o.push_apply, e, star_add, star_smul, star_smul, h.1, h.2, o.push_apply]
  rfl

/-! ### Cut operations -/

namespace W

@[simp] lemma w_zero : w 0 = 0 := rfl
@[simp] lemma p_zero : p 0 = 0 := rfl
@[simp] lemma pack_zero : pack 0 0 = 0 := rfl

@[simp] lemma w_rev (z : W) : z.rev.w = z.w := rfl
@[simp] lemma p_rev (z : W) : z.rev.p = -z.p := rfl

@[simp] lemma w_mirror (z : W) : z.mirror.w = conj z.w := rfl
@[simp] lemma p_mirror (z : W) : z.mirror.p = conj z.p := rfl

@[simp] lemma rev_rev (z : W) : z.rev.rev = z :=
  ext rfl (neg_neg z.p)

@[simp] lemma mirror_mirror (z : W) : z.mirror.mirror = z :=
  Prod.ext (neg_neg _) rfl

lemma mirror_eq_self (z : W) : z.mirror = z ↔ z.1 = 0 := by
  rw [mirror, Prod.ext_iff]
  exact (and_iff_left rfl).trans neg_eq_self

open ContinuousLinearMap

def mirrorL : W →L[ℝ] W :=
  (-fst ..).prod (snd ..)

def revL : W →L[ℝ] W :=
  let r : Pair →L[ℝ] Pair := (fst ..).prod (-snd ..)
  prodMap r r

@[simp] lemma mirrorL_apply (z : W) : mirrorL z = z.mirror := rfl
@[simp] lemma revL_apply (z : W) : revL z = z.rev := rfl
@[simp] lemma mirror_zero : mirror 0 = 0 := Prod.ext neg_zero rfl
@[simp] lemma rev_zero : rev 0 = 0 :=
  Prod.ext (Prod.ext rfl neg_zero) (Prod.ext rfl neg_zero)

lemma portForm_apply (x y : W) :
    portForm 2 x y = ⟪x.w, y.p⟫ - ⟪y.w, x.p⟫ := by
  rw [portForm, centerForm_two, Symp.prodForm_apply, Symp.canon_apply, Symp.canon_apply,
    ← re_conj_mul, ← re_conj_mul]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, w, p,
    Real.inner_apply]
  ring

end W

namespace PFrame

variable (o : PFrame)

lemma spin_zero (J) : spin J 0 = J := by
  rw [spin, W.p_zero, mul_zero, Complex.zero_im, sub_zero]

lemma rad_zero (H J) : o.rad H J 0 = 2 * (o.U + H) - J ^ 2 := by
  rw [rad, W.w_zero, W.p_zero, norm_zero, sq, zero_mul, sub_zero, spin_zero, U, full]

lemma vel_zero (s H J) :
    o.vel s H J 0 = ⟨s.time √(2 * (o.U + H) - J ^ 2), J⟩ := by
  rw [vel, rad_zero, spin_zero]

lemma cut_zero (s ρ h j) :
    o.cut s ρ h j 0 = (ρ ^ 2 • o.full,
      ρ⁻¹ • o.push (o.vel s (h * ρ ^ 2) (j / ρ) 0, 0)) := rfl

lemma Central.on_zero {o : PFrame} (hc : o.Central) (ρ h j) :
    o.On ρ h j 0 ↔ 0 < ρ ∧ 0 < 2 * (o.U + h * ρ ^ 2) - (j / ρ) ^ 2 := by
  rw [← rad_zero]
  exact ⟨fun hz => ⟨hz.pos, hz.rad⟩, fun hz => ⟨hz.1, hc.dom, hz.2⟩⟩

lemma Unitary.pull_cut_fst {o : PFrame} (hu : o.Unitary) (s ρ h j z) :
    o.pull (o.cut s ρ h j z).1 = ρ ^ 2 • (1, z.w) := by
  rw [cut, map_smul, hu.pull_push]

lemma Unitary.pull_cut_snd {o : PFrame} (hu : o.Unitary) (s ρ h j z) :
    o.pull (o.cut s ρ h j z).2 = ρ⁻¹ • (o.vel s (h * ρ ^ 2) (j / ρ) z, z.p) := by
  rw [cut, map_smul, hu.pull_push]

lemma spin_rev (J) (z : W) : spin (-J) z.rev = -spin J z := by
  rw [spin, W.w_rev, W.p_rev, mul_neg, Complex.neg_im, spin, neg_sub_neg, neg_sub]

lemma rad_rev (H J) (z : W) : o.rad H (-J) z.rev = o.rad H J z := by
  rw [rad, W.w_rev, W.p_rev, norm_neg, spin_rev, neg_sq, rad]

lemma vel_rev (s H J) (z : W) : o.vel s.flip H (-J) z.rev = -o.vel s H J z := by
  have t (x) : s.flip.time x = -s.time x := by cases s; rfl; exact (neg_neg x).symm
  rw [vel, rad_rev, t, spin_rev]
  rfl

lemma cut_rev (s ρ h j) (z : W) :
    o.cut s.flip ρ h (-j) z.rev = rev 2 (o.cut s ρ h j z) := by
  rw [cut, W.w_rev, W.p_rev, neg_div, vel_rev, ← Prod.neg_mk, map_neg, smul_neg]
  rfl

variable {ρ h j : ℝ} {z : W}

lemma On.rev {o : PFrame} (hz : o.On ρ h j z) : o.On ρ h (-j) z.rev := by
  refine ⟨hz.pos, hz.dom, ?_⟩
  rw [neg_div, rad_rev]
  exact hz.rad

private lemma scale_h {c : ℝ} (hc : 0 < c) :
    (h / c ^ 2) * (c * ρ) ^ 2 = h * ρ ^ 2 := by
  rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')]

lemma On.scale {o : PFrame} (hz : o.On ρ h j z) {c : ℝ} (hc : 0 < c) :
    o.On (c * ρ) (h / c ^ 2) (c * j) z := by
  refine ⟨mul_pos hc hz.pos, hz.dom, ?_⟩
  rw [scale_h hc, mul_div_mul_left _ _ hc.ne']
  exact hz.rad

lemma on_unit (hρ : 0 < ρ) :
    o.On ρ h j z ↔ o.On 1 (h * ρ ^ 2) (j / ρ) z := by
  constructor
  · intro hz
    refine ⟨zero_lt_one, hz.dom, ?_⟩
    rw [one_pow, mul_one, div_one]
    exact hz.rad
  · intro hz
    exact ⟨hρ, hz.dom, by simpa only [one_pow, mul_one, div_one] using hz.rad⟩

lemma cut_scale (s ρ h j z) {c : ℝ} (hc : 0 < c) :
    o.cut s (c * ρ) (h / c ^ 2) (c * j) z =
      scale (c ^ 2) c⁻¹ (o.cut s ρ h j z) := by
  rw [cut, scale_h hc, mul_div_mul_left _ _ hc.ne', mul_pow, mul_inv, mul_smul, mul_smul]
  rfl

lemma cut_one (s H J z) :
    o.cut s 1 H J z = (o.push (1, z.w), o.push (o.vel s H J z, z.p)) := by
  rw [cut, one_pow, mul_one, div_one, inv_one, one_smul, one_smul]

lemma cut_unit (s ρ h j z) :
    o.cut s ρ h j z = scale (ρ ^ 2) ρ⁻¹ (o.cut s 1 (h * ρ ^ 2) (j / ρ) z) := by
  rw [cut_one]
  rfl

end PFrame
end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple Symp Filter
open scoped Topology ContDiff

namespace PFrame

/-- Cut as reduced slice parametrization. -/
def slice (o : PFrame) (s : Side) (ρ h : ℝ) (u : ℝ × W) : RPt 2 :=
  (sys o.m 2).ofOrd (o.cut s ρ h u.1 u.2)

/-- Slice form at cutting radius ρ. -/
def sliceForm (ρ : ℝ) : Bil W := ρ • portForm 2

/-- Properties in a frame (we only need central frames). -/
structure Good (o : PFrame) : Prop where
  central : o.Central
  U_pos : 0 < o.U
  open_on : IsOpen {x : ℝ × ℝ × ℝ × W | o.On x.1 x.2.1 x.2.2.1 x.2.2.2}
  analytic_cut (s) {ρ h j z} : o.On ρ h j z →
    AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ × W => o.cut s x.1 x.2.1 x.2.2.1 x.2.2.2) (ρ, h, j, z)
  cut_dom (s) {ρ h j z} : o.On ρ h j z → o.cut s ρ h j z ∈ Split.A.dom o.m
  cut_H (s) {ρ h j z} : o.On ρ h j z → Split.A.H o.m (o.cut s ρ h j z) = h
  cut_J (s) {ρ h j z} : o.On ρ h j z → J (o.cut s ρ h j z) 0 = j

  /-- Recognition of a point as cut, using position and the normal component of
  velocity, energy, angular momentum and radial sign. -/
  hit {s : Side} {ρ h j} {z : W} {x : Pt 2} : 0 < ρ →
    x ∈ Split.A.dom o.m → Split.A.H o.m x = h → J x 0 = j →
    o.pull x.1 = ρ ^ 2 • (1, z.w) → (o.pull x.2).2 = ρ⁻¹ • z.p →
    0 < s.time (o.pull x.2).1.re →
    o.On ρ h j z ∧ o.cut s ρ h j z = x

  sliceAt (s) {ρ h j z} : o.On ρ h j z →
    SliceAt ω o.m h (sliceForm ρ) (o.slice s ρ h) (j, z)
  analytic_slice (s) {ρ h j z} : o.On ρ h j z →
    AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ × W => o.slice s x.1 x.2.1 x.2.2) (ρ, h, j, z)
  ordinary (s) {ρ h j z} : o.On ρ h j z → (o.slice s ρ h (j, z)).Ordinary
  read (s) {ρ h j z} : o.On ρ h j z →
    (o.slice s ρ h (j, z)).read none = o.cut s ρ h j z

  /- Reversal; reflection through the real axis for real frames. -/
  slice_rev (s : Side) {ρ h j z} : o.On ρ h j z →
    o.slice s.flip ρ h (-j, z.rev) = revR 2 (o.slice s ρ h (j, z))
  on_mirror {ρ h j z} : o.IsReal → o.On ρ h j z → o.On ρ h (-j) z.mirror
  slice_mirror (s) {ρ h j z} : o.IsReal → o.On ρ h j z →
    o.slice s ρ h (-j, z.mirror) = mapR (flipAxis 2 1) (o.slice s ρ h (j, z))

variable {o : PFrame}

lemma Good.b_pos (ho : o.Good) : 0 < o.b :=
  Real.sqrt_pos_of_pos (mul_pos zero_lt_two ho.U_pos)

lemma Good.b_sq (ho : o.Good) : o.b ^ 2 = 2 * o.U :=
  Real.sq_sqrt (mul_pos zero_lt_two ho.U_pos).le

lemma Good.on_zero (ho : o.Good) {ρ : ℝ} (hρ : 0 < ρ) : o.On ρ 0 0 0 := by
  refine (ho.central.on_zero ..).mpr ⟨hρ, ?_⟩
  rw [zero_mul, add_zero, zero_div, sq, zero_mul, sub_zero]
  exact mul_pos zero_lt_two ho.U_pos

lemma Good.eventually_on (ho : o.Good) {ρ h j z} (hz : o.On ρ h j z) :
    ∀ᶠ x : ℝ × ℝ × ℝ × W in 𝓝 (ρ, h, j, z), o.On x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ho.open_on.mem_nhds hz

end PFrame

/-- Planar-cut theorem, for every central frame. -/
def PlanarSpec : Prop := ∀ {o : PFrame}, o.Central → o.Good

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
