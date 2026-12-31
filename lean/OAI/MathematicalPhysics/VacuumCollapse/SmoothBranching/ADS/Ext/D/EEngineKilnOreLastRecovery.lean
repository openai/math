module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Meter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardWing

/-!
# The G transaction: algebra and estimates

F.D10 and ADS D. Bridging the last mile of the oscillator argument:
from complementary equations on pitch-scaled windows, compare
the actual density to a pre-density whose polarization pair is
already accessible by cell calculations. Main results
`Last.recover` (complementary estimate from symbol error,
using an ordinary frame), `VenuePoint.paid` and `Coin.Ready.bill`
(payment transfer from pen to cartesian on precise Price budgets).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Change of frame and constant scale in the principal symbol

To evaluate the complementary equations (at transition pitch)
in ordinary, unboosted coordinates.
-/

section
namespace G.Lyre.Dilation

open SW EE
open scoped Matrix

variable {R : Type} [Field R] {J L : SW.Mat R}

private lemma left (e : J * L = 1) (a) : J * (L * a) = a := by
  rw [← mul_assoc, e, one_mul]

private lemma right (e : J * L = 1) : Lᵀ * Jᵀ = 1 := by
  rw [← Matrix.transpose_mul, e, Matrix.transpose_one]

theorem pair_change (e : J * L = 1) (f y) :
    pair (L * f * Lᵀ) (Jᵀ * y * J) = pair f y := by
  rw [pair_shift]
  simp only [mul_assoc, left (right e), e, mul_one]

private lemma act (e : J * L = 1) (u p) :
    (L * u * Lᵀ) *ᵥ (Jᵀ *ᵥ p) = L *ᵥ (u *ᵥ p) := by
  rw [Matrix.mulVec_mulVec, mul_assoc, right e, mul_one, Matrix.mulVec_mulVec]

variable {s t : R}

theorem bil_change (e : J * L = 1) (u p q) :
    (Jᵀ *ᵥ p) ⬝ᵥ ((L * u * Lᵀ) *ᵥ (Jᵀ *ᵥ q)) = p ⬝ᵥ (u *ᵥ q) := by
  rw [act e, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.transpose_transpose,
    e, Matrix.vecMul_one]

theorem inv_pull (h : s * t = 1) (J g : SW.Mat R) :
    (s • (Jᵀ * g * J))⁻¹ = t • (J⁻¹ * g⁻¹ * J⁻¹ᵀ) := by
  have : (s • (1 : SW.Mat R))⁻¹ = t • (1 : SW.Mat R) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_assoc, one_mul, smul_smul, h, one_smul])
  rw [← smul_one_mul, Matrix.mul_inv_rev, this, mul_smul_comm, mul_one, Matrix.mul_inv_rev,
    Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, mul_assoc]

private lemma sym_change (J : SW.Mat R) (p q) :
    sym (Jᵀ *ᵥ p) (Jᵀ *ᵥ q) = Jᵀ * sym p q * J := by
  simp only [sym_eq, mul_add, add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.mulVec_transpose]

variable [Algebra ℚ R]

private lemma gauge (e : J * L = 1) (h : s * t = 1) (u p y) :
    gaugeSymbol (t • (L * u * Lᵀ)) (Jᵀ *ᵥ p) (s • (Jᵀ * y * J)) =
    Jᵀ *ᵥ gaugeSymbol u p y := by
  unfold gaugeSymbol
  rw [pair_smul, smul_pair, pair_change e, ← mul_assoc s, h, one_mul, Matrix.smul_mulVec s,
    Matrix.smul_mulVec t, Matrix.mulVec_smul, smul_smul, h, one_smul, act e]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_assoc, left e]

private lemma ricci (e : J * L = 1) (h : s * t = 1) (u p y) :
    ricciSymbol (t • (L * u * Lᵀ)) (Jᵀ *ᵥ p) (s • (Jᵀ * y * J)) =
    Jᵀ * ricciSymbol u p y * J := by
  unfold ricciSymbol
  rw [gauge e h, sym_change, Matrix.smul_mulVec, dotProduct_smul, bil_change e,
    smul_eq_mul, smul_comm, smul_smul, ← mul_assoc, h, one_mul, mul_sub, mul_smul_comm,
    sub_mul, smul_mul_assoc]

private lemma reverse (e : J * L = 1) (h : s * t = 1) (g u y) :
    rev (s • (Jᵀ * g * J)) (t • (L * u * Lᵀ)) (Jᵀ * y * J) =
      Jᵀ * rev g u y * J := by
  unfold rev
  rw [smul_pair, pair_change e, smul_comm, smul_smul, mul_left_comm s,
    ← mul_assoc s, h, one_mul, mul_sub, mul_smul_comm, sub_mul, smul_mul_assoc]

/-- Principal symbol in a new frame (without volume factor). -/
theorem symbol_pull (e : J * L = 1) (h : s * t = 1) (g u p y) :
    symbol (s • (Jᵀ * g * J)) (t • (L * u * Lᵀ)) (Jᵀ *ᵥ p) (s • (Jᵀ * y * J)) =
      t ^ 2 • (L * symbol g u p y * Lᵀ) := by
  unfold symbol
  rw [ricci e h, reverse e h]
  simp only [raise, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two, mul_assoc,
    left (right e), left e]

omit [Algebra ℚ R] in
theorem pair_rank_one (q : SW.Mat R) (x y) :
    pair q (Matrix.vecMulVec x y) = x ⬝ᵥ (q *ᵥ y) := by
  simp only [pair, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum,
    mul_left_comm]

/-- Polarization tests when only the ordinary orthogonality
and null relations are known. -/
theorem pair_symbol {g u : SW.Mat R} (e : g * u = 1) (hu : u.IsSymm)
    {p} (nu : p ⬝ᵥ (u *ᵥ p) = 0) {c : Fin 2 → Vec R}
    (orth : ∀ i, c i ⬝ᵥ (u *ᵥ p) = 0)
    (screen : ∀ i j, c i ⬝ᵥ (u *ᵥ c j) = if i = j then 1 else 0)
    (y) (i) :
    pair (pols c i) (symbol g u p y) = 0 := by
  rw [pair_symm]
  have h (i) : p ⬝ᵥ (u *ᵥ c i) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu.eq, dotProduct_comm]
    exact orth _
  let t := half * pair u (ricciSymbol u p y)
  have bil (i j) :
      c i ⬝ᵥ (symbol g u p y *ᵥ c j) = if i = j then -t else 0 := by
    change c i ⬝ᵥ ((u * (ricciSymbol u p y - t • g) * u) *ᵥ _) = _
    rw [ricciSymbol, nu, zero_smul, zero_sub, sym_eq]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
      h, MulOpposite.op_zero, zero_smul, add_zero, Matrix.smul_mulVec, Matrix.mulVec_mulVec _ g,
      e, Matrix.one_mulVec]
    rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_sub, dotProduct_neg, dotProduct_smul, dotProduct_smul, orth, screen]
    split <;> simp
  unfold pols
  split
  · rw [(lin_pair (symbol g u p y)).map_sub, pair_rank_one, pair_rank_one, bil, bil]
    simp
  · rw [sym_eq, (lin_pair _).map_add, pair_rank_one, pair_rank_one, bil, bil]
    simp

end G.Lyre.Dilation
end

/-!
## Ordinary estimates from boosted equations

Invert the physical principal symbol on the complementary slice.
Use the equations **weakly** — against Off tests — and this makes
them survive even a bad change of coordinates without loss.
Apply unboosting only once in ordinary coordinates.
-/

section
namespace G.Lyre.Unboost

open ZoomCalc SW Lyre.Dilation Axis
open EE hiding pair_smul
open scoped Matrix

variable [Zoom]

namespace Mark
variable {b : Unboost} {w : Window} {z : K4} {g : KM}
    (p : b.Mark w z g)
include p

/-- Identity recovering a slice response `y` from a source `f`
which vanishes on the complementary tests.
Pass in an arbitrary scalar `r` (for scaling the source). -/
theorem recover [SW.Theory] {k : Vec KC} (ax : b.Jᵀ *ᵥ k = e)
    {y f} (slice : Slice (w.v z) (w.Y y z)) (label : w.label y z = 0)
    (princ : w.principal f z = 0) (r : KC) :
    let X := w.chart z
    b.inverse (b.Y g) (b.unit ^ 4 •
      (b.J⁻¹ * (symbol g g⁻¹ k (y X) - r • f X) * b.J⁻¹ᵀ)) = b.Y (y X) := by
  intro X
  refine solve p.model p.physical (p.off slice label) ?_
  intro t ht
  have h : pair t (b.J⁻¹ * f X * b.J⁻¹ᵀ) = 0 := by
    have h := p.tested_off princ ht
    rw [F, pair_smul] at h
    exact (mul_eq_zero.mp h).resolve_left p.J
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, pair_smul, (lin_pair t).map_sub,
    pair_smul, h, mul_zero, sub_zero, ← pair_smul]
  have hi := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.J)
  have hs : b.unit⁻¹ ^ 2 * b.unit ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ p.unit, one_pow]
  unfold Y
  rw [← ax, inv_pull hs, symbol_pull hi hs, ← pow_mul]

end Mark

lemma price_pair {a b : ℝ} {x y : KM} (hx : Price a x) (hy : Price b y) :
    Price (a+b) (pair x y) :=
  Price.sum fun _ _ => Price.sum fun _ _ => (hx _ _).mul (hy _ _)

theorem price_complement {a b : ℝ} (ha : a ≤ 0) {g : KM} (hg : Price a g)
    {p v} (hp : Price a p) (hv : Price a v) {f} (hf : Price b f) :
    Price (21 * a + b) (complement g p v f) :=
  Solo.Meter.price.complement (g := fun _ => g) (k := fun _ => p)
    (v := fun _ => v) (y := fun _ => f)
    ha (fun _ => hg) (fun _ => hp) (fun _ => hv) (fun _ => hf) ()

namespace Face

variable {b : Unboost} {w : Window} {z : K4} {g : KM} {k : K4} {A N r : ℝ}
    (p : b.Face w z g k A N)

include p

theorem model_u : Price (-w.fee) b.u := by
  rw [← p.u]
  exact p.good.light_u z p.here

theorem model_h (j) : Price (-w.fee) (b.h j) := by
  let d := Matrix.diagonal fun i : Fin 4 => if i = 3 then (0 : KC) else 1
  have pd : Price 0 d := by
    unfold d
    refine price_matrix_iff.mpr fun i j => ?_
    rw [Matrix.diagonal_apply]
    split_ifs <;> zprice []
  have e (i) : d *ᵥ Rosen.co b.Γ b.P b.vel i = b.c i := by
    funext k
    rw [Matrix.mulVec_diagonal]
    fin_cases k <;> simp [c, Rosen.co, Rosen.vec]
  have : d * w.h z j * dᵀ = b.h j := by
    rw [p.toMark.h, shift_pols]
    simp only [e, Unboost.h]
  rw [← this]
  zprice [pd, (p.good.light_h p.sec z p.here).apply j]

theorem adjoint {f} (hf : Price r f) : Price (r - 4 * w.fee) (b.adjoint f) := by
  refine (hf.mono (by linarith only [p.good.fee])).sub (Price.sum fun j _ => ?_)
  unfold raise
  zprice [Solo.Meter.price_half, price_pair (p.model_h j) hf, p.model_h j, p.model_u]

theorem project {y} (hy : Price r y) : Price (r - 4 * w.fee) (b.project y) := by
  refine (hy.mono (by linarith only [p.good.fee])).sub (Price.sum fun j _ => ?_)
  unfold readTT raise
  zprice [Solo.Meter.price_half, price_pair ((p.model_u.matMul (p.model_h j)).matMul p.model_u) hy,
    p.model_h j]

theorem inverse {f} (hf : Price r f) :
    Price (r - 29 * w.fee) (b.inverse (b.Y g) f) := by
  have v : Price (-w.fee) (e : Vec KC) := by
    refine Price.mono ?_ (neg_nonpos.mpr p.good.fee.le)
    unfold e Rosen.gauge Rosen.vec
    zprice []
  exact (p.project (price_complement (neg_nonpos.mpr p.good.fee.le) p.bg v v
    (p.adjoint hf))).mono (le_of_eq (by ring))

/-- Estimate in cartesian coordinates, given window data and the
cost of the error in the symbol approximation. -/
theorem recover_price [SW.Theory] {u : Vec KC} (ax : b.Jᵀ *ᵥ u = e)
    {y f} (slice : Slice (w.v z) (w.Y y z)) (label : w.label y z = 0)
    (princ : w.principal f z = 0) {s : KC}
    (price : Price r (symbol g g⁻¹ u (y (w.chart z)) - s • f (w.chart z))) :
    Price (r - 39 * w.fee) (y (w.chart z)) := by
  have py : Price (r - 35 * w.fee) (b.Y (y (w.chart z))) := by
    rw [← p.recover ax slice label princ s]
    exact (p.inverse (r := r - 6 * w.fee)
      (by zprice [price, p.jac_inv, p.u_price])).mono (le_of_eq (by ring))
  have hi := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.J)
  have e (t) : b.unit ^ 2 • (b.J⁻¹ᵀ * b.Y t * b.J⁻¹) = t := by
    rw [Y, mul_smul_comm, smul_mul_assoc, smul_smul, ← mul_pow, mul_inv_cancel₀ p.unit]
    simp [mul_assoc, hi]
    rw [← mul_assoc, ← Matrix.transpose_mul, hi, Matrix.transpose_one, one_mul]
  rw [← e (y _)]
  zprice [p.u_price, py, p.jac_inv]

end Face

end G.Lyre.Unboost
end

/-!
## Unboosted density approximation

We work directly in physical coordinates; no transformation
estimates on the higher jets are needed. All differentiations are
also in these coordinates. We need the density to **high**
relative accuracy, and indeed the widths of the **fully**
demodulated wave allow a very accurate calculation.
-/

section
namespace E.Engine.Kiln.Ore.Last

open EE ZoomCalc
open scoped Matrix

variable [Zoom]

variable {d q C : ℝ} {x : K4} {r : KC} {u : Fin 4 → KC} {φ : K4 → K}

abbrev scope (d : ℝ) := 1e7 * d
local notation "∂" => Cal.D

def strip (φ : K4 → K) (y : K4 → KC) : K4 → KC :=
  fun t => KC.phase (-φ t) * y t

/-- Rapid oscillation with inverse frequency `r` and central
normalized momentum `u` (approximately). -/
structure Carrier (d C : ℝ) (x : K4) (r : KC) (u : Fin 4 → KC) (φ : K4 → K) : Prop where
  pos : 0 < d
  fast : 1e10 * d ≤ C
  rate : ExactPrice C r
  hol : Hol φ (disc (scope d) x)
  local_price (i) {t} : t ∈ disc (scope d) x → Price (-d) (r * KC.ofK (∂ i φ t))
  gap (i) : Price (1e8 * d) (r * KC.ofK (∂ i φ x) - u i)

/-- Oscillatory entry with broad envelope. -/
structure Broad (d : ℝ) (x : K4) (φ : K4 → K) (q : ℝ) (y : K4 → KC) : Prop where
  price : Raw.PriceOn (disc (scope d) x) q y
  wide : Hol (strip φ y) (disc (scope d) x)

private theorem basis (i) : Price 0 (Pi.single i (1 : K) : K4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

namespace Carrier

variable (h : Carrier d C x r u φ)
include h

theorem momentum : Price (-d) u := by
  intro i
  rw [← sub_sub_self (r * KC.ofK (∂ i φ x)) (u i)]
  exact (h.local_price i mem_disc_self).sub ((h.gap i).mono (by linarith only [h.pos]))

variable [ArcTheory] [ElemTheory]
variable {y : K4 → KC} (g : Broad d x φ q y)
include g

private theorem differentiate {t} (ht : t ∈ disc (scope d) x) (i) :
    ∂ i y t = KC.I * KC.ofK (∂ i φ t) * y t + KC.phase (φ t) * ∂ i (strip φ y) t := by
  have e : (fun z => KC.phase (φ z) * strip φ y z) = y := by
    funext z
    rw [strip, ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]
  have hf := ((h.hol.atZ ⟨_, disc_subset ht⟩).hasDifZ (Pi.single i 1)).phase.mul
    ((g.wide.atZ ⟨_, disc_subset ht⟩).hasDifZ _)
  rw [e] at hf
  rw [mul_assoc (KC.phase _), mul_comm (KC.phase _) (KC.I * _), mul_assoc _ (KC.phase _),
    show KC.phase (φ t) * strip φ y t = y t from congrFun e t] at hf
  exact hf.difZ

local notation "Δ" => disc (scope d) x

omit h [ElemTheory] in
private theorem strip_price {t} (ht : t ∈ Δ) (i) :
    Price (q - scope d) (KC.phase (φ t) * ∂ i (strip φ y) t) := by
  rw [← zero_add (q - scope d)]
  refine (Price.phase _).mul ?_
  rw [← add_zero q]
  exact g.wide.price_difZ_disc (fun t ht =>
    ((Price.phase _).mul (g.price t ht)).mono (zero_add _).ge) ht (basis i)

theorem derivative (i) : Broad d x φ (q - C - d) (∂ i y) where
  price t ht := by
    rw [h.differentiate g ht]
    have m : Price (-C + -d) (KC.ofK (∂ i φ t)) := by
      rw [← inv_mul_cancel_left₀ h.rate.low.ne_zero (KC.ofK _)]
      exact h.rate.low.inv.mul (h.local_price i ht)
    zprice [Price.I, m, g.price t ht, strip_price g ht i, h.pos, h.fast]
  wide := by
    have p : Hol (fun t => KC.ofK (∂ i φ t)) Δ :=
      fun _ z m => (h.hol.hol_difZ_const (.disc ..) _ z m).ofK
    refine ((((Hol.const KC.I).mul p).mul g.wide).add
      (show Hol (∂ i (strip φ y)) Δ from g.wide.hol_difZ_const (.disc ..) _)).congr ?_
    intro t ht
    symm
    rw [strip, h.differentiate g ht, mul_add, ← mul_assoc _ (KC.phase _),
      ← KC.phase_add, neg_add_cancel, KC.phase_zero, one_mul,
      mul_left_comm]
    rfl

theorem approximation (i) :
    Price (q + 1e8 * d) (r * ∂ i y x - KC.I * u i * y x) := by
  rw [h.differentiate g mem_disc_self]
  have e (z t : KC) :
      r * (KC.I * z * y x + t) - KC.I * u i * y x =
      KC.I * (r * z - u i) * y x + r * t := by ring
  rw [e]
  zprice [Price.I, h.rate.price, h.gap i, strip_price g mem_disc_self i,
    g.price _ mem_disc_self, h.fast, h.pos]

theorem jet (i j) :
    Price (q + 1e7 * d) (r ^ 2 * ∂ i (∂ j y) x - -(u i * u j) * y x) := by
  have e : -(u i * u j) = KC.I * u i * (KC.I * u j) := by
    rw [mul_mul_mul_comm, KC.I_mul_I, neg_one_mul]
  rw [e, pow_two, mul_assoc, mul_assoc (KC.I * u i)]
  apply Price.sub_trans (b := r * (KC.I * u i * ∂ j y x))
  · rw [← mul_sub]
    zprice [h.rate.price, h.approximation (h.derivative g j) i, h.pos]
  · rw [mul_left_comm, ← mul_sub]
    zprice [Price.I, h.momentum i, h.approximation g j, h.pos]

end Carrier

/-- Background at a reception point. -/
structure Quiet (d : ℝ) (x : K4) (Λ : KC) (g : MF) : Prop where
  field : FairZ (10 * d) x g
  inv : Price (-d) (g x)⁻¹
  lambda : Price (-d) Λ
  symm : (g x).IsSymm
  pos : 0 < (-(g x).det).re

namespace Quiet

variable {Λ : KC} {g : MF} (h : Quiet d x Λ g)
include h

theorem det : (g x).det ≠ 0 := fun e => h.pos.ne' (by simp [e])

theorem vol : Price (-(20 * d)) (Raw.vol g x) := by
  have a := h.field.price.detZ
  rw [Fintype.card_fin, Nat.cast_ofNat] at a
  exact (a.neg.csqrt h.pos).mono (le_of_eq (by ring))

theorem rich : Low (2 * d) (Raw.vol g x) := by
  have a := h.inv.detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Fintype.card_fin, Nat.cast_ofNat] at a
  have b := a.inv (inv_ne_zero h.det)
  rw [inv_inv] at b
  exact (b.neg.csqrt h.pos).mono (le_of_eq (by ring))

end Quiet

section

variable {w : ℝ}

private def pays (hw : 0 ≤ w) : EE.Rel KC KC where
  r n z _ := Price (-(n * w)) z
  mono h s := h.mono (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s) hw))
  add := Price.add
  mul h k := by rw [Nat.cast_add, add_mul, neg_add]; exact h.mul k
  neg := Price.neg
  zero := Price.zero
  one := by simpa using (Price.one (A := KC))
  half := by
    rw [Nat.cast_zero, zero_mul, neg_zero, ← EE.map_half KC.complex]
    exact Price.complex _

/-- Polynomial estimate, with jet input of arbitrary size. -/
theorem price_linDensity (hw : 0 ≤ w) {Λ μ : KC} {g : KM} {v dg ddg y dy ddy}
    (hΛ : Price (-w) Λ) (hμ : Price (-w) μ)
    (hg : Price (-w) g) (hv : Price (-w) v)
    (hdg : Price (-w) dg) (hddg : Price (-w) ddg)
    (hy : Price q y) (hdy : Price q dy) (hddy : Price q ddy) :
    Price (q - 11 * w) (linDensity Λ μ g v dg ddg y dy ddy) := by
  have s := (ExactPrice.mon q).ofK
  rw [sub_eq_add_neg, ← smul_inv_smul₀ s.low.ne_zero (linDensity Λ μ g v dg ddg y dy ddy),
    ← (linDensity_linear ..).smul]
  apply s.price.smul
  rw [show -(11 * w) = -((↑(11 * 1 : ℕ))*w) by norm_num]
  have a : -w ≤ -q + q := by linarith
  rw [show -w = -(↑(1 : ℕ) * w) by simp] at hΛ hμ hg hv hdg hddg a
  exact (pays hw).linDensity (p := 1) (Λ' := 0) (μ' := 0) (g' := 0) (u' := 0)
    (dg' := 0) (ddg' := 0) (h' := 0) (dh' := 0) (ddh' := 0)
    hΛ hμ hg hv hdg hddg ((s.low.inv.smul hy).mono a)
      ((s.low.inv.smul hdy).mono a) ((s.low.inv.smul hddy).mono a)

end

variable [ArcTheory] {Λ : KC} {g : MF}

local notation "L" => linDensity Λ (Raw.vol g x) (g x) (g x)⁻¹ (Spot.dm g x) (Spot.ddm g x)

private theorem Quiet.apply (h : Quiet d x Λ g) {y dy ddy}
    (hy : Price q y) (hdy : Price q dy) (hddy : Price q ddy) :
    Price (q - 440 * d) (L y dy ddy) := by
  have b := h.field.nonneg
  have a : - (40 * d) ≤ -d := by linarith
  rw [show 440 * d = 11 * (40 * d) by ring]
  refine price_linDensity (by linarith : 0 ≤ 40 * d) (h.lambda.mono a)
    (h.vol.mono (by linarith)) (h.field.price.mono (by linarith)) (h.inv.mono a)
    ?_ ?_ hy hdy hddy
  · exact fun i a b => ((h.field.entry a b).price_difZ (basis i)).mono (by linarith)
  · exact fun i j a b => (((h.field.entry a b).dif (basis j)).price_difZ
      (basis i)).mono (le_of_eq (by ring))

theorem Quiet.plane_price (h : Quiet d x Λ g)
    (hu : Price (-d) u) {y : KM} (sy : y.IsSymm) (hy : Price q y) :
    Price (q - 442 * d) (Raw.vol g x • symbol (g x) (g x)⁻¹ u y) := by
  rw [← linDensity_plane Λ _ _ h.symm.inv (Spot.dm g x) (Spot.ddm g x) _ sy,
    show q - 442 * d = (q - 2 * d) - 440 * d by ring]
  exact h.apply Price.zero Price.zero fun i j =>
    (((hu i).mul (hu j)).neg.smul hy).mono (le_of_eq (by ring))

variable [ElemTheory]

/-- Linearized equation: principal term in physical coordinates. -/
theorem Quiet.principal (h : Quiet d x Λ g)
    (c : Carrier d C x r u φ) {y : MF} (sy : (y x).IsSymm)
    (gy : ∀ i j, Broad d x φ q (fun t => y t i j)) :
    Price (q + 1e6 * d) (r ^ 2 • Raw.L Λ g y x - Raw.vol g x • symbol (g x) (g x)⁻¹ u (y x)) := by
  change Price _ (r ^ 2 • L (y x) (Spot.dm y x) (Spot.ddm y x) - _)
  rw [← linDensity_plane Λ _ _ h.symm.inv (Spot.dm g x) (Spot.ddm g x) _ sy,
    ← (linDensity_linear ..).smul, ← (linDensity_linear ..).sub, sub_zero, sub_zero]
  refine (h.apply (q := q + 1e7 * d) ?_ ?_ ?_).mono (by linarith only [c.pos])
  · have : Price q (y x) := fun a b => (gy a b).price _ mem_disc_self
    zprice [this, c.rate.price, c.pos, c.fast]
  · have : Price (q - C - d) (Spot.dm y x) :=
      fun i a b => (c.derivative (gy a b) i).price _ mem_disc_self
    zprice [this, c.rate.price, c.pos, c.fast]
  · exact fun i j a b => c.jet (gy a b) i j

end E.Engine.Kiln.Ore.Last
end

/-!
## End of the G oscillator calculation

This is the “last mile” **after** obtaining the TT pair on
the pre-density but **before** the observable, which needs the
same calculation on the final density. The oscillator may add
a complementary response wave on precisely these frequencies.
We cannot ignore its addition to the density, nor assume it chart-small
(in boosted or emitting coordinates); and we cannot read a
subprincipal pairing when even a leading term may not be modest
after a bad coordinate transformation.

Here we stay entirely in cartesian coordinates and test
the complementary equations after changing frame **exactly**.
Use the ordinary symbol, in the ordinary frame, retaining an error
with a large price gain. This empowers an iteration giving
a sharp-enough global wave price. It follows that the final
density does have the desired TT reading, because the
principal term of the new wave is annihilated by the unboosted
TT test.

No propagation/integration of errors along the G rays is needed here.
-/

section
namespace E.Engine.Kiln.Ore.Last

open G.Lyre ZoomCalc
open EE hiding pair_smul
open scoped Matrix

variable [Zoom]

/-- Physical data for the passage from pre-density to final
density `f`. The two differ by the linearized density of `y`. -/
structure VenuePoint (d C : ℝ) (x : K4) (Λ : KC) (g y : MF) (u : Fin 4 → KC) : Prop where
  quiet : Quiet d x Λ g
  symm : (y x).IsSymm
  carries : ∃ r φ, Carrier d C x r u φ ∧
    ∀ i j, Hol (strip φ (fun z => y z i j)) (disc (scope d) x)

/-- The window equations at a point. -/
def Windowed (d : ℝ) (x : K4) (g y f : MF) (u : Fin 4 → KC) : Prop :=
  ∃ (b : Unboost) (w : Axis.Window) (z : K4), w.chart z = x ∧
    (∃ k A N, b.Face w z (g x) k A N) ∧ b.Jᵀ *ᵥ u = Dilation.e ∧
    w.fee ≤ d ∧ SW.Slice (w.v z) (w.Y y z) ∧ w.label y z = 0 ∧ w.principal f z = 0

/-- The last-mile lemma requires such a window only at points
where the wave is nonzero (so, in particular, where it has been
allowed a full taper by the age choice). -/
structure Visit (d C P : ℝ) (x : K4) (Λ : KC) (g y f : MF) (u : Fin 4 → KC) : Prop
    extends VenuePoint d C x Λ g y u where
  pre : Price (P - 100 * d) (f x - Raw.L Λ g y x)
  window : Windowed d x g y f u

variable [SW.Theory] [ArcTheory] [ElemTheory]
variable {d C P : ℝ} {Λ : KC} {g y f : MF} {x : K4} {u : Fin 4 → KC}

local notation "goal" => P + 2 * C - 200 * d
local notation "μ" => Raw.vol g x
local notation "S" => symbol (g x) (g x)⁻¹ u (y x)
local notation "L" => Raw.L Λ g y x

private theorem Visit.advance (v : Visit d C P x Λ g y f u)
    {q : ℝ} (hq : q ≤ goal) (hy : Price (q - d) y) : Price q (y x) := by
  obtain ⟨r, φ, c, wide⟩ := v.carries
  have a := v.quiet.principal c v.symm (q := q - d)
    (fun i j => ⟨fun z _ => hy z i j, wide i j⟩)
  have e : Price (q + 100 * d) (r ^ 2 • f x - μ • S) := by
    refine Price.sub_trans (b := r ^ 2 • L) ?_ (a.mono (by linarith only [c.pos]))
    rw [← smul_sub]
    zprice [c.rate.price, v.pre, hq]
  have p : Price (q + 98 * d) (S - (μ⁻¹ * r ^ 2) • f x) := by
    have h := v.quiet.rich.inv.smul e.sub_symm
    rw [smul_sub, inv_smul_smul₀ v.quiet.rich.ne_zero, smul_smul] at h
    exact h.mono (le_of_eq (by ring))
  obtain ⟨_, _, _, rfl, ⟨_, _, _, b⟩, axis, fee, slice, label, princ⟩ := v.window
  exact (b.recover_price axis slice label princ p).mono (by linarith only [c.pos, fee])

/-- Iterate from an arbitrary coarse floor. We accelerate in
physical coordinates, not in a global window norm. -/
theorem recover (hd : 0 < d)
    (h : ∀ x, y x ≠ 0 → ∃ u, Visit d C P x Λ g y f u)
    (hy : ∃ q, Price q y) :
    Price (goal) y := by
  obtain ⟨q, hy⟩ := hy
  have e (n : ℕ) (z) (hz : z ≤ goal) (ha : z ≤ q + n * d) : Price z y := by
    induction n generalizing z with
    | zero => exact hy.mono (by simpa using ha)
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at ha
      intro x
      by_cases a : y x = 0
      · rw [a]; exact Price.zero
      obtain ⟨_, v⟩ := h x a
      exact v.advance hz (ih (z - d) (by linarith) (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (((goal) - q) / d)
  exact e n _ le_rfl (by linarith only [(div_lt_iff₀ hd).mp hn])

open _root_.Dilation G.Lyre.Dilation SW
omit [SW.Theory] in
/-- The final TT payment can use the pre-density and
the untilted test. -/
theorem VenuePoint.paid (h : VenuePoint d C x Λ g y u)
    (hy : Price (goal) y)
    (pre : Price (P - 100 * d) (f x - L))
    {b t : KM} (ht : Price (-(2 * d)) t) (gap : Price (1e8 * d) (b - t))
    (test : pair t S = 0) :
    Price (P + 100 * d) (pair b (f x) - pair t (f x - L)) := by
  obtain ⟨r, φ, c, wide⟩ := h.carries
  have a := h.quiet.principal c h.symm (q := goal) (fun i j => ⟨fun z _ => hy z i j, wide i j⟩)
  have cost := h.quiet.plane_price c.momentum h.symm (hy x)
  have rate := (c.rate.pow 2).low
  have density : Price (P - 1000 * d) (f x) := by
    rw [← sub_add_cancel (f x) L]
    refine (pre.mono (by linarith only [c.pos])).add ?_
    rw [← inv_smul_smul₀ rate.ne_zero L, ← sub_add_cancel (r ^ 2 • L) (μ • S)]
    zprice [rate.inv, a, cost, c.pos]
  apply Price.sub_trans (b := pair t (f x))
  · rw [pair_symm b, pair_symm t, ← (lin_pair _).map_sub]
    exact (Unboost.price_pair density gap).mono (by linarith only [c.pos])
  · have p := Unboost.price_pair ht a
    rw [(lin_pair t).map_sub, pair_smul, pair_smul, test, mul_zero, sub_zero] at p
    rw [(lin_pair t).map_sub, sub_sub_cancel, ← inv_mul_cancel_left₀ rate.ne_zero (pair t L)]
    zprice [rate.inv, p, c.pos]

end E.Engine.Kiln.Ore.Last
end

/-!
## The compass seen by one pen tile

Project the cartesian polarization covectors to be horizontal in
pen coordinates by subtracting multiples of the null covector.
Their pairing remains orthonormal. We show that they necessarily
have price zero and their screen components are asymptotically
orthonormal. The resulting map on polarizations (the compass)
is asymptotically invertible there.
-/

section
namespace E.Engine.Kiln.Ore.Last

open ZoomCalc Place SW G.Lyre.Dilation
open scoped Matrix

variable [Zoom]

local notation "e₃" => Pi.single (3 : Fin 4) (1 : K)

/-- Horizontal polarization data. The index 3 is the pen
coordinate dual to the main momentum direction. -/
structure Pointer (w : ℝ) (g : SW.Mat K) (eye : Vec K) (H : Fin 2 → Vec K) : Prop where
  pos : 0 < w
  det : g.det ≠ 0
  plane : Price w (g - Glass.plane)
  main : Price w (eye - e₃)
  orth (i) : eye ⬝ᵥ (g⁻¹ *ᵥ H i) = 0
  pair (i j) : H i ⬝ᵥ (g⁻¹ *ᵥ H j) = if i = j then 1 else 0
  last (i) : H i 3 = 0

variable {w : ℝ} {g : SW.Mat K} {eye : Vec K} {H : Fin 2 → Vec K}

namespace Pointer

variable (s : Pointer w g eye H)

private lemma flat (z : Vec K) :
    Glass.plane *ᵥ z = ![-z 3, z 1, z 2, -z 0] := by
  funext i
  fin_cases i <;> simp [Glass.plane, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

include s

/-- On these covectors, index raising is almost the identity
(with errors relative to output size). -/
private theorem close {p i} (hz : Price p (g⁻¹ *ᵥ H i)) :
    Price (w + p) (H i - (g⁻¹ *ᵥ H i)) ∧ Price (w + p) (H i 0) := by
  let z := g⁻¹ *ᵥ H i
  have a : Price (w + p) (H i - ![-z 3, z 1, z 2, -z 0]) := by
    have v := s.plane.mulVec hz
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr s.det), Matrix.one_mulVec, flat] at v
    exact v
  have b : Price (w + p) (z 3) := by
    have v := s.main.neg.dotZ hz
    rw [neg_sub, sub_dotProduct, s.orth, sub_zero, single_dotProduct, one_mul] at v
    exact v
  have c : Price (w + p) (z 0) := by simpa [s.last] using a 3
  have d : Price (w + p) (H i 0) := by
    rw [← sub_add_cancel (H i 0) (-z 3)]
    exact Price.add (a 0) b.neg
  refine ⟨?_, d⟩
  intro j
  fin_cases j
  · exact d.sub c
  · exact a 1
  · exact a 2
  · simpa [s.last] using b.neg

private theorem bounded (i) : Price 0 (g⁻¹ *ᵥ H i) := by
  let z := g⁻¹ *ᵥ H i
  change Price 0 z
  have t : H i ⬝ᵥ z = 1 := (s.pair i i).trans (ite_eq_left rfl)
  obtain ⟨p, hz⟩ := exists_exact (show z ≠ 0 from fun h => by simp [h] at t)
  refine hz.price.mono ?_
  by_contra! l
  have rel := (s.close hz.price).1.sub_symm.dotZ hz.price
  have a : High (p + p) (z ⬝ᵥ z) := by
    rw [← sub_add_cancel (z ⬝ᵥ z) (H i ⬝ᵥ z), ← sub_dotProduct, t]
    exact (rel.high (by linarith only [s.pos])).add (Price.one.high (by linarith))
  apply hz.low
  refine high_pi_iff.mpr fun j => ?_
  by_contra r
  apply Low.mul r r
  refine a.of_abs_le ?_
  rw [abs_of_nonneg (mul_self_nonneg _)]
  exact (Finset.single_le_sum (f := fun k => z k * z k) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ j)).trans (le_abs_self _)

private theorem close₁ (i) : Price w (H i - (g⁻¹ *ᵥ H i)) ∧ Price w (H i 0) := by
  simpa only [add_zero] using s.close (s.bounded i)

theorem price : Price 0 H := by
  intro i
  rw [← sub_add_cancel (H i) (g⁻¹ *ᵥ H i)]
  exact ((s.close₁ i).1.mono s.pos.le).add (s.bounded i)

theorem first (i) : Price w (H i 0) := (s.close₁ i).2

theorem screen (i j) :
    Price w (H i 1 * H j 1 + H i 2 * H j 2 - (if i = j then 1 else 0)) := by
  apply Price.sub_trans (b := H i ⬝ᵥ H j)
  · rw [dotProduct, Fin.sum_univ_four, s.last, zero_mul, add_zero, add_assoc,
      add_comm (H i 0 * _), sub_add_eq_sub_sub, sub_self, zero_sub]
    exact ((s.first i).mul (s.price j 0)).neg.mono (add_zero _).ge
  · rw [← s.pair, ← dotProduct_sub]
    exact ((s.price i).dotZ (s.close₁ j).1).mono (zero_add _).ge

theorem price_pols : Price 0 (pols H) := by
  simpa only [add_zero] using Pen.Armor.price_pols s.price

theorem trace (i) : Price w (pols H i 1 1 + pols H i 2 2) := by
  unfold pols
  split
  · simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_add_sub_comm]
    exact Price.sub_trans (s.screen 0 0) (s.screen 1 1).sub_symm
  · rw [sym_eq]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [add_add_add_comm]
    exact Price.add (by simpa using s.screen 0 1) (by simpa using s.screen 1 0)

end Pointer

/-- The action induced on polarizations. -/
def spin (H : Fin 2 → Vec K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i => ![(pols H i 1 1 - pols H i 2 2) / 2, pols H i 1 2]

namespace Pointer

variable (s : Pointer w g eye H)
include s

theorem spin_price : Price 0 (spin H) := by
  refine price_matrix_iff.mpr fun i j => ?_
  fin_cases j <;> simp [spin] <;> zprice [s.price_pols i 1 1, s.price_pols i 2 2,
    s.price_pols i 1 2]

theorem spin_det : ExactPrice 0 (spin H).det := by
  let d := H 0 1 * H 1 2 - H 0 2 * H 1 1
  let a := H 0 1 * H 0 1 + H 0 2 * H 0 2
  let b := H 1 1 * H 1 1 + H 1 2 * H 1 2
  let c := H 0 1 * H 1 1 + H 0 2 * H 1 2
  have e : (spin H).det = d * ((a + b) / 2) := by
    simp [Matrix.det_fin_two, spin, pols, sym_eq, Matrix.vecMulVec_apply, d, a, b]
    ring
  have ha : High 0 (a - 1) := (s.screen 0 0).high s.pos
  have hb : High 0 (b - 1) := (s.screen 1 1).high s.pos
  have hc : High 0 c := by simpa [c] using (s.screen 0 1).high s.pos
  have hp : ExactPrice 0 a := by rw [← add_sub_cancel 1 a]; zprice [ha]
  have hq : ExactPrice 0 b := by rw [← add_sub_cancel 1 b]; zprice [hb]
  have hh : ExactPrice 0 (a + b) := by
    rw [show a + b = 2 + ((a - 1) + (b - 1)) by ring]
    zprice [ha, hb]
  have k : ExactPrice 0 (d * d) := by
    rw [show d * d = a * b - c * c by unfold d a b c; ring]
    zprice [hp, hq, hc]
  rw [e]
  zprice [k, hh]

theorem spin_inv : Price 0 (spin H)⁻¹ := by
  simpa using s.spin_price.matrix_invZ s.spin_det.low

end Pointer

open ZoomCalc.KC (cmat cvec)

theorem complex_pols (H : Fin 2 → Vec K) (i) :
    cmat (pols H i) = pols (cvec ∘ H) i := by
  refine Matrix.ext fun a b => ?_
  unfold pols
  split <;> simp [cmat, cvec, sym_eq, Matrix.vecMulVec_apply]

private theorem symmetry (H : Fin 2 → Vec K) (i) :
    (pols H i).IsSymm := by
  unfold pols
  split
  · simp [Matrix.IsSymm]
  · rw [sym_eq]; simp [Matrix.IsSymm, add_comm]

/-- Screen response. -/
def response (f : SW.Mat KC) : Fin 2 → KC :=
  ![f 1 1 - f 2 2, 2 * f 1 2]

variable {q : ℝ} {f : SW.Mat KC}

private theorem defect (sf : f.IsSymm)
    {p : SW.Mat K} (sym : p.IsSymm) (zero : ∀ i, p 3 i = 0) :
    EE.pair (cmat p) f -
      cvec (![(p 1 1 - p 2 2) / 2, p 1 2] : Fin 2 → K) ⬝ᵥ response f =
      (KC.ofK (p 1 1 + p 2 2) / 2 * (f 1 1 + f 2 2) +
       p 0 0 * f 0 0 + 2 * (p 0 1 * f 0 1 + p 0 2 * f 0 2)) := by
  simp [EE.pair, Fin.sum_univ_four, dotProduct, Fin.sum_univ_two, cvec, cmat, response,
    zero, show ∀ i, p i 3 = 0 from fun i => (sym.apply 3 i).trans (zero _)]
  rw [sym.apply 0 1, sf.apply 0 1, sym.apply 0 2, sf.apply 0 2, sym.apply 1 2, sf.apply 1 2]
  ring

namespace Pointer

variable (s : Pointer w g eye H)
include s

private theorem zero (i j) : pols H i 3 j = 0 := by
  unfold pols
  split <;> simp [sym_eq, Matrix.vecMulVec_apply, s.last]

private theorem first_row (i j) : Price w (pols H i 0 j) := by
  unfold pols
  split
  · simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
    zprice [s.first 0, s.first 1, s.price 0 j, s.price 1 j]
  · simp only [sym_eq, Matrix.add_apply, Matrix.vecMulVec_apply]
    zprice [s.first 0, s.first 1, s.price 0 j, s.price 1 j]

theorem read (sf : f.IsSymm) (pf : Price q f) (i) :
    Price (w + q)
      (EE.pair (cmat (pols H i)) f - ((cmat (spin H)) *ᵥ response f) i) := by
  change Price _ (_ - cvec ![(pols H i 1 1 - pols H i 2 2) / 2, pols H i 1 2] ⬝ᵥ response f)
  rw [defect sf (symmetry H i) (s.zero i)]
  zprice [s.trace i, s.first_row i 0, s.first_row i 1, s.first_row i 2, pf 0 0, pf 0 1, pf 0 2,
    pf 1 1, pf 2 2]

end Pointer

private theorem commute (sf : f.IsSymm) (x y) : x ⬝ᵥ (f *ᵥ y) = y ⬝ᵥ (f *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sf.eq, dotProduct_comm]

private theorem pair_pols (B : Fin 2 → Vec KC) (i) :
    EE.pair (pols B i) f =
      if i = 0 then (B 0 ⬝ᵥ (f *ᵥ B 0) - B 1 ⬝ᵥ (f *ᵥ B 1))
      else (B 0 ⬝ᵥ (f *ᵥ B 1) + B 1 ⬝ᵥ (f *ᵥ B 0)) := by
  rw [pair_symm, pols]
  split
  · rw [(lin_pair f).map_sub, pair_rank_one, pair_rank_one]
  · rw [sym_eq, (lin_pair f).map_add, pair_rank_one, pair_rank_one]

/-- Ease of shifting polarization representatives when the
matrix being tested is nearly transverse. -/
theorem pair_horizontal (sf : f.IsSymm) {B : Fin 2 → Vec K} {v : ℝ}
    (row : ∀ i, B i - H i = (B i 3) • eye)
    (cost : Price v B) (hat : Price v H)
    (trans : Price q (f *ᵥ cvec eye)) (i) :
    Price (q + 2 * v)
      (EE.pair (cmat (pols B i)) f - EE.pair (cmat (pols H i)) f) := by
  let C := cvec ∘ B
  let T := cvec ∘ H
  have k i : f *ᵥ C i - f *ᵥ T i = (C i 3) • (f *ᵥ cvec eye) := by
    rw [← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
    congr 1
    funext j
    simpa [C, T, cvec] using congrArg KC.ofK (congrFun (row i) j)
  have d i : Price (v + q) (f *ᵥ C i - f *ᵥ T i) := by
    rw [k]
    exact (cost i 3).ofK.smul trans
  have p i j : Price (q + 2 * v) (C i ⬝ᵥ (f *ᵥ C j) - T i ⬝ᵥ (f *ᵥ T j)) := by
    apply Price.sub_trans (b := C i ⬝ᵥ (f *ᵥ T j))
    · rw [← dotProduct_sub]
      exact ((cost i).cvec.dotZ (d j)).mono (le_of_eq (by ring))
    · rw [commute sf (C i), commute sf (T i), ← dotProduct_sub]
      exact ((hat j).cvec.dotZ (d i)).mono (le_of_eq (by ring))
  rw [complex_pols, complex_pols, pair_pols, pair_pols]
  split
  · rw [sub_sub_sub_comm]; exact (p 0 0).sub (p 1 1)
  · rw [add_sub_add_comm]; exact (p 0 1).add (p 1 0)

end E.Engine.Kiln.Ore.Last
end

/-!
## Billing for the TT pre-density, from pen to cartesian coordinates

Use transversality before estimating the polarization pair:
in pen coordinates this is what lets us cancel the entire
longitudinal part before testing, even if hypothetically charged
at pen scale.
-/

namespace E.Engine.Kiln.Ore.Last

open ZoomCalc Place SW G.Lyre.Dilation
open ZoomCalc.KC (cmat cvec)
open scoped Matrix

variable [Zoom]

/-- Pen chart and cartesian screen data. -/
structure Coin where
  J : SW.Mat K
  unit : K
  du : Vec K
  C : Fin 2 → Vec K
  amp : K
  /-- Pen density normalization (through fee / frequency cubed). -/
  face : K

namespace Coin

section
variable (c : Coin)

def u := c.Jᵀ *ᵥ c.du
def eye := (c.u 3)⁻¹ • c.u
def B (i) := c.unit⁻¹ • (c.Jᵀ *ᵥ c.C i)
def H (i) := c.B i - c.B i 3 • c.eye

/-- Polarization transfer. -/
def weight := -c.face⁻¹ / 2 * c.amp * (c.unit ^ 2 / |c.J.det|)
def map := c.weight • spin c.H
def test (i) := cmat (c.amp • pols c.C i)
def metric (g : SW.Mat K) := (c.unit ^ 2)⁻¹ • (c.Jᵀ * g * c.J)

def ink (dye : KC) (f : SW.Mat KC) :=
  (KC.ofK c.face * dye) • (KC.ofK |c.J.det| • (cmat c.J⁻¹ * f * (cmat c.J⁻¹)ᵀ))

structure Ready (d b e : ℝ) (g : SW.Mat K) : Prop where
  pos : 0 < d
  symm : g.IsSymm
  det : g.det ≠ 0
  jac : Price (-d) c.J
  jac_det : c.J.det ≠ 0
  unit : Low (3 * d) c.unit
  amp : ExactPrice 0 c.amp
  tip : c.u 3 ≠ 0
  price : Price (b - e) c.weight
  low : Low (b + e) c.weight
  flat : Price (d / 2) (c.metric g - Glass.plane)
  central : Price (d / 2) (c.eye - Pi.single 3 1)
  pol : Price (-d) c.C
  null : c.du ⬝ᵥ (g⁻¹ *ᵥ c.du) = 0
  orth (i) : c.C i ⬝ᵥ (g⁻¹ *ᵥ c.du) = 0
  pair (i j) : c.C i ⬝ᵥ (g⁻¹ *ᵥ c.C j) = if i = j then 1 else 0

end

namespace Ready

variable {c : Coin} {d b e : ℝ} {g : SW.Mat K}
variable (h : c.Ready d b e g)
include h

private theorem invJ : c.J * c.J⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.jac_det)

local notation "G" => (c.metric g)⁻¹

private theorem gram (a b : K) (x y) :
    (a • (c.Jᵀ *ᵥ x)) ⬝ᵥ (G *ᵥ (b • (c.Jᵀ *ᵥ y))) =
      (a * b * c.unit ^ 2) * (x ⬝ᵥ (g⁻¹ *ᵥ y)) := by
  rw [metric, inv_pull (inv_mul_cancel₀ (pow_ne_zero 2 h.unit.ne_zero)), Matrix.mulVec_smul,
    Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    bil_change h.invJ]
  simp [mul_assoc]

private theorem free : c.eye ⬝ᵥ (G *ᵥ c.eye) = 0 := by
  rw [eye, u, h.gram, h.null, mul_zero]

private theorem right (i) : c.B i ⬝ᵥ (G *ᵥ c.eye) = 0 := by
  rw [B, eye, u, h.gram, h.orth, mul_zero]

private theorem along (i) : c.eye ⬝ᵥ (G *ᵥ c.H i) = 0 := by
  rw [H, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
    h.free, smul_zero, sub_zero, eye, u, B, h.gram, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, h.symm.inv.eq, dotProduct_comm, h.orth, mul_zero]

theorem pointer : Pointer (d / 2) (c.metric g) c.eye c.H where
  pos := half_pos h.pos
  det := by
    rw [metric, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    simp [h.unit.ne_zero, h.jac_det, h.det]
  plane := h.flat
  main := h.central
  orth := h.along
  pair i j := by
    conv_lhs => lhs; rw [H]
    rw [sub_dotProduct, smul_dotProduct, h.along, smul_zero, sub_zero, H,
      Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      h.right, smul_zero, sub_zero]
    unfold B
    rw [h.gram, h.pair, ← pow_two, ← mul_pow, inv_mul_cancel₀ h.unit.ne_zero, one_pow, one_mul]
  last i := by rw [H, Pi.sub_apply, Pi.smul_apply, eye, Pi.smul_apply, smul_eq_mul _ (c.u _),
    inv_mul_cancel₀ h.tip, smul_eq_mul, mul_one, sub_self]

theorem price_map : Price (b - e) c.map := by
  unfold map
  zprice [h.price, h.pointer.spin_price]

theorem det_map : c.map.det ≠ 0 := by
  rw [map, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ h.low.ne_zero) h.pointer.spin_det.ne_zero

theorem inv_map : Price (-b - e) c.map⁻¹ := by
  have : c.map⁻¹ = c.weight⁻¹ • (spin c.H)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [map, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ h.low.ne_zero,
        one_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.pointer.spin_det.ne_zero)])
  rw [this]
  zprice [h.low.inv, h.pointer.spin_inv]

theorem price_test (i) : Price (-(2 * d)) (c.test i) :=
  ((h.amp.price.smul ((Pen.Armor.price_pols h.pol).apply i)).cmat).mono
    (le_of_eq (by ring))

theorem null_test (i y) :
    EE.pair (c.test i) (EE.symbol (cmat g) (cmat g)⁻¹ (cvec c.du) y) = 0 := by
  rw [test, KC.cmat_smul, smul_pair, complex_pols, ← KC.cmat_inv]
  rw [pair_symbol]
  · rw [mul_zero]
  · rw [← KC.cmat_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),
      KC.cmat_one]
  · rw [Matrix.IsSymm, ← KC.cmat_transpose, h.symm.inv.eq]
  · rw [← KC.cvec_mulVec, ← KC.c_dotProduct, h.null, KC.ofK_zero]
  · intro i
    rw [Function.comp_apply, ← KC.cvec_mulVec, ← KC.c_dotProduct, h.orth, KC.ofK_zero]
  · intro i j
    rw [Function.comp_apply, Function.comp_apply, ← KC.cvec_mulVec, ← KC.c_dotProduct, h.pair]
    split <;> simp

private theorem load :
    -2 * c.weight * (c.face * |c.J.det| * (c.unit⁻¹) ^ 2) = c.amp := by
  have face : c.face ≠ 0 := fun z => h.low.ne_zero (by simp [weight, z])
  unfold weight
  field_simp [face, h.jac_det, h.unit.ne_zero]

private theorem quality : Low (-b + e + 6 * d) (c.face * |c.J.det|) := by
  have := h.amp.low
  rw [← h.load] at this
  zprice [this, h.price, h.unit]

omit h in
private theorem matrix (i) :
    cmat (pols c.B i) = KC.ofK ((c.unit⁻¹) ^ 2) • ((cmat c.J)ᵀ *
      cmat (pols c.C i) * cmat c.J) := by
  rw [← KC.cmat_transpose, ← KC.cmat_mul, ← KC.cmat_mul, ← KC.cmat_smul]
  exact congrArg cmat ((pols_smul ..).trans (by
    rw [← shift_pols, Matrix.transpose_transpose]))

private theorem inverse : cmat c.J * cmat c.J⁻¹ = 1 := by
  rw [← KC.cmat_mul, h.invJ, KC.cmat_one]

private theorem pair_bill (dye f i) :
    dye * EE.pair (c.test i) f =
      -2 * c.weight * EE.pair (cmat (pols c.B i)) (c.ink dye f) := by
  rw [matrix, ink, test, KC.cmat_smul, smul_pair, smul_pair, pair_smul, pair_smul]
  rw [pair_symm ((cmat c.J)ᵀ * _ * _), pair_change h.inverse, pair_symm f,
    ← h.load]
  push_cast
  ring

private theorem density_identity (dye f) :
    cmat c.J * c.ink dye f * (cmat c.J)ᵀ = (KC.ofK (c.face * |c.J.det|) * dye) • f := by
  rw [ink, smul_smul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc,
    h.inverse, one_mul, mul_assoc f, ← Matrix.transpose_mul, h.inverse, Matrix.transpose_one,
    mul_one, KC.ofK_mul, mul_right_comm _ dye]

variable {q t : ℝ} {dye : KC} {f : SW.Mat KC}

theorem density (he : e ≤ t) (ht : 500 * t ≤ d) (hd : Low 0 dye)
    (ink : Price (q - t) (c.ink dye f)) :
    Price (q + b - 100 * d) f := by
  have a := h.quality.ofK.mul hd
  rw [← inv_smul_smul₀ a.ne_zero f, ← h.density_identity]
  zprice [a.inv, h.jac.cmat, ink, he, ht, h.pos]

private theorem transfer (ht : 500 * t ≤ d)
    {F : SW.Mat KC} (sym : F.IsSymm) (ink : Price (q - t) F)
    (trans : Price (q + 100 * d) (F *ᵥ cvec c.eye)) (i) :
    Price (q + 100 * t)
      (EE.pair (cmat (pols c.B i)) F - (cmat (spin c.H) *ᵥ response F) i) := by
  have cost : Price (-(5 * d)) c.B := by
    intro j
    unfold B
    zprice [h.jac, h.pol j, h.unit.inv]
  have a := pair_horizontal sym (H := c.H)
    (fun i => sub_sub_cancel _ _) cost
    (h.pointer.price.mono (by linarith only [h.pos])) trans i
  exact (a.mono (by linarith only [h.pos, ht])).sub_trans
    ((h.pointer.read sym ink i).mono (by linarith only [h.pos, ht]))

/-- Pointwise billing from one pen tile. Feed it the pen pair and
the approximate transversality on a normalized pre-density. -/
theorem bill (nonneg : 0 ≤ t) (he : e ≤ t) (ht : 500 * t ≤ d)
    (sym : (c.ink dye f).IsSymm)
    (ink : Price (q - t) (c.ink dye f))
    (trans : Price (q + 100 * d) (c.ink dye f *ᵥ cvec c.eye))
    {drop : KC} {p : Fin 2 → K}
    (pay : Price (q + 100 * t) ((2 : KC) • response (c.ink dye f) + drop • cvec p))
    (i) :
    Price (q + b + t)
      (dye * EE.pair (c.test i) f - drop * KC.ofK ((c.map *ᵥ p) i)) := by
  have a := ((h.pointer.spin_price.cmat).mulVec pay).apply i
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← KC.cvec_mulVec,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, KC.cvec_apply, smul_eq_mul, smul_eq_mul] at a
  rw [h.pair_bill, map, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, KC.ofK_mul]
  have e (w y z r : KC) :
      -2 * w * y - drop * (w * z) = -w * (2 * r + drop * z) + (-2 * w) * (y - r) := by ring
  rw [e _ _ _ ((cmat (spin c.H) *ᵥ response (c.ink dye f)) i)]
  zprice [a, h.transfer ht sym ink trans i, h.price.ofK, he, nonneg]

end Ready
end Coin
end E.Engine.Kiln.Ore.Last

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
