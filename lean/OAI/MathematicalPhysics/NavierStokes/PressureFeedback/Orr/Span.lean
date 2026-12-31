module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Clearance
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation

import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.ScrollProof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Encore


open OAI.Analysis.AsymptoticField OAI.Analysis.NormEstimates
open scoped MovingDomain

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set Matrix Filter
open scoped FastNormed FastCol Matrix.Norms.Elementwise FastMatrix Topology

section

-- Private helpers all used with the same analytic hypotheses; keep them uniform.

variable [Scale]
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {X₀ : ℕ → Type} [Model X X₀]
  [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]
variable {k : Run X} {p : 𝓡 × X}

namespace Fan

/-! ## Spanning -/

variable (f : Fan X) (V : 𝓡 × X → AsymptoticMatrix3)

/-! ### Prescriptions

Slow: clean modulo isotropic stress, to get exact balance
(`trace' + work = 0`). Fast: the input is traceless already.

In both cases use an algebraic triangular split. Axis-2 piece pays
the 0-1 entry; axis-1 piece pays the residual 0 column; axis-0 gets
what's left. Patch up along the normal for trace or balance.
-/

def work (p) := 2 * ((f.grad p)ᵀ * V p).trace
def push (a : 𝓡) (p : 𝓡 × X) := intervalIntegral a p.1 fun t => f.work V (t, p.2)

def clean (a : 𝓡) (p) :=
  V p - (((V p).trace + f.push V a p) / 3) • (1 : AsymptoticMatrix3)

def nn (p) := vecMulVec (f.normal p) (f.normal p)
def q (p) := f.normal p ⬝ᵥ f.normal p

def trim (p) := V p - ((V p).trace * (f.q p)⁻¹) • f.nn p

def offset (a : 𝓡) := f.push (fun u => (f.q u)⁻¹ • V u) a

def boost (a : 𝓡) (p) := V p - f.offset V a p • f.nn p

/-- Adjustment along the normal: to trace zero; if slow,
then further to exact balance. -/
def patch (anchor : Option 𝓡) :=
  anchor.elim (f.trim V) (f.boost (f.trim V))

/-- Dot one with axis i, zero with axis j (on active sheet, for distinct indices). -/
def peg (i j) (p) :=
  (f.wedge i j p)⁻¹ • (f.normal p ⨯₃ f.axis j p)

def top (p) :=
  (f.axis 1 p ⬝ᵥ (V p *ᵥ f.axis 0 p)) • vecMulVec (f.peg 1 2 p) (f.peg 0 2 p)

def rest (p) := (V p - f.top V p) *ᵥ f.axis 0 p

def side (p) :=
  let u := f.peg 0 1 p
  let v := f.rest V p
  vecMulVec v u + vecMulVec u v - (v ⬝ᵥ f.axis 0 p) • vecMulVec u u

def split (anchor : Option 𝓡) : Fin 3 → (𝓡 × X → AsymptoticMatrix3) :=
  let T := f.patch (f.top V) anchor
  let S := f.patch (f.side V) anchor
  ![V - T - S, S, T]

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [FiniteDimensional 𝓡 X] in
lemma split_sum (b) (p) :
    ∑ i, f.split V b i p = V p := by
  simp [Fin.sum_univ_three, split]

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [FiniteDimensional 𝓡 X] in
/-- To check a subtractive property on the three pieces,
it suffices to check the axis-2 and axis-1 pieces, and V itself. -/
lemma pieces (P : (𝓡 × X → AsymptoticMatrix3) → Prop) (sub : ∀ {R T}, P R → P T → P (R - T))
    (b) (hv : P V)
    (ht : P (f.patch (f.top V) b)) (hs : P (f.patch (f.side V) b)) (i) :
    P (f.split V b i) := by
  fin_cases i
  · exact sub (sub hv ht) hs
  · exact hs
  · exact ht

/-! ### Algebra -/

variable {V}

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [FiniteDimensional 𝓡 X] in
lemma patch_mod (V : 𝓡 × X → AsymptoticMatrix3) (b) (p) :
    ∃ c : 𝓡, f.patch V b p = V p - c • f.nn p := by
  cases b with
  | none => exact ⟨_, rfl⟩
  | some a =>
    change ∃ _, f.boost (f.trim V) a p = _
    rw [boost, trim, sub_sub, ← add_smul]
    exact ⟨_, rfl⟩

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [FiniteDimensional 𝓡 X] in
lemma split_symm (h : (V p).IsSymm) (b i) :
    (f.split V b i p).IsSymm := by
  have patch {R : 𝓡 × X → AsymptoticMatrix3} (hr : (R p).IsSymm) : (f.patch R b p).IsSymm := by
    obtain ⟨c, e⟩ := f.patch_mod R b p
    rw [e]
    have hn : (f.nn p).IsSymm := transpose_vecMulVec ..
    exact hr.sub (hn.smul _)
  refine f.pieces V (fun R => (R p).IsSymm) (fun x y => x.sub y) b h
    (patch ?_) (patch ?_) i
  · rw [top, peg, peg, smul_vecMulVec, vecMulVec_smul]
    exact (((show (vecMulVec _ _).IsSymm from transpose_vecMulVec ..).smul _).smul _).smul _
  · rw [side]
    simp only [Matrix.IsSymm, transpose_sub, transpose_add, transpose_smul, transpose_vecMulVec]
    rw [add_comm]

variable {f} {ways : Set (X → X)} {H : ℝ}
variable (fit : f.Fit k ways H) (hp : p ∈ k.sheet.dom)
namespace Fit

include fit hp

section

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]

lemma q_ne : f.q p ≠ 0 := by
  intro e
  have n : f.normal p = 0 := by
    unfold q at e
    simpa [e] using (norm_dotProduct_self (f.normal p)).symm
  exact fit.transverse 0 1 (by decide) p hp (by simp [wedge, n])

lemma trace_trim (V : 𝓡 × X → AsymptoticMatrix3) : (f.trim V p).trace = 0 := by
  rw [trim, trace_sub, trace_smul, nn, trace_vecMulVec, smul_eq_mul, ← q,
    mul_assoc, inv_mul_cancel₀ (fit.q_ne hp), mul_one, sub_self]

lemma split_trace (hv : (V p).trace = 0) (i) : (f.split V none i p).trace = 0 :=
  f.pieces V (fun R => (R p).trace = 0)
    (fun x y => by rw [Pi.sub_apply, trace_sub, x, y, sub_self])
    none hv (fit.trace_trim hp _) (fit.trace_trim hp _) i

end

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma patch_axis (V : 𝓡 × X → AsymptoticMatrix3) (b i) :
    f.patch V b p *ᵥ f.axis i p = V p *ᵥ f.axis i p := by
  obtain ⟨c, e⟩ := f.patch_mod V b p
  rw [e, sub_mulVec, smul_mulVec, nn, vecMulVec_mulVec,
    op_smul_eq_smul, dotProduct_comm, fit.dot p hp, zero_smul, smul_zero, sub_zero]

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma peg_one {i j} (h : i ≠ j) : f.peg i j p ⬝ᵥ f.axis i p = 1 := by
  rw [dotProduct_comm, peg, dotProduct_smul, smul_eq_mul, ← wedge,
    inv_mul_cancel₀ (fit.transverse i j h p hp)]

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Model X X₀]
  [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] fit hp in
lemma peg_zero (i j) : f.peg i j p ⬝ᵥ f.axis j p = 0 := by
  rw [dotProduct_comm, peg, dotProduct_smul, dot_cross_self, smul_zero]

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
/-- Key verification for the triangular split: each piece has the required kernel. -/
lemma split_axis (b i) :
    f.split V b i p *ᵥ f.axis i p = 0 := by
  fin_cases i
  · -- The side piece matches the residual column after the top piece.
    change (V p - f.patch _ _ p - f.patch _ _ p) *ᵥ f.axis 0 p = _
    rw [sub_mulVec, sub_mulVec, fit.patch_axis hp, fit.patch_axis hp, ← sub_mulVec, ← rest]
    rw [side, sub_mulVec, add_mulVec, smul_mulVec,
      vecMulVec_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
    simp only [op_smul_eq_smul, fit.peg_one hp (show (0 : Fin 3) ≠ 1 by decide),
      one_smul, add_sub_cancel_right, sub_self]
  · -- Residual column has zero 1-entry, by design.
    have rest : f.rest V p ⬝ᵥ f.axis 1 p = 0 := by
      rw [dotProduct_comm, rest, sub_mulVec, dotProduct_sub,
        top, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
        fit.peg_one hp (by decide), one_smul, dotProduct_smul,
        dotProduct_comm _ (f.peg _ _ _), fit.peg_one hp (by decide), smul_eq_mul, mul_one, sub_self]
    change f.patch _ _ _ *ᵥ f.axis 1 p = _
    rw [fit.patch_axis hp, side]
    simp only [sub_mulVec, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      Fit.peg_zero, rest, zero_smul, smul_zero, add_zero, sub_self]
  · change f.patch _ _ _ *ᵥ f.axis 2 p = _
    rw [fit.patch_axis hp, top, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      Fit.peg_zero, zero_smul, smul_zero]

end Fit

/-! ### Prices

Work in `Duty`, following one set of derivative prices at a time:
space (`Watch`) or time (`Timed`).
-/

variable (hk : k.Good) {a : 𝓡} (ha : a ∈ k.time.dom) {A : ℝ}

namespace Fit

include fit

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma work_price (hv : MovingDomain.LineExtensionBound k.sheet V A) :
    MovingDomain.LineExtensionBound k.sheet (f.work V) (A * H) := by
  unfold work
  jets [fit.grad.bill]
  trop [fit.one_lt, hv.nonneg]

section
variable {w : Set (𝓡 × X → 𝓡 × X)}
  (hw : w = landWays ways ∨ w = {fun _ => (1, 0)})
include hw

include ha in
/-- No charge for rate of change of the background gradient. (When pricing time derivatives
of this primitive, don't try to time-differentiate the integrand.) -/
lemma push_fee (hv : MovingDomain.Duty hk.ok w V A) :
    MovingDomain.Duty hk.ok w (f.push V a) (A * H) := by
  rcases hw with rfl | rfl
  · have h : MovingDomain.Duty hk.ok (landWays ways) (f.work V) (A * H) := by
      unfold work
      jets [fit.grad.bridge hk.ok]
      trop [fit.one_lt, hv.nonneg]
    exact ((MovingDomain.Duty.watch h).prim hk ha).bridge _
  · exact hk.prim_duty ha (fit.work_price hv.loan)

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma axis_fee (i) : MovingDomain.Duty hk.ok w (f.axis i) (H^2) := by
  rcases hw with rfl | rfl
  · exact ((fit.axis i).bridge _).mono (by trop [fit.one_lt])
  · rw [sq]
    refine ⟨(fit.axis i).bill.mono (by trop [fit.one_lt]), ?_⟩
    rintro _ rfl
    exact (fit.grad.bill.mulVec (fit.axis i).bill).congr (fun _ hp => fit.axis_evolution _ hp _)

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma normal_fee : MovingDomain.Duty hk.ok w f.normal (H^2) := by
  rcases hw with rfl | rfl
  · exact (fit.normal.bridge _).mono (by trop [fit.one_lt])
  · rw [sq]
    refine ⟨fit.normal.bill.mono (by trop [fit.one_lt]), ?_⟩
    rintro _ rfl
    exact (fit.grad.bill.transpose.mulVec fit.normal.bill).neg.congr
      (fun _ hp => fit.normal_evolution _ hp)

include ha in
lemma clean_fee (hv : MovingDomain.Duty hk.ok w V A) :
    MovingDomain.Duty hk.ok w (f.clean V a) (A * H) := by
  unfold clean
  simp only [div_eq_mul_inv]
  jets [fit.push_fee hk ha hw hv]
  trop [fit.one_lt, hv.nonneg]

lemma patch_fee (hv : MovingDomain.Duty hk.ok w V A)
    {b : Option 𝓡} (hb : ∀ a ∈ b, a ∈ k.time.dom) :
    MovingDomain.Duty hk.ok w (f.patch V b) (A * H^30) := by
  have n := fit.normal_fee hk hw
  have nn : MovingDomain.Duty hk.ok w f.nn (H^4) := (n.vecMulVec n).mono (by trop [fit.one_lt])
  have qi : MovingDomain.Duty hk.ok w (fun p => (f.q p)⁻¹) (H^6) :=
    ((n.dot n).inv (fun _ hp => fit.q_ne hp) fit.dual).mono (by trop [fit.one_lt])
  have t : MovingDomain.Duty hk.ok w (f.trim V) (A * H^10) := by
    unfold trim
    jets
    trop [fit.one_lt, hv.nonneg]
  cases b with
  | none => exact t.mono (by trop [fit.one_lt, hv.nonneg])
  | some a =>
    have d := fit.push_fee hk (hb a rfl) hw (qi.smul t)
    exact (t.sub (d.smul nn)).mono (by trop [fit.one_lt, hv.nonneg])

lemma raw_fees (hv : MovingDomain.Duty hk.ok w V A) :
    MovingDomain.Duty hk.ok w (f.top V)
      (A * H^70) ∧ MovingDomain.Duty hk.ok w (f.side V) (A * H^70) := by
  have n := fit.normal_fee hk hw
  have x := fit.axis_fee hk hw
  have peg (i j) (h : i ≠ j) : MovingDomain.Duty hk.ok w (f.peg i j) (H^12) := by
    have y := n.cross (x j)
    exact ((((x i).dot y).inv (fit.transverse i j h) (fit.angle i j h)).smul y).mono
      (by trop [fit.one_lt])
  have t : MovingDomain.Duty hk.ok w (f.top V) (A * H^30) := by
    unfold top
    jets [peg 1 2 (by decide), peg 0 2 (by decide), x 1, x 0]
    trop [fit.one_lt, hv.nonneg]
  have r := (hv.sub t).mulVec (x 0)
  change MovingDomain.Duty _ _ (f.rest V) _ at r
  refine ⟨t.mono (by trop [fit.one_lt, hv.nonneg]), ?_⟩
  unfold side
  jets [peg 0 1 (by decide), x 0]
  trop [fit.one_lt, hv.nonneg]

lemma split_fee (hv : MovingDomain.Duty hk.ok w V A)
    {b : Option 𝓡} (hb : ∀ a ∈ b, a ∈ k.time.dom) (i) :
    MovingDomain.Duty hk.ok w (f.split V b i) (A * H^100) := by
  obtain ⟨t, s⟩ := fit.raw_fees hk hw hv
  rw [show A * H^100 = A * H^70 * H^30 by rw [mul_assoc, ← pow_add]]
  exact f.pieces V (fun U => MovingDomain.Duty hk.ok w U _)
    (fun x y => (x.sub y).mono (max_le le_rfl le_rfl)) b
    (hv.mono (by trop [fit.one_lt, hv.nonneg]))
    (fit.patch_fee hk hw t hb) (fit.patch_fee hk hw s hb) i

end
end Fit

/-! ### Exact energy balance -/

def Balanced (f : Fan X) (k : Run X) (V : 𝓡 × X → AsymptoticMatrix3) : Prop :=
  ∀ p ∈ k.sheet.dom, HasDerivAt (fun t => (V (t, p.2)).trace) (-f.work V p) p.1

omit [NormedSpace 𝓡 X] [FiniteDimensional 𝓡 X] in
lemma Balanced.sub {U} (h : f.Balanced k U) (j : f.Balanced k V) :
    f.Balanced k (fun p => U p - V p) := by
  intro p hp
  have d := (h p hp).sub (j p hp)
  simp only [trace_sub, work, mul_sub, neg_sub]
  rw [← neg_sub_neg]
  exact d

include hk hp in
omit [FiniteDimensional 𝓡 X] in
lemma Balanced.bill (h : f.Balanced k V) :
    Stroke.bill k.time.dom (fun t => f.grad (t, p.2)) (fun t => V (t, p.2)) p.1 = 0 := by
  have e := (h p hp).hasDerivWithinAt.derivWithin (hk.time.open_dom.uniqueDiffOn _ hp.1)
  change derivWithin _ _ _ + f.work V p = 0
  rw [e, neg_add_cancel]

namespace Fit
include fit hk

/-- The adjustment direction itself is balanced by the evolution of
the normal; this makes the balance correction by quadrature work. -/
lemma nn_balance : f.Balanced k f.nn := by
  intro p hp
  simp only [work, nn, trace_vecMulVec, Stroke.trace_pair_outer]
  have t := hk.tick hp (fit.normal.bill.dot fit.normal.bill)
  have h := (hk.regAt hp fit.normal.bill).cdat (1, 0)
  rw [(h.dot h).eqn, fit.normal_evolution p hp, dotProduct_comm (-_) _,
    dotProduct_neg, dotProduct_transpose_mulVec] at t
  rw [two_mul, neg_add]
  exact t

include ha

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma push_deriv (hv : MovingDomain.LineExtensionBound k.sheet V A) {p} (hp : p ∈ k.sheet.dom) :
    HasDerivAt (fun t => f.push V a (t, p.2)) (f.work V p) p.1 :=
  hk.short.prim_deriv ha (fit.work_price hv).ni hp

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma clean_balance (hv : MovingDomain.LineExtensionBound k.sheet V A) :
    f.Balanced k (f.clean V a) := by
  intro p hp
  have e : f.work (f.clean V a) p = f.work V p := by
    simp [work, clean, mul_sub, fit.trace p hp]
  rw [e]
  refine (fit.push_deriv hk ha hv hp).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  simp [clean]

/-- For traceless V, subtract the adjustment `offset(V) • nn` for exact balance.
Applying `trace' + work` to it leaves only
`offset(V)' * trace(nn) = work(V)`. -/
lemma boost_balance (hv : MovingDomain.LineExtensionBound k.sheet V A)
    (ht : ∀ p ∈ k.sheet.dom, (V p).trace = 0) :
    f.Balanced k (f.boost V a) := by
  intro p hp
  let d := f.work (fun p => (f.q p)⁻¹ • V p) p
  have l : HasDerivAt (fun t => f.offset V a (t, p.2)) d p.1 :=
    fit.push_deriv hk ha (fit.dual.smul hv) hp
  have e : f.work (f.boost V a) p =
      d * (f.nn p).trace + f.offset V a p * (-f.work f.nn p) := by
    simp only [d, work, boost, mul_sub, mul_smul_comm, trace_sub, trace_smul, smul_eq_mul,
      nn, trace_vecMulVec]
    rw [← q]
    field_simp [fit.q_ne hp]
    ring
  rw [e]
  refine (l.mul (fit.nn_balance hk p hp)).neg.congr_of_eventuallyEq ?_
  filter_upwards [hk.time.open_dom.mem_nhds hp.1] with t h
  simp [boost, ht (t, p.2) ⟨h, hp.2⟩]

lemma patch_balance (hv : MovingDomain.Duty hk.ok (landWays ways) V A) :
    f.Balanced k (f.patch V (some a)) :=
  fit.boost_balance hk ha
    (fit.patch_fee hk (.inl rfl) hv (b := none) (by simp)).loan
    (fun _ hp => fit.trace_trim hp _)

lemma split_balance (hv : MovingDomain.Duty hk.ok (landWays ways) V A) (h : f.Balanced k V) (i) :
    f.Balanced k (f.split V (some a) i) := by
  obtain ⟨t, s⟩ := fit.raw_fees hk (.inl rfl) hv
  exact f.pieces V _ (fun x y => x.sub y) _ h
    (fit.patch_balance hk ha t) (fit.patch_balance hk ha s) i

end Fit

/-! ### Causality -/

variable (f)

section

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [FiniteDimensional 𝓡 X]

lemma push_zero (h : ∀ t ∈ uIcc a p.1, V (t, p.2) = 0) : f.push V a p = 0 := by
  unfold push
  have e : EqOn (fun t => f.work V (t, p.2)) (fun _ => 0) (uIcc a p.1) :=
    fun _ ht => by simp [work, h _ ht]
  rw [intervalIntegral_congr e, intervalIntegral_const, smul_zero]

lemma raw_zero (h : V p = 0) :
    f.top V p = 0 ∧ f.side V p = 0 := by
  have t : f.top V p = 0 := by simp [top, h]
  exact ⟨t, by simp [side, rest, t, h]⟩

lemma patch_zero {b : Option 𝓡} (h : V p = 0)
    (hist : ∀ a ∈ b, ∀ t ∈ uIcc a p.1, V (t, p.2) = 0) :
    f.patch V b p = 0 := by
  have t : f.trim V p = 0 := by simp [trim, h]
  cases b with
  | none => exact t
  | some a =>
    change f.boost _ a p = 0
    rw [boost, t, offset, f.push_zero, zero_smul, sub_self]
    exact fun u hu => by simp [trim, hist a rfl u hu]

lemma split_zero {b : Option 𝓡} (h : V p = 0)
    (hist : ∀ a ∈ b, ∀ t ∈ uIcc a p.1, V (t, p.2) = 0) (i) :
    f.split V b i p = 0 :=
  f.pieces V (fun R => R p = 0)
    (fun x y => by rw [Pi.sub_apply, x, y, sub_self]) b h
    (f.patch_zero (f.raw_zero h).1
      (fun _ ha _ ht => (f.raw_zero (hist _ ha _ ht)).1))
    (f.patch_zero (f.raw_zero h).2
      (fun _ ha _ ht => (f.raw_zero (hist _ ha _ ht)).2)) i

end

include hk ha hp in
omit [FiniteDimensional 𝓡 X] in
lemma slow_zero (early : Silent k V p.2 a) (z : Silent k V p.2 p.1) (i) :
    f.split (f.clean V a) (some a) i p = 0 := by
  have hist (t) (ht : t ∈ uIcc a p.1) : V (t, p.2) = 0 := by
    have d := hk.ord.uIcc_subset ha hp.1 ht
    exact (le_max_iff.mp ht.2).elim (early _ d) (z _ d)
  have c (t) (ht : t ∈ uIcc a p.1) : f.clean V a (t, p.2) = 0 := by
    rw [clean, hist t ht,
      f.push_zero (p := (t, p.2)) (fun u hu => hist _ (uIcc_subset_uIcc_left ht hu))]
    simp
  exact f.split_zero (c _ right_mem_uIcc) (by simpa using c) i

end Fan

/-! ### Spanning results -/

section
variable {ways : Set (X → X)} {f : Fan X}
  {U : 𝓡 × X → AsymptoticMatrix3} {a : 𝓡} {H A B : ℝ}

/-- Decompose modulo isotropic stress, enforcing exact energy balance per piece. -/
public theorem spanSlow (hk : k.Good) (ha : a ∈ k.time.dom) (fit : f.Fit k ways H)
    (hv : Watch k ways U A) (hd : MovingDomain.LineExtensionBound k.sheet
      (dirDerivWithin univ (1, 0) U) B) (le : A ≤ B)
    (sym : ∀ p ∈ k.sheet.dom, (U p)ᵀ = U p)
    (zero : ∀ x ∈ k.land.dom, Silent k U x a) :
    ∃ V : Fin 3 → 𝓡 × X → AsymptoticMatrix3,
      (∀ p ∈ k.sheet.dom, BundleEq (∑ i, V i p) (U p)) ∧
      ∀ i,
        Watch k ways (V i) (A * H^1000) ∧
        MovingDomain.LineExtensionBound k.sheet (dirDerivWithin univ (1, 0) (V i)) (B * H^1000) ∧
        ∀ p ∈ k.sheet.dom,
          (Silent k U p.2 p.1 → V i p = 0) ∧
          (V i p)ᵀ = V i p ∧
          V i p *ᵥ f.axis i p = 0 ∧
          Stroke.bill k.time.dom (fun t => f.grad (t, p.2)) (fun t => V i (t, p.2)) p.1 = 0 := by
  let V := f.clean U a
  refine ⟨f.split V (some a), fun p hp => ?_, fun i => ?_⟩
  · rw [f.split_sum]
    unfold V Fan.clean
    rw [BundleEq, sub_right_comm, sub_self, zero_sub, ← neg_smul]
    exact ⟨_, rfl⟩
  · have s := fit.clean_fee hk ha (.inl rfl) (hv.bridge hk.ok)
    have t := fit.clean_fee hk ha (.inr rfl) (Timed.bridge ⟨hv.bill.mono le, hd⟩ hk.ok)
    have pos := hv.bill.nonneg
    have hb : ∀ t ∈ some a, t ∈ k.time.dom := by simpa using ha
    exact ⟨MovingDomain.Duty.watch
      ((fit.split_fee hk (.inl rfl) s hb i).mono (by trop [fit.one_lt, pos])),
      (MovingDomain.Duty.timed ((fit.split_fee hk (.inr rfl) t hb i).mono
        (by trop [fit.one_lt, pos.trans le]))).rate,
      fun p hp =>
        ⟨fun h => f.slow_zero hp hk ha (zero p.2 hp.2) h i,
         f.split_symm (by simp [Matrix.IsSymm, V, Fan.clean, sym p hp]) _ _,
         fit.split_axis hp _ _,
         (fit.split_balance hk ha s (fit.clean_balance hk ha hv.bill) i).bill hp hk⟩⟩

/-- For fast issuance, apply to amplitudes before multiplying by
waves. Completion by energy is left to the clock step. -/
public theorem spanFast (hk : k.Good) (fit : f.Fit k ways H)
    (hv : Watch k ways U A)
    (sym : ∀ p ∈ k.sheet.dom, (U p)ᵀ = U p)
    (tr : ∀ p ∈ k.sheet.dom, (U p).trace = 0) :
    ∃ V : Fin 3 → 𝓡 × X → AsymptoticMatrix3,
      (∀ p ∈ k.sheet.dom, (∑ i, V i p) = U p) ∧
      ∀ i,
        Watch k ways (V i) (A * H^1000) ∧
        ∀ p ∈ k.sheet.dom,
          (U p = 0 → V i p = 0) ∧
          (V i p)ᵀ = V i p ∧ V i p *ᵥ f.axis i p = 0 ∧ (V i p).trace = 0 := by
  refine ⟨f.split U none, fun p _ => f.split_sum .., fun i => ⟨?_, fun p hp =>
    ⟨fun h => f.split_zero h (by simp) i, f.split_symm (sym p hp) _ _,
     fit.split_axis hp _ _, fit.split_trace hp (tr p hp) i⟩⟩⟩
  exact MovingDomain.Duty.watch
    ((fit.split_fee hk (.inl rfl) (hv.bridge hk.ok) (b := none) (by simp) i).mono
    (by trop [fit.one_lt, hv.bill.nonneg]))

end

/-! ## Purchase via column control -/

variable {ways : Set (X → X)} {D : Set 𝓡} {s : X → Seat} {m : Mesh}
variable {V : 𝓡 × X → AsymptoticMatrix3} {A B R H P δ : ℝ}

/-- Reading price. -/
lemma Duty.column {ok : k.sheet.OK} {w} (hh : 1 < H)
    (hx : MovingDomain.Duty ok w (fun p => (s p.2).X p.1) (H^6))
    (hn : MovingDomain.Duty ok w (fun p => (s p.2).N p.1) (H^6))
    (hv : MovingDomain.Duty ok w V R) :
    MovingDomain.Duty ok w (column s V) (H^100 * R) := by
  unfold Orr.column Seat.read
  jets
  trop [hh, hv.nonneg]

/-- Price the discrepancy from the plane using only the off-axis component. -/
lemma Scene.slip (sc : Scene k s D) {w} (hh : 1 < H)
    (hx : MovingDomain.Duty sc.run.ok w (fun p => (s p.2).X p.1) H)
    (hn : MovingDomain.Duty sc.run.ok w (fun p => (s p.2).N p.1) H)
    (hs : ∀ p ∈ k.sheet.dom, (V p)ᵀ = V p)
    (hf : MovingDomain.Duty sc.run.ok w (offAxis s V) δ) :
    MovingDomain.Duty sc.run.ok w (fun p => (s p.2).slip p.1 (V p)) (H^6 * δ) := by
  refine Duty.congr ?_ (fun p hp =>
    Seat.slip_symm ((sc.seat _ hp.2).valid _ (sc.active hp.1)) _ (hs p hp))
  unfold offAxis at hf
  jets
  trop [hh, hf.nonneg]

/-- Mismatch on energy completion: only off-axis and debt errors are charged. -/
lemma Scene.slow (sc : Scene k s D) {a} (ha : a ∈ k.time.dom) (h : Light k a s H)
    (hv : MovingDomain.LineExtensionBound k.sheet V R)
    (hs : ∀ p ∈ k.sheet.dom, (V p)ᵀ = V p)
    (hz : ∀ x ∈ k.land.dom, Silent k V x a)
    (hf : MovingDomain.LineExtensionBound k.sheet (offAxis s V) δ)
    (hd : MovingDomain.LineExtensionBound k.sheet (deficit s k V) δ) :
    MovingDomain.LineExtensionBound k.sheet
      (fun p => V p - (s p.2).fill a (fun t => column s V (t, p.2)) 0 p.1)
      (H^12 * δ) := by
  have sl := (sc.slip h.one_lt (w := ∅)
    ⟨h.X_dir, by simp⟩ ⟨h.N, by simp⟩ hs ⟨hf, by simp⟩).loan
  have debt : MovingDomain.LineExtensionBound k.sheet (fun p =>
      (s p.2).debt k.time.dom (fun t => V (t, p.2)) p.1) (H^8 * δ) := by
    simp only [Seat.debt, div_eq_mul_inv]
    unfold deficit at hd
    jets [h.grad, h.iQ]
    trop [h.one_lt, hf.nonneg]
  -- Apply the mismatch formula with trace base value zero, pointwise at each label.
  have e (x) (hx : x ∈ k.land.dom) (t) (ht : t ∈ k.time.dom) :=
    (sc.seat x hx).mismatch sc.run.time.open_dom sc.active
      ((hv.comp (k.row hx)).reg sc.run.time) ha ht sc.run.ord
  replace e := fun x hx t ht => (congrArg trace (hz x hx a ha le_rfl)).trans
    (trace_zero _ _) ▸ e x hx t ht
  refine LineExtensionBound.congr ?_ (fun _ hp => e _ hp.2 _ hp.1)
  jets [h.Q, h.X_dir, sc.run.prim ha debt]
  trop [h.one_lt, hf.nonneg]

/-- Slow purchase, including a charge if the target is not
exactly in the plane or has an energy deficit. -/
public theorem buySlow {r : Scroll} (h : r.Green k D s m P H)
    (v : MovingDomain.LineExtensionBound k.sheet V R)
      (d : MovingDomain.LineExtensionBound k.sheet (dirDerivWithin univ (1, 0) V) R)
    (sym : ∀ p ∈ k.sheet.dom, (V p)ᵀ = V p)
    (z : ∀ x ∈ k.land.dom, Silent k V x r.a)
    (off : MovingDomain.LineExtensionBound k.sheet (offAxis s V) δ)
      (defc : MovingDomain.LineExtensionBound k.sheet (deficit s k V) δ) :
    ∃ f, r.Sale k D s m (column s V) f (r.price H (H^100 * R)) (r.error H (H^100 * R)) ∧
      MovingDomain.LineExtensionBound k.sheet (rise s m (fun _ => r.beats) f - V)
        (H^1000 * max (‖r.delay‖ * R) δ) := by
  -- Slow: time the column and combine delivery error with mismatch.
  have hh := h.old.one_lt
  have t := MovingDomain.Duty.timed (Duty.column hh ((h.old.timedX h.stage).bridge h.run.ok)
    ((h.old.timedN h.stage).bridge _) (Timed.bridge ⟨v, d⟩ _))

  obtain ⟨f, sale⟩ := h.sell t.bill t.rate (fun x hx u hu hl => by
    simp [column, z x hx u hu hl, Seat.read_zero])
  have bound := h.stage.slow h.start h.old v sym z off defc
  refine ⟨f, sale, ((sale.error.sub bound).mono ?_).congr
    (fun _ _ => (sub_sub_sub_cancel_right ..).symm)⟩
  unfold Scroll.error
  trop [hh, off.nonneg, v.nonneg]

/-! ### Pulse response through sharp width -/

structure Reach (k : Run X) (w h a : 𝓡) (H : ℝ) : Prop where
  run : k.Good
  start : a ∈ k.time.dom
  old : 1 < H
  tall : ∀ t ∈ k.time.dom, ∀ v, ‖v‖ ≤ H⁻¹ → v ∈ k.time.dir t
  width : 0 < w
  high : ‖w‖ ≤ ‖h‖
  low : ‖h‖ ≤ H⁻¹

namespace Reach

variable {w h a e g : 𝓡} (hr : Reach k w h a H)
include hr

section

omit [FiniteDimensional 𝓡 X]

lemma zero : brim w |0| := fun _ j =>
  (abs_zero.trans_lt hr.width).trans (Saw.brim_self hr.width _ j)

lemma slim_hi {v} (hv : brim w |v|) : ‖v‖ ≤ ‖h‖ :=
  (norm_le_norm_of_abs_le_abs (abs_abs v).symm.le).trans
    ((Saw.brim_norm (abs_nonneg v) hv).trans hr.high)

lemma slim_dir {t} (ht : t ∈ k.time.dom) :
    (k.slim w).time.dir t ⊆ k.time.dir t :=
  fun _ hv => hr.tall t ht _ ((hr.slim_hi hv).trans hr.low)

lemma slim_sub : (k.slim w).sheet.Sub k.sheet :=
  ⟨fun _ hp => hp, fun hp _ hv => hv.imp_left fun h => ⟨h.1, hr.slim_dir hp.1 h.2⟩⟩

lemma slim : (k.slim w).Good := by
  refine ⟨⟨hr.run.time.open_dom, fun _ => hr.zero, ?_, ?_⟩,
    hr.run.land, hr.run.ord, hr.run.diameter,
    fun _ ht _ hv => hr.run.widths _ ht _ (hr.slim_dir ht hv)⟩
  · exact fun ht hv _ hu => ⟨(hr.run.time.move ht (hr.slim_dir ht hv) _ hu).1, rfl⟩
  · have hm : brim w |w| := by rw [abs_of_pos hr.width]; exact Saw.brim_self hr.width
    refine top_unique (fun z _ => ?_)
    rw [← div_mul_cancel₀ z hr.width.ne']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (fun _ _ => hm))

end

variable {F : 𝓡 → 𝓡} (hf : Crest w h e g F A)
include hf

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
/-- The crest has the same price through the slightly extended width:
rescaling by a factor of standard part ≤ 1 in absolute value maps disk to disk. -/
lemma fee : MovingDomain.LineExtensionBound (k.slim w).sheet (fun p => F p.1) A := by
  apply LineExtensionBound.comp _ (k.slim w).clock
  refine LineExtensionBound.mk' hf.fee.nonneg
    (hf.fee.ni.mono (subset_univ _)) (fun t v ray => ?_)
  have hv := ray.dir.elim id (fun eq => eq.symm ▸ hr.zero)
  have b : MovingDomain.Ray (band w) t w :=
    ⟨.inl ((abs_of_pos hr.width).le), fun _ _ => trivial⟩
  let c := v / w
  refine ((hf.fee.fare b).fare_comp (g := fun x => x * c)
    (Hol.affine 0 c MovingDomain.disk)
    (fun z hz => ?_) (by simp)).congr (fun _ _ => ?_)
  · simp only [zero_add, MovingDomain.mem_disk, cabs_mul,
      cabs_ofReal, c, abs_div, abs_of_pos hr.width,
      ← mul_div_assoc]
    obtain ⟨d, hd, bd⟩ := MovingDomain.mem_disk.mp hz
    obtain ⟨r, lo, hi⟩ := exists_between (max_lt hd zero_lt_one)
    refine Saw.fraction hr.width hv ⟨(le_max_right ..).trans_lt lo, hi⟩ ?_
    rw [abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_right (bd.trans
      (fixed_le.mpr ((le_max_left ..).trans lo.le))) (abs_nonneg _)
  · simp only [smul_eq_mul, c, mul_assoc, div_mul_cancel₀ _ hr.width.ne']

variable {f : 𝓡 × X → 𝓡}

omit hf in
/-- Time derivative off a tall run. -/
lemma rate (hv : MovingDomain.LineExtensionBound k.sheet f B) :
    MovingDomain.LineExtensionBound (k.slim w).sheet (dirDerivWithin univ (1, 0) f) (B * H) := by
  refine (hv.dirDerivWithin_price hr.run.ok
    (by trop [hr.old]) (fun c hc _ hp => .inl ?_)).restrict hr.slim_sub
  simpa using hr.tall _ hp.1 c (by trop [hr.old, hc])

lemma prim (hv : MovingDomain.LineExtensionBound k.sheet f B) :
    MovingDomain.LineExtensionBound (k.slim w).sheet
      (fun p => intervalIntegral a p.1 fun t => F t * f (t, p.2))
      (A * ‖h‖ * (B * H)) := by
  have i := hf.primitive hr.slim hr.start (hr.fee hf) (fun _ _ _ hv => hr.slim_hi hv)
  exact hr.slim.parts hr.start (hf.fee.ni.mono (subset_univ _)) i
    ⟨(hv.restrict hr.slim_sub).mono (by trop [hr.old, hv.nonneg]), hr.rate hv⟩

lemma watch : MovingDomain.Duty hr.slim.ok (landWays ways) (fun p => F p.1) A := by
  refine ⟨hr.fee hf, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact ((LineExtensionBound.zero _).mono hf.fee.nonneg).congr (fun p hp =>
    (hr.slim.dirDerivWithin_place hp (hr.fee hf) _).trans (dirDerivWithin_const (F p.1) _))

omit hf [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] in
lemma narrow {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {Y₀ : ℕ → Type} [Model Y Y₀] {g : 𝓡 × X → Y}
    (hg : MovingDomain.Duty hr.run.ok (landWays ways) g B) :
    MovingDomain.Duty hr.slim.ok (landWays ways) g B :=
  ⟨hg.loan.restrict hr.slim_sub, fun _ hv => (hg.rate _ hv).restrict hr.slim_sub⟩

/-- If f (with specified label derivatives) is priced through the taller widths,
integrating `F * f` against time gives a small primitive. Use IBP against small
primitive of F, also after commuting spatial differentiation. -/
lemma surge (hv : MovingDomain.Duty hr.run.ok (landWays ways) f B) :
    MovingDomain.Duty hr.slim.ok (landWays ways)
      (fun p => intervalIntegral a p.1 fun t => F t * f (t, p.2))
      (A * ‖h‖ * (B * H)) := by
  refine ⟨hr.prim hf hv.loan, ?_⟩
  rintro _ ⟨v, hv', rfl⟩
  have u := hr.fee hf
  have g := (hr.narrow hv).loan
  refine (hr.prim hf ((MovingDomain.Duty.watch hv).space v hv')).congr (fun p hp =>
    (hr.slim.prim_place hr.start hp (u.mul g) _).trans (intervalIntegral_congr (fun t ht => ?_)))
  have m : (t, p.2) ∈ (k.slim w).sheet.dom :=
    ⟨hr.run.ord.uIcc_subset hr.start hp.1 ht, hp.2⟩
  have e := ((hr.slim.regAt m u).cdat (0, v p.2)).mul ((hr.slim.regAt m g).cdat _)
  rw [e.eqn, hr.slim.dirDerivWithin_place m u]
  dsimp only
  rw [dirDerivWithin_const, zero_mul, zero_add]

end Reach

/-- Error formula for buying a traceless amplitude with a pulse. -/
lemma Seat.fast (s : Seat) (a t : 𝓡) (U : 𝓡 → AsymptoticMatrix3) (ht : (U t).trace = 0)
    (F : 𝓡 → 𝓡) :
    s.fill a (fun u => F u • s.read u (U u)) 0 t - F t • U t =
      ((s.shape t).Q * intervalIntegral a t (fun u => F u * s.duct u (s.read u (U u)))) •
          vecMulVec (s.X t) (s.X t) - F t • s.slip t (U t) := by
  rw [slip, smul_sub, ← tensor_smul, ht, smul_zero,
    eq_sub_iff_add_eq, ← add_sub_assoc, sub_add_cancel,
    Seat.fill, zero_div, zero_add, tensor_change, sub_zero]
  simp only [Seat.duct_smul, smul_eq_mul]

variable {r : Song X}

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma song_reach (h : r.Green k D s m P H) (ne : k.land.dom.Nonempty) :
    Reach k r.w r.h r.a H := by
  obtain ⟨x, hx⟩ := ne
  have st := h.shape x hx
  have hi : ‖r.h‖ < H⁻¹ ^ 1000 := st.higher
  have fa : ‖r.w‖ < ‖r.h‖ ^ 4 := st.fast
  exact ⟨h.run, h.start, h.old.one_lt, h.tall, st.width_pos,
    by trop [st.one_lt, hi, fa], by trop [st.one_lt, hi]⟩

omit [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] in
lemma empty_watch (h : ¬ k.land.dom.Nonempty) (hp : 0 ≤ A) :
    Watch k ways V A :=
  have j (g : 𝓡 × X → AsymptoticMatrix3) : MovingDomain.LineExtensionBound k.sheet g A :=
    ((LineExtensionBound.zero _).mono hp).congr (fun _ hp => (h ⟨_, hp.2⟩).elim)
  ⟨j V, fun _ _ => j _⟩

/-- Fast purchase. To also pay for derivatives of
the error, provide label derivative prices (`Watch`).
Otherwise just take `ways` empty. -/
public theorem buyFast {e g : 𝓡} {wave : 𝓡 → 𝓡}
    (h : r.Green k D s m P H) (hf : Crest r.w r.h e g wave A)
    (he : r.a < e) (leg : e ≤ g) (gb : g < r.b)
    (le : H⁻¹ ≤ ‖e - r.a‖) (lg : H⁻¹ ≤ ‖g - r.b‖)
    (hv : Watch k ways V B)
    (grad : Watch k ways (fun p => (s p.2).grad p.1) H)
    (x : Watch k ways (fun p => (s p.2).X p.1) H)
    (n : Watch k ways (fun p => (s p.2).N p.1) H)
    (q : Watch k ways (fun p => ((s p.2).shape p.1).Q) H)
    (sym : ∀ p ∈ k.sheet.dom, (V p)ᵀ = V p)
    (tr : ∀ p ∈ k.sheet.dom, (V p).trace = 0)
    (off : Watch k ways (offAxis s V) δ) :
    ∃ f, r.Sale k D s m e g wave (column s V) f (r.price (A * (H^100 * B))) ∧
      Watch (k.slim r.w) ways
        (fun p => rise s m (fun x => (r.atLabel x).beats) f p - wave p.1 • V p)
        (H^1000 * A * max (‖r.h‖ * B) δ) := by
  have hh := h.old.one_lt
  -- Fast: exact column control.
  have hx := x.bridge h.run.ok
  have hn := n.bridge h.run.ok
  have hq := q.bridge h.run.ok
  have hc := Duty.column hh (hx.mono (by trop [hh])) (hn.mono (by trop [hh])) (hv.bridge _)
  obtain ⟨f, sale⟩ := h.sell hf he leg gb le lg hc.loan
  have ha := hf.fee.nonneg
  have hb := hv.bill.nonneg
  have hd := off.bill.nonneg
  refine ⟨f, sale, ?_⟩
  by_cases emp : ¬ k.land.dom.Nonempty
  · exact empty_watch (k := k.slim r.w) emp (by trop [ha, hb, hd, hh])

  have hr := song_reach h (not_not.mp emp)
  have sl := hr.narrow (h.stage.slip hh hx hn sym (off.bridge _))

  -- Integrate the pulse times the source. Source prices extend through taller widths.
  have source : MovingDomain.Duty h.run.ok (landWays ways)
      (fun p => (s p.2).duct p.1 (column s V p)) (H^110 * B) := by
    have hi := hq.inv (fun _ hp => ((h.scene _ hp.2).Q_pos (h.active hp.1)).ne') h.old.iQ
    simp only [Seat.duct, Seat.tensor, div_eq_mul_inv]
    jets [grad.bridge h.run.ok]
    trop [hh, hb]
  have sg := hr.surge hf source

  -- Apply the error formula to finish.
  apply MovingDomain.Duty.watch (ok := hr.slim.ok)
  refine Duty.congr ?_
    (fun p hp => (congrArg (· - wave p.1 • V p) (sale.exact _ hp.2 _ hp.1)).trans
    ((s p.2).fast r.a p.1 (fun t => V (t, p.2)) (tr p hp) wave))
  have sx := hr.narrow hx
  exact ((((hr.narrow hq).mul sg).smul (sx.vecMulVec sx)).sub ((hr.watch hf).smul sl)).mono
    (by trop [ha, hb, hd, hh])

end

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
