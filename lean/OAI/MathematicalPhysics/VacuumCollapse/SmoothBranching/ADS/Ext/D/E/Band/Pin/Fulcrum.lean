module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# The E radial pin: symbol

ADS `dann`, axial reduction; F.D9–10. As elsewhere, we'll be doing
the radial integration in pocket coordinates. We can work on
Cartesian matrix components, in particular avoiding differentiating
the converted components. Here is our choice of gauge when varying
the soft metric: pin the normal components of the **second radial
derivative**. We use the non-characteristic symbol in the tangential
block, and get the other density components by divergence recovery.

Here is the pointwise algebra we need. The wave symbol algebra
also serves for our slicing. Complex fields for convenience.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZMove

open ZoomCalc
open scoped Matrix

variable [Zoom]

abbrev V := Fin 4 → KC

/-- Gradient and slice vector for the radial symbol. -/
structure Fulcrum where
  c : V
  n : V

namespace Fulcrum

variable (b : Fulcrum)

def pin : KM →ₗ[KC] KM :=
  (SW.lin_cut b.c b.n).mk'

def test : KM →ₗ[KC] KM :=
  (SW.lin_test b.c b.n).mk'

def seesaw (g : KM) (r : KC) : KM →ₗ[KC] KM :=
  (SW.lin_virtual g b.c b.n r).mk'

def impulse (g : KM) (μ : KC) : KM →ₗ[KC] KM :=
  b.seesaw g ((-μ)⁻¹ * (SW.sq g⁻¹ b.c)⁻¹)

structure Right (g : KM) (μ : KC) : Prop extends SW.Setup g g⁻¹ b.c b.n where
  sq : SW.sq g⁻¹ b.c ≠ 0
  mu : μ ≠ 0

section

variable [SW.Theory] {b} {g : KM} {μ : KC}

theorem Right.impulse_symbol (h : b.Right g μ) {y : KM} (hy : y.IsSymm) :
    b.impulse g μ (-μ • EE.symbol g g⁻¹ b.c y) = b.pin y := by
  rw [map_smul]
  change -μ • ((-μ)⁻¹ * (SW.sq g⁻¹ b.c)⁻¹) • SW.virtualTop g b.c b.n
    (EE.symbol g g⁻¹ b.c y) = _
  rw [SW.Theory.virtualTop_symbol h.toSetup hy]
  simp only [smul_smul, mul_assoc, inv_mul_cancel₀ h.sq, mul_one,
    mul_inv_cancel₀ (neg_ne_zero.mpr h.mu), one_smul]
  rfl

theorem Right.symbol_impulse (h : b.Right g μ) (f : KM) :
    -μ • EE.symbol g g⁻¹ b.c (b.impulse g μ f) = b.test f := by
  change -μ • EE.symbol g g⁻¹ b.c
    (((-μ)⁻¹ * (SW.sq g⁻¹ b.c)⁻¹) • SW.virtualTop g b.c b.n f) = _
  rw [(EE.symbol_linear ..).map_smul, SW.Theory.symbol_virtualTop h.toSetup]
  simp only [smul_smul, mul_assoc, inv_mul_cancel₀ h.sq, mul_one,
    mul_inv_cancel₀ (neg_ne_zero.mpr h.mu), one_smul]
  rfl

theorem slice_pin (h : b.c ⬝ᵥ b.n = 1) (y : KM) : SW.Slice b.n (b.pin y) :=
  SW.Theory.slice_cut h y

theorem pin_slice {y : KM} (h : SW.Slice b.n y) : b.pin y = y :=
  SW.Theory.cut_slice _ h

theorem slice_impulse (h : b.c ⬝ᵥ b.n = 1) (g : KM) (μ : KC) (f : KM) :
    SW.Slice b.n (b.impulse g μ f) :=
  SW.Theory.slice_virtual h ..

theorem Right.fixed (h : b.Right g μ) {z f : KM}
    (e : z = b.pin z - b.impulse g μ f) : SW.Slice b.n z ∧ b.test f = 0 := by
  have hz : SW.Slice b.n z := by
    rw [e]
    exact (slice_pin h.gauge z).sub (slice_impulse h.gauge ..)
  refine ⟨hz, ?_⟩
  rw [pin_slice hz, eq_comm, sub_eq_self] at e
  rw [← h.symbol_impulse, e, (EE.symbol_linear ..).map_zero, smul_zero]

end

/-! ## Price -/

structure Paid (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  c : Price (-d) b.c
  n : Price (-d) b.n

section Price
variable {b} {d p : ℝ} {f g : KM}

private theorem price_half : Price 0 (EE.half : KC) := by
  rw [EE.half, map_inv₀, map_ofNat]
  zprice []

private theorem price_symm (h : Price p f) : Price p (SW.symm f) := by
  unfold SW.symm
  zprice [h, price_half]

private theorem price_pair (hf : Price p f) (hg : Price d g) :
    Price (p + d) (EE.pair f g) :=
  Price.sum fun i _ => Price.sum fun j _ => (hf i j).mul (hg i j)

private theorem price_proj (h : b.Paid d) : Price (-(2*d)) (SW.proj b.c b.n) := by
  have H : Price (-d + -d) (Matrix.vecMulVec b.n b.c) :=
    fun i j => (h.n i).mul (h.c j)
  unfold SW.proj
  zprice [H, h.nonneg]

theorem Paid.pin (h : b.Paid d) (hf : Price p f) : Price (p - 4*d) (b.pin f) := by
  change Price _ (SW.cut b.c b.n f)
  unfold SW.cut
  zprice [price_proj h, price_symm hf]

theorem Paid.test (h : b.Paid d) (hf : Price p f) : Price (p - 4*d) (b.test f) := by
  change Price _ (SW.test b.c b.n f)
  unfold SW.test
  zprice [price_proj h, price_symm hf]

structure Gentle (b : Fulcrum) (d : ℝ) (g : KM) (μ : KC) : Prop
    extends b.Paid d, b.Right g μ where
  feeG : Price (-d) g
  u : Price (-d) g⁻¹
  feeMu : Price (-d) μ
  lowMu : Low d μ
  lowSq : Low d (SW.sq g⁻¹ b.c)

variable {μ : KC}

theorem Gentle.impulse_test (h : b.Gentle d g μ) (hf : Price p (b.test f)) :
    Price (p - 8*d) (b.impulse g μ f) := by
  have H : Price (p - 2*d) (EE.raise g (b.test f) -
      (EE.half * EE.pair g (b.test f)) • g) := by
    unfold EE.raise
    zprice [hf, h.feeG, price_pair h.feeG hf, price_half]
  have K : Price (p - 2*d - 4*d) (SW.virtualTop g b.c b.n f) :=
    h.toPaid.pin H
  change Price _ (((-μ)⁻¹ * (SW.sq g⁻¹ b.c)⁻¹) • SW.virtualTop g b.c b.n f)
  zprice [K, h.lowMu, h.lowSq]

theorem Gentle.impulse (h : b.Gentle d g μ) (hf : Price p f) :
    Price (p - 12*d) (b.impulse g μ f) := by
  zprice [h.impulse_test (h.toPaid.test hf)]

theorem Paid.assemble [SW.Theory] (h : b.Paid d)
    (hs : f.IsSymm) (hT : Price p (b.test f)) (hN : Price p (f *ᵥ b.c)) :
    Price (p - 3*d) f := by
  rw [← SW.Theory.test_decomp b.c b.n _ hs]
  refine Price.add ?_ ?_
  · change Price _ (b.test f)
    zprice [hT, h.nonneg]
  have H : Price (p - 2*d) (f *ᵥ b.c - (EE.half * SW.sq f b.c) • b.n) := by
    unfold SW.sq
    zprice [hN, h.c, h.n, price_half, h.nonneg]
  generalize f *ᵥ b.c - _ = v at H ⊢
  intro i j
  change Price _ (b.n i * v j + v i * b.n j)
  zprice [h.n, H]

private def bound (hd : 0 ≤ d) : EE.Rel KC KC where
  r k a _ := Price (-(k * d)) a
  mono h e := h.mono (neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast e) hd))
  add x y := x.add y
  mul x y := by rw [Nat.cast_add, add_mul, neg_add]; exact x.mul y
  neg x := x.neg
  zero := by zprice []
  one := by zprice []
  half := by zprice [price_half]

variable {dg : Fin 4 → KM} {ddg : Fin 4 → Fin 4 → KM}
variable {z : KM} {dz : Fin 4 → KM} {ddz : Fin 4 → Fin 4 → KM} {Λ : KC}

private theorem Gentle.lin1 (h : b.Gentle d g μ) (hΛ : Price (-d) Λ)
    (hg : Price (-d) dg) (hgg : Price (-d) ddg)
    (hz : Price (-d) z) (hdz : Price (-d) dz) (hddz : Price (-d) ddz) :
    Price (-(11*d)) (EE.linDensity Λ μ g g⁻¹ dg ddg z dz ddz) := by
  have r := (bound h.nonneg).linDensity (p := 1)
    (Λ' := 0) (μ' := 0) (g' := 0) (u' := 0) (dg' := 0) (ddg' := 0)
    (h' := 0) (dh' := 0) (ddh' := 0)
    (Λ := Λ) (μ := μ) (g := g) (u := g⁻¹) (dg := dg) (ddg := ddg)
    (h := z) (dh := dz) (ddh := ddz)
  simp only [EE.Rel.mat, bound, mul_one, Nat.cast_one, Nat.cast_ofNat, one_mul] at r
  exact r hΛ h.feeMu h.feeG h.u hg hgg hz hdz hddz

private theorem Gentle.lin (h : b.Gentle d g μ) (hΛ : Price (-d) Λ)
    (hg : Price (-d) dg) (hgg : Price (-d) ddg)
    (hz : Price p z) (hdz : Price p dz) (hddz : Price p ddz) :
    Price (p - 11*d) (EE.linDensity Λ μ g g⁻¹ dg ddg z dz ddz) := by
  let q : KC := KC.ofK (mon (-p))
  have e : ExactPrice (-p) q := by unfold q; zprice []
  have H := h.lin1 (z := q • z) (dz := q • dz) (ddz := q • ddz) hΛ hg hgg
    (by zprice [h.nonneg, e, hz])
    (by zprice [h.nonneg, e, hdz])
    (by zprice [h.nonneg, e, hddz])
  rw [(EE.linDensity_linear ..).smul] at H
  zprice [e, H]

/-- Principal radial inversion gain. The hypotheses ask for an approximation
of the second jet by a pure-normal second jet, with error priced like
the other two jets. -/
theorem Gentle.principal [SW.Theory]
    (h : b.Gentle d g μ) (hΛ : Price (-d) Λ)
    (hg : Price (-d) dg) (hgg : Price (-d) ddg) {y : KM} (hy : y.IsSymm)
    (hz : Price p z) (hdz : Price p dz)
    (hddz : Price p (fun i j => ddz i j - (b.c i * b.c j) • y)) :
    Price (p - 23*d)
      (b.pin y - b.impulse g μ (EE.linDensity Λ μ g g⁻¹ dg ddg z dz ddz)) := by
  have H := h.lin (ddz := ddz + EE.plane b.c y) hΛ hg hgg hz hdz (by
    simpa only [EE.plane, Pi.add_def, neg_smul, sub_eq_add_neg] using hddz)
  rw [← add_zero z, ← add_zero dz,
    (EE.linDensity_linear ..).add, EE.linDensity_plane _ _ _ h.g_symm.inv _ _ _ hy] at H
  rw [← h.toRight.impulse_symbol hy, neg_smul, ← map_sub, sub_eq_add_neg (-_), ← neg_add_rev]
  rw [show p - 23*d = p - 11*d - 12*d by ring]
  exact h.impulse H.neg

end Price

/-! ## Regularity -/

section Move
variable {a : K → Fulcrum} {g y : K → KM} {r : K → KC}

private theorem proj_arc (hc : Arc (fun x => (a x).c)) (hn : Arc (fun x => (a x).n)) :
    Arc (fun x => SW.proj (a x).c (a x).n) := by
  unfold SW.proj Matrix.vecMulVec
  zmove [hc, hn]

theorem pin_arc (hc : Arc (fun x => (a x).c)) (hn : Arc (fun x => (a x).n))
    (hy : Arc y) : Arc (fun x => (a x).pin (y x)) := by
  change Arc (fun x => SW.cut (a x).c (a x).n (y x))
  unfold SW.cut SW.symm
  zmove [proj_arc hc hn, hy]

theorem test_arc (hc : Arc (fun x => (a x).c)) (hn : Arc (fun x => (a x).n))
    (hy : Arc y) : Arc (fun x => (a x).test (y x)) := by
  change Arc (fun x => SW.test (a x).c (a x).n (y x))
  unfold SW.test SW.symm
  zmove [proj_arc hc hn, hy]

theorem seesaw_arc (hc : Arc (fun x => (a x).c)) (hn : Arc (fun x => (a x).n))
    (hg : Arc g) (hr : Arc r) (hy : Arc y) :
    Arc (fun x => (a x).seesaw (g x) (r x) (y x)) := by
  let z x := (a x).test (y x)
  have hz : Arc z := test_arc hc hn hy
  let t x := EE.raise (g x) (z x) - (EE.half * EE.pair (g x) (z x)) • g x
  have ht : Arc t := by
    unfold t EE.raise EE.pair
    zmove [hg, hz]
  change Arc (fun x => r x • (a x).pin (t x))
  zmove [hr, pin_arc hc hn ht]

end Move

section Lift
variable {A R : Type} [Reps A R] {U : Set A} {a : A → Fulcrum}
  {g y : A → KM} {r : A → KC}

theorem pin_lifts (hc : LiftsOn (fun x => (a x).c) U) (hn : LiftsOn (fun x => (a x).n) U)
    (hy : LiftsOn y U) : LiftsOn (fun x => (a x).pin (y x)) U := by
  change LiftsOn (fun x => SW.cut (a x).c (a x).n (y x)) U
  unfold SW.cut SW.proj SW.symm Matrix.vecMulVec
  zmove [hc, hn, hy]

theorem seesaw_lifts (hc : LiftsOn (fun x => (a x).c) U) (hn : LiftsOn (fun x => (a x).n) U)
    (hg : LiftsOn g U) (hr : LiftsOn r U) (hy : LiftsOn y U) :
    LiftsOn (fun x => (a x).seesaw (g x) (r x) (y x)) U := by
  let z x := (a x).test (y x)
  have hz : LiftsOn z U := by
    change LiftsOn (fun x => SW.test (a x).c (a x).n (y x)) U
    unfold SW.test SW.proj SW.symm Matrix.vecMulVec
    zmove [hc, hn, hy]
  let t x := EE.raise (g x) (z x) - (EE.half * EE.pair (g x) (z x)) • g x
  have ht : LiftsOn t U := by
    unfold t EE.raise EE.pair
    zmove [hg, hz]
  change LiftsOn (fun x => r x • (a x).pin (t x)) U
  zmove [hr, pin_lifts hc hn ht]

end Lift

/-! ## Equivariance -/

section Rotation
variable {R : KM} {a b : Fulcrum}

private def turn (R : KM) (f : KM) : KM := R * f * Rᵀ

private theorem turn_mul (h : Rᵀ * R = 1) (f g : KM) :
    turn R (f*g) = turn R f * turn R g := by
  simp only [turn, Matrix.mul_assoc, show ∀ x, Rᵀ * (R * x) = x from
    fun x => by rw [← Matrix.mul_assoc, h, Matrix.one_mul]]

private theorem turn_t (R f : KM) : turn R fᵀ = (turn R f)ᵀ := by
  simp [turn, Matrix.mul_assoc]

private theorem turn_smul (R f : KM) (u : KC) : turn R (u • f) = u • turn R f := by
  rw [turn, turn, mul_smul_comm, smul_mul_assoc]

private theorem turn_symm (R f : KM) : turn R (SW.symm f) = SW.symm (turn R f) := by
  rw [SW.symm, SW.symm, turn_smul, ← turn_t]
  simp only [turn, mul_add, add_mul]

private theorem turn_pair (h : Rᵀ * R = 1) (f g : KM) :
    EE.pair (turn R f) (turn R g) = EE.pair f g := by
  have pair (x y : KM) : EE.pair x y = (x * yᵀ).trace := rfl
  rw [pair, ← turn_t, ← turn_mul h, turn, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    h, Matrix.one_mul, pair]

structure Turn (a b : Fulcrum) (R : KM) : Prop where
  ortho : Rᵀ * R = 1
  c : R *ᵥ a.c = b.c
  n : R *ᵥ a.n = b.n

private theorem Turn.proj (h : a.Turn b R) :
    turn R (SW.proj a.c a.n) = SW.proj b.c b.n := by
  rw [turn, SW.proj, mul_sub, mul_one, sub_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose, h.c, h.n,
    mul_eq_one_comm.mp h.ortho]
  rfl

private theorem Turn.cut (h : a.Turn b R) (f : KM) :
    turn R (SW.cut a.c a.n f) = SW.cut b.c b.n (turn R f) := by
  rw [SW.cut, turn_mul h.ortho, turn_mul h.ortho, turn_symm, turn_t, h.proj]
  rfl

theorem Turn.pin (h : a.Turn b R) (f : KM) :
    R * a.pin f * Rᵀ = b.pin (R*f*Rᵀ) :=
  h.cut f

private theorem Turn.test (h : a.Turn b R) (f : KM) :
    turn R (SW.test a.c a.n f) = SW.test b.c b.n (turn R f) := by
  rw [SW.test, turn_mul h.ortho, turn_mul h.ortho, turn_symm, turn_t, h.proj]
  rfl

private theorem Turn.virt (h : a.Turn b R) (f g : KM) (r : KC) :
    turn R (SW.virtual g a.c a.n r f) = SW.virtual (turn R g) b.c b.n r (turn R f) := by
  have sub (f g : KM) : turn R (f-g) = turn R f - turn R g := by
    simp only [turn, mul_sub, sub_mul]
  simp only [SW.virtual, SW.virtualTop, EE.raise, turn_smul, h.cut, sub, turn_mul h.ortho,
    ← h.test, turn_pair h.ortho]

private theorem Turn.sq (h : a.Turn b R) (f : KM) :
    SW.sq (turn R f)⁻¹ b.c = SW.sq f⁻¹ a.c := by
  have iR : R⁻¹ = Rᵀ := Matrix.inv_eq_left_inv h.ortho
  have it : Rᵀ⁻¹ = R := Matrix.inv_eq_right_inv h.ortho
  rw [← h.c, turn, Matrix.mul_inv_rev, Matrix.mul_inv_rev, iR, it,
    SW.sq, SW.sq, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    h.ortho, Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h.ortho, Matrix.one_mulVec]

theorem Turn.impulse (h : a.Turn b R) (f g : KM) (μ : KC) :
    R * a.impulse g μ f * Rᵀ = b.impulse (R*g*Rᵀ) μ (R*f*Rᵀ) := by
  change turn R (SW.virtual g a.c a.n ((-μ)⁻¹ * (SW.sq g⁻¹ a.c)⁻¹) f) = _
  rw [h.virt, ← h.sq]
  rfl

end Rotation

section Conjugation

open scoped ComplexConjugate

structure Real : Prop where
  c (i) : conj (b.c i) = b.c i
  n (i) : conj (b.n i) = b.n i

variable {b}

private theorem Real.proj (h : b.Real) :
    (SW.proj b.c b.n).map conj = SW.proj b.c b.n := by
  rw [SW.proj, Matrix.map_sub _ (map_sub conj),
    Matrix.map_one _ (map_zero conj) (map_one conj)]
  congr 1
  ext i j : 1
  change conj (b.n i * b.c j) = _
  rw [map_mul, h.c, h.n]
  rfl

private theorem half_conj : conj (EE.half : KC) = EE.half := by
  simp [EE.half, map_ofNat]

private theorem smul_conj (r : KC) (f : KM) :
    (r • f).map conj = conj r • f.map conj := by
  ext i j : 1
  exact map_mul conj _ _

private theorem map_t (f : KM) : fᵀ.map conj = (f.map conj)ᵀ := rfl

private theorem symm_conj (f : KM) :
    (SW.symm f).map conj = SW.symm (f.map conj) := by
  rw [SW.symm, smul_conj, half_conj, Matrix.map_add _ (map_add conj)]
  rfl

private theorem Real.cut (h : b.Real) (f : KM) :
    (SW.cut b.c b.n f).map conj = SW.cut b.c b.n (f.map conj) := by
  rw [SW.cut, Matrix.map_mul, Matrix.map_mul, map_t, h.proj, symm_conj]
  rfl

theorem Real.pin (h : b.Real) (f : KM) :
    (b.pin f).map conj = b.pin (f.map conj) := h.cut f

private theorem Real.test (h : b.Real) (f : KM) :
    (SW.test b.c b.n f).map conj = SW.test b.c b.n (f.map conj) := by
  rw [SW.test, Matrix.map_mul, Matrix.map_mul, map_t, h.proj, symm_conj]
  rfl

theorem Real.seesaw (h : b.Real) {g : KM} {r : KC} (hg : g.map conj = g)
    (hr : conj r = r) (f : KM) :
    (b.seesaw g r f).map conj = b.seesaw g r (f.map conj) := by
  have pair (z : KM) : conj (EE.pair g z) = EE.pair g (z.map conj) := by
    calc _ = EE.pair (g.map conj) (z.map conj) := by
            simp only [EE.pair, map_sum, map_mul, Matrix.map_apply]
         _ = _ := by rw [hg]
  change (SW.virtual g b.c b.n r f).map conj = _
  simp only [SW.virtual, SW.virtualTop, smul_conj, h.cut, Matrix.map_sub _ (map_sub conj),
    EE.raise, Matrix.map_mul, map_mul, pair, half_conj, hr, hg, h.test]
  rfl

end Conjugation

end Fulcrum

/-! ## Narrow radial patches

The next estimates describe differentiation on a thin patch whose
disk width can be much narrower in one direction (radial). The other
directions have better derivative bounds. As in the general-purpose
short evolution argument, we phrase this using arcs which fit in the
patch and have prescribed velocity.

These are pointwise arguments except that price estimates are imposed
on a whole region to apply Cauchy; we don't yet need to actually reach a
Cauchy surface.
-/

/-- A region and its nominal prices.

`d` is the intended radial price, i.e. a path length price used later.
We'll budget `1.01*d` for radial derivatives, and `0.54*d` in tangential
directions.
-/
structure Wedge where
  U : Set K4
  boxes : Set (Set K4)
  n : K4 → K4
  c : K4 → K4
  d : ℝ

namespace Wedge

variable (w : Wedge)

abbrev fee : ℝ := w.d/10000

def ful (x : K4) : Fulcrum := ⟨fun i => w.c x i, fun i => w.n x i⟩

def N {A : Type} [Prices A] [Sub A] [SMul K A] (f : K4 → A) (x : K4) : A :=
  difZ f x (w.n x)

def tangent (x : K4) (i : Fin 4) : K4 :=
  Pi.single i 1 - w.c x i • w.n x

def WX {A : Type} [Arcs A] (f : K4 → A) : Prop :=
  ∀ B ∈ w.boxes, Hol f B

structure Good : Prop where
  d_pos : 0 < w.d
  sub : ∀ B ∈ w.boxes, B ⊆ w.U
  stable : ∀ B ∈ w.boxes, ∀ x ∈ B, disc (1.01*w.d) x ⊆ B
  n : w.WX w.n
  c : w.WX w.c
  pay_n : Raw.PriceOn w.U (-w.fee) w.n
  pay_c : Raw.PriceOn w.U (-w.fee) w.c
  pay_Nc : Raw.PriceOn w.U (-w.fee) (w.N w.c)
  test : ∀ x ∈ w.U, ∀ i,
    ∃ B ∈ w.boxes, ∃ (a : K → K4) (r : K),
      Low (0.54*w.d) r ∧ a 0 = x ∧ Arc a ∧ Set.MapsTo a delta B ∧
      HasDifZ a 0 1 (r • w.tangent x i)

variable {w}

namespace Good

variable (h : w.Good)
include h

variable {x : K4}

theorem cover (hx : x ∈ w.U) : ∃ B ∈ w.boxes, x ∈ B := by
  obtain ⟨B,b,a,r,_,e,_,m,_⟩ := h.test x hx 0
  exact ⟨B, b, e ▸ m zero_mem_delta⟩

theorem wide_box {B} (hb : B ∈ w.boxes) : WideZ B := ⟨_, h.stable _ hb⟩

theorem wide (hx : x ∈ w.U) : disc (1.01*w.d) x ⊆ w.U := by
  obtain ⟨B,b,xB⟩ := h.cover hx
  exact (h.stable _ b _ xB).trans (h.sub _ b)

theorem hol {A : Type} [Arcs A] {f : K4 → A} (hf : w.WX f)
    (hx : x ∈ w.U) : Hol f (disc (1.01*w.d) x) := by
  obtain ⟨B,b,xB⟩ := h.cover hx
  exact (hf _ b).mono (h.stable _ b _ xB)

theorem holAt {A : Type} [Arcs A] {f : K4 → A} (hf : w.WX f)
    (hx : x ∈ w.U) : HolAt f x := ⟨_, h.hol hf hx⟩

variable [ArcTheory]
section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f : K4 → A} {p : ℝ}

theorem wx_N (hf : w.WX f) : w.WX (w.N f) := by
  intro B hb a ha haB
  exact (hf B hb).arc_difZ (h.wide_box hb) ha (h.n B hb ha haB) haB

theorem price_partial (hf : w.WX f) (hp : Raw.PriceOn w.U p f) (hx : x ∈ w.U) (i : Fin 4) :
    Price (p - 1.01*w.d) (difZ f x (Pi.single i 1)) := by
  rw [← add_zero p]
  apply (h.hol hf hx).price_difZ_disc (fun y hy => hp y (h.wide hx hy)) (by zprice [])
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem price_N (hf : w.WX f) (hp : Raw.PriceOn w.U p f) (hx : x ∈ w.U) :
    Price (p - 1.011*w.d) (w.N f x) :=
  ((h.hol hf hx).price_difZ_disc (fun y hy => hp y (h.wide hx hy)) (by zprice [])
    (h.pay_n x hx)).mono (by zprice [h.d_pos])

theorem price_tangent (hf : w.WX f) (hp : Raw.PriceOn w.U p f) (hx : x ∈ w.U) (i : Fin 4) :
    Price (p - 0.54*w.d) (difZ f x (Pi.single i 1) - w.c x i • w.N f x) := by
  obtain ⟨B,b,a,r,hr,e,ha,haB,hv⟩ := h.test x hx i
  have ho := h.holAt hf hx
  have P := (hf B b ha haB).price_difZ (fun _ ht => hp _ (h.sub B b (haB ht)))
    zero_mem_delta (Price.one (A := K))
  rw [add_zero, (hv.comp (e.symm ▸ ho)).difZ, e, ho.difZ_dir_smul, tangent, ho.difZ_dir_sub,
    ho.difZ_dir_smul] at P
  unfold N
  zprice [P, hr]

theorem hessian (hf : w.WX f) (hp : Raw.PriceOn w.U p f) (hx : x ∈ w.U) (i j : Fin 4) :
    Price (p - 1.56*w.d)
      (difZ (fun y => difZ f y (Pi.single j 1)) x (Pi.single i 1) -
        (w.c x i * w.c x j) • w.N (w.N f) x) := by
  let D y := difZ f y (Pi.single j 1)
  let T y := D y - w.c y j • w.N f y
  have hd : w.WX D := fun B b => (hf _ b).hol_difZ_const (h.wide_box b) _
  have hc : w.WX (fun y => w.c y j) := by
    intro B b
    zmove [h.c B b]
    exact fun _ _ e => e
  have hn := h.wx_N hf
  have ht : w.WX T := by
    intro B b
    unfold T
    zmove [hd B b, hc B b, hn B b]
    exact fun _ _ e => e
  have nd : Price (p - 1.01*w.d - 0.54*w.d)
      (difZ D x (Pi.single i 1) - w.c x i • w.N D x) :=
    h.price_tangent hd (fun _ hy => h.price_partial hf hp hy _) hx _
  have nt := h.price_N ht (fun _ hy => h.price_tangent hf hp hy j) hx
  have idT : w.N T x =
      w.N D x - (w.N w.c x j • w.N f x + w.c x j • w.N (w.N f) x) := by
    have u := h.holAt hc hx
    have v := h.holAt hn hx
    unfold T
    rw [N, (h.holAt hd hx).difZ_sub (u.smul v), u.difZ_smul v,
      (h.holAt h.c hx).difZ_apply]
    rfl
  have id :
      difZ D x (Pi.single i 1) - (w.c x i * w.c x j) • w.N (w.N f) x =
        (difZ D x (Pi.single i 1) - w.c x i • w.N D x) +
        w.c x i • (w.N T x + w.N w.c x j • w.N f x) := by
    rw [idT, mul_smul]
    simp only [smul_add, smul_sub]
    abel
  rw [id]
  zprice [nd, nt, h.price_N hf hp hx, h.pay_c x hx, h.pay_Nc x hx, h.d_pos]

end

open Filter EE.Spot

omit [ArcTheory] in
theorem eventually (hx : x ∈ w.U) : ∀ᶠ y in nhdsZ x, y ∈ w.U := ⟨_, h.wide hx⟩

variable {f g : MF} {p : ℝ}

theorem N_symm (hf : w.WX f) (hs : ∀ x ∈ w.U, (f x).IsSymm) (hx : x ∈ w.U) :
    (w.N f x).IsSymm :=
  ((h.holAt hf hx).hasDifZ _).isSymmM ((h.eventually hx).mono hs)

theorem dm_eq (hf : w.WX f) (hx : x ∈ w.U) (i) :
    dm f x i = difZ f x (Pi.single i 1) := by
  ext j k : 1
  exact ((((h.holAt hf hx).hasDifZ _).rowM _).apply _).difZ

theorem ddm_eq (hf : w.WX f) (hx : x ∈ w.U) (i j) :
    ddm f x i j = difZ (fun y => difZ f y (Pi.single j 1)) x (Pi.single i 1) := by
  ext l k : 1
  have H := (h.holAt hf hx).holAt_difZ_const (Pi.single j 1)
  have D := (H.hasDifZ (Pi.single i 1)).congr
    ((h.eventually hx).mono (fun _ hy => (h.dm_eq hf hy j).symm))
  exact ((D.rowM _).apply _).difZ

theorem price_dm (hf : w.WX f) (hp : Raw.PriceOn w.U p f)
    (hx : x ∈ w.U) : Price (p - 1.01*w.d) (dm f x) := by
  intro i
  rw [h.dm_eq hf hx]
  exact h.price_partial hf hp hx i

theorem price_ddm (hf : w.WX f) (hp : Raw.PriceOn w.U p f)
    (hx : x ∈ w.U) :
    Price (p - 1.56*w.d) (fun i j =>
      ddm f x i j - ((w.ful x).c i * (w.ful x).c j) • w.N (w.N f) x) := by
  intro i j
  have E : ((w.ful x).c i * (w.ful x).c j) • w.N (w.N f) x =
      (w.c x i * w.c x j) • w.N (w.N f) x := by
    ext k l : 1
    change (KC.ofK (w.c x i) * KC.ofK (w.c x j)) * _ = _
    rw [← KC.ofK_mul, ← KC.smul_def]
    rfl
  dsimp only
  rw [E, h.ddm_eq hf hx]
  exact h.hessian hf hp hx i j

end Good

open EE.Spot

variable (w)

structure Calm (Λ : KC) (g : MF) (x : K4) : Prop extends
    (w.ful x).Gentle w.fee (g x) (Raw.vol g x) where
  lam : Price (-w.fee) Λ
  dm : Price (-w.fee) (dm g x)
  ddm : Price (-w.fee) (ddm g x)

/-- The four flux components. -/
def flux (f : MF) (x : K4) : V := ∑ i, w.c x i • (fun j => f x i j)

theorem flux_eq {f : MF} {x : K4} (hs : (f x).IsSymm) :
    w.flux f x = f x *ᵥ (w.ful x).c := by
  ext j : 1
  rw [flux, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w.c x i • f x i j = _
  rw [KC.smul_def, hs.apply, mul_comm]
  rfl

/-- Principal-discrepancy integrand. -/
def kernel (g f B : MF) (x : K4) : KM :=
  (w.ful x).pin (w.N (w.N f) x) - (w.ful x).impulse (g x) (Raw.vol g x) (B x)

namespace Good

variable {w} (h : w.Good) [ArcTheory]
include h

variable {g f : MF} {Λ : KC} {x : K4} {p : ℝ}

theorem symbol_gain [SW.Theory]
    (hf : w.WX f) (hs : ∀ x ∈ w.U, (f x).IsSymm)
    (hp : Raw.PriceOn w.U p f) (hx : x ∈ w.U)
    (hc : w.Calm Λ g x) :
    Price (p - 1.57*w.d) (w.kernel g f (Raw.L Λ g f) x) := by
  have sy := h.N_symm (h.wx_N hf) (fun _ => h.N_symm hf hs) hx
  exact (hc.toGentle.principal hc.lam hc.dm hc.ddm sy
    ((hp x hx).mono (by zprice [h.d_pos]))
    ((h.price_dm hf hp hx).mono (by zprice [h.d_pos]))
    (h.price_ddm hf hp hx)).mono (by zprice [h.d_pos])

omit [ArcTheory] in
theorem wx_flux (hf : w.WX f) : w.WX (w.flux f) := by
  intro B b
  unfold flux
  zmove [hf B b, h.c B b]
  · exact fun _ _ e _ _ => e
  · exact fun _ _ e _ _ _ => e

theorem flux_deriv (hf : w.WX f) (hx : x ∈ w.U) :
    w.N (w.flux f) x = ∑ i, (w.N w.c x i • (fun j => f x i j) +
      w.c x i • (fun j => w.N f x i j)) := by
  apply HasDifZ.difZ
  unfold flux
  refine HasDifZ.sum (f := fun y i => w.c y i • (fun j => f y i j)) fun i _ => ?_
  exact (((h.holAt h.c hx).hasDifZ _).apply i).smul
    (((h.holAt hf hx).hasDifZ _).rowM i)

theorem flux_price (hf : w.WX f) (hx : x ∈ w.U)
    (hp : Raw.PriceOn w.U p f)
    (hd : Price (p - 0.54*w.d) (Raw.div g f x))
    (hg : Price (-(0.54*w.d)) (Raw.gamma g x)) :
    Price (p - 0.54*w.d) (w.N (w.flux f) x) := by
  intro j
  rw [h.flux_deriv hf hx, Finset.sum_apply]
  have P : Price (p - 0.54*w.d) (∑ i, dm f x i i j) := by
    have v : Price (p - 0.54*w.d)
        ((∑ i, dm f x i i j) + ∑ i, ∑ k, Raw.gamma g x j i k * f x i k) := hd j
    refine add_sub_cancel_right (∑ i, dm f x i i j)
      (∑ i, ∑ k, Raw.gamma g x j i k * f x i k) ▸ v.sub ?_
    exact Price.sum fun i _ => Price.sum fun k _ => by zprice [hg, hp x hx]
  have aux : ∀ z, Price (p - 0.54*w.d) ((∑ i, dm f x i i j) - z) →
      Price (p - 0.54*w.d) z := fun z hz => sub_sub_cancel _ z ▸ P.sub hz
  apply aux
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  change Price _ (dm f x i i j - (w.N w.c x i • f x i j + w.c x i • w.N f x i j))
  rw [h.dm_eq hf hx, add_comm, ← sub_sub]
  exact (h.price_tangent hf hp hx i i j).sub
    (by zprice [h.pay_Nc x hx, hp x hx, h.d_pos])

end Good

open Set

/-- A path of the radial field of price-`d` duration from the inlet to
each point. -/
structure Pathal (tail : Set K4) : Prop where
  inlet : tail ⊆ w.U
  n : LiftsOn w.n w.U
  c : LiftsOn w.c w.U
  path : ∀ x ∈ w.U, ∃ (a : K → K4) (r : K),
    a 0 ∈ tail ∧ a 1 = x ∧ MapsTo a (Icc 0 1) w.U ∧ Price w.d r ∧
    LiftsOn a (Icc 0 1) ∧ ∀ t ∈ Ioo 0 1, HasDifZ a t 1 (r • w.n (a t))

namespace Good

variable {w} (h : w.Good) {tail : Set K4}
include h

section
variable [ArcTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : K4 → A} {p : ℝ}

omit [ArcTheory] in
theorem lifts_N [TransferTheory] [FilterTheory] (hf : w.WX f)
    (hl : LiftsOn f w.U) (hn : LiftsOn w.n w.U) :
    LiftsOn (w.N f) w.U :=
  (hl.difZ_local (fun _ hx => ⟨h.wide hx, h.hol hf hx⟩)).comp
    (LiftsOn.id.pair hn) (fun _ hx => ⟨hx,trivial⟩)

theorem integrate [IntegrationTheory] (hp : w.Pathal tail) (hf : w.WX f)
    (hl : LiftsOn f w.U) (hi : Raw.PriceOn tail p f)
    (hn : Raw.PriceOn w.U (p - w.d) (w.N f)) : Raw.PriceOn w.U p f := by
  intro x hx
  obtain ⟨a,r,ha,ex,m,pr,la,da⟩ := hp.path x hx
  have hd (t) (ht : t ∈ Ioo (0 : K) 1) :
      HasDifZ (fun s => f (a s)) t 1 (r • w.N f (a t)) := by
    have ho := h.holAt hf (m (Ioo_subset_Icc_self ht))
    rw [N, ← ho.difZ_dir_smul]
    exact (da t ht).comp ho
  rw [← ex, Cart.price_iff]
  intro i
  obtain ⟨t,ht,e⟩ := IntegrationTheory.mean_valueZ
    (f' := fun t => Cart.coord (r • w.N f (a t)) i) zero_lt_one
    ((hl.comp la m).coord.apply i)
    (fun t ht => ((hd t ht).linear Cart.coord.toLinearMap).apply i)
  rw [sub_zero, mul_one] at e
  rw [sub_eq_iff_eq_add.mp e]
  exact ((Cart.price_iff.mp ((pr.smul (hn _ (m (Ioo_subset_Icc_self ht)))).mono
    (by zprice []))) i).add (Cart.price_iff.mp (hi _ ha) i)

end

theorem paid {x : K4} (hx : x ∈ w.U) : (w.ful x).Paid w.fee where
  nonneg := by zprice [h.d_pos]
  c := fun i => price_ofK_iff.mpr (h.pay_c x hx i)
  n := fun i => price_ofK_iff.mpr (h.pay_n x hx i)

omit h in
private theorem lifts_flux {f : MF} (hl : LiftsOn f w.U) (hc : LiftsOn w.c w.U) :
    LiftsOn (w.flux f) w.U := by
  unfold flux
  zmove [hl, hc]

variable [ArcTheory] [IntegrationTheory] [SW.Theory]
variable {g f : MF} {q : ℝ}

/-- Divergence recovery in the aperture. -/
theorem ward (hp : w.Pathal tail) (hf : w.WX f) (hl : LiftsOn f w.U)
    (hs : ∀ x ∈ w.U, (f x).IsSymm)
    (hg : Raw.PriceOn w.U (-(0.54*w.d)) (Raw.gamma g))
    (ht : ∀ x ∈ w.U, Price (q + w.d) ((w.ful x).test (f x)))
    (hi : Raw.PriceOn tail (q + w.d) f)
    (hd : ∀ p < q, Raw.PriceOn w.U p f → Raw.PriceOn w.U p (Raw.div g f))
    (hb : ∃ p, Raw.PriceOn w.U p f) :
    Raw.PriceOn w.U q f := by
  refine Raw.bootstrap (d := w.d/4) _ (by zprice [h.d_pos]) hb fun p hF => ?_
  obtain e|e := lt_or_ge p q
  swap
  · exact hF.mono (min_le_of_left_le e)
  have hN : Raw.PriceOn w.U (p + 0.46*w.d) (w.flux f) := by
    apply h.integrate hp (h.wx_flux hf) (lifts_flux hl hp.c)
    · intro x hx
      rw [flux_eq w (hs _ (hp.inlet hx))]
      zprice [hi x hx, (h.paid (hp.inlet hx)).c, e, h.d_pos]
    · exact fun x hx => (h.flux_price hf hx hF
        ((hd p e hF x hx).mono (by zprice [h.d_pos]))
        (hg x hx)).mono (by zprice [])
  intro x hx
  have t := hN x hx
  rw [flux_eq w (hs x hx)] at t
  exact ((h.paid hx).assemble (hs x hx)
    ((ht x hx).mono (by zprice [e, h.d_pos])) t).mono
      (min_le_of_right_le (by zprice [h.d_pos]))

variable [TransferTheory] [FilterTheory]

/-- Rigidity with radial pin in the aperture. -/
theorem rigidity {Λ : KC}
    (hp : w.Pathal tail) (hf : w.WX f) (hl : LiftsOn f w.U)
    (hs : ∀ x ∈ w.U, (f x).IsSymm)
    (hc : ∀ x ∈ w.U, w.Calm Λ g x)
    (hT : ∀ x ∈ w.U, Price (q - w.d) ((w.ful x).test (Raw.L Λ g f x)))
    (hN : ∀ x ∈ w.U,
      Price (q - w.d) (w.N (w.N f) x - (w.ful x).pin (w.N (w.N f) x)))
    (hi : Raw.PriceOn tail q f) (hi' : Raw.PriceOn tail (q - w.d) (w.N f))
    (hb : ∃ p, Raw.PriceOn w.U p f) :
    Raw.PriceOn w.U q f := by
  refine Raw.bootstrap (d := w.d/4) _ (by zprice [h.d_pos]) hb fun p hF => ?_
  apply h.integrate hp hf hl (hi.mono (min_le_left ..))
  apply h.integrate hp (h.wx_N hf) (h.lifts_N hf hl hp.n)
    (hi'.mono (sub_le_sub_right (min_le_left ..) _))
  intro x hx
  have a := h.symbol_gain hf hs hF hx (hc x hx)
  unfold kernel at a
  zprice [hN x hx, a, (hc x hx).toGentle.impulse_test (hT x hx), h.d_pos]

end Good
end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin
