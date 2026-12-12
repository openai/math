module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Germs
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AdaptedBases

/-!
# Scalar degree via regularity at infinity
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

/-- meromorphic, growth at most d. -/
def OrderBound (f : ℂ → ℂ) (d : ℤ) := Ext (fun z => q z ^ d * f z)

variable {A : Type} [CommRing A]

def infinity (p : A →+* ℂ) (z : ℂ) := ev p (q z)⁻¹

namespace OrderBound

variable {u v : ℂ → ℂ} {d e : ℤ}

lemma congr (h : OrderBound u d) (e : u =ᶠ[high] v) : OrderBound v d :=
  Ext.cong h (e.mono fun _ hx => congrArg (_ * ·) hx)

lemma mul (h : OrderBound u d) (k : OrderBound v e) : OrderBound (fun z => u z * v z) (d+e) := by
  refine (Ext.mul h k).cong (.of_forall fun z => ?_)
  dsimp only
  rw [zpow_add₀ (q_ne z),mul_mul_mul_comm]

lemma of_ext (h : Ext u) : OrderBound u 0 := by simpa only [OrderBound, zpow_zero,one_mul]

lemma mono (h : OrderBound u d) (w : d ≤ e) : OrderBound u e := by
  refine ((Ext.zpow (sub_nonneg.mpr w)).mul h).cong (.of_forall fun z => ?_)
  dsimp only
  rw [← mul_assoc, ← zpow_add₀ (q_ne z), sub_add_cancel]

lemma vanish (h : OrderBound u d) (w : d < e) : Reg (fun z => q z ^ e * u z) 0 := by
  obtain ⟨a,r⟩ := h.mono (show d ≤ e-1 by omega)
  have t := Reg.param.mul r
  rw [zero_mul] at t
  refine t.congr (.of_forall fun z => ?_)
  dsimp only
  rw [← mul_assoc,mul_comm (q z), ← zpow_add_one₀ (q_ne z),sub_add_cancel]

lemma lead (p : A →+* ℂ) (f : A[X]) :
    Reg (fun z => q z ^ (f.natDegree : ℤ) * infinity p z f) (p f.leadingCoeff) := by
  have v : ev p 0 (flip f f.natDegree) = p f.leadingCoeff := by
    rw [ev_def, ← coeff_zero_eq_eval_zero,coeff_map]
    simp [flip, coeff_reflect]
  rw [← v]
  refine (reg_germ _).congr (.of_forall fun z => ?_)
  dsimp only
  rw [germ,zero_add]
  change _ = _ * eval₂RingHom p (qUnit z)⁻¹.val f
  rw [Deg.natural.unflip, inv_inv, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val,_root_.inv_zpow]
  change _ = _ * (_ * (q z ^ _)⁻¹)
  rw [mul_comm _ (_⁻¹),mul_inv_cancel_left₀ (zpow_ne_zero _ (q_ne z))]
  rfl

variable {p : A →+* ℂ} {f : A[X]}

lemma degree (h : OrderBound (fun z => infinity p z f) d) (inj : Function.Injective p) :
    Deg f d := by
  rw [Deg.iff_natDegree]
  intro ne
  by_contra! w
  exact ((map_ne_zero_iff _ inj).mpr (leadingCoeff_ne_zero.mpr ne))
    ((lead p f).unique (h.vanish w))

lemma poly (h : Deg f d) (p : A →+* ℂ) : OrderBound (fun z => infinity p z f) d := by
  by_cases e : f = 0
  · simp only [OrderBound,e,map_zero,mul_zero]
    exact Ext.const 0
  exact mono (lead p f).ext (h.natDegree e)

lemma inv_monic (h : f.Monic) (p : A →+* ℂ) :
    OrderBound (fun z => (infinity p z f)⁻¹) (-(f.natDegree : ℤ)) := by
  have r := lead p f
  rw [h.leadingCoeff,map_one] at r
  simpa only [OrderBound,_root_.zpow_neg,mul_inv] using (r.inv one_ne_zero).ext

end OrderBound

variable {n : Type} [Fintype n] [DecidableEq n]

/-- z-infinity shifting matrix. -/
def weight (δ : n → ℤ) (z : ℂ) := gradeUnit δ (qUnit z)⁻¹

lemma weight_val (δ : n → ℤ) (z : ℂ) :
    (weight δ z).val = diagonal (fun i => q z ^ (-δ i)) := by
  rw [weight, gradeUnit_val]
  simp only [Units.val_zpow_eq_zpow_val,Units.val_inv_eq_inv_val,
    _root_.inv_zpow,_root_.zpow_neg]
  rfl

lemma weight_inv (δ : n → ℤ) (z : ℂ) :
    ((weight δ z)⁻¹).val = diagonal (fun i => q z ^ δ i) := by
  rw [weight, map_inv,inv_inv,gradeUnit_val]
  simp only [Units.val_zpow_eq_zpow_val]
  rfl

lemma weight_shift (δ ω : n → ℤ) (z : ℂ) (A : Matrix n n ℂ) (i j : n) :
    (((weight ω z)⁻¹).val * A * (weight δ z).val) i j =
      q z ^ (ω i - δ j) * A i j := by
  rw [weight_inv,weight_val,mul_diagonal,diagonal_mul,mul_right_comm,
    ← zpow_add₀ (q_ne _),sub_eq_add_neg]

lemma ext_shift {δ ω : n → ℤ} {f : ℂ → Matrix n n ℂ} :
    Ext (fun z => ((weight ω z)⁻¹).val * f z * (weight δ z).val) ↔
      ∀ i j, OrderBound (fun z => f z i j) (ω i - δ j) := by
  constructor
  · intro h i j
    simpa only [weight_shift,OrderBound] using h.entry i j
  · intro h
    refine Ext.mat (fun i j => ?_)
    simp only [weight_shift]
    exact h i j
