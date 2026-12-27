module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mini
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Corner.Transfer

/-!
# Torsion-eigenvector Morita tests

A relation evaluated inside the two-dimensional representation is
equivalent to the relation on the orbit of an eigenvector of exact
order. See `Mini.Eigen.test`.

Be careful whether expressions are evaluated on traces `ρ.tr`/operators
`X.t`, or matrices `ρ`/operators `X.action`!
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Auto Common B

variable {p : Nat.Primes} {X : Start p}

/-- The Galois action itself, for using in `P.op X.action`. -/
def Start.action (X : Start p) (g : Gℚ) : AddMonoid.End X.H :=
  DistribMulAction.toAddMonoidEnd Gℚ X.H g

@[simp] theorem Start.action_apply (X : Start p) (g : Gℚ) (x : X.H) :
    X.action g x = g • x := rfl

namespace Mini.Eigen

variable {n : ℕ} {ρ : GRep Gℚ (Mini p n)} {x : X.H}

theorem gal (he : Eigen X.t ρ x) (g : Gℚ) : Eigen X.t ρ (g • x) :=
  he.map (X.action g) (fun _ => (X.t_gal ..).symm)

theorem translate (he : Eigen X.t ρ x) (a : G) : Eigen X.t ρ (a • x) :=
  he.map (DistribMulAction.toAddMonoidEnd _ _ a) (fun _ => (X.t_translate ..).symm)

theorem op (he : Eigen X.t ρ x) (P : Expr p Gℚ) : Eigen X.t ρ (P.op X.t x) :=
  he.map _ (fun g => X.op_map P _ (X.t_gal g) x)

theorem smul (he : Eigen X.t ρ x) (c : ℤ_[p]) : Eigen X.t ρ (c • x) :=
  he.op (Expr.C c)


theorem eval (he : Eigen X.t ρ x) (P : Expr p Gℚ) :
    Act (P.eval ρ.tr) x (P.op X.t x) := by
  induction P generalizing x with
  | C c =>
      rw [Expr.eval_C, Expr.op_C_apply]
      exact Act.of_map (he 1).kill _
  | X g => rw [Expr.eval_X, Expr.op_X]; exact he g
  | add _ _ i j =>
      rw [Expr.add_def, Expr.eval_add, Expr.op_add]
      exact (i he).add (j he)
  | mul _ _ i j =>
      rw [Expr.mul_def, Expr.eval_mul, Expr.op_mul, end_mul_apply]
      exact (i (he.op _)).mul (j he)

theorem eval_zero (he : Eigen X.t ρ x) (hx : addOrderOf x = p.val ^ n) (P : Expr p Gℚ) :
    P.eval ρ.tr = 0 ↔ P.op X.t x = 0 :=
  ⟨fun h => by rw [← he.eval P 0 (by rw [h, map_zero]), zero_smul],
   fun h => (show Act _ x 0 by rw [← h]; exact he.eval P).faithful hx⟩

/-- Detect matrix relations on the orbit. -/
theorem test (he : Eigen X.t ρ x) (hl : X.MiniLift ρ)
    (hx : addOrderOf x = p.val ^ n) (P : Expr p Gℚ) :
    P.eval ρ = 0 ↔ ∀ g : Gℚ, P.op X.action (g • x) = 0 :=
  Corner.test_torsion hl hx (fun g h => he.gal h g) P


theorem ker (he : Eigen X.t ρ x) (hl : X.MiniLift ρ)
    (hx : addOrderOf x = p.val ^ n) (g) :
    ρ g = 1 ↔ ∀ h : Gℚ, g • (h • x) = h • x := by
  rw [← sub_eq_zero, ← Expr.eval_X (p := p) ρ g, ← Expr.eval_one (p := p) ρ,
    ← Expr.eval_sub, he.test hl hx, Expr.op_sub, Expr.op_X, Expr.op_one]
  refine forall_congr' fun h => ?_
  change g • (h • x) - h • x = 0 ↔ _
  rw [sub_eq_zero]

end Mini.Eigen

namespace Start

/-! The special fiber. -/

/-- Mod p trace eigenvector. -/
def Residual (X : Start p) (x : X.H) : Prop :=
  p.val • x = 0 ∧ ∀ g, X.t g x = (X.r.tr g).val • x

namespace Residual

variable {x y : X.H}

theorem zero : X.Residual 0 := by simp [Residual]

theorem add (hx : X.Residual x) (hy : X.Residual y) : X.Residual (x+y) :=
  ⟨by rw [smul_add, hx.1, hy.1, add_zero],
   fun g => by rw [map_add, hx.2, hy.2, smul_add]⟩

theorem map (hx : X.Residual x) (f : AddMonoid.End X.H)
    (hf : ∀ g, f (X.t g x) = X.t g (f x)) : X.Residual (f x) :=
  ⟨by rw [← map_nsmul, hx.1, map_zero],
   fun g => by rw [← hf, hx.2, map_nsmul]⟩

theorem gal (hx : X.Residual x) (g : Gℚ) : X.Residual (g • x) :=
  hx.map (X.action g) (fun _ => (X.t_gal ..).symm)

theorem translate (hx : X.Residual x) (a : G) : X.Residual (a • x) :=
  hx.map (DistribMulAction.toAddMonoidEnd _ _ a) (fun _ => (X.t_translate ..).symm)

private theorem faith (hx : X.Residual x) (hne : x ≠ 0) (s : ℤ_[p]) :
    algebraMap ℤ_[p] (ZMod p) s = 0 ↔ s • x = 0 := by
  rw [red_eq_zero]
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp h
    rw [mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hx.1, smul_zero]
  · contrapose!
    intro h
    have hu := PadicInt.isUnit_iff.mpr (le_antisymm (PadicInt.norm_le_one _) h)
    exact hu.smul_eq_zero.not.mpr hne

/-- The residual eigenspace is fixed by the kernel of the residual representation. -/
theorem kernel (hx : X.Residual x) (g : Gℚ) (hg : X.r g = 1) : g • x = x := by
  by_cases hne : x = 0
  · rw [hne, smul_zero]
  have hw : Corner.Match ℤ_[p] X.r (X.r g - 1) (fun y : X.H => g • y - y) :=
    (Corner.Match.action g).sub .one
  rw [← sub_eq_zero]
  suffices ∀ h : Gℚ, g • h • x - h • x = 0 by simpa using this 1
  refine (Corner.orbit.match_test X.two_unit ?_ (hx.faith hne) X.r X.conj ?_ ?_ ?_ hw).mp
    (by rw [hg, sub_self])
  · exact fun z => ⟨z.val, by simp⟩
  · exact X.upper.imp fun _ => isUnit_iff_ne_zero.mpr
  · exact X.lower.imp fun _ => isUnit_iff_ne_zero.mpr
  · intro k s t hs ht h
    have S : s • x = (cyc ℚ p k).val • x := by
      rw [← sub_eq_zero, ← sub_smul, ← hx.faith hne, map_sub, hs, sub_self]
    have T : t • x = ((X.r.tr k).val : ℤ_[p]) • x := by
      rw [← sub_eq_zero, ← sub_smul, ← hx.faith hne, map_sub, ht, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rw [smul_comm s k⁻¹, smul_comm s h, S, smul_comm h (Units.val _),
      smul_comm k⁻¹ (Units.val _), ← X.t_apply, X.t_gal, hx.2, smul_comm t h, T,
      Nat.cast_smul_eq_nsmul]

end Residual
end Start
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
