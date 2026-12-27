module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Euler factors for Glow slopes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open CategoryTheory Polynomial Common Common.Hodge
open scoped BSD.ModuleTop


section

variable {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (f : M →ₗ[R] M) {A : Type*} [CommRing A] [Algebra R A]

lemma aeval_rev_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (a : A) :
    aeval a f.charpoly.reverse =
      (1 - a • (LinearMap.toMatrix b b f).map (algebraMap R A)).det := by
  rw [← f.charpoly_toMatrix b, Matrix.reverse_charpoly, Matrix.charpolyRev, AlgHom.map_det,
    map_sub, map_one]
  congr 2
  ext
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    aeval_X, aeval_C]

lemma aeval_rev_baseChange (a : A) :
    aeval a f.charpoly.reverse = LinearMap.det (1 - a • f.baseChange A) := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [aeval_rev_matrix f b, ← LinearMap.det_toMatrix (b.baseChange A),
    map_sub (LinearMap.toMatrix (b.baseChange A) (b.baseChange A)), LinearMap.toMatrix_one, map_smul]
  congr 3
  ext
  simp [LinearMap.toMatrix_apply, ← Algebra.algebraMap_eq_smul_one]

lemma eval_rev (a : R) :
    f.charpoly.reverse.eval a = LinearMap.det (1 - a • f) := by
  classical
  let b := Module.Free.chooseBasis R M
  change aeval a f.charpoly.reverse = _
  rw [aeval_rev_matrix f b, ← LinearMap.det_toMatrix b, map_sub,
    LinearMap.toMatrix_one, map_smul]
  simp

end

lemma charpoly_same {K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [Module.Free K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Free K N] [Module.Finite K N]
    (f : M →ₗ[K] M) (g : N →ₗ[K] N)
    (e : M ≃ₗ[K] N) (h : ∀ x, g (e x) = e (f x)) :
    f.charpoly = g.charpoly := by
  have hg : e.conj f = g := LinearMap.ext fun y => by
    change e (f (e.symm y)) = g y
    rw [← h, e.apply_symm_apply]
  exact (show g.charpoly = f.charpoly by rw [← hg]; exact e.charpoly_conj f).symm

variable {p : Nat.Primes} (V W : CRep ℚ_[p] (Gp p))

/-- De Rham with all pole weights ≥ 1. We use with module topology. -/
structure Positive : Prop where
  dr : IsDR (base p) V
  fil : DR.fil (base p) V 0 = ⊥

lemma positive_of_weights {b : ℤ} (h : IsDR (base p) V)
    (hw : Weights (base p) V 1 b) : Positive V :=
  ⟨h, hw.2⟩

variable {V} in
lemma Positive.finite (h : Positive V) : Module.Finite ℚ_[p] V := h.dr.finite

variable {V W} in
lemma Positive.iso (h : Positive V) (e : V ≅ W) : Positive W where
  dr := h.dr.iso e
  fil := by
    apply bot_unique
    intro x hx
    have := DR.map_mem_fil (base p) e.inv hx
    rw [h.fil, Submodule.mem_bot] at this
    exact (D.mapIso .dr (base p) e.symm).injective (this.trans (map_zero _).symm)

variable [Module.Finite ℚ_[p] V] [Module.Finite ℚ_[p] W]

/-- Local Euler factor polynomial (crystalline definition). -/
def euler : ℚ_[p][X] := (Cris.phi (base p) V).charpoly.reverse

lemma eval_euler (a : ℚ_[p]) :
    (euler V).eval a = LinearMap.det (1 - a • Cris.phi (base p) V) :=
  eval_rev ..

lemma aeval_euler {A : Type*} [CommRing A] [Algebra ℚ_[p] A] (a : A) :
    aeval a (euler V) = LinearMap.det (1 - a • (Cris.phi (base p) V).baseChange A) :=
  aeval_rev_baseChange ..

lemma eval_zero_euler : (euler V).eval 0 = 1 := by
  rw [eval_euler, zero_smul, sub_zero, map_one]

lemma euler_ne_zero : euler V ≠ 0 := by
  intro h
  simpa only [h, eval_zero, zero_ne_one] using eval_zero_euler V

variable {V W} in
lemma euler_iso (e : V ≅ W) : euler V = euler W :=
  congrArg Polynomial.reverse (charpoly_same _ _ (D.mapIso .cris (base p) e)
    (Cris.phi_map (base p) e.hom))

variable [IsModuleTopology ℚ_[p] V] [IsModuleTopology ℚ_[p] W]

variable {V W} in
def tateDualIso (e : V ≅ W) : V.tateDual p ≅ W.tateDual p where
  hom := e.inv.tateDual p
  inv := e.hom.tateDual p
  hom_inv_id := congrArg (fun f => CRep.Hom.tateDual p f) e.hom_inv_id
  inv_hom_id := congrArg (fun f => CRep.Hom.tateDual p f) e.inv_hom_id

/-- Regularity for a scalar. We don't include nonzero-ness of `a`. -/
def Regular (a : ℚ_[p]) : Prop :=
  (euler V).eval a ≠ 0 ∧ (euler (V.tateDual p)).eval a⁻¹ ≠ 0

def delta (a : ℚ_[p]) : ℤ :=
  Padic.valuation ((euler V).eval a) -
    Padic.valuation ((euler (V.tateDual p)).eval a⁻¹)

variable {V W}

lemma regular_iso (e : V ≅ W) (a : ℚ_[p]) : Regular V a ↔ Regular W a := by
  unfold Regular; rw [euler_iso e, euler_iso (tateDualIso e)]

lemma Regular.iso {a : ℚ_[p]} (h : Regular V a) (e : V ≅ W) : Regular W a :=
  (regular_iso e a).mp h

lemma delta_iso (e : V ≅ W) (a : ℚ_[p]) : delta V a = delta W a := by
  unfold delta; rw [euler_iso e, euler_iso (tateDualIso e)]

omit [IsModuleTopology ℚ_[p] V] in
lemma euler_ne_zero_iff :
    (euler V).eval 1 ≠ 0 ↔ NoCrisFixed (base p) V := by
  rw [eval_euler, one_smul, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot']
  unfold NoCrisFixed
  apply forall_congr'
  intro d
  change (d - _ = 0 → _) ↔ _
  rw [sub_eq_zero, eq_comm]

lemma regular_one_iff :
    Regular V 1 ↔ NoCrisFixed (base p) V ∧ NoCrisFixed (base p) (V.tateDual p) := by
  rw [Regular, inv_one, euler_ne_zero_iff, euler_ne_zero_iff]

lemma Regular.noCrisFixed (h : Regular V 1) : NoCrisFixed (base p) V :=
  (regular_one_iff.mp h).1

lemma Regular.dual_noCrisFixed (h : Regular V 1) :
    NoCrisFixed (base p) (V.tateDual p) :=
  (regular_one_iff.mp h).2

lemma Regular.dual {a : ℚ_[p]} (h : Regular V a) : Regular (V.tateDual p) a⁻¹ := by
  refine ⟨h.2, ?_⟩
  rw [inv_inv, ← euler_iso (V.toTateDoubleDual p)]
  exact h.1

lemma delta_dual (V : CRep ℚ_[p] (Gp p)) [Module.Finite ℚ_[p] V]
    [IsModuleTopology ℚ_[p] V] (a : ℚ_[p]) :
    delta (V.tateDual p) a⁻¹ = -delta V a := by
  unfold delta
  rw [inv_inv, ← euler_iso (V.toTateDoubleDual p), neg_sub]

section
variable (V) [Subsingleton V]

omit [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V] in
lemma d_subsingleton (k : Kind) : Subsingleton (D k (base p) V) :=
  ⟨fun _ _ => D.ext (Periods.ext fun l => by rw [Subsingleton.elim l 0, map_zero, map_zero])⟩

omit [IsModuleTopology ℚ_[p] V] in
lemma positive_subsingleton : Positive V := by
  have := d_subsingleton V .dr
  exact ⟨⟨inferInstance, fun v => by rw [Subsingleton.elim v 0, map_zero]; exact Submodule.zero_mem _⟩,
    (Submodule.eq_bot_iff _).mpr fun _ _ => Subsingleton.elim ..⟩

omit [IsModuleTopology ℚ_[p] V] in
lemma euler_subsingleton : euler V = 1 := by
  have := d_subsingleton V .cris
  apply Polynomial.funext
  intro a
  rw [eval_one, eval_euler, Subsingleton.elim (_ - _) 1, map_one]

lemma regular_subsingleton (a : ℚ_[p]) : Regular V a := by
  simp [Regular, euler_subsingleton]

lemma delta_subsingleton (a : ℚ_[p]) : delta V a = 0 := by
  simp [delta, euler_subsingleton]

end

section
open Filter
variable {K : Type*} [Field K] [Algebra ℚ_[p] K]

variable (V) in
def RegularAt (a : K) : Prop :=
  aeval a (euler V) ≠ 0 ∧ aeval a⁻¹ (euler (V.tateDual p)) ≠ 0

lemma regularAt_base {a : ℚ_[p]} : RegularAt V a ↔ Regular V a := Iff.rfl

lemma RegularAt.map {L : Type*} [Field L] [Algebra ℚ_[p] L]
    {a : K} (h : RegularAt V a) (f : K →ₐ[ℚ_[p]] L) : RegularAt V (f a) := by
  rw [RegularAt, ← map_inv₀, aeval_algHom_apply, aeval_algHom_apply]
  exact ⟨(_root_.map_ne_zero f).mpr h.1, (_root_.map_ne_zero f).mpr h.2⟩

lemma Regular.at {a : ℚ_[p]} (h : Regular V a) :
    RegularAt V (algebraMap _ K a) :=
  (regularAt_base.mpr h).map (Algebra.ofId _ _)

variable (V)

omit [IsModuleTopology ℚ_[p] V] in
lemma eventually_ne_euler :
    ∀ᶠ (a : K) in cofinite, aeval a (euler V) ≠ 0 := by
  rw [eventually_cofinite]
  exact (rootSet_finite (euler V) K).subset
    (fun _ ha => mem_rootSet.mpr ⟨euler_ne_zero V, not_ne_iff.mp ha⟩)

lemma eventually_regularAt :
    ∀ᶠ (a : K) in cofinite, RegularAt V a :=
  (eventually_ne_euler V).and (inv_injective.tendsto_cofinite.eventually
    (eventually_ne_euler (V.tateDual p)))

lemma eventually_regular :
    ∀ᶠ a in cofinite, Regular V a :=
  eventually_regularAt V

lemma tendsto_prime_cofinite (p : Nat.Primes) :
    Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n) atTop cofinite := by
  have hi : Function.Injective (fun n : ℕ => (p : ℚ_[p]) ^ n) := by
    intro m n he
    have := congrArg Padic.valuation he
    simpa [Padic.valuation_pow] using this
  rw [← Nat.cofinite_eq_atTop]
  exact hi.tendsto_cofinite

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
