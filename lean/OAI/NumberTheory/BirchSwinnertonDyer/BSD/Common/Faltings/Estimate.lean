module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-!
# Local trace and weight estimate

Assemble over an inertia filtration.
We include the construction of the gauge using a basis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings

open BSD.Modular
open scoped LocalNorm
variable {p : Nat.Primes} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {ρ : Rep p V}

/-- Weight and trace of any subrepresentation. -/
theorem estimate (B : Gauge ρ) (hp : 2 < p.val) (L : Radical p)
    {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y]
    (r : Rep p Y) (hc : IsLocallyConstant r)
    (hD : ∀ n, 0 < n → n ≤ Module.finrank (ZMod p) Y → n ∣ L.D)
    (hd : Module.finrank (ZMod p) Y < p.val)
    (i : Y →ₗ[ZMod p] V) (inj : Function.Injective i)
    (hi : ∀ σ y, ρ σ (i y) = i (r σ y)) :
    ∃ n ≤ Module.finrank (ZMod p) Y,
      (∀ f, Fixed ρ f → B.g (collect i f) ≤ ‖(p.val : K p)‖ ^ n * B.g f) ∧
      (∀ σ, (r σ).det = (cycMod ℚ_[p] p σ.val).val ^ n) ∧
      ∀ σ (x : k p), ((r σ).charpoly.map (algebraMap _ _)).IsRoot x →
        ∃ b : Multiset ℕ, b.card ≤ L.D ∧ x = (b.map (fun j => L.ω σ ^ (p.val ^ j))).prod := by
  classical
  induction hy : Module.finrank (ZMod p) Y using Nat.strong_induction_on generalizing Y with
  | _ _ ih =>
    rcases subsingleton_or_nontrivial Y with h | h
    · have one (σ) : r σ = 1 := Subsingleton.elim _ _
      refine ⟨0, Nat.zero_le _, fun f _ => ?_, by simp [one], ?_⟩
      · have : collect i f = f := by
          ext x
          rw [collect_apply, Fintype.sum_subsingleton _ 0, map_zero, add_zero]
        rw [this, pow_zero, one_mul]
      · simp [one, LinearMap.charpoly_one, Module.finrank_zero_of_subsingleton]
    obtain ⟨F, hF, hA, hfin, ⟨S⟩⟩ := sector r hc L hD
    let := Fintype.ofFinite F
    let t := onSub r _ S.stable
    have e σ := shortExact S.q.ker.subtype S.q Subtype.val_injective S.surj
      (by rw [LinearMap.exact_iff, Submodule.range_subtype])
      (t σ) (r σ) (Algebra.lmul (ZMod p) F (S.u σ).val) (fun _ => rfl) (S.action σ)
    have de := (e 1).1
    have hf : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
    obtain ⟨n, hn, bn, dn, en⟩ := ih _ (by omega) t (lc_onSub _ _ _ hc)
      (fun _ h h' => hD _ h (by omega)) (by omega)
      (S.sub i) (inj.comp Subtype.val_injective) (fun σ y => hi σ y.val) rfl
    obtain ⟨hw, bw⟩ := S.upper i B hi inj hp
    refine ⟨n + S.weight, by omega, fun f hf => ?_, fun σ => ?_, fun σ x hx => ?_⟩
    · rw [add_comm, pow_add, mul_assoc]
      exact (bw f hf).trans (mul_le_mul_of_nonneg_left (bn f hf) (by positivity))
    · rw [(e σ).2.1, dn, S.det, pow_add]
    · rw [(e σ).2.2, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hx
      exact hx.elim (en σ x) (S.roots hw (by omega) σ x)

/-- Integral model of functions. -/
structure Frame (ρ : Rep p V) (ι : Type) where
  b : Module.Basis ι (K p) (V → K p)
  val (i x) : ‖b i x‖ ≤ 1
  invariant (i) : Fixed ρ (b i)
  shift (v i j) : ‖b.repr (fun x => b i (x + v)) j‖ ≤ 1

namespace Frame

variable {ι : Type} [Fintype ι] (A : Frame ρ ι)

private lemma coord_fixed {f} (hf : Fixed ρ f) (σ : Iq p) (i) :
    σ.val (A.b.repr f i) = A.b.repr f i := by
  have e : f = ∑ j, σ.val (A.b.repr f j) • A.b j := by
    ext x
    obtain ⟨y, rfl⟩ := (bijective ρ σ).2 x
    rw [← hf]
    conv_lhs => rw [← A.b.sum_repr f]
    simp [map_sum, A.invariant _ σ]
  conv_rhs => rw [e, A.b.repr_sum_self]

private def size (f) := ‖A.b.equivFun f‖

private lemma size_le {f c} (hc : 0 ≤ c) :
    A.size f ≤ c ↔ ∀ i, ‖A.b.repr f i‖ ≤ c := by
  rw [size, A.b.equivFun_apply, pi_norm_le_iff_of_nonneg hc]

private lemma pos (f) : 0 ≤ A.size f := norm_nonneg _

private lemma gap {f g} (hf : Fixed ρ f) (hg : Fixed ρ g) (h : A.size f < A.size g) :
    A.size f ≤ ‖(p.val : K p)‖ * A.size g := by
  rw [← not_le, A.size_le (A.pos _)] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  refine (A.size_le (mul_nonneg (norm_nonneg _) (A.pos _))).mpr fun i => ?_
  have e := ((A.size_le (A.pos _)).mp le_rfl i).trans_lt hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((A.size_le (A.pos _)).mp le_rfl j)
    (norm_nonneg _))
  obtain ⟨x, hx⟩ := exists_norm_eq_of_inertia_fixed _ (fun σ h => A.coord_fixed hf ⟨σ, h⟩ i)
  obtain ⟨y, hy⟩ := exists_norm_eq_of_inertia_fixed _ (fun σ h => A.coord_fixed hg ⟨σ, h⟩ j)
  rw [hx, hy] at e ⊢
  have ny : y ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt e)
  rw [Padic.norm_eq_zpow_neg_valuation ny] at e ⊢
  rw [Padic.norm_lt_pow_iff_norm_le_pow_sub_one, zpow_sub₀ (show (p.val : ℝ) ≠ 0 by exact_mod_cast p.prop.ne_zero),
    zpow_one, div_eq_inv_mul] at e
  rwa [norm_p]

private lemma bound (φ : (V → K p) →ₗ[K p] K p) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ‖φ (A.b i)‖ ≤ c) (f) :
    ‖φ f‖ ≤ A.size f * c := by
  conv_lhs => rw [← A.b.sum_repr f, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (A.pos _) hc)
    (fun i _ => ?_)
  rw [map_smul, norm_smul]
  exact mul_le_mul ((A.size_le (A.pos _)).mp le_rfl i) (h i) (norm_nonneg _) (A.pos _)

private def gauge : Gauge ρ where
  g := A.size
  pos f h := norm_pos_iff.mpr (by simpa)
  smul c f := by simp [size, norm_smul]
  add f g := by
    refine (A.size_le (le_max_of_le_left (A.pos _))).mpr (fun i => ?_)
    rw [map_add, Finsupp.add_apply]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max
      ((A.size_le (A.pos _)).mp le_rfl i) ((A.size_le (A.pos _)).mp le_rfl i))
  gap := A.gap
  shift v f := by
    refine (A.size_le (A.pos _)).mpr fun i => ?_
    let r : Module.End (K p) (V → K p) :=
      ⟨⟨fun g x => g (x + v), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact (A.bound (A.b.coord i ∘ₗ r) zero_le_one (fun j => A.shift v j i) f).trans_eq (mul_one _)

private lemma size_b (i) : A.size (A.b i) ≤ 1 := by
  classical
  refine (A.size_le zero_le_one).mpr (fun j => ?_)
  simp [Finsupp.single_apply]
  split <;> simp

private lemma val_le_size (f x) : ‖f x‖ ≤ A.size f :=
  (A.bound (LinearMap.proj x) zero_le_one (fun i => A.val i x) f).trans_eq (mul_one _)

/-- Trace divisibility on functions integral in the given model. -/
theorem trace (hp : 2 < p.val)
    {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y] [Fintype Y]
    (r : Rep p Y) (hc : IsLocallyConstant r) (hd : Module.finrank (ZMod p) Y < p.val)
    (i : Y →ₗ[ZMod p] V) (inj : Function.Injective i)
    (hi : ∀ σ y, ρ σ (i y) = i (r σ y)) :
    ∃ n ≤ Module.finrank (ZMod p) Y,
      (∀ σ, (r σ).det = (cycMod ℚ_[p] p σ.val).val ^ n) ∧
      ∀ f, (∀ j, ‖A.b.repr f j‖ ≤ 1) → ‖∑ y, f (i y)‖ ≤ ‖(p.val : K p)‖ ^ n := by
  obtain ⟨τ, hτ⟩ := exists_isTameGen p
  obtain ⟨L, hL, -⟩ := Radical.exists_of_gen _ (Module.finrank (ZMod p) Y).factorial_pos hτ
  obtain ⟨n, hn, hg, det, -⟩ := estimate A.gauge hp L r hc
    (fun m h h' => by rw [hL]; exact Nat.dvd_factorial h h') hd i inj hi
  refine ⟨n, hn, det, fun f hf => ?_⟩
  rw [show A.gauge.g = A.size from rfl] at hg
  have hb (j) : ‖collect i (A.b j) 0‖ ≤ ‖(p.val : K p)‖ ^ n :=
    (A.val_le_size _ _).trans ((hg _ (A.invariant j)).trans
      (mul_le_of_le_one_right (by positivity) (A.size_b j)))
  have := (A.bound (LinearMap.proj 0 ∘ₗ collect i)
    (show 0 ≤ ‖(p.val : K p)‖ ^ n by positivity)
    (by simpa only [LinearMap.comp_apply, LinearMap.proj_apply] using hb) f).trans
    (mul_le_of_le_one_left (by positivity) ((A.size_le zero_le_one).mpr hf))
  simpa [collect_apply] using this

include A in
theorem roots (hp : 2 < p.val) (L : Radical p) [Finite V]
    (hc : IsLocallyConstant ρ)
    (hD : ∀ n, 0 < n → n ≤ Module.finrank (ZMod p) V → n ∣ L.D)
    (hd : Module.finrank (ZMod p) V < p.val) :
    ∀ σ (x : k p), ((ρ σ).charpoly.map (algebraMap _ _)).IsRoot x →
      ∃ b : Multiset ℕ, b.card ≤ L.D ∧ x = (b.map (fun j => L.ω σ ^ (p.val ^ j))).prod := by
  let := Fintype.ofFinite V
  obtain ⟨_, _, _, _, h⟩ := estimate A.gauge hp L ρ hc hD hd LinearMap.id (fun _ _ => id) (fun _ _ => rfl)
  exact h

end Frame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings
