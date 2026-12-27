module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Detection

/-!
# Derivative weights

The Kolyvagin derivatives here use at most two primes. At each active
axis, weights transform by an affine law modulo `p`. Against a grid
of `p`-torsion with vanishing axis sums this gives covariance of the
weighted sum. Where the weights already transform by an exact sign
there's no need to assume `p`-torsion. (The `sign` scalars in this
calculation needn't even be signs.)

Applied to the failure `Packet.k` of signed equivariance of a balanced
`p`-root of the anti-symmetrized points, covariance gives a cocycle law.
After intertwining with points on a second curve we get a mod `p` cocycle
(`Packet.transfer`); `Packet.quiet` will later identify its point-valued
coboundary witnesses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol

lemma invPerm {α : Type*} (σ : Equiv.Perm α) (i : α) : σ⁻¹ (σ i) = i :=
  σ.symm_apply_apply i

lemma permInv {α : Type*} (σ : Equiv.Perm α) (i : α) : σ (σ⁻¹ i) = i :=
  σ.apply_symm_apply i

structure Gauge (p : Nat.Primes) (I : Type) where
  active : Prop
  base : I
  σ : Γ →* Equiv.Perm I
  lc : IsLocallyConstant σ
  sign : Γ → ℤ
  w : I → ℤ
  shift (g : Γ) :
    ∃ b : ℤ, (¬active → b = 0) ∧ ∀ i, (w (σ g i) : ZMod p) = ↑(sign g * w i + b)

namespace Gauge

variable {p : Nat.Primes} {I J M : Type}
    [Fintype I] [Fintype J] [AddCommGroup M]

def Quiet (x : Gauge p I) (g : Γ) : Prop :=
  ∀ i, x.w (x.σ g i) = x.sign g * x.w i

def dummy (p : Nat.Primes) : Gauge p Unit where
  active := False
  base := ()
  σ := 1
  lc := IsLocallyConstant.const _
  sign _ := 1
  w _ := 1
  shift _ := ⟨0, fun _ ↦ rfl, fun _ ↦ by simp⟩

lemma dummy_quiet (p : Nat.Primes) (g : Γ) : (dummy p).Quiet g := fun _ ↦ rfl

lemma smul_of_eq {m : M} (hm : p.val • m = 0) {a b : ℤ}
    (h : (a : ZMod p) = b) : a • m = b • m := by
  obtain ⟨k, hk⟩ : (p.val : ℤ) ∣ a - b :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, h, sub_self])
  rw [← sub_eq_zero, ← sub_smul, hk, mul_comm, mul_smul, natCast_zsmul, hm, smul_zero]

private lemma weight (x : Gauge p I) (g : Γ) (f : I → M)
    (h : x.Quiet g ∨ ((∀ i, p.val • f i = 0) ∧ (x.active → ∑ i, f i = 0))) :
    ∑ i, x.w (x.σ g i) • f i = x.sign g • ∑ i, x.w i • f i := by
  rcases h with h | ⟨ht, ht'⟩
  · simp_rw [Finset.smul_sum, h _, mul_smul]
  obtain ⟨b, hb, he⟩ := x.shift g
  have hf : b • ∑ i, f i = 0 := by
    by_cases ha : x.active
    · rw [ht' ha, smul_zero]
    · rw [hb ha, zero_smul]
  calc
    _ = ∑ i, (x.sign g * x.w i + b) • f i :=
      Finset.sum_congr rfl fun i _ ↦ smul_of_eq (ht i) (he i)
    _ = _ := by
      simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hf, add_zero]

/-- Grid with zero sums on active axes. -/
structure Balanced (x : Gauge p I) (y : Gauge p J) (f : I → J → M) : Prop where
  left : x.active → ∀ j, ∑ i, f i j = 0
  right : y.active → ∀ i, ∑ j, f i j = 0

/-- Sum over the grid against the two weights (`x` summed first). -/
def weighted (x : Gauge p I) (y : Gauge p J) (f : I → J → M) : M :=
  ∑ j, y.w j • ∑ i, x.w i • f i j

lemma covariance (x : Gauge p I) (y : Gauge p J) (g : Γ) (f : I → J → M)
    (h : x.Quiet g ∧ y.Quiet g ∨ (∀ i j, p.val • f i j = 0) ∧ Balanced x y f) :
    x.weighted y (fun i j ↦ f ((x.σ g)⁻¹ i) ((y.σ g)⁻¹ j)) =
      (x.sign g * y.sign g) • x.weighted y f := by
  let s j := ∑ i, x.w i • f i j
  have hx (j) : ∑ i, x.w i • f ((x.σ g)⁻¹ i) j = x.sign g • s j := by
    rw [← Equiv.sum_comp (x.σ g)]
    simp_rw [invPerm]
    apply weight
    exact h.imp And.left fun h ↦ ⟨fun i ↦ h.1 i j, fun ha ↦ h.2.left ha j⟩
  have hy : ∑ j, y.w (y.σ g j) • s j = y.sign g • x.weighted y f := by
    apply weight
    refine h.imp And.right ?_
    rintro ⟨ht, hb⟩
    constructor
    · intro j
      unfold s
      simp_rw [Finset.smul_sum, smul_comm p.val, ht, smul_zero, Finset.sum_const_zero]
    · intro ha
      unfold s
      rw [Finset.sum_comm]
      simp_rw [← Finset.smul_sum, hb.right ha, smul_zero, Finset.sum_const_zero]
  rw [weighted, ← Equiv.sum_comp (y.σ g)]
  simp_rw [invPerm, hx, smul_comm (y.w _) (x.sign g)]
  rw [← Finset.smul_sum, hy, mul_smul]

lemma smul_weighted (x : Gauge p I) (y : Gauge p J)
    {T : Type} [DistribSMul T M] [SMulCommClass T ℤ M]
    (t : T) (f : I → J → M) :
    t • x.weighted y f = x.weighted y (fun i j ↦ t • f i j) := by
  unfold weighted
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm t (y.w j), Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ smul_comm t (x.w i) _)

variable {x : Gauge p I} {y : Gauge p J}

lemma Balanced.sub {f f' : I → J → M} (hf : Balanced x y f) (hf' : Balanced x y f') :
    Balanced x y (fun i j ↦ f i j - f' i j) :=
  ⟨fun ha j ↦ by rw [Finset.sum_sub_distrib, hf.left ha, hf'.left ha, sub_self],
   fun ha i ↦ by rw [Finset.sum_sub_distrib, hf.right ha, hf'.right ha, sub_self]⟩

lemma Balanced.perm {f : I → J → M} (hf : Balanced x y f)
    (r : Equiv.Perm I) (s : Equiv.Perm J) :
    Balanced x y (fun i j ↦ f (r i) (s j)) :=
  ⟨fun ha j ↦ (Equiv.sum_comp r (f · (s j))).trans (hf.left ha _),
   fun ha i ↦ (Equiv.sum_comp s (f (r i))).trans (hf.right ha _)⟩

lemma Balanced.map {f : I → J → M} (hf : Balanced x y f)
    {N : Type} [AddCommGroup N] (φ : M →+ N) :
    Balanced x y (fun i j ↦ φ (f i j)) :=
  ⟨fun ha j ↦ by rw [← map_sum, hf.left ha, map_zero],
   fun ha i ↦ by rw [← map_sum, hf.right ha, map_zero]⟩

private lemma correct {f g : I → J → M}
    (hf : Balanced x y f) (n : ℕ) (hg : ∀ i j, n • g i j = f i j) :
    ∃ k : I → J → M, (∀ i j, n • k i j = f i j) ∧
      (x.active → ∀ j, ∑ i, k i j = 0) ∧
      ((∀ i, ∑ j, g i j = 0) → ∀ i, ∑ j, k i j = 0) := by
  classical
  by_cases ha : x.active
  · refine ⟨fun i j ↦ g i j - if i = x.base then ∑ r, g r j else 0, ?_, ?_, ?_⟩
    · intro i j
      beta_reduce
      split
      · simp_rw [smul_sub, Finset.smul_sum, hg, hf.left ha, sub_zero]
      · rw [sub_zero, hg]
    · intro _ j
      simp [Finset.sum_sub_distrib]
    · intro h i
      by_cases hi : i = x.base
      · simp_rw [_root_.ite_eq_left hi, Finset.sum_sub_distrib, h i]
        rw [Finset.sum_comm]
        simp_rw [h, Finset.sum_const_zero, sub_self]
      · simp_rw [_root_.ite_eq_right hi, sub_zero, h]
  · exact ⟨g, hg, (fun h ↦ (ha h).elim), id⟩

lemma Balanced.divide {f : I → J → M} (hf : Balanced x y f) (n : ℕ)
    (surj : ∀ m : M, ∃ r, n • r = m) :
    ∃ g : I → J → M, (∀ i j, n • g i j = f i j) ∧ Balanced x y g := by
  choose g hg using fun i j ↦ surj (f i j)
  have hf' : Balanced y x (fun j i ↦ f i j) := ⟨hf.right, hf.left⟩
  obtain ⟨k, hk, hy, -⟩ := correct (g := fun j i ↦ g i j) hf' n (fun j i ↦ hg i j)
  obtain ⟨l, hl, hx, h⟩ := correct (g := fun i j ↦ k j i) hf n (fun i j ↦ hk j i)
  exact ⟨l, hl, hx, fun ha ↦ h (hy ha)⟩

end Gauge

open Common Gauge
abbrev seven : Nat.Primes := ⟨7, by decide⟩

/-- Auxiliary quadratic character, ramified at 7. -/
structure Scenario where
  χ : Γ →* ℤˣ
  lc : IsLocallyConstant χ
  τ : Γ
  neg : χ τ = -1
  ram : τ ∈ (ratPlace seven).inertia
  away {ℓ : Nat.Primes} (h : ℓ ≠ seven) {g} (hg : g ∈ (ratPlace ℓ).inertia) : χ g = 1
  inert {p ℓ} (h : Admissible p ℓ) : χ (F ℓ) = -1

/-- Points indexed by two finite axes, equivariant on the quadratic field,
with whole trace vanishing on every active axis. -/
structure Packet {p : Nat.Primes} {I J : Type} [Fintype I] [Fintype J]
    (E : EC ℚ) (S : Scenario) (x : Gauge p I) (y : Gauge p J) where
  P : I → J → E.pts Ω
  pos (g : Γ) (hg : S.χ g = 1) (i : I) (j : J) :
    g • P i j = P (x.σ g i) (y.σ g j)
  balanced : Balanced x y P

namespace Packet

variable {p : Nat.Primes} {I J : Type} [Fintype I] [Fintype J]
    {E : EC ℚ} {S : Scenario} {x : Gauge p I} {y : Gauge p J}
    (A : Packet E S x y)

/-- Anti-symmetrization. -/
def B (i : I) (j : J) :=
  A.P i j - S.τ • A.P ((x.σ S.τ)⁻¹ i) ((y.σ S.τ)⁻¹ j)

lemma B_neg (g : Γ) (hg : S.χ g = -1) (i : I) (j : J) :
    A.B i j = A.P i j - g • A.P ((x.σ g)⁻¹ i) ((y.σ g)⁻¹ j) := by
  have h : S.χ (g⁻¹ * S.τ) = 1 := by rw [map_mul, map_inv, hg, S.neg, inv_mul_cancel]
  have hp := A.pos _ h ((x.σ S.τ)⁻¹ i) ((y.σ S.τ)⁻¹ j)
  simp only [map_mul, map_inv, Equiv.Perm.mul_apply, permInv] at hp
  rw [← hp, ← mul_smul, mul_inv_cancel_left]
  rfl

private lemma B_eq (g : Γ) (i : I) (j : J) :
    (S.χ g).val • (g • A.B ((x.σ g)⁻¹ i) ((y.σ g)⁻¹ j)) = A.B i j := by
  rcases Int.units_eq_one_or (S.χ g) with hg|hg
  · have h : S.χ (g*S.τ) = -1 := by rw [map_mul, hg, one_mul, S.neg]
    rw [hg, Units.val_one, one_smul, A.B_neg _ h i j, B, smul_sub, A.pos g hg, permInv,
      permInv, ← mul_smul, map_mul, map_mul, mul_inv_rev, mul_inv_rev]
    rfl
  · have h : S.χ g⁻¹ = -1 := by rw [map_inv, hg]; rfl
    rw [hg, Units.val_neg, Units.val_one, neg_one_smul, A.B_neg g hg i j, A.B_neg _ h, smul_sub,
      ← mul_smul, mul_inv_cancel, one_smul, map_inv, map_inv, inv_inv, inv_inv, permInv,
      permInv, neg_sub]

lemma exists_root :
    ∃ f : I → J → E.pts Ω, (∀ i j, p.val • f i j = A.B i j) ∧ Balanced x y f := by
  have h : Balanced x y A.B :=
    A.balanced.sub ((A.balanced.perm _ _).map (DistribSMul.toAddMonoidHom _ S.τ))
  exact h.divide p.val (E.surjective_nsmul (algebraMap ℚ Ω) p.val)

def R := A.exists_root.choose

lemma root (i : I) (j : J) : p.val • A.R i j = A.B i j := A.exists_root.choose_spec.1 i j

lemma balanced_root : Balanced x y A.R := A.exists_root.choose_spec.2

def k (g : Γ) (i : I) (j : J) :=
  (S.χ g).val • (g • A.R ((x.σ g)⁻¹ i) ((y.σ g)⁻¹ j)) - A.R i j

lemma balanced_k (g : Γ) : Balanced x y (A.k g) :=
  (((A.balanced_root.perm _ _).map (DistribSMul.toAddMonoidHom _ g)).map
    ((S.χ g).val • AddMonoidHom.id _)).sub A.balanced_root

lemma tors_k (g : Γ) (i : I) (j : J) : p.val • A.k g i j = 0 := by
  rw [k, smul_sub, smul_comm p.val, smul_comm p.val, A.root, A.B_eq, A.root, sub_self]

private lemma k_mul (g h : Γ) (i : I) (j : J) :
    A.k (g*h) i j = A.k g i j + (S.χ g).val • (g • A.k h ((x.σ g)⁻¹ i) ((y.σ g)⁻¹ j)) := by
  rw [k, k, k, smul_sub, smul_sub, smul_comm g (S.χ h).val]
  rw [add_comm, sub_add_sub_cancel, map_mul, Units.val_mul, map_mul, map_mul, mul_inv_rev,
    mul_inv_rev, mul_smul, mul_smul]
  rfl

/-- Weighted root. -/
def U := x.weighted y A.R

/-- Signed derivative. -/
def deriv (g : Γ) := x.weighted y (A.k g)

lemma tors_deriv (g : Γ) : p.val • A.deriv g = 0 := by
  rw [deriv, smul_weighted]
  simp [A.tors_k, weighted]

lemma deriv_mul (g h : Γ) :
    A.deriv (g * h) = A.deriv g +
      ((S.χ g).val * (x.sign g * y.sign g)) • (g • A.deriv h) := by
  unfold deriv
  rw [mul_smul, smul_comm _ g, ← covariance x y g (A.k h)
    (Or.inr ⟨A.tors_k h, A.balanced_k h⟩), smul_weighted _ _ g, smul_weighted]
  simp only [weighted, A.k_mul, smul_add, Finset.sum_add_distrib]

lemma quiet (g : Γ) (hx : x.Quiet g) (hy : y.Quiet g) :
    A.deriv g = ((S.χ g).val * (x.sign g * y.sign g)) • (g • A.U) - A.U := by
  unfold deriv U
  rw [mul_smul, smul_comm _ g, ← covariance x y g A.R (Or.inl ⟨hx, hy⟩),
    smul_weighted _ _ g, smul_weighted]
  simp only [weighted, k, smul_sub, Finset.sum_sub_distrib]

lemma lc_deriv : IsLocallyConstant A.deriv := by
  let r (g : Γ) (i : I) (j : J) :=
    E.galPts.ρ g (E.galPtsEquiv.symm (A.R i j))
  have hr : IsLocallyConstant r :=
    (IsLocallyConstant.iff_continuous _).mpr
      (continuous_pi fun _ ↦ continuous_pi fun _ ↦
        CRep.continuous_ρ continuous_id continuous_const)
  exact (hr.prodMk (S.lc.prodMk (x.lc.prodMk y.lc))).comp fun a ↦
    x.weighted y fun i j ↦
      a.2.1.val • E.galPtsEquiv (a.1 (a.2.2.1⁻¹ i) (a.2.2.2⁻¹ j)) - A.R i j

variable {E' : EC ℚ}

/-- Intertwining condition for transferring the signed derivative. -/
def Compatible (E E' : EC ℚ) (S : Scenario) (x : Gauge p I) (y : Gauge p J)
    (T : E.pts Ω →+ E'.pts Ω) : Prop :=
  ∀ (g : Γ) (m : E.pts Ω),
    T (((S.χ g).val * (x.sign g * y.sign g)) • (g • m)) = g • T m

lemma transfer (T : E.pts Ω →+ E'.pts Ω) (hT : Compatible E E' S x y T) :
    ∃ c : (V E' p).Z1, ∀ g, valV (c g) = T (A.deriv g) := by
  choose z hz using fun g ↦ valV_range (p := p) (x := T (A.deriv g))
    (by rw [← map_nsmul, A.tors_deriv, map_zero])
  refine ⟨.mk z ?_ ?_, hz⟩
  · have h : (Function.invFun (valV (p := p))) ∘ T ∘ A.deriv = z := by
      funext g
      rw [Function.comp_apply, Function.comp_apply, ← hz]
      exact Function.leftInverse_invFun valV_injective _
    rw [← h]
    exact ((A.lc_deriv.comp T).comp _).continuous
  · intro g h
    apply valV_injective
    rw [map_add, valV_ρ, hz, hz, hz, A.deriv_mul, map_add, hT]

end Packet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
