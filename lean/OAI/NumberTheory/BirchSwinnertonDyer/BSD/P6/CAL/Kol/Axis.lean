module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Gauge

/-!
# Prime axes

We use an axis `ℤ/(ℓ+1)` at an admissible prime `ℓ`. Galois acts affinely
through a dihedral group. Inertia at `ℓ` turns the axis, while at `7`
it supplies a reflection. We build a derivative weight, with extra
symmetry under the latter decomposition group.

If neighbouring packets are related on reduction (`Packet.Link`), then
the reduction of the signed derivative at a turn is a cyclic boundary sum,
computed in terms of the weighted root of the preceding packet. It is
nonzero if Frobenius squared detects that packet's derivative.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common
abbrev Index (ℓ : Nat.Primes) := ZMod (ℓ.val + 1)

structure Axis (S : Scenario) (p ℓ : Nat.Primes) where
  odd : 2 < p.val
  prime : Admissible p ℓ
  σ : Γ →* Equiv.Perm (Index ℓ)
  lc : IsLocallyConstant σ
  affine (g : Γ) (i : Index ℓ) :
    σ g i = ((S.χ g).val : Index ℓ) * i + σ g 0
  unram (r : Nat.Primes) (h : r.val ≠ 2) (h' : r ≠ ℓ)
    (g : Γ) (hg : g ∈ (ratPlace r).inertia) (plus : S.χ g = 1) :
    σ g = 1
  turn : ∃ g ∈ (ratPlace ℓ).inertia, ∀ i, σ g i = i + 1

namespace Axis

variable {S : Scenario} {p ℓ : Nat.Primes}

def project (X : Axis S p ℓ) : Index ℓ →+* ZMod p := ZMod.castHom X.prime.dvd _

def coord (X : Axis S p ℓ) (i : Index ℓ) : ZMod p :=
  X.project (i - X.σ S.τ i) / 2

lemma diff (X : Axis S p ℓ) (g : Γ) (i j : Index ℓ) :
    X.σ g i - X.σ g j = ((S.χ g).val : Index ℓ) * (i-j) := by
  rw [X.affine g i, X.affine g j, add_sub_add_right_eq_sub, mul_sub]

lemma coord_diff (X : Axis S p ℓ) (i j : Index ℓ) :
    X.coord i - X.coord j = X.project (i-j) := by
  unfold coord
  rw [← sub_div, ← map_sub, sub_sub_sub_comm, X.diff, S.neg,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
    sub_neg_eq_add, map_add, ← mul_two, mul_div_cancel_right₀ _ (odd_two X.odd)]

private lemma coord_action (X : Axis S p ℓ) (g : Γ) (i j : Index ℓ) :
    X.coord (X.σ g i) - X.coord (X.σ g j) =
      ((S.χ g).val : ZMod p) * (X.coord i - X.coord j) := by
  rw [coord_diff, coord_diff, X.diff, map_mul, map_intCast]

/-- Representative, odd as a function. -/
def rep (a : ZMod p) : ℤ :=
  (a/2).val - ((-a)/2).val

lemma rep_cast (hp : 2 < p.val) (a : ZMod p) : (rep a : ZMod p) = a := by
  unfold rep
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ← sub_div, sub_neg_eq_add, ← mul_two,
    mul_div_cancel_right₀ _ (odd_two hp)]

lemma rep_neg (a : ZMod p) : rep (-a) = -rep a := by rw [rep, rep, neg_neg, neg_sub]

def gauge (X : Axis S p ℓ) : Gauge p (Index ℓ) where
  active := True
  base := 0
  σ := X.σ
  lc := X.lc
  sign g := (S.χ g).val
  w i := rep (X.coord i)
  shift g := by
    refine ⟨rep (X.coord (X.σ g 0)) - (S.χ g).val * rep (X.coord 0),
      fun h ↦ (h trivial).elim, fun i ↦ ?_⟩
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, rep_cast X.odd]
    rw [sub_eq_neg_add, ← add_assoc, ← sub_eq_iff_eq_add, ← sub_eq_add_neg, ← mul_sub,
      X.coord_action]

lemma cast_w (X : Axis S p ℓ) (i : Index ℓ) :
    (X.gauge.w i : ZMod p) = i.val + (X.gauge.w 0 : ZMod p) := by
  change (rep (X.coord i) : ZMod p) = i.val + (rep (X.coord 0) : ZMod p)
  rw [rep_cast X.odd, rep_cast X.odd, ← sub_eq_iff_eq_add, X.coord_diff, sub_zero]
  exact (congrArg X.project (ZMod.natCast_zmod_val i).symm).trans (map_natCast _ _)

lemma quiet (X : Axis S p ℓ) (g : Γ) (h : X.σ S.τ * X.σ g = X.σ g * X.σ S.τ) :
    X.gauge.Quiet g := by
  intro i
  change rep (X.coord (X.σ g i)) = (S.χ g).val * rep (X.coord i)
  rw [coord, coord, ← Equiv.Perm.mul_apply, h, Equiv.Perm.mul_apply, X.diff,
    map_mul, map_intCast, mul_div_assoc]
  rcases Int.units_eq_one_or (S.χ g) with hg|hg
  · simp [hg]
  · simp [hg, rep_neg]

lemma quiet_seven (X : Axis S p ℓ) (g : Γ) (hg : g ∈ (ratPlace seven).decomp) :
    X.gauge.Quiet g := by
  apply X.quiet
  have hcon : g * S.τ * g⁻¹ ∈ (ratPlace seven).inertia :=
    ((ratPlace seven).decomp_le_normalizer_inertia hg S.τ).mp S.ram
  have h := X.unram seven (by decide) (Ne.symm (fun h ↦ X.prime.ne_seven (congrArg _ h))) _
    ((ratPlace seven).inertia.mul_mem hcon ((ratPlace seven).inertia.inv_mem S.ram))
    (by rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (S.χ g),
      mul_inv_cancel_right, mul_inv_cancel])
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h.symm

lemma quiet_sq (X : Axis S p ℓ) (g : Γ) (hg : S.χ g = -1) : X.gauge.Quiet (g ^ 2) := by
  have h : X.σ (g ^ 2) = 1 := by
    ext i
    rw [sq, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, X.affine,
      X.affine g i, hg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_one_mul, neg_add_rev, neg_neg, neg_add_cancel_comm]
  exact X.quiet _ (by rw [h, mul_one, one_mul])

lemma trivial_inertia (X : Axis S p ℓ) {r : Nat.Primes}
    (h₂ : r.val ≠ 2) (h₇ : r ≠ seven) (h : r ≠ ℓ)
    {g : Γ} (hg : g ∈ (ratPlace r).inertia) :
    X.σ g = 1 :=
  X.unram r h₂ h g hg (S.away h₇ hg)

lemma quiet_local (X : Axis S p ℓ) {r : Nat.Primes} (h₂ : r.val ≠ 2) (h : r ≠ ℓ)
    {g : Γ} (hg : g ∈ (ratPlace r).decomp) (hi : r ≠ seven → g ∈ (ratPlace r).inertia) :
    X.gauge.Quiet g := by
  by_cases h₇ : r = seven
  · subst r; exact X.quiet_seven g hg
  · exact X.quiet _ (by rw [X.trivial_inertia h₂ h₇ h (hi h₇), mul_one, one_mul])

variable {M : Type} [AddCommGroup M]

private lemma val_succ {i : Index ℓ} (h : i ≠ -1) : (i+1).val = i.val + 1 := by
  have hne : i.val ≠ ℓ.val := fun e ↦ h (ZMod.val_injective _ (e.trans (ZMod.val_neg_one _).symm))
  have hi := ZMod.val_lt i
  calc
    _ = ((↑(i.val + 1) : Index ℓ)).val := by rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    _ = _ := ZMod.val_natCast_of_lt (by omega)

/-- Discrete derivative identity: the cyclic wrap is essential here. -/
lemma boundary (X : Axis S p ℓ) (f : Index ℓ → M) (h : ∑ i, f i = 0)
    (hp : ∀ i, p.val • (f (i-1) - f i) = 0) :
    ∑ i, X.gauge.w i • (f (i-1) - f i) = -((ℓ.val + 1) • f (-1)) := by
  let w (i : Index ℓ) : ℤ := i.val + X.gauge.w 0
  have hd (i : Index ℓ) :
      (w (i+1) - w i) • f i = f i - if i = -1 then (ℓ.val + 1) • f i else 0 := by
    unfold w
    rw [add_sub_add_right_eq_sub]
    split
    · next hi =>
        subst i
        rw [neg_add_cancel, ZMod.val_zero, ZMod.val_neg_one, Nat.cast_zero, zero_sub, neg_smul,
          natCast_zsmul, add_smul, one_smul]
        abel
    · next hi =>
        rw [val_succ hi, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_smul, sub_zero]
  calc
    _ = ∑ i, w i • (f (i-1) - f i) :=
      Finset.sum_congr rfl fun i _ ↦ Gauge.smul_of_eq (hp i)
        (by unfold w; rw [Int.cast_add, Int.cast_natCast]; exact X.cast_w i)
    _ = ∑ i, (w (i+1) - w i) • f i := by
      simp_rw [smul_sub, sub_smul, Finset.sum_sub_distrib]
      rw [← Equiv.sum_comp (Equiv.addRight 1)]
      change ∑ i, w (i+1) • f (i+1-1) - _ = _
      simp_rw [add_sub_cancel_right]
    _ = _ := by simp [hd, Finset.sum_sub_distrib, h]

end Axis

/-- Reduction map with just the properties to detect a derivative at a prime. -/
structure Screen (E : EC ℚ) (p ℓ : Nat.Primes) where
  M : Type
  [add : AddCommGroup M]
  red : E.pts Ω →+ M
  inertia (g : Γ) (hg : g ∈ (ratPlace ℓ).inertia) (u : E.pts Ω) :
    red (g • u) = red u
  frob {u v} : red u = red v → red (F ℓ • u) = red (F ℓ • v)
  test (u : E.pts Ω) (ht : p.val • (F ℓ ^ 2 • u - u) = 0)
    (h : (ℓ.val + 1) • red (F ℓ • u) = 0) : F ℓ ^ 2 • u - u = 0

attribute [instance] Screen.add

namespace Packet
open Gauge

variable {S : Scenario} {p ℓ : Nat.Primes} {E : EC ℚ}
    {X : Axis S p ℓ} {J : Type} [Fintype J] {y : Gauge p J}
    {A : Packet E S X.gauge y}
    {A' : Packet E S y (dummy p)}
    {D : Screen E p ℓ}

/-- The packet at `ℓ` reduces to Frobenius of the preceding packet. -/
def Link (D : Screen E p ℓ)
    (A : Packet E S X.gauge y) (A' : Packet E S y (dummy p)) : Prop :=
  ∀ i j, D.red (A.P i j) = D.red (F ℓ • A'.P j ())

namespace Link

private lemma anti (h : Link D A A') (i) (j) :
    D.red (A.B i j) = D.red (F ℓ • A'.B j ()) := by
  have hf := S.inert X.prime
  rw [A.B_neg _ hf, A'.B_neg _ hf, smul_sub, map_sub, map_sub, h, D.frob (h _ _)]

private lemma root (h : Link D A A') (i) (j) :
    (ℓ.val + 1) • D.red (A.R i j) = (ℓ.val + 1) • D.red (F ℓ • A'.R j ()) := by
  obtain ⟨k, hk⟩ := X.prime.dvd
  have aux (u v : D.M) (e : p.val • u = p.val • v) :
      (ℓ.val + 1) • u = (ℓ.val + 1) • v := by rw [hk, mul_comm, mul_smul, mul_smul, e]
  apply aux
  rw [← map_nsmul, ← map_nsmul, smul_comm p.val, A.root, A'.root, h.anti]

private lemma column (h : Link D A A')
    (g : Γ) (hg : g ∈ (ratPlace ℓ).inertia) (h₁ : ∀ i, X.σ g i = i+1)
    (h₂ : y.σ g = 1) (j : J) :
    D.red (∑ i, X.gauge.w i • A.k g i j) =
      -((ℓ.val + 1) • D.red (F ℓ • A'.R j ())) := by
  have hplus := S.away (fun he ↦ X.prime.ne_seven (congrArg _ he)) hg
  let f (i : Index ℓ) := D.red (A.R i j)
  have hf : ∑ i, f i = 0 := by
    unfold f
    rw [← map_sum, A.balanced_root.left trivial, map_zero]
  have hk (i : Index ℓ) : D.red (A.k g i j) = f (i-1) - f i := by
    have hi : (X.gauge.σ g)⁻¹ i = i-1 :=
      (X.σ g).injective ((permInv _ i).trans
        (show X.σ g (i-1) = i by rw [h₁, sub_add_cancel]).symm)
    rw [k, hi, h₂, inv_one, Equiv.Perm.one_apply, hplus, Units.val_one, one_smul, map_sub,
      D.inertia g hg]
  have hp (i : Index ℓ) : p.val • (f (i-1) - f i) = 0 := by
    rw [← hk, ← map_nsmul, A.tors_k, map_zero]
  rw [map_sum]
  simp_rw [map_zsmul, hk]
  rw [X.boundary f hf hp]
  exact congrArg Neg.neg (h.root _ j)

private lemma at_turn (h : Link D A A')
    (g : Γ) (hg : g ∈ (ratPlace ℓ).inertia) (h₁ : ∀ i, X.σ g i = i+1)
    (h₂ : y.σ g = 1) :
    D.red (A.deriv g) = -((ℓ.val + 1) • D.red (F ℓ • A'.U)) := by
  have hu : A'.U = ∑ j, y.w j • A'.R j () := by simp [U, weighted, dummy]
  rw [deriv, weighted, map_sum, hu, Finset.smul_sum, map_sum, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, h.column g hg h₁ h₂, smul_comm (F ℓ), map_zsmul,
    smul_comm (ℓ.val + 1), smul_neg]

lemma nonzero (h : Link D A A')
    (hi : ∀ g ∈ (ratPlace ℓ).inertia, y.σ g = 1)
    (hq : y.Quiet (F ℓ ^ 2))
    (hs : y.sign (F ℓ ^ 2) = 1)
    (he : A'.deriv (F ℓ ^ 2) ≠ 0) :
    ∃ g ∈ (ratPlace ℓ).inertia, A.deriv g ≠ 0 := by
  obtain ⟨g, hg, hg₁⟩ := X.turn
  refine ⟨g, hg, fun hd ↦ he ?_⟩
  have ht := h.at_turn g hg hg₁ (hi g hg)
  rw [hd, map_zero, eq_comm, neg_eq_zero] at ht
  have hder : A'.deriv (F ℓ ^ 2) = F ℓ ^ 2 • A'.U - A'.U := by
    rw [A'.quiet _ hq (dummy_quiet p _), hs, show (dummy p).sign (F ℓ ^ 2) = 1 from rfl,
      map_pow, S.inert X.prime, neg_one_sq, Units.val_one, mul_one, mul_one, one_smul]
  rw [hder]
  exact D.test _ (by rw [← hder, A'.tors_deriv]) ht

end Link
end Packet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
