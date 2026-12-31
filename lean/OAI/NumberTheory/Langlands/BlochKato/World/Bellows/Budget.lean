module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.BlochKato.World.Fires
public import OAI.NumberTheory.Langlands.Reel.Quality
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Safe

/-!
# A uniform winding radius

Budgets away from the coefficient prime depend on the degree valuation.
The reel has bounded prime-to-coefficient part, so we can take one radius
working for all words (and primes on the retained exceptional list).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Packet EN Lab GaloisReciprocity Winding

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {ℓ : Nat.Primes} {k : ℕ}

theorem air_pos (C : Reel K) : 0 < airFactor C :=
  add_pos_of_pos_of_nonneg one_pos (finsum_nonneg fun p => finsum_nonneg (fun _ => (logPrime_pos p).le))

structure Fitted (C : Reel K) (ℓ : Nat.Primes) (c r : ℝ) : Prop where
  pos : 0 < r
  bound (k : ℕ) (p : Nat.Primes) (hp : p ∉ C.good) :
    budget ℓ c p (C.F k) * r ≤ 1 / airFactor C

theorem uniform (h : C.Quality ℓ) (c : ℝ) : ∃ r, Fitted C ℓ c r := by
  obtain ⟨d,hd⟩ := (h.cofinite.image (fun p => budget ℓ c p (C.F 0))).bddAbove
  have dm : 0 < max d 1 := lt_max_of_lt_right one_pos
  have u := one_div_pos.mpr (air_pos C)
  refine ⟨_ , div_pos u dm, fun k p hp => ?_⟩
  have e : budget ℓ c p (C.F k) = budget ℓ c p (C.F 0) := by
    unfold budget
    split
    · rfl
    rename_i ne
    obtain ⟨a,ha⟩ := h.primary k
    rw [ha]
    by_cases z : (C.F 0).d = 0
    · rw [z,zero_mul]
    have nd : ¬ p.val ∣ ℓ.val := mt (Nat.prime_dvd_prime_iff_eq p.prop ℓ.prop).mp ne
    rw [padicValNat.mul z (pow_ne_zero _ ℓ.prop.ne_zero),
      padicValNat.eq_zero_of_not_dvd (mt p.prop.dvd_of_dvd_pow nd), add_zero]
  rw [e,← mul_div_assoc, div_le_iff₀ dm, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hd ⟨p,hp,rfl⟩).trans (le_max_left ..)) u.le

def dial (C : Reel K) (p : Nat.Primes) (L : ℝ) : ℝ :=
  L / airFactor C * logPrime p

def speed (Z : ALab finiteKit) : ℝ := Real.sqrt (Real.log (Nat.card Z))

theorem dial_pos {L : ℝ} (hL : 0 < L) (p : Nat.Primes) : 0 < dial C p L :=
  mul_pos (div_pos hL (air_pos _)) (logPrime_pos p)

theorem speed_pos {Z : ALab finiteKit} (hn : 1 < Nat.card Z) : 0 < speed Z :=
  Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hn))

variable {D : C.Encoder ℓ} {c r : ℝ} {p : Nat.Primes}

theorem Fitted.safe (h : Fitted C ℓ c r)
    {ρ : ZpMatRep ℓ.val (AbsGal ℚ) (Fin D.n)}
    (hρ : ∀ σ, D.ρ k ((C.F k).proj σ) = ρ.red k σ)
    (hk : 0 < k) (hp : p ∉ C.good) {L} (hL : 0 < L)
    {Y Z : ALab finiteKit} (hy : Passive.Killed (ℓ.val ^ k) Y)
    (hz : Passive.Killed (ℓ.val ^ k) Z) (hne : 1 < Nat.card Z)
    {a : C.A k → (Y →+ Z)} (ha : D.Realizes k a) :
    Safe ρ c p (C.F k) k (dial C p L) (r * L * speed Z) Y Z a where
  m_pos := hk
  T_pos := dial_pos hL _
  L_pos := mul_pos (mul_pos h.pos hL) (speed_pos hne)
  killD := hy
  killE := hz
  nontrivial := hne
  bound := by
    refine (div_le_iff₀ (speed_pos hne)).mpr ?_
    let b := budget ℓ c p (C.F k)
    calc
      _ = b * r * (L * speed Z * logPrime p) := by unfold b; ring
      _ ≤ 1 / airFactor C * (L * speed Z * logPrime p) :=
        mul_le_mul_of_nonneg_right (h.bound k p hp)
          (mul_pos (mul_pos hL (speed_pos hne)) (logPrime_pos p)).le
      _ = _ := by unfold dial speed; ring
  carries _ _ _ e := by rw [← hρ,← hρ,e]
  coeff _ := by
    obtain ⟨A,hA⟩ := ha
    exact ⟨A, fun σ => by rw [← hρ,hA]⟩

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
