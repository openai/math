module

public import OAI.NumberTheory.ABC.Zero.Statement
public import OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeIdealFiltration
import OAI.NumberTheory.ABC.Witt.Determinant
import all OAI.NumberTheory.ABC.Zero.Eliminate
import OAI.NumberTheory.ABC.Zero.Main
import OAI.NumberTheory.ABC.Zero.Wronskian

/-!
# Descent for the derivative ideal

The high-index projection argument from `OAI.NumberTheory.ABC.Zero` carries
through with certificates of ideal membership. For a determinant it suffices
to impose the index condition on one column.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero hiding eliminate eliminate_set eliminate_all kill_base descend project

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [CharP K p]
variable {F f : WP σ s K} {e a : ℕ} {d r : ℝ} {k l : Fin s}

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

private theorem DerivativeCertificate.tangent (hf : DerivativeCertificate p F e d r f)
    (i : σ) (k : Fin s) (n : ℕ) :
    DerivativeCertificate p F e d (r - n * P[k]) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub, D_apply]
    simpa [Finsupp.weight_single, wt] using ih.derivative (Finsupp.single (i, k) 1)

/-- Kill one tangent component in slot k by forming a Wronskian with
respect to its p-th root in slot k-1. -/
private theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) r f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump a * P[k]) (r - a * P[l]) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf₀ (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, hne', ?_, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * P[k]) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    -- In column zero, only the lower derivatives reduce the index.
    have col (x : Fin (n + 1)) : DerivativeCertificate p F e (a * P[k]) (r - a * P[l]) (M x 0) :=
      (hf.tangent i l x.val).mono le_rfl (by gcongr; omega)
    refine (DerivativeCertificate.det hM 0 col).mono ?_ le_rfl
    rw [Fintype.card_fin, jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) r f) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump^[t.card] a * P[k]) (r - jump^[t.card] a * P[l]) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf₀, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, hkill⟩ := ih
    obtain ⟨q, hq₀, hq, hqi, hpres⟩ := eliminate hkl i hg₀ hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq₀, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

local notation "b" => Fintype.card σ

/-- Eliminate all and take a power to build in some room for
further losses of index. -/
private theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) P[k] f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (rise b a * P[k]) ((b + 1 : ℝ) * P[k]) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_set hkl hf₀ hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, pow_ne_zero _ hq₀, (hq.pow (2 * (b + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (P[k]), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise b a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]

variable [NeZero s]

/-- Kill the base derivations by taking cheap further derivatives.
The top kills ensure nilpotency with exponent at most `p ^ k`. -/
private theorem kill_base (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e d r f)
    (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e d (r - t.card * P[k]) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, hf₀, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg₀ he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, hne, (hg.tangent i 0 n).mono le_rfl ?_, fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n

variable [PerfectRing K p] [Fintype σ]

/-- The level descent. -/
private theorem descend (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) P[k] f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F (e + 1) (rise b a * P[l]) P[l] g := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_all hkl ha hf₀ hf
  obtain ⟨u, hu₀, hu, _, hbase⟩ := kill_base hq₀ hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  have hp := (Fact.out (p := p.Prime)).ne_zero
  exact ⟨g, (pow_ne_zero_iff hp).mp hu₀, hu.root⟩

/-- Iterate to level zero, where the degree bound puts the polynomial
on the base slots alone. Twisting the coefficients by Frobenius then gives
a representation in the ideal after substitution of the corresponding
powers of the base slots.

Here we descend from level `k` having already taken `e` roots. -/
public theorem project (k a : ℕ) (hk : k < s) (he : e + k = s - 1)
    (ha : (rise b)^[k] a < p)
    (hf₀ : f ≠ 0)
    (hf : DerivativeCertificate p F e (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ (rise b)^[k] a ∧
      IdealRep p F ((p : ℝ) ^ (s - 1) * (rise b)^[k] a)
        (aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g) := by
  induction k generalizing a e f with
  | zero =>
    rw [Nat.add_zero] at he
    subst e
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    have hg : g ≠ 0 := fun h => hf₀ (by rw [h, map_zero])
    refine ⟨map (iterateFrobenius K p (s - 1)) g, ?_, (deg_one_nat_iff _).mp (hd.map _), ?_⟩
    · exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (RingHom.injective _))).mpr hg
    · have repr := hf.rep 0 (by simp)
      rw [invDeriv_zero, ← iterateFrobenius_def, rename_eq_aeval, map_aeval] at repr
      rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, RingHom.iterateFrobenius_comm]
      exact repr
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq₀, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf₀ hf
    exact ih _ (by omega) (by omega) ha hq₀ hq

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
