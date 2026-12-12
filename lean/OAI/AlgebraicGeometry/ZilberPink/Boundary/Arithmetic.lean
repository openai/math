module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Cell
import OAI.NumberTheory.Transcendence.Groups.Arith.Levels
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-!
# Unipotent arithmetic

Square-zero rational unipotents have powers in arithmetic subgroups.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type}
open Filter Topology Analytic
open scoped PointedDomain

private lemma denom {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, (d:ℂ) * q i ∈ (⊥ : Subring ℂ) := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos (fun _ _ => Rat.den_pos _), fun i => ?_⟩
  obtain ⟨m,hm⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  rw [hm,mul_comm _ m,Nat.cast_mul,mul_assoc,
    show ((q i).den:ℂ) * q i = (q i).num by exact_mod_cast Rat.den_mul_eq_num _]
  exact mul_mem (natCast_mem _ _) (intCast_mem _ _)

variable {G : QGrp} {g : G}

lemma mat_pow_sq (h : (G.mat g - 1)^2 = 0) (k : ℕ) :
    G.mat (g^k) = 1 + (k:ℂ) • (G.mat g - 1) := by
  let A := G.mat g - 1
  have e : G.mat g = 1 + A := (add_sub_cancel ..).symm
  change _ = 1 + (k:ℂ) • A
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_smul,add_zero]
    rfl
  | succ k ih =>
    rw [pow_succ]
    change G.mat (g^k) * G.mat g = _
    rw [ih,e,mul_add,mul_one,add_mul,smul_mul_assoc,← sq,
      show A^2 = 0 from h,smul_zero,add_zero,one_mul,Nat.cast_succ,
      add_smul,one_smul,add_assoc]

lemma power_mem (h : (G.mat g - 1)^2 = 0) (hg : g ∈ G.pts ℚ)
    {Γ : Subgroup G} (ha : Arithmetic Γ) :
    ∃ k : ℕ+, g ^ (k:ℕ) ∈ Γ := by
  obtain ⟨q,hq⟩ := hg
  obtain ⟨d,hd,hm⟩ := denom (fun i : G.n × G.n => q.val i.1 i.2)
  let A := (d:ℂ) • (G.mat g - 1)
  have one (i j) : (1 : Matrix G.n G.n ℂ) i j ∈ (⊥ : Subring ℂ) := by
    rw [one_apply]
    split <;> simp
  have int (i j) : A i j ∈ (⊥ : Subring ℂ) := by
    have e : G.mat g i j = (q.val i j : ℂ) := by
      change (G.sub.subtype g).val i j = _
      rw [← hq,GeneralLinearGroup.map_apply]
      rfl
    rw [show A i j = d * (G.mat g i j - (1 : Matrix G.n G.n ℂ) i j) by rfl,
      mul_sub,e]
    exact sub_mem (hm (i,j)) (mul_mem (natCast_mem _ _) (one i j))
  have p : G.mat (g^d) = 1 + A := mat_pow_sq h d
  have s : G.mat (g^d) * (1-A) = 1 := by
    have z : A*A = 0 := by
      dsimp only [A]
      rw [smul_mul_assoc,mul_smul_comm,← sq,h,smul_zero,smul_zero]
    rw [p,mul_sub,mul_one,add_mul,one_mul,z,add_zero,add_sub_cancel_right]
  have r : G.mat ((g^d)⁻¹) = 1-A := left_inv_eq_right_inv (g^d).val.inv_val s
  have hdg : g^d ∈ G.pts ℤ := by
    apply mem_subpoints_int.mpr
    rintro ⟨(_|_),i,j⟩ <;> apply Subring.mem_bot.mp
    · change G.mat (g^d) i j ∈ _
      rw [p]
      exact add_mem (one i j) (int i j)
    · change G.mat ((g^d)⁻¹) i j ∈ _
      rw [r]
      exact sub_mem (one i j) (int i j)
  obtain ⟨e,he,-,hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    ha.commensurable.1.1 ⟨_,hdg⟩
  refine ⟨⟨d*e, mul_pos hd he⟩,?_⟩
  change g^(d*e) ∈ Γ
  rw [pow_mul]
  exact hmem

lemma n_pow {H : Type} [Group H] (f : ℂ → H) (hf : ∀ t u, f (t+u) = f t * f u) (k : ℕ) :
    f 1 ^ k = f k := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero]
    exact mul_left_cancel (a := f 0) (by rw [mul_one,← hf,add_zero])
  | succ k ih => rw [pow_succ, ih, ← hf, Nat.cast_succ]

/-- A family of rational unipotents lies in the Zariski closure. -/
lemma unipotent_mem {Γ : Subgroup G} (ha : Arithmetic Γ) {C : Set G}
    (hc : ZClosed C) (hΓ : (Γ : Set G) ⊆ C) (f : (n → ℂ) → ℂ → G)
    (hf : ∀ t, Regular (fun v => f v t)) (hf' : ∀ v, Regular (f v))
    (add : ∀ v t u, f v (t+u) = f v t * f v u)
    (rat : ∀ σ v, G.gal σ (f v 1) = f (twist σ v) 1)
    (sq : ∀ v, (G.mat (f v 1) - 1)^2 = 0)
    (v t) : f v t ∈ C := by
  have hv : v ∈ zClosure {w | IsRationalPoint ℚ w} :=
    (zClosure_pi_isRationalPoint ℚ).ge trivial
  refine zClosure_minimal ?_ (hc.preimage (hf t)) hv
  intro w hw
  have hr : f w 1 ∈ G.pts ℚ := QGrp.mem_pts_iff.mpr fun σ hσ => by
    rw [rat, hw σ hσ]
  obtain ⟨k,hk⟩ := power_mem (sq w) hr ha
  let m (a : ℕ) := ((k.val * a : ℕ) : ℂ)
  have hm : Function.Injective m := fun _ _ h =>
    mul_left_cancel₀ k.ne_zero (Nat.cast_injective (R := ℂ) h)
  have ht : t ∈ zClosure (range m) :=
    (zClosure_eq_univ_of_infinite (infinite_range_of_injective hm)).ge trivial
  refine zClosure_minimal ?_ (hc.preimage (hf' w)) ht
  rintro _ ⟨a,rfl⟩
  change f w _ ∈ C
  dsimp only [m]
  rw [← n_pow _ (add w),pow_mul]
  exact hΓ (pow_mem hk a)

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
