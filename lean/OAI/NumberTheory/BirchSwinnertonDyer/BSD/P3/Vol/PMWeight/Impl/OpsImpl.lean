module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Interpolate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Finite products with moment weights

In the chain estimate we use polynomial interpolation at degree `d`
(the test degree), expressing the moment of a product through moments
of factors, by a sum of length at most `(d+1)^l` (`l` the chain length)
with bounded coefficients. This length is moderate since `l` is
**polynomial**, not just moderate.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Polynomial

namespace BSD.P3.Vol

namespace PMWeight.Impl

universe i₀
variable {I : Type i₀} {C : I → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)]
  {A B : ∀ i, C i}
  {u v w a b : I → ℝ} {F G : ∀ i, Series (A i) (B i)}

lemma sum {J : I → Type*} [∀ i, Fintype (J i)]
    {F : ∀ i, J i → Series (A i) (B i)}
    (hcard : Moderate u (fun i => Fintype.card (J i)))
    (hf : PMWeight (fun j : Sigma J => u j.1) (fun j => a j.1) (fun j => b j.1)
      (fun j => w j.1) (fun j => F j.1 j.2)) :
    PMWeight u a b w (fun i => ∑ j, F i j) := by
  refine of_test fun K v r hu p hp hn => ?_
  simp only [map_sum, LinearMap.sum_apply]
  refine ScaledWeight.sum ((hcard.comp r).mono hu) ?_
  exact ((hf.reindex (fun t : Σ k, J (r k) => ⟨r t.1, t.2⟩)).mono
    (hu.comp Sigma.fst)).test (fun t => hp t.1) (hn.comp Sigma.fst)

variable [∀ i, CostLinear ℝ (C i)]

private lemma moderate_card {n d : I → ℕ} (hn : Poly u (fun i => n i))
    (hd : Moderate u (fun i => d i)) :
    Moderate u (fun i => Fintype.card (Fin (n i) → Fin (d i + 1))) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  simpa only [Real.exp_nat_mul, exp_ell, Nat.abs_cast, add_comm (1:ℝ)] using
    (hn.mul hd.ell).exp

section Chain

variable {n : I → ℕ} {M : ∀ i, Fin (n i + 1) → Formal (C i)}
  {a b w : ∀ i, Fin (n i) → ℝ}
  {F : ∀ i j, M i (src j) ⟶ M i (tgt j)}

private lemma chain_test
    (hn : Poly u (fun i => n i))
    (hf : PMWeight (fun j : Σ i, Fin (n i) => u j.1)
      (fun j => a j.1 j.2) (fun j => b j.1 j.2)
      (fun j => w j.1 j.2) (fun j => F j.1 j.2))
    {p : I → ℝ[X]}
    (hp : ∀ i, IsTest (∑ j, a i j) (∑ j, b i j) (p i))
    (hd : Moderate u (fun i => (p i).natDegree)) :
    Weight u (fun i => ∑ j, w i j)
      (fun i => moment (BSD.chain (X := M i) (F i)) (p i)) := by
  let q (i : I) (x : ℝ) := min 1 (max (-1) ((p i).eval x))
  have he (i : I) (x : ℝ) (hx : x ∈ Set.Icc (∑ j, a i j) (∑ j, b i j)) :
      (p i).eval x = q i x := by
    rcases abs_le.mp (hp i x hx) with ⟨hl,hr⟩
    unfold q
    rw [max_eq_right hl, min_eq_right hr]
  refine ScaledWeight.congr ?_ (fun i =>
    (Formal.Carried.chain_of_eq (M := M i) (a := a i) (b := b i) (f := F i)
      (fun j => hf.carried ⟨i,j⟩) le_rfl (q i) (he i)).symm)
  refine ScaledWeight.sum (moderate_card hn hd) (ScaledWeight.smul_moderate ?_ ?_)
  · let S := Σ i, Fin (n i) → Fin ((p i).natDegree + 1)
    refine ScaledWeight.chain (Z := fun x : S => fun i => (M x.1 i).base)
      (F := fun x i => moment (F x.1 i)
        (chebDual (a x.1 i) (b x.1 i) _ (x.2 i)))
      (b := fun x => w x.1) (hn.comp Sigma.fst) ?_
    exact (hf.reindex (fun x : Σ t : S, Fin (n t.1) => ⟨x.1.1, x.2⟩)).test_chebDual
      (n := fun x => (p x.1.1).natDegree) (fun x => x.1.2 x.2)
      (hd.comp (fun x : Σ t : S, Fin (n t.1) => x.1.1))
  · refine (Moderate.const _ 1).of_le' fun _ => ?_
    rw [abs_norm, Real.norm_eq_abs, abs_le]
    exact ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

end Chain

lemma chain {n : I → ℕ} {M : ∀ i, Fin (n i + 1) → Formal (C i)}
    {a b w : ∀ i, Fin (n i) → ℝ}
    {F : ∀ i j, M i (src j) ⟶ M i (tgt j)}
    (hn : Poly u (fun i => n i))
    (hf : PMWeight (fun j : Σ i, Fin (n i) => u j.1)
      (fun j => a j.1 j.2) (fun j => b j.1 j.2)
      (fun j => w j.1 j.2) (fun j => F j.1 j.2)) :
    PMWeight u (fun i => ∑ j, a i j) (fun i => ∑ j, b i j)
      (fun i => ∑ j, w i j) (fun i => BSD.chain (X := M i) (F i)) := by
  refine of_test fun K v r hu p hp hd => ?_
  refine chain_test (M := fun k => M (r k)) (a := fun k => a (r k)) (b := fun k => b (r k))
    (w := fun k => w (r k)) (F := fun k => F (r k)) (hu.trans (hn.comp r)) ?_ hp hd
  exact (hf.reindex (fun x : Σ k, Fin (n (r k)) => ⟨r x.1, x.2⟩)).mono (hu.comp Sigma.fst)

lemma comp {a' b' : I → ℝ} {D : ∀ i, C i} {G : ∀ i, Series (B i) (D i)}
    (hf : PMWeight u a b w F) (hg : PMWeight u a' b' v G) :
    PMWeight u (fun i => a i + a' i) (fun i => b i + b' i) (fun i => w i + v i)
      (fun i => F i ≫ G i) := by
  let M (i : I) : Fin (2+1) → Formal (C i) :=
    consV (.of (A i)) (consV (.of (B i)) (fun _ => .of (D i)))
  let pair (x y : I → ℝ) (i : I) : Fin 2 → ℝ := consV (x i) (fun _ => y i)
  let H (i : I) : ∀ j : Fin 2, M i (src j) ⟶ M i (tgt j) :=
    consV (F i) (consV (G i) (fun j => Fin.elim0 j))
  have h := chain (n := fun _ => 2) (M := M) (a := pair a a') (b := pair b b')
    (w := pair w v) (F := H) (Poly.const u _) ?_
  · simp only [Fin.sum_univ_two] at h
    refine h.congr fun i => ?_
    rw [chain_cons, chain_cons, chain_nil, Category.comp_id]
    rfl
  · refine PMWeight.cases (fun x => x.2 = 0) ?_ ?_
    · refine of_surjective (r := fun i => ⟨⟨i,0⟩, rfl⟩) ?_ hf
      rintro ⟨⟨i,j⟩,h⟩
      change j = 0 at h
      subst j
      exact ⟨i, rfl⟩
    · refine of_surjective (r := fun i => ⟨⟨i,1⟩, show (1 : Fin 2) ≠ 0 by decide⟩) ?_ hg
      rintro ⟨⟨i,j⟩,h⟩
      change j ≠ 0 at h
      have : j = 1 := by omega
      subst j
      exact ⟨i, rfl⟩

end PMWeight.Impl
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
