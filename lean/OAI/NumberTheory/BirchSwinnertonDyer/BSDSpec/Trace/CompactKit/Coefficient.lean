module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit.SVD
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block

/-!
# Turning balance into equations

A balanced tuple in a Zariski closed group has all its adjoints there.
Apply reduction to larger balanced tuples, made to express regular
functions as matrix coefficients.

For a coefficient vanishing on the group, the functional kills the
span of the vector's orbit. That span is invariant under the tuple
and hence under its adjoints by balance.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit

open Matrix
open scoped Kronecker

variable {ι m n : Type} [Fintype ι]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ## Closure of balance -/

lemma Balanced.trivial : Balanced (fun _ : ι => (1 : Mat n)) := by
  let s : SVD n := (1, 1, 0)
  refine ⟨fun _ => s, fun _ => ?_, ?_⟩
  · rw [s.svd]
    change (1 : Mat n) * ex 0 * (1 : Mat n)ᴴ = 1
    rw [ex_zero, conjTranspose_one, mul_one, mul_one]
  · have h : s.B = 0 := sub_self _
    simp [h]

/-! The dual takes inverse transpose: combine entrywise conjugation
with the adjoint inverse via negated-log SVD. -/

section dual

def bar : Mat n →+* Mat n := (starRingEnd ℂ).mapMatrix

lemma bar_adj (A : Mat n) : bar Aᴴ = (bar A)ᴴ := rfl

lemma bar_real (f : n → ℝ) : bar (D f) = D f := by
  ext i j
  change star ((D f) i j) = _
  by_cases h : i = j <;> simp [D, h]

def barU (u : Uni n) : Uni n :=
  ⟨bar u.val, mem_unitaryGroup_iff'.mpr (by
    rw [star_eq_conjTranspose, ← bar_adj, ← map_mul, ulinv, map_one])⟩

lemma Balanced.barred {A : ι → Mat n} (h : Balanced A) :
    Balanced (fun i => bar (A i)) := by
  obtain ⟨s, hs, lo⟩ := h
  let t (i : ι) : SVD n := (barU (s i).l, barU (s i).r, (s i).y)
  refine ⟨t, fun i => ?_, ?_⟩
  · dsimp only
    rw [← hs, SVD.svd, SVD.svd, map_mul, map_mul, bar_adj]
    unfold ex
    rw [bar_real]
    rfl
  · have eq (i) : (t i).B = bar (s i).B := by
      simp only [SVD.B, pad, map_sub, map_mul, bar_adj, bar_real]
      rfl
    simp only [eq, ← map_sum, lo, map_zero]

lemma Balanced.dagger {x : ι → GL n ℂ} (h : Balanced (fun i => (x i).val)) :
    Balanced (fun i => (x i)⁻¹.valᴴ) := by
  obtain ⟨s, hs, lo⟩ := h
  refine ⟨fun i => (s i).flip, fun i => ?_, ?_⟩
  · have e : (s i).mat = x i := Units.ext (hs i)
    rw [SVD.flip_mat, e]
    rfl
  · have eq (t : SVD n) : t.flip.B = -t.B := by
      have neg (u : Uni n) : pad u (-t.y) = -pad u t.y := by
        have d : D (-t.y) = -D t.y := by
          ext i j
          by_cases h : i = j <;> simp [D, h]
        rw [pad, d, Matrix.mul_neg, Matrix.neg_mul, pad]
      change pad t.l (-t.y) - pad t.r (-t.y) = _
      rw [neg, neg, SVD.B]
      abel
    simp only [eq, Finset.sum_neg_distrib, lo, neg_zero]

lemma Balanced.dual {x : ι → GL n ℂ} (h : Balanced (fun i => (x i).val)) :
    Balanced (fun i => (x i)⁻¹.valᵀ) := by
  have e (A : Mat n) : bar Aᴴ = Aᵀ := by
    ext i j
    exact star_star _
  simpa only [e] using h.dagger.barred

end dual

/-! Direct sums: blockwise padding preserves imbalance. -/

section sum

def blocks : Mat m × Mat n →+* Mat (m ⊕ n) where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := fromBlocks_one
  map_zero' := fromBlocks_zero
  map_mul' _ _ := by rw [fromBlocks_multiply]; simp
  map_add' _ _ := by rw [fromBlocks_add]; simp

lemma blocks_adj (A : Mat m) (B : Mat n) : blocks (Aᴴ,Bᴴ) = (blocks (A,B))ᴴ := by
  change _ = (fromBlocks A 0 0 B)ᴴ
  rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  rfl

lemma blocks_mul (A C : Mat m) (B E : Mat n) :
    blocks (A,B) * blocks (C,E) = blocks (A*C,B*E) :=
  (map_mul blocks _ _).symm

def bu (u : Uni m) (v : Uni n) : Uni (m ⊕ n) :=
  ⟨blocks (u.val, v.val), mem_unitaryGroup_iff'.mpr (by
    rw [star_eq_conjTranspose, ← blocks_adj, blocks_mul, ulinv, ulinv]
    exact map_one blocks)⟩

lemma blocks_D (f : m → ℝ) (g : n → ℝ) :
    D (Sum.elim f g) = blocks (D f, D g) := by
  change _ = fromBlocks (D f) 0 0 (D g)
  rw [D, D, D, fromBlocks_diagonal]
  exact congrArg diagonal (funext fun i => by cases i <;> rfl)

def SVD.both (s : SVD m) (t : SVD n) : SVD (m ⊕ n) :=
  (bu s.l t.l, bu s.r t.r, Sum.elim s.y t.y)

lemma SVD.both_mat (s : SVD m) (t : SVD n) :
    (s.both t).mat.val = blocks (s.mat.val, t.mat.val) := by
  have e : ex (s.both t).y = blocks (ex s.y, ex t.y) := by
    unfold ex
    rw [← blocks_D]
    exact congrArg D (funext fun i => by cases i <;> rfl)
  rw [svd, svd, svd, e]
  change blocks (s.l.val,t.l.val) * _ * (blocks (s.r.val,t.r.val))ᴴ = _
  rw [← blocks_adj, blocks_mul, blocks_mul]

lemma SVD.both_B (s : SVD m) (t : SVD n) :
    (s.both t).B = blocks (s.B,t.B) := by
  have e (u) (v) : pad (bu u v) (Sum.elim s.y t.y) = blocks (pad u s.y, pad v t.y) := by
    change blocks (u.val,v.val) * _ * (blocks (u.val,v.val))ᴴ = _
    rw [blocks_D, ← blocks_adj, blocks_mul, blocks_mul]
    rfl
  change pad (bu s.l t.l) (Sum.elim s.y t.y) - pad (bu s.r t.r) (Sum.elim s.y t.y) = _
  rw [e, e, ← map_sub]
  rfl

lemma bzero {s : ι → SVD m} {t : ι → SVD n}
    (lo : ∑ i, (s i).B = 0) (hi : ∑ i, (t i).B = 0) :
    ∑ i, ((s i).B, (t i).B) = 0 :=
  Prod.ext (Prod.fst_sum.trans lo) (Prod.snd_sum.trans hi)

lemma Balanced.blocks_sum {A : ι → Mat m} {B : ι → Mat n}
    (ha : Balanced A) (hb : Balanced B) : Balanced (fun i => blocks (A i,B i)) := by
  obtain ⟨s, hs, lo⟩ := ha
  obtain ⟨t, ht, hi⟩ := hb
  refine ⟨fun i => (s i).both (t i), fun i => by rw [SVD.both_mat, hs, ht], ?_⟩
  simp only [SVD.both_B, ← map_sum]
  rw [bzero lo hi, map_zero]

end sum

/-! Tensor product: add log singular values, so imbalance transforms
additively through the tangent of the Kronecker product. -/

section tensor

def tu (u : Uni m) (v : Uni n) : Uni (m × n) :=
  ⟨u.val ⊗ₖ v.val, mem_unitaryGroup_iff'.mpr (by
    rw [star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul, ulinv, ulinv,
      one_kronecker_one])⟩

def tangent : Mat m × Mat n →+ Mat (m × n) where
  toFun p := p.1 ⊗ₖ (1 : Mat n) + (1 : Mat m) ⊗ₖ p.2
  map_zero' := by simp
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, add_kronecker, kronecker_add]
    abel

def SVD.tandem (s : SVD m) (t : SVD n) : SVD (m × n) :=
  (tu s.l t.l, tu s.r t.r, fun i => s.y i.1 + t.y i.2)

lemma SVD.tandem_mat (s : SVD m) (t : SVD n) :
    (s.tandem t).mat.val = s.mat.val ⊗ₖ t.mat.val := by
  have e : ex (s.tandem t).y = ex s.y ⊗ₖ ex t.y := by
    change ex (fun _ => _ + _) = _
    simp only [ex, D, diagonal_kronecker_diagonal, Real.exp_add, Complex.ofReal_mul]
  rw [svd, svd, svd, e]
  change (s.l.val ⊗ₖ t.l.val) * _ * (s.r.val ⊗ₖ t.r.val)ᴴ = _
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

lemma SVD.tandem_B (s : SVD m) (t : SVD n) :
    (s.tandem t).B = tangent (s.B,t.B) := by
  have d : D (s.tandem t).y =
      D s.y ⊗ₖ (1 : Mat n) + (1 : Mat m) ⊗ₖ D t.y := by
    change D (fun _ => _ + _) = _
    rw [← diagonal_one, ← diagonal_one (n := m)]
    simp only [D, diagonal_kronecker_diagonal, diagonal_add, Complex.ofReal_add,
      mul_one, one_mul]
  have e (u) (v) : pad (tu u v) (s.tandem t).y =
      tangent (pad u s.y, pad v t.y) := by
    change (u.val ⊗ₖ v.val) * _ * (u.val ⊗ₖ v.val)ᴴ = _
    simp only [d, conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
      ← mul_kronecker_mul, Matrix.mul_one, urinv]
    rfl
  change pad (tu s.l t.l) _ - pad (tu s.r t.r) _ = _
  rw [e, e, ← map_sub]
  rfl

lemma Balanced.tensor {A : ι → Mat m} {B : ι → Mat n}
    (ha : Balanced A) (hb : Balanced B) : Balanced (fun i => A i ⊗ₖ B i) := by
  obtain ⟨s, hs, lo⟩ := ha
  obtain ⟨t, ht, hi⟩ := hb
  refine ⟨fun i => (s i).tandem (t i), fun i => by rw [SVD.tandem_mat, hs, ht], ?_⟩
  simp only [SVD.tandem_B, ← map_sum, bzero lo hi, map_zero]

end tensor

/-! ## Matrix coefficients on GL -/

def Coeff (x : ι → GL n ℂ) (f : GL n ℂ → ℂ) : Prop :=
  ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
    (R : GL n ℂ →* Mat m) (u v : m → ℂ),
    Balanced (fun i => R (x i)) ∧
    (∀ g, R (star g) = (R g)ᴴ) ∧
    ∀ g, f g = u ⬝ᵥ (R g *ᵥ v)

variable {x : ι → GL n ℂ}

lemma Coeff.entry {R : GL n ℂ →* Mat m}
    (b : Balanced (fun i => R (x i))) (h : ∀ g, R (star g) = (R g)ᴴ) (i j) :
    Coeff x (fun g => R g i j) := by
  refine ⟨m, inferInstance, inferInstance, R, Pi.single i 1, Pi.single j 1,
    b, h, fun g => ?_⟩
  simp

lemma Coeff.const (c : ℂ) : Coeff x (fun _ => c) := by
  refine ⟨Unit, inferInstance, inferInstance, 1, fun _ => c, fun _ => 1,
    Balanced.trivial, fun _ => conjTranspose_one.symm, fun g => ?_⟩
  simp [dotProduct]

variable {f k : GL n ℂ → ℂ}

lemma Coeff.add (hf : Coeff x f) (hk : Coeff x k) :
    Coeff x (fun g => f g + k g) := by
  obtain ⟨m,_,_,R,u,v,b,h,hf⟩ := hf
  obtain ⟨m',_,_,R',u',v',b',h',hk⟩ := hk
  refine ⟨m ⊕ m', inferInstance, inferInstance,
    blocks.toMonoidHom.comp (R.prod R'), Sum.elim u u', Sum.elim v v',
    b.blocks_sum b', fun g => ?_, fun g => ?_⟩
  · change blocks (R _, R' _) = _
    rw [h, h', blocks_adj]
    rfl
  · change f _ + k _ = _ ⬝ᵥ (fromBlocks (R g) 0 0 (R' g) *ᵥ _)
    rw [hf, hk, fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type, Function.comp_def]

def pairV (u : m → ℂ) (v : n → ℂ) := fun (x : m × n) => u x.1 * v x.2

omit [DecidableEq m] [DecidableEq n] in
lemma pair_dot (u v : m → ℂ) (s t : n → ℂ) :
    pairV u s ⬝ᵥ pairV v t = (u ⬝ᵥ v) * (s ⬝ᵥ t) := by
  rw [dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_mul_mul_comm (u i) (s j) (v i) (t j)

omit [DecidableEq m] [DecidableEq n] in
lemma pair_act (A : Mat m) (B : Mat n) (u v) :
    (A ⊗ₖ B) *ᵥ pairV u v = pairV (A *ᵥ u) (B *ᵥ v) :=
  funext fun x => pair_dot (A x.1) u (B x.2) v

lemma Coeff.mul (hf : Coeff x f) (hk : Coeff x k) :
    Coeff x (fun g => f g * k g) := by
  obtain ⟨m,_,_,R,u,v,b,h,hf⟩ := hf
  obtain ⟨m',_,_,R',u',v',b',h',hk⟩ := hk
  let S : GL n ℂ →* Mat (m × m') :=
    { toFun := fun g => R g ⊗ₖ R' g
      map_one' := by rw [map_one, map_one, one_kronecker_one]
      map_mul' := fun _ _ => by rw [map_mul, map_mul, mul_kronecker_mul] }
  refine ⟨_, inferInstance, inferInstance, S, pairV u u', pairV v v', b.tensor b',
    fun g => ?_, fun g => ?_⟩
  · change R _ ⊗ₖ R' _ = _
    rw [h, h', ← conjTranspose_kronecker]
    rfl
  · change f _ * k _ = _ ⬝ᵥ ((R _ ⊗ₖ R' _) *ᵥ _)
    rw [hf, hk, pair_act, pair_dot]

def dual : GL n ℂ →* Mat n where
  toFun g := g⁻¹.valᵀ
  map_one' := by simp
  map_mul' _ _ := by rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]

lemma dual_star (g : GL n ℂ) : dual (star g) = (dual g)ᴴ := by
  change (star g)⁻¹.valᵀ = _
  rw [← star_inv]
  rfl

/-- Any regular function is computed as a matrix coefficient
in an adjoint-preserving representation which sends our tuple
to another balanced tuple. -/
lemma coefficient (b : Balanced (fun i => (x i).val)) (hf : f ∈ regGL n) :
    Coeff x f := by
  induction hf using regAlong_induction with
  | entry i j =>
    exact Coeff.entry (R := Units.coeHom _) b (fun _ => rfl) i j
  | invEntry i j =>
    exact Coeff.entry (R := dual) b.dual dual_star j i
  | const c => exact Coeff.const c
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

/-- Adjoint membership from balance and Zariski closedness. -/
public lemma Balanced.adjoint_mem {M : Subgroup (GL n ℂ)}
    (b : Balanced (fun i => (x i).val))
    (hM : ZClosed (M : Set (GL n ℂ))) (hx : ∀ i, x i ∈ M) (i) :
    star (x i) ∈ M := by
  refine hM ?_
  intro f hf vanish
  obtain ⟨p,_,_,R,u,v,bal,adj,form⟩ := coefficient b hf
  let W := Submodule.span ℂ ((fun g => R g *ᵥ v) '' M)
  have mem (g) (hg : g ∈ M) : R g *ᵥ v ∈ W :=
    Submodule.subset_span ⟨g,hg,rfl⟩
  have keeps j : Keeps (R (x j)) W := by
    have sub : W ≤ W.comap (toLin' (R (x j))) := by
      rw [show W = Submodule.span ℂ _ from rfl, Submodule.span_le]
      rintro _ ⟨g,hg,rfl⟩
      change _ *ᵥ _ ∈ W
      rw [mulVec_mulVec, ← map_mul]
      exact mem _ (M.mul_mem (hx j) hg)
    exact fun _ hw => sub hw
  have zero (w) (hw : w ∈ W) : u ⬝ᵥ w = 0 := by
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g,hg,rfl⟩ := h
      rw [← form]
      exact vanish g hg
    | zero => simp
    | add _ _ _ _ a c => simp [a,c]
    | smul _ _ _ a => simp [a]
  rw [form, adj]
  exact zero _ (bal.reduces keeps i v (by simpa using mem 1 M.one_mem))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit
