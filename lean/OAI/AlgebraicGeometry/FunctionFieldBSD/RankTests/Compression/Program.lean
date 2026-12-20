module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Algebra
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Decoding.Gang
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Decoding.Grid

/-!
# Compiling the action into a gate
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Compress
open Detection PiTensorProduct
open scoped TensorProduct

variable {C R I : Type} [CommRing C] [Algebra k C] [CommRing R] [Algebra k R] {q : ℕ}
variable (D : Test C q) (v : Vault k C R I)

local notation "A" => (⨂[k] _ : Pos q, R)
local notation "Z" => D.Col → A
local notation "Out" => D.Row → A
open Decode

variable {Λ M : Type} [DecidableEq M]
variable {n : ℕ}
variable (G : ℤ → Matrix M M R) (L : ℤ → Λ → Matrix M M k)

local notation "P" => Pins (Pos q) n
local notation "W" => Fin (dim D v)
local notation "Row" => Len n → M
local notation "Reg" => Pos q → Row

def words (w : P → ℤ) (i : Pos q) : Matrix (Row) (Row) R :=
  word G (fun j => w (i,j))


variable [Fintype Λ]

lemma atom (read : Reads G L) (t : Tag) :
    ∃ f : MultilinearMap k (fun _ : Len n => Option Λ → k) R,
      ∀ (w : Len n → ℤ) (a b : Row), f (fun j => signal (L (w j)) (a j) (b j)) =
        path t (word G w) a b := by
  let p (l : Option Λ) (r : R) : (Option Λ → k) →ₗ[k] R :=
    (LinearMap.proj l).smulRight r
  let m := MultilinearMap.mkPiAlgebra k (Len n) R
  unfold path
  by_cases e : uses t = true
  · obtain ⟨u,v,h⟩ := read
    refine ⟨m.compLinearMap (fun _ => p none u + ∑ l, p (some l) (v l)),fun w a b => ?_⟩
    rw [ite_eq_left e,MultilinearMap.compLinearMap_apply,word,Matrix.of_apply]
    unfold m
    rw [MultilinearMap.mkPiAlgebra_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [h]
    simp only [LinearMap.add_apply,LinearMap.sum_apply,p,LinearMap.smulRight_apply,
      LinearMap.proj_apply,signal,opt,Matrix.add_apply,Matrix.sum_apply,
      Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Algebra.smul_def]
    simp [Matrix.one_apply,mul_comm]
  · refine ⟨m.compLinearMap (fun _ => p none 1),fun w a b => ?_⟩
    rw [ite_eq_right e,← weave_one m (by simp [m]),weave,Matrix.of_apply,
      MultilinearMap.compLinearMap_apply]
    congr 1
    funext j
    simp [p,signal,opt,Algebra.smul_def,Matrix.one_apply]


omit [CommRing C] [Algebra k C] in
lemma read_current (read : Reads G L) :
    ∃ f : MultilinearMap k (fun _ : P => Option Λ → k) Z,
      ∀ (w : P → ℤ) (a b : P → M),
        f (fun p => signal (L (w p)) (a p) (b p)) =
          current k D (words G w) (curry a) (curry b) := by
  choose f hf using atom (n := n) G L read
  refine ⟨MultilinearMap.pi (fun j => MultilinearMap.domDomCongr
    (Equiv.sigmaEquivProd (Pos q) (Len n))
    ((PiTensorProduct.tprod k).compMultilinearMap (fun i => f (D.tag j i)))), fun w a b => ?_⟩
  funext j
  rw [MultilinearMap.pi_apply,MultilinearMap.domDomCongr_apply,
    MultilinearMap.compMultilinearMap_apply,current]
  congr 1
  exact funext fun i => hf _ (curry w i) (curry a i) (curry b i)


lemma frac_operator {H S U : Type}
    [Fintype H] [Fintype S] [Fintype U] [DecidableEq H] [DecidableEq U]
    (e : S ≃ U) (a : Module.End k (U → H → k))
    (m : Matrix (H × S) (H × S) k)
    (h : ∀ i j x y, m (i,x) (j,y) = a (Pi.single (e y) (Pi.single j 1)) (e x) i) :
    frac m = (finrank k (LinearMap.range a) : ℝ) /
      (Fintype.card H * (Fintype.card U : ℝ)) := by
  classical
  let f : (U → H → k) ≃ₗ[k] (H × S → k) :=
    { toFun := fun x p => x (e p.2) p.1
      invFun := fun x u i => x (i,e.symm u)
      left_inv := fun x => funext fun u => by simp
      right_inv := fun x => funext fun p => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := Module.Basis.ofEquivFun f
  have eq j y : b (j,y) = Pi.single (e y) (Pi.single j 1) := by
    rw [show b = _ from rfl,Module.Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq]
    ext ⟨i,x⟩
    by_cases ne : x = y <;> simp [f,ne,Pi.single_apply]
  have ma : m = LinearMap.toMatrix b b a := by
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [h,LinearMap.toMatrix_apply,eq,Module.Basis.ofEquivFun_repr_apply]
    rfl
  rw [frac,Matrix.rank_eq_finrank_range_toLin m b b,ma,Matrix.toLin_toMatrix,
    Fintype.card_prod,Fintype.card_congr e,Nat.cast_mul]

lemma program [Fintype M] (read : Reads G L) (c : Cutter D v) :
    ∃ g : Program k Λ P W, ∀ w : P → ℤ,
      frac (run g (L ∘ w)) =
        (finrank k (LinearMap.range (action D v (words G w) c)) : ℝ) /
          (dim D v * (Fintype.card (Reg) : ℝ)) := by
  obtain ⟨f,hf⟩ := read_current (n := n) D G L read
  refine ⟨fun i j => (LinearMap.proj i ∘ₗ c.b ∘ₗ delta D v ∘ₗ
    LinearMap.mulRight k (c.a (Pi.single j 1))).compMultilinearMap f,fun w => ?_⟩
  refine (frac_operator (Equiv.curry ..) (action D v (words G w) c) _ ?_).trans
    (by rw [Fintype.card_fin])
  intro i j x y
  simp only [run,Matrix.of_apply,Function.comp_apply,LinearMap.compMultilinearMap_apply,
    hf,LinearMap.comp_apply,LinearMap.mulRight_apply,LinearMap.proj_apply,
    action,cuts.op,post_apply,passage_apply]
  rw [Finset.sum_eq_single ((Equiv.curry ..) y)]
  · rw [Pi.single_eq_same]; rfl
  · intro b _ ne
    rw [Pi.single_eq_of_ne ne,map_zero,mul_zero]
  · simp

end Compress
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
