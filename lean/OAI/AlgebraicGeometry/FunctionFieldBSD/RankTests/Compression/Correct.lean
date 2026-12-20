module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Algebra

/-!
# Lower bound at a correct word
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
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "Reg" => Pos q → B
variable (T : Pos q → Matrix B B R)

def Sound (L : Matrix B B R) : Prop :=
  ∃ U : Matrix B B R, IsUnit U ∧ ∀ a b, v.e * L a b = v.e * U a b

structure Guided (L S : Matrix B B R) : Prop where
  unit : IsUnit S
  send : ∀ t a b, ∀ x ∈ dark v t, (S * path t L) a b * x ∈ pale v t
  lift : ∀ t, ∃ U : Matrix B B R, IsUnit U ∧
    ∀ a b, mask v t * (S * path t L) a b = U a b * mask v t

lemma guided (L : Matrix B B R) (c : v.Correct L) (h : Sound v L) :
    ∃ S, Guided v L S := by
  obtain ⟨S,s,vert,p,r⟩ := c
  obtain ⟨U,u,e⟩ := h
  refine ⟨S,s,?_,?_⟩
  · intro t
    cases t with
    | H => exact p
    | Hplus => exact r
    | full => intros; trivial
    | V => rw [show path .V L = 1 from rfl,mul_one]; exact vert
  intro t
  dsimp only [mask,path]
  split
  · refine ⟨_,s.mul u,fun a b => ?_⟩
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,e]; ring
  · exact ⟨S,s,by simp⟩


variable (S : Pos q → Matrix B B R)

def guidedOut (x : Reg → Z) (a : Reg) : Z :=
  ∑ b, weave (tprod k) S a b • passage k D T x b

omit [CommRing C] [Algebra k C] in
lemma guided_apply (x : Reg → Z) (a j) :
    guidedOut D T S x a j =
      ∑ b, (⨂ₜ[k] i, (S i * path (D.tag j i) (T i)) (a i) (b i)) * x b j := by
  let P i := path (D.tag j i) (T i)
  simp only [guidedOut,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    passage_apply,Pi.mul_apply,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]
  change (∑ c, _ * weave (tprod k) P c b) * _ = _
  rw [← Matrix.mul_apply, weave_mul _ tprod_mul_tprod]
  rfl

lemma guided_lands (h : ∀ i, Guided v (T i) (S i)) (x) (hx : ∀ b, x b ∈ X D v) (a) :
    guidedOut D T S x a ∈ Y D v := by
  intro j hj
  rw [guided_apply]
  exact Submodule.sum_mem _ (fun b _ => box_mul _ (fun i => (h i).send _ _ _) (hx b j hj))


lemma guided_source (h : ∀ i, Guided v (T i) (S i)) (x) :
    linked Z (post (selector D v) x) (post (selector D v) (guidedOut D T S x)) := by
  choose U unit eq using fun j i => (h i).lift (D.tag j i)
  apply linked_columns _ _ (fun j => weave (tprod k) (U j))
    (fun j => weave_unit _ rfl tprod_mul_tprod _ (unit j))
  intro a j
  simp only [post_apply,selector_apply,guided_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [weave,Matrix.of_apply,← mul_assoc,tprod_mul_tprod]
  congr 2
  exact funext fun i => eq j i _ _

lemma high [Fintype I] {n} (g : v.Good n) (c : Cutter D v)
    (correct : ∀ i, v.Correct (T i)) (sound : ∀ i, Sound v (T i)) :
    finrank k (LinearMap.ker (action D v T c)) ≤
      Fintype.card (Reg) * (finrank k (Y D v) - finrank k (X D v)) := by
  choose S h using fun i => guided v _ (correct i) (sound i)
  apply c.high _ (selector_inj D v g)
  intro x hx
  refine ⟨_,guided_lands D v T S h x hx, guided_source D v T S h x, ?_⟩
  apply linked_matrix _ _ (weave (tprod k) S)
    (weave_unit _ rfl tprod_mul_tprod _ (fun i => (h i).unit))
  intro a
  simp only [post_apply,guidedOut,map_sum,delta_smul]


lemma replace_product {ι : Type} (e : R) (f g : ι → R) (h : ∀ i, e * f i = e * g i)
    (s : Finset ι) : e * ∏ i ∈ s, f i = e * ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,← mul_assoc,h,mul_assoc,
      mul_left_comm,ih,mul_left_comm]

lemma sound_word {n} (G : ℤ → Matrix B B R) (idem : v.e * v.e = v.e)
    (u : ∀ z, IsUnit (v.e • G z + (1 - v.e) • 1)) (w : Len n → ℤ) :
    Sound v (word G w) := by
  let m := MultilinearMap.mkPiAlgebra k (Len n) R
  have one : m 1 = 1 := by simp [m]
  have mul (x y) : m x * m y = m (x*y) := by simp [m,Finset.prod_mul_distrib]
  refine ⟨_,weave_unit m one mul _ (fun j => u (w j)),fun a b => ?_⟩
  simp only [weave,word,m,Matrix.of_apply,MultilinearMap.mkPiAlgebra_apply]
  apply replace_product
  intro j
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_add,← mul_assoc,idem,← mul_assoc,mul_sub,mul_one,idem,sub_self,zero_mul,add_zero]

end Compress
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
