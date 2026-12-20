module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Rectangles.Recipe
public import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor

/-!
# Rank decoder
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Decode
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.MatrixApprox
open Rectangle
open scoped Kronecker


variable {S : Type} [Fintype S]

lemma correct [DecidableEq S] (A : Matrix S S k)
    {b : ℝ} (h : (1-b) * Fintype.card S ≤ A.rank) :
    ∃ X, LowRank (b * Fintype.card S) (1 - A * X) := by
  obtain ⟨L,R,e⟩ := op_to_rank A
  refine ⟨R * L, ?_⟩
  have z : L * (1 - A * (R * L)) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e,
      Matrix.one_mul,Matrix.mul_one,sub_self]
  have r : A.rank ≤ L.rank := calc
    _ = (L*A*R).rank := by rw [e,Matrix.rank_one,Fintype.card_fin]
    _ ≤ _ := (Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_left ..)
  unfold LowRank
  have r' := (Nat.cast_le (α := ℝ)).mpr r
  have a := (Nat.cast_le (α := ℝ)).mpr (Matrix.rank_add_rank_le_card_of_mul_eq_zero z)
  rw [Nat.cast_add] at a
  linarith

variable {I J : Type} {b e : ℝ}

/-- Thresholds for a single point and message. -/
def reads (b e : ℝ) (A : J → Matrix S S k) (j : J) : Prop :=
  (1-b) * Fintype.card S ≤ (A j).rank ∧
    ∀ j', j' ≠ j → (A j').rank ≤ e * Fintype.card S

variable [Fintype J] [DecidableEq S]

/-- An operator approximately acts Bob-locally after local Alice precomposition. -/
def Gets {G : Type} [Fintype G] [DecidableEq G]
    (d : ℝ) (A : Matrix (S × G) (S × G) k) (B : Matrix G G k) : Prop :=
  ∃ R, LowRank (d * Fintype.card (S × G)) (1 ⊗ₖ B - A * alice G R)

section
variable {G : Type} [Fintype G] [DecidableEq G]

lemma Gets.one : Gets 0 (1 : Matrix (S × G) _ k) 1 := by
  refine ⟨1, ?_⟩
  simp [alice, LowRank.zero]

lemma Gets.mul {d d' : ℝ} {A A' : Matrix (S × G) (S × G) k} {B B'}
    (h : Gets d A B) (h' : Gets d' A' B') :
    Gets (d+d') (A*A') (B*B') := by
  obtain ⟨R,p⟩ := h
  obtain ⟨R',p'⟩ := h'
  refine ⟨R' * R, ?_⟩
  have sum := (p.mul_right (1 ⊗ₖ B')).add ((p'.mul_right (alice G R)).mul_left A)
  simpa only [add_mul,Matrix.sub_mul,Matrix.mul_sub,alice,Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul,one_mul,mul_one,sub_add_sub_cancel] using sum

lemma Gets.byStage (T : I × J → Matrix G G k) (M : I × J → Matrix S S k)
    (i : I) (j : J) (he : 0 ≤ e) (h : reads b e (fun j => M (i,j)) j) :
    Gets (b + Fintype.card J * e) (stage T M i) (T (i,j)) := by
  classical
  obtain ⟨R,p⟩ := correct (M (i,j)) h.1
  let W (j : J) := M (i,j) ⊗ₖ T (i,j)
  have drop : LowRank (Fintype.card J * (e * Fintype.card S * Fintype.card G))
      (stage T M i - W j) := by
    have q (j' : J) : LowRank (e * Fintype.card S * Fintype.card G)
        (W j' - if j' = j then W j else 0) := by
      split
      · subst j'
        exact sub_self (W j) ▸ (LowRank.zero.mono (by positivity))
      · rw [sub_zero]
        exact LowRank.kronecker (h.2 _ ‹_›) (LowRank.width _)
    simpa only [stage,W,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      using LowRank.sum q
  refine ⟨R, ?_⟩
  have err := (p.kronecker (LowRank.width (T (i,j)))).sub (drop.mul_right (alice G R))
  have cut : W j * alice G R = (M (i,j) * R) ⊗ₖ T (i,j) := by
    simp [W,alice,← Matrix.mul_kronecker_mul]
  rw [sub_kronecker, Matrix.sub_mul, cut, sub_sub_sub_cancel_right] at err
  exact err.mono (by rw [Fintype.card_prod, Nat.cast_mul]; exact le_of_eq (by ring))

end

variable [AddCommGroup J] [Fintype I] [DecidableEq I] [DecidableEq J]
local notation "G" => (I → J)

def tr (k : Type) [Field k] (g : G) : Matrix (G) (G) k :=
  basisMap k (g + ·)

def shift (k : Type) [Field k] (ij : I × J) : Matrix (G) (G) k :=
  tr k (Pi.single ij.1 ij.2)

lemma message (M : I × J → Matrix S S k) (g : G) (he : 0 ≤ e)
    (h : ∀ i, reads b e (fun j => M (i,j)) (g i)) :
    Gets (Fintype.card I * (b + Fintype.card J * e))
      (recipe (shift k) M Finset.univ.toList) (tr k g) := by
  let f i : G := Pi.single i (g i)
  have run (l : List I) :
      Gets (l.length * (b + Fintype.card J * e))
        (recipe (shift k) M l) (tr k (l.map f).sum) := by
    induction l with
    | nil =>
      simpa [recipe,tr,← Function.id_def] using Gets.one (S := S) («G» := I → J) (k := k)
    | cons i l ih =>
      have add (x y : G) : tr k (x+y) = tr k x * tr k y := by
        unfold tr
        rw [← basisMap_comp]
        congr 1
        funext _
        exact add_assoc ..
      rw [recipe,List.length_cons,List.map_cons,List.sum_cons,add,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact (Gets.byStage _ _ _ _ he (h i)).mul ih
  have s : ∑ i, f i = g := by ext; simp [f, Pi.single_apply]
  simpa [s] using run Finset.univ.toList

variable (M : (I → J) → I × J → Matrix S S k)

def mux (ij : I × J) : Matrix (S × G) (S × G) k :=
  Matrix.blockDiagonal (fun g => M g ij)

section
omit [DecidableEq S] [AddCommGroup J]

lemma app_mux {C : Catalog k (I × J)} {δ}
    (h : ∀ g, App C δ (ofMatrices (M g))) :
    App C δ (ofMatrices (mux M)) := by
  refine (App.pi h).iso (Tuple.Iso.symm ?_)
  refine ⟨(LinearEquiv.funCongrLeft k k (Equiv.prodComm G S)).trans
      (LinearEquiv.curry k k G S),
    fun a v => funext fun g => funext fun x => ?_⟩
  change (mux M a).mulVec v (x,g) = (M g a).mulVec (fun i => v (i,g)) x
  simp [mux, Matrix.blockDiagonal_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

abbrev flip : (S × G) × G ≃ (S × G) × G :=
  (Equiv.prodAssoc ..).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..)).trans
    (Equiv.prodAssoc ..).symm)

def gather (A : G → Matrix (S × G) (S × G) k) : Matrix ((S × G) × G) ((S × G) × G) k :=
  (Matrix.blockDiagonal A).submatrix flip flip

omit [Fintype S] [Fintype J] [DecidableEq I] in
lemma gather_apply (A : G → Matrix (S × G) (S × G) k) (x g i y h j) :
    gather A ((x,g),i) ((y,h),j) = if g = h then A g (x,i) (y,j) else 0 := by
  simp [gather, flip, Matrix.blockDiagonal_apply]

lemma gather_mul (A B : G → Matrix (S × G) (S × G) k) :
    gather (fun g => A g * B g) = gather A * gather B := by
  unfold gather
  rw [Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

end

lemma gather_recipe (l : List I) :
    gather (fun g => recipe (shift k) (M g) l) = recipe (shift k) (mux M) l := by
  induction l with
  | nil =>
    change (Matrix.blockDiagonal 1).submatrix flip flip = 1
    rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]
  | cons i l ih =>
    have e : gather (fun g => stage (shift k) (M g) i) = stage (shift k) (mux M) i := by
      ext ⟨⟨x,g⟩,u⟩ ⟨⟨y,h⟩,v⟩
      by_cases eq : g = h <;> simp [gather_apply,stage,Matrix.sum_apply,mux,Matrix.blockDiagonal_apply,eq]
    simp only [recipe]
    rw [gather_mul, ih, e]

omit [Fintype S] [Fintype J] [DecidableEq I] in
lemma gather_tr :
    gather (fun g : G => (1 : Matrix S S k) ⊗ₖ tr k g) = amplify S (shear k G) := by
  ext ⟨⟨x,g⟩,i⟩ ⟨⟨y,h⟩,j⟩
  by_cases eq : g = h <;>
    simp [gather_apply, tr, amplify, shear, basisMap_apply,eq]

theorem no_letters [Nonempty S] [Prices.Existence] [Fact (ringChar k).Prime] [Infinite k]
    (h2 : ∀ j : J, j + j = 0)
    (big : 1000 ≤ bits G)
    (he : 0 ≤ e)
    (test : ∀ g i, reads b e (fun j => M g (i,j)) (g i))
    (errTest : Fintype.card I * (b + Fintype.card J * e) ≤ toll)
    {C : Catalog k (I × J)} {δ : ℝ} {w : ℕ}
    (pos : 0 < w) (size : C.size ≤ w)
    (small : 3 * (w:ℝ) ≤ 2 ^ (bits G / 1000))
    (app : ∀ g, App C δ (ofMatrices (M g)))
    (errApp : Fintype.card I * δ ≤ toll) : False := by
  let l := (Finset.univ (α := I)).toList
  let A (g : G) : Matrix (S × G) (S × G) k := 1 ⊗ₖ tr k g
  let B g := recipe (shift k) (M g) l
  choose R hR using fun g => message (M g) g he (test g)
  let D g := alice G (R g)
  have hD : gather D = alice G (Matrix.blockDiagonal R) := by
    ext ⟨⟨x,g⟩,i⟩ ⟨⟨y,h⟩,j⟩
    simp [gather_apply,D,alice,Matrix.blockDiagonal_apply,ite_mul]
  refine impossible l G S (fun _ => funext fun i => h2 _) big
    (shift k) (mux M) (Matrix.blockDiagonal R)
    pos size small (by simpa [l]) (app_mux M app) ?_
  rw [← gather_tr, ← gather_recipe, ← hD, ← gather_mul]
  change LowRank _ (gather A - gather (B * D))
  change LowRank _ ((Matrix.blockDiagonal A - Matrix.blockDiagonal (B * D)).submatrix flip flip)
  rw [← Matrix.blockDiagonal_sub]
  refine ((LowRank.blockDiagonal (P := A - B * D) hR).submatrix _ _).mono ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod (S × G),Nat.cast_mul,
    ← mul_assoc toll, mul_comm (_ * _) (Fintype.card G : ℝ)]
  gcongr

end Decode
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
