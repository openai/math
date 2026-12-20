module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Rectangles.Shear
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.MatrixTuples.Pack

/-!
# Recipes on cheap tuples
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Rectangle
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Kronecker

open OAI.NumberTheory.Transcendence.MatrixApprox

variable {I J A X B : Type} [Fintype J]
variable (T : I × J → Matrix B B k)

def stage (M : I × J → Matrix A X k) (i : I) : Matrix (A × B) (X × B) k :=
  ∑ j, M (i,j) ⊗ₖ T (i,j)

variable [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
variable (M : I × J → Matrix A A k)

def recipe : List I → Matrix (A × B) (A × B) k
  | [] => 1
  | i :: is => stage T M i * recipe is

variable [Fintype X] [DecidableEq X]

lemma recipe_repeat (X : Type) [Fintype X] [DecidableEq X] (l : List I) :
    recipe T (fun ij => repeatMat X (M ij)) l = amplify X (recipe T M l) := by
  induction l with
  | nil => simp [recipe,amplify,Matrix.submatrix_one_equiv]
  | cons i _ ih =>
    have h : stage T (fun ij => repeatMat X (M ij)) i = amplify X (stage T M i) := by
      ext
      simp [stage,amplify,repeatMat,Matrix.sum_apply,Finset.mul_sum,mul_assoc]
    rw [recipe, recipe, ih, h]
    unfold amplify
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, mul_one]


lemma recipe_near (N : I × J → Matrix X X k)
    (F : Matrix A X k) (R : Matrix X A k) (fr : F * R = 1)
    {Y : Type} [Fintype Y] (P : Matrix Y X k)
    (near : ∀ a, ∃ E : Matrix A Y k, M a * F - F * N a = E * P)
    (l : List I) :
    LowRank (l.length * Fintype.card (Y × B))
      (recipe T M l - alice B F * recipe T N l * alice B R) := by
  choose E hE using near
  have step i : LowRank (Fintype.card (Y × B))
      (stage T M i * alice B F - alice B F * stage T N i) := by
    have e : stage T M i * alice B F - alice B F * stage T N i =
        stage T E i * alice B P := by
      unfold stage alice
      rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one, ← hE]
      ext
      simp [sub_mul]
    rw [e]
    exact (LowRank.width _).mul_right _
  suffices h : LowRank (l.length * Fintype.card (Y × B))
      (recipe T M l * alice B F - alice B F * recipe T N l) by
    have a : alice B F * alice B R = 1 := by
      rw [alice, alice, ← Matrix.mul_kronecker_mul, fr, one_mul, Matrix.one_kronecker_one]
    have d := h.mul_right (alice B R)
    rwa [Matrix.sub_mul, Matrix.mul_assoc, a, mul_one] at d
  induction l with
  | nil => simp [recipe, LowRank.zero]
  | cons i l ih =>
    have d := (ih.mul_left (stage T M i)).add ((step i).mul_right (recipe T N l))
    simpa only [recipe, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, sub_add_sub_cancel,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using d

lemma recipe_polynomial (D : I × J → Matrix A A k) (l : List I) :
    ∀ u v, ∃ P : Polynomial k, ∀ t, P.eval t = recipe T (M + t • D) l u v := by
  induction l with
  | nil => simp only [recipe]; exact fun _ _ => ⟨Polynomial.C _, fun _ => Polynomial.eval_C⟩
  | cons i l ih =>
    choose P hP using ih
    intro u v
    refine ⟨∑ w : A × B, (∑ j, (Polynomial.C (M (i,j) u.1 w.1) +
      Polynomial.X * Polynomial.C (D (i,j) u.1 w.1)) *
      Polynomial.C (T (i,j) u.2 w.2)) * P w v, fun t => ?_⟩
    simp [Polynomial.eval_finsetSum, hP, recipe, Matrix.mul_apply, stage, Matrix.sum_apply]
    simp only [mul_comm t]

variable [Nonempty A] [Nonempty B] (l : List I) (s : Strip k B) {w : ℕ} {δ : ℝ}

lemma recipe_packed
    (small : 3 * (w:ℝ) ≤ 2 ^ (bits B / 1000))
    (error : l.length * δ ≤ toll)
    (h : Packed w δ M) :
    s.excess (recipe T M l) ≤ 15 := by
  obtain ⟨r,b,p,G,F,R,P,hb,hr,hp,fr,near⟩ := h
  have nz : Nonempty (Fin r × Fin b) := by
    by_contra! emp
    have z : F * R = 0 := by ext; simp [Matrix.mul_apply]
    exact one_ne_zero (fr.symm.trans z)
  let := nz.map Prod.fst
  let := nz.map Prod.snd
  let N ij := repeatMat (Fin r) (G ij)
  rw [show (15:ℝ) = 5 + 10 by norm_num]
  apply s.repair _ (alice B F * recipe T N l * alice B R) (by norm_num)
  · apply (s.squeeze ..).trans
    have dim : bits (Fin r × Fin b) ≤ 1 + bits A := by
      rw [bits_le_iff, Real.rpow_add (by norm_num), Real.rpow_one, rpow_bits,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast hr
    have gm : s.excess (recipe T N l) ≤ 1 := by
      rw [recipe_repeat, s.amplify_iff _ _ zero_le_one]
      apply s.small
      rw [bits_le_iff, Fintype.card_fin]
      apply le_trans _ small
      exact_mod_cast hb
    linarith
  · apply (recipe_near T M N F R fr P near l).mono
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    calc
      _ ≤ l.length * ((δ * Fintype.card A) * Fintype.card B) := by gcongr
      _ = (l.length * δ) * (Fintype.card A * Fintype.card B) := by ring
      _ ≤ _ := by gcongr

variable [Infinite k] {C : Catalog k (I × J)}

/-- Thin-rectangle recipe pricing. -/
theorem recipe_app (pos : 0 < w) (size : C.size ≤ w)
    (small : 3 * (w:ℝ) ≤ 2 ^ (bits B / 1000))
    (error : l.length * δ ≤ toll)
    (h : App C δ (ofMatrices M)) :
    s.excess (recipe T M l) ≤ 15 := by
  classical
  obtain ⟨Z,_,_,_,hz⟩ := h.stable
  let := Fintype.ofFinite Z
  rw [← s.amplify_iff Z _ (by norm_num), ← recipe_repeat]
  refine Border.propagate (P := fun N => s.excess (recipe T N l) ≤ 15) pos size
    (fun N => recipe_packed T N l s small error) ?_ (hz.iso (iso_repeat M).symm)
  intro N D g
  apply sub_le_iff_le_add.mpr
  simpa only [zero_smul, add_zero] using cost_closed s.p _ _
    (fun x => recipe T (N + x • D) l) (recipe_polynomial T N D l)
    (fun t ht => sub_le_iff_le_add.mp (g t ht))

theorem impossible [Prices.Existence] [Fact (ringChar k).Prime]
    (G S : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype S] [DecidableEq S] [Nonempty S]
    (h2 : ∀ g : G, g + g = 0) (hG : 1000 ≤ bits G)
    (T : I × J → Matrix G G k)
    (M : I × J → Matrix (S × G) (S × G) k)
    (R : Matrix (S × G) (S × G) k)
    (pos : 0 < w) (size : C.size ≤ w)
    (small : 3 * (w:ℝ) ≤ 2 ^ (bits G / 1000))
    (error : l.length * δ ≤ toll)
    (h : App C δ (ofMatrices M))
    (realize : LowRank (toll * Fintype.card ((S × G) × G))
      (amplify S (shear k G) - recipe T M l * alice G R)) : False := by
  apply shear_hard k G h2 hG
  intro s
  rw [← s.amplify_iff S _ (by norm_num), show (25:ℝ) = 15 + 10 by norm_num]
  exact s.repair _ _ (by norm_num)
    ((s.pre _ R).trans (recipe_app T M l s pos size small error h)) realize

end Rectangle
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
