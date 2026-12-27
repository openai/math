module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TwoBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Tint.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade.Norm

/-!
# Exterior algebra for differential forms

For a finite-dimensional real vector space E, `Blade E` is the full
exterior algebra of complex-valued covectors. Its elements may have
components in several degrees.

Final lemmas: grading derivations in terms of
contractions; pure holomorphic degree via vanishing contractions;
complex multilinearity and top holomorphic degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Turn

open Complex Module Blade
open scoped ComplexConjugate

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (J : Turn E) (K : Turn F) {l m : Cov E}

/-! ## Euler identities -/

lemma weight_left_of (l) : J.leftTint.weight (of l) = of (J.blue l) := by
  conv_lhs => rw [← J.blue_add_red l, map_add, map_add,
    J.leftTint.weight_deg (J.blue_mem l).left,J.leftTint.weight_deg (J.red_mem l).left]
  simp

lemma weight_right_of (l) : J.rightTint.weight (of l) = of (J.red l) :=
  (-J).weight_left_of l

/-- Euler identity from a covector resolution of the blue projector. -/
lemma sum_left_contract {ι : Type*} [Fintype ι] (z : ι → Cov E) (u : ι → CVec E)
    (h : ∀ l, ∑ i, u i l • z i = J.blue l) (a) :
    ∑ i, of (z i) * contract (u i) a = J.leftTint.weight a := by
  induction a using Blade.induction with
  | scalar => simp [Tint.weight_one]
  | add => simp [mul_add,Finset.sum_add_distrib, *]
  | mul l a ih =>
    rw [Tint.weight_mul,weight_left_of,← h,← ih,map_sum,
      Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [contract_of_mul,mul_sub,map_smul,mul_smul_comm,smul_mul_assoc,
      ← mul_assoc (of (z i)) (of l),of_swap (z i) l,neg_mul,sub_neg_eq_add,mul_assoc]

lemma sum_right_contract {ι : Type*} [Fintype ι] (z : ι → Cov E) (u : ι → CVec E)
    (h : ∀ l, ∑ i, u i l • z i = J.red l) (a) :
    ∑ i, of (z i) * contract (u i) a = J.rightTint.weight a :=
  (-J).sum_left_contract z u h a

lemma real_left_contract {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (a) :
    ∑ i, of (realDual b i) * contract (J.plus (b i)) a = J.leftTint.weight a :=
  J.sum_left_contract _ _ (fun l => by simp only [plus_apply]; exact realDual_sum b _) _

lemma real_right_contract {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (a) :
    ∑ i, of (realDual b i) * contract (J.minus (b i)) a = J.rightTint.weight a :=
  (-J).real_left_contract b a

lemma real_left_cut {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (a) :
    ∑ i, of (J.blue (realDual b i)) * cut (b i) a = J.leftTint.weight a := by
  simp only [cut_eq]
  refine J.sum_left_contract _ _ (fun l => ?_) a
  simpa using congrArg J.blue (realDual_sum b l)

lemma real_right_cut {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (a) :
    ∑ i, of (J.red (realDual b i)) * cut (b i) a = J.rightTint.weight a :=
  (-J).real_left_cut b a

variable {a : Blade E} {ι : Type} {z : ι → Cov E}

namespace Coframe
variable {J} [Fintype ι] (h : J.Coframe z)
include h

lemma left_contract (a) :
    ∑ i, of (z i) * contract (J.plus (h.vec i)) a = J.leftTint.weight a := by
  refine J.sum_left_contract _ _ (fun l => ?_) a
  simp only [plus_apply]
  exact h.sum_blue (J.blue_mem l)

lemma right_contract (a) :
    ∑ i, of (barCov (z i)) * contract (J.minus (h.vec i)) a = J.rightTint.weight a := by
  refine J.sum_right_contract _ _ (fun l => ?_) a
  simp only [minus_apply]
  exact h.sum_red (J.red_mem l)

lemma right_iff_minus : J.Right 0 a ↔ ∀ i, contract (J.minus (h.vec i)) a = 0 :=
  ⟨fun ha i => (J.minus_mem _).contract_eq_zero ha,
    fun ha => J.rightTint.weight_eq_zero.mp (by rw [← h.right_contract]; simp [ha])⟩

end Coframe

lemma right_iff_minus [FiniteDimensional ℝ E] :
    J.Right 0 a ↔ ∀ v, contract (J.minus v) a = 0 := by
  obtain ⟨z,h⟩ := J.exists_coframe
  exact ⟨fun ha v => (J.minus_mem v).contract_eq_zero ha,
    fun ha => h.right_iff_minus.mpr fun _ => ha _⟩

lemma right_iff_cut [FiniteDimensional ℝ E] :
    J.Right 0 a ↔ ∀ v, cut (J.i v) a = I • cut v a := by
  refine ⟨fun ha v => by simpa using J.cut_act_of_right I v ha,
    fun h => J.right_iff_minus.mpr fun v => ?_⟩
  rw [contract_minus,h,smul_smul,I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]

/-! ## Multilinearity on pure holomorphic forms -/

variable {n : ℕ}

lemma eval_act (ha : J.Right 0 a) (v : Fin n → E) (c : Fin n → ℂ) :
    eval (List.ofFn fun i => J.act (c i) (v i)) a = (∏ i, c i) * eval (List.ofFn v) a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := v),Fin.prod_univ_succ,
      eval_cons,eval_cons,J.cut_act_of_right _ _ ha,map_smul,
      ih (J.right_cut _ ha) (fun i => v i.succ) (fun i => c i.succ),smul_eq_mul,mul_assoc]

lemma alt_update_act (ha : J.Right 0 a) [DecidableEq (Fin n)]
    (v : Fin n → E) (i : Fin n) (c : ℂ) (x : E) :
    alt n a (Function.update v i (J.act c x)) = c * alt n a (Function.update v i x) := by
  let k (j : Fin n) := if j = i then c else 1
  have h : Function.update v i (J.act c x) = fun j => J.act (k j) (Function.update v i x j) := by
    funext j
    obtain rfl|ne := eq_or_ne j i
    · simp [k]
    · simp [k,ne]
  rw [h,alt_apply,eval_act J ha,alt_apply]
  simp [k]

end BSD.Plate.Turn

namespace BSD.Plate.Blade
variable {E : Type} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] {a : Blade E}

/-- Evaluation as a complex alternating form, for a pure holomorphic blade. -/
def complexAlt (n) (ha : (Turn.std E).Right 0 a) : E [⋀^Fin n]→ₗ[ℂ] ℂ where
  toFun := alt n a
  map_update_add' := (alt n a).map_update_add'
  map_update_smul' v i c x := by
    rw [← Turn.act_std]; exact (Turn.std E).alt_update_act ha v i c x
  map_eq_zero_of_eq' := (alt n a).map_eq_zero_of_eq'

lemma complexAlt_apply (n) (ha : (Turn.std E).Right 0 a) (v) :
    complexAlt n ha v = alt n a v := rfl
end BSD.Plate.Blade

namespace BSD.Plate

variable {n : ℕ}

lemma sort_univ_fin (n : ℕ) :
    (Finset.univ : Finset (Fin n)).sort (· ≤ ·) = List.ofFn id := by
  rw [sort_ofFn _ (by simp : (Finset.univ : Finset (Fin n)).card = n),
    ← Finset.orderEmbOfFin_unique _ (f := id) (by simp) strictMono_id]

lemma pword_univ_fin {A : Type*} [Monoid A] (v : Fin n → A) :
    pword v Finset.univ = (List.ofFn v).prod := by
  rw [pword,sort_univ_fin,List.map_ofFn,Function.comp_id]

lemma Blade.mono_univ_fin {E : Type} [AddCommGroup E] [Module ℝ E] (z : Fin n → Cov E) :
    mono z Finset.univ = wedge n z := by rw [mono,pword_univ_fin,wedge_apply]

end BSD.Plate

namespace BSD.Plate.Turn
open Blade
variable {E : Type} [AddCommGroup E] [Module ℝ E] {J : Turn E} {n : ℕ} {z : Fin n → Cov E}

/-! ## Holomorphic top degree -/

lemma both_wedge (hz : ∀ i, J.Blue (z i)) : J.Both n 0 (wedge n z) := by
  simpa [mono_univ_fin] using J.both_mono hz Finset.univ

namespace Coframe
variable (h : J.Coframe z) {a : Blade E}
include h

lemma alt_vec : alt n (wedge n z) h.vec = 1 := by
  simpa only [mono_univ_fin,sort_univ_fin,List.map_ofFn,Function.comp_id,↓reduceIte,alt_apply]
    using h.eval_mono Finset.univ Finset.univ

lemma wedge_ne_zero : wedge n z ≠ 0 := fun e => by simpa [alt_apply,e] using h.alt_vec

lemma hol_top (ha : J.Right 0 a) :
    part n a = alt n a h.vec • wedge n z := by
  conv_lhs => rw [← h.sum_eval ha,map_sum]
  rw [Finset.sum_eq_single Finset.univ]
  · rw [mono_univ_fin,sort_univ_fin,List.map_ofFn,Function.comp_id,map_smul,
      (deg_wedge z).eq,alt_apply]
  · intro s _ ne
    have lt : s.card < n := by simpa using Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ s) ne)
    rw [map_smul,(deg_mono z s).zero_of_ne (by omega),smul_zero]
  · simp

lemma hol_det (ha : J.Right 0 a) (v) :
    alt n a v = alt n a h.vec * (Matrix.of fun i j => z i (v j)).det := by
  have e : alt n (part n a) v = alt n a v := by rw [alt_part,_root_.ite_eq_left rfl]
  rw [← e,h.hol_top ha,alt_apply,map_smul,eval_wedge,smul_eq_mul]

end Coframe

/-! ## Positive orientation formula -/

open Complex
variable (J) {a b : Blade E}

lemma cut_i_right (ha : J.Right 0 a) (v) : cut (J.i v) a = I • cut v a := by
  simpa using J.cut_act_of_right I v ha

lemma cut_i_left (ha : J.Left 0 a) (v) : cut (J.i v) a = -I • cut v a := by
  have h := (-J).cut_i_right (J.neg_right.mpr ha) v
  simpa using congrArg Neg.neg h

lemma left_cut (v) (ha : J.Left 0 a) : J.Left 0 (cut v a) :=
  J.neg_right.mp ((-J).right_cut v (J.neg_right.mpr ha))

lemma cut_pair (ha : J.Right 0 a) (hb : J.Left 0 b) (v) :
    cut (J.i v) (cut v (a*b)) = (-2*I) • (odd (cut v a) * cut v b) := by
  rw [cut_mul,map_add,cut_mul,cut_mul,cut_odd,
    J.cut_i_right (J.right_cut _ ha),J.cut_i_left hb,
    J.cut_i_right ha,J.cut_i_left (J.left_cut _ hb)]
  simp only [cut_cut,smul_zero,zero_mul,zero_add,mul_zero,add_zero,mul_smul_comm, map_smul]
  rw [← neg_smul,smul_mul_assoc,← add_smul]
  congr 1
  ring

end BSD.Plate.Turn

namespace BSD.Plate

variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma Blade.eval_odd (vs : List E) (a) : eval vs (odd a) = (-1) ^ vs.length * eval vs a := by
  induction vs generalizing a with
  | nil => simp
  | cons _ _ ih => rw [eval_cons,cut_odd,map_neg,ih,List.length_cons,pow_succ,eval_cons]; ring

namespace Turn
open Complex Blade

variable (J : Turn E) {a b : Blade E}

/-- On pairs (v,Jv), a product of pure holomorphic and antiholomorphic
blades (even inhomogeneous). -/
lemma eval_pairs (ha : J.Right 0 a) (hb : J.Left 0 b) (vs : List E) :
    I ^ (vs.length^2) * eval (vs.flatMap (fun v => [v,J.i v])) (a*b) =
      2 ^ vs.length * eval vs a * eval vs b := by
  induction vs generalizing a b with
  | nil => simp
  | cons v vs ih =>
    have h : J.Right 0 (odd (cut v a)) := by
      rw [Right,Tint.deg_iff, ← odd_right,(J.right_cut _ ha).eq]
    have e := ih h (J.left_cut v hb)
    rw [eval_odd] at e
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.length_cons,
      eval_cons, J.cut_pair ha hb,map_smul,smul_eq_mul]
    rw [show (vs.length+1)^2 = (1+2*vs.length)+vs.length^2 by ring,
      pow_add,pow_add,pow_one,pow_mul,I_sq,pow_succ (2:ℂ)]
    rw [mul_assoc _ (I ^ vs.length^2),mul_left_comm (I ^ vs.length^2),e]
    calc
      _ = (-(I*I) * ((-1:ℂ)^vs.length * (-1)^vs.length)) *
            (2 ^ vs.length * 2 * eval vs (cut v a) * eval vs (cut v b)) := by ring
      _ = _ := by rw [I_mul_I, ← mul_pow]; simp

/-- In particular this orientation-normalized blade has nonnegative
values on all paired frames of length 2n. -/
lemma eval_pairs_bar (ha : J.Right 0 a) (vs : List E) :
    eval (vs.flatMap (fun v => [v,J.i v])) (I ^ (vs.length^2) • (a * bar a)) =
      ↑((2:ℝ) ^ vs.length * ‖eval vs a‖^2) := by
  rw [map_smul,smul_eq_mul,J.eval_pairs ha (J.left_bar ha),eval_bar,mul_assoc,
    mul_conj,normSq_eq_norm_sq]
  push_cast
  rfl

end Turn
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
