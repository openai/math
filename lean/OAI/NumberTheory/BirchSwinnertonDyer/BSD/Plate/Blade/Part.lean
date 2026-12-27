module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BladeBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BladeTint
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Grading on blades

By eigenspaces of pullback along multiplication by 2. API inherited
from `Tint` (`Deg.mul`, `Deg.part`, `Deg.eq`, `Deg.part_mul`, `sum_part`,
etc.; use with `total`).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma exists_tint (f : Cov E →ₗ[ℂ] Cov E)
    (h : ∀ l, ∃ k m, l = k+m ∧ f k = k ∧ f m = (2:ℂ) • m) :
    ∃ t : Tint (Blade E), ∀ i a, t.Deg i a ↔ map f a = (2:ℂ)^i • a := by
  apply Tint.of_eigen
  intro P eig add a
  induction a using Blade.induction generalizing P with
  | scalar => exact eig 0 le_rfl _ (by simp)
  | add a b p q => exact add _ _ (p P eig add) (q P eig add)
  | mul l a ih =>
    refine ih (fun x => P (of l * x)) ?_ ?_
    · intro i hi x hx
      obtain ⟨k,m,rfl,hk,hm⟩ := h l
      rw [map_add,add_mul]
      refine add _ _ (eig i hi _ ?_) (eig (1+i) (by omega) _ ?_)
      · rw [map_mul,map_of,hk,hx,mul_smul_comm]
      · rw [map_mul,map_of,hm,hx,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
          zpow_add₀ (by norm_num),zpow_one]
    · intro x y p q
      rw [mul_add]
      exact add _ _ p q

private lemma exists_total :
    ∃ t : Tint (Blade E), ∀ i a, t.Deg i a ↔
      map ((2:ℂ) • LinearMap.id) a = (2:ℂ)^i • a :=
  exists_tint _ (fun l => ⟨0,l,by simp⟩)

/-- Grading by exterior degree. -/
def total : Tint (Blade E) := exists_total.choose

/-- Degree projector. -/
abbrev part (i : ℤ) : Blade E →ₗ[ℂ] Blade E := total.part i

/-- Homogeneous. -/
abbrev Deg (i : ℤ) (a : Blade E) : Prop := total.Deg i a

variable {i j : ℤ} {a b : Blade E}

lemma deg_iff : Deg i a ↔ part i a = a := .rfl

lemma deg_iff_eigen :
    Deg i a ↔ map ((2:ℂ) • LinearMap.id) a = (2:ℂ)^i • a :=
  exists_total.choose_spec i a

lemma deg_zero (i) : Deg i (0 : Blade E) := total.deg_zero _
lemma deg_one : Deg 0 (1 : Blade E) := total.deg_one

lemma deg_of (l : Cov E) : Deg 1 (of l) := deg_iff_eigen.mpr (by simp)

lemma deg_part (i) (a : Blade E) : Deg i (part i a) := total.deg_part _ _

lemma part_one (i) : part i (1 : Blade E) = if i = 0 then 1 else 0 := total.part_one _

lemma part_of (i) (l : Cov E) : part i (of l) = if i = 1 then of l else 0 :=
  (deg_of l).part _

lemma part_of_mul (i) (l : Cov E) (a) : part i (of l * a) = of l * part (i-1) a :=
  (deg_of _).part_mul _ _

/-- Induct on a homogeneous element, multiplying generators on the left. -/
lemma deg_induction (P : ℤ → Blade E → Prop)
    (zero : ∀ i, P i 0)
    (scalar : ∀ z : ℂ, P 0 (z • 1))
    (add : ∀ i a b, Deg i a → Deg i b → P i a → P i b → P i (a+b))
    (mul : ∀ i (l : Cov E) a, Deg i a → P i a → P (1+i) (of l * a))
    (ha : Deg i a) : P i a := by
  rw [← ha.eq]
  clear ha
  induction a using Blade.induction generalizing i with
  | scalar =>
    rw [map_smul,part_one]
    split
    · subst i; exact scalar _
    · rw [smul_zero]; exact zero _
  | add _ _ p q =>
    rw [map_add]
    exact add _ _ _ (deg_part ..) (deg_part ..) p q
  | mul l a p =>
    rw [part_of_mul]
    simpa only [show 1 + (i-1) = i by omega] using mul (i-1) l _ (deg_part _ a) p

lemma part_zero (a : Blade E) : part 0 a = scalar a • 1 := by
  induction a using Blade.induction with
  | scalar z => rw [(deg_one.smul z).eq]; simp
  | add _ _ p q => rw [map_add,p,q,map_add,add_smul]
  | mul =>
    rw [part_of_mul,total.nonneg (by norm_num)]
    simp

lemma part_one_read (a : Blade E) : part 1 a = of (read a) := by
  induction a using Blade.induction with
  | scalar => simp [part_one]
  | add _ _ p q => rw [map_add,p,q,map_add,map_add]
  | mul =>
    rw [part_of_mul,sub_self,part_zero,read_mul]
    simp

@[simp] lemma scalar_part (i) (a : Blade E) : scalar (part i a) = if i = 0 then scalar a else 0 := by
  have e : part 0 (part i a) = if i = 0 then part 0 a else 0 := by
    rw [total.part_part]; split <;> split <;> grind
  rw [part_zero, part_zero] at e
  split at e <;> rename_i h <;> simpa [h] using congrArg scalar e

@[simp] lemma read_part (i) (a : Blade E) : read (part i a) = if i = 1 then read a else 0 := by
  apply of_injective
  rw [← part_one_read,total.part_part]
  obtain rfl|ne := eq_or_ne i 1
  · simp [part_one_read]
  · simp [ne,Ne.symm ne]

lemma odd_of_deg (ha : Deg i a) : odd a = (-1:ℂ)^i • a := by
  refine deg_induction (fun i x => odd x = (-1:ℂ)^i • x) (by simp) (by simp)
    (fun _ _ _ _ _ p q => by rw [map_add,p,q,smul_add]) ?_ ha
  intro j l x _ p
  rw [map_mul,odd_of,p,mul_smul_comm,neg_mul,zpow_add₀ (by norm_num),zpow_one]
  simp

/-- Supercommutation. -/
lemma mul_comm_of_deg (ha : Deg i a) (hb : Deg j b) :
    a * b = (-1:ℂ)^(i*j) • (b*a) := by
  refine deg_induction (fun i x => x * b = (-1:ℂ)^(i*j) • (b*x)) (by simp) (by simp)
    (fun _ _ _ _ _ p q => by rw [add_mul,p,q,mul_add,smul_add]) ?_ ha
  intro k l x _ p
  rw [mul_assoc,p,mul_smul_comm,← mul_assoc,of_mul,odd_of_deg hb,smul_mul_assoc,
    smul_mul_assoc,mul_assoc,smul_smul,add_mul,one_mul,zpow_add₀ (by norm_num),mul_comm (_^_)]

lemma map_part (f : Cov E →ₗ[ℂ] Cov F) (i) (a) : map f (part i a) = part i (map f a) := by
  induction a using Blade.induction generalizing i with
  | scalar => simp [part_one, apply_ite (map f)]
  | add _ _ p q => rw [map_add,map_add,p,q,map_add,map_add]
  | mul _ _ p => rw [part_of_mul,map_mul,map_of,p,map_mul,map_of,part_of_mul]

lemma pull_part (f : E →ₗ[ℝ] F) (i) (a) : pull f (part i a) = part i (pull f a) := by
  rw [pull_eq_map,map_part]

lemma odd_part (i) (a : Blade E) : odd (part i a) = part i (odd a) := by
  rw [odd_eq_map,map_part]

lemma bar_part (i) (a : Blade E) : bar (part i a) = part i (bar a) := by
  induction a using Blade.induction generalizing i with
  | scalar => simp [part_one, apply_ite bar]
  | add _ _ p q => rw [map_add,map_add,p,q,map_add,map_add]
  | mul _ _ p => rw [part_of_mul,map_mul,bar_of,p,map_mul,bar_of,part_of_mul]

lemma contract_part (u : CVec E) (i) (a) :
    contract u (part i a) = part (i-1) (contract u a) := by
  induction a using Blade.induction generalizing i with
  | scalar => simp [part_one, apply_ite (contract u)]
  | add _ _ p q => rw [map_add,map_add,p,q,map_add,map_add]
  | mul _ _ p => rw [part_of_mul,contract_of_mul,p,contract_of_mul,map_sub,map_smul,part_of_mul]

lemma cut_part (v : E) (i) (a) : cut v (part i a) = part (i-1) (cut v a) := by
  rw [cut_eq,contract_part]

lemma deg_map (f : Cov E →ₗ[ℂ] Cov F) (ha : Deg i a) : Deg i (map f a) := by
  rw [deg_iff,← map_part,ha.eq]

lemma deg_pull (f : F →ₗ[ℝ] E) (ha : Deg i a) : Deg i (pull f a) := by
  rw [deg_iff,← pull_part,ha.eq]

lemma deg_odd (ha : Deg i a) : Deg i (odd a) := by rw [deg_iff,← odd_part,ha.eq]
lemma deg_bar (ha : Deg i a) : Deg i (bar a) := by rw [deg_iff,← bar_part,ha.eq]

lemma deg_contract (u : CVec E) (ha : Deg i a) : Deg (i-1) (contract u a) := by
  rw [deg_iff,← contract_part,ha.eq]

lemma deg_cut (v : E) (ha : Deg i a) : Deg (i-1) (cut v a) := by
  rw [deg_iff,← cut_part,ha.eq]

/-! ### Wedge products and evaluation -/

/-- Product as a function of covectors. -/
@[expose] def word (ls : List (Cov E)) : Blade E := (ls.map of).prod

@[simp] lemma word_nil : word (E := E) [] = 1 := rfl
@[simp] lemma word_cons (l : Cov E) (ls) : word (l::ls) = of l * word ls := rfl
lemma word_append (ls ks : List (Cov E)) : word (ls ++ ks) = word ls * word ks := by simp [word]

lemma deg_word (ls : List (Cov E)) : Deg ls.length (word ls) := by
  induction ls with
  | nil => exact deg_one
  | cons _ _ p =>
    rw [word_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    exact (deg_of _).mul p

/-- Any linear family of mutually anticommuting square-zero elements
has alternating ordered products. -/
lemma exists_alt_prod {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] (f : M →ₗ[R] A) (sq : ∀ x, f x * f x = 0) (n : ℕ) :
    ∃ g : M [⋀^Fin n]→ₗ[R] A, ∀ v, g v = ((List.ofFn v).map f).prod := by
  let h := ExteriorAlgebra.lift R ⟨f,sq⟩
  refine ⟨h.toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti R n), fun v => ?_⟩
  change h (ExteriorAlgebra.ιMulti _ _ _) = _
  rw [ExteriorAlgebra.ιMulti_apply,map_list_prod]
  simp [List.map_ofFn,h,Function.comp_def,ExteriorAlgebra.lift_ι_apply]

/-- Wedge covectors. -/
def wedge (n : ℕ) : Cov E [⋀^Fin n]→ₗ[ℂ] Blade E :=
  (exists_alt_prod of of_sq n).choose

variable {n : ℕ}

lemma word_ofFn (l : Fin n → Cov E) : word (List.ofFn l) = wedge n l :=
  ((exists_alt_prod of of_sq n).choose_spec l).symm

lemma wedge_apply (l : Fin n → Cov E) :
    wedge n l = (List.ofFn fun i => of (l i)).prod := by
  rw [← word_ofFn, word, List.map_ofFn]
  rfl

lemma deg_wedge (l : Fin n → Cov E) : Deg n (wedge n l) := by
  simpa [word_ofFn] using deg_word (List.ofFn l)

@[simp] lemma wedge_zero (l : Fin 0 → Cov E) : wedge 0 l = 1 := by simp [wedge_apply]

lemma wedge_succ (l : Fin (n+1) → Cov E) :
    wedge _ l = of (l 0) * wedge _ (l ∘ Fin.succ) := by
  simp [wedge_apply,List.ofFn_succ]

/-- Evaluation on a list of complexified vectors (arbitrary duals of covectors),
in the indicated order. -/
def scan : List (CVec E) → (Blade E →ₗ[ℂ] ℂ)
  | [] => scalar.toLinearMap
  | u::us => (scan us).comp (contract u)

@[simp] lemma scan_nil (a : Blade E) : scan [] a = scalar a := by rw [scan]; rfl
@[simp] lemma scan_cons (u : CVec E) (us a) :
    scan (u::us) a = scan us (contract u a) := by rw [scan]; rfl

lemma scan_map (f : Cov E →ₗ[ℂ] Cov F) (us a) :
    scan us (map f a) = scan (us.map (fun u => u.comp f)) a := by
  induction us generalizing a with
  | nil => simp
  | cons _ _ p => simp [contract_map,p]

lemma scan_part (us : List (CVec E)) (i a) :
    scan us (part i a) = if i = us.length then scan us a else 0 := by
  induction us generalizing i a with
  | nil => simp
  | cons _ _ p =>
    simp [contract_part,p,sub_eq_iff_eq_add]

lemma scan_zero_of_deg (ha : Deg i a) {us} (hne : i ≠ (List.length us : ℤ)) :
    scan us a = 0 := by rw [← ha.eq, scan_part, _root_.ite_eq_right hne]

/-- Laplace expansion for evaluation on a product by one covector. -/
lemma scan_of_mul (l : Cov E) (a) (u : Fin (n+1) → CVec E) :
    scan (List.ofFn u) (of l * a) =
      ∑ i, (-1:ℂ)^i.val * u i l * scan (List.ofFn (u ∘ i.succAbove)) a := by
  induction n generalizing a with
  | zero =>
    simp [List.ofFn_succ,contract_of_mul]
  | succ n p =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,scan_cons,contract_of_mul,map_sub,map_smul,p]
    simp [Function.comp_def,List.ofFn_succ,pow_succ,sub_eq_add_neg]

lemma scan_wedge (l : Fin n → Cov E) (u : Fin n → CVec E) :
    scan (List.ofFn u) (wedge n l) = (Matrix.of fun i j => u j (l i)).det := by
  induction n with
  | zero => simp
  | succ n p =>
    rw [wedge_succ,scan_of_mul,Matrix.det_succ_row_zero]
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (p _ _)

/-- Evaluation on real vectors. -/
def eval (vs : List E) : Blade E →ₗ[ℂ] ℂ := scan (vs.map vec)

lemma eval_eq (vs : List E) : eval vs = scan (vs.map vec) := by rfl

@[simp] lemma eval_nil (a : Blade E) : eval [] a = scalar a := scan_nil _
@[simp] lemma eval_cons (v : E) (vs a) :
    eval (v::vs) a = eval vs (cut v a) := by
  rw [eval_eq,List.map_cons,scan_cons,cut_eq,eval_eq]

lemma eval_pull (f : E →ₗ[ℝ] F) (vs a) :
    eval vs (pull f a) = eval (vs.map f) a := by
  induction vs generalizing a with
  | nil => simp
  | cons _ _ p => simp [cut_pull,p]

lemma eval_part (vs : List E) (i a) :
    eval vs (part i a) = if i = vs.length then eval vs a else 0 := by
  simp [eval_eq,scan_part]

open scoped ComplexConjugate

lemma eval_bar (vs : List E) (a) : eval vs (bar a) = conj (eval vs a) := by
  induction vs generalizing a with
  | nil => simp
  | cons _ _ p => simp [cut_bar,p]

lemma eval_of_mul (l : Cov E) (a) (v : Fin (n+1) → E) :
    eval (List.ofFn v) (of l * a) =
      ∑ i, (-1:ℂ)^i.val * l (v i) * eval (List.ofFn (v ∘ i.succAbove)) a := by
  simp only [eval_eq,List.map_ofFn,scan_of_mul,Function.comp_def,vec_apply]

lemma eval_wedge (l : Fin n → Cov E) (v : Fin n → E) :
    eval (List.ofFn v) (wedge n l) = (Matrix.of fun i j => l i (v j)).det := by
  simp [eval_eq,List.map_ofFn,scan_wedge]

open MulOpposite Module

private lemma exists_alt (n) (a : Blade E) :
    ∃ f : E [⋀^Fin n]→ₗ[ℝ] ℂ, ∀ v, f v = eval (List.ofFn v) a := by
  let c : E →ₗ[ℝ] (End ℂ (Blade E))ᵐᵒᵖ :=
    (opLinearEquiv ℝ).toLinearMap.comp cut
  obtain ⟨g,hg⟩ := exists_alt_prod c (fun x => unop_injective (LinearMap.ext (cut_cut x))) n
  let app : (End ℂ (Blade E))ᵐᵒᵖ →ₗ[ℝ] ℂ := {
    toFun := fun f => scalar (unop f a)
    map_add' := by simp
    map_smul' := by simp [AlgHom.map_smul_of_tower]
  }
  have e (vs : List E) (b : Blade E) :
      scalar (unop (vs.map c).prod b) = eval vs b := by
    induction vs generalizing b with
    | nil => simp
    | cons x vs p =>
      rw [List.map_cons,List.prod_cons,unop_mul,eval_cons]
      exact p _
  refine ⟨app.compAlternatingMap g, fun v => ?_⟩
  change app (g v) = _
  rw [hg]
  exact e _ _

/-- Evaluation as an alternating multilinear form. -/
def alt (n) (a : Blade E) : E [⋀^Fin n]→ₗ[ℝ] ℂ := (exists_alt n a).choose

lemma alt_apply (a : Blade E) (v : Fin n → E) : alt n a v = eval (List.ofFn v) a :=
  (exists_alt n a).choose_spec v

lemma alt_pull (f : E →ₗ[ℝ] F) (a) (v : Fin n → E) : alt n (pull f a) v = alt n a (f ∘ v) := by
  rw [alt_apply,eval_pull,List.map_ofFn,alt_apply]

lemma alt_of_mul (l : Cov E) (a) (v : Fin (n+1) → E) :
    alt _ (of l * a) v = ∑ i, (-1:ℂ)^i.val * l (v i) * alt _ a (v ∘ i.succAbove) := by
  simp only [alt_apply,eval_of_mul]

lemma alt_wedge (l : Fin n → Cov E) (v : Fin n → E) :
    alt n (wedge n l) v = (Matrix.of fun i j => l i (v j)).det := by
  rw [alt_apply,eval_wedge]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade
