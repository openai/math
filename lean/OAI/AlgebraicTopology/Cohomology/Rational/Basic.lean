module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Singular cohomology

For the winding and cup-product result (Corollary 17.4). We work with
ordinary singular cohomology, i.e. all cochains on all continuous simplices;
to keep things elementary, explicitly and concretely. Also cup product and
the square-zero relation. See subsequent files for the calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicTopology.Cohomology.Rational

abbrev Delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n + 1))

variable (X : Type*) [TopologicalSpace X]

abbrev Sing (n : ℕ) := C(Delta n, X)

/-- Singular cochains with rational coefficients. -/
abbrev Cochain (n : ℕ) := Sing X n → ℚ

variable {X} {m n k : ℕ}

/-- Precompose a singular simplex by a map on vertices. -/
def pre (s : Sing X n) (f : Fin (m + 1) → Fin (n + 1)) : Sing X m :=
  s.comp ⟨_, Convexity.StdSimplex.continuous_map ℝ f⟩

lemma pre_pre (s : Sing X n) (f : Fin (m + 1) → Fin (n + 1))
    (g : Fin (k + 1) → Fin (m + 1)) : pre (pre s f) g = pre s (f ∘ g) :=
  ContinuousMap.ext fun _ ↦ congrArg s (Convexity.StdSimplex.map_comp _ g f).symm

lemma pre_id (s : Sing X n) : pre s id = s :=
  ContinuousMap.ext fun _ ↦ congrArg s (Convexity.StdSimplex.map_id _)

def face (s : Sing X (n + 1)) (i : Fin (n + 2)) : Sing X n :=
  pre s i.succAbove

lemma face_swap (s : Sing X (n + 2)) (i : Fin (n + 3)) (j : Fin (n + 2)) :
    face (face s (i.succAbove j)) (j.predAbove i) = face (face s i) j := by
  simp only [face, pre_pre]
  exact congrArg (pre s) <| funext <| Fin.succAbove_succAbove_succAbove_predAbove i j

/-- The singular coboundary. -/
def d : Cochain X n →ₗ[ℚ] Cochain X (n + 1) where
  toFun f s := ∑ i : Fin (n + 2), (-1) ^ i.val * f (face s i)
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm]

lemma d_apply (f : Cochain X n) (s : Sing X (n + 1)) :
    d f s = ∑ i : Fin (n + 2), (-1) ^ i.val * f (face s i) := rfl

private lemma swap_sign (i : Fin (n + 1)) (j : Fin n) :
    (-1 : ℚ) ^ (i.val + j.val) = - ((-1) ^ ((i.succAbove j).val + (j.predAbove i).val)) := by
  rcases lt_or_ge j.castSucc i with h|h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    simp only [Fin.val_castSucc, Fin.val_pred]
    rw [show i.val + j.val = (j.val + (i.val - 1)) + 1 by omega, pow_succ, mul_neg_one]
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    simp [pow_add, mul_comm]

lemma dd (f : Cochain X n) : d (d f) = 0 := by
  funext s
  simp only [d_apply, Finset.mul_sum, ← mul_assoc, ← pow_add, Pi.zero_apply]
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_ninvolution fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1)
  · intro p
    rw [face_swap, swap_sign p.1 p.2, neg_mul, neg_add_cancel]
  · exact fun p _ e ↦ p.1.succAbove_ne p.2 (congrArg Prod.fst e)
  · exact fun _ ↦ Finset.mem_univ _
  · exact fun _ ↦ Prod.ext (Fin.succAbove_succAbove_predAbove ..)
      (Fin.predAbove_predAbove_succAbove ..)

lemma d_zero_apply (f : Cochain X 0) (s : Sing X 1) :
    d f s = f (face s 0) - f (face s 1) := by
  simp [d_apply, Fin.sum_univ_two, sub_eq_add_neg]

lemma d_one_apply (f : Cochain X 1) (s : Sing X 2) :
    d f s = f (face s 0) - f (face s 1) + f (face s 2) := by
  simp [d_apply, Fin.sum_univ_three, sub_eq_add_neg]

variable (X)

/-- Cocycles -/
def Z (n : ℕ) : Submodule ℚ (Cochain X n) := LinearMap.ker d

variable {X}

lemma mem_Z {f : Cochain X n} : f ∈ Z X n ↔ d f = 0 := Iff.rfl

lemma closed (f : Z X n) : d f.val = 0 := f.property

def dZ : Cochain X n →ₗ[ℚ] Z X (n + 1) := d.codRestrict _ dd

variable (X)

/-- Coboundaries -/
def B : ∀ n, Submodule ℚ (Z X n)
  | 0 => ⊥
  | _ + 1 => LinearMap.range dZ

/-- Rational singular cohomology group -/
def H (n : ℕ) := Z X n ⧸ B X n
  deriving AddCommGroup, Module ℚ

variable {X}

lemma mem_B {f : Z X (n + 1)} : f ∈ B X (n + 1) ↔ ∃ g, dZ g = f := Iff.rfl

/-- Class of a cocycle -/
def cl : Z X n →ₗ[ℚ] H X n := (B X n).mkQ

lemma cl_surjective : Function.Surjective (cl (X := X) (n := n)) :=
  (B X n).mkQ_surjective

lemma cl_eq_zero {f : Z X n} : cl f = 0 ↔ f ∈ B X n :=
  Submodule.Quotient.mk_eq_zero _

lemma exact_iff {f : Z X (n + 1)} : cl f = 0 ↔ ∃ g : Cochain X n, d g = f.val := by
  simp only [cl_eq_zero, mem_B, Subtype.ext_iff]
  rfl

variable {Y : Type*} [TopologicalSpace Y]

/-- Pullback on singular cochains -/
def pull (u : C(X, Y)) : Cochain Y n →ₗ[ℚ] Cochain X n where
  toFun f s := f (u.comp s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma d_pull (u : C(X, Y)) (f : Cochain Y n) : d (pull u f) = pull u (d f) := rfl

def pullZ (u : C(X, Y)) : Z Y n →ₗ[ℚ] Z X n :=
  (pull u).restrict (by intro f hf; rw [mem_Z, d_pull, mem_Z.mp hf, map_zero])

/-- Induced map on singular cohomology -/
def pullback (u : C(X, Y)) : H Y n →ₗ[ℚ] H X n :=
  (B Y n).mapQ (B X n) (pullZ u) (by
    cases n with
    | zero => exact bot_le
    | succ _ =>
      intro f hf
      obtain ⟨g, rfl⟩ := mem_B.mp hf
      exact mem_B.mpr ⟨pull u g, rfl⟩)

lemma pullback_cl (u : C(X, Y)) (f : Z Y n) :
    pullback u (cl f) = cl (pullZ u f) := rfl

end OAI.AlgebraicTopology.Cohomology.Rational

/-!
## Cup product

Ordinary Alexander–Whitney product on simplices:
evaluate on the front and back faces, respectively, overlapping
at one vertex. We check the coboundary formula and descend the
product to cohomology.
-/

namespace OAI.AlgebraicTopology.Cohomology.Rational

variable {X : Type*} [TopologicalSpace X] {n p q : ℕ}

/-- Shift indexing a consecutive subsimplex. -/
def step (n k : ℕ) (i : Fin (p + 1)) : Fin (n + 1) :=
  ⟨min (k + i.val) n, Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

lemma val_step {k : ℕ} (h : k + p ≤ n) (i : Fin (p + 1)) :
    (step n k i).val = k + i.val := min_eq_left (by omega)

/-- The face given by vertices k through k+p (clipped at n if out of bounds). -/
def part (s : Sing X n) (k p : ℕ) : Sing X p := pre s (step n k)

lemma part_self (s : Sing X n) : part s 0 n = s := by
  have h : step (p := n) n 0 = id := funext fun i ↦ Fin.ext <| by
    rw [val_step (by omega), zero_add]; rfl
  rw [part, h, pre_id]

lemma part_part (s : Sing X n) (k l : ℕ) (h : k + p ≤ n) (h' : l + q ≤ p) :
    part (part s k p) l q = part s (k + l) q := by
  rw [part, part, pre_pre, part]
  refine congrArg (pre s) (funext fun i ↦ Fin.ext ?_)
  rw [Function.comp_apply, val_step h, val_step h', val_step (by omega), add_assoc]

lemma val_succAbove (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split <;> rfl

section
variable (s : Sing X (n + 1)) (i : Fin (n + 2)) {k : ℕ}

lemma part_outside (h : k + p ≤ n) (l : ℕ)
    (hi : (i.val ≤ k ∧ l = k + 1) ∨ (k + p < i.val ∧ l = k)) :
    part (face s i) k p = part s l p := by
  rw [part, face, pre_pre, part]
  refine congrArg (pre s) (funext fun a ↦ Fin.ext ?_)
  rw [Function.comp_apply, val_succAbove, val_step h, val_step (by omega)]
  split <;> omega

lemma part_inside (h : k + p ≤ n) (j : Fin (p + 2)) (hj : i.val = k + j.val) :
    part (face s i) k p = face (part s k (p + 1)) j := by
  simp only [face, part, pre_pre]
  refine congrArg (pre s) (funext fun a ↦ Fin.ext ?_)
  simp only [Function.comp_apply, val_succAbove, val_step h,
    val_step (show k + (p + 1) ≤ n + 1 by omega)]
  split_ifs <;> omega

end

lemma face_zero (s : Sing X (n + 1)) : face s 0 = part s 1 n := by
  rw [← part_self (face ..)]
  exact part_outside s _ (by omega) _ (.inl ⟨.refl, rfl⟩)

lemma face_last (s : Sing X (n + 1)) : face s (Fin.last _) = part s 0 n := by
  rw [← part_self (face ..)]
  exact part_outside s _ (by omega) _ (.inr ⟨by simp, rfl⟩)

private lemma sum_cut (h : p + q = n) (f : Fin n → ℚ) :
    ∑ i, f i = ∑ i : Fin p, f ⟨i, by omega⟩ + ∑ j : Fin q, f ⟨p + j, by omega⟩ := by
  subst n; exact Fin.sum_univ_add f

/-- Cup product on cochains. -/
def cupC (_ : p + q = n) (f : Cochain X p) (g : Cochain X q) : Cochain X n :=
  fun s ↦ f (part s 0 p) * g (part s p q)

lemma cupC_apply (h : p + q = n) (f : Cochain X p) (g : Cochain X q) (s : Sing X n) :
    cupC h f g s = f (part s 0 p) * g (part s p q) := rfl

private lemma glue {a b x y u v : ℚ} (h : u + v = 0) (ha : a = x) (hb : b = y) :
    a + b = (x + u) + (v + y) := by rw [ha, hb, add_assoc, ← add_assoc u, h, zero_add]

lemma d_cup (h : p + q = n) (f : Cochain X p) (g : Cochain X q) :
    d (cupC h f g) = cupC (by omega) (d f) g + ((-1 : ℚ) ^ p) • cupC (by omega) f (d g) := by
  funext s
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cupC_apply, cupC_apply]
  rw [d_apply g, Fin.sum_univ_succ, d_apply f, Fin.sum_univ_castSucc]
  rw [add_mul, mul_add, mul_add, d_apply, sum_cut (show p + 1 + (q + 1) = n + 2 by omega)]
  have hp : 0 + p ≤ n := by omega
  have hq := h.le
  apply glue
  · rw [face_last, face_zero, part_part, part_part]
    · simp [pow_succ, mul_assoc]
    all_goals omega
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cupC_apply, part_inside _ _ hp i.castSucc (by simp), part_outside _ _ hq (p + 1)]
    · rw [mul_assoc]; rfl
    · exact .inl ⟨Nat.le_of_lt_succ i.isLt, rfl⟩
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cupC_apply, part_outside _ _ hp 0, part_inside _ _ hq j.succ]
    · simp only [Fin.val_succ, pow_add, pow_one]
      ac_rfl
    · simp only [Fin.val_succ]; omega
    · right; simp [add_assoc]

lemma cupC_zero (h : p + q = n) (f : Cochain X p) : cupC h f 0 = 0 := by
  funext s; simp [cupC_apply]

lemma zero_cupC (h : p + q = n) (g : Cochain X q) : cupC h 0 g = 0 := by
  funext s; simp [cupC_apply]

/-- Cup product on cocycles. -/
def cupZ (h : p + q = n) : Z X p →ₗ[ℚ] Z X q →ₗ[ℚ] Z X n :=
  .mk₂ ℚ (fun f g ↦ ⟨cupC h f.val g.val,
    by rw [mem_Z, d_cup, closed, closed, zero_cupC, cupC_zero, smul_zero, add_zero]⟩)
    (by intros; ext; simp [cupC_apply, add_mul])
    (by intros; ext; simp [cupC_apply, mul_assoc])
    (by intros; ext; simp [cupC_apply, mul_add])
    (by intros; ext; simp [cupC_apply, mul_left_comm])

lemma cupZ_val (h : p + q = n) (f : Z X p) (g : Z X q) :
    (cupZ h f g).val = cupC h f.val g.val := rfl

lemma cup_exact_left (h : p + q = n) (f : Z X p) (g : Z X q) (hf : f ∈ B X p) :
    cl (cupZ h f g) = 0 := by
  cases p with
  | zero => simp [show f = 0 from hf]
  | succ p =>
    obtain ⟨a, rfl⟩ := mem_B.mp hf
    clear hf
    obtain rfl : n = p + q + 1 := by omega
    refine exact_iff.mpr ⟨cupC rfl a g.val, ?_⟩
    rw [d_cup, closed, cupC_zero, smul_zero, add_zero]; rfl

lemma cup_exact_right (h : p + q = n) (f : Z X p) (g : Z X q) (hg : g ∈ B X q) :
    cl (cupZ h f g) = 0 := by
  cases q with
  | zero => simp [show g = 0 from hg]
  | succ q =>
    obtain ⟨b, rfl⟩ := mem_B.mp hg
    subst n
    refine exact_iff.mpr ⟨((-1 : ℚ) ^ p)⁻¹ • cupC rfl f.val b, ?_⟩
    rw [map_smul, d_cup, closed, zero_cupC, zero_add, inv_smul_smul₀ (by simp)]
    rfl

/-- Cup product on singular cohomology. -/
@[no_expose] def cup (h : p + q = n) : H X p →ₗ[ℚ] H X q →ₗ[ℚ] H X n :=
  LinearMap.liftQ₂ (B X p) (B X q) ((cupZ h).compr₂ cl)
    (fun f hf ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun g ↦ cup_exact_left h f g hf)
    (fun g hg ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun f ↦ cup_exact_right h f g hg)

lemma cup_cl (h : p + q = n) (f : Z X p) (g : Z X q) :
    cup h (cl f) (cl g) = cl (cupZ h f g) := by rfl

lemma pullback_cup {Y : Type*} [TopologicalSpace Y] (u : C(X, Y))
    (h : p + q = n) (f : H Y p) (g : H Y q) :
    pullback u (cup h f g) = cup h (pullback u f) (pullback u g) := by
  obtain ⟨a, rfl⟩ := cl_surjective f
  obtain ⟨b, rfl⟩ := cl_surjective g
  rfl

def oneZ : Z X 0 := ⟨fun _ ↦ 1, mem_Z.mpr <| funext fun s ↦ by simp [d_zero_apply]⟩

lemma oneZ_apply (s : Sing X 0) : oneZ.val s = 1 := rfl

def unit : H X 0 := cl oneZ

lemma two_sided_unit (f : H X p) :
    cup (Nat.zero_add _) unit f = f ∧ cup (Nat.add_zero _) f unit = f := by
  obtain ⟨a, rfl⟩ := cl_surjective f
  constructor <;> rw [unit, cup_cl] <;> apply congrArg <;> ext s <;>
    simp [cupZ_val, cupC_apply, part_self, oneZ_apply]

lemma cup_assoc {r : ℕ} (f : H X p) (g : H X q) (a : H X r) :
    cup (Nat.add_assoc ..) (cup rfl f g) a = cup rfl f (cup rfl g a) := by
  obtain ⟨f, rfl⟩ := cl_surjective f
  obtain ⟨g, rfl⟩ := cl_surjective g
  obtain ⟨a, rfl⟩ := cl_surjective a
  simp only [cup_cl]
  apply congrArg
  ext s
  simp only [cupZ_val, cupC_apply]
  rw [part_part, part_part, part_part, part_part, zero_add, zero_add, add_zero, mul_assoc]
  all_goals omega

lemma cocycle_iff {f : Cochain X 1} : f ∈ Z X 1 ↔
    ∀ s : Sing X 2, f (face s 1) = f (face s 2) + f (face s 0) := by
  simp only [mem_Z, funext_iff, d_one_apply, Pi.zero_apply]
  exact forall_congr' fun s ↦ by constructor <;> intro <;> linarith

/-- Degree-one cup squares vanish (over ℚ); boundary witness is -1/2 times
the pointwise square. This suffices to induce an algebra map from
the exterior algebra; we don't need general graded commutativity. -/
lemma cup_self (f : H X 1) : cup rfl f f = 0 := by
  obtain ⟨a, rfl⟩ := cl_surjective f
  rw [cup_cl]
  refine exact_iff.mpr ⟨fun s ↦ -(a.val s ^ 2) / 2, ?_⟩
  funext s
  rw [d_one_apply, cupZ_val, cupC_apply]
  rw [cocycle_iff.mp a.property s, face_zero, show (2 : Fin 3) = Fin.last _ from rfl, face_last]
  ring

end OAI.AlgebraicTopology.Cohomology.Rational
