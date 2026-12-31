module

public import OAI.NumberTheory.Langlands.Arena.Generated
public import OAI.NumberTheory.Langlands.Arena.Quad.QuadMap

/-!
# The exterior algebra model: the grid and its transfer maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena.Exterior

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

def cell : Quad V (Fin 0 → ℂ) where
  μ := 0
  skew := by simp
  height := 1
  pos := le_refl _
  vanish _ _ := Subsingleton.elim ..

/-- Scalar + square-zero ideal V. -/
abbrev slot := (cell V).arena

/-- Auxiliary target for diagonal products. -/
abbrev grid : ℕ → Arena :=
  Nat.rec scalar fun _ => (slot V).tensor

lemma height_grid (n) : (grid V n).gr.height = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + (grid V n).gr.height = _
    rw [ih, add_comm]

/-- Sum along all the slots. -/
def diagonal : (n : ℕ) → V →L[ℂ] grid V n
  | 0 => 0
  | n+1 => (left _ _).L.comp (cell V).form + (right _ _).L.comp (diagonal n)

lemma diagonal_zero (u) : diagonal V 0 u = 0 := rfl

lemma diagonal_succ (n u) :
    diagonal V (n+1) u =
      left _ _ ((cell V).form u) + right _ _ (diagonal V n u) := by
  rw [diagonal]; rfl

lemma diagonal_homog (n u) : (grid V n).gr.Homog 1 (diagonal V n u) := by
  induction n with
  | zero => rw [diagonal_zero]; simp
  | succ n ih =>
    rw [diagonal_succ]
    exact ((left _ _).homog ((cell V).homog_form u)).add ((right _ _).homog ih)

variable {V} {A : Arena} {σ : ℂ →+* ℂ} [RingHomIsometric σ]
  (f : V →SL[σ] A)

def put : slot V →SL[σ] A :=
  let c : ℂ →SL[σ] ℂ := ⟨σ.toSemilinearMap, σ.isometry.continuous⟩
  (A.unitL.comp c).comp (cell V).aug + f.comp (cell V).mid

lemma put_apply (x) :
    put f x = σ ((cell V).aug x) • (1:A) + f ((cell V).mid x) := rfl

@[simp] lemma put_one : put f 1 = 1 := by simp [put_apply]

@[simp] lemma put_form (v) : put f ((cell V).form v) = f v := by simp [put_apply]

/-- Multiply after transferring individual slots to A. -/
def transfer : (n : ℕ) → grid V n →SL[σ] A
  | 0 => (A.ofScalar σ).L
  | n+1 => Arena.lift (A.mul.bilinearComp (put f) (transfer n))

lemma transfer_zero (x) :
    transfer f 0 x = A.ofScalar σ x := rfl

lemma transfer_box (n x y) :
    transfer f (n+1) (box x y) = put f x * transfer f n y := by
  rw [transfer,lift_box]; rfl

lemma transfer_one (n) : transfer f n 1 = 1 := by
  induction n with
  | zero => rw [transfer_zero,map_one]
  | succ n ih => rw [← box_one,transfer_box,ih,put_one,mul_one]

lemma slot_zero {i x} (hx : (slot V).gr.Homog i x) (h0 : i ≠ 0) (h1 : i ≠ 1) : x = 0 :=
  hx.zero (by
    rw [CGrade.mem_degrees]; change ¬(0 ≤ i ∧ i ≤ (1:ℕ)); omega)

lemma put_pres (hf : ∀ v, A.gr.Homog 1 (f v)) :
    (slot V).gr.Pres A.gr (put f) := by
  intro i x hx
  by_cases h0 : i = 0
  · subst i
    rw [(cell V).eq_aug hx,map_smulₛₗ,put_one]
    exact A.homog_one.smul _
  by_cases h1 : i = 1
  · subst i
    rw [(cell V).eq_form hx,put_form]
    exact hf _
  rw [slot_zero hx h0 h1,map_zero]; simp

lemma transfer_pres (hf : ∀ v, A.gr.Homog 1 (f v)) (n) :
    (grid V n).gr.Pres A.gr (transfer f n) := by
  induction n with
  | zero => exact (A.ofScalar σ).pres
  | succ n ih =>
    rw [transfer]
    exact lift_pres fun _ _ _ _ hx hy =>
      A.homog_mul (put_pres f hf hx) (ih hy)

lemma put_mul {i x} (hx : (slot V).gr.Homog i x) (u) :
    put f ((cell V).form u * x) = (1-(i:ℂ)) • (f u * put f x) := by
  by_cases h0 : i = 0
  · subst i
    rw [(cell V).eq_aug hx,mul_smul_comm,map_smulₛₗ,map_smulₛₗ]
    simp
  by_cases h1 : i = 1
  · subst i
    have : (cell V).form u * x = 0 :=
      ((slot V).homog_mul ((cell V).homog_form u) hx).zero_high
        (by change ((1:ℕ):ℤ) < _; decide)
    simp [this]
  simp [slot_zero hx h0 h1]

open Hyper

private lemma signed_put (hf : ∀ v, A.gr.Homog 1 (f v))
    {i x} (hx : (slot V).gr.Homog i x) (u) :
    f u * put f x = σ (sgn ℂ (1*i)) • (put f x * f u) := by
  rw [A.comm (hf u) (put_pres f hf hx)]
  simp [sgn,map_zpow₀]

/-- Key identity: a left multiplication can use only as-yet empty slots.
This lets us avoid antisymmetrization bookkeeping. -/
lemma transfer_mul (hf : ∀ v, A.gr.Homog 1 (f v)) (n) (u)
    {k t} (ht : (grid V n).gr.Homog k t) :
    transfer f n (diagonal V n u * t) = ((n:ℂ)-k) • (f u * transfer f n t) := by
  induction n generalizing k with
  | zero =>
    by_cases h : k = 0
    · subst k; rw [diagonal_zero]; simp
    have : t = 0 := ht.zero (by rw [CGrade.mem_degrees,height_grid]; omega)
    simp [this]
  | succ n ih =>
    refine (slot V).homog_tensor_induction (grid V n)
      (P := fun t => transfer f (n+1) (diagonal V (n+1) u * t) =
        (((n+1:ℕ):ℂ)-k) • (f u * transfer f (n+1) t)) ht ?_ ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rintro i j x y hx hy rfl
      rw [diagonal_succ,add_mul,left_mul_box,right_apply,
        box_mul_sgn (diagonal_homog V n u) hx, one_mul x,
        map_add,map_smulₛₗ,transfer_box,transfer_box,transfer_box,
        put_mul f hx,ih hy,
        mul_smul_comm,smul_comm (σ _), ← mul_assoc (put f x),
        ← smul_mul_assoc (σ _), ← signed_put f hf hx u]
      rw [smul_mul_assoc, mul_assoc]
      push_cast
      module
    · intro x y hx hy
      rw [mul_add,map_add,hx,hy,map_add,mul_add,smul_add]

variable {n : ℕ}

lemma transfer_word (hf : ∀ v, A.gr.Homog 1 (f v)) (l) (hl : l.length ≤ n) :
    transfer f n (word (diagonal V n) l) =
      (n.descFactorial l.length : ℂ) • word f l := by
  induction l with
  | nil => simp [word,transfer_one]
  | cons u l ih =>
    have h : l.length ≤ n := by simpa using le_trans (Nat.le_succ l.length) hl
    have hw := word_homog (diagonal V n) (diagonal_homog V n) l
    simp only [word,List.map_cons,List.prod_cons,List.length_cons]
    change transfer f n (diagonal V n u * word (diagonal V n) l) = _
    rw [transfer_mul f hf _ _ hw,ih h,mul_smul_comm,smul_smul]
    rw [Nat.descFactorial_succ, Nat.cast_mul,Nat.cast_sub h]
    simp [word]

variable (V) in
/-- Divide degree d by the falling factorial. -/
def correct (n : ℕ) : grid V n →L[ℂ] grid V n :=
  (grid V n).gr.assemble fun i =>
    (n.descFactorial i.toNat : ℂ)⁻¹ • ContinuousLinearMap.id _ _

lemma correct_homog {i x} (hx : (grid V n).gr.Homog i x) :
    correct V n x = (n.descFactorial i.toNat : ℂ)⁻¹ • x := by
  rw [correct,hx.assemble]; rfl

lemma correct_pres :
    (grid V n).gr.Pres (grid V n).gr (correct V n) :=
  fun _ _ hx => by rw [correct_homog hx]; exact hx.smul _

lemma transfer_correct_word (hf : ∀ v, A.gr.Homog 1 (f v)) (l)
    (hl : l.length ≤ n) :
    transfer f n (correct V n (word (diagonal V n) l)) = word f l := by
  rw [correct_homog (word_homog _ (diagonal_homog _ _) l),
    Int.toNat_natCast,map_smulₛₗ, transfer_word f hf l hl,
    map_inv₀, map_natCast, inv_smul_smul₀]
  exact_mod_cast (Nat.descFactorial_pos.mpr hl).ne'

end OAI.NumberTheory.Langlands.Arena.Exterior
