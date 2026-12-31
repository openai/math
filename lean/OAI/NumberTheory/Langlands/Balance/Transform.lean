module

public import OAI.NumberTheory.Langlands.Balance.Frame

/-!
## Nested geometric mean for a sample
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {G : Type*} {n : Type} [Fintype n] [DecidableEq n]

/-- Transitivity of sample: each nonzero vector maps to a spanning set. Tested
here on matrices killing the orbit. -/
def Trans (f : G → GLm n) (l : List G) : Prop :=
  ∀ (x : n → ℂ) (M : Mat n), M ≠ 0 → (∀ g ∈ l, M *ᵥ ((f g).val *ᵥ x) = 0) → x = 0

variable (f : G → GLm n)

def pair (g : G) (A : PD n) : PD n := (A.pull (f g)).gm (A.pull (f g)⁻¹)

/-- Transformation: pull by sample and inverses, take nested geometric mean. -/
def T : List G → PD n → PD n
  | [], A => A
  | g :: l, A => (pair f g A).gm (T l A)

variable (l : List G)

theorem continuous_T : Continuous (T f l) := by
  induction l with
  | nil => exact continuous_id
  | cons g l ih =>
    exact PD.continuous_gm
      (PD.continuous_gm (PD.continuous_pull (f g)) (PD.continuous_pull (f g)⁻¹)) ih

theorem T_scale {t} (ht : 0 < t) (A : PD n) :
    T f l (A.scale ht) = (T f l A).scale ht := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [T, ih, pair, PD.pull_scale, PD.gm_scale]

theorem vol_T (A : PD n) : (T f l A).vol = A.vol := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have hp : (pair f g A).vol = A.vol := by
      apply (sq_eq_sq₀ (PD.vol_pos _).le A.vol_pos.le).mp
      rw [pair, PD.gm_vol, A.pair_vol]
    apply (sq_eq_sq₀ (PD.vol_pos _).le A.vol_pos.le).mp
    rw [T, PD.gm_vol, ih, hp, sq]

theorem mono_pair (g) : Monotone (pair f g) :=
  fun _ _ h => PD.gm_mono (PD.pull_mono _ h) (PD.pull_mono _ h)

theorem mono_T : Monotone (T f l) := by
  induction l with
  | nil => exact monotone_id
  | cons g l ih => exact fun _ _ h => PD.gm_mono (mono_pair f g h) (ih h)

variable {f l}

private theorem propagate {x} {A B} (h : A ≤ B)
    (e : q x (T f l A).m = q x (T f l B).m) :
    ∀ g ∈ l, q ((f g).val *ᵥ x) A.m = q ((f g).val *ᵥ x) B.m := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.forall_mem_cons]
    have hp := mono_pair f g h
    have hr := mono_T f l h
    refine ⟨?_, ih (PD.tight_right hp hr e)⟩
    rw [← PD.q_pull, ← PD.q_pull]
    exact PD.tight_left (PD.pull_mono _ h) (PD.pull_mono (f g)⁻¹ h)
      (PD.tight_left hp hr e)

/-- Strong monotonicity. -/
theorem strong (ht : Trans f l) {A B} (h : A < B) :
    ((T f l B).m - (T f l A).m).PosDef := by
  refine posDef (sub_nonneg.mpr (mono_T f l h.le)) (fun x hx => ?_)
  rw [q_sub, sub_eq_zero] at hx
  have p := propagate h.le hx.symm
  refine ht x (B.m - A.m) (sub_ne_zero.mpr fun e => h.ne' (PD.ext e)) ?_
  intro g hg
  exact kern (sub_nonneg.mpr h.le) (by rw [q_sub, p g hg, sub_self])

section Bound

variable (f)

/-- Scalar comparison, extends continuously to semidefinite. -/
def bnd (x : n → ℂ) : List G → Mat n → ℝ
  | [], M => q x M
  | g :: l, M =>
    √(√(q ((f g).val *ᵥ x) M * q ((f g)⁻¹.val *ᵥ x) M) * bnd x l M)

variable (x : n → ℂ) (l)

@[fun_prop] theorem continuous_bnd : Continuous (bnd f x l) := by
  induction l with
  | nil => exact continuous_q x
  | cons g l ih =>
    change Continuous (fun M => bnd f x (g :: l) M)
    simp only [bnd]; fun_prop

theorem le_bnd (A) : q x (T f l A).m ≤ bnd f x l A.m := by
  induction l with
  | nil => exact le_rfl
  | cons g l ih =>
    rw [T, bnd]
    apply Real.le_sqrt_of_sq_le
    apply le_trans (PD.q_gm x _ _)
    refine mul_le_mul ?_ ih (q_nonneg (PD.nonneg _)) (Real.sqrt_nonneg _)
    rw [← PD.q_pull, ← PD.q_pull]
    exact Real.le_sqrt_of_sq_le (PD.q_gm x _ _)

variable {f x l}

theorem bnd_zero {M} (hx : q x M = 0) {g} (hg : g ∈ l) :
    bnd f ((f g).val *ᵥ x) l M = 0 := by
  induction l with
  | nil => simp at hg
  | cons g' l ih =>
    rw [bnd]
    rcases List.mem_cons.mp hg with rfl|hg
    · rw [mulVec_mulVec (M := (f g)⁻¹.val), Units.inv_mul, one_mulVec, hx,
        mul_zero, Real.sqrt_zero, zero_mul, Real.sqrt_zero]
    · rw [ih hg, mul_zero, Real.sqrt_zero]

end Bound

variable {k : Type} [Fintype k] [DecidableEq k] (F : Frame n k)

private theorem D_pair (g) (h : F.Stable (f g)) :
    F.D (pair f g 1) ≤ F.D 1 := by
  refine le_of_sq_le_sq ?_ (F.pos 1).le
  rw [← F.pair 1 h]
  exact F.convex ..

private theorem D_T (hs : ∀ g ∈ l, F.Stable (f g)) : F.D (T f l 1) ≤ F.D 1 := by
  induction l with
  | nil => exact le_rfl
  | cons g l ih =>
    obtain ⟨hg, hs⟩ := List.forall_mem_cons.mp hs
    rw [T]
    refine le_of_sq_le_sq (le_trans (F.convex ..) ?_) (F.pos 1).le
    rw [sq]
    exact mul_le_mul (D_pair F g hg) (ih hs) (F.pos _).le (F.pos 1).le

private theorem rigid {a b t : ℝ} (hb : 0 < b) (ha : a ≤ t) (h : b ≤ t)
    (p : t ^ 2 ≤ a * b) : a = t ∧ b = t := by
  have ht := hb.trans_le h
  have e : a * b = t ^ 2 :=
    le_antisymm (by rw [sq]; exact mul_le_mul ha h hb.le ht.le) p
  have m : a * b = t * b :=
    le_antisymm (mul_le_mul_of_nonneg_right ha hb.le)
      (by rw [e, sq]; exact mul_le_mul_of_nonneg_left h ht.le)
  rw [m, sq] at e
  exact ⟨mul_right_cancel₀ hb.ne' m, mul_left_cancel₀ ht.ne' e⟩

/-- If balanced, any stable frame is adjoint-stable on the sample. -/
theorem adjoint (hs : ∀ g ∈ l, F.Stable (f g)) (e : T f l 1 = 1) :
    ∀ g ∈ l, F.Stable (star (f g)) := by
  have v : F.D (T f l 1) = F.D 1 := congrArg _ e
  have a : F.Stable (T f l 1).u := by rw [e, PD.u_one]; exact F.stable_one
  clear e
  induction l with
  | nil => simp
  | cons g l ih =>
    obtain ⟨hg, hs⟩ := List.forall_mem_cons.mp hs
    rw [T] at v a
    have c := F.convex (pair f g 1) (T f l 1)
    rw [v] at c
    obtain ⟨vp, vt⟩ := rigid (F.pos _) (D_pair F g hg) (D_T F hs) c
    obtain ⟨ap, at'⟩ := F.tight (by rw [v, vp, vt, sq]) a
    refine List.forall_mem_cons.mpr ⟨F.stable_adjoint hg ?_, ih hs vt at'⟩
    rw [pair] at ap vp
    exact (F.tight (by rw [vp, F.pair 1 hg]) ap).1

end OAI.NumberTheory.Langlands.Balance
