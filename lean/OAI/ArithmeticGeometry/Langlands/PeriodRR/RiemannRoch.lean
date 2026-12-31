module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Extension.Stable.Descent
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Matrix

/-!
# Existence of sections via a weak Riemann–Roch argument

For a "bundle" specified by a lattice, if its degree is nonnegative
and its rank positive, there is a nonzero section.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι] {P : Pair K}

namespace Pair

/-- Clear poles entrywise. -/
theorem clear_matrix (P : Pair K) (X : Matrix ι ι K) :
    ∃ n : ℕ, Lives P.O (P.t ^ n • X) := by
  choose m hm using fun i : ι × ι => P.clear (X i.1 i.2)
  refine ⟨Finset.univ.sup m, fun i j => ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := m) (Finset.mem_univ (i, j)))
  rw [hk, Matrix.smul_apply, smul_eq_mul, add_comm, pow_add, mul_assoc]
  exact P.O.mul_mem (P.O.pow_mem P.t_mem _) (hm (i, j))

/-- Rescale to worst pole order one. -/
theorem worst (X : Matrix ι ι K) (h : ¬ Lives P.O X) :
    ∃ n : ℕ, ¬ Lives P.O (P.t ^ n • X) ∧ Lives P.O (P.t • (P.t ^ n • X)) := by
  obtain ⟨n, hn⟩ := P.clear_matrix X
  induction n with
  | zero =>
    rw [pow_zero, one_smul] at hn
    exact (h hn).elim
  | succ n ih =>
    by_cases hl : Lives P.O (P.t ^ n • X)
    · exact ih hl
    exact ⟨n, hl, by rwa [← mul_smul, ← pow_succ']⟩

variable [DecidableEq ι]

/-- If the inverse matrix isn't integral, take a step decreasing
the valuation of the determinant: change one row. -/
theorem step {R : Matrix ι ι K} (h : UnitMat R) (hl : Lives P.O R)
    (h' : ¬ Lives P.O R⁻¹) :
    ∃ (H : Matrix ι ι K) (j : ι),
      (∀ k, P.t * H j k ∈ P.O) ∧ (∀ i ≠ j, ∀ k, H i k ∈ P.O) ∧
      Lives P.O (H * R) ∧ UnitMat H ∧ (P.t * H.det)⁻¹ ∈ P.O := by
  obtain ⟨n, hn, hL⟩ := worst _ h'
  let X := P.t ^ n • R⁻¹
  obtain ⟨i, hi⟩ := not_forall.mp hn
  obtain ⟨j, hj⟩ := not_forall.mp hi
  let H := (1 : Matrix ι ι K).updateRow j (X i)
  have hd : H.det = X i j := by
    simpa only [← vecMul_eq_sum, vecMul_one, det_one, smul_eq_mul, mul_one]
      using det_updateRow_sum 1 j (X i)
  have hj' : H.det ∉ P.O := by rw [hd]; exact hj
  refine ⟨H, j, ?_, ?_, ?_, .of_ne (fun e => hj' (e.symm ▸ P.O.zero_mem)), ?_⟩
  · intro k
    rw [show H j = X i from updateRow_self]
    exact hL i k
  · intro r hr k
    rw [show H r = (1 : Matrix ι ι K) r from updateRow_ne hr]
    exact Lives.one r k
  · intro r k
    dsimp only [H]
    rw [updateRow_mul, one_mul, updateRow_apply]
    split
    · change (X * R) i k ∈ P.O
      dsimp only [X]
      rw [smul_mul_assoc, h.inv_mul]
      exact (Lives.one.smul (P.O.pow_mem P.t_mem n)) i k
    · exact hl r k
  · obtain ⟨a, ha⟩ := hasRes (x := P.t * H.det) (by rw [hd]; exact hL i j)
    exact ha.inv_mem (by rintro rfl; exact hj' (res_self.mp ha))

end Pair

/-- Sections: affine vectors integral in frame `T`. -/
def Pair.sections (P : Pair K) (T : Matrix ι ι K) : Set (ι → K) :=
  {x | (∀ i, x i ∈ P.A) ∧ (∀ i, (T *ᵥ x) i ∈ P.O)}

namespace Extension

variable (E : Extension P)

/-- Sections over the extension pair. -/
def sections (T : Matrix ι ι K) : Set (ι → E.L) :=
  E.Q.sections (T.map E.base.fieldMap)

def coord (T : Matrix ι ι K) (j : ι) : E.Test ι where
  val x := (T.map E.base.fieldMap *ᵥ x) j
  sub x y := by rw [mulVec_sub, Pi.sub_apply]
  act i x := by
    have h : (T.map E.base.fieldMap).map (E.action i).fieldMap = T.map E.base.fieldMap :=
      Matrix.ext fun _ _ => E.fixed _ _
    rw [RingHom.map_mulVec, h]
    rfl

theorem mem {T : Matrix ι ι K} {x} :
    x ∈ E.sections T ↔ (∀ j, x j ∈ E.Q.A) ∧ (∀ j, (E.coord T j).val x ∈ E.Q.O) := .rfl

theorem stable (T : Matrix ι ι K) : E.Stable (E.sections T) where
  zero := (mem E).mpr ⟨fun _ => E.Q.A.zero_mem, fun _ => by
    rw [Test.zero]; exact E.Q.O.zero_mem⟩
  sub hx hy := (mem E).mpr ⟨fun j => E.Q.A.sub_mem (hx.1 j) (hy.1 j), fun j => by
    rw [Test.sub]; exact E.Q.O.sub_mem (hx.2 j) (hy.2 j)⟩
  act i _ hx := (mem E).mpr ⟨fun j => (E.action i).affine_mem (hx.1 j), fun j => by
    rw [Test.act]; exact (E.action i).int_mem (hx.2 j)⟩

theorem coord_integral {H T : Matrix ι ι K} {j} (h : ∀ k, H j k ∈ P.O) :
    (E.coord (H * T) j).IntOn (E.sections T) := by
  intro x hx
  change (_ *ᵥ x) j ∈ E.Q.O
  rw [Matrix.map_mul, ← mulVec_mulVec]
  exact E.Q.O.sum_mem fun k _ => E.Q.O.mul_mem (E.base.int_mem (h k)) (hx.2 k)

theorem sections_mono {H T : Matrix ι ι K} (h : Lives P.O H) :
    E.sections T ⊆ E.sections (H * T) :=
  fun _ hx => (mem E).mpr ⟨hx.1, fun j => E.coord_integral (h j) _ hx⟩

theorem coord_t (T : Matrix ι ι K) (j x) :
    (E.coord (P.t • T) j).val x = E.Q.t * (E.coord T j).val x := by
  have h : (P.t • T).map E.base.fieldMap = E.Q.t • T.map E.base.fieldMap :=
    Matrix.ext fun _ _ => by
      rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, E.base.map_t]; rfl
  change (_ *ᵥ x) j = _
  rw [h, smul_mulVec, Pi.smul_apply]; rfl

/-- We track nonzeroness as well as size. -/
def Enough (n : ℕ) (T : Matrix ι ι K) :=
  E.Large n (E.sections T) ∧ ∃ x ∈ E.sections T, x ≠ 0

theorem enough_step {H T : Matrix ι ι K} {j}
    (ht : ∀ k, P.t * H j k ∈ P.O) (ho : ∀ i ≠ j, ∀ k, H i k ∈ P.O)
    {n} (h : E.Enough (n+1) T) : E.Enough n (H * T) := by
  -- Impose a single constraint.
  let g := E.coord (P.t • (H * T)) j
  have hi : g.IntOn (E.sections T) := by
    dsimp only [g]
    rw [← smul_mul_assoc]
    exact E.coord_integral ht
  have hsub : (E.sections T ∩ g.ker) ⊆ E.sections (H * T) := by
    rintro x ⟨hx, hg⟩
    refine (mem E).mpr ⟨hx.1, fun i => ?_⟩
    by_cases he : i = j
    · rw [he, ← Pair.res_self, ← coord_t]
      exact hg
    · exact E.coord_integral (ho i he) x hx
  have hs := E.stable T
  obtain ⟨x, hx, hn⟩ := h.1.constrain_nonzero hs hi
  exact ⟨(h.1.constrain hs hi).mono hsub, x, hsub hx, hn⟩

variable [DecidableEq ι]

theorem sections_finish {T R : Matrix ι ι K} (hr : UnitMat R)
    {n} (h : E.Enough n (R * T)) (hl : Lives P.O R⁻¹) :
    ∃ x ∈ E.sections T, x ≠ 0 := by
  obtain ⟨x, hx, hn⟩ := h.2
  exact ⟨x, by simpa only [hr.inv_mul_left] using E.sections_mono hl hx, hn⟩

/-- Work from frame `R * T` down to frame `T`, using a bound `n` on
the order of `det R`, hence on the number of steps needed. -/
theorem reduce {T R : Matrix ι ι K} (hr : UnitMat R) (hl : Lives P.O R)
    {n : ℕ} (hd : P.t ^ n * R.det⁻¹ ∈ P.O) (h : E.Enough n (R * T)) :
    ∃ x ∈ E.sections T, x ≠ 0 := by
  induction n generalizing R with
  | zero =>
    rw [pow_zero, one_mul] at hd
    exact E.sections_finish hr h (hl.inv hd)
  | succ n ih =>
    by_cases hinv : Lives P.O R⁻¹
    · exact E.sections_finish hr h hinv
    obtain ⟨H, j, ht, ho, hl', hu, hd'⟩ := Pair.step hr hl hinv
    have h' := E.enough_step ht ho h
    rw [← Matrix.mul_assoc] at h'
    refine ih (hu.mul hr) hl' ?_ h'
    convert! P.O.mul_mem hd hd' using 1
    rw [det_mul, _root_.mul_inv_rev, pow_succ, mul_inv, mul_right_comm (P.t ^ n)]
    simp only [mul_assoc, mul_inv_cancel_left₀ P.t_ne]

def box (r : ι → ℕ) : Set (ι → E.L) :=
  {x | (∀ j, x j ∈ E.Q.A) ∧ ∀ j, E.Q.t ^ r j * x j ∈ E.Q.O}

/-- Each pole layer contributes. -/
theorem box_large (n : ℕ) (r : ι → ℕ) (h : ∑ j, r j = n) :
    E.Large n (E.box r) := by
  induction n generalizing r with
  | zero => exact .zero
  | succ n ih =>
    change ∑ j, r j = n.succ at h
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.symm ▸ Nat.succ_ne_zero n)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    let f : E.Test ι :=
      { val := fun x => E.Q.t ^ (k+1) * x i
        sub := fun x y => mul_sub _ _ _
        act := fun j x => by rw [map_mul, map_pow, (E.action j).map_t]; rfl }
    refine .succ f ?_ ?_
    · obtain ⟨a, ha⟩ := E.exists_new
      obtain ⟨b, hb, hr⟩ := Pair.leading k a
      refine ⟨Pi.single i b, ⟨fun j => ?_, fun j => ?_⟩, a, ?_, ha⟩
      · rw [Pi.single_apply]; split
        · exact hb
        · exact E.Q.A.zero_mem
      · rw [Pi.single_apply]
        split
        · rename_i he
          rw [he, hk]; exact hr.int
        · rw [mul_zero]; exact E.Q.O.zero_mem
      · dsimp only [f]; rwa [Pi.single_eq_same]
    · let s := Function.update r i k
      have si : s i = k := Function.update_self ..
      have hs : ∑ j, s j = n := by
        apply Nat.succ.inj
        calc
          _ = ∑ j, (s j + if j = i then 1 else 0) := by simp [Finset.sum_add_distrib]
          _ = _ := by
            rw [← h]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            split
            · rename_i he
              rw [he, si, hk]
            · rw [add_zero]
              exact Function.update_of_ne ‹_› _ _
      apply (ih s hs).mono
      rintro x ⟨hx, hq⟩
      have hr := Pair.res_pow.mpr (si ▸ hq i)
      refine ⟨⟨hx, fun j => ?_⟩, hr⟩
      by_cases he : j = i
      · rw [he, hk]; exact hr.int
      · rw [← show s j = r j from Function.update_of_ne he _ _]
        exact hq j

variable [Nonempty ι]

theorem initial (N : ℕ) : E.Enough (N * Fintype.card ι) (P.t ^ N • (1 : Matrix ι ι K)) := by
  have h : E.box (fun _ : ι => N) ⊆ E.sections (P.t ^ N • 1) := by
    rintro x ⟨hx, hq⟩
    have he : (P.t ^ N • (1 : Matrix ι ι K)).map E.base.fieldMap = E.Q.t ^ N • 1 := by
      rw [← map_one_mat E.base.fieldMap]
      apply Matrix.ext
      intro i j
      rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, E.base.map_t]
      rfl
    refine ⟨hx, fun i => ?_⟩
    rw [he, smul_mulVec, one_mulVec]
    exact hq i
  refine ⟨(E.box_large _ _ ?_).mono h, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  · exact ⟨1, h ⟨fun _ => E.Q.A.one_mem, fun _ =>
      E.Q.O.mul_mem (E.Q.O.pow_mem E.Q.t_mem _) E.Q.O.one_mem⟩, one_ne_zero⟩

theorem nonzero {T : Matrix ι ι K} (ht : UnitMat T) (hd : T.det ∈ P.O) :
    ∃ x ∈ E.sections T, x ≠ 0 := by
  obtain ⟨N, hN⟩ := P.clear_matrix T⁻¹
  refine E.reduce (n := N * Fintype.card ι) (.of_ne ?_) hN ?_ ?_
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ P.t_ne)) ht.inv.ne
  · rw [det_smul, det_inv, ← pow_mul, mul_inv, inv_inv,
      mul_inv_cancel_left₀ (pow_ne_zero _ P.t_ne)]
    exact hd
  · rw [smul_mul_assoc, ht.inv_mul]
    exact E.initial N

include E in
/-- Nonnegative degree in positive rank implies nonvanishing of sections,
provided a large extension exists. -/
theorem riemann_roch {T : Matrix ι ι K} (ht : UnitMat T) (hd : T.det ∈ P.O) :
    ∃ x ∈ P.sections T, x ≠ 0 := by
  obtain ⟨y, hy, hn, ho⟩ := (E.stable T).descend (fun _ h => h.1) (E.nonzero ht hd)
  choose x hx he using ho
  have h : E.base.fieldMap ∘ x = y := funext he
  refine ⟨x, ⟨hx, fun i => ?_⟩, ?_⟩
  · apply E.base.int_descend
    rw [RingHom.map_mulVec, h]
    exact hy.2 i
  · intro he
    apply hn
    rw [← h, he]
    exact funext (fun _ => map_zero _)

end Extension
end OAI.ArithmeticGeometry.Langlands.PeriodRR
