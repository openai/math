module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Defs

/-!
# Component form of the null evolution equations

`sat_iff` identifies the PDE `Sat` with the two blocks of
frame equations `RowsN` and `RowsL`. Each row separates the
algebraic connection/curvature terms (`rhsN`, `rhsL`) from
the principal part. The off-diagonal blocks on the Weyl
components have transpose structure up to a factor of 2
(also accounting for the frame normalization in `N`).
We also provide the individual component equations as an API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Principal screen cross terms in the N rows. -/
def scrN (g : Fin 2 → State) : A
  | .d i a => part ((dz (g 0).2 i + Complex.I * dz (g 1).2 i) / 2) a
  | _ => 0

/-- Principal screen cross terms in the L rows. -/
def scrL (g : Fin 2 → State) : B
  | .d i a => part (dx (g 0).1 i - Complex.I * dx (g 1).1 i) a
  | _ => 0

def RowsN (v : Field) (x : Shell) : Prop :=
  (N v x).1 = rhsN x.1.2 (v x) + scrN (e v x)

def RowsL (v : Field) (x : Shell) : Prop :=
  (L v x).2 = rhsL x.1.2 (v x) + scrL (e v x)

/-! ## Screen coupling -/

/-- Isolate the 2×2 real/imaginary block: if `c` lives on that
pair, write the contraction starting at its diagonal. -/
private theorem block {α : Type} [Fintype α] (tag : Fin 2 → α) (a : Fin 2)
    (hinj : Function.Injective tag) (c d : Fin 3 → α → ℝ)
    (hz : ∀ r i, i ∉ Set.range tag → c r i = 0) :
    ∑ r, ∑ i, c r i * d r i =
      (∑ r, c r (tag a) * d r (tag a)) + ∑ r, c r (tag a.rev) * d r (tag a.rev) := by
  rw [Finset.sum_comm]
  refine (Fintype.sum_of_injective tag hinj _ _ ?_ (fun _ => rfl)).symm.trans ?_
  · intro i hi
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_left (hz r i hi) _
  · rw [Fin.sum_univ_two]
    fin_cases a
    · rfl
    · exact add_comm ..

private theorem crossN (s : State) (d : Fin 3 → State) (i : ix) :
    (∑ r, ∑ j, cross s r i j * (d r).2 j) / 2 =
      scrN (fun a => ∑ r, E s a r • d r) i := by
  cases i with
  | d i a =>
    rw [block (.d i) a (fun _ _ h => (iz.d.inj h).2) (fun r => cross s r (.d i a))]
    · fin_cases a <;>
        simp [cross, scrN, part, dz, cplx, sub_eq_add_neg,
          Prod.snd_sum, Finset.sum_apply]
    · intro r j hj
      cases j with
      | d j b =>
        have ne : i ≠ j := by
          rintro rfl
          exact hj ⟨_, rfl⟩
        simp [cross, ne]
      | _ => rfl
  | _ => simp only [cross, scrN, zero_mul, Finset.sum_const_zero, zero_div]

private theorem crossL (s : State) (d : Fin 3 → State) (j : iz) :
    (∑ r, ∑ i, cross s r i j * (d r).1 i) =
      scrL (fun a => ∑ r, E s a r • d r) j := by
  cases j with
  | d j b =>
    rw [block (.d j) b (fun _ _ h => (ix.d.inj h).2) (fun r i => cross s r i (.d j b))]
    · fin_cases b <;>
        simp [cross, scrL, part, dx, cplx, sub_eq_add_neg,
          Prod.fst_sum, Finset.sum_apply]
    · intro r i hi
      cases i with
      | d i a =>
        have ne : i ≠ j := by
          rintro rfl
          exact hi ⟨_, rfl⟩
        simp [cross, ne]
      | _ => rfl
  | _ => simp only [cross, scrL, zero_mul, Finset.sum_const_zero]

variable {v : Field} {x : Shell}

private theorem ang_shift (s : State) (d : Fin 3 → State) (x : Shell) :
    ((coeff (x, s)).rhs d).1 =
      f s • (rhsN x.1.2 s + scrN (fun a => ∑ r, E s a r • d r)) -
      (∑ r, b s r • d r).1 := by
  funext i
  change f s * rhsN x.1.2 s i +
      (∑ r, ((-b s r) * (d r).1 i + (f s / 2) * ∑ j, cross s r i j * (d r).2 j)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, neg_mul, Finset.sum_neg_distrib,
    ← crossN]
  ring

theorem rowsN_iff : RowsN v x ↔ (coeff (x, v x)).uEq v x := by
  rw [RowsN, Char.Coeff.uEq, ang_shift, N, Prod.smul_fst, Prod.fst_add, eq_sub_iff_add_eq]
  exact inv_smul_eq_iff₀ (Real.exp_ne_zero _)

theorem rowsL_iff : RowsL v x ↔ (coeff (x, v x)).yEq (-1) v x := by
  rw [RowsL, Char.Coeff.yEq, neg_one_smul]
  suffices h : ((coeff (x, v x)).rhs (fun r => dang r v x)).2 =
      rhsL x.1.2 (v x) + scrL (e v x) from h ▸ Iff.rfl
  funext j
  exact congrArg (rhsL x.1.2 (v x) j + ·) (crossL ..)

theorem sat_iff : Sat v x ↔ RowsN v x ∧ RowsL v x :=
  (and_congr rowsN_iff rowsL_iff).symm

theorem Sat.rowsN (h : Sat v x) : RowsN v x := rowsN_iff.mpr h.1

theorem Sat.rowsL (h : Sat v x) : RowsL v x := rowsL_iff.mpr h.2

theorem InAt.rowsN (h : InAt v x) : RowsN v x := rowsN_iff.mpr h.pde

theorem OutAt.rowsL (h : OutAt v x) : RowsL v x := rowsL_iff.mpr h.pde

/-! ## Individual equations -/

theorem RowsN.d (h : RowsN v x) (i : Fin 4) :
    dx (N v x).1 i =
      connN (v x) i.val -
        (connE x.1.2 (v x) 0 (i.val+1) +
         Complex.I * connE x.1.2 (v x) 1 (i.val+1)) / 2 +
      (dz (e v x 0).2 i + Complex.I * dz (e v x 1).2 i) / 2 := by
  rw [h]
  rfl

theorem RowsL.d (h : RowsL v x) (i : Fin 4) :
    dz (L v x).2 i =
      connL x.1.2 (v x) (i.val+1) -
        connE x.1.2 (v x) 0 i.val +
        Complex.I * connE x.1.2 (v x) 1 i.val +
      (dx (e v x 0).1 i - Complex.I * dx (e v x 1).1 i) := by
  rw [h]
  rfl

theorem RowsN.sLL_eq (h : RowsN v x) :
    sLL (N v x) =
      (weyl (v x) 2).re + x.1.2 * (∑ i, sL (v x) i ^ 2) +
      2 * ∑ i, P (v x) i * sL (v x) i :=
  (congrFun h _).trans (add_zero _)

theorem RowsN.sL_eq (h : RowsN v x) (i : Fin 2) :
    sL (N v x) i =
      part (star (weyl (v x) 3)) i / 2 +
      x.1.2 * (∑ j, sL (v x) j * ss (v x) i j) +
      ∑ j, P (v x) j * ss (v x) i j :=
  (congrFun h _).trans (add_zero _)

theorem RowsN.ss_eq (h : RowsN v x) (i j : Fin 2) :
    ss (N v x) i j =
      stf (star (weyl (v x) 4)) (pair i j) / 4 +
      x.1.2 * ∑ a, ss (v x) i a * ss (v x) j a := by
  refine (congrFun h _).trans ?_
  simp only [Pi.add_apply, rhsN, scrN, add_zero]
  congr 2
  fin_cases i <;> fin_cases j <;> try rfl
  -- Off-diagonal with indices flipped: only a sum needs work.
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem RowsL.F_eq (h : RowsL v x) : F (L v x) = k x.1.2 (v x) :=
  (congrFun h _).trans (add_zero _)

theorem RowsL.b_eq (h : RowsL v x) (j : Fin 3) :
    b (L v x) j =
      f (v x) * ((∑ i, (q x.1.2 (v x) i - P (v x) i) * E (v x) i j) +
        if j = 2 then cLN x.1.2 (v x) else 0) :=
  (congrFun h _).trans (add_zero _)

theorem RowsL.E_eq (h : RowsL v x) (i : Fin 2) (j : Fin 3) :
    E (L v x) i j =
      - (∑ a, chi (v x) i a * E (v x) a j) +
      if j = 2 then cLE x.1.2 (v x) i else 0 :=
  (congrFun h _).trans (add_zero _)

theorem RowsL.P_eq (h : RowsL v x) (i : Fin 2) :
    P (L v x) i =
      -x.1.2 * part (weyl (v x) 1) i - sL (v x) i +
      ∑ j, chi (v x) i j * (q x.1.2 (v x) j - P (v x) j) :=
  (congrFun h _).trans (add_zero _)

theorem pair_symm (i j : Fin 2) : pair i j = pair j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem ss_symm (s : State) (i j : Fin 2) : ss s i j = ss s j i :=
  congrArg (fun ij => s.1 (.ss ij)) (pair_symm ..)

theorem chi_symm (s : State) (i j : Fin 2) : chi s i j = chi s j i :=
  congrArg (fun ij => s.2 (.chi ij)) (pair_symm ..)

theorem RowsL.chi_eq (h : RowsL v x) (i j : Fin 2) :
    chi (L v x) i j =
      k x.1.2 (v x) * chi (v x) i j -
      (∑ a, chi (v x) i a * chi (v x) a j) -
      x.1.2 * stf (weyl (v x) 0) (pair i j) -
      if i = j then sLL (v x) else 0 := by
  refine (congrFun h _).trans ?_
  simp only [Pi.add_apply, rhsL, scrL, add_zero]
  fin_cases i <;> fin_cases j <;> try rfl
  -- Off-diagonal with indices flipped: only a sum needs work.
  refine congrArg₂ (· - ·) ?_ rfl
  refine congrArg₂ (· - ·) ?_ rfl
  refine congrArg₂ (· - ·) rfl ?_
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  exact (mul_comm ..).trans (congrArg₂ (· * ·) (chi_symm ..) (chi_symm ..))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
