module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Fourier

/-!
Finite-orbit hypothesis; rational weight slash.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

namespace Round

open ModularGroup (S T)

def turn (k : ℚ) (g : ℍ → ℂ) (γ : SL(2,ℤ)) (τ : ℍ) :=
  g (γ • τ) * J γ τ ^ (-(k:ℂ))

def orbit (k : ℚ) (g : ℍ → ℂ) : Set (ℍ → ℂ) :=
  turn k g '' {γ | 0 < γ 1 0}

variable {k : ℚ} {g : ℍ → ℂ} {γ : SL(2,ℤ)}

theorem turn_mem (hc : 0 < γ 1 0) : turn k g γ ∈ orbit k g :=
  ⟨γ,hc,rfl⟩


theorem turn_eval (k : ℚ) (g : ℍ → ℂ) (γ τ) : g (γ • τ) = J γ τ ^ (k:ℂ) * turn k g γ τ := by
  rw [turn,mul_left_comm, ← Complex.cpow_add _ _ (J_ne γ τ),add_neg_cancel,
    Complex.cpow_zero,mul_one]

theorem turn_two (g γ) : turn 2 g γ = g ∣[(2:ℤ)] γ := by
  funext τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_apply, ← J,turn,
    Complex.cpow_neg,zpow_neg,zpow_ofNat]
  push_cast
  rw [Complex.cpow_ofNat]

private theorem jpos (hc : 0 < γ 1 0) (τ) : 0 < (J γ τ).im := by
  simpa [J] using mul_pos (by exact_mod_cast hc : (0:ℝ) < γ 1 0) τ.im_pos

private theorem control_pow (hc : 0 < γ 1 0) (r : ℝ) :
    Controlled (fun τ => J γ τ ^ (r:ℂ)) := by
  have h := Controlled.controlled_denom γ
  simp only [ModularGroup.denom_apply] at h
  constructor
  · intro τ
    exact (differentiableAt_id.cpow_const (c:=(r:ℂ)) (Or.inr (jpos hc τ).ne')).mdifferentiableAt.comp
      τ (h.holo τ)
  · apply ((Controlled.poly_denom_zpow γ ⌊r⌋).max (Controlled.poly_denom_zpow γ ⌈r⌉)).of_le'
    intro τ
    rw [abs_norm,Complex.norm_cpow_real,ModularGroup.denom_apply, ← J,
      ← Real.rpow_intCast, ← Real.rpow_intCast, le_max_iff]
    rcases le_total ‖J γ τ‖ 1 with l|l
    · exact Or.inl (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (J_ne γ τ)) l (Int.floor_le r))
    · exact Or.inr (Real.rpow_le_rpow_of_exponent_le l (Int.le_ceil r))


theorem turn_control (h : Controlled g) (hc : 0 < γ 1 0) : Controlled (turn k g γ) := by
  have h' : Controlled (fun τ => g (γ • τ)) := by
    have t : Controlled (g ∣[(0:ℤ)] γ) := h.slash _ _
    convert t using 1
    funext τ
    rw [ModularForm.SL_slash_apply,neg_zero,zpow_zero,mul_one]
  have p := control_pow hc (-(k:ℝ))
  push_cast at p
  exact h'.mul p

/-! ## Translations -/


open ModularGroup (coe_T_zpow coe_S)
open Matrix

theorem right_T (k g γ) (n : ℤ) (τ : ℍ) :
    turn k g (γ*T^n) τ = turn k g γ ((n:ℝ)+ᵥτ) := by
  have e : J (γ*T^n) τ = J γ ((n:ℝ)+ᵥτ) := by
    simp [J,coe_T_zpow,mul_apply,Fin.sum_univ_two]
    ring
  rw [turn,turn,e,mul_smul,modular_T_zpow_smul]

theorem left_T (k) (h : Period 1 g) (γ) (n : ℤ) :
    turn k g (T^n*γ) = turn k g γ := by
  funext τ
  have p := h.int_mul n
  rw [mul_one] at p
  rw [turn,turn,mul_smul, modular_T_zpow_smul,p]
  simp [J]

private def trans (n : ℤ) : orbit k g → orbit k g :=
  fun f => ⟨fun τ => f.val ((n:ℝ)+ᵥτ), by
    rcases f with ⟨_,γ,h,rfl⟩
    refine ⟨γ*T^n,?_,funext (right_T k g γ n)⟩
    simpa [coe_T_zpow,mul_apply,Fin.sum_univ_two] using (show 0 < γ 1 0 from h)⟩


private theorem common (h : (orbit k g).Finite) :
    ∃ N : ℕ, 0 < N ∧ ∀ f ∈ orbit k g, Period N f := by
  let p := trans (k:=k) (g:=g)
  obtain ⟨i,j,l,e⟩ : ∃ i j, j < i ∧ p i = p j := by
    have := h.fintype
    obtain ⟨i,j,n,e⟩ := Finite.exists_ne_map_eq_of_infinite p
    exact (lt_or_gt_of_ne n).elim (fun l => ⟨_,_,l,e.symm⟩) (fun l => ⟨_,_,l,e⟩)
  have ij : 0 < i-j := sub_pos.mpr l
  refine ⟨(i-j).toNat, by omega, fun f hf τ => ?_⟩
  have t := congrArg (fun r => (r ⟨f,hf⟩).val ((-(j:ℝ))+ᵥτ)) e
  simp only [p,trans,← add_vadd,add_neg_cancel,zero_vadd] at t
  rwa [← Int.cast_natCast,Int.toNat_of_nonneg ij.le,Int.cast_sub,sub_eq_add_neg]


def lower (c : ℤ) : SL(2,ℤ) := ⟨!![1,0;c,1],by simp [det_fin_two]⟩

private theorem div_cpow (z w : ℍ) (r : ℂ) :
    ((z:ℂ)/w)^r = (z:ℂ)^r / (w:ℂ)^r := by
  have low (z : ℍ) : 0 ≤ (Complex.log z).im := by
    rw [Complex.log_im,Complex.arg_nonneg_iff]; exact z.im_pos.le
  have high (z : ℍ) : (Complex.log z).im < π := by
    rw [Complex.log_im,Complex.arg_lt_pi_iff]; exact Or.inr z.im_pos.ne'
  have t := Complex.log_exp (x:=Complex.log z - Complex.log w)
    (by rw [Complex.sub_im]; linarith [low z,high w])
    (by rw [Complex.sub_im]; linarith [high z,low w])
  rw [Complex.exp_sub,Complex.exp_log z.ne_zero,Complex.exp_log w.ne_zero] at t
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero z.ne_zero w.ne_zero),
    Complex.cpow_def_of_ne_zero z.ne_zero, Complex.cpow_def_of_ne_zero w.ne_zero,
    t,sub_mul,Complex.exp_sub]

private theorem low {c : ℤ} (per : Period (-c) (turn k g S)) :
    turn k g (lower c) = g := by
  funext τ
  obtain ⟨z,rfl⟩ := MulAction.surjective S τ
  have m : lower c * S = S * T^(-c) := by
    ext i j
    change ((lower c : Matrix (Fin 2) (Fin 2) ℤ) * S) i j = ((S : Matrix (Fin 2) (Fin 2) ℤ) * (T^(-c) : SL(2,ℤ))) i j
    rw [coe_S,coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [lower,mul_apply,Fin.sum_univ_two]
  have j (w) : J S w = w := by simp [J,coe_S]
  have jl : J (lower c) (S • z) = (((-(c:ℝ))+ᵥz : ℍ) : ℂ)/z := by
    rw [J,modular_S_smul]
    simp [lower]
    have := z.ne_zero
    field_simp
  rw [turn, ← mul_smul, m, mul_smul, modular_T_zpow_smul, Int.cast_neg,
    turn_eval k g, turn_eval k g S z, per, j,j,jl,div_cpow,
    Complex.cpow_neg,Complex.cpow_neg]
  have nz (w : ℍ) : (w:ℂ)^(k:ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl w.ne_zero)
  rw [inv_div_inv, ← mul_div_assoc, div_eq_iff (nz _)]
  ring


/-- A finite orbit, with common period chosen. -/
structure Cycle (k : ℚ) (g : ℍ → ℂ) (N : ℕ) : Prop where
  pos : 0 < N
  fin : (orbit k g).Finite
  control : Controlled g
  periodic : ∀ f ∈ orbit k g, Period N f

theorem cycle (h : Controlled g) (fin : (orbit k g).Finite) :
    ∃ N, Cycle k g N := by
  obtain ⟨N,hN,p⟩ := common fin
  exact ⟨N,hN,fin,h,p⟩

namespace Cycle
variable {N : ℕ} (s : Cycle k g N)
include s

theorem real : (0:ℝ) < N := by exact_mod_cast s.pos

theorem complex : (N:ℂ) ≠ 0 := by exact_mod_cast s.pos.ne'

theorem lower_eq {c : ℤ} (h : (N:ℤ) ∣ c) : turn k g (lower c) = g := by
  apply low
  obtain ⟨m,rfl⟩ := h
  have p := (s.periodic _ (turn_mem (γ:=S) (by decide))).int_mul (-m)
  push_cast at *
  rwa [mul_comm, ← neg_mul]

theorem mem : g ∈ orbit k g := by
  have h : turn k g (lower N) ∈ orbit k g :=
    turn_mem (show (0:ℤ) < N by exact_mod_cast s.pos)
  rwa [s.lower_eq dvd_rfl] at h

theorem controlled {f} (hf : f ∈ orbit k g) : Controlled f := by
  obtain ⟨γ,h,rfl⟩ := hf
  exact turn_control s.control h

theorem series {f} (hf : f ∈ orbit k g) : QSeries N f (qcoef N f) :=
  (s.controlled hf).qseries s.real (s.periodic _ hf)


theorem ext {f f'} (hf : f ∈ orbit k g) (hf' : f' ∈ orbit k g)
    (e : qcoef N f = qcoef N f') : f = f' :=
  (s.series hf).ext (e.symm ▸ (s.series hf'))

omit s in
theorem eigen_coeff {S U a} (h : Eigen S U a) (s : Cycle k (f a) N) (m : ℕ) :
    qcoef N (f a) (m*N) = a m := by
  have t := h.series.widen s.pos
  rw [mul_one] at t
  rw [(s.series s.mem).unique t s.real]
  simp [Nat.mul_div_cancel _ s.pos]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Cycle
