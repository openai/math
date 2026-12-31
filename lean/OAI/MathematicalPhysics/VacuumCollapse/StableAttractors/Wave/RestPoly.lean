module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Symbols for paralinearization: polynomial growth

Helper API `GPoly` for building fixed "nice" symbols
(`QSym.nice_of_poly`): test at every scale for smoothness and
polynomial growth of each derivative. Also deduce such growth
for the symbol's derived formulas (`Nice.poly_rhs`, `Nice.poly_coeff`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open scoped ContDiff Accelerate FastAdditive

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Global polynomial smoothness on normed spaces: `PolyAt` at every scale,
every moderate input. See `smooth` and `jet` for ordinary `C^∞` and
polynomial growth. -/
def GPoly (f : E → F) : Prop :=
  ∀ K : Scale, ∀ ⦃x : ℋ E⦄, K.Modt x → K.PolyAt ⊤ f x

namespace GPoly

variable {f g : E → F}

private def boost (x : ℋ E) : Scale where
  val := Cur.n + 2 + ‖x‖
  one_lt := by intro; linarith [norm_nonneg x, Nat.cast_nonneg (α := ℝ) Cur.n]
  large c := by
    obtain ⟨n, hn⟩ := exists_nat_gt c
    evt [Ev.le_n n] with h
    linarith [norm_nonneg x, Nat.cast_le (α := ℝ) |>.mpr h]

theorem smooth (hf : GPoly f) : ContDiff ℝ ∞ f :=
  contDiff_infty.mpr fun i => contDiff_iff_contDiffAt.mpr fun x =>
    let K := boost x
    Ev.const_iff.mp ((hf K (K.const_bd x).modt).reg i le_top)

/-- Joint polynomial bound on any finite initial segment of the derivatives.
Obtain it with one infinite degree in the ultrapower (hence also with a standard
degree by transfer). Indeed test each hyper-input `x` with scale the degree
plus the norm of `x`: we get growth at worst a standard power. -/
theorem jet_up_to (hf : GPoly f) (m : ℕ) :
    ∃ d : ℕ, ∀ i ≤ m, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ (d + ‖x‖)^d := by
  apply Ev.const_iff.mp
  refine Ev.exists_iff.mpr ⟨Cur.n + 2, ?_⟩
  apply (Filter.eventually_all_finite (Set.finite_Iic m)).mpr
  intro i _
  refine Ev.forall_iff.mpr fun x => ?_
  let K := boost x
  have hx : K.Modt x := by
    apply K.val_mag.bd.modt.mono_norm
    exact Ev.all (le_add_of_nonneg_left (by positivity))
  obtain ⟨b, hb⟩ := (hf K hx).iter i le_top
  obtain ⟨n, hn⟩ := exists_nat_gt b
  evt [Ev.le_n n, hb n hn] with hn hb
  rw [Real.rpow_natCast] at hb
  refine hb.trans ?_
  push_cast
  exact pow_le_pow_right₀ K.one_lt.le (show n ≤ Cur.n + 2 by omega)

theorem jet (hf : GPoly f) (i : ℕ) :
    ∃ d : ℕ, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ (d + ‖x‖)^d :=
  (hf.jet_up_to i).imp fun _ h => h i le_rfl

theorem id : GPoly (fun x : E => x) :=
  fun _ _ hx => Scale.PolyAt.id hx

theorem const (v : F) : GPoly (fun _ : E => v) :=
  fun K _ _ => Scale.PolyAt.const (K.const_bd v).modt

theorem comp {g : F → G} (hg : GPoly g) (hf : GPoly f) : GPoly (fun x => g (f x)) :=
  fun K _ hx => (hf K hx).thenPost (hg K (hf K hx).val) le_top

theorem clm (L : E →L[ℝ] F) : GPoly L :=
  fun K _ hx => (id K hx).clm (K.const_bd L).modt

theorem prodMk {g : E → G} (hf : GPoly f) (hg : GPoly g) : GPoly (fun x => (f x, g x)) :=
  fun K _ hx => (hf K hx).prodMk (hg K hx)

theorem fst {f : E → F × G} (hf : GPoly f) : GPoly (fun x => (f x).1) :=
  fun K _ hx => (hf K hx).fst

theorem snd {f : E → F × G} (hf : GPoly f) : GPoly (fun x => (f x).2) :=
  fun K _ hx => (hf K hx).snd

theorem pi {ι : Type} [Fintype ι] {f : E → ι → F} (hf : ∀ i, GPoly (fun x => f x i)) : GPoly f :=
  fun K _ hx => Scale.PolyAt.pi fun i => hf i K hx

theorem apply {ι : Type} [Fintype ι] {f : E → ι → F} (hf : GPoly f) (i : ι) :
    GPoly (fun x => f x i) :=
  fun K _ hx => (hf K hx).apply i

theorem sum {ι : Type} [Fintype ι] {f : ι → E → F} (hf : ∀ i, GPoly (f i)) :
    GPoly (fun x => ∑ i, f i x) :=
  fun K _ hx => Scale.PolyAt.sum (f := f) _ fun i _ => hf i K hx

theorem fderiv (hf : GPoly f) : GPoly (fderiv ℝ f) :=
  fun K _ hx => (hf K hx).fderiv le_top

theorem clm_apply {f : E → F →L[ℝ] G} (hf : GPoly f) (hg : GPoly g) : GPoly (fun x => f x (g x)) :=
  fun K _ hx => (hf K hx).clm_apply (hg K hx)

theorem add (hf : GPoly f) (hg : GPoly g) : GPoly (fun x => f x + g x) :=
  fun K _ hx => (hf K hx).add (hg K hx)

theorem sub (hf : GPoly f) (hg : GPoly g) : GPoly (fun x => f x - g x) :=
  fun K _ hx => (hf K hx).sub (hg K hx)

theorem mul {f g : E → ℝ} (hf : GPoly f) (hg : GPoly g) : GPoly (fun x => f x * g x) :=
  fun K _ hx => (hf K hx).mul (hg K hx)

theorem smul {f : E → ℝ} (hf : GPoly f) (hg : GPoly g) : GPoly (fun x => f x • g x) :=
  fun K _ hx => (hf K hx).smul (hg K hx)

end GPoly
end

namespace Coeff
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Read off matrix entry of `rhs` as acting on flattened jets. -/
def slope (i : ι) (s : Slot ι) (a : Coeff ι) : ℝ :=
  match s with
  | (.inl l, j) => a.low l i j
  | (.inr (k, l), j) =>
    if j = i then Fin.cases (2 * a.p.d k) (a.p.c k) l else 0

theorem rhs_sum (a : Coeff ι) (v : Slot ι → ℝ) (i : ι) :
    a.rhs v i = ∑ s, slope i s a * v s := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, add_comm (∑ _, _)]
  simp only [rhs, WP.rhs, lower, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, slope, Slot.hess, Slot.lower, ite_mul, zero_mul, Fintype.sum_ite_eq']
  congr 1
  rw [Fintype.sum_prod_type, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_succ (n := 3)]
  simp only [Fin.cases_zero, Fin.cases_succ]

theorem rhs_single (a : Coeff ι) (s : Slot ι) (i : ι) :
    a.rhs (Pi.single s 1) i = slope i s a := by
  simp only [rhs_sum, Pi.single_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq']

omit [Fintype ι] in
theorem continuous_slope (i : ι) (s : Slot ι) : Continuous (slope i s) := by
  change Continuous (fun a => slope i s a)
  rcases s with ⟨l | ⟨k, l⟩, j⟩
  · simp only [slope, low]
    fun_prop
  · cases l using Fin.cases <;>
      simp only [slope, Fin.cases_zero, Fin.cases_succ, p, WP.c, WP.d] <;>
      split_ifs <;> fun_prop

omit [DecidableEq ι] in
theorem linear_rhs (a : Coeff ι) : IsLinearMap ℝ a.rhs := by
  classical
  constructor <;> intro x y <;> funext i
  · simp only [rhs_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · simp only [rhs_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

end Coeff

namespace QSym
variable {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {Q : QSym ι P}

theorem nice_of_poly (hw : GPoly Q.wp) (hl : GPoly Q.low) : Q.Nice :=
  ⟨fun _ _ => ⟨hw.smooth.contDiffAt, fun _ _ => hl.smooth.contDiffAt⟩, hw, hl⟩

private abbrev Inp (ι P : Type) := P × (Slot ι → ℝ)

namespace Nice
variable (h : Q.Nice)
include h

private theorem poly_wp :
    GPoly (fun z : Inp ι P => Q.wp (z.1, Slot.lower z.2 none)) :=
  GPoly.comp h.wp (GPoly.id.fst.prodMk (.pi fun _ => GPoly.id.snd.apply _))

theorem poly_rhs : GPoly (Function.uncurry Q.rhs) := by
  unfold Function.uncurry rhs WP.rhs
  have hp := h.poly_wp
  have hl : GPoly (fun z : Inp ι P => Slot.lower z.2) :=
    .pi fun _ => .pi fun _ => GPoly.id.snd.apply _
  have hh (i j) : GPoly (fun z : Inp ι P => Slot.hess z.2 i j) :=
    .pi fun _ => GPoly.id.snd.apply _
  refine .add (.add ?_ ?_) (.comp h.low (GPoly.id.fst.prodMk hl))
  · exact .sum fun i => .sum fun j => ((hp.fst.apply i).apply j).smul (hh _ _)
  · exact .sum fun i => .smul (.mul (.const 2) (hp.snd.apply i)) (hh _ _)

/-- Linearization identity in terms of the joint derivative. -/
theorem diff_rhs (p : P) (u v : Slot ι → ℝ) :
    fderiv ℝ (Function.uncurry Q.rhs) (p, u) (0, v) = (Q.coeff p u).rhs v := by
  have d := (h.poly_rhs.smooth.differentiable (by simp) (p, u)).hasFDerivAt
  have he := d.comp u ((hasFDerivAt_const p u).prodMk (hasFDerivAt_id u))
  rw [← ((h.reg p _).of_le le_top).fderiv_rhs v]
  exact DFunLike.congr_fun he.fderiv.symm v

theorem poly_coeff : GPoly (Function.uncurry Q.coeff) := by
  classical
  have hh (k : Option (Fin 4)) (i j : ι) :
      GPoly (fun z : Inp ι P => (Q.coeff z.1 z.2).low k i j) := by
    let s : Slot ι := (.inl k, j)
    have hh := (h.poly_rhs.fderiv.clm_apply (.const (0, Pi.single s 1))).apply i
    simp_rw [fun z : Inp ι P => h.diff_rhs z.1 z.2, Coeff.rhs_single] at hh
    exact hh
  exact h.poly_wp.prodMk (.pi fun k => .pi fun i => .pi (hh k i))

end Nice
end QSym

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
