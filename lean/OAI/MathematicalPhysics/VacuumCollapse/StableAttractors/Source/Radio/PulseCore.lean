module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.Rotate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Toolkit for single radiation pulses [V] F2

Behind `PulseAPI` and `PulseBounds`.

* Spatial operator calculus (`Grade`) to keep track of order and
  dilation gain in the words. Primitive budget.
* Covariance under evolution (`evolve`). Here `lift` is its
  amplitude action, rotation-dilation.
* Rates and their variation.
* Towards the letter rules on signals.
* Symbols (derivative bounds) of pieces of a pulse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology Cyl Wedge

open scoped Dominance

section Qualitative
open Extensions
open scoped EO

/-! ## Graded operators -/

/-- Formal k-th primitive of a word on data (`Word.profile` for k = 0). -/
def line (c : Config) (w : Word) (k : ℕ) (φ : Profile) : Profile :=
  w.act (data c φ) k

/-- Graded algebra of spatial operators, with differentiation count bound and
dilation gain. -/
inductive Grade (v : Rates) : (Profile → Profile) → ℕ → ℝ → Prop
  | zero {n r} : Grade v (fun _ => 0) n r
  | id {n} : Grade v (fun f => f) n 0
  | diff {F n r} : Grade v F n r → (i : Fin 3) →
      Grade v (fun f => pd i (F f)) (n + 1) (r - wt v i)
  | mul {F n r} : Grade v F n r → (i : Fin 3) →
      Grade v (fun f x => x i • F f x) n (wt v i + r)
  | sub {F G n r} : Grade v F n r → Grade v G n r → (a : ℝ) →
      Grade v (fun f x => F f x - a • G f x) n r

variable {v : Rates} {c : Config} {F : Profile → Profile} {n : ℕ} {r : ℝ}
  {φ ψ : Profile} {x : X 3}

lemma op_replicate (k n : ℕ) (hk : k ≤ n) :
    Grade v (fun φ => pds (List.replicate k 0) φ) n (-(k : ℝ)) := by
  induction k generalizing n with
  | zero => rw [Nat.cast_zero, neg_zero]; exact .id
  | succ k ih =>
    cases n
    · omega
    rw [List.replicate_succ]
    simpa [pds_cons, neg_add_rev, sub_eq_add_neg, add_comm] using
      (ih _ (Nat.le_of_succ_le_succ hk)).diff 0

lemma gain_cons (a : Letter) (w : Word) :
    Word.gain (a :: w) v = a.gain v + w.gain v := rfl

lemma need_cons (a : Letter) (w : Word) :
    Word.need (a :: w) c = w.need c + a.order := by
  simp only [Word.need, Word.order, List.map_cons, List.sum_cons]; omega

lemma line_cons (c : Config) (a : Letter) (w : Word) (k : ℕ) :
    line c (a :: w) k = fun φ => a.act (fun n => line c w n φ) k := rfl

/-- Homogeneity of each formal primitive (base profile shifted by the moment count). -/
lemma grade_line (v : Rates) (c : Config) (w : Word) (k : ℕ) :
    Grade v (line c w k) (w.need c) (w.gain v + k - c.moments) := by
  induction w generalizing k with
  | nil =>
    change Grade v (fun φ => data c φ k) c.moments (0 + _ - _)
    unfold data
    split
    · exact .zero
    · have hk : k ≤ c.moments := by omega
      simpa only [Nat.cast_sub hk, neg_sub, zero_add] using
        op_replicate (v := v) _ _ (Nat.sub_le c.moments k)
  | cons a w ih =>
    rw [need_cons, gain_cons, line_cons, add_assoc, add_sub_assoc]
    have step : 1 + (Word.gain w v + k - c.moments) =
        Word.gain w v + (k + 1 : ℕ) - c.moments := by push_cast; ring
    cases a with
    | prim =>
      rw [Letter.gain, step]
      exact ih _
    | diff i =>
      rw [Letter.gain, neg_add_eq_sub]
      exact (ih k).diff i
    | mul i =>
      rw [Letter.gain]
      by_cases e : i = 0
      · simp only [Letter.act, ite_eq_left e]
        apply Grade.sub ((ih k).mul i)
        rw [e, wt_zero, step]
        exact ih _
      · simp only [Letter.act, ite_eq_right e, sub_zero]
        exact (ih k).mul i

lemma grade_word (v : Rates) (c : Config) (w : Word) :
    Grade v (w.profile c) (w.need c) (w.gain v - c.moments) := by
  simpa only [Nat.cast_zero, add_zero] using! grade_line v c w 0

namespace Grade

lemma congr (h : Grade v F n r) (e : φ =ᶠ[𝓝 x] ψ) : F φ =ᶠ[𝓝 x] F ψ := by
  induction h with
  | zero => exact .rfl
  | id => exact e
  | diff _ i ih => exact pd_congr_ev _ ih
  | mul _ _ ih => filter_upwards [ih] with y hy using congrArg (_ • ·) hy
  | sub _ _ _ ih jh =>
    filter_upwards [ih, jh] with y hy ey
    rw [hy, ey]

variable {k : ℕ∞}

/-- Joint regularity including parameters; lose `n` derivatives. -/
lemma joint {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {φ : P → Profile} (h : Grade v F n r)
    (hf : CAt (k + n) (fun z : P × X 3 => φ z.1 z.2) (p, x)) :
    CAt k (fun z : P × X 3 => F (φ z.1) z.2) (p, x) := by
  induction h generalizing k with
  | zero => exact contDiffAt_const
  | id => exact hf.lower (by enat_omega)
  | @diff F n _ _ i ih =>
    have e := ih (k := k + 1) (hf.lower (by enat_omega))
    have j : CAt (k + 1) (Function.uncurry (fun z : P × X 3 => F (φ z.1))) ((p, x), x) :=
      e.comp (f := fun z => (z.1.1, z.2)) ((p, x), x) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    exact (j.fderiv (g := Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const
  | mul _ i ih =>
    exact ((contDiffAt_apply _ _ i x).comp (p, x) contDiffAt_snd).smul (ih hf)
  | sub _ _ _ ih jh => exact (ih hf).sub ((jh hf).const_smul _)

lemma reg (h : Grade v F n r) (hf : CAt (k + n) φ x) : CAt k (F φ) x := by
  have hj := h.joint (φ := fun _ => φ) (hf.comp (x, x) contDiffAt_snd)
  exact hj.comp (f := fun y => (y, y)) x (contDiffAt_id.prodMk contDiffAt_id)

lemma diff_of (h : Grade v F n r) (hf : COn (↑(n + 1)) φ univ) (x : X 3) :
    DifferentiableAt ℝ (F φ) x :=
  (h.reg ((hf x trivial).lower (by enat_omega))).diff1

lemma linear (h : Grade v F n r) (hf : COn n φ univ) (hg : COn n ψ univ) (a b : ℝ) :
    F (a • φ + b • ψ) = a • F φ + b • F ψ := by
  induction h with
  | zero => simp
  | id => rfl
  | diff h i ih =>
    dsimp only
    rw [ih (hf.lower (by enat_omega)) (hg.lower (by enat_omega))]
    funext x
    exact pd_of i (((h.diff_of hf x).hasFDerivAt.const_smul a).add
      ((h.diff_of hg x).hasFDerivAt.const_smul b))
  | mul _ _ ih =>
    funext x
    dsimp only
    rw [ih hf hg]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [smul_add, smul_comm _ a, smul_comm _ b]
  | sub _ _ c ih jh =>
    funext x
    dsimp only
    rw [ih hf hg, jh hf hg]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [smul_add, smul_comm c a, smul_comm c b, add_sub_add_comm, ← smul_sub, ← smul_sub]

end Grade

/-! ## Primitive identity -/

lemma cost_cons (a : Letter) (w : Word) : Word.cost (a :: w) = a.cost + w.cost := rfl

/-- Primitive ladder within budget. -/
lemma pd_line (w : Word) (k : ℕ) (hk : k + w.cost < c.moments)
    (hf : COn (1 + (w.need c : ℕ∞)) φ univ) :
    pd 0 (line c w (k + 1) φ) = line c w k φ := by
  induction w generalizing k with
  | nil =>
    change pd _ (data c φ (k + 1)) = data c φ k
    unfold data
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show c.moments - k = (c.moments - (k + 1)) + 1 by omega,
      List.replicate_succ]
    rfl
  | cons a w ih =>
    rw [cost_cons] at hk
    rw [need_cons, Nat.cast_add] at hf
    replace ih (m) (hm) := ih m hm (hf.lower (by enat_omega))
    rw [line_cons, line_cons]
    cases a with
    | prim =>
      rw [Letter.cost] at hk
      exact ih (k + 1) (by omega)
    | diff i =>
      rw [Letter.order, Nat.cast_one] at hf
      funext x
      simp only [Letter.act]
      have g := (grade_line 0 c w (k + 1)).reg (k := 2)
        ((hf x trivial).lower (by enat_omega))
      rw [pd_comm _ _ g, ih k (by omega)]
    | mul i =>
      funext x
      have g (n) : DifferentiableAt ℝ (line c w n φ) x :=
        (grade_line 0 c w n).diff_of (hf.lower (by enat_omega)) x
      have a : DifferentiableAt ℝ (fun y : X 3 => y i) x := by fun_prop
      by_cases e : i = 0
      · rw [Letter.cost, ite_eq_left e] at hk
        simp only [Letter.act, ite_eq_left e]
        have b : DifferentiableAt ℝ (fun _ => ((k + 1 : ℕ) : ℝ)) x := differentiableAt_const _
        rw [pd_sub _ (a.fun_smul (g _)) (b.fun_smul (g _)),
          pd_smul _ a (g _), pd_smul _ b (g _),
          pd_const, pd_proj_coord, ite_eq_left e, ih k (by omega), ih (k + 1) (by omega)]
        -- k+1 instead of k absorbs differentiating the coordinate.
        rw [zero_smul, one_smul, zero_add, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      · simp only [Letter.act, ite_eq_right e, sub_zero]
        rw [pd_smul _ a (g _), pd_proj_coord, ite_eq_right e, zero_smul, zero_add, ih k (by omega)]

/-! ## Evolution -/

def lift (v : Rates) (r t : ℝ) : X 2 →L[ℝ] X 2 :=
  (Real.exp (v.κ * t) ^ r) • rotate (2 * v.ω * t)

lemma lift_deriv (v : Rates) (r : ℝ) (y : X 2) :
    HasDerivAt (fun t => lift v r t y)
      ((v.κ * r) • y + (2 * v.ω) • turn y) 0 := by
  have a := (((hasDerivAt_id' (0 : ℝ)).const_mul v.κ).mul_const r).exp
  have b := (hasDerivAt_id' (0 : ℝ)).const_mul (2 * v.ω)
  have e := a.smul ((b.cos.smul_const y).add (b.sin.smul_const (turn y)))
  rw [add_comm]
  simpa only [Pi.add_apply, Real.exp_mul _ r, mul_zero, zero_mul, Real.exp_zero, Real.one_rpow,
    Real.sin_zero, Real.cos_zero, neg_zero, mul_one, one_mul, zero_smul, one_smul,
    zero_add, add_zero] using! e

lemma evolve_eq (r t : ℝ) :
    evolve v r t φ x = lift v r t (φ (dil v (Real.exp (v.κ * t))⁻¹ x)) := by
  simp [lift, evolve, rotate_eq]

variable {s t : ℝ}

lemma lift_self (x : X 2) : lift v r 0 x = x := by simp [lift, rotate_zero]

lemma lift_add (x : X 2) : lift v r s (lift v r t x) = lift v r (s + t) x := by
  simp only [lift, smul_apply, map_smul, rotate_add]
  rw [smul_smul, mul_add v.κ, Real.exp_add,
    Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, mul_add (2 * v.ω)]
  rw [mul_comm]

lemma evolve_evolve :
    evolve v r s (evolve v r t φ) = evolve v r (s + t) φ := by
  funext x
  rw [evolve_eq, evolve_eq, lift_add, dil_dil (by positivity) (by positivity),
    evolve_eq]
  rw [mul_add, Real.exp_add, mul_inv_rev]

lemma lift_shift (a : ℝ) (x : X 2) :
    lift v (r - a) t x =
      ((Real.exp (v.κ * t))⁻¹ ^ a) • lift v r t x := by
  simp only [lift, smul_apply]
  rw [smul_smul, Real.inv_rpow (Real.exp_pos _).le,
    Real.rpow_sub (Real.exp_pos _), div_eq_mul_inv, mul_comm]

lemma mul_evolve (i : Fin 3) :
    (fun x => x i • evolve v r t φ x) =
      evolve v (r + wt v i) t (fun x => x i • φ x) := by
  funext x
  rw [evolve_eq, evolve_eq, dil_apply, map_smul, mul_comm _ (x i),
    ← smul_smul, ← lift_shift, add_sub_cancel_right]

lemma pd_dil (v : Rates) (i : Fin 3) (d : ℝ) (x : X 3) :
    pd i (dil v d) x = (d ^ wt v i) • axis (X 3) i := by
  rw [pd, fderiv_dil]
  funext j
  simp only [dil_apply, Pi.smul_apply, axis_apply, smul_eq_mul]
  split
  · subst j; rfl
  · simp

lemma pd_evolve (i : Fin 3) (hf : Differentiable ℝ φ) :
    pd i (evolve v r t φ) =
      evolve v (r - wt v i) t (pd i φ) := by
  funext x
  have hd := (dil_reg v (Real.exp (v.κ * t))⁻¹ x).diff le_top
  have e : evolve v r t φ = _ := funext (fun _ => evolve_eq _ _)
  rw [e, pd_clm, pd_chain i (hf _) hd,
    pd_dil, map_smul, map_smul, evolve_eq, lift_shift]
  · rfl
  · exact (hf _).comp x hd

/-- Covariance; in particular for word operators. This makes `echo` a time
shift on whole signals. -/
lemma Grade.evolve_comm (h : Grade v F n r)
    (hf : COn n φ univ) (a t : ℝ) :
    F (evolve v a t φ) = evolve v (a + r) t (F φ) := by
  induction h with
  | zero =>
    funext x; dsimp only; rw [evolve_eq]; exact (map_zero _).symm
  | id => rw [add_zero]
  | diff h i ih =>
    dsimp only
    rw [ih (hf.lower (by enat_omega)), pd_evolve, add_sub_assoc]
    exact h.diff_of hf
  | mul _ i ih =>
    dsimp only
    rw [ih hf, mul_evolve, add_assoc, add_comm _ (wt v i)]
  | sub _ _ _ ih jh =>
    funext x
    dsimp only
    rw [ih hf, jh hf, evolve_eq, evolve_eq, evolve_eq, map_sub, map_smul]

/-! ## Rate bookkeeping -/

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P} {v : P → Rates} {t : P → ℝ} {x : P → X 3} {k : ℕ∞}

lemma remap_reg (hn : (v p).κ ≠ 0) (hv : CAt k v p)
    (ht : CAt k t p) (hx : CAt k x p) :
    CAt k (fun q => dil (v q) (Real.exp ((v q).κ * t q))⁻¹ (x q)) p := by
  have hc := CAt.pi_iff.mp hv 0
  apply CAt.pi_iff.mpr; intro i
  simp only [dil, ← Real.exp_neg, ← Real.exp_mul]
  exact ((hc.mul ht).neg.mul (hv.thenPost (((Weight.wt i).smooth _ hn).lower le_top))).exp.mul
    (CAt.pi_iff.mp hx i)

lemma lift_reg {r : P → ℝ} (hv : CAt k v p) (hr : CAt k r p) (ht : CAt k t p) :
    CAt k (fun q => lift (v q) (r q) (t q)) p := by
  have hθ : CAt k (fun q => 2 * (v q).ω * t q) p :=
    (contDiffAt_const.mul (CAt.pi_iff.mp hv 3)).mul ht
  simp only [lift, ← Real.exp_mul]
  exact (((CAt.pi_iff.mp hv 0).mul ht).mul hr).exp.smul
    (hθ.thenPost ((rotate_reg _).lower le_top))

end

/-! ## Single signals -/

variable {p : X 4} {w : Word}

lemma single_com (b : ℝ) (z : X 4) :
    single c v φ b w (com focus v b z) =
      lift v (m v + w.gain v) (z 0 - b) (w.profile c φ (X.tail z)) := by
  rw [single, time_com, tail_com, pulse, evolve_eq, add_sub_cancel_left]
  rw [depth, dil_inv_dil (Real.exp_pos _)]

/-- Carry is time derivative in comoving coordinates. -/
lemma carry_eq {f : X 4 → X 2} {b : ℝ}
    (hk : v.κ ≠ 0) (hf : DifferentiableAt ℝ f (com focus v b p)) :
    carry v f (com focus v b p) =
      pd 0 (fun z => f (com focus v b z)) p := by
  have e (x : X 3) : v.κ • (wt v * (x - focus)) = dilator v x := by
    funext i
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, dilator, ← mul_assoc]
    cases i using Fin.cases with
    | zero => rw [wt_zero, X.cons_zero, mul_one]
    | succ i =>
      rw [wt_succ, X.cons_succ]
      rw [show v.κ * αs v i = v.b i from mul_div_cancel₀ _ hk]
  rw [pd_comp 0 hf ((com_reg _ _ _ _).diff le_top), pd_com_time, e, Fin.sum_univ_succ]
  simp only [Axes.coord_pi, X.cons_zero, one_smul, X.cons_succ]
  rfl

/-- Carry law on a single signal via `lift_deriv`. -/
lemma carry_single (hk : v.κ ≠ 0) (hf : DifferentiableAt ℝ (single c v φ s w) p) :
    carry v (single c v φ s w) p = gen v (w.gain v) (single c v φ s w p) := by
  obtain ⟨z, rfl⟩ : ∃ z, com focus v s z = p := ⟨_, com_uncom ..⟩
  have e (u : ℝ) :
      single c v φ s w (com focus v s (z + u • axis (X 4) 0)) =
        lift v (m v + w.gain v) u (single c v φ s w (com focus v s z)) := by
    have et : X.tail (z + u • axis (X 4) 0) = X.tail z := by
      simp [X.axis_zero]
    rw [single_com, single_com, et, lift_add]
    simp [add_comm, add_sub_assoc]
  rw [carry_eq hk hf]
  apply ((hf.comp z ((com_reg _ _ _ _).diff le_top)).along_line _).unique
  simp only [Function.comp_apply, e]
  exact lift_deriv ..

lemma pd_single (i : Fin 3) (hf : DifferentiableAt ℝ (single c v φ s w) p)
    (hd : Differentiable ℝ (w.profile c φ)) :
    pd i.succ (single c v φ s w) p =
      evolve v (m v + w.gain v - wt v i) (p 0 - s) (pd i (w.profile c φ)) (X.tail p - focus) := by
  -- Slice to time `p 0`, then translate.
  obtain ⟨t, x, rfl⟩ : ∃ t x, X.cons t x = p := ⟨_, _, X.cons_tail p⟩
  have e : (fun y => single c v φ s w (X.cons t y)) =
      fun y => evolve v (m v + w.gain v) (t - s) (w.profile c φ) (y + -focus) := by
    simp [single, pulse, sub_eq_add_neg]
  rw [← pd_slice i hf, e, pd_comp_add_right, pd_evolve i hd, X.cons_zero, X.tail_cons,
    sub_eq_add_neg _ focus]

lemma d_pos (hv : Good c v) : 0 < c.D := by
  have := hv.many; have := hv.deep; omega

lemma need_small (hv : Good c v) (hw : w.Small c) :
    (2 : ℕ∞) + w.need c ≤ c.W := by
  unfold Config.W Word.need Config.moments
  have := d_pos hv; have := hw.2
  exact_mod_cast show 2 + (10 * c.D + w.order) ≤ _ by omega

lemma small_tail {a : Letter} (hw : Word.Small (a :: w) c) :
    w.Small c :=
  ⟨(Nat.le_add_left _ a.cost).trans hw.1,
    (Nat.le_add_left _ a.order).trans hw.2⟩

end Qualitative

/-! ## Dilated symbol calculation -/

variable {c : Config} {G : Gauge}
variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Axes P ι] {cap : ℋ (ι → ℝ)} {p : ℋ P} {M : Mask ι}
  {k : ℕ∞} {R s : ℋ ℝ}

/-- Symbol majorant of a graded operator on profiles at bounded points.
Each differentiation can cost `R`. -/
lemma Grade.sym
    {φ : ℋ (P → Profile)} {y : ℋ (X 3)}
    {v : Rates} {F : Profile → Profile} {n : ℕ} {r : ℝ}
    (h : Grade v F n r)
    (hR : G.Dom (1 : ℋ ℝ) R) (hy : G.Dom y 1)
    (hf : G.Sym (k + n) (fun z : P × X 3 => φ z.1 z.2)
      (p, y) (Sum.elim cap (fun _ => R)) s M.left) :
    G.Sym k (fun z : P × X 3 => F (φ z.1) z.2)
      (p, y) (Sum.elim cap (fun _ => R)) (s * R ^ n) M.left := by
  have hx (k) (i : Fin 3) : G.Sym k (fun z : P × X 3 => z.2 i)
      (p, y) (Sum.elim cap (fun _ => R)) 1 M.left :=
    (Gauge.Drift.coord_self (Sum.inr i) (by simpa)).sym
      (hy.mono_left (Ev.all (norm_le_pi_norm y i)))
  induction h generalizing k with
  | zero => exact .zero
  | id => exact (hf.lower le_self_add).mono (by dominance)
  | diff _ i ih =>
    have hh := ih (k := k + 1) (hf.lower (by push_cast; rw [add_assoc, add_comm (1 : ℕ∞)]))
    exact (hh.pd_fiber i le_rfl).mono (by simpa only [pow_succ, mul_assoc] using Gauge.Dom.refl)
  | mul _ i ih =>
    simpa using (hx k i).smul (ih hf)
  | sub _ _ a ih jh =>
    exact (ih hf).sub (by simpa using (Gauge.Sym.fixed a).smul (jh hf))

open Gauge

lemma times {f g : ℋ (P → ℝ)} {a b : ℋ ℝ}
    (hf : G.Drift k f p cap a M) (hg : G.Drift k g p cap b M)
    (h : G.Dom (a * b) s)
    (hf₀ : G.Dom (f p * b) s) (hg₀ : G.Dom (a * g p) s) :
    G.Drift k (fun q => f q * g q) p cap s M := by
  have h₁ := (hf.center.mul hg.center).mono h
  have h₂ := ((Gauge.Sym.const Dom.refl).mul hg.center).mono hf₀
  have h₃ := (hf.center.mul (.const Dom.refl)).mono hg₀
  refine ((((h₁.add h₂).add h₃).drift.add (.const (f p * g p))).congr ?_)
  evt []
  apply Eventually.of_forall
  intro q; ring

/-- Small drift of the log carries over to small *relative* drift.
Subtract off the value and factor out the centered log by smooth division. -/
lemma exp_drift {f : ℋ (P → ℝ)}
    (hf : G.Drift k f p cap s M) (h : G.Dom s 1) :
    G.Drift k (fun q => Real.exp (f q)) p cap (s * Real.exp (f p)) M := by
  let sl := slopeMap Real.exp
  have hl : CAt k sl (0, 0) :=
    (contDiff_slopeMap (k := k) Real.contDiff_exp).contDiffAt
  have hq := ((Drift.const 0).prodMk (hf.center.mono h).drift).smooth_at hl (by simp)
  have hs := hq.eval hf.center
  simp only [one_mul] at hs
  have ht := hs.mul (Sym.const (a := Real.exp (f p)) Dom.refl)
  refine (ht.drift.add (.const (Real.exp (f p)))).congr ?_
  evt []
  apply Eventually.of_forall
  intro q
  dsimp only [sl]
  rw [slopeMap_apply (fun _ _ => Real.contDiff_exp.contDiffAt), zero_add, Real.exp_zero, sub_mul,
    one_mul, sub_add_cancel, ← Real.exp_add, sub_add_cancel]

/-! ### Running time

Here `R` will be the spatial cost on profiles. Rate drift is small because
of the factor `1 + |t p|` in the denominator; all logarithmic clocks and
the rotation angle then have drift size `R⁻¹`.
-/

section Clock

variable {v : ℋ (P → Rates)} {t : ℋ (P → ℝ)} {d : ℋ ℝ}
  (hg : Calibrated G c (v p))
  (hR : G.Dom (1 : ℋ ℝ) R)
  (hv : G.Drift k v p cap ((R * (1 + |t p|))⁻¹) M)
  (ht : G.Drift k t p cap R⁻¹ M)
  (hd : Ev (d = Real.exp ((v p).κ * t p)))

include hg hR hv ht

lemma drift_tick (b : ℝ) (A : Rates →L[ℝ] ℝ) :
    G.Drift k (fun q => (b + A (v q)) * t q) p cap R⁻¹ M := by
  refine times ((Drift.const b).add (hv.clm A)) ht ?_ ?_ ?_
  · dominance only [hR]
  · dominance! only [hg.limited.clm A]
  · dominance only

lemma drift_angle :
    G.Drift k (fun q => 2 * (v q).ω * t q) p cap R⁻¹ M := by
  simpa only [zero_add] using! drift_tick hg hR hv ht 0 ((2 : ℝ) • ContinuousLinearMap.proj 3)

include hd

/-- Relative drift of weights is small too. -/
lemma drift_weight {f : Rates → ℝ} (hf : Weight f) :
    G.Drift k (fun q => Real.exp ((v q).κ * t q) ^ f (v q))
      p cap (R⁻¹ * d ^ f (v p)) M := by
  obtain ⟨b, A, he⟩ := hf
  have hs : G.Drift k (fun q => (v q).κ * t q * f (v q)) p cap R⁻¹ M := by
    refine (drift_tick hg hR hv ht b A).congr ?_
    evt [hg.good, hv.uc.continuous] with hg hc
    filter_upwards [hc.eventually ((isOpen_good c).mem_nhds hg)] with q hq
    rw [mul_right_comm, he _ (Good.toGood hq).pos.ne']
  simp only [← Real.exp_mul]
  exact (exp_drift hs (by dominance only [hR])).mono
    (Dom.refl.congr_right (hd.mono fun h => by rw [h, ← Real.exp_mul]))

lemma sym_weight {f : Rates → ℝ} (hf : Weight f) :
    G.Sym k (fun q => Real.exp ((v q).κ * t q) ^ f (v q))
      p cap (d ^ f (v p)) M :=
  ((drift_weight hg hR hv ht hd hf).mono (by dominance only [hR])).sym
    (Dom.refl.congr_right (hd.mono fun h => by rw [h]))

lemma sym_lift {f : Rates → ℝ} (hf : Weight f) :
    G.Sym k (fun q => lift (v q) (f (v q)) (t q))
      p cap (d ^ f (v p)) M :=
  ((sym_weight hg hR hv ht hd hf).smul
    (sym_rotate ((drift_angle hg hR hv ht).mono (by dominance only [hR])))).mono (by dominance only)

/-- Drift of comoving position given bounds on change of aligned position. -/
lemma move
    {x : ℋ (P → X 3)} (hy : G.Dom (locate (v p) (t p) (x p)) 1)
    (hx : ∀ i, G.Drift k (fun q => x q i) p cap (d ^ wt (v p) i / R) M) :
    G.Drift k (fun q => locate (v q) (t q) (x q)) p cap R⁻¹ M := by
  apply Drift.pi; intro i
  have he (v : Rates) (t : ℝ) (x : X 3) :
      locate v t x i = Real.exp (v.κ * t) ^ (-wt v i) * (x i - focus i) := by
    unfold locate dil
    rw [Real.inv_rpow (Real.exp_pos _).le, Real.rpow_neg (Real.exp_pos _).le]
    rfl
  simp only [he]
  have hp : Ev (0 < d) := hd.mono fun h => h ▸ Real.exp_pos _
  have hn := hp.mono fun h => Real.rpow_neg h.le (wt (v p) i)
  have hy' : G.Dom (d ^ (-wt (v p) i) * (x p i - focus i)) 1 := by
    refine (hy.mono_left (Ev.all (norm_le_pi_norm _ i))).congr ?_
    evt [hd] with h
    rw [he, h]
  refine times (drift_weight hg hR hv ht hd (Weight.wt i).neg)
    ((hx i).sub (Drift.const _)) ?_ ?_ ?_
  · dominance! only [hR, hn]
  · refine Dom.congr (x := d ^ (-wt (v p) i) * (d ^ wt (v p) i / R)) ?_ (hd.mono fun h => by rw [h])
    dominance! only [hn]
  · dominance! only [hy']

end Clock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio
