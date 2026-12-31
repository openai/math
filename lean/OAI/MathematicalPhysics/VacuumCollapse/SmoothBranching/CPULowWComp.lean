module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUWordJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWordComp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecUniform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary

/-!
# Feasible word computations

Closure properties for the Weyl computations at precision; used in
the low execution of calibration/join tables (Cl3) and related
calculations.

The monomial arguments to single terms and the predicates in cuts may
use parameters standard at the working stage (or may be still more
general, as for using the coefficients), not computed inputs.
Under the depth control in `CompW`, computing products just uses sums
over standard-sized boxes, with integral structure constants. For
scaling we include suitable control on exponentials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section
noncomputable section
open scoped Extensions.Matrix FilterAll Ultra.Grow Ultra.LocalTactic

open Ultra Weyl SmoothBranching.Frame Ultra.Frame Feas
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

variable {P : Plan} {W : Work}
variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]

local notation "T" => Fin 2

/-! ## Arithmetic with words -/

namespace CPU.Low.CompW

variable {X Y : Var (WOp m n)}

lemma add (hx : CompW P W X) (hy : CompW P W Y) : CompW P W (X + Y) :=
  ⟨fun a => std_depth_add (hx.depth a) (hy.depth a), fun z _ =>
    (hx.coeff z).add (hy.coeff z)⟩

lemma sub (hx : CompW P W X) (hy : CompW P W Y) : CompW P W (X - Y) :=
  ⟨fun a => std_depth_sub (hx.depth a) (hy.depth a), fun z _ =>
    (hx.coeff z).sub (hy.coeff z)⟩

lemma neg (hx : CompW P W X) : CompW P W (-X) := by
  simpa only [zero_sub] using sub zero hx

lemma smul {c : Var ℝ} (hx : CompW P W X) (hc : Comp P W c) : CompW P W (c • X) :=
  ⟨fun a => std_depth_smul (hx.depth a) c, fun z _ => hc.smul (hx.coeff z)⟩

lemma C {A : Var (Matrix m n ℝ)} (h : Comp P W A) :
    CompW P W (WOp.C A) :=
  single (.const 0) h

lemma one [DecidableEq n] : CompW P W (1 : Var (WOp n n)) :=
  C .mat_one

lemma letter [DecidableEq n] {z : Hy Mono} (hz : Std P.k z) : CompW P W (WOp.letter n z) :=
  single hz .mat_one

private lemma structure_constants {r s z : Hy Mono}
    (hr : Std P.stage r) (hs : Std P.stage s) (hz : Std P.stage z) :
    Comp P W (r.prod s z) := by
  have hc := (hr.map₂ hs Prod.mk).map₂ hz
    (fun rs z => (Mono.prod_integer rs.1 rs.2 z).choose)
  exact (Comp.int_std hc).congr
    (.of_all (Mono.prod_integer ..).choose_spec.symm)

/-- Coefficient of a product. Only the stage needs to bound the depth. -/
lemma mul_coeff {Y : Var (WOp n l)}
    {d e : Hy ℕ} (hd : Std P.stage d) (he : Std P.stage e)
    (bd : Here W (X.depth ≤ d)) (be : Here W (Y.depth ≤ e))
    (hx : ∀ z : Hy Mono, Std P.stage z → Comp P W (X.coeff z))
    (hy : ∀ z : Hy Mono, Std P.stage z → Comp P W (Y.coeff z))
    (z : Hy Mono) (hz : Std P.stage z) :
    Comp P W ((X * Y).coeff z) := by
  have h : Comp P W (∑ r ∈ Mono.box d, ∑ s ∈ Mono.box e,
      r.prod s z • (X.coeff r * Y.coeff s)) := by
    apply Comp.sum_fixed_type _ (hd.map (fun i => (Mono.box i).card)) _
    intro r hr
    apply Comp.sum_fixed_type _ (he.map (fun i => (Mono.box i).card)) _
    intro s hs
    have hr' := hd.of_mono_depth (hr.mono fun h => Mono.mem_box.mp h)
    have hs' := he.of_mono_depth (hs.mono fun h => Mono.mem_box.mp h)
    exact (structure_constants hr' hs' hz).smul ((hx r hr').mat_mul (hy s hs'))
  exact h.congr (here_all (WOp.coeff_mul_box ¿bd ¿be z).symm)

lemma mul {Y : Var (WOp n l)}
    (hx : CompW P W X) (hy : CompW P W Y) : CompW P W (X * Y) := by
  refine ⟨fun a => std_word_mul (hx.depth a) (hy.depth a), fun z hz => ?_⟩
  obtain ⟨d, hd, bd⟩ := hx.box
  obtain ⟨e, he, be⟩ := hy.box
  exact mul_coeff (hd.mono P.early.le) (he.mono P.early.le) bd be
    (fun r _ => hx.coeff r) (fun s _ => hy.coeff s) z (hz.mono P.early.le)

/-! ## Sums

As for `Feas.Comp`, we can sum over sets with stage-standard size, or
over (computable) intervals in the naturals or integers.
-/

variable {I : Type}

lemma sum (s : Finset I) (f : Var (I → WOp m n))
    (h : ∀ i ∈ s, CompW P W (f i)) : CompW P W (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma sum_univ [Fintype I] (f : Var (I → WOp m n))
    (h : ∀ i, CompW P W (f i)) : CompW P W (∑ i, f i) :=
  sum _ _ (fun i _ => h i)

lemma sum_fixed_type (s : Hy (Finset I)) (hs : Std P.stage s.card)
    (f : Var (I → WOp m n))
    (h : ∀ i : Hy I, Ev (i ∈ s) → CompW P W (f i)) :
    CompW P W (∑ i ∈ s, f i) := by
  refine ⟨fun a => std_depth_sum (fun i hi => (h i hi).depth a), fun z _ => ?_⟩
  simp only [WOp.coeff_sum]
  exact Comp.sum_fixed_type s hs _ (fun i hi => (h i hi).coeff z)

lemma sum_range_std {n : Hy ℕ} (hn : Std P.stage n)
    {f : Var (ℕ → WOp m l)}
    (h : ∀ i : Hy ℕ, Ev (i < n) → CompW P W (f i)) :
    CompW P W (∑ i ∈ Finset.range n, f i) :=
  sum_fixed_type _ (by simpa only [Finset.card_range]) f
    (fun i hi => h i (hi.mono fun g => Finset.mem_range.mp g))

lemma mean_range (P : Plan) {n : Var ℕ} (hn : Safe P W n) (f : Var (ℕ → WOp m l))
    (h : ∀ ⦃U : Work⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (i < n) →
      CompW P U (f i)) :
    CompW P W ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f i) := by
  constructor
  · intro pt a
    apply std_depth_smul
    apply std_depth_sum
    intro i hi
    have il : Ev (i < n) := hi.mono fun g => Finset.mem_range.mp g
    have ib : Ev (i < P.cap) :=
      filter_all _ => ¡il |>.trans ¡(hn.run.bound.ev a)
    obtain ⟨U, e, a', r, hi'⟩ := a.give (M := P) (i := i) (p := i < n) ib il
    exact (h e i r hi').depth a'
  · intro z _
    simp only [WOp.coeff_smul, WOp.coeff_sum]
    exact Comp.mean_range P hn _ (fun _ e i r hi => (h e i r hi).coeff z)

lemma sum_range {n : Var ℕ} (hn : Comp P W (n : Var ℝ)) (f : Var (ℕ → WOp m l))
    (h : ∀ ⦃U : Work⦄, U ⊒[P] W → ∀ i : Var ℕ, Runs P U i → Here U (i < n) →
      CompW P U (f i)) :
    CompW P W (∑ i ∈ Finset.range n, f i) := by
  apply ((mean_range P hn.safe f h).smul hn).congr
  exact here_all by
    dsimp only
    rcases n.eq_zero_or_pos with e | e
    · simp [e]
    · rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

lemma sum_range' {n : Var ℕ} (hn : Comp P W (n : Var ℝ)) (f : Var (ℕ → WOp m l))
    (h : ∀ ⦃U : Work⦄, U ⊒[P] W → ∀ i : Var ℕ, Comp P U (i : Var ℝ) → Here U (i < n) →
      CompW P U (f i)) :
    CompW P W (∑ i ∈ Finset.range n, f i) :=
  sum_range hn f (fun _ e i r hi =>
    h e i ((hn.mono e).smaller_nat r (here_all (¿hi).le)) hi)

-- As in `Exec.Uniform`:

private theorem sum_int_range {G : Type} [AddCommMonoid G] (a b : ℤ) (f : ℤ → G) :
    ∑ i ∈ Finset.range (b + 1 - a).toNat, f (a + i) = ∑ j ∈ Finset.Icc a b, f j := by
  refine Finset.sum_bij (fun i _ => a + i) ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  · intros; omega
  · simp only [Finset.mem_range, Finset.mem_Icc]
    exact fun j l => ⟨(j - a).toNat, by omega, by omega⟩

/-- Sum over an integer interval. Only offsets need be known. -/
theorem sum_int_Icc_rel {a b : Var ℤ} {origin : Var ℝ}
    (ha : Comp P W ((a : ℝ) - origin)) (hb : Comp P W ((b : ℝ) - origin))
    (f : Var (ℤ → WOp m n))
    (h : ∀ ⦃U : Work⦄, U ⊒[P] W → ∀ i : Var ℤ, Comp P U ((i : ℝ) - origin) →
      Here U (i ∈ Finset.Icc a b) → CompW P U (f i)) :
    CompW P W (∑ i ∈ Finset.Icc a b, f i) := by
  have d : Comp P W (↑(b + 1 - a) : Var ℝ) :=
    ((hb.add .one).sub ha).congr (here_all by dsimp only; push_cast; ring)
  refine (sum_range' d.toNat (fun i => f (a + i)) ?_).congr (here_all sum_int_range ..)
  intro U e i hi l
  exact h e _ (((ha.mono e).add hi).congr (here_all by dsimp only; push_cast; ring))
    (here_all Finset.mem_Icc.mpr (by have := (¿l); dsimp only at *; omega))

end CPU.Low.CompW

/-! ## Colors -/

namespace Feas.Comp
open Weyl.Hue

private lemma mat_two {a b c d : Var ℝ}
    (ha : Comp P W a) (hb : Comp P W b)
    (hc : Comp P W c) (hd : Comp P W d) :
    Comp P W (fun [i : UIdx] [Query i] => !![a, b; c, d]) := by
  apply matrix_fixed
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

lemma rotateJ : Comp P W Rotate.J :=
  mat_two zero one.neg one zero

private lemma four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma color_fixed (i : Fin 4) : Comp P W (color i) := by
  rcases four i with rfl | rfl | rfl | rfl
  · exact mat_one
  · exact rotateJ
  · exact mat_two one zero zero one.neg
  · exact mat_two zero one one zero

lemma color (i : Hy (Fin 4)) : Comp P W (color i) := by
  obtain ⟨j, e⟩ := exists_constant i
  exact (color_fixed j).congr (here_all by dsimp only; rw [¡e])

variable {A : Var (Mat 2 2)}

private lemma tint_fixed (h : Comp P W A) (i : Fin 4) :
    Comp P W (tint i A) := by
  rcases four i with rfl | rfl | rfl | rfl
  · simp only [tint_zero]
    exact one.div_two.mul ((h.entry _ _).add (h.entry _ _))
  · simp only [tint_one]
    exact one.div_two.mul ((h.entry _ _).sub (h.entry _ _))
  · simp only [tint_two]
    exact one.div_two.mul ((h.entry _ _).sub (h.entry _ _))
  · simp only [tint_three]
    exact one.div_two.mul ((h.entry _ _).add (h.entry _ _))

lemma tint (h : Comp P W A) (i : Hy (Fin 4)) : Comp P W (tint i A) := by
  obtain ⟨j, e⟩ := exists_constant i
  exact (tint_fixed h j).congr (here_all by dsimp only; rw [¡e])

lemma gleam (h : Comp P W A) (k : Hy ℕ) (z : Hy Mono) :
    Comp P W (gleam k z A) := by
  have h0 := (h.tint 0).smul (color 0)
  by_cases g : Ev (z = 0 ∨ z.Drift k)
  · rcases ev_or.mp g with e | d
    · have h1 := (h.tint 1).smul (color 1)
      exact (h0.add h1).congr (here_all by dsimp only; rw [¡e, gleam_zero])
    · exact h0.congr (here_all (gleam_drift A ¡d).symm)
  · exact zero.congr (here_all (gleam_other A ¡(ev_not.mpr g)).symm)

end Feas.Comp

namespace CPU.Low.CompW

lemma glint {X : Var (WOp T T)} (hx : CompW P W X) (k : Hy ℕ) :
    CompW P W (WOp.glint k X) :=
  ⟨fun a => (hx.depth a).of_le (.of_forall (WOp.depth_glint ..)),
   fun z _ => ((hx.coeff z).gleam k z).congr (here_all (WOp.coeff_glint ..).symm)⟩

end CPU.Low.CompW

/-! ## Rates and gain -/

variable {r : Var Rates} {v : Var (V 3)}

namespace Feas.Comp

lemma κ (hr : Comp P W r) : Comp P W r.κ :=
  hr.fst

lemma b_rate (hr : Comp P W r) : Comp P W r.b :=
  hr.snd.fst

lemma ω (hr : Comp P W r) : Comp P W r.ω :=
  hr.snd.snd

lemma speed (hr : Comp P W r) : Comp P W r.speed := by
  apply pi_fixed
  intro i
  exact Fin.cases hr.κ (fun j => hr.b_rate.app j) i

lemma drift_rate (hr : Comp P W r) : Comp P W r.drift :=
  one.sub (((hr.b_rate.app 0).add (hr.b_rate.app 1)).div_two)

lemma U_rate (hr : Comp P W r) : Comp P W r.U :=
  (hr.drift_rate.smul mat_one).add ((ofNat.mul hr.ω).smul rotateJ)

lemma alpha_rate (hr : Comp P W r)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] r.κ) :
    Comp P W r.α :=
  pi_fixed (fun i => (hr.b_rate.app i).div hr.κ sep)

lemma weight_rate (hr : Comp P W r)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] r.κ) :
    Comp P W r.weight := by
  apply pi_fixed
  intro i
  exact Fin.cases one (fun j => (hr.alpha_rate sep).app j) i

lemma mean_rate (hr : Comp P W r)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] r.κ) :
    Comp P W r.mean :=
  (((hr.alpha_rate sep).app 0).add ((hr.alpha_rate sep).app 1)).div_two

lemma s_rate (hr : Comp P W r)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] r.κ) :
    Comp P W r.s :=
  (hr.κ.inv sep).add one.div_two

lemma m_rate (hr : Comp P W r)
    (sep : ∀ [Point], Active W → 1 ≲[P.poly] r.κ) :
    Comp P W r.m :=
  ((hr.s_rate sep).sub one.div_two).sub (hr.mean_rate sep)

lemma gain (hv : Comp P W v) {z : Hy Mono} (hz : Std P.stage z) :
    Comp P W (z.gain v) := by
  unfold Mono.gain
  apply sum_univ
  intro i
  exact ((nat_std (hz.map (fun z => z.p i))).sub
    (int_std (hz.map (fun z => z.d i)))).mul (hv.app i)

end Feas.Comp

namespace CPU.Low.CompW

lemma grading {X : Var (WOp m n)} (hx : CompW P W X) (hv : Comp P W v) :
    CompW P W (WOp.grading v X) := by
  refine ⟨fun a => (hx.depth a).of_le (.of_forall (WOp.depth_grading ..)),
    fun z hz => ?_⟩
  simp only [WOp.coeff_grading]
  exact (hv.gain (hz.mono P.early.le)).smul (hx.coeff z)

end CPU.Low.CompW

/-! ## Scaling -/

variable {t : Var ℝ}

namespace Feas.Comp

lemma rotateR (ht : Comp P W t) : Comp P W (Rotate.R t) :=
  (ht.cos.smul mat_one).add (ht.sin.smul rotateJ)

lemma rot (hr : Comp P W r) (ht : Comp P W t) : Comp P W (r.rot t) :=
  ((ofNat.mul hr.ω).mul ht).rotateR

end Feas.Comp

namespace CPU.Low

lemma bound_gain_factor {k : ℕ} {u : Budget} (hu : u.StdPowers k)
    {a : Hy (V 3)} (ha : Real.exp ‖a‖ ≲[u] 1)
    {z : Hy Mono} (hz : Std k z) :
    Real.exp (-(z.gain a)) ≲[u] 1 := by
  have h : Ev (Real.exp (-(z.gain a)) ≤ Real.exp ‖a‖ ^ z.depth) :=
    .of_forall (by
      intro
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      exact (neg_le_abs _).trans (z.abs_gain_le _))
  refine (u.of_bound (.of_le (.of_forall (Real.exp_pos _).le) h)).trans ?_
  simpa only [one_pow] using ha.pow_of_closed (hu (hz.map Mono.depth))

namespace CompW

variable {X : Var (WOp m n)}

lemma scale_of (hx : CompW P W X) (hv : Comp P W v)
    (hb : ∀ z : Hy Mono, Std P.k z → ∀ [Point], Active W →
      Real.exp (-(z.gain v)) ≲[P.poly] 1) :
    CompW P W (X.scale v) := by
  constructor
  · intro pt a
    simp only [WOp.depth_scale]
    exact hx.depth a
  · intro z hz
    simp only [WOp.coeff_scale]
    exact ((hv.gain (hz.mono P.early.le)).neg.exp (hb z hz)).smul (hx.coeff z)

lemma scale (hx : CompW P W X) (hv : Comp P W v)
    (hb : ∀ [Point], Active W → Real.exp ‖v‖ ≲[P.poly] 1) :
    CompW P W (X.scale v) :=
  hx.scale_of hv (fun _ hz _ a => bound_gain_factor P.powers (hb a) hz)

lemma moveIn {X : Var (WOp m T)}
    (hx : CompW P W X) (hr : Comp P W r) (ht : Comp P W t)
    (hb : ∀ [Point], Active W → Real.exp ‖t • r.speed‖ ≲[P.poly] 1) :
    CompW P W (r.moveIn t X) :=
  (hx.scale (ht.smul hr.speed) hb).mul (C (hr.rot ht.neg))

lemma moveOut {X : Var (WOp T m)}
    (hx : CompW P W X) (hr : Comp P W r) (ht : Comp P W t)
    (hb : ∀ [Point], Active W → Real.exp ‖t • r.speed‖ ≲[P.poly] 1) :
    CompW P W (r.moveOut t X) :=
  (C (hr.rot ht)).mul (hx.scale (ht.smul hr.speed) hb)

lemma move {X : Var (WOp T T)}
    (hx : CompW P W X) (hr : Comp P W r) (ht : Comp P W t)
    (hb : ∀ [Point], Active W → Real.exp ‖t • r.speed‖ ≲[P.poly] 1) :
    CompW P W (r.move t X) :=
  (hx.moveOut hr ht hb).mul (C (hr.rot ht.neg))

end CompW
end CPU.Low

/-- The word computation predicate can be used in induction up through
the precision stage. -/
@[local_rule]
lemma CPU.Low.loc_compW (P : Plan) :
    Local₂ P.k (CPU.Low.CompW (m := m) (n := n) P) := by
  show_local

lemma CPU.Low.CompW.closed {X : Var (WOp m n)}
    (d : ∀ [Point], Active W → Std P.k X.depth)
    (h : ∀ k : Hy ℕ, Std P.k k →
      ∃ Y : Var (WOp m n), CompW P W Y ∧
        ∀ [Point], Active W → ‖X - Y‖ ≲ P.step k) :
    CompW P W X := by
  refine ⟨d, fun z _ => Comp.closed fun k hk => ?_⟩
  obtain ⟨Y, hy, e⟩ := h k hk
  refine ⟨_, hy.coeff z, fun a => ?_⟩
  have g : Ev (‖X.coeff z - Y.coeff z‖ ≤ ‖X - Y‖) :=
    .of_forall ((X - Y).norm_coeff_le z)
  ugrow [g, e a]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
