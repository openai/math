module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageDensity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.RecordExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Recording
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Computational realization of the elementary dictionaries

This file supplies the execution modules for both settings and tape.
Shared core: evaluating trigonometric polynomials and cutoffs. We also
evaluate band-limited tape by Fourier inversion, and a correction term
involving the two-jet of the world switch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix FilterAll Ultra.Grow
open Feas Ultra Approx
open scoped Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {P : Plan} {W : Work}

/-! ## Trig evaluation -/

section
variable {n : ℕ}

structure Note (n : ℕ) where
  w : V n
  a : ℚ
  b : ℚ

def sound (m : Note n) (x : V n) :=
  m.a * Real.cos (m.w ⬝ᵥ x) + m.b * Real.sin (m.w ⬝ᵥ x)

def Plays (G : AddSubgroup (V n)) (f : V n → ℝ) (k : ℕ) (c : ℕ → Note n) : Prop :=
  (∀ i, (c i).w ∈ G) ∧ ∀ x, ∑ i ∈ Finset.range k, sound (c i) x = f x

lemma plays {G : AddSubgroup (V n)} {f} (hf : Trig G f) : ∃ k c, Plays G f k c := by
  induction hf with
  | cos q w hw => exact ⟨1, fun _ => ⟨w,q,0⟩, fun _ => hw, by simp [sound]⟩
  | sin q w hw => exact ⟨1, fun _ => ⟨w,0,q⟩, fun _ => hw, by simp [sound]⟩
  | add _ _ a b =>
    obtain ⟨k,c,hc,ec⟩ := a
    obtain ⟨l,d,hd,ed⟩ := b
    refine ⟨k+l, fun i => if i < k then c i else d (i-k), ?_, ?_⟩
    · intro i; dsimp only; split <;> [exact hc i; exact hd _]
    · intro x
      rw [Finset.sum_range_add, Pi.add_apply, ← ec, ← ed]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by dsimp only; rw [ite_eq_left (Finset.mem_range.mp hi)]
      · simp

lemma pick {α : Type} (k : ℕ) {p : Hy (α → Prop)}
    (he : Ev (∃ a, p a)) (hs : Std k p) : ∃ a : Hy α, Std k a ∧ Ev (p a) :=
  hs.ev_exists.mp he

lemma pick2 {α β : Type} (k : ℕ) {p : Hy (α → β → Prop)}
    (he : Ev (∃ a b, p a b)) (hs : Std k p) :
    ∃ (a : Hy α) (b : Hy β),
      Std k a ∧ Std k b ∧ Ev (p a b) := by
  obtain ⟨a,ha,h⟩ := pick k he (hs.map fun p a => ∃ b, p a b)
  obtain ⟨b,h⟩ := pick k h (hs.app ha)
  exact ⟨a,b,ha,h⟩

lemma pick3 {α β γ : Type} (k : ℕ) {p : Hy (α → β → γ → Prop)}
    (he : Ev (∃ a b c, p a b c)) (hs : Std k p) :
    ∃ (a : Hy α) (b : Hy β) (c : Hy γ),
      Std k a ∧ Std k b ∧ Std k c ∧ Ev (p a b c) := by
  obtain ⟨a,ha,h⟩ := pick k he (hs.map fun p a => ∃ b c, p a b c)
  obtain ⟨b,c,h⟩ := pick2 k h (hs.app ha)
  exact ⟨a,b,c,ha,h⟩

lemma pick4 {α β γ δ : Type} (k : ℕ) {p : Hy (α → β → γ → δ → Prop)}
    (he : Ev (∃ a b c d, p a b c d)) (hs : Std k p) :
    ∃ (a : Hy α) (b : Hy β) (c : Hy γ) (d : Hy δ),
      Std k a ∧ Std k b ∧ Std k c ∧ Std k d ∧ Ev (p a b c d) := by
  obtain ⟨a,ha,h⟩ := pick k he (hs.map fun p a => ∃ b c d, p a b c d)
  obtain ⟨b,c,d,h⟩ := pick3 k h (hs.app ha)
  exact ⟨a,b,c,d,ha,h⟩

def Keys (G : Hy (AddSubgroup (V n))) (P : Plan) (W : Work) : Prop :=
  ∀ w : Hy (V n), Std P.stage w → Ev (w ∈ G) → Comp P W w

lemma trigEval {G : Hy (AddSubgroup (V n))} (hG : Std P.stage G) (hk : Keys G P W)
    {f : Hy (V n → ℝ)} (hs : Std P.stage f) (hf : Ev (Trig G f))
    {x : Var (V n)} (hx : Comp P W x) : Comp P W (f x) := by
  have : Ev (∃ k c, Plays G f k c) := filter_all _ => plays ¡hf
  obtain ⟨k,c,sk,sc,h⟩ := pick2 P.stage this (hG.map₂ hs Plays)
  refine (Comp.sum_range_std (P := P) (f := fun i => sound (c i) x) sk ?_).congr
    (here_all (¡h).2 x)
  intro i hi
  have sm := sc.app (sk.of_le (filter_all _ => (¡hi).le))
  have hw := hk _ (sm.map Note.w) (filter_all _ => (¡h).1 i)
  have hd : Comp P W ((c i).w ⬝ᵥ x) :=
    .sum_univ (fun j => (c i).w j * x j) (fun j => (hw.app j).mul (hx.app j))
  exact .add (.mul (.rat_std (sm.map Note.a)) hd.cos)
    (.mul (.rat_std (sm.map Note.b)) hd.sin)

lemma ratKeys : Keys (ratFreq n) P W := by
  intro w hw h
  apply Comp.pi_fixed
  intro i
  have : Ev (∃ q : ℚ, w i = q) := filter_all _ => (¡h) i
  obtain ⟨q,hq,e⟩ := pick P.stage this (hw.map fun w (q : ℚ) => w i = q)
  exact .congr (.rat_std hq) (here_all (¡e).symm)

lemma moderate [Point] (P : Plan) {x : Hy ℝ} (hx : Std P.stage x) :
    x ≲[P.poly] 1 :=
  hx.level_bound.mono P.stage_le_poly

lemma sep [Point] (P : Plan) {x : Hy ℝ} (hx : Std P.stage x) (hn : Ev (x ≠ 0)) :
    1 ≲[P.poly] x := by
  ugrow [moderate P (hx.map (·⁻¹)), hn]

lemma div_std {y : Hy ℝ} {x : Var ℝ} (hx : Comp P W x)
    (hy : Comp P W y) (sy : Std P.stage y) : Comp P W (x / y) := by
  by_cases h : Ev (y = 0)
  · exact .congr .zero (here_all by simp [¡h])
  exact hx.div hy (fun _ => sep P sy (ev_not.mpr h))

lemma periodKeys {p : Hy (V n)} (sp : Std P.stage p) (hp : Comp P W p) :
    Keys (freq p) P W := by
  intro w sw h
  apply Comp.pi_fixed
  intro i
  have : Ev (∃ q : ℤ, w i = q * (2 * Real.pi / p i)) := filter_all _ => (¡h) i
  obtain ⟨q,hq,e⟩ := pick P.stage this (by ustd [sw,sp])
  exact .congr (.mul (.int_std hq)
    (div_std (.mul (.ofNat (n := 2)) .real_pi) (hp.app i) (sp.map (· i)))) (here_all (¡e).symm)
end

/-! ## Tape -/

namespace Page

open Weyl
open scoped Weyl.Fast

attribute [local instance] makeAlphabet

variable {x : Var (V 3)}

lemma put (hx : Comp P W x) {z : Var ℝ} (hz : Comp P W z) :
    Comp P W (putV x z) := by
  apply Comp.pi_fixed
  intro i
  obtain rfl | hi := eq_or_ne i 0
  · exact hz.congr (here_all by simp)
  · exact (hx.app i).congr (here_all by simp [hi])

lemma snippet {f : Hy (V 3 → ℝ)} (sf : Std P.stage f)
    (hf : Ev (Snippet f)) (hx : Comp P W x) : Comp P W (f x) := by
  unfold Snippet at hf
  obtain ⟨n,t,v,sn,st,sv,h⟩ := pick3 P.stage hf (by ustd [sf])
  have hc : Comp P W (cap n x) :=
    .product _ (fun i => Real.smoothTransition (n - x i ^ 2)) (fun i _ =>
      Comp.smoothTransition (.sub (.nat_std sn) ((hx.app i).pow 2)))
  exact ((hc.mul (trigEval (.const _) ratKeys st h.left hx).smoothTransition).mul
    (trigEval (.const _) ratKeys sv h.right.left hx)).congr
    (here_all congrFun (¡h).2.2.symm x)

lemma clue {f : Hy (V 3 → ℂ)} (sf : Std P.stage f)
    (hf : Ev (Clue f)) (hx : Comp P W x) : Comp P W (f x) := by
  unfold Clue at hf
  obtain ⟨u,su,h⟩ := pick P.stage hf (by ustd [sf])
  have hu {x : Var (V 3)} (hx : Comp P W x) : Comp P W (u x) :=
    .complex (snippet (su.map fun u x => (u x).re) h.left hx)
      (snippet (su.map fun u x => (u x).im) h.right.left hx)
  refine Comp.congr (x := fold u x) ?_ (here_all congrFun (¡h).2.2.symm x)
  unfold fold reflect
  exact .div_complex ((hu hx).add (hu (put hx (hx.app 0).neg)).conj)
    .ofNat_complex fun _ => sep P (.const _) (filter_all _ => by norm_num)

variable {p : Hy Page}

lemma tape (hp : Ev (Simple p)) (sp : Std P.stage p) (hx : Comp P W x) :
    Comp P W (vertHat p x) :=
  .pi_fixed fun i => clue (sp.map fun p x => vertHat p x i)
    (filter_all _ => (¡hp).2 i) hx

lemma trunc (hp : Ev (Simple p)) (sp : Std P.stage p) :
    ∃ n : Hy ℕ, Std P.stage n ∧
      Ev (∀ x, vertHat p x ≠ 0 → |x 0| ≤ n) := by
  have : Ev (∃ n : ℕ, ∀ x, vertHat p x ≠ 0 → |x 0| ≤ n) := filter_all _ => by
    have hc := (¡hp).1
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (continuous_apply 0).continuousOn
    exact ⟨⌈C⌉₊, fun x hx => (hC x (subset_closure hx)).trans (Nat.le_ceil C)⟩
  exact pick P.stage this (by ustd [sp])

lemma dv (hp : Ev (Simple p)) (sp : Std P.stage p)
    {N : Hy ℕ} (hN : Std P.stage N) (hx : Comp P W x) :
    Comp P W (vertHat (Dv N p) x) := by
  obtain ⟨n,sn,hn⟩ := trunc hp sp
  let r : Var ℝ := min n (max (-n) (x 0))
  have hr : Comp P W r :=
    .min (.nat_std sn) (.max (.neg (.nat_std sn)) (hx.app 0))
  have hm : Comp P W ((Complex.I * (r:ℂ))^N) := by
    refine .pow_stage (.mul_complex .I hr.ofReal) hN fun _ => ?_
    refine Budget.Bound.trans ?_ (moderate P (sn.map₂ hN fun n N => (n:ℝ)^N))
    refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    intro _
    simp only [norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨le_min (neg_le_self (by positivity)) (le_max_left ..), min_le_left ..⟩) _
  refine .congr (x := (Complex.I * (r:ℂ))^N • vertHat p x)
    (.pi_fixed fun i => hm.mul_complex ((tape hp sp hx).app i)) ?_
  exact here_all by
    dsimp only [r]
    rw [vertHat_Dv_apply]
    by_cases h : vertHat p x = 0
    · simp [h]
    obtain ⟨hl,hu⟩ := abs_le.mp ((¡hn) x h)
    rw [max_eq_right hl, min_eq_right hu]

open MeasureTheory
open scoped NNReal

def turn (p : Page) (x : V 3) (i : Fin 2) (t : ℝ) : ℂ :=
  Complex.exp (↑(x 0 * t) * Complex.I) * vertHat p (putV x t) i

def fee (p : Page) (j : ℕ) := SchwartzMap.seminorm ℝ 0 j (vertHat p)
def lipCost (p : Page) (x : V 3) : ℝ≥0 :=
  ⟨|x 0| * fee p 0 + fee p 1, add_nonneg
    (mul_nonneg (abs_nonneg _) (apply_nonneg ..)) (apply_nonneg ..)⟩

lemma lipTurn (p x i) : LipschitzWith (lipCost p x) (turn p x i) := by
  have d (t) : ∃ z, HasDerivAt (turn p x i) z t ∧ ‖z‖ ≤ lipCost p x := by
    have d₂ := hasDerivAt_pi.mp
      (((vertHat p).differentiable _).hasFDerivAt.comp_hasDerivAt t (putV_hasDerivAt x t)) i
    have d₁ := ((((hasDerivAt_id' t).const_mul (x 0)).ofReal_comp).mul_const Complex.I).cexp
    refine ⟨_, d₁.mul d₂, (norm_add_le ..).trans ?_⟩
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
    unfold lipCost fee
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) ?_
    · refine (norm_le_pi_norm ..).trans ?_
      simpa using (vertHat p).le_seminorm ℝ 0 0 (putV x t)
    · refine (norm_le_pi_norm ..).trans ((ContinuousLinearMap.le_opNorm ..).trans ?_)
      simpa [Pi.norm_single, norm_iteratedFDeriv_one] using (vertHat p).le_seminorm ℝ 0 1 (putV x t)
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (d t).choose_spec.1.differentiableAt)
  intro t
  rw [(d t).choose_spec.1.deriv]
  exact (d t).choose_spec.2

lemma read (hp : Ev (Simple p)) (sp : Std P.stage p) (hx : Comp P W x) :
    Comp P W (p x) := by
  obtain ⟨n,sn,hn⟩ := trunc hp sp
  apply Comp.pi_fixed
  intro i
  have h : Comp P W (∫ t, turn p x i t) := by
    have cn := Comp.nat_std (P := P) (W := W) sn
    refine (cn.neg.integral_Icc cn (here_all neg_le_self (by positivity))
      (turn p x i) (here_all (lipTurn p x i).continuous.integrableOn_Icc) ?_ ?_).congr ?_
    · intro _ a
      refine .lipschitz (L := lipCost p x) (.of_forall ?_) ?_
      · intro _; exact (lipTurn p x i).lipschitzOnWith
      change |x 0| * fee p 0 + fee p 1 ≲[P.poly] 1
      ugrow [(hx.app 0).bound a, moderate P (sp.map (fee · 0)), moderate P (sp.map (fee · 1))]
    · intro U r t ct _
      exact .mul_complex (((hx.mono r).app 0).mul ct).exp_I
        ((tape hp sp (put (hx.mono r) ct)).app i)
    · exact here_all setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        have e : vertHat p (putV x t) = 0 := of_not_not fun h =>
          ht (abs_le.mp (by simpa using (¡hn) _ h))
        simp [turn,e]
  have c : Comp P W (1 / (2 * Real.pi)) :=
    div_std .one (.mul .ofNat .real_pi) (.const _)
  refine (c.mul h.re).congr (here_all ?_)
  dsimp only
  conv_rhs => rw [←vertSyn_vertHat p, vertSyn_apply]
  simp [turn]

public theorem supplyCopy : Copy where
  approx := simple_approx
  zero := simple_zero
  evalHat hp sp := tape hp sp
  evalHatDV hp sp _ hN := dv hp sp hN
  eval hp sp := read hp sp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Page.supplyCopy

end Page

/-! ## Jet for switching -/

namespace Ha.Recording
open World

variable {t : Var ℝ} {x : Var (V 3)} {z : Var (V 4)}

lemma splitTime (ht : Comp P W t) (hx : Comp P W x) : Comp P W (tx t x) :=
  .pi_fixed (by
    intro i
    cases i using Fin.cases with
    | zero => exact ht
    | succ i => exact (hx.app i).congr (here_all by simp))

lemma spatial (hz : Comp P W z) : Comp P W (sp z) :=
  .pi_fixed fun i => hz.app i.succ

lemma radius (hx : Comp P W x) : Comp P W (rad x) :=
  .sqrt (.sum_univ (fun i => x i * x i) fun i => (hx.app i).mul (hx.app i))

lemma switchEval (hz : Comp P W z) (h : Here W (1 / 32 ≤ rad (sp z))) :
    Comp P W (switch z) := by
  refine splitTime (?_ : Comp P W (radClock (sp z) - z 0)) (spatial hz)
  refine .sub (.congr (x := 100 * Real.log (8 * rad (sp z)))
    (.mul .ofNat (.log (.mul .ofNat (radius (spatial hz))) ?_))
    (here_all (radClock_eq_log ¿h).symm)) (hz.app 0)
  intro _ a
  ugrow [h.ev a]

lemma halo {x : Hy (V 3)} {y : Hy (V 4)}
    (hx : Ev (0.05 ≤ rad x ∧ rad x ≤ 1)) (hy : ‖y‖ ≺ 1) :
    Ev (tx 0 x + y ∈ Metric.closedBall (0 : V 4) 2 ∧
      1 / 32 ≤ rad (sp (tx 0 x + y))) := by
  have hs : Ev (‖y‖ < 0.005) := by ugrow [hy]
  exact filter_all _ => by
    have hr := (¡hx)
    have hs := (¡hs)
    constructor
    · have h : ‖tx 0 x‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonempty]
        intro i
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          rw [tx_succ]
          exact (norm_le_pi_norm x i).trans ((norm_le_rad x).trans hr.2)
      exact mem_closedBall_zero_iff.mpr ((norm_add_le ..).trans (by linarith))
    · change _ ≤ rad (sp (tx 0 x) + sp y)
      rw [sp_tx]
      have hm : ‖sp y‖ ≤ ‖y‖ := (pi_norm_le_iff_of_nonempty _).mpr
        fun i => norm_le_pi_norm y i.succ
      have hl : rad (sp y) ≤ 2 * 0.005 :=
        (rad_le _).trans (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) (hm.trans hs.le)
          (norm_nonneg _) (by norm_num))
      have h := rad_sub_le (x + sp y) (sp y)
      rw [add_sub_cancel_right] at h
      linarith

lemma evalJet (hz : Comp P W z) (h : Here W (0.05 ≤ rad (sp z) ∧ rad (sp z) ≤ 1)) :
    Comp P W (WJ.j2 switch z) := by
  let u : Var (V 4) := tx 0 (sp z)
  have d (l : List (Fin 4)) : Comp P W (pds l switch u) := by
    refine .pds switch (.const l) (fun a y hy => ?_) (fun y cy hy => ?_)
    · exact JetAt.of_compact (isCompact_closedBall ..)
        (fun _ _ => (contDiff_switch.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
        (halo (h.ev a) hy.strict).left
    · exact switchEval ((splitTime .zero (spatial hz)).add cy)
        (.of fun a => (halo (h.ev a) (hy a).strict).right)
  refine .prod (.prod (switchEval hz (here_all (le_trans (by norm_num) (¿h).1))) ?_) ?_
  · apply Comp.pi_fixed
    intro i
    refine (d [i]).congr (here_all ?_)
    change pd i switch u = pd i switch z
    unfold pd
    rw [fderiv_switch_eq (show sp u = sp z from sp_tx ..)]
  · refine .congr (x := WJ.hess switch u)
      (.pi_fixed fun i => .pi_fixed fun j => d [i,j])
      (here_all switch_hess (sp_tx ..))

public theorem supplySwitchPlay : SwitchPlay where
  eval := evalJet

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.Recording.supplySwitchPlay

open Matrix in
lemma liftEval {s : Var S} (hz : Comp P W (WJ.j2 switch z)) (hs : Comp P W s) :
    Comp P W (liftSettings z s) := by
  let J : Var (Matrix (Fin 4) (Fin 4) ℝ) := jacmat switch z
  have c : Comp P W J := .matrix_fixed fun i j =>
    ((hz.fst.snd.app j).app i).congr (here_all (jacmat_apply ..).symm)
  have ct : Comp P W Jᵀ := .matrix_fixed fun i j => c.entry j i
  have ci : Comp P W J⁻¹ := c.mat_inv fun _ => .of_le (.of_forall zero_le_one)
    (.of_forall (switch_det _).ge)
  change Comp P W (EAlg.pullS J (WJ.hess switch z) s)
  unfold EAlg.pullS
  refine .prod (ct.mulVec hs.fst) (.prod (c.det.abs.sqrt.smul (ci.mulVec hs.snd.fst))
    (.pi_fixed fun i => .sum_univ
      (fun k => J⁻¹ i k • (Jᵀ * s.2.2 k * J + of (fun a b => WJ.hess switch z a b k)))
      fun k => ?_))
  exact .smul (ci.entry i k)
    (.add ((ct.mat_mul (hs.snd.snd.app k)).mat_mul c)
      (.matrix_fixed fun a b => ((hz.snd.app a).app b).app k))

/-! ## Settings -/

variable {E : Type} [Coords E] {r : Hy ℝ}

lemma track {f : Hy (Ground E)} (sr : Std P.stage r) (cr : Comp P W r)
    (sf : Std P.stage f) (hf : Ev (Track r f)) (hz : Comp P W z) :
    Comp P W (f.uncurry z) := by
  apply Comp.fixed
  intro i
  have : Ev (Patch (strides r) (fun z => Coords.get (f.uncurry z) i)) :=
    filter_all _ => (¡hf) i
  unfold Patch at this
  obtain ⟨g,v,sg,sv,h⟩ := pick2 P.stage this (by ustd [sr,sf])
  have cp : Comp P W (strides r) := splitTime cr (.pi_fixed fun _ => .one)
  have sp := sr.map strides
  have k := periodKeys sp cp
  exact ((trigEval (sp.map freq) k sg h.left hz).smoothTransition.mul
    (trigEval (sp.map freq) k sv h.right.left hz)).congr
    (here_all congrFun (¡h).2.2.symm z)

open Real in
lemma angleEval (ht : Comp P W t) : Comp P W (liftAngle t) := by
  have q : Comp P W ((1:ℝ) / 4) := div_std .one .ofNat (.const _)
  have p : Comp P W (2 * π) := .mul .ofNat .real_pi
  have c := (p.mul ht).cos
  have k : Comp P W (clip (cos (2 * π * t))) :=
    q.add (.mul (.smoothTransition (.sub (.mul .ofNat c) .one)) (c.sub q))
  refine div_std ((p.mul ht).sin.div k ?_).arctan p (.const _)
  intro _ _
  ugrow [Ev.of_forall (clip_lower (cos (2 * π * t)))]

lemma mask {m : Hy (V 3 → ℝ)} (sm : Std P.stage m) (hm : Ev (RingMask m))
    (hx : Comp P W x) : Comp P W (m x) := by
  unfold RingMask at hm
  obtain ⟨a,b,c,d,sa,sb,sc,sd,h⟩ := pick4 P.stage hm.right (by ustd [sm])
  refine Comp.congr (x := wash a b c d (rad x ^ 2)) ?_ (here_all congrFun (¡h).symm x)
  have q := (radius hx).pow 2
  unfold wash
  exact .mul (.smoothTransition (div_std (q.sub (.rat_std sa))
    (.sub (.rat_std sb) (.rat_std sa)) (by ustd [sa,sb])))
    (.smoothTransition (div_std (.sub (.rat_std sd) q)
      (.sub (.rat_std sd) (.rat_std sc)) (by ustd [sc,sd])))

lemma adjust {m : Hy (V 3 → ℝ)} {i e : Hy (Ground S)}
    (sr : Std P.stage r) (cr : Comp P W r)
    (sm : Std P.stage m) (hm : Ev (RingMask m))
    (si : Std P.stage i) (hi : Ev (Track r i))
    (se : Std P.stage e) (he : Ev (Track r e))
    (ht : Comp P W t) (hx : Comp P W x) :
    Comp P W (m x • (bring i (tx t x) - e.uncurry (tx t x))) := by
  let score : Var ℝ := 2 - 30 * |rad x - 0.13|
  have cs : Comp P W score :=
    .sub .ofNat (.mul .ofNat ((radius hx).sub .decimal).abs)
  refine cs.soft_branch ?_ ?_
  · have h := here_cut (W := W) (score < 1)
    exact .congr .zero (here_all by
      dsimp only
      have e : m x = 0 := by
        by_contra ne
        obtain ⟨hl,hu⟩ := (¡hm).1 _ ne
        have g := (¿h)
        dsimp only [score] at g
        cases abs_cases (rad x - 0.13) <;> linarith
      rw [e, zero_smul])
  · have u := Ref.cut (M := P) (W := W) (0 < score)
    have hz := (splitTime ht hx).mono u
    have h := here_cut (W := W) (0 < score)
    have cj := evalJet hz (here_all by
      dsimp only
      rw [sp_tx]
      have g := (¿h)
      dsimp only [score] at g
      constructor
      · linarith [neg_le_abs (rad x - 0.13)]
      · linarith [le_abs_self (rad x - 0.13)])
    have cb : Comp P (cut W (0 < score)) (bring i (tx t x)) :=
      liftEval cj (track sr (cr.mono u) si hi cj.fst.fst)
    exact .smul ((mask sm hm hx).mono u) (cb.sub (track sr (cr.mono u) se he hz))

lemma track' {f : Hy (Ground E)} (sr : Std P.stage r) (cr : Comp P W r)
    (sf : Std P.stage f) (hf : Ev (Track r f)) (ht : Comp P W t) (hx : Comp P W x) :
    Comp P W (f t x) :=
  (track sr cr sf hf (splitTime ht hx)).congr (here_all Ground.uncurry_tx ..)

lemma shell {f : Hy (Ground S)} (sr : Std P.stage r) (cr : Comp P W r)
    (sf : Std P.stage f) (hf : Ev (Shell r f)) (ht : Comp P W t) (hx : Comp P W x) :
    Comp P W (f t x) := by
  unfold Shell at hf
  rcases ev_or.mp hf with h|h
  · exact track' sr cr sf h ht hx
  obtain ⟨m,i,e,sm,si,se,h⟩ := pick3 P.stage h (by ustd [sr,sf])
  refine .congr (x := fuse m i e t x) ?_ (here_all congrFun (congrFun (¡h).2.2.2.symm t) x)
  have cy : Comp P W (unwrap x) := .pi_fixed fun j => angleEval (hx.app j)
  exact (track' sr cr se h.right.right.left ht hx).add
    (adjust sr cr sm h.left si h.right.left se h.right.right.left ht cy)

attribute [local instance] makeRecorder

lemma array [Zero E] {f : Hy (ℕ → Ground E)} {n : Hy ℕ}
    (sr : Std P.stage r) (cr : Comp P W r) (sf : Std P.stage f)
    (hf : Ev (∀ i, Track r (f i)))
    (sn : Std P.stage n) (off : Ev (∀ i, n ≤ i → f i = 0))
    (i : Hy ℕ) (ht : Comp P W t) (hx : Comp P W x) :
    Comp P W (f i t x) := by
  have sm : Std P.stage (min i n) := sn.of_le (.of_forall (min_le_right ..))
  apply track' sr cr _ (hf.all i) ht hx
  exact (sf.app sm).congr (filter_all _ => by
    rcases le_total i n with hi|hi
    · rw [min_eq_left hi]
    · rw [min_eq_right hi, (¡off) _ le_rfl, (¡off) _ hi])

public theorem supplyRecordPlay : RecordPlay where
  record {P W} r s h ss sr cr := by
    change Ev (Archive r s) at h
    obtain ⟨pad,ht⟩ := ev_exists.mp
      (show Ev (∃ pad, s.Timed pad) from filter_all _ => (¡h).timed)
    constructor
    · refine Comp.congr (div_std cr (.nat_std (ss.map₂ sr Setup.reps))
        (by ustd [ss,sr])) (here_all by
          dsimp only
          have hp := (¡h).periodic
          exact (div_eq_iff (left_ne_zero_of_mul (hp.reps.symm ▸ hp.pos.ne'))).mpr
            ((hp.reps).symm.trans (mul_comm ..)))
    · intro U u t ct x cx
      exact shell sr (cr.mono u) (ss.map Setup.localS) (filter_all _ => (¡h).localS) ct cx
    · intro U u i t ct x cx
      exact array sr (cr.mono u) (ss.map Setup.recvX) (filter_all _ => (¡h).recvX)
        (ss.map Setup.nx) (filter_all _ => fun i hi => ((¡ht).zeroX i hi).1) i ct cx
    · intro U u i t ct x cx
      exact array sr (cr.mono u) (ss.map Setup.sendX) (filter_all _ => (¡h).sendX)
        (ss.map Setup.nx) (filter_all _ => fun i hi => ((¡ht).zeroX i hi).2) i ct cx
    · intro U u i t ct x cx
      exact array sr (cr.mono u) (ss.map Setup.recvC) (filter_all _ => (¡h).recvC)
        (ss.map Setup.nc) (filter_all _ => fun i hi => ((¡ht).zeroC i hi).1) i ct cx
    · intro U u i t ct x cx
      exact array sr (cr.mono u) (ss.map Setup.sendC) (filter_all _ => (¡h).sendC)
        (ss.map Setup.nc) (filter_all _ => fun i hi => ((¡ht).zeroC i hi).2) i ct cx
    · intro U u i t ct x cx
      exact array sr (cr.mono u) (ss.map Setup.recvA) (filter_all _ => (¡h).recvA)
        (ss.map Setup.na) (filter_all _ => fun i hi => ((¡ht).zeroA i hi).1) i ct cx
    · intro U u i t ct x cx
      exact array sr (cr.mono u) (ss.map Setup.sendA) (filter_all _ => (¡h).sendA)
        (ss.map Setup.na) (filter_all _ => fun i hi => ((¡ht).zeroA i hi).2) i ct cx

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.Recording.supplyRecordPlay

end Ha.Recording

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
