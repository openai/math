module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbExecSlot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecVectorSearch
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Computing the dial

Via FEAS sequence search. The detuning lower bound makes the
duration linear in the year index, so even coarse Lipschitz
stability through all iterations is affordable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial

set_option autoImplicit false
noncomputable section

section
open scoped FilterAll Ultra.Grow

open Ultra Feas Set
open scoped FastInstances FastInstances.Normed

/-! ## A short rollout by sequence search -/

section

variable {f : ℝ → ℝ} {a : ℝ}

private structure Controlled (f : ℝ → ℝ) : Prop where
  init : |f 0| ≤ 2
  lip : ∀ x y, |f x - f y| ≤ 2 * |x-y|

private def score (f : ℝ → ℝ) (a : ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  |a - x 0| + ∑ i ∈ Finset.range n, |f (x i) - x (i+1)|

private lemma Controlled.bound (hf : Controlled f) (ha : |a| ≤ 1) (n : ℕ) :
    |f^[n] a| ≤ 4 ^ n := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    have h := hf.lip (f^[n] a) 0
    rw [sub_zero] at h
    rw [Function.iterate_succ_apply', pow_succ]
    have e := abs_sub_le (f (f^[n] a)) (f 0) 0
    rw [sub_zero, sub_zero] at e
    refine e.trans ?_
    linarith only [h, hf.init, ih, one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n)]

private lemma Controlled.error (hf : Controlled f) (x : ℕ → ℝ) (n : ℕ) :
    |f^[n] a - x n| ≤ 4 ^ n * score f a n x := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    have nn : 0 ≤ score f a n x := by unfold score; positivity
    have e : score f a (n+1) x = score f a n x + |f (x n) - x (n+1)| := by
      rw [score, score, Finset.sum_range_succ, add_assoc]
    rw [Function.iterate_succ_apply', pow_succ, e, mul_add]
    refine (abs_sub_le _ (f (x n)) _).trans (add_le_add ?_ ?_)
    · rw [mul_comm _ 4, mul_assoc]
      exact (hf.lip _ _).trans (by gcongr; norm_num)
    · rw [← pow_succ]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))

private def ideal (f : ℝ → ℝ) (a : ℝ) (n i : ℕ) : ℝ :=
  f^[min i n] a

private lemma Controlled.score_le (hf : Controlled f) (x : ℕ → ℝ) (n : ℕ) :
    ∃ j, j < n+1 ∧
      |score f a n x| ≤ (1+3*n) * ‖x j - ideal f a n j‖ := by
  obtain ⟨j, hj, h⟩ := Finset.exists_max_image (Finset.range (n+1))
    (fun i => ‖x i - ideal f a n i‖) (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨j, Finset.mem_range.mp hj, ?_⟩
  let E := ‖x j - ideal f a n j‖
  have b (i) (hi : i ≤ n) : |x i - f^[i] a| ≤ E := by
    simpa only [E, Real.norm_eq_abs, ideal, min_eq_left hi] using
      h i (Finset.mem_range.mpr (by omega))
  have s : ∑ i ∈ Finset.range n, |f (x i) - x (i+1)| ≤ ∑ _i ∈ Finset.range n, 3*E := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have b' := b (i+1) hi
    rw [Function.iterate_succ_apply', abs_sub_comm] at b'
    refine (abs_sub_le _ (f (f^[i] a)) _).trans ?_
    linarith only [b', hf.lip (x i) (f^[i] a), b i hi.le]
  change _ ≤ _ * E
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
  rw [score, abs_of_nonneg (by positivity), abs_sub_comm]
  have b0 : |x 0 - a| ≤ E := b 0 (Nat.zero_le n)
  linarith only [b0, s]

end

variable {P : Plan} {W U : Work}

private def Maps (P : Plan) (W : Work) (f : Var (ℝ → ℝ)) : Prop :=
  ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var ℝ, Comp P U x → Comp P U (f x)

private lemma Maps.mono {f : Var (ℝ → ℝ)} (h : Maps P W f) (e : U ⊒[P] W) :
    Maps P U f := fun _ d => h (d.trans e)

private lemma Maps.iterate {f : Var (ℝ → ℝ)} (h : Maps P W f)
    (hf : Here W (Controlled f)) {a : Var ℝ} (ca : Comp P W a) (ha : Here W (|a| ≤ 1))
    {n : Var ℕ} (cn : Comp P W (n : Var ℝ)) (small : Here W (n+1 < P.base^5))
    (growth : ∀ [Point], Active W → 4^(n:ℕ) ≲[P.poly] 1) :
    Comp P W (f^[n] a) := by
  refine (search_seq P (cn.nat_add (.nat 1)).safe.run small
    (score f a n) ?_ (ideal f a n) ?_ ?_).elim ?_
  · intro U e x cx _
    unfold score
    exact ((ca.mono e).sub (cx .rfl 0 (.nat 0))).abs.add
      ((cn.mono e).sum_range' _ fun _ d i ci _ =>
        ((h (d.trans e) _ (cx d i ci)).sub (cx d _ (ci.nat_add (.nat 1)))).abs)
  · intro _ w i
    have : Ev (|ideal f a n i| ≤ 4^n) := filter_all _ =>
      ((¡(hf.ev w)).bound ¡(ha.ev w) _).trans (pow_le_pow_right₀ (by norm_num) (min_le_right i n))
    ugrow [this, growth w]
  · intro _ w x _ hx
    have : Ev (∃ j, j < n+1 ∧ |score f a n x| ≤ (1+3*n) * ‖x j - ideal f a n j‖) :=
      filter_all _ => (¡(hf.ev w)).score_le x n
    obtain ⟨j, hj⟩ := ev_exists.mp this
    ugrow [hj.right, hx j hj.left, cn.bound w]
  · rintro y ⟨cy, _, negl⟩
    refine (cy .rfl n cn).close_real ?_
    intro _ w
    have : Ev (|f^[n] a - y n| ≤ 4 ^ n * score f a n y) :=
      filter_all _ => (¡(hf.ev w)).error y n
    ugrow [this, growth w, negl.strict w]

/-! ## Step bounds -/

section
variable {φ : ℝ → ℝ}

private lemma Shape.chord (h : Shape φ) (x y : ℝ) :
    |φ x - φ y| ≤ 2 * |x-y| ∧ |x-y| ≤ 2 * |φ x - φ y| := by
  wlog le : y ≤ x generalizing x y
  · rw [abs_sub_comm (φ x), abs_sub_comm x]
    exact this y x (not_le.mp le).le
  obtain lt | rfl := le.lt_or_eq
  · obtain ⟨t, _, e⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) lt
      h.diff.continuous.continuousOn (fun _ _ => (h.diff _).hasDerivAt)
    rw [eq_div_iff (sub_ne_zero.mpr lt.ne')] at e
    rw [← e, abs_mul, abs_of_pos (h.pos _)]
    refine ⟨mul_le_mul_of_nonneg_right (h.slope t).2 (abs_nonneg _), ?_⟩
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [(h.slope t).1])
  · simp

private lemma Shape.inv_chord (h : Shape φ) (x y : ℝ) :
    |Function.invFun φ x - Function.invFun φ y| ≤ 2 * |x-y| := by
  refine (h.chord _ _).2.trans ?_
  rw [h.inv, h.inv]

private lemma Shape.inv_bound (h : Shape φ) (x : ℝ) : |Function.invFun φ x| ≤ 2 * |x| := by
  simpa [h.inv_zero] using h.inv_chord x 0

private lemma Shape.controlled (h : Shape φ) {D : ℝ} (hd : D ∈ Icc 0 1) (s : End) :
    Controlled (step φ s D) := by
  have bd : |D^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hd.1, hd.2]
  cases s with
  | stable =>
    constructor
    · rw [step, h.zero, zero_sub, abs_neg]
      exact bd.trans (by norm_num)
    · intro x y
      rw [step, step, sub_sub_sub_cancel_right]
      exact (h.chord x y).1
  | unstable =>
    constructor
    · rw [step, neg_zero, zero_add, abs_neg]
      exact (h.inv_bound _).trans (mul_le_of_le_one_right (by norm_num) bd)
    · intro x y
      rw [step, step, neg_sub_neg]
      refine (h.inv_chord _ _).trans ?_
      rw [add_sub_add_right_eq_sub, neg_sub_neg]
end

/-! ## Sums -/

private def turns (P : Plan) : Var ℕ :=
  (20*10^6)*P.index

private lemma turns_comp : Comp P W (turns P : Var ℝ) :=
  (Comp.nat _).nat_mul .index

private lemma turns_lt (P : Plan) : Across (turns P < P.base^5) :=
  filter_all _ => by
    intro
    have hm : 20*10^6 < P.base := ¡(P.lt_base (.const _))
    calc
      turns P ≤ 20*10^6 * P.base := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ < P.base ^ 2 := by
        rw [sq]
        exact Nat.mul_lt_mul_of_pos_right hm ¡P.base_pos
      _ ≤ _ := Nat.pow_le_pow_right ¡P.base_pos (by decide)

private lemma size (P : Plan) [Point] {n : Hy ℕ} (hn : Ev (n < turns P)) :
    4^n ≲[P.poly] 1 := by
  refine P.bound_one.mpr ⟨2*(20*10^6), .const _, ?_⟩
  refine hn.mono ?_
  intro _ hn'
  rw [abs_of_nonneg (by positivity)]
  calc
    (4:ℝ) ^ n ≤ 4 ^ (turns P) := pow_le_pow_right₀ (by norm_num) hn'.le
    _ = (2 ^ P.index) ^ (2*(20*10^6)) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
      congr 1
      rw [turns, ← mul_assoc, mul_comm _ P.index]
    _ = _ := by rw [Model.base, Nat.cast_pow, Nat.cast_ofNat]

private structure Run (P : Plan) (W : Work) (R : Hy ℝ) (D : Var ℝ) (φ : Var (ℝ → ℝ)) :
    Prop where
  tune : Here W (Tune R φ)
  large : Here W (1 ≤ 10^6 * (P.index : ℝ) * D)
  band : Here W (D ∈ Icc 0 1)
  d : Comp P W D
  f : Maps P W φ
  c : Comp P W (coef φ)

variable {R : Hy ℝ} {φ : Var (ℝ → ℝ)} {D a : Var ℝ}

namespace Run
variable (h : Run P W R D φ)
include h

private lemma mono (e : U ⊒[P] W) : Run P U R D φ :=
  ⟨h.tune.mono e, h.large.mono e, h.band.mono e, h.d.mono e, h.f.mono e, h.c.mono e⟩

private lemma sep [Point] (w : Active W) : 1 ≲[P.poly] D := by
  ugrow [h.large.ev w, P.same_index]

private lemma ne : Here W (D ≠ 0) :=
  here_all right_ne_zero_of_mul (one_pos.trans_le ¿h.large).ne'

private lemma rad_sep [Point] (w : Active W) (x : Hy ℝ) : 1 ≲[P.poly] rad D x := by
  unfold rad
  ugrow [h.sep w]

private lemma radial (ca : Comp P W a) : Comp P W (rad D a) :=
  (ca.pow 2).add (h.d.pow 2)

private lemma inverse (ca : Comp P W a) : Comp P W (Function.invFun φ a) := by
  have b : Comp P W (2 * |a|) := Comp.ofNat.mul ca.abs
  refine b.neg.of_image b φ (deriv φ) ?_ ?_ (fun _ e x cx _ => h.f e x cx)
    (here_all abs_le.mp ((¿h.tune).toShape.inv_bound a))
    (ca.congr (here_all ((¿h.tune).toShape.inv a).symm))
  · exact here_all fun x _ => ((¿h.tune).toShape.diff x).hasDerivAt
  · intro _ w x _
    have : Ev (1/2 ≤ deriv φ x ∧ deriv φ x ≤ 2) :=
      filter_all _ => (¡(h.tune.ev w)).slope x
    ugrow [this.left, this.right]

private lemma advance (s : End) (ca : Comp P W a) : Comp P W (step φ s D a) := by
  cases s
  · exact (h.f .rfl _ ca).sub (h.d.pow 2)
  · exact (h.inverse (ca.neg.add (h.d.pow 2))).neg

private lemma trajectory (s : End) (ca : Comp P W a) (ha : Here W (|a| ≤ 1))
    (j : Var ℕ) (cj : Comp P W (j : Var ℝ)) (hj : Here W (j < turns P)) :
    Comp P W (position φ s D a j) :=
  Maps.iterate (fun _ e _ => (h.mono e).advance s)
    (here_all (¿h.tune).toShape.controlled ¿h.band s)
    ca ha cj (here_all Nat.lt_of_le_of_lt ¿hj ¡(turns_lt P))
    (fun w => size P (hj.ev w))

omit h in
private lemma sign (s : End) (ca : Comp P W a) : Comp P W (signed s a) := by
  cases s
  · exact ca
  · exact ca.neg

omit h in
private lemma half (ca : Comp P W a) : Comp P W (a/2) :=
  ca.div .ofNat fun _ => by ugrow []

private lemma phase (s : End) (ca : Comp P W a) : Comp P W (angle s D a) := by
  have b : ∀ [Point], Active W → 1 ≲[P.poly] |D| :=
    fun w => by ugrow [h.sep w]
  exact (((ca.div h.d.abs b).arctan.sub (sign s (half .real_pi))).div h.d.abs b).congr
    (here_all (ite_eq_right ¿h.ne).symm)

private lemma prim (s : End) (ca : Comp P W a) : Comp P W (primitive (coef φ) s D a) :=
  ((h.phase s ca).add
    ((half (h.c.sub .one)).mul ((h.radial ca).log (fun w => h.rad_sep w a)))).add
    ((half h.c).mul ((h.d.pow 2).div (h.radial ca) (fun w => h.rad_sep w a)))

private lemma cutoff (s : End) (ca : Comp P W a) : Comp P W (shade s D a) := by
  have t : Comp P W (1000*a / Real.sqrt (rad D a)) := by
    refine (Comp.ofNat.mul ca).div (h.radial ca).sqrt ?_
    intro _ w
    have : Ev ((Real.sqrt (rad D a))^2 = rad D a) :=
      filter_all _ => Real.sq_sqrt (by unfold rad; positivity)
    ugrow [this, h.rad_sep w a]
  cases s
  · exact t.smoothTransition
  · exact Comp.one.sub t.neg.smoothTransition

private lemma err (ca : Comp P W a) : Comp P W (defect φ D a) :=
  ((h.prim .stable ca).sub (h.prim .stable (h.advance .stable ca))).sub .one

private lemma cost (s : End) (ca : Comp P W a) : Comp P W (toll φ s D a) :=
  ((h.cutoff s ca).mul (h.err (sign s ca))).congr
    (here_all (toll_eq (.inl ¿h.ne)).symm)

private lemma sum (s : End) (ca : Comp P W a) (ha : Here W (Start R D a)) :
    Comp P W (total φ s D a) := by
  have bd : Here W (|a| ≤ 1) := here_all by
    have h₀ := (¿ha)
    linarith only [h₀.small, h₀.nonneg, (¿h.tune).small]
  refine (turns_comp.sum_range' (tick φ s D a) ?_).congr ?_
  · intro U e j cj hj
    exact (h.mono e).cost s ((h.mono e).trajectory s (ca.mono e) (bd.mono e) j cj hj)
  · exact here_all Eq.symm (tsum_eq_sum fun j hj => (¿h.tune).tick_zero ¿ha (by
      have hj' : ((20*10^6)*P.index : ℝ) ≤ j := by
        exact_mod_cast (show turns P ≤ j from not_lt.mp (mt Finset.mem_range.mpr hj))
      have h₀ := (¿ha)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hj' h₀.nonneg)
      linarith only [¿h.large]))

private lemma readout (s : End) (ca : Comp P W a) (ha : Here W (Start R D a)) :
    Comp P W (reading φ s D a) :=
  (h.prim s ca).add
    (((h.sum .unstable ca.neg (here_all (¿ha).neg)).sub (h.cost .unstable ca.neg)).sub
      (h.sum .stable ca ha))

private lemma read (s : Hy End) (ca : Comp P W a) (ha : Here W (Start R D a)) :
    Comp P W (reading φ s D a) := by
  have ex : Ev (s = .stable ∨ s = .unstable) := .of_forall (by intro; cases s <;> simp)
  have aux (t : End) (e : Ev (s = t)) : Comp P W (reading φ s D a) :=
    (h.readout t ca ha).congr (here_all by dsimp only; rw [¡e])
  exact (ev_or.mp ex).elim (aux _) (aux _)

end Run

/-! ## The cubic coefficient by sampling -/

private lemma Maps.coefficient (h : Maps P W φ) {L K : Hy ℝ} (hk : Std P.stage K)
    (hr : Here W (Ready R L K φ)) : Comp P W (coef φ) := by
  refine Comp.closed_real ?_
  intro m hm
  let n : Hy ℕ := m+1
  have hn : Std P.k n := hm.map (·+1)
  let x : Var ℝ := P.step n
  have cx : Comp P W x := Comp.step hn
  refine ⟨cubic φ x, ?_, ?_⟩
  · have t : Comp P W ((φ x - (x - x^2)) / x^3) := by
      refine ((h .rfl x cx).sub (cx.sub (cx.pow 2))).div (cx.pow 3) ?_
      intro _ _
      unfold x
      ugrow [P.same_step hn]
    exact t.congr (here_all by
      have p : 0 < x := ¡(P.step_pos n)
      dsimp only
      rw [div_eq_iff (by positivity), (¿hr).toShape.cubic_id]
      ring)
  · intro _ w
    have add : Ev (x = P.step m * (P.base : ℝ)⁻¹) := by
      simpa only [Plan.step, pow_one] using (P.step_add m 1).ev
    have : Ev (|coef φ - cubic φ x| ≤ x * K) :=
      filter_all _ => by
        have a := (¡(hr.ev w))
        have p : 0 < x := ¡(P.step_pos n)
        have b := a.small_remnant x ⟨by linarith only [p], ¡(P.step_le_one n)⟩
        rw [a.toShape.cubic_split, ← sub_sub, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos p]
        exact mul_le_mul_of_nonneg_left b.le p.le
    ugrow [this, add, P.huge_base _ (hk.map abs)]

/-! ## Preparing the extension and running -/

variable {A : Hy Advice} {f : Var (ℝ → ℝ)}

private lemma Advice.maps (ha : Std P.stage A) (hg : Here W (A.dial.accepts f))
    (hf : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var ℝ, Comp P U x → Here U (x ∈ A.dial.domain) →
      Comp P U (f x)) :
    Maps P W (extend A.rho f) := by
  intro U e x cx
  have pos : Here U (0 < (A.rho : ℝ)) := here_all (¿(hg.mono e)).1.rho
  have cr : Comp P U (A.rho : Var ℝ) := Comp.rat_std (ha.map Advice.rho)
  have cu : Comp P U (x / (A.rho : ℝ)) := by
    refine cx.div cr ?_
    intro _ w
    ugrow [pos.ev w, P.std_bound (ha.map fun a => (a.rho:ℝ)⁻¹)]
  have cc : Comp P U (clip A.rho x) :=
    cr.mul (cu.mul (Comp.ofNat.sub (cu.pow 2)).smoothTransition)
  have c₀ := hf e 0 .zero (here_all zero_mem_band ¿pos)
  have c₁ := hf e _ cc (here_all clip_mem ¿pos x)
  exact cx.add ((c₁.sub c₀).sub cc)

private lemma solve {q : Hy Dial} (ha : Std P.stage A) (heq : Ev (q = A.dial))
    (hg : Here W (q.accepts f))
    (hf : ∀ ⦃U⦄, U ⊒[P] W → ∀ x : Var ℝ, Comp P U x → Here U (x ∈ q.domain) →
      Comp P U (f x))
    (s : Hy End) (cd : Comp P W D) (ca : Comp P W a) (ho : Here W (q.On s D a))
    (hn : Here W (1 ≤ 10^6 * (P.index : ℝ) * D)) :
    Comp P W (q.clock f s D a) := by
  have g : Here W (A.dial.accepts f) := here_all by dsimp only; rw [← ¡heq]; exact (¿hg)
  have r : Here W (Ready A.R A.L A.K (extend A.rho f)) := here_all (¿g).2
  have t : Here W (Start A.R D a) := here_all Advice.start ¿g (by rw [← ¡heq]; exact (¿ho))
  have m := Advice.maps (P := P) ha g (fun _ e x cx hx =>
    hf e x cx (here_all by dsimp only; rw [¡heq]; exact (¿hx)))
  have b : Here W (D ∈ Icc 0 1) := here_all by
    have h := (¿t)
    exact ⟨h.nonneg, by linarith only [h.small, (¿r).small, abs_nonneg a]⟩
  have run : Run P W A.R D (extend A.rho f) :=
    ⟨here_all (¿r).toTune, hn, b, cd, m, m.coefficient (ha.map Advice.K) r⟩
  exact (run.read s ca t).congr (here_all by dsimp only; rw [¡heq]; rfl)

attribute [local instance] recipe

public theorem evaluator : @DialExecAPI recipe where
  compute := by
    intro _ p W q hq hr f hg hf s D a cd ca ho hn
    have : Nonempty Advice := ⟨⟨0, 0, 0, 0, 0⟩⟩
    let get := Function.invFun Advice.dial
    have heq : Ev (q = (get q).dial) := filter_all _ => by
      obtain ⟨A, h⟩ := (¡hr)
      exact (Function.invFun_eq (f := Advice.dial) ⟨A, h.symm⟩).symm
    exact solve (P := CPU.plan p)
      ((hq.map get).mono (show Param.YY ≤ Param.TicketLvl by decide))
      heq hg hf s cd ca ho hn

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Dial.evaluator

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial
