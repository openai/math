module

public import Mathlib.Analysis.Analytic.Uniqueness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Floquet

/-!
# Pulse obstruction and slot detection

In precomposition coordinates, a simple resonant obstruction is
tested using metric pulses with specified leading coefficients.

* Lower-degree coefficients must vanish by nonresonance.
* For an angular mode this isolates a scalar row with positive forcing.
* For a motion mode, solve the relevant angular rows with the prescribed
  forcing; nonresonance determines the solution. Now twist positivity
  gives a positive forcing for the row in question.

Each contradicts resonance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ}

lemma Mode.mult_inj {r : Rates} (hr : r.Valid a) {P : ℝ} (hp : 0 < P)
    {i j : Mode a} (hi : ¬i.neutral) (he : i.mult r P = j.mult r P) : i = j :=
  hr.rate_inj hi (mul_left_cancel₀ hp.ne' (Real.exp_injective he))

/-- A putative solution with resonant twist. -/
structure Clash (i : Mode a) where
  P : ℝ
  g : Met
  r : Rates
  s : ℝ → Slot a
  aligned : Aligned P g r s
  nonneutral : ¬i.neutral
  k : Met
  pulse : Pulse g r s i k
  w : ℝ → Slot a
  solves (t : ℝ) : HasDerivAt w (lin g r t (s t) k 0 (w t)) t
  edge : w P = i.mult r P • w 0

namespace Clash
open Slot Taylor
variable {i : Mode a} (c : Clash i)

def atTime (t : ℝ) : Test a where
  t := t
  r := c.r
  s := c.s t
  g := c.g
  k := c.k
  w := c.w t
  valid := c.aligned.valid
  good := c.aligned.good t
  ck := c.pulse.cd t
  symm := c.pulse.symm t

def z (t : ℝ) := (c.atTime t).z

lemma hz (t : ℝ) : HasDerivAt c.z (c.atTime t).row t :=
  hd_pre (c.aligned.ok t) c.aligned.one_le (c.aligned.hasDerivAt t) (c.solves t)

def f (t : ℝ) := i.mult c.r t
lemma f_pos (t : ℝ) : 0 < c.f t := Real.exp_pos _

lemma seam (j : Mode a) : c.z c.P j = c.f c.P * c.z 0 j := by
  have e : c.s c.P = c.s 0 := by simpa using c.aligned.periodic 0
  change (c.s c.P).pre (c.w c.P) j = _
  rw [e, c.edge, ((c.aligned.ok 0).lin_pre c.aligned.one_le).map_smul]
  rfl

lemma read (j : Mode a) (g : ℝ → ℝ)
    (h : ∀ t, (c.atTime t).row j = j.rate c.r * c.z t j + g t) :
    Scalar (j.rate c.r) g (fun t => c.z t j) := by
  intro t
  rw [← h]
  exact hasDerivAt_pi.mp (c.hz t) j

lemma ne {j : Mode a} (hj : i ≠ j) :
    c.f c.P ≠ Scalar.M (j.rate c.r) c.P :=
  fun e => hj (Mode.mult_inj c.aligned.valid c.aligned.pos c.nonneutral e)

lemma zero (j : Mode a) (hj : i ≠ j)
    (h : ∀ t, (c.atTime t).row j = j.rate c.r * c.z t j) (t : ℝ) :
    c.z t j = 0 := by
  have hy := c.read j (fun _ => 0) (by simpa)
  have hz : Scalar (j.rate c.r) (fun _ => 0) (fun _ => 0) := by simpa using Scalar.homo (j.rate c.r) 0
  exact congrFun (hy.twisted_unique hz (c.ne hj) (c.seam j) (by simp)) t

lemma obstruction (g : ℝ → ℝ) (hg : ∀ t, 0 < g t)
    (h : ∀ t, (c.atTime t).row i = i.rate c.r * c.z t i + g t) : False :=
  (c.read i g h).pos_obstruction c.aligned.pos hg (c.seam i)

include c in
lemma large : 100 ≤ a := c.aligned.valid.large

lemma vanK (t : ℝ) : Vanish i.degree (c.atTime t).K := (c.pulse.coefficients t).1

lemma test (t : ℝ) : i.test c.r t (c.atTime t).C := by
  have e : (c.atTime t).c = -(1 / 2) * ((c.s t).metric (c.atTime t).u c.g t 0)⁻¹ 0 1 := by
    rw [Test.c, Test.G, tx_zero_zero]
    rfl
  rw [show (c.atTime t).C = (fun m => (c.atTime t).c * coeff (c.atTime t).K m 0 0) from rfl, e]
  exact (c.pulse.coefficients t).2

include c in
lemma degree_le : i.degree ≤ a := by
  have ha := c.large
  cases i with
  | ang m => exact mem_through.mp m.property
  | _ => rw [Mode.degree]; omega

lemma van (t : ℝ) : Vanish i.degree (c.z t).P := by
  suffices h : ∀ n ≤ i.degree, ∀ u, Vanish n (c.z u).P from h i.degree le_rfl t
  have hi := c.degree_le
  intro n
  induction n with
  | zero => exact fun _ u => .degree_zero _
  | succ n ih =>
    intro hn u
    refine Slot.vanish (by omega) fun m hm => c.zero (.ang m) ?_ (fun s => ?_) u
    · intro e
      have : i.degree = m.val.card := congrArg Mode.degree e
      omega
    · have hz := ih (by omega) s
      have e : (c.atTime s).C m = 0 := by
        rw [Test.C, c.vanK s m (by omega), Matrix.zero_apply, mul_zero]
      rw [(c.atTime s).row_ang m (hz.mono (by omega)) ((c.vanK s).mono (by omega))
        (by omega), e, add_zero]
      rfl

lemma B_zero (hi : 2 ≤ i.degree) (t : ℝ) : (c.z t).B = 0 := by
  funext l
  refine c.zero (.move l) ?_ (fun s => ?_) t
  · intro e
    have : i.degree = 1 := congrArg Mode.degree e
    omega
  · have hg : grad (c.atTime s).z.P 0 = 0 :=
      ((c.van s).grad_lt (c.z s).cd_P₀).value (by omega)
    rw [(c.atTime s).row_move ((c.van s).mono (by omega)) ((c.vanK s).mono (by omega)),
      hg, map_zero, Pi.zero_apply, add_zero]
    rfl

lemma top (m : through (Fin 2) a) (hm : m.val.card = i.degree) (t : ℝ) :
    (c.atTime t).row (.ang m) =
      (Mode.ang m).rate c.r * c.z t (.ang m) + (c.atTime t).C m := by
  have ha := c.large
  exact (c.atTime t).row_ang m ((c.van t).mono hm.le) ((c.vanK t).mono hm.le)
    (fun _ => c.B_zero (by omega) t)

lemma no_ang {m : through (Fin 2) a} (c : Clash (.ang m)) : False := by
  refine c.obstruction _ c.f_pos fun t => ?_
  have h : (c.atTime t).C m = c.f t := c.test t
  rw [c.top m rfl, h]

lemma coeff_top (hi : ∀ m, i ≠ .ang m) (m : Multiset (Fin 2))
    (hm : m.card = i.degree) (t : ℝ) :
    ((∀ u, (c.atTime u).C m = 0) → coeff (c.z t).P m = 0) ∧
    ((∀ u, (c.atTime u).C m =
      c.f u * (i.rate c.r - c.r.κ + (m.map c.r.b).sum)) →
      coeff (c.z t).P m = c.f t) := by
  let s : through (Fin 2) a := ⟨m, mem_through.mpr (hm.le.trans c.degree_le)⟩
  rw [show coeff (c.z t).P m = _ from (c.z t).coeff_P s]
  constructor
  · intro hz
    refine c.zero _ (hi s) (fun u => ?_) t
    rw [c.top s hm, show (c.atTime u).C s = 0 from hz u, add_zero]
  · intro hf
    have hy := c.read (.ang s) _ (c.top s hm)
    have hz : Scalar ((Mode.ang s).rate c.r) (fun u => (c.atTime u).C s) c.f := by
      intro u
      have e : (Mode.ang s).rate c.r * c.f u + (c.atTime u).C s = i.rate c.r * c.f u := by
        rw [c.aligned.valid.rate_ang, show s.val = m from rfl, hf]
        ring
      rw [e]
      exact Scalar.hd_M _ u
    have e₀ : c.f 0 = 1 := Scalar.M_zero _
    exact congrFun (hy.twisted_unique hz (c.ne (hi s)) (c.seam _) (by rw [e₀, mul_one])) t

lemma positive (l : Fin 2) (t : ℝ) :
    0 < (c.atTime t).Q (Pi.single l (c.f t)) l := by
  have hn : (Pi.single l (c.f t) : V 2) ≠ 0 := by simp [(c.f_pos t).ne']
  have h := (c.atTime t).Q_pos hn
  rw [single_dotProduct] at h
  exact pos_of_mul_pos_right h (c.f_pos t).le

lemma no_move {l : Fin 2} (c : Clash (a := a) (.move l)) : False := by
  refine c.obstruction _ (c.positive l) fun t => ?_
  have hg : grad (c.atTime t).z.P 0 = Pi.single l (c.f t) := by
    funext j
    have e : grad (c.atTime t).z.P 0 j = coeff (c.z t).P {j} := by
      change grad (c.z t).P 0 j = coeff _ (j ::ₘ 0)
      rw [← coeff_grad (c.z t).cd_P₀, coeff_empty]
    have hj := c.coeff_top (fun _ => by simp) {j} (by simp [Mode.degree]) t
    rw [e, Pi.single_apply]
    by_cases he : j = l
    · rw [ite_eq_left he]
      subst j
      refine hj.2 (fun u => ?_)
      rw [Multiset.map_singleton, Multiset.sum_singleton]
      exact (c.test u).1
    · rw [ite_eq_right he]
      exact hj.1 (fun u => (c.test u).2 _ he)
  rw [(c.atTime t).row_move (c.van t) (c.vanK t), hg]
  rfl

lemma no_mat {l k : Fin 2} (c : Clash (a := a) (.mat l k)) : False := by
  refine c.obstruction _ (c.positive l) fun t => ?_
  have hg : pd k (grad (c.atTime t).z.P) 0 = Pi.single l (c.f t) := by
    have two : ∀ j l k : Fin 2, l ≠ k → j ≠ l → j = k := by decide
    funext j
    have hj := c.coeff_top (fun _ => by simp) (j ::ₘ {k}) (by simp [Mode.degree]) t
    rw [pd_grad, Pi.single_apply]
    by_cases he : j = l
    · rw [ite_eq_left he]
      subst j
      refine hj.2 (fun u => ?_)
      rw [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, ← add_assoc]
      exact (c.test u).1
    · rw [ite_eq_right he]
      have hk := two j l k c.nonneutral he
      subst j
      exact hj.1 (fun u => (c.test u).2)
  rw [(c.atTime t).row_mat (c.van t) (c.vanK t) (c.B_zero le_rfl t), hg]
  rfl

include c in
lemma impossible : False := by
  cases i with
  | ang => exact c.no_ang
  | move => exact c.no_move
  | mat => exact c.no_mat
  | spin | scale => exact c.nonneutral trivial

end Clash

theorem Aligned.no_pulse {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
    (h : Aligned P g r s) {i : Mode a} (hi : ¬i.neutral) {k : Met}
    (hk : Pulse g r s i k)
    {w : ℝ → Slot a} (hw : ∀ t, HasDerivAt w (lin g r t (s t) k 0 (w t)) t) :
    w P ≠ i.mult r P • w 0 :=
  fun he => Clash.impossible (i := i) ⟨_, _, _, _, h, hi, _, hk, _, hw, he⟩

/-! ## Slot detection

A nonzero spatial polynomial has a leading part (in dilation weights).
Some point of any nonempty phase open sees it.
-/

namespace Slot
open SmoothBranching.Extensions
open Taylor

variable {r : Rates}

/-- Pull back as vector field by dilation. -/
def byDil (z : Slot a) (r : Rates) (t : ℝ) : Slot a :=
  fun i => Real.exp (-t * i.rate r) * z i

private lemma mon_dil (r : Rates) (t : ℝ) (s : Multiset (Fin 2)) (θ : V 2) :
    mon s (sp (r.dil t) * θ) = Real.exp (t * (s.map r.b).sum) * mon s θ := by
  have h : powMon s (sp (r.dil t) * θ) = Real.exp (t * (s.map r.b).sum) * powMon s θ := by
    unfold powMon
    induction s using Multiset.induction_on with
    | empty => simp
    | cons i s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
        mul_add, Real.exp_add]
      rw [ih, Pi.mul_apply]
      exact mul_mul_mul_comm ..
  rw [mon, mon, h, mul_left_comm]

variable (hr : r.Valid a) (z : Slot a) (t : ℝ)
include hr

lemma byDil_P (θ : V 2) :
    (z.byDil r t).P θ = (r.dil t 0)⁻¹ * z.P (sp (r.dil t) * θ) := by
  rw [P, P, unpack, unpack, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [byDil, hr.rate_ang, mon_dil, smul_eq_mul, smul_eq_mul]
  have e : Real.exp (-t * (r.κ - (m.val.map r.b).sum)) =
      (r.dil t 0)⁻¹ * Real.exp (t * (m.val.map r.b).sum) := by
    rw [neg_mul, mul_sub, neg_sub, sub_eq_neg_add, Real.exp_add, Real.exp_neg]
    rfl
  rw [e]
  ring

lemma byDil_y (θ : V 2) (i : Fin 2) :
    (z.byDil r t).y θ i = (r.dil t i.succ)⁻¹ * z.y (sp (r.dil t) * θ) i := by
  have e (j : Fin 2) : r.dil t j.succ = Real.exp (t * r.b j) := rfl
  change z.byDil r t (.move i) + ∑ j, z.byDil r t (.mat i j) * θ j =
    (r.dil t i.succ)⁻¹ * (z (.move i) + ∑ j, z (.mat i j) * (r.dil t j.succ * θ j))
  rw [byDil, hr.rate_move, neg_mul, Real.exp_neg, e, mul_add, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [byDil, hr.rate_mat, neg_mul, mul_sub, neg_sub, sub_eq_neg_add, Real.exp_add, Real.exp_neg, e]
  ring

lemma byDil_X (x : V 3) :
    (z.byDil r t).X x = (r.dil t)⁻¹ * z.X (r.dil t * x) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have ec : (z.byDil r t).c = z.c := by
      rw [c, byDil, Mode.rate, Mode.weight]
      simp [c]
    rw [Pi.mul_apply, Pi.inv_apply, X_v, X_v, byDil_P hr, ec, Pi.mul_apply, mul_add]
    have h : ∀ d : ℝ, d ≠ 0 → d⁻¹ * (z.c * (d * x 0)) = z.c * x 0 :=
      fun _ hd => by rw [mul_left_comm, inv_mul_cancel_left₀ hd]
    rw [h _ (r.dil_pos _ _).ne']
    rfl
  | succ i => exact byDil_y hr z t (sp x) i

lemma pair_byDil (e : Phase) :
    e.2 ⬝ᵥ (z.byDil r t).X e.1 =
      (r.dilPhase t e).2 ⬝ᵥ z.X (r.dilPhase t e).1 := by
  rw [byDil_X hr, Rates.dilPhase, dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply]
  ring

omit hr

lemma seen {D : Set Phase} (ho : IsOpen D) (hd : D.Nonempty) (hz : z.X ≠ 0) :
    ∃ l ∈ D, l.2 ⬝ᵥ z.X l.1 ≠ 0 := by
  obtain ⟨p, hp⟩ := hd
  by_contra! he
  have ha : AnalyticOnNhd ℝ (fun l : Phase => l.2 ⬝ᵥ z.X l.1) univ :=
    fun _ _ => (contDiffAt_snd.dotProduct
      (z.contDiff_X.contDiffAt.comp _ contDiffAt_fst)).analyticAt
  have hall : Set.EqOn (fun l : Phase => l.2 ⬝ᵥ z.X l.1) (fun _ => 0) univ :=
    ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (mem_univ p) ((ho.eventually_mem hp).mono he)
  apply hz
  funext x i
  exact (single_one_dotProduct _ _).symm.trans (hall (mem_univ (x, Pi.single i 1)))

lemma X_zero_map : Slot.X (a := a) 0 = 0 :=
  funext fun x => (lin_X x).map_zero

lemma leading (r : Rates) (hz : z.X ≠ 0) (hs : z.spin = 0) :
    ∃ (j : Mode a) (w : Slot a), w.X ≠ 0 ∧
      Tendsto (fun t => Real.exp (t * j.rate r) • z.byDil r t) atBot (𝓝 w) := by
  classical
  let I := Finset.univ.filter (fun i => z i ≠ 0)
  have mem (i : Mode a) : i ∈ I ↔ z i ≠ 0 := by simp [I]
  have hn : I.Nonempty := by
    by_contra he
    have e : z = 0 := funext fun i => by
      by_contra h
      exact he ⟨i, (mem i).mpr h⟩
    exact hz (by rw [e, X_zero_map])
  obtain ⟨j, hj, hm⟩ := I.exists_max_image (fun i => i.rate r) hn
  let w : Slot a := fun i => if i.rate r = j.rate r then z i else 0
  have ws : w.spin = 0 := by
    change z .spin = 0 at hs
    simp [spin, w, hs]
  refine ⟨j, w, ?_, tendsto_pi_nhds.mpr fun i => ?_⟩
  · intro e
    have hw : w = 0 := ext_X (by rw [e, X_zero_map]) ws
    exact (mem j).mp hj (by simpa [w] using congrFun hw j)
  · simp only [Pi.smul_apply, byDil, smul_eq_mul, ← mul_assoc, ← Real.exp_add,
      neg_mul, ← sub_eq_add_neg, ← mul_sub, w]
    by_cases hi : z i = 0
    · simp [hi]
    rcases (hm i ((mem i).mpr hi)).eq_or_lt with e | lt
    · simp [e]
    · rw [ite_eq_right lt.ne]
      have ht := Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const (sub_pos.mpr lt))
      simpa using ht.mul_const (z i)

include hr

lemma detect_pre {D : Set Phase} (ho : IsOpen D) (hd : D.Nonempty)
    (hz : z.X ≠ 0) (hs : z.spin = 0) :
    ∃ l ∈ D, ∀ᶠ y in (atBot : Filter ℝ) ×ˢ 𝓝 l,
      let e := r.dilPhase y.1 y.2
      Real.exp (y.1 * (0.02 * common a * r.κ)) ≤ |e.2 ⬝ᵥ z.X e.1| := by
  obtain ⟨j, w, hw, ht⟩ := z.leading r hz hs
  obtain ⟨l, hl, hn⟩ := w.seen ho hd hw
  let F := (atBot : Filter ℝ) ×ˢ 𝓝 l
  have h₁ : Tendsto Prod.fst F atBot := tendsto_fst
  have h₂ : Tendsto Prod.snd F (𝓝 l) := tendsto_snd
  have hc : ContinuousAt (fun p => p.1.X p.2) (w, l.1) :=
    (cd_X (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt
  have hpair := (h₂.snd_nhds.dotProduct (hc.tendsto.comp
    ((ht.comp h₁).prodMk_nhds h₂.fst_nhds))).abs
  have hp : 0 < j.rate r + 0.02 * common a * r.κ := by
    rw [Mode.rate, ← add_mul]
    exact mul_pos (by linarith only [hr.weight_max j, common_pos a]) hr.κ_pos
  have hexp := Real.tendsto_exp_atBot.comp (h₁.atBot_mul_const hp)
  refine ⟨l, hl, ?_⟩
  filter_upwards [hexp.eventually_lt hpair (abs_pos.mpr hn)] with y hy
  dsimp only [Function.comp_apply] at hy ⊢
  rw [(lin_X y.2.1).map_smul _ (z.byDil r y.1), dotProduct_smul, pair_byDil hr,
    smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_add, Real.exp_add] at hy
  exact le_of_lt ((mul_lt_mul_iff_right₀ (Real.exp_pos _)).mp hy)

lemma OK.detect {s : Slot a} (hs : s.OK) {w : Slot a} (hw : w.X ≠ 0)
    {D : Set Phase} (ho : IsOpen D) (hd : D.Nonempty) :
    ∃ l ∈ D, ∀ᶠ y in (atBot : Filter ℝ) ×ˢ 𝓝 l,
      let e := r.dilPhase y.1 y.2
      Real.exp (y.1 * (0.02 * common a * r.κ)) ≤ |(s.push e).2 ⬝ᵥ w.X e.1| := by
  let u := s.pre w
  let v := u.addSpin (-u.spin)
  have e (x : V 3) : v.X x = (s.pre w).X x := by simp [v, u]
  have hv : v.X ≠ 0 := by
    intro hf
    apply hw
    funext x
    rw [← hs.DX_mul_pre hr.one_le, ← e, hf, Pi.zero_apply, Matrix.mulVec_zero]
  obtain ⟨l, hl, ht⟩ := detect_pre hr v ho hd hv (by simp [v])
  refine ⟨l, hl, ht.mono fun y hy => ?_⟩
  dsimp only [push] at hy ⊢
  rw [e, hs.pre_X hr.one_le] at hy
  rw [dot_move]
  exact hy

end Slot

theorem floquetImpl : FloquetAPI where
  floquet_valid := Aligned.floquet_valid
  periodic_ker h := h.floquet_valid.ker h
  solve_periodic h := h.floquet_valid.solve h
  pulse_obstruction := Aligned.no_pulse
  slot_detect := Slot.OK.detect

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Frame.floquetImpl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
