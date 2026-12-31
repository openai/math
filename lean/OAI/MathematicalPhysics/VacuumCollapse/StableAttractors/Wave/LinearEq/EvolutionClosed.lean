module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionProofsPara

-- internal

/-!
# Closed-space evolution theorem

On a compact time interval with valid coefficients:

* a jointly strongly continuous, bounded family of propagators, with the
  groupoid identities;
* the Cauchy problem with integrable source, solved by Duhamel's formula;
* quantitative energy estimates, with tame dependence in the true equation.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq

set_option autoImplicit false

open Set MeasureTheory

variable {ι : Type} [Fintype ι]
variable {a : LinearEq ι} {m : Mode} {I : Set ℝ} {s t r p : ℝ}
variable {x : State ι} {u f : ℝ → State ι}

namespace Valid

variable (h : a.Valid m I s)
include h

theorem op_U : ∃ C, ∀ t ∈ I, ∀ r ∈ I,
    (Y ι).Op s (Y ι) s (a.U m t r) C := /-impl-/ by
  obtain ⟨C, -, w⟩ := h.evol.bounded
  exact ⟨C, fun _ ht _ hr => w ht hr⟩

theorem cont_U (hr : r ∈ I) (hx : (Y ι).Has s x) :
    (Y ι).ContOn s (fun t => a.U m t r x) I := /-impl-/
  (h.evol.sol hr hx).cont

theorem solves_U (hr : r ∈ I) (hx : (Y ι).Has s x) :
    a.Solves m I (fun t => a.U m t r x) 0 := /-impl-/
  (h.evol.sol hr hx).prim

theorem U_self (hr : r ∈ I) (hx : (Y ι).Has s x) :
    a.U m r r x = x := /-impl-/
  h.evol.init hr hx

theorem U_U (ht : t ∈ I) (hp : p ∈ I) (hr : r ∈ I) (hx : (Y ι).Has s x) :
    a.U m t p (a.U m p r x) = a.U m t r x := /-impl-/
  h.evol.trans ht hp hr hx

theorem joint_U (hx : (Y ι).Has s x) :
    (Y ι).ContOn s (fun z : ℝ × ℝ => a.U m z.1 z.2 x) (I ×ˢ I) := /-impl-/
  h.evol.joint hx

theorem bar_U (ht : t ∈ I) (hr : r ∈ I) (hx : (Y ι).Has s x) :
    (Y ι).bar (a.U m t r x) = a.U m t r ((Y ι).bar x) := /-impl-/ by
  have e := (h.evol.sol hr hx).bar h.interval (fun _ _ _ _ => bar_gen)
  rw [show (fun t : ℝ => (Y ι).bar ((0 : ℝ → State ι) t)) = 0 from
    funext fun _ => (Y ι).bar_zero] at e
  exact h.evol.eq hr e (by rw [h.evol.init hr hx]) ht

theorem intble_U (ht : t ∈ I) (hf : (Y ι).Intble s f (volume.restrict I)) :
    (Y ι).Intble s (fun r => a.U m t r (f r)) (volume.restrict I) := /-impl-/
  h.evol.intble ht hf

theorem cont_run (hr : r ∈ I) (hx : (Y ι).Has s x)
    (hf : (Y ι).Intble s f (volume.restrict I)) :
    (Y ι).ContOn s (a.run m r x f) I := /-impl-/
  (h.evol.run_sol hr hx hf).cont

theorem solves_run (hr : r ∈ I) (hx : (Y ι).Has s x)
    (hf : (Y ι).Intble s f (volume.restrict I)) :
    a.Solves m I (a.run m r x f) f := /-impl-/
  (h.evol.run_sol hr hx hf).prim

theorem run_initial (hr : r ∈ I) (hx : (Y ι).Has s x) (f : ℝ → State ι) :
    a.run m r x f r = x := /-impl-/
  h.evol.init_run hr hx f

theorem duhamel (hc : (Y ι).ContOn s u I) (hu : a.Solves m I u f)
    (hf : (Y ι).Intble s f (volume.restrict I)) (hr : r ∈ I) (ht : t ∈ I) :
    u t = a.run m r (u r) f t := /-impl-/
  h.evol.duhamel hr hf ⟨hc, hu⟩ rfl ht

theorem run_add (hr : r ∈ I) (ht : t ∈ I) {y : State ι} {g : ℝ → State ι}
    (hx : (Y ι).Has s x) (hy : (Y ι).Has s y)
    (hf : (Y ι).Intble s f (volume.restrict I))
    (hg : (Y ι).Intble s g (volume.restrict I)) :
    a.run m r (x+y) (f+g) t = a.run m r x f t + a.run m r y g t := /-impl-/ by
  have e := (h.evol.run_sol hr hx hf).add (h.evol.run_sol hr hy hg) h.wellPosed
  exact (h.evol.duhamel hr (hf.add hg) e (by
    rw [Pi.add_apply, h.evol.init_run hr hx, h.evol.init_run hr hy]) ht).symm

theorem run_smul (hr : r ∈ I) (ht : t ∈ I) (z : ℂ)
    (hx : (Y ι).Has s x) (hf : (Y ι).Intble s f (volume.restrict I)) :
    a.run m r (z • x) (z • f) t = z • a.run m r x f t := /-impl-/ by
  have e := (h.evol.run_sol hr hx hf).smul z h.wellPosed
  exact (h.evol.duhamel hr (hf.smul z) e
    (by rw [Pi.smul_apply, h.evol.init_run hr hx]) ht).symm

theorem bar_run (hr : r ∈ I) (ht : t ∈ I)
    (hx : (Y ι).Has s x) (hf : (Y ι).Intble s f (volume.restrict I)) :
    (Y ι).bar (a.run m r x f t) =
      a.run m r ((Y ι).bar x) (fun p => (Y ι).bar (f p)) t := /-impl-/ by
  have e := (h.evol.run_sol hr hx hf).bar h.interval (fun _ _ _ _ => bar_gen)
  exact h.evol.duhamel hr hf.bar e (by rw [h.evol.init_run hr hx]) ht

end Valid

theorem run_zero (h : a.Valid m I s) (hr : r ∈ I) (ht : t ∈ I) (x : State ι) :
    a.run m r x 0 t = a.U m t r x := /-impl-/ by
  have hx := (Y ι).has_zero s
  have e := h.duhamel (h.cont_U hr hx) (h.solves_U hr hx)
    ((Y ι).intble_zero s _) hr ht
  rw [h.U_self hr hx, run, eq_comm, add_eq_left] at e
  rw [run, e, add_zero]

theorem run_congr (x : State ι) {f g : ℝ → State ι}
    (h : f =ᵐ[volume.restrict (uIcc r t)] g) :
    a.run m r x f t = a.run m r x g t := /-impl-/ by
  exact congrArg (_ + ·) ((Y ι).intv_congr (h.mono fun _ he => congrArg _ he))

/-! ## Quantitative estimates -/

variable (ι)

/-- Para propagator estimate at every level. -/
theorem op_U_para (s : ℝ) :
    ∃ n : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ {c b} {a : LinearEq ι} {I M},
      OrdConnected I → IsCompact I → a.Low I M → ∀ {t}, t ∈ I → ∀ {r}, r ∈ I →
      let L := C * (.para c b : Mode).cost n ^ n * M ^ 100
      (Y ι).Op s (Y ι) s (a.U (.para c b) t r) (L * Real.exp (L * |t - r|)) := /-impl-/ by
  obtain ⟨n, C, hC, e⟩ := grow_para ι s
  refine ⟨n, C, hC, ?_⟩
  intro c b a I M ho hi h t ht r hr L
  refine (h.bounds_para ho hi c b s).valid.evol.op_growth ((e c b ho hi h).mono ?_) ht hr
  have := (Mode.para c b).one_le_cost n
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) (by positivity)

/-- Estimate for the original wave at low levels. -/
theorem op_U_low (s : ℝ) (hl : -1 ≤ s) (hu : s ≤ 6) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : LinearEq ι} {I M},
      OrdConnected I → IsCompact I → a.Low I M → ∀ {t}, t ∈ I → ∀ {r}, r ∈ I →
      let L := C * M ^ 100
      (Y ι).Op s (Y ι) s (a.U .raw t r) (L * Real.exp (L * |t - r|)) := /-impl-/ by
  obtain ⟨C, hC, e⟩ := grow_low ι s hl hu
  refine ⟨C, hC, ?_⟩
  intro a I M ho hi h t ht r hr L
  refine (h.bounds ho hi .raw hl hu).valid.evol.op_growth ((e ho hi h).mono ?_) ht hr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide)) (by positivity)

/-- Tame bound. -/
theorem bd_U_raw (s : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : LinearEq ι} {I M N}, a.Bounds .raw I s M N →
      ∀ {t}, t ∈ I → ∀ {r}, r ∈ I →
      ∀ {x R P}, (Y ι).Bd s x R → (Y ι).Bd (min 5 s) x P →
      let L := C * M ^ 100
      (Y ι).Bd s (a.U .raw t r x)
        (L * Real.exp (L * |t-r|) * (R + |t-r| * N * P)) := /-impl-/ by
  rcases le_total 6 s with hu | hu
  · rw [min_eq_left (show 5 ≤ s by linarith)]
    exact tame ι s hu
  by_cases hl : -1 ≤ s
  · obtain ⟨C, hC, e⟩ := op_U_low ι s hl hu
    refine ⟨C, hC, ?_⟩
    intro a I M N h t ht r hr x R P hx hp L
    have op := e h.interval h.compact h.low ht hr
    exact (op.bd hx).mono (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (abs_nonneg _) h.nonneg) hp.nonneg))
      op.nonneg)
  · exact ⟨1, le_rfl, fun h => (hl (h.level rfl)).elim⟩

-- begin internal

open Real (exp)

-- Avoid trying MulLeftMono ℝ etc.

attribute [local gcongr high + 1] mul_le_mul mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right

private theorem tame_mono {L T d R N P : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hd : 0 ≤ d) (ht : d ≤ T) (hr : 0 ≤ R) (hp : 0 ≤ P) :
    L * exp (L*d) * (R + d*N*P) ≤ L * exp (L*T) * (R + T*N*P) := by
  gcongr

-- end internal

theorem bd_run_raw (s : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a : LinearEq ι} {I M N}, a.Bounds .raw I s M N →
      ∀ {t}, t ∈ I → ∀ {r}, r ∈ I →
      ∀ {x R P}, (Y ι).Bd s x R → (Y ι).Bd (min 5 s) x P →
      ∀ {f F B}, (Y ι).Mass s f (volume.restrict (uIcc r t)) F →
      (Y ι).Mass (min 5 s) f (volume.restrict (uIcc r t)) B →
      let L := C * M ^ 100
      (Y ι).Bd s (a.run .raw r x f t)
        (L * Real.exp (L * |t-r|) * (R+F + |t-r| * N * (P+B))) := /-impl-/ by
  obtain ⟨C, hC, e⟩ := bd_U_raw ι s
  refine ⟨C, hC, ?_⟩
  intro a I M N h t ht r hr x R P hx hp f F B hF hB L
  let K := L * Real.exp (L * |t-r|)
  let D := |t-r| * N
  have hD : 0 ≤ D := mul_nonneg (abs_nonneg _) h.nonneg
  have hL : 0 ≤ L := mul_nonneg (zero_le_one.trans hC) (by positivity)
  have sub := h.interval.uIcc_subset hr ht
  suffices hm : (Y ι).Mass s (fun p => a.U .raw t p (f p))
      (volume.restrict (uIcc r t)) (K * (F + D * B)) by
    refine ((e h ht hr hx hp).add hm.intv_bd).mono ?_
    rw [← mul_add, add_add_add_comm, ← mul_add]
  have hi := (h.valid.evol.back ht).intble measurableSet_uIcc sub hF.intble
  have hs := hF.intble.int
  have hg := hB.intble.int.const_mul D
  refine (hi.mble.mass ((hs.add hg).const_mul K) ?_).mono ?_
  · filter_upwards [hF.intble.ae, hB.intble.ae, ae_restrict_mem measurableSet_uIcc]
      with p hu hv hp
    exact (e h ht (sub hp) hu.bd hv.bd).norm_le.trans
      (tame_mono hL h.nonneg (abs_nonneg _) (abs_sub_right_of_mem_uIcc hp)
        hu.bd.nonneg hv.bd.nonneg)
  · rw [integral_const_mul, integral_add' hs hg, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add hF.bound (mul_le_mul_of_nonneg_left hB.bound hD))
      (mul_nonneg hL (Real.exp_pos _).le)

variable {ι} in
theorem Valid.bd_run (h : a.Valid m I s) (hr : r ∈ I) (ht : t ∈ I) {R F C : ℝ}
    (hC : ∀ p ∈ uIcc r t, (Y ι).Op s (Y ι) s (a.U m t p) C)
    (hx : (Y ι).Bd s x R)
    (hf : (Y ι).Mass s f (volume.restrict (uIcc r t)) F) :
    (Y ι).Bd s (a.run m r x f t) (C * (R+F)) := /-impl-/
  h.evol.bd_run hr ht hC hx hf

/-- Uniform propagator bound (for either equation) given a bound on the mode cost,
coefficient budgets and elapsed time. -/
lemma uniform_U (s : ℝ) :
    ∃ n, ∀ M N T B, ∃ C > (0 : ℝ), ∀ {a : LinearEq ι} {m I},
      a.Bounds m I s M N → m.cost n ≤ B →
      ∀ {t}, t ∈ I → ∀ {r}, r ∈ I → |t-r| ≤ T →
      (Y ι).Op s (Y ι) s (a.U m t r) C := /-impl-/ by
  obtain ⟨n, P, hP, ep⟩ := grow_para ι s
  obtain ⟨R, hR, er⟩ := bd_U_raw ι s
  refine ⟨n, fun M N T B => ?_⟩
  let Lp := P * B^n * M^11
  let Lr := R * M^100
  obtain ⟨C, cp, cp', cr⟩ : ∃ C > (0 : ℝ), Lp*exp (Lp*T) ≤ C ∧
      Lr*exp (Lr*T) * (1 + T*N) ≤ C :=
    ⟨max 1 (max _ _), one_pos.trans_le (le_max_left ..), le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_right ..)⟩
  refine ⟨C, cp, ?_⟩
  intro a m I ha hb t ht r hr hT
  cases m with
  | para c b =>
    have g := (ep c b ha.interval ha.compact ha.low).mono (A' := Lp) (by
      have := ha.low.one
      have := (Mode.para c b).one_le_cost n
      unfold Lp; gcongr)
    have := g.pos
    exact (ha.valid.evol.op_growth g ht hr).mono (le_trans (by gcongr) cp')
  | raw =>
    apply ha.valid.evol.op_of_bound ht hr cp.le
    intro x hx
    apply (er ha ht hr hx.bd (hx.bd.lower (min_le_right ..))).norm_le.trans
    have := hx.bd.nonneg
    apply le_trans _ (mul_le_mul_of_nonneg_right cr this)
    rw [mul_assoc _ (1+_), add_mul, one_mul]
    exact tame_mono (by positivity) ha.nonneg (abs_nonneg _) hT this this

lemma uniform_fixed (m : Mode) (s M N T : ℝ) :
    ∃ C > (0 : ℝ), ∀ {a : LinearEq ι} {I},
      a.Bounds m I s M N →
      ∀ {t}, t ∈ I → ∀ {r}, r ∈ I → |t-r| ≤ T →
      (Y ι).Op s (Y ι) s (a.U m t r) C := /-impl-/ by
  obtain ⟨n, e⟩ := uniform_U ι s
  obtain ⟨C, hC, e⟩ := e M N T (m.cost n)
  exact ⟨C, hC, fun h => e h le_rfl⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq
