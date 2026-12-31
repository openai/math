module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Response.Response
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbSound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Tactic.ScopedNS

/-!
# Impulse responses

This proves the solver → impulse-responses map of `Interior.Response`.

As in Vu we get long-time control by solving in a formal germ layer,
then extracting and pasting finite-time responses. Here we directly feed
the calibrated solver a downscaled resolution-limited force pulse. The
weak path regularity postulate suffices: Schwarz gives the quantitative
Lipschitz gain we need, and causality away from the force pulse follows
by testing spike paths. Thus in those steps no linearization circuit
or continuous family of impulse response operators is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Response

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff Topology FastInstances FastInstances.Normed

open scoped Ultra.Grow

open Ultra CPU
open Param (YY)

local notation "X" => V 4
local notation "Field" => X → V 10

lemma zone [Scale] (ok : Scale.Ok) {c t : Hy ℝ} (h : Ev (|t - c| ≤ Real.sqrt L)) :
    Zone c t := by
  constructor
  · have b : Ev (|max (c-t) 0| ≤ Real.sqrt L) := h.mono fun h => by
      rw [abs_of_nonneg (le_max_right ..)]
      rw [abs_sub_comm] at h
      exact max_le ((le_abs_self _).trans h) (Real.sqrt_nonneg _)
    ugrow [b, ok.L_pos, ok.one_strict_L]
  · have b : Ev (|max (t-c) 0| ≤ Real.sqrt L) := h.mono fun h => by
      rw [abs_of_nonneg (le_max_right ..)]
      exact max_le ((le_abs_self _).trans h) (Real.sqrt_nonneg _)
    ugrow [b, ok.L_pos, ok.one_strict_L]

lemma past [Scale] (ok : Scale.Ok) {c t s : Hy ℝ} (hc : Std YY c) (cp : Ev (0 < c))
    (late : Ev (s - t ≤ -c*L ∨ L^4 ≤ s - t)) : ¬Zone s t := by
  intro h
  rcases ev_or.mp late with e|e
  · have r : Ev (c*L ≤ max (t-s) 0) :=
      e.mono fun e => le_max_of_le_left
        (by simpa only [neg_sub, neg_mul, neg_neg] using neg_le_neg e)
    apply h.2
    ugrow [r, ok.L_pos, cp, (hc.map Inv.inv).level_bound]
  · exact h.1 (.of_le (ok.L_pos.mono fun l => pow_nonneg l.le _)
      (e.mono fun h => le_max_of_le_left h))

section
variable [Clock] [ClockOK]

/-- Feed a pulse into the solver's ball. Check the right size near its own
support; then using local clock coherence we have the estimate throughout
the formal chamber (at any time, with any scale). -/
lemma pulse [Scale] {t : Hy ℝ} (ht : Alive t) {g : Hy Field}
    (cd : Ev (ContDiff ℝ ∞ g))
    (supp : Ev (∀ x, g x ≠ 0 → |x 0 - t| ≤ Real.sqrt L))
    {B n : Hy ℕ} (hB : Std YY B) (hn : Std YY n)
    (bg : ∀ k : Hy ℕ, Std YY k → Ev (∀ x, jnorm k g x ≤ (hh^(B+k))⁻¹)) :
    Ch 1 (4*n - B) (hh^(4*n) • g) := by
  let f : Hy Field := hh^(4*n) • g
  let b : Hy ℝ := 4*n - B
  have hb : Std YY b := by unfold b; ustd [hn, hB]
  have der (x : Hy X) (k : Hy ℕ) (hk : Std YY k) :
      ‖iteratedFDeriv ℝ k f x‖ ≲[Budget.level YY] hc (x 0) ^ (b - k) := by
    by_cases h : Ev (|x 0 - t| ≤ Real.sqrt L)
    · have ax := (zone ht.ok h).alive ht
      refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
        (ax.same_rpow (hb.map₂ hk (fun v i => v-i))).2
      filter_upwards [cd, bg k hk, ht.ok.pos] with i c g' p
      apply (iteratedFDeriv_le_jnorm le_rfl).trans
      calc
        jnorm k f x = ‖hh^(4*n)‖ * jnorm k g x :=
          jnorm_const_smul _ (c.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        _ ≤ ‖hh^(4*n)‖ * (hh^(B+k))⁻¹ :=
          mul_le_mul_of_nonneg_left (g' x) (norm_nonneg _)

        _ = hh ^ (b-k) := by
          have r : b-k = ((4*n : ℕ) : ℝ) - ((B+k : ℕ) : ℝ) := by
            unfold b; push_cast; exact sub_sub ..
          rw [r, Real.rpow_sub p, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv,
            Real.norm_eq_abs, abs_of_pos (pow_pos p _)]
    · have z : Ev (‖iteratedFDeriv ℝ k f x‖ = 0) := by
        filter_upwards [ev_not.mpr h, supp] with i no s
        have cont : Continuous (fun y : X => |y 0 - t|) :=
          ((continuous_apply _).sub continuous_const).abs
        have zero : f =ᶠ[𝓝 x] 0 := by
          filter_upwards [cont.continuousAt.eventually (lt_mem_nhds (not_le.mp no))] with y hy
          have gy : g y = 0 := by_contra fun h => hy.not_ge (s y h)
          change (_ : ℝ) • g y = 0
          rw [gy, smul_zero]
        rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds]
        simp
      ugrow [z]
  have cf : Ev (ContDiff ℝ ∞ f) := cd.mono fun c => contDiff_const.smul c
  refine Ch.mk cf ?_
  intro _ x hx k hk
  refine ⟨cf.mono fun c => c.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  intro j h
  have sj := hk.of_le h
  simp only [mul_one]
  exact ((der x j sj).trans (hx.alive.same_rpow (hb.map₂ sj (fun v i => v-i))).1).mono
    level_le_sub

/-- Spike path gives negligible response off the zone. -/
lemma off [Scale] {S : Hy ((Field) → Field)} {a d : Hy ℝ} (ha : Std YY a)
    (hd : Std YY d) {f : Hy Field} (hf : Ch 1 a f) (h : Ch 1 d (S f - S 0))
    {x : Hy X} (hx : InCh x)
    (path : ∀ z : Hy (ℝ → Field), (∀ t : Hy ℝ, Lim t → Ch 1 a (z t)) →
      ChPath (x 0) z → ChPath (x 0) (fun t => S (z t)))
    (zero : ∀ z : Hy X, Zone (x 0) (z 0) → Ev (f z = 0))
    {j : Hy ℕ} (hj : Std YY j) :
    jnorm j (S f - S 0) x ≺[powb] 1 := by
  let := hx.alive.ok.fact
  refine scaleOk.negl_iff.mpr fun b hb => (Jet.zero_iff.mp ?_).bound
  refine jet_negl hj (.const 1) hd
    (fun y m => h.typed (hx.mic m) _ (hj.map _)) ?_ hb
  intro y m
  have hf0 : Ch 1 a (fun [UIdx] => (0 : Field)) := .zero
  refine ChPath.causal (c := x 0) (f := f) ha hf0 (fun w => S w y) ?_ ?_
  · intro z hz pz
    exact path z (fun t ht => (hz t ht).elim hf.congr hf0.congr) pz y (hx.mic m)
      ((Zone.refl scaleOk _).mic scaleOk m.time)
  · intro z _ zz
    have e : Ev (‖f z - (0 : Field) z‖ = 0) :=
      (zero z zz).mono fun h => by rw [h, Pi.zero_apply, sub_self, norm_zero]
    ugrow [e]

end

public theorem response : API where
  drivable A S a ha bound solved path := by
    intro _ t ht g cd supp bg j N hj hN
    let := ht.ok.fact
    obtain ⟨B, hB, bg⟩ := bg
    -- Degree to pay for the jet, solver cost and one unit of margin
    let n : Hy ℕ := max N ⌈B + a + j + 1⌉₊
    have hn : Std YY n := by unfold n; ustd [hN, hB, ha, hj]
    let f : Hy Field := hh^(4*n) • g
    let d : Hy ℝ := 3*n + 1 + j
    have hd : Std YY d := by unfold d; ustd [hn, hj]
    have small : Ch 1 (a + d) f :=
      (pulse ht cd supp hB hn bg).mono_cost (.of_forall (by
        intro
        have e : B + a + j + 1 ≤ n :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
        unfold d
        linarith only [e]))
    have hf : Ch 1 a f :=
      small.mono_cost (.of_forall (le_add_of_nonneg_right (by unfold d; positivity)))
    have sound := Ch.sound (E := V 10) (.of_forall zero_le_one)
    have h : Ch 1 d (S f - S 0) := by
      simpa only [zero_add] using
        sound.schwarz sound S ha (.const 0) bound path hd hf (y := 0) .zero
          (by simpa only [sub_zero] using small)

    refine ⟨n, hn, .of_forall (le_max_left ..), S f, ?_⟩
    intro x shift hx
    have hx : InCh x := ⟨ht.shift shift, 0.132, .const _,
      hx.mono fun h => ⟨by norm_num [Rcpu], h⟩⟩
    refine ⟨ev_and.mpr ⟨(bound f hf).1.mono fun c => c.contDiffAt, ?_⟩,
      (solved f hf).now x hx j hj, ?_⟩
    · have jb : jnorm j (S f - S 0) x ≲[sub] hh ^ (((3*n : ℕ) : ℝ)+1) :=
        (Jet.zero_iff.mp ((h.typed hx j hj).mono_each (.of_forall (by
          intro _ i hi
          unfold d
          push_cast
          rw [mul_zero, mul_one, sub_zero, le_sub_iff_add_le]
          exact add_le_add_right (Nat.cast_le.mpr hi) _)))).bound
      have r : Ev (jnorm j (S f - S 0) x ≤ hh ^ ((3*n : ℕ) : ℝ)) := by
        ugrow [jb, scaleOk.strict, scaleOk.pos]
      simpa only [Real.rpow_natCast] using r
    · intro c hc cp late
      refine off ha hd hf h hx (path _ hx.alive) ?_ hj
      intro z zz
      have no : ¬ Ev (|t - z 0| ≤ Real.sqrt L) := fun ez =>
        past scaleOk hc cp late (zz.trans (zone scaleOk ez))
      filter_upwards [supp, ev_not.mpr no] with i s no
      rw [abs_sub_comm] at no
      have gz : g z = 0 := by_contra fun h => no (s z h)
      change (_ : ℝ) • g z = _
      rw [gz, smul_zero]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.Response.response

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Response
