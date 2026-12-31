module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Signal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio.PulseCore -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Single pulses [V] F2

* Word profiles and pulses: algebra, support, regularity (`pulse_reg`).
* `echo` action on profiles; `copies` for period multiplication.
* `single_law`: letter rules and transport for a single pulse.

PulseCore has the main machinery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped EO

open Radio -- internal

open Set Filter Topology Cyl Wedge

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : P} {x : X 3} {c : Config} {v : Rates} {φ ψ : Profile} {k : ℕ∞}

namespace Word

variable (w : Word)

theorem profile_add (hf : COn (w.need c) φ univ) (hg : COn (w.need c) ψ univ) :
    w.profile c (φ + ψ) = w.profile c φ + w.profile c ψ := /-impl-/ by
  simpa using (grade_word 0 c w).linear hf hg 1 1

theorem profile_smul (hf : COn (w.need c) φ univ) (r : ℝ) :
    w.profile c (r • φ) = r • w.profile c φ := /-impl-/ by
  simpa using (grade_word 0 c w).linear hf hf r 0

theorem profile_zero (c : Config) : w.profile c 0 = 0 := /-impl-/ by
  have hf : COn (w.need c) (0 : Profile) univ := fun _ _ => contDiffAt_const
  simpa using w.profile_smul hf 0

theorem profile_congr (e : φ =ᶠ[𝓝 x] ψ) : w.profile c φ =ᶠ[𝓝 x] w.profile c ψ := /-impl-/
  (grade_word 0 c w).congr e

theorem profile_tsupport : tsupport (w.profile c φ) ⊆ tsupport φ := /-impl-/ by
  intro x hx
  by_contra h
  have e : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have e' := w.profile_congr (c := c) e
  rw [profile_zero] at e'
  exact notMem_tsupport_iff_eventuallyEq.mpr e' hx

theorem profile_reg {F : P → Profile}
    (hf : CAt (k + w.need c) (fun z : P × X 3 => F z.1 z.2) (p, x)) :
    CAt k (fun z : P × X 3 => w.profile c (F z.1) z.2) (p, x) := /-impl-/
  (grade_word 0 c w).joint hf

theorem profile_mul (i : Fin 3) :
    Word.profile (.mul i :: w) c φ x = x i • w.profile c φ x := /-impl-/ by
  change x i • w.profile c φ x - (if i = 0 then ((0 : ℕ) : ℝ) • _ else 0) = _
  simp

theorem profile_diff (i : Fin 3) :
    Word.profile (.diff i :: w) c φ = pd i (w.profile c φ) := /-impl-/
  rfl

/-- Primitive letter rule in the remaining moment budget. -/
theorem profile_prim (hw : w.cost < c.moments)
    (hf : COn (1 + (w.need c : ℕ∞)) φ univ) :
    pd 0 (Word.profile (.prim :: w) c φ) = w.profile c φ := /-impl-/
  pd_line w 0 (by simpa) hf

/-- Covariance under dilation. -/
theorem profile_echo
    (hf : COn (w.need c) φ univ) (s : ℝ) :
    w.profile c (echo c v s φ) =
      evolve v (m v + w.gain v) s (w.profile c φ) := /-impl-/ by
  rw [echo, (grade_word v c w).evolve_comm hf]
  congr 1
  ring

theorem gain_lower (hv : Good c v) : -(w.order : ℝ) ≤ w.gain v := /-impl-/ by
  induction w with
  | nil => simp [order, gain]
  | cons a w ih =>
    have ha : -(a.order : ℝ) ≤ a.gain v := by
      cases a with
      | mul i =>
        simp only [Letter.order, Letter.gain, Nat.cast_zero, neg_zero]
        exact (hv.weights.wt_mem i).1.le
      | diff i =>
        simp only [Letter.order, Letter.gain, Nat.cast_one]
        exact neg_le_neg (hv.weights.wt_mem i).2
      | prim => simp [Letter.order, Letter.gain]
    change -((a.order + Word.order w : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, neg_add]
    exact add_le_add ha ih

end Word

variable {w : Word} {s t : ℝ}

/-- Vanishing outside the transported support. -/
theorem pulse_eq_zero (hx : locate v t x ∉ tsupport φ) :
    pulse c v φ w t x = 0 := /-impl-/ by
  have h : w.profile c φ (locate v t x) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hx (w.profile_tsupport h))
  unfold locate at h
  rw [pulse, evolve_eq, h, map_zero]

theorem pulse_zero : pulse c v 0 w t x = 0 := /-impl-/ by
  rw [pulse, evolve_eq, Word.profile_zero, Pi.zero_apply, map_zero]

theorem pulse_add (hf : COn (w.need c) φ univ) (hg : COn (w.need c) ψ univ) :
    pulse c v (φ + ψ) w t x = pulse c v φ w t x + pulse c v ψ w t x := /-impl-/ by
  simp only [pulse, evolve_eq, w.profile_add hf hg, Pi.add_apply, map_add]

theorem pulse_smul (hf : COn (w.need c) φ univ) (r : ℝ) :
    pulse c v (r • φ) w t x = r • pulse c v φ w t x := /-impl-/ by
  simp only [pulse, evolve_eq, w.profile_smul hf, Pi.smul_apply, map_smul]

/-- Echo on profile implements a shift of pulse time. -/
theorem pulse_echo (hf : COn (w.need c) φ univ) :
    pulse c v (echo c v s φ) w t x = pulse c v φ w (t + s) x := /-impl-/ by
  simp only [pulse, w.profile_echo hf, evolve_evolve]

theorem echo_zero : echo c v s 0 = 0 := /-impl-/ by
  funext x
  rw [echo, evolve_eq, Pi.zero_apply, map_zero]
  rfl

theorem echo_add : echo c v s (φ + ψ) = echo c v s φ + echo c v s ψ := /-impl-/ by
  funext x
  simp only [Pi.add_apply, echo, evolve_eq, map_add]

theorem echo_smul (r : ℝ) : echo c v s (r • φ) = r • echo c v s φ := /-impl-/ by
  funext x
  simp only [Pi.smul_apply, echo, evolve_eq, map_smul]

theorem echo_self : echo c v 0 φ = φ := /-impl-/ by
  funext x
  rw [echo, evolve_eq, mul_zero, Real.exp_zero, inv_one, dil_one, lift_self]

theorem echo_echo : echo c v t (echo c v s φ) = echo c v (t + s) φ := /-impl-/
  evolve_evolve

theorem echo_tsupport (hx : x ∈ tsupport (echo c v s φ)) :
    dil v (Real.exp (v.κ * s))⁻¹ x ∈ tsupport φ := /-impl-/ by
  by_contra h
  have he := (dil_reg _ _ _).continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp h)
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  filter_upwards [he] with y hy
  rw [echo, evolve_eq, hy, Pi.zero_apply, map_zero]
  rfl

theorem copies_add (L : ℝ) (n : ℕ) :
    copies c v L n (φ + ψ) = copies c v L n φ + copies c v L n ψ := /-impl-/ by
  simp only [copies, echo_add, Finset.sum_add_distrib]

theorem copies_smul (L : ℝ) (n : ℕ) (r : ℝ) :
    copies c v L n (r • φ) = r • copies c v L n φ := /-impl-/ by
  simp only [copies, echo_smul, Finset.smul_sum]

theorem Valid.echo (h : Valid φ) (c : Config) (v : Rates) (s : ℝ) :
    Valid (Source.echo c v s φ) := /-impl-/ by
  let d := Real.exp (v.κ * s)
  have hd : 0 < d := Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    unfold Source.echo
    rw [show evolve v _ s φ = _ from funext (fun x => evolve_eq _ _)]
    exact ((dil_reg v d⁻¹ x).thenPost (h.reg _)).clm _
  · have hc : IsCompact (dil v d '' tsupport φ) := h.compact.image
      (continuous_iff_continuousAt.mpr fun y => (dil_reg _ _ y).continuousAt)
    exact hc.of_isClosed_subset (isClosed_tsupport _) (fun x hx =>
      ⟨_, echo_tsupport hx, dil_dil_inv hd⟩)
  · intro x hx e
    apply h.offAxis _ (echo_tsupport hx)
    rw [tail_dil, e, adil_zero]

theorem Valid.copies (h : Valid φ) (c : Config) (v : Rates) (L : ℝ) (n : ℕ) :
    Valid (Source.copies c v L n φ) := /-impl-/
  Valid.sum (fun _ _ => h.echo _ _ _)

section

variable {v : P → Rates} {t : P → ℝ} {x : P → X 3} {φ : P → Profile}
  (hn : (v p).κ ≠ 0)
  (hv : CAt k v p) (ht : CAt k t p) (hx : CAt k x p)

include hn hv ht hx

theorem locate_reg : CAt k (fun q => locate (v q) (t q) (x q)) p := /-impl-/
  remap_reg hn hv ht (hx.sub contDiffAt_const)

/-- Joint regularity. Need input profile regularity only at the
corresponding comoving point, to order increased by the word requirement. -/
theorem pulse_reg
    (hf : CAt (k + w.need c) (fun z : P × X 3 => φ z.1 z.2)
      (p, locate (v p) (t p) (x p))) :
    CAt k (fun q => pulse c (v q) (φ q) w (t q) (x q)) p := /-impl-/ by
  have hy := locate_reg hn hv ht hx
  have hr := hv.thenPost (((Weight.m.add (Weight.gain w)).smooth _ hn).lower le_top)
  simp only [pulse, evolve_eq]
  exact (lift_reg hv hr ht).clm_apply
    (CAt.thenPost (contDiffAt_id.prodMk hy) (w.profile_reg hf))

theorem echo_reg
    (hf : CAt k (fun z : P × X 3 => φ z.1 z.2)
      (p, dil (v p) (Real.exp ((v p).κ * t p))⁻¹ (x p))) :
    CAt k (fun q => echo c (v q) (t q) (φ q) (x q)) p := /-impl-/ by
  have hr := (hv.thenPost ((Weight.m.smooth _ hn).lower le_top)).add
    (CAt.const (c.moments : ℝ))
  simp only [echo, evolve_eq]
  exact (lift_reg hv hr ht).clm_apply
    (CAt.thenPost (contDiffAt_id.prodMk (remap_reg hn hv ht hx)) hf)

end

/-- Signal law (`carry` / letter rules / regularity) for one pulse. -/
theorem single_law (hv : Good c v) (hf : COn c.W φ univ) (s : ℝ) (x : X 4) :
    Signal.Law c v (single c v φ s) x := /-impl-/ by
  have hk := hv.pos.ne'
  have reg {w : Word} (hw : w.Small c) : CAt 2 (single c v φ s w) x := by
    unfold single
    apply pulse_reg hk contDiffAt_const
      ((contDiffAt_apply _ _ 0 _).sub contDiffAt_const)
      X.contDiff_tail.contDiffAt
    exact CAt.thenPost contDiffAt_snd ((hf _ trivial).lower (need_small hv hw))
  have hd {w : Word} (hw : w.Small c) : Differentiable ℝ (w.profile c φ) :=
    (grade_word v c w).diff_of
      (hf.lower (by have := need_small hv hw; enat_omega))
  refine ⟨reg, ?_, ?_, ?_, fun hw => carry_single hk ((reg hw).diff (by decide))⟩
  · intro i w _
    simp only [single, pulse, gain_cons, Letter.gain]
    have e : Word.profile (.mul i :: w) c φ = fun y => y i • Word.profile w c φ y :=
      funext (fun _ => Word.profile_mul ..)
    rw [e, add_comm (Wedge.wt v i), ← add_assoc, ← mul_evolve]
  · intro i w hw
    have ht := small_tail hw
    rw [pd_single i ((reg ht).diff (by decide)) (hd ht)]
    rw [single, pulse, Word.profile_diff, gain_cons, Letter.gain,
      add_comm (-(Wedge.wt v i)), ← add_assoc, sub_eq_add_neg]
  · intro w hw
    have ht := small_tail hw
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      pd_single _ ((reg hw).diff (by decide)) (hd hw)]
    have hi : Word.cost w < c.moments := by
      have := ht.1; have := d_pos hv; unfold Config.moments; omega
    rw [Word.profile_prim _ hi (hf.lower (by have := need_small hv ht; enat_omega)),
      gain_cons, Letter.gain, wt_zero, add_comm 1, ← add_assoc, add_sub_cancel_right]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
