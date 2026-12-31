module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.FourthTameDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Pointwise tame algebra

Chain/product rules for scale estimates with smoothness.
The `est` tactic can synthesize a size at fixed cap for algebraic expressions.

For composition `g(f y)`, the right condition on the inner map only
bounds derivatives, not values. Use `Tame.comp` with `Scale.Wander`
(work with these via `Gauge.Drift` in Fifth.PowerSym).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame

set_option autoImplicit false

public section
noncomputable section

open scoped Est
attribute [estimate f +σ -c] Tame

open Filter Topology

variable {E F G H ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {K : Scale} {x : ℋ E} {σ τ a b : ℝ} {f g : ℋ (E → F)}

theorem val (hf : K.Tame x σ a f) : K.Bd a (f x) := hf.sym.kval

theorem mono (hf : K.Tame x σ a f) (h : a ≤ b) : K.Tame x σ b f :=
  ⟨hf.smooth, hf.sym.kmono h⟩

theorem cap (hf : K.Tame x σ a f) (h : σ ≤ τ) : K.Tame x τ a f :=
  ⟨hf.smooth, hf.sym.kcost h⟩

@[est_weaken]
theorem weaken (hf : K.Tame x σ a f) (h : σ ≤ τ) (hab : a ≤ b) : K.Tame x τ b f :=
  (hf.cap h).mono hab

theorem congr (hf : K.Tame x σ a f) (he : Ev (g =ᶠ[𝓝 x] f)) : K.Tame x σ a g :=
  ⟨(hf.smooth.and he).mono (fun h => h.1.congr h.2), hf.sym.congr he⟩

theorem bound (hf : K.Tame x σ a f) (w : List ι) :
    K.Bd (a + σ * w.length) (pds w f x) :=
  hf.sym.kword w

theorem of_bound (hs : Ev (CAt ⊤ f x))
    (hb : ∀ w : List ι, K.Bd (a + σ * w.length) (pds w f x)) : K.Tame x σ a f :=
  ⟨hs, Gauge.Sym.kmk (.of_ev hs) hb⟩

theorem of_pd (hs : Ev (CAt ⊤ f x)) (hv : K.Bd a (f x))
    (hd : ∀ i, K.Sym σ (a + σ) (pd i f) x) : K.Tame x σ a f :=
  ⟨hs, (Gauge.Drift.kof_pd (.of_ev hs) hd).ksym hv⟩

@[est] theorem pd (hf : K.Tame x σ a f) (i : ι) :
    K.Tame x σ (a + σ) (pd i f) :=
  ⟨hf.smooth.mono (fun h => h.pd i le_top), hf.sym.kpd i⟩

@[est] theorem pds (hf : K.Tame x σ a f) (w : List ι) :
    K.Tame x σ (a + σ * w.length) (pds w f) :=
  ⟨hf.smooth.mono (fun h => h.pds w le_top), hf.sym.kpds w⟩

@[est low] theorem const {z : ℋ F} (hz : K.Bd a z) : K.Tame x σ a (fun _ => z) :=
  ⟨Ev.all contDiffAt_const, .kconst hz⟩

@[est 1010] theorem fixed (z : F) : K.Tame x σ 0 (fun _ => z) :=
  const (K.const_bd z)

theorem zero : K.Tame x σ a (fun _ => (0 : F)) := const .zero

theorem of_zero (he : Ev (f =ᶠ[𝓝 x] 0)) : K.Tame x σ a f :=
  zero.congr he

@[est] theorem neg (hf : K.Tame x σ a f) : K.Tame x σ a (fun y => -f y) :=
  ⟨hf.smooth.mono (fun h => h.neg), hf.sym.neg⟩

theorem add (hf : K.Tame x σ a f) (hg : K.Tame x σ a g) :
    K.Tame x σ a (fun y => f y + g y) :=
  ⟨(hf.smooth.and hg.smooth).mono (fun h => h.1.add h.2), hf.sym.add hg.sym⟩

theorem sub (hf : K.Tame x σ a f) (hg : K.Tame x σ a g) :
    K.Tame x σ a (fun y => f y - g y) :=
  ⟨(hf.smooth.and hg.smooth).mono (fun h => h.1.sub h.2), hf.sym.sub hg.sym⟩

@[est] theorem add_max (hf : K.Tame x σ a f) (hg : K.Tame x σ b g) :
    K.Tame x σ (max a b) (fun y => f y + g y) :=
  (hf.mono (le_max_left ..)).add (hg.mono (le_max_right ..))

@[est] theorem sub_max (hf : K.Tame x σ a f) (hg : K.Tame x σ b g) :
    K.Tame x σ (max a b) (fun y => f y - g y) :=
  (hf.mono (le_max_left ..)).sub (hg.mono (le_max_right ..))

@[est] theorem sum (s : Finset κ) {f : ℋ (κ → E → F)}
    (hf : ∀ j ∈ s, K.Tame x σ a (f j)) :
    K.Tame x σ a (fun y => ∑ j ∈ s, f j y) := by
  simpa only [Finset.sum_fn] using seq_sum_induction (f := f) (K.Tame x σ a) add zero hf

@[est 1005] theorem clm (hf : K.Tame x σ a f) (L : F →L[ℝ] G) :
    K.Tame x σ a (fun y => L (f y)) :=
  ⟨hf.smooth.mono (fun h => h.clm L), hf.sym.clm L⟩

theorem map {L : ℋ (F →L[ℝ] G)} (hf : K.Tame x σ b f) (hL : K.Bd a L) :
    K.Tame x σ (a + b) (fun y => L (f y)) :=
  ⟨hf.smooth.mono (fun h => h.clm L), hf.sym.kmap hL⟩

theorem bilinear {g : ℋ (E → G)} (hf : K.Tame x σ a f) (hg : K.Tame x σ b g)
    (B : F →L[ℝ] G →L[ℝ] H) :
    K.Tame x σ (a + b) (fun y => B (f y) (g y)) :=
  ⟨(hf.smooth.and hg.smooth).mono (fun h => (h.1.clm B).clm_apply h.2),
    hf.sym.kbilinear hg.sym B⟩

@[est] theorem eval {f : ℋ (E → F →L[ℝ] G)} (hf : K.Tame x σ a f) (hg : K.Tame x σ b g) :
    K.Tame x σ (a + b) (fun y => f y (g y)) :=
  hf.bilinear hg (.id ..)

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {f : ℋ (E → A)}

@[est] theorem smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (hf : K.Tame x σ a f) (hg : K.Tame x σ b g) :
    K.Tame x σ (a + b) (fun y => f y • g y) :=
  hf.bilinear hg (.lsmul ℝ A)

@[est] theorem mul {g : ℋ (E → A)} (hf : K.Tame x σ a f) (hg : K.Tame x σ b g) :
    K.Tame x σ (a + b) (fun y => f y * g y) :=
  hf.bilinear hg (.mul ℝ A)

@[est] theorem pow (hf : K.Tame x σ a f) (n : ℕ) :
    K.Tame x σ (a * n) (fun y => f y ^ n) := by
  induction n with
  | zero => simp only [Nat.cast_zero, mul_zero, pow_zero]; exact fixed 1
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hf

end

section
variable {A : Type} [NormedField A] [NormedAlgebra ℝ A] {f : ℋ (E → A)}

@[est 1005] theorem div_fixed (hf : K.Tame x σ a f) (z : A) :
    K.Tame x σ a (fun y => f y / z) := by
  simp only [div_eq_mul_inv]
  exact (hf.mul (fixed z⁻¹)).mono (add_zero a).le

variable [FiniteDimensional ℝ A]

@[est] theorem inv (hf : K.Tame x σ a f) (h : K.Lo a (f x)) :
    K.Tame x σ (-a) (fun y => (f y)⁻¹) := by
  refine ⟨(hf.smooth.and h.ne_zero).mono (fun h => h.1.inv h.2), ?_⟩
  exact (hf.sym.inv h.dom h.ne_zero).mono (K.pow_mag a).lo.inv.dom

@[est] theorem div {g : ℋ (E → A)}
    (hf : K.Tame x σ a f) (hg : K.Tame x σ b g) (h : K.Lo b (g x)) :
    K.Tame x σ (a - b) (fun y => f y / g y) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul (hg.inv h)
end

theorem prodMk {g : ℋ (E → G)} (hf : K.Tame x σ a f) (hg : K.Tame x σ a g) :
    K.Tame x σ a (fun y => (f y, g y)) :=
  ⟨(hf.smooth.and hg.smooth).mono (fun h => h.1.prodMk h.2), hf.sym.prodMk hg.sym⟩

@[est] theorem prodMk_max {g : ℋ (E → G)} (hf : K.Tame x σ a f) (hg : K.Tame x σ b g) :
    K.Tame x σ (max a b) (fun y => (f y, g y)) :=
  (hf.mono (le_max_left ..)).prodMk (hg.mono (le_max_right ..))

@[est] theorem fst {f : ℋ (E → F × G)} (hf : K.Tame x σ a f) :
    K.Tame x σ a (fun y => (f y).1) :=
  hf.clm (.fst ℝ F G)

@[est] theorem snd {f : ℋ (E → F × G)} (hf : K.Tame x σ a f) :
    K.Tame x σ a (fun y => (f y).2) :=
  hf.clm (.snd ℝ F G)

@[est] theorem ofReal {f : ℋ (E → ℝ)} (hf : K.Tame x σ a f) :
    K.Tame x σ a (fun y => (f y : ℂ)) :=
  hf.clm Complex.ofRealCLM

section
variable {f : ℋ (E → ℂ)}

@[est] theorem re (hf : K.Tame x σ a f) : K.Tame x σ a (fun y => (f y).re) :=
  hf.clm Complex.reCLM

@[est] theorem im (hf : K.Tame x σ a f) : K.Tame x σ a (fun y => (f y).im) :=
  hf.clm Complex.imCLM

open scoped ComplexConjugate in
@[est] theorem conjC (hf : K.Tame x σ a f) : K.Tame x σ a (fun y => conj (f y)) :=
  hf.clm Complex.conjCLE.toContinuousLinearMap

end

section
variable [Fintype κ] {f : ℋ (E → κ → F)}

@[est 10] theorem apply (hf : K.Tame x σ a f) (j : κ) :
    K.Tame x σ a (fun y => f y j) :=
  hf.clm (.proj j)

theorem pi (hf : ∀ j, K.Tame x σ a (fun y => f y j)) : K.Tame x σ a f := by
  refine ⟨?_, Gauge.Sym.pi (fun j => (hf j).sym)⟩
  have h : Ev (∀ j, CAt ⊤ (fun y => f y j) x) :=
    eventually_all.mpr fun j => (hf j).smooth
  exact h.mono fun hi => CAt.pi_iff.mpr hi

@[est 1007] theorem mkPi {f : ℋ (κ → E → F)} (hf : ∀ j, K.Tame x σ a (f j)) :
    K.Tame x σ a (fun y j => f j y) :=
  pi hf

end

section
variable {n : ℕ}

theorem finCons {g : ℋ (E → Fin n → F)} (hf : K.Tame x σ a f) (hg : K.Tame x σ a g) :
    K.Tame x σ a (fun y => (Fin.cons (f y) (g y) : Fin (n+1) → F)) := by
  refine pi fun i => ?_
  induction i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hf
  | succ j => simpa only [Fin.cons_succ] using hg.apply j

@[est] theorem finCons_max {g : ℋ (E → Fin n → F)}
    (hf : K.Tame x σ a f) (hg : K.Tame x σ b g) :
    K.Tame x σ (max a b) (fun y => (Fin.cons (f y) (g y) : Fin (n+1) → F)) :=
  (hf.mono (le_max_left ..)).finCons (hg.mono (le_max_right ..))

@[est] theorem tail {f : ℋ (E → X (n+1))} (hf : K.Tame x σ a f) :
    K.Tame x σ a (fun y => X.tail (f y)) :=
  pi fun i => hf.apply i.succ

theorem cons {f : ℋ (E → ℝ)} {g : ℋ (E → X n)}
    (hf : K.Tame x σ a f) (hg : K.Tame x σ a g) :
    K.Tame x σ a (fun y => X.cons (f y) (g y)) :=
  hf.finCons hg

@[est] theorem cons_max {f : ℋ (E → ℝ)} {g : ℋ (E → X n)}
    (hf : K.Tame x σ a f) (hg : K.Tame x σ b g) :
    K.Tame x σ (max a b) (fun y => X.cons (f y) (g y)) :=
  hf.finCons_max hg

end

theorem id (hx : K.Bd a x) (h : -σ ≤ a) : K.Tame x σ a (fun y => y) :=
  ⟨Ev.all contDiffAt_id, ((Gauge.Drift.kid x).kmono h).ksym hx⟩

@[est] theorem id_max (hx : K.Bd a x) :
    K.Tame x σ (max (-σ) a) (fun y => y) :=
  id (hx.mono (le_max_right ..)) (le_max_left ..)

/-- Postcompose with a fixed smooth function at a safe argument. -/
theorem post [FiniteDimensional ℝ F] (hf : K.Tame x σ 0 f)
    {g : F → G} {S : Set F} (hg : COn ⊤ g S) (hs : K.g.Safe S (f x)) :
    K.Tame x σ 0 (fun y => g (f y)) := by
  refine ⟨(hf.smooth.and hs.mem).mono (fun h => (hg _ h.2).chain h.1), ?_⟩
  have h := hf.sym
  simp only [Real.rpow_zero] at h ⊢
  exact h.smooth hg hs

/-- Precompose with a map of controlled derivatives. -/
@[elab_without_expected_type]
theorem comp [Fintype κ] [Axes F κ] {g : ℋ (F → G)}
    (hg : K.Tame (f x) τ a g) (hs : Ev (CAt ⊤ f x))
    (hf : K.Wander σ (-τ) f x) :
    K.Tame x σ a (fun y => g (f y)) :=
  ⟨(hg.smooth.and hs).mono (fun h => h.1.chain h.2), hf.kthen hg.sym⟩

/-- Oscillatory exponential. -/
theorem cis {f : ℋ (E → ℝ)} (hs : Ev (CAt ⊤ f x)) (hf : K.Wander σ 0 f x) :
    K.Tame x σ 0 (fun y => Complex.exp (Complex.I * f y)) :=
  ⟨hs.mono (fun h => ((CAt.const Complex.I).mul (h.clm Complex.ofRealCLM)).cexp), hf.kcis⟩

/-- Oscillatory exponential given gradient bounds. -/
theorem carrier {f : ℋ (E → ℝ)} (hs : Ev (CAt ⊤ f x))
    (hf : ∀ i : ι, K.Sym σ 0 (StableAttractors.pd i f) x) {M : ℋ ℝ} (hM : K.Bd σ M) :
    K.Tame x σ 0 (fun y => Complex.exp (Complex.I * M * f y)) := by
  have hw : K.Wander σ (-σ) f x :=
    .kof_pd (.of_ev hs) (fun i => (hf i).kmono (neg_add_cancel _).symm.le)
  simp only [mul_assoc, ← Complex.ofReal_mul]
  exact cis (hs.mono fun h => (CAt.const M).mul h)
    ((hw.ksmul hM).kmono (add_neg_cancel _).le)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame
