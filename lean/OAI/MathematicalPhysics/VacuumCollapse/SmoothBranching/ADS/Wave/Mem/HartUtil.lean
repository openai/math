module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartUtilCore

/-!
# Rules for liftability and bandwidth in the membrane oscillator algebra

For a liftable family of oscillator wavefunctions, much algebra is local on
the parameter set: evaluation has to lift jointly; also there should be a
fixed bandwidth. This file
adds rules including:

* elementary scalar liftability, finite sums, finite-measure integration;
* orbital vector operations and `oint` (integrate orbitals);
* ladder, pin, and logarithmic interaction operators;
* inner products, Sobolev norms, projections.

## Automation

Use `oclear` on goals `ClearOn`, `Clear`, `Band`, `LiftsOn`, `Lifts`, `SoftZ`.
Top-down compositional closure. Can leave subgoals; this is especially useful
for side conditions like nonvanishing.

Syntax `oclear (width := p) only [h1, h2, ...]`, each part optional.

* `width`: target bandwidth on orbital subterms in a scalar liftability goal
  (or when proving `SoftZ`). Defaults to 0; in `Clear`/`Band` goals always taken
  from the goal. May weaken hypotheses (can leave inequality goals, e.g. finish
  with `<;> norm_num`).
* `[h1, h2, ...]`: extra hypotheses/lemmas to try first; should be fully typed.
  Supply terms (e.g. `h.lifts`); if there are implicit arguments, may need `@`
  or a lambda.
* `only`: don't automatically use local hypotheses (doesn't concern instances;
  new hypotheses introduced during the tactic are also still used). Global
  rules are always enabled.

Adding a rule: state a theorem concluding `LiftsOn` or `ClearOn` of an operation on
maps (general parameters and set), tag `@[oclear]`. The tactic looks up rules
by head symbol and arity in the map body. It applies them directly; unassigned
`ℝ` arguments use the width.

* Prefer global rules just for new operations, one per arity (avoid overlaps).
  Can use local attribute too. If adding globally the lemma should be public.
* Similar for side conditions (head of proposition, not map body); keep these
  local. There are built-in heuristics for membership in products and `univ`.
* Rules should have all data inferred from conclusion, instances, or width.
  Premises can be e.g. `∀ i ∈ s, ClearOn ...`.

Local hypotheses or explicit hints:

* Besides direct match, can use `Clear(On)` and `Lifts(On)` facts by composition,
  matching a tuple of arguments. Can also use `Band` facts.
* Always try before global rules (and those before the default of handling the
  last argument as evaluation). Scalar constant maps and identity have fast paths.
* No backtracking after rule application; use explicit hints or `only` to override.
  This can matter even in successful proofs (avoid expensive matching attempts).
  Use simple, non-looping rules as for `simp`.

Tips:

* For orbital families `u`, supply a fact that they're clear, not just jointly
  liftable. For example `ClearOn p (Function.uncurry u) (s ×ˢ t)`. This should
  let the tactic prove `LiftsOn` of expressions like `fun z => u z.1 z.2 y`.
* Rules are syntactic: no general unfolding, matching at low transparency.
  Use named operations and ordinary application, e.g. orbital operations `+`,
  `•`, `star`, `oint` rather than pointwise notation.
* A subgoal `ClearOn` or `LiftsOn` where a rule is expected often indicates a
  missing class instance: check the rule's assumptions.

Examples at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped OClear

open Pack ZoomCalc
open scoped ComplexConjugate

variable {α A : Type} [Reps α A] {s : Set α}

attribute [oclear] LiftsOn.pair LiftsOn.fst LiftsOn.snd LiftsOn.add LiftsOn.mul
attribute [oclear] LiftsOn.neg LiftsOn.abs LiftsOn.max LiftsOn.min LiftsOn.sub
  LiftsOn.pow LiftsOn.inv LiftsOn.div LiftsOn.smul
  LiftsOn.sin LiftsOn.cos LiftsOn.sqrt LiftsOn.phase LiftsOn.log LiftsOn.exp
  LiftsOn.ofK LiftsOn.re LiftsOn.im LiftsOn.conj LiftsOn.mk
  LiftsOn.pairZ LiftsOn.knorm LiftsOn.kip LiftsOn.norm LiftsOn.normSq
  MapZ.apply MapZ.bundle_liftsOn
attribute [oclear] LiftsOn.sum

section
variable {β B : Type} [Reps β B]

@[oclear]
theorem liftsOn_fixed_if {P : Prop} [Decidable P] {f g : α → β}
    (h : P → LiftsOn f s) (k : ¬P → LiftsOn g s) :
    LiftsOn (fun x => if P then f x else g x) s := by
  by_cases a : P
  · simpa [a] using h a
  · simpa [a] using k a

@[oclear]
theorem liftsOn_two {f g : α → β} (h : LiftsOn f s) (k : LiftsOn g s) :
    LiftsOn (fun x => arr2 (f x) (g x)) s := by
  refine .pi fun i => ?_
  fin_cases i <;> assumption

end

variable [Zoom] {p : ℝ} {u v : α → Orbital}

namespace ClearOn

@[oclear]
theorem fixed_if {P : Prop} [Decidable P]
    (h : P → ClearOn p u s) (k : ¬P → ClearOn p v s) :
    ClearOn p (fun x => if P then u x else v x) s := by
  by_cases a : P
  · simpa [a] using h a
  · simpa [a] using k a

@[oclear]
theorem add (h : ClearOn p u s) (k : ClearOn p v s) :
    ClearOn p (fun x => u x + v x) s :=
  ⟨h.lifts.add k.lifts, fun _ hx => (h.band _ hx).add (k.band _ hx)⟩

@[oclear]
theorem sub (h : ClearOn p u s) (k : ClearOn p v s) :
    ClearOn p (fun x => u x - v x) s :=
  ⟨h.lifts.sub k.lifts, fun _ hx => (h.band _ hx).sub (k.band _ hx)⟩

@[oclear]
theorem neg (h : ClearOn p u s) : ClearOn p (fun x => -u x) s :=
  ⟨h.lifts.neg, fun _ hx => (h.band _ hx).neg⟩

@[oclear]
theorem zero : ClearOn p (fun _ => 0) s := .const .zero

@[oclear]
theorem smul {f : α → K} (l : LiftsOn f s) (h : ClearOn p u s) :
    ClearOn p (fun x => f x • u x) s :=
  ⟨(show LiftsOn (fun z : α × Y => f z.1) _ from by oclear).smul h.lifts,
    fun x hx => (h.band _ hx).const_smul (f x)⟩

@[oclear]
theorem csmul {f : α → KC} (l : LiftsOn f s) (h : ClearOn p u s) :
    ClearOn p (fun x => f x • u x) s :=
  ⟨(show LiftsOn (fun z : α × Y => f z.1) _ from by oclear).mul h.lifts,
    fun _ hx => (h.band _ hx).const_mul _⟩

@[oclear]
theorem sum {ι : Type} {t : Finset ι} {w : ι → α → Orbital}
    (h : ∀ i ∈ t, ClearOn p (w i) s) : ClearOn p (fun x => ∑ i ∈ t, w i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | @insert i t ne ih => simp_all; exact add h.1 ih

@[oclear]
theorem proj [ModeTheory] (h : ClearOn p u s) (hp : 0 ≤ p) (r : K) :
    ClearOn p (fun x => kProj r (u x)) s where
  lifts := liftsOn_kSymbolOp unitary_one
    ((liftsOn_deg_cut _).comp LiftsOn.id.snd (fun _ hx => hx.2)) h.lifts h.band
  band _ hx := band_kProj _ hp (h.band _ hx)

@[oclear]
theorem ip [KIPTheory] (h : ClearOn p u s) (k : ClearOn p v s) :
    LiftsOn (fun x => kip2 (u x) (v x)) s :=
  liftsOn_kip2 h.lifts k.lifts (fun _ hx _ hne _ => (h.band _ hx).support _ hne)

@[oclear]
theorem norm [KIPTheory] (h : ClearOn p u s) :
    LiftsOn (fun x => knorm2 (u x)) s :=
  liftsOn_knorm2 h.lifts (fun _ hx => (h.band _ hx).support)

@[oclear]
theorem lifts_sob [SobTheory] (h : ClearOn p u s) (j : ℕ) :
    LiftsOn (fun x => sob j (u x)) s :=
  liftsOn_sob h.lifts h.band j

/-! ### Integration -/

attribute [oclear] LiftsOn.integralZ_finite

section
variable [IntegrationTheory] [GenericTheory]

theorem band_oint {μ : MeasureZ α} [μ.Finite] (h : ClearOn p u μ.set) :
    Band p (oint μ u) :=
  phaseBand_integralZ h.band h.lifts (.of_compact MeasureZ.Finite.compact_set _ _)

theorem kip2_oint [KIPTheory] {μ : MeasureZ α} [μ.Finite] (h : ClearOn p u μ.set)
    {a : Orbital} (l : Lifts a) :
    kip2 a (oint μ u) = ∫ᶻ x, kip2 a (u x) ∂μ :=
  kip2_integralZ l h.lifts
    ((supportFamilyZ_of_phaseBand h.band).uncurry_of_compact MeasureZ.Finite.compact_set)

@[oclear]
theorem integral {β B : Type} [Reps β B] {μ : MeasureZ β} [μ.Finite]
    {w : α → β → Orbital}
    (h : ClearOn p (Function.uncurry w) (s ×ˢ μ.set)) :
    ClearOn p (fun x => oint μ (w x)) s where
  lifts := by
    unfold oint
    oclear (width := p)
  band x hx := band_oint (by oclear)

end

end ClearOn

/-! ### Oscillator algebra -/

theorem yOp_ladder (i : Fin 2) (a : Orbital) :
    yOp i a = ((K.sqrt 2 : KC)/2) • (kCreate 1 i a + kAnnih 1 i a) := by
  funext y
  rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, kCreate_one, kAnnih_one, yOp]
  field_simp [(K.sqrt_pos.mpr (by norm_num : (0:K) < 2)).ne']
  ring

theorem pOp_ladder (i : Fin 2) (a : Orbital) :
    pOp i a = (KC.I*(K.sqrt 2 : KC)/2) • (kCreate 1 i a - kAnnih 1 i a) := by
  funext y
  rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, kCreate_one, kAnnih_one, pOp]
  field_simp [(K.sqrt_pos.mpr (by norm_num : (0:K) < 2)).ne']
  ring

namespace ClearOn
section ladders
variable [ModeTheory]

@[oclear]
theorem clearCreate (h : ClearOn p u s) (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    ClearOn p (fun x => kCreate M i (u x)) s :=
  ⟨liftsOn_kCreate _ _ h.lifts h.band, fun _ hx => phaseBand_kCreate _ _ (h.band _ hx)⟩

@[oclear]
theorem clearAnnih (h : ClearOn p u s) (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    ClearOn p (fun x => kAnnih M i (u x)) s :=
  ⟨liftsOn_kAnnih _ _ h.lifts h.band, fun _ hx => phaseBand_kAnnih _ _ (h.band _ hx)⟩

@[oclear]
theorem clear_y (h : ClearOn p u s) (i : Fin 2) :
    ClearOn p (fun x => yOp i (u x)) s := by
  simp_rw [yOp_ladder]
  oclear

@[oclear]
theorem clear_p (h : ClearOn p u s) (i : Fin 2) :
    ClearOn p (fun x => pOp i (u x)) s := by
  simp_rw [pOp_ladder]
  oclear

end ladders

@[oclear]
theorem four {w z : α → Orbital} (h : ClearOn p u s) (k : ClearOn p v s)
    (l : ClearOn p w s) (m : ClearOn p z s) (i : Fin 4) :
    ClearOn p (fun x => arr4 (u x) (v x) (w x) (z x) i) s := by
  fin_cases i <;> assumption

@[oclear]
theorem pin [ModeTheory] {R σ d f : α → K}
    (lr : LiftsOn R s) (lz : LiftsOn σ s) (ld : LiftsOn d s)
    (ne : ∀ x ∈ s, d x ≠ 0) (lf : LiftsOn f s)
    (h : ClearOn p u s) (i : Fin 4) :
    ClearOn p (fun x => pinLead (R x) (σ x) (d x) (f x) i (u x)) s := by
  unfold pinLead
  oclear

@[oclear]
theorem conjugate (h : ClearOn p u s) :
    ClearOn p (fun x => star (u x)) s :=
  ⟨h.lifts.conj, fun _ hx => (h.band _ hx).conj⟩

@[oclear]
theorem mul (h : ClearOn p u s) (k : ClearOn p v s) :
    ClearOn p (fun x => u x * v x) s :=
  ⟨h.lifts.mul k.lifts, fun _ hx => (h.band _ hx).mul (k.band _ hx)⟩

variable {f g θ : α → K}

section
variable [QuadTheory]

@[oclear]
theorem rot (h : ClearOn p u s) (l : LiftsOn θ s) (hp : 0 ≤ p) :
    ClearOn p (fun x => qRot (θ x) (u x)) s :=
  ⟨liftsOn_qRot l h.lifts h.band, fun _ hx => band_qRot (h.band _ hx) hp _⟩

@[oclear]
theorem dil (h : ClearOn p u s) (l : LiftsOn θ s)
    (q : ∀ x ∈ s, ExactPrice 0 (θ x)) :
    ClearOn p (fun x => qDil (θ x) (u x)) s :=
  ⟨liftsOn_qDil l h.lifts (fun _ hx => (q _ hx).ne_zero),
    fun _ hx => by simpa using phaseBand_qDil (h.band _ hx) (q _ hx)⟩

@[oclear]
theorem dilGen (h : ClearOn p u s) : ClearOn p (fun x => qDilGen (u x)) s :=
  ⟨liftsOn_qDilGen h.lifts h.band, fun _ hx => phaseBand_qDilGen (h.band _ hx)⟩

variable {w : α → Orbital}

@[oclear]
theorem trapD (d : List TrapD) (hp : 0 ≤ p)
    (hw : ClearOn p w s) (hv : ClearOn p v s) (hu : ClearOn p u s)
    (lf : LiftsOn f s) (lg : LiftsOn g s) (lθ : LiftsOn θ s)
    (nf : ∀ x ∈ s, f x ≠ 0) (ng : ∀ x ∈ s, g x ≠ 0)
    (r : ∀ x ∈ s, Price 0 (f x / g x)) :
    ClearOn p (fun x => logTrapβ d (f x) (g x) (θ x) (w x) (v x) (u x)) s where
  lifts := liftsOn_logTrapβ hw.lifts hv.lifts hu.lifts lf lg lθ hw.band hv.band hu.band nf ng r d
  band _ hx := band_logTrapβ (hw.band _ hx) (hv.band _ hx) (hu.band _ hx) hp hp
    (nf _ hx) (ng _ hx) (by simpa using r _ hx) _ _

@[oclear]
theorem trap0 (hp : 0 ≤ p)
    (hw : ClearOn p w s) (hv : ClearOn p v s) (hu : ClearOn p u s)
    (lf : LiftsOn f s) (lg : LiftsOn g s) (lθ : LiftsOn θ s)
    (nf : ∀ x ∈ s, f x ≠ 0) (ng : ∀ x ∈ s, g x ≠ 0)
    (r : ∀ x ∈ s, Price 0 (f x / g x)) :
    ClearOn p (fun x => logTrap (f x) (g x) (θ x) (w x) (v x) (u x)) s :=
  trapD [] hp hw hv hu lf lg lθ nf ng r

end
end ClearOn

/-- Pullback of oscillator wavefunction. -/
def oPull (e : Y → Y) (u : Orbital) : Orbital := u ∘ e

@[oclear]
theorem ClearOn.pull (h : ClearOn p u s) {e : Y → Y} (he : KOrth e) :
    ClearOn p (fun x => oPull e (u x)) s where
  lifts := h.lifts.comp
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.linear he.equiv.toLinearMap))
    (fun _ hx => ⟨hx.1, trivial⟩)
  band _ hx := (h.band _ hx).precomp he.equiv.toLinearMap
    (fun _ => he.price_iff.mp) (fun _ => he.price_iff.mpr)
/-! ### Orbital integral algebra -/

section
omit [Reps α A]
variable (μ : MeasureZ α) (f g : α → Orbital)

theorem oint_apply (y : Y) : oint μ f y = ∫ᶻ x, f x y ∂μ := rfl

theorem oint_congr {μ : MeasureZ α} (h : Set.EqOn u v μ.set) :
    oint μ u = oint μ v := by
  funext y
  exact integralZ_congr (fun x hx => congrFun (h hx) y)

theorem oint_const (a : Orbital) : oint μ (fun _ => a) = μ.mass • a := by
  funext y
  exact integralZ_const μ (a y)

theorem oint_add : oint μ (fun x => f x + g x) = oint μ f + oint μ g := by
  funext y
  exact integralZ_add μ (f · y) (g · y)

theorem oint_sub : oint μ (fun x => f x - g x) = oint μ f - oint μ g := by
  funext y
  exact integralZ_sub μ (f · y) (g · y)

theorem oint_smul (c : K) : oint μ (fun x => c • f x) = c • oint μ f := by
  funext y
  exact integralZ_smul μ c (f · y)

theorem oint_csmul (c : KC) : oint μ (fun x => c • f x) = c • oint μ f := by
  funext y
  exact integralZ_csmul μ c (f · y)

theorem oint_sum {ι : Type} (l : Finset ι) (u : ι → α → Orbital) :
    oint μ (fun x => ∑ i ∈ l, u i x) = ∑ i ∈ l, oint μ (u i) := by
  funext y
  simp only [oint_apply, Finset.sum_apply, integralZ_sum]

end

/-! ### Examples -/

example {f : α → K} (l : LiftsOn f s) :
    LiftsOn (fun x : α × (Fin 2 → K) =>
      ∑ i : Fin 2, K.sin (f x.1 + x.2 i)) (s ×ˢ Set.univ) := by oclear

example [KIPTheory] [IntegrationTheory] [GenericTheory] [ModeTheory]
    {f : K → Orbital} (h : Clear 0 f) {v : Orbital} (hv : Band 0 v) :
    Band 0 (oint circleZ fun t =>
      ∑ i : Fin 2, (yOp i (f t) + kip2 v (f (K.sin t)) • v)) := by oclear

example [IntegrationTheory] [GenericTheory] [QuadTheory] {w : α → K → Orbital}
    (l : ClearOn p (Function.uncurry w) (s ×ˢ Set.univ)) {a b θ : α → K}
    (la : LiftsOn a s) (lb : LiftsOn b s) (lt : LiftsOn θ s)
    (na : ∀ x ∈ s, a x ≠ 0) (nb : ∀ x ∈ s, b x ≠ 0)
    (r : ∀ x ∈ s, Price 0 (a x / b x)) (hp : 0 ≤ p) :
    ClearOn p (fun x =>
      oint circleZ fun t =>
        (1-K.cos t) • logTrap (a x) (b x) (t + θ x)
          (w x (θ x - t)) (w x t) (w x 0)) s := by oclear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
