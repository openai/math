module

public import OAI.Analysis.AsymptoticField.Derivative
public import OAI.Tactic.Jets.EstimateJets
public import Mathlib.Data.Fin.VecNotation

/-!
# Computing directional derivatives

`HasRegularDerivAlongAt x v f df` tracks local regularity and one directional derivative.
By propagating both together, we avoid requesting regularity side conditions
at every step or having to recursively find them in context. The `jets` tactic
computes `df`, at the end leaving an equality goal.

See `chain_cd` below.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section
namespace AsymptoticField
open Set

variable [Scale]
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀] [Model Z Z₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

@[jet_pred f]
structure HasRegularDerivAlongAt (x v : X) (f : X → Y) (df : Y) : Prop where
  reg : RegularAt f x
  eqn : dirDerivWithin univ v f x = df

variable {x v : X} {f g : X → Y} {df dg : Y}

lemma RegularAt.cdat (hf : RegularAt f x) (v : X) :
    HasRegularDerivAlongAt x v f (AsymptoticField.dirDerivWithin univ v f x) := ⟨hf, rfl⟩

/-! ## Along paths -/

section
variable {x : 𝓡} {f : 𝓡 → Y}

lemma HasRegularDerivAlongAt.hasDerivAt (h : HasRegularDerivAlongAt x 1 f df) : HasDerivAt f df x :=
  h.eqn ▸ hasDerivAt_dirDerivWithin h.reg.diff

lemma HasRegularDerivAlongAt.of_hasDerivAt (hr : RegularAt f x)
    (h : HasDerivAt f df x) : HasRegularDerivAlongAt x 1 f df :=
  ⟨hr, dirDerivWithin_of_hasDerivAt h⟩

end

lemma HasRegularDerivAlongAt.comp_hasDerivAt {p : 𝓡 → X}
    {t : 𝓡} (hf : HasRegularDerivAlongAt (p t) v f df)
    (hp : HasDerivAt p v t) : HasDerivAt (fun s => f (p s)) df t :=
  hf.eqn ▸ hasDerivAt_dirDerivWithin_comp hf.reg.diff hp

lemma HasRegularDerivAlongAt.along {γ : 𝓡 → X} {t : 𝓡} {I : Set 𝓡} {γ' : X} {d : Y}
    (hf : HasRegularDerivAlongAt (γ t) γ' f d) (h : HasDerivWithinAt γ γ' I t) :
    HasDerivWithinAt (fun s => f (γ s)) d I t :=
  hf.eqn ▸ dirDerivWithin_along hf.reg.diff.differentiableWithinAt h (mapsTo_univ ..)

section
variable {f : 𝓡 × X → Y} {p : 𝓡 → X} {I : Set 𝓡} {t : 𝓡} {v : X} {d : Y}

lemma HasRegularDerivAlongAt.onPath (hf : HasRegularDerivAlongAt (t, p t) (1, v) f d)
    (hp : HasDerivWithinAt p v I t) :
    HasDerivWithinAt (fun s => f (s, p s)) d I t :=
  hf.along (hasDerivWithinAt_timeGraph hp)

lemma RegularAt.onPath (hf : RegularAt f (t, p t)) (hp : HasDerivWithinAt p v I t) :
    HasDerivWithinAt (fun s => f (s, p s))
      (AsymptoticField.dirDerivWithin univ (1, v) f (t, p t)) I t :=
  (hf.cdat _).onPath hp

end

/-! ## Calculation rules -/

namespace HasRegularDerivAlongAt

@[jet_mono]
lemma of_eq (hf : HasRegularDerivAlongAt x v f df)
    (h : df = dg) : HasRegularDerivAlongAt x v f dg := h ▸ hf

/-- Manual composition; not a tactic rule in this form because Miller
patterns don't infer where to split a composition. -/
lemma comp {g : Y → Z} {c : Z} (hg : HasRegularDerivAlongAt (f x) df g c)
    (hf : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => g (f t)) c :=
  ⟨hg.reg.comp hf.reg, by rw [hg.reg.cdr.dirDerivWithin_after hf.reg.cdr, hf.eqn, hg.eqn]⟩

/-- Composition with a given regular function. -/
lemma after (g : Y → Z) (hf : HasRegularDerivAlongAt x v f df) (hg : RegularAt g (f x)) :
    HasRegularDerivAlongAt x v (fun t => g (f t)) (dirDerivWithin univ df g (f x)) :=
  (hg.cdat _).comp hf

@[jet_rule 1100]
lemma const (y : Y) : HasRegularDerivAlongAt x v (fun _ => y) 0 :=
  ⟨.const y, dirDerivWithin_const ..⟩

@[jet_rule]
lemma id : HasRegularDerivAlongAt x v (fun t => t) v :=
  ⟨.id, dirDerivWithin_id_univ _⟩

@[jet_rule]
lemma prod {g : X → Z} {dg : Z} (hf : HasRegularDerivAlongAt x v f df)
    (hg : HasRegularDerivAlongAt x v g dg) :
    HasRegularDerivAlongAt x v (fun t => (f t, g t)) (df, dg) :=
  ⟨hf.reg.prod hg.reg, by rw [hf.reg.cdr.dirDerivWithin_prod hg.reg.cdr, hf.eqn, hg.eqn]⟩

@[jet_rule]
lemma fst {f : X → Y × Z} {df : Y × Z} (hf : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => (f t).1) df.1 :=
  ⟨hf.reg.fst, by rw [hf.reg.cdr.dirDerivWithin_fst, hf.eqn]⟩

@[jet_rule]
lemma snd {f : X → Y × Z} {df : Y × Z} (hf : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => (f t).2) df.2 :=
  ⟨hf.reg.snd, by rw [hf.reg.cdr.dirDerivWithin_snd, hf.eqn]⟩

section
variable {ι : Type} [Fintype ι]

@[jet_rule low]
lemma apply {f : X → ι → Y} {df : ι → Y} (hf : HasRegularDerivAlongAt x v f df) (i : ι) :
    HasRegularDerivAlongAt x v (fun t => f t i) (df i) :=
  ⟨hf.reg.apply i, by rw [hf.reg.cdr.dirDerivWithin_apply, hf.eqn]⟩

@[jet_rule]
lemma pi {f : ι → X → Y} {df : ι → Y} (hf : ∀ i, HasRegularDerivAlongAt x v (f i) (df i)) :
    HasRegularDerivAlongAt x v (fun t i => f i t) df := by
  have hr : RegularAt (fun t i => f i t) x := .pi fun i => (hf i).reg
  refine ⟨hr, ?_⟩
  funext i
  rw [← hr.cdr.dirDerivWithin_apply]
  exact (hf i).eqn

end

@[jet_rule 1200]
lemma vecCons {n : ℕ} {g : X → Fin n → Y} {dg : Fin n → Y}
    (hf : HasRegularDerivAlongAt x v f df) (hg : HasRegularDerivAlongAt x v g dg) :
    HasRegularDerivAlongAt x v (fun t => Matrix.vecCons (f t) (g t)) (Matrix.vecCons df dg) := by
  refine pi (f := fun i t => Matrix.vecCons (f t) (g t) i) fun i => ?_
  induction i using Fin.cases with
  | zero => simpa using hf
  | succ i => simpa using hg.apply i

@[jet_rule 1200]
lemma vecEmpty : HasRegularDerivAlongAt x v (fun _ => (![] : Fin 0 → Y)) ![] :=
  pi (f := fun i _ => (![] : Fin 0 → Y) i) fun i => Fin.elim0 i

section
variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]

@[jet_rule]
lemma clm [FiniteDimensional 𝓡 Y] (hf : HasRegularDerivAlongAt x v f df) (L : Y →L[𝓡] Z) :
    HasRegularDerivAlongAt x v (fun t => L (f t)) (L df) :=
  ⟨hf.reg.clm L, by rw [hf.reg.cdr.dirDerivWithin_clm, hf.eqn]⟩

@[jet_rule]
lemma neg (hf : HasRegularDerivAlongAt x v f df) : HasRegularDerivAlongAt x v (fun t => -f t) (-df) :=
  ⟨hf.reg.neg, by rw [hf.reg.cdr.dirDerivWithin_neg, hf.eqn]⟩

@[jet_rule]
lemma add (hf : HasRegularDerivAlongAt x v f df) (hg : HasRegularDerivAlongAt x v g dg) :
    HasRegularDerivAlongAt x v (fun t => f t + g t) (df + dg) :=
  ⟨hf.reg.add hg.reg, by rw [hf.reg.cdr.dirDerivWithin_add hg.reg.cdr, hf.eqn, hg.eqn]⟩

@[jet_rule]
lemma sub (hf : HasRegularDerivAlongAt x v f df) (hg : HasRegularDerivAlongAt x v g dg) :
    HasRegularDerivAlongAt x v (fun t => f t - g t) (df - dg) :=
  ⟨hf.reg.sub hg.reg, by rw [hf.reg.cdr.dirDerivWithin_sub hg.reg.cdr, hf.eqn, hg.eqn]⟩

@[jet_rule]
lemma smul {a : X → 𝓡} {da : 𝓡} (ha : HasRegularDerivAlongAt x v a da)
    (hf : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => a t • f t) (da • f x + a x • df) :=
  ⟨ha.reg.smul hf.reg, by rw [ha.reg.cdr.dirDerivWithin_smul hf.reg.cdr, ha.eqn, hf.eqn]⟩

lemma const_smul (hf : HasRegularDerivAlongAt x v f df) (c : 𝓡) :
    HasRegularDerivAlongAt x v (fun t => c • f t) (c • df) := by
  simpa only [zero_smul, zero_add] using (const c).smul hf

lemma smul_const {a : X → 𝓡} {da : 𝓡} (ha : HasRegularDerivAlongAt x v a da) (c : Y) :
    HasRegularDerivAlongAt x v (fun t => a t • c) (da • c) := by
  simpa only [smul_zero, add_zero] using ha.smul (const c)

/-- Finite sums. For the tactic, require summands regular unconditionally;
this keeps the output sum a simple sum over the same set. -/
@[jet_rule]
lemma sum {ι : Type} {f : ι → X → Y} {df : ι → Y} (s : Finset ι)
    (hf : ∀ i, HasRegularDerivAlongAt x v (f i) (df i)) :
    HasRegularDerivAlongAt x v (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, df i) := by
  refine ⟨RegularAt.sum (F := f) (fun i _ => (hf i).reg), ?_⟩
  rw [dirDerivWithin_sum (s := s) (fun i _ => (hf i).reg.cdr)]
  exact Finset.sum_congr rfl fun i _ => (hf i).eqn

end

section
variable {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜} {df dg : Col 𝕜}

@[jet_rule]
lemma mul (hf : HasRegularDerivAlongAt x v f df) (hg : HasRegularDerivAlongAt x v g dg) :
    HasRegularDerivAlongAt x v (fun t => f t * g t) (df * g x + f x * dg) :=
  ⟨hf.reg.mul hg.reg, by rw [hf.reg.cdr.dirDerivWithin_mul hg.reg.cdr, hf.eqn, hg.eqn]⟩

lemma const_mul (hf : HasRegularDerivAlongAt x v f df) (c : Col 𝕜) :
    HasRegularDerivAlongAt x v (fun t => c * f t) (c * df) := by
  simpa only [zero_mul, zero_add] using (const c).mul hf

lemma mul_const (hf : HasRegularDerivAlongAt x v f df) (c : Col 𝕜) :
    HasRegularDerivAlongAt x v (fun t => f t * c) (df * c) := by
  simpa only [mul_zero, add_zero] using hf.mul (const c)

@[jet_rule]
lemma inv (hf : HasRegularDerivAlongAt x v f df) (hn : f x ≠ 0) :
    HasRegularDerivAlongAt x v (fun t => (f t)⁻¹) (-(df / f x ^ 2)) :=
  ⟨hf.reg.inv hn, by rw [hf.reg.cdr.dirDerivWithin_inv hn, hf.eqn]⟩

@[jet_rule]
lemma div (hf : HasRegularDerivAlongAt x v f df)
    (hg : HasRegularDerivAlongAt x v g dg) (hn : g x ≠ 0) :
    HasRegularDerivAlongAt x v (fun t => f t / g t) ((df * g x - f x * dg) / g x ^ 2) :=
  ⟨hf.reg.div hg.reg hn, by rw [hf.reg.cdr.dirDerivWithin_div hg.reg.cdr hn, hf.eqn, hg.eqn]⟩

@[jet_rule 1010]
lemma div_const (hf : HasRegularDerivAlongAt x v f df) (b : Col 𝕜) :
    HasRegularDerivAlongAt x v (fun t => f t / b) (df / b) := by
  simpa only [div_eq_mul_inv] using hf.mul_const b⁻¹

@[jet_rule]
lemma pow (hf : HasRegularDerivAlongAt x v f df) (n : ℕ) :
    HasRegularDerivAlongAt x v (fun t => f t ^ n) (n * f x ^ (n - 1) * df) :=
  ⟨hf.reg.pow n, by rw [hf.reg.cdr.dirDerivWithin_pow, hf.eqn]⟩

end

@[jet_rule]
lemma star {f : X → 𝓒} {df : 𝓒} (hf : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => star (f t)) (star df) :=
  ⟨hf.reg.star, by rw [hf.reg.cdr.dirDerivWithin_star, hf.eqn]⟩

@[jet_rule]
lemma ofReal {f : X → 𝓡} {df : 𝓡} (hf : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => (f t : 𝓒)) (df : 𝓒) :=
  ⟨hf.reg.ofReal, by rw [hf.reg.cdr.dirDerivWithin_ofReal, hf.eqn]⟩

@[jet_rule]
lemma wave {f : X → 𝓡} {df : 𝓡} (hf : HasRegularDerivAlongAt x v f df) :
    HasRegularDerivAlongAt x v (fun t => wave (f t)) (cI * df * wave (f x)) :=
  ⟨hf.reg.wave, by rw [hf.reg.cdr.dirDerivWithin_wave, hf.eqn]⟩

end HasRegularDerivAlongAt

/-! ## The tactic -/

/-- Identity on functions. Marker requesting `chain_cd` to stop at this function,
while differentiating its argument. -/
abbrev cdVia {Y Z : Type} (g : Y → Z) : Y → Z := g

@[jet_rule]
lemma HasRegularDerivAlongAt.via (g : Y → Z)
    (hf : HasRegularDerivAlongAt x v f df) (hg : RegularAt g (f x)) :
    HasRegularDerivAlongAt x v (fun t => cdVia g (f t)) (dirDerivWithin univ df g (f x)) :=
  HasRegularDerivAlongAt.after g hf hg

/--
`chain_cd [hf, hg, ...]` on a goal `dirDerivWithin univ v F x = ...` computes the derivative
via `jets` with hints `[hf.cdat, hg.cdat, ...]`. Give `RegularAt` facts for the leaves.
`HasRegularDerivAlongAt` facts in the context are also used by default. As with `jets`, hints take
priority even over more specific rules (e.g., don't give a regularity hint for
the identity, since it would mask the identity derivative rule). Leaves a final
equality goal and all side conditions.

* Use lambda syntax. For ordinary arithmetic, vectors, finite sums, pi-types.
* To explicitly indicate a composition, write `fun y => cdVia g (f y)`.
  The tactic computes the derivative of `f`, using that as the direction to
  differentiate `g` in, and leaves a `RegularAt g (f x)` goal.
* Register more rules via `@[jet_rule]` for `HasRegularDerivAlongAt`. Or use `jets` directly.
* Although `dirDerivWithin` expressions don't require `Model`, these rules do.

Example:
```
open AsymptoticField Set
example [Scale] {x v : 𝓡} {f : 𝓡 → 𝓡} (hf : RegularAt f x) :
    dirDerivWithin univ v (fun t => f t ^ 2 / 2) x = f x * dirDerivWithin univ v f x := by
  chain_cd [hf]
  norm_num
  ring
```
-/
syntax &"chain_cd" (" [" term,* "]")? : tactic

macro_rules
| `(tactic| chain_cd $[[$hs,*]]?) => do
  let hints ← hs.map (·.getElems) |>.getD #[] |>.mapM fun h => `(RegularAt.cdat $h)
  `(tactic| (apply HasRegularDerivAlongAt.eqn; jets [$hints,*]))

end AsymptoticField

end

end OAI.Analysis
