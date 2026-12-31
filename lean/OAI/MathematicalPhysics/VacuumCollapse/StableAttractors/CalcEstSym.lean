module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds

/-!
# Symbol estimate synthesis

`est` rules for `Gauge.Sym`. Designed to use together with
Calc.Dominance and `open scoped EstAuto`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section
open scoped Est

section
namespace SymbolEst

open Gauge

attribute [estimate f +k +c +m -s] Gauge.Sym Drift
attribute [estimate f +k +c +d +m] Fits
attribute [est_unfold] Scale.Sym Scale.ASym Scale.Wander

-- Priorities: local hypotheses (10000) win. Recognize zero constants,
-- then fixed constants, then Pi lambdas and other constants. 1000
-- for algebra rules; low priorities for the wildcard heads (coordinate
-- evaluation, identity, composition) and reducing Drift to Sym.

attribute [est] Sym.neg Sym.mul Sym.smul Sym.pow Sym.eval Sym.fst Sym.snd Sym.sum
  Sym.tp Sym.tr Sym.mm Sym.mv Sym.bil Sym.pull Sym.det
  Sym.inv Sym.div Sym.comp Drift.rpow Drift.sqrt Drift.exp Drift.cexp
attribute [est 1005] Sym.clm
attribute [est 1002] Drift.phase
attribute [est 1006] Sym.const
attribute [est 1010] Sym.fixed
attribute [est 10] Sym.apply
attribute [est 5] Sym.drift Drift.fits

variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {P : Gauge} {k l : ℕ∞} {x : ℋ E} {f g : ℋ (E → F)}
  {c c' : ℋ (ι → ℝ)} {d d' : ℋ (κ → ℝ)} {s t : ℋ ℝ} {m m' : Mask ι}

@[est_weaken]
theorem weaken (hf : P.Sym k f x c s m)
    (hl : l ≤ k) (hm : m' ≤ m) (hc : ∀ i, P.Dom (c i) (c' i)) (hs : P.Dom s t) :
    P.Sym l f x c' t m' :=
  (((hf.lower hl).mask hm).cost hc).mono hs

@[est_weaken]
theorem weakenDrift (hf : P.Drift k f x c s m)
    (hl : l ≤ k) (hm : m' ≤ m) (hc : ∀ i, P.Dom (c i) (c' i)) (hs : P.Dom s t) :
    P.Drift l f x c' t m' :=
  (((hf.lower hl).mask hm).cost hc).mono hs

@[est_weaken]
theorem weakenFits [Axes F κ] (hf : P.Fits k f x c d m)
    (hl : l ≤ k) (hm : m' ≤ m) (hc : ∀ i, P.Dom (c i) (c' i))
    (hd : ∀ j, P.Dom (d' j) (d j)) :
    P.Fits l f x c' d' m' :=
  ⟨hf.uc.lower hl, fun w j hn hw hw' =>
    ((hd j).mul_right _).trans <|
    (hf.bound w j hn (hw.trans hl) (hm hw')).trans (Dom.list_prod _ fun i _ => hc i)⟩

@[est 1] theorem comp [Axes F κ] [Fintype κ] {g : ℋ (F → G)}
    (hg : P.Sym k g (f x) d s) (hf : P.Fits k f x c d m) :
    P.Sym k (fun y => g (f y)) x c s m :=
  hg.comp hf

@[est 1015] theorem zero : P.Sym k (fun _ => (0 : F)) x c 0 m :=
  Sym.zero

@[est] theorem add (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => f y + g y) x c (max |s| |t|) m :=
  (hf.mono (Dom.refl.mono_sup_left _)).add (hg.mono (Dom.refl.mono_sup_right _))

@[est] theorem sub (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => f y - g y) x c (max |s| |t|) m :=
  (hf.mono (Dom.refl.mono_sup_left _)).sub (hg.mono (Dom.refl.mono_sup_right _))

@[est] theorem prodMk {g : ℋ (E → G)} (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => (f y, g y)) x c (max |s| |t|) m :=
  (hf.mono (Dom.refl.mono_sup_left _)).prodMk (hg.mono (Dom.refl.mono_sup_right _))

@[est 1008] theorem pi [Fintype κ] {f : ℋ (κ → E → F)}
    (hf : ∀ j, P.Sym k (f j) x c s m) :
    P.Sym k (fun y j => f j y) x c s m :=
  Sym.pi hf

@[est 1005] theorem div_fixed {A : Type} [NormedField A] [NormedAlgebra ℝ A] {f : ℋ (E → A)}
    (hf : P.Sym k f x c s m) (z : A) :
    P.Sym k (fun y => f y / z) x c s m := by
  simpa only [div_eq_mul_inv, mul_one] using hf.mul (Sym.fixed z⁻¹)

@[est] theorem ofReal {f : ℋ (E → ℝ)} (hf : P.Sym k f x c s m) :
    P.Sym k (fun y => (f y : ℂ)) x c s m :=
  hf.clm Complex.ofRealCLM

section
variable {f : ℋ (E → ℂ)}

@[est] theorem re (hf : P.Sym k f x c s m) :
    P.Sym k (fun y => (f y).re) x c s m :=
  hf.clm Complex.reCLM

@[est] theorem im (hf : P.Sym k f x c s m) :
    P.Sym k (fun y => (f y).im) x c s m :=
  hf.clm Complex.imCLM

open scoped ComplexConjugate in
@[est] theorem conjC (hf : P.Sym k f x c s m) :
    P.Sym k (fun y => conj (f y)) x c s m :=
  hf.clm Complex.conjCLE.toContinuousLinearMap

end

@[est] theorem pd (hf : P.Drift (k + 1) f x c s) (i : ι) :
    P.Sym k (pd i f) x c (s * c i) m :=
  (hf.pd i le_rfl).mask le_top

@[est 960] theorem pds_single (i : ι) (h : P.Sym k (StableAttractors.pd i f) x c s m) :
    P.Sym k (pds [i] f) x c s m :=
  h

@[est 950] theorem pds_cons (i : ι) (w : List ι) (h : P.Sym k (StableAttractors.pd i (pds w f)) x c s m) :
    P.Sym k (pds (i :: w) f) x c s m :=
  h

@[est 950] theorem pds_nil (h : P.Sym k f x c s m) :
    P.Sym k (pds [] f) x c s m :=
  h

@[est 900] theorem pds (w : List ι) (hf : P.Sym (k + w.length) f x c s) :
    P.Sym k (pds w f) x c (s * (w.map c).prod) m :=
  (hf.pds w le_rfl).mask le_top

section
variable {n : ℕ}

@[est] theorem finCons {g : ℋ (E → Fin n → F)}
    (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => (Fin.cons (f y) (g y) : Fin (n + 1) → F)) x c (max |s| |t|) m := by
  refine Sym.pi fun j => ?_
  induction j using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact hf.mono (Dom.refl.mono_sup_left _)
  | succ j => simp only [Fin.cons_succ]; exact (hg.apply j).mono (Dom.refl.mono_sup_right _)

@[est] theorem vecCons {g : ℋ (E → Fin n → F)}
    (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => Matrix.vecCons (f y) (g y)) x c (max |s| |t|) m :=
  finCons hf hg

@[est 1005] theorem singleton (hf : P.Sym k f x c s m) :
    P.Sym k (fun y => ![f y]) x c s m :=
  Sym.pi fun j => by
    fin_cases j
    exact hf

@[est] theorem cons {f : ℋ (E → ℝ)} {g : ℋ (E → X n)}
    (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => X.cons (f y) (g y)) x c (max |s| |t|) m :=
  finCons hf hg

@[est] theorem tail {f : ℋ (E → X (n + 1))} (hf : P.Sym k f x c s m) :
    P.Sym k (fun y => X.tail (f y)) x c s m :=
  Sym.pi fun i => hf.apply i.succ

end

@[est] theorem dot [Fintype κ] {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {f g : ℋ (E → κ → A)} (hf : P.Sym k f x c s m) (hg : P.Sym k g x c t m) :
    P.Sym k (fun y => f y ⬝ᵥ g y) x c (s * t) m :=
  Sym.sum _ fun j _ => (hf.apply j).mul (hg.apply j)

/-- Constant maps have no derivative cost. -/
@[est 1010] theorem drift_const (a : ℋ F) : P.Drift k (fun _ => a) x c 0 m :=
  .const a

theorem drift_id (h : ∀ i, P.Dom (1 : ℋ ℝ) (s * c i)) :
    P.Drift k (fun y => y) x c s m :=
  .of_linear (.id ℝ E) fun i => (Dom.const _).trans (h i)

theorem drift_iso (h : P.Dom (1 : ℋ ℝ) (s⁻¹ * s)) :
    P.Drift k (fun y => y) x (fun _ => s) s⁻¹ m :=
  drift_id fun _ => h

/-- Fallback rule for the identity at isotropic derivative cost. -/
@[est 3] theorem identity (h : P.Dom (1 : ℋ ℝ) (s⁻¹ * s)) :
    P.Sym k (fun y => y) x (fun _ => s) (max |s⁻¹| |‖x‖|) m :=
  ((drift_iso h).mono (Dom.refl.mono_sup_left _)).sym (Dom.self_norm.mono_sup_right _)

@[est 1002] theorem div_const {A : Type} [NormedField A] [NormedAlgebra ℝ A]
    {f : ℋ (E → A)} (hf : P.Sym k f x c s m) (z : ℋ A) :
    P.Sym k (fun y => f y / z) x c (s / ‖z‖) m := by
  simp only [div_eq_mul_inv, ← norm_inv]
  exact hf.mul (Sym.const Dom.self_norm)

@[est 1002] theorem phase {f : ℋ (E → ℝ)}
    (hf : P.Drift k f x c 1 m) :
    P.Sym k (fun y => Complex.exp (Complex.I * f y)) x c 1 m := by
  simp only [mul_comm Complex.I]
  exact hf.phase

/-! ## Optional linear rules for Drift

Useful to estimate coordinate changes etc. (also under Sym composition),
at the price of potentially missing Sym hypotheses when proving Drift.
-/

namespace Linear

attribute [scoped est 6] drift_iso
attribute [scoped est] Drift.neg Drift.sum Drift.fst Drift.snd Drift.clm
attribute [scoped est 10] Drift.apply

@[scoped est] theorem add (hf : P.Drift k f x c s m) (hg : P.Drift k g x c t m) :
    P.Drift k (fun y => f y + g y) x c (max |s| |t|) m :=
  (hf.mono (Dom.refl.mono_sup_left _)).add (hg.mono (Dom.refl.mono_sup_right _))

@[scoped est] theorem sub (hf : P.Drift k f x c s m) (hg : P.Drift k g x c t m) :
    P.Drift k (fun y => f y - g y) x c (max |s| |t|) m :=
  (hf.mono (Dom.refl.mono_sup_left _)).sub (hg.mono (Dom.refl.mono_sup_right _))

@[scoped est] theorem smul {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    {z : ℋ A} (hz : P.Dom z s) (hf : P.Drift k f x c t m) :
    P.Drift k (fun y => z • f y) x c (s * t) m :=
  hf.map (hz.clm (.lsmul ℝ A))

@[scoped est] theorem mul {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {f : ℋ (E → A)} {z : ℋ A} (hz : P.Dom z s) (hf : P.Drift k f x c t m) :
    P.Drift k (fun y => z * f y) x c (s * t) m :=
  hf.map (hz.clm (.mul ℝ A))

@[scoped est] theorem mul_right {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {f : ℋ (E → A)} {z : ℋ A} (hz : P.Dom z s) (hf : P.Drift k f x c t m) :
    P.Drift k (fun y => f y * z) x c (s * t) m :=
  hf.map (hz.clm (ContinuousLinearMap.mul ℝ A).flip)

@[scoped est] theorem prodMk {g : ℋ (E → G)}
    (hf : P.Drift k f x c s m) (hg : P.Drift k g x c t m) :
    P.Drift k (fun y => (f y, g y)) x c (max |s| |t|) m :=
  (hf.mono (Dom.refl.mono_sup_left _)).prodMk (hg.mono (Dom.refl.mono_sup_right _))

@[scoped est 1008] theorem pi [Fintype κ] {f : ℋ (κ → E → F)}
    (hf : ∀ j, P.Drift k (f j) x c s m) :
    P.Drift k (fun y j => f j y) x c s m :=
  Drift.pi hf

variable {n : ℕ}

@[scoped est] theorem cons {f : ℋ (E → ℝ)} {g : ℋ (E → X n)}
    (hf : P.Drift k f x c s m) (hg : P.Drift k g x c t m) :
    P.Drift k (fun y => X.cons (f y) (g y)) x c (max |s| |t|) m := by
  unfold X.cons
  refine Drift.pi fun j => ?_
  induction j using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact hf.mono (Dom.refl.mono_sup_left _)
  | succ j => simp only [Fin.cons_succ]; exact (hg.apply j).mono (Dom.refl.mono_sup_right _)

@[scoped est] theorem tail {f : ℋ (E → X (n + 1))} (hf : P.Drift k f x c s m) :
    P.Drift k (fun y => X.tail (f y)) x c s m :=
  Drift.pi fun i => hf.apply i.succ

end Linear

section
attribute [estimate f] Scale.Sym Scale.ASym Scale.Wander

variable {K : Scale} {σ a : ℝ} {b : ι → ℝ}

/-- Entry through a power-symbol abbreviation with given exponents. -/
@[est] theorem sym
    (h : K.g.Sym ⊤ f x (fun _ => K.val ^ σ) (K.val ^ a)) : K.Sym σ a f x :=
  h

@[est] theorem asym
    (h : K.g.Sym ⊤ f x (fun i => K.val ^ b i) (K.val ^ a)) : K.ASym b a f x :=
  h

@[est] theorem wander
    (h : K.g.Drift ⊤ f x (fun _ => K.val ^ σ) (K.val ^ a)) : K.Wander σ a f x :=
  h
end

end SymbolEst
end

namespace EstAuto

meta section
open scoped EO
open Lean Elab Tactic

scoped elab &"guard_symbol_order" : tactic => do
  let p ← getMainTarget
  unless !p.hasExprMVar && p.isAppOfArity ``LE.le 4 do failure
  let t := p.getArg! 0
  unless t.isAppOf ``Mask || t.isConstOf ``ENat do failure

scoped macro_rules
  | `(tactic| est_side) =>
    `(tactic| (guard_symbol_order; first | exact le_rfl | exact le_top | enat_omega))

end
end EstAuto

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
