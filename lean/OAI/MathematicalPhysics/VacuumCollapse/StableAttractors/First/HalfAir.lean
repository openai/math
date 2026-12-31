module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition

/-!
# Unit-cost symbol estimates

`Air x r f`: smooth function at `x` with all jets dominated by `r`
(up to soft losses).

`Fresh x f`: same with `r = 1`. Has its own `est` rules so that in
long product proofs no scale factors need to be tracked.

Shared by frame, propagation, and division estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open scoped Est

open Filter Topology Gauge
open scoped Accelerate

variable [Run]
attribute [local instance] Run.curr

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Axes P ι]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section

/-- Symbol at unit cost. -/
abbrev Air (x : ℋ P) (r : ℋ ℝ) (f : ℋ (P → E)) :=
  N.g.Sym ⊤ f x (fun _ => 1) r

variable {x : ℋ P} {r : ℋ ℝ} {f : ℋ (P → E)}

-- Sym.congr uses reversed germ equality.

lemma Air.repl {g : ℋ (P → E)} (hf : Air x r f) (h : Ev (f = g)) :
    Air x r g :=
  hf.congr (h.mono fun he => Eventually.of_forall fun _ => congrFun he.symm _)

lemma Air.of_sub {g : ℋ (P → E)} (hd : Air x r (f - g)) (hg : Air x r g) : Air x r f := by
  simpa only [Pi.sub_apply, sub_add_cancel] using! hd.add hg

lemma Air.word (hf : Air x r f) (w : List ι) : Air x r (pds w f) := by
  simpa using! hf.pds (l := ⊤) w le_top

lemma Air.ev_diff (hf : Air x r f) :
    Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :=
  (hf.uc 1 le_top).mono fun h => h.ev_nat.mono fun _ h => h.diff (by simp)

lemma Air.choose {J : Type} [Fintype J] {f : ℋ (P → J → E)}
    (hf : Air x r f) (i : ℋ J) :
    Air x r (fun y => f y i) := by
  obtain ⟨j, hj⟩ := Ev.exists_const i
  exact Air.repl (hf.apply j) (by evt [hj]; rw [hj])

end

/-- Unit-cost symbol at unit size. -/
@[estimate f]
abbrev Fresh (x : ℋ P) (f : ℋ (P → E)) := Air x 1 f

namespace Fresh
open scoped Dominance
variable {x : ℋ P} {f g : ℋ (P → E)}

@[est high] lemma fixed (e : E) : Fresh x (fun _ => e) := Sym.fixed e

@[est] lemma const {e : ℋ E} (h : N.g.Dom e (1 : ℋ ℝ)) : Fresh x (fun _ => e) := Sym.const h

@[est] lemma add (hf : Fresh x f) (hg : Fresh x g) :
    Fresh x (fun y => f y + g y) := Sym.add hf hg

@[est] lemma sub (hf : Fresh x f) (hg : Fresh x g) :
    Fresh x (fun y => f y - g y) := Sym.sub hf hg

@[est] lemma neg (hf : Fresh x f) :
    Fresh x (fun y => -f y) := Sym.neg hf

@[est] lemma smul {a : ℋ (P → ℝ)} (ha : Fresh x a) (hf : Fresh x f) :
    Fresh x (fun y => a y • f y) := by
  simpa only [one_mul] using Sym.smul ha hf

@[est] lemma csmul [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {a : ℋ (P → ℂ)} (ha : Fresh x a) (hf : Fresh x f) :
    Fresh x (fun y => a y • f y) := by
  simpa only [one_mul] using Sym.smul ha hf

@[est] lemma pair {k : ℋ (P → F)} (hf : Fresh x f) (hk : Fresh x k) :
    Fresh x (fun y => (f y, k y)) := hf.prodMk hk

@[est] lemma clm (hf : Fresh x f) (L : E →L[ℝ] F) :
    Fresh x (fun y => L (f y)) := Sym.clm hf L

@[est] lemma fst {k : ℋ (P → E × F)} (h : Fresh x k) :
    Fresh x (fun y => (k y).1) := Sym.fst h

@[est] lemma snd {k : ℋ (P → E × F)} (h : Fresh x k) :
    Fresh x (fun y => (k y).2) := Sym.snd h

section
variable {κ : Type} [Fintype κ]

@[est] lemma sum (a : κ → ℋ (P → E)) (h : ∀ i, Fresh x (a i)) :
    Fresh x (fun y => ∑ i, a i y) := Sym.sum _ (fun i _ => h i)

@[est] lemma pi (a : κ → ℋ (P → E)) (h : ∀ i, Fresh x (a i)) :
    Fresh x (fun y i => a i y) := Sym.pi h

@[est low] lemma apply {a : ℋ (P → κ → E)} (h : Fresh x a) (i : κ) :
    Fresh x (fun y => a y i) := h.clm (.proj i)

end

@[est] lemma id [Fintype ι] (hx : N.g.Dom x (1 : ℋ ℝ)) :
    Fresh x (fun y => y) := Drift.id.sym hx

@[est 5] lemma thenDo {κ : Type} [Fintype κ] [Axes E κ]
    {k : ℋ (E → F)} (hf : Fresh x f) (hk : Fresh (f x) k) :
    Fresh x (fun y => k (f y)) := hk.comp (f := f) hf.drift.fits_one

variable {a b : ℋ (P → ℝ)}

@[est] lemma mul (ha : Fresh x a) (hb : Fresh x b) :
    Fresh x (fun y => a y * b y) := ha.smul hb

@[est] lemma inv (ha : Fresh x a) (hl : N.Lo 0 (a x)) :
    Fresh x (fun y => (a y)⁻¹) := by
  simpa only [inv_one] using Sym.inv ha (by dominance only [hl]) hl.ne_zero

@[est] lemma div (ha : Fresh x a) (hb : Fresh x b) (hl : N.Lo 0 (b x)) :
    Fresh x (fun y => a y / b y) := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.inv hl)

lemma inv_sqrt (ha : Fresh x a) (hl : N.Lo 0 (a x)) (hp : Ev (0 < a x)) :
    Fresh x (fun y => (Real.sqrt (a y))⁻¹) := by
  have d : N.g.Dom (Real.sqrt (a x)) 1 := by dominance only [ha.val, hp]
  have s := (ha.drift.sqrt (by dominance only [hl]) hp).mono d
  exact Fresh.inv s (by dominance only [hl, hp])

@[est] lemma transition (ha : Fresh x a) :
    Fresh x (fun y => Real.smoothTransition (a y)) :=
  ha.drift.smoothTransition

@[est] lemma pow (ha : Fresh x a) (n : ℕ) :
    Fresh x (fun y => a y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (fixed (x := x) (1:ℝ))
  | succ n ih => simpa only [pow_succ] using ih.mul ha

@[est] lemma dot {d : ℕ} {a b : ℋ (P → X d)} (ha : Fresh x a) (hb : Fresh x b) :
    Fresh x (fun y => a y ⬝ᵥ b y) := by unfold dotProduct; est

@[est] lemma tail {d : ℕ} {a : ℋ (P → X (d+1))} (ha : Fresh x a) :
    Fresh x (fun y => (a y).tail) := ha.clm (X.tailL _)

@[est] lemma ofReal (ha : Fresh x a) :
    Fresh x (fun y => (a y : ℂ)) := ha.clm Complex.ofRealCLM

lemma cont (hf : Fresh x f) : Ev (ContinuousAt f x) :=
  (hf.uc 0 le_top).mono (fun h => h.continuousAt)

lemma of_tsupport (hf : Ev (x ∈ tsupport f) → Fresh x f) : Fresh x f := by
  by_cases h : Ev (x ∈ tsupport f)
  · exact hf h
  exact (fixed (0:E)).congr ((Ev.not_iff.mpr h).mono fun h => notMem_tsupport_iff_eventuallyEq.mp h)

lemma masked (ha : Fresh x a)
    (hf : Ev (x ∈ tsupport a) → Fresh x f) :
    Fresh x (fun y => a y • f y) :=
  of_tsupport fun h => ha.smul (hf (h.mono fun h => tsupport_smul_subset_left _ _ h))

end Fresh

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
