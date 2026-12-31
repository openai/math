module

public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
import OAI.MathematicalPhysics.NewtonianGravity.NC.At

/-!
# The contracting-read grammar

We isolate the central algorithm of § "Parallel evaluation of the isolated passages"
as a theorem on short, very general recurrences.

* There are finitely many *fields*. Each lives on its domain in the state variable
  (`E`, real sup norm coordinates) and depends also on a parameter in `P`.
* The depth, and optionally address data, are specified by a word. For a
  nonempty word, there is an expression (one for each field and **leading**
  letter) computing that field in terms of fields for the tail word. Other
  than calls (reads) it uses only fixed analytic NC operations. In particular
  these expressions don't access the parameter directly.
* **Two analytic hypotheses**:
  1. Fields decay exponentially in depth (joint analytic bounds).
  2. Running a fixed expression with *zero* responses to reads (nominal run),
     each read's argument has derivative of norm ≤ 1/10 with respect to
     the input state.
* The root fields already have NC germs.

`Grammar.Spec` asserts uniform NC for arbitrary address input. Note that
the conclusion uses arbitrarily high (polynomial-bit) precision; e.g. the algorithms
give approximations with error at most 2^(-b), even b a polynomial in input size,
on binary-rational inputs (of polynomial bit length) satisfying the promise.

This grammar is tailored for the large-depth iteration in an installation.
It exploits smallness of true fields and contraction at nominal reads;
it doesn't need contraction in coefficient space. For application to
quantities of at most exponential growth, we will make input fields small
by damping per level. We use a single output type to avoid dependent typing.
-/

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Grammar

open Set Metric Filter NC


structure Model (S T P E F : Type) where
  /-- Parameter patch -/
  patch : Set P
  /-- State domains -/
  dom : T → Set E
  /-- Field -/
  f : T → List S → P × E → F

/-- `none` means nominal (zero reads). Otherwise, address and parameter. -/
abbrev Env (S P : Type) := Option (List S × P)

variable {S T P E F : Type}

namespace Model
variable (M : Model S T P E F)

def ok : Env S P → Prop
  | none => True
  | some (_, p) => p ∈ M.patch

/-- What a read returns. -/
def val [Zero F] (t : T) : Env S P → E → F
  | none, _ => 0
  | some (w, p), x => M.f t w (p, x)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

/-- Valid expression for parent reads from `dom t`. -/
inductive Term (t : T) : {G : Type} → [NormedAddCommGroup G] → [NormedSpace ℝ G] → [Coord G] →
    (Env S P → E → G) → Prop
  | input : Term t (fun _ x => x)
  | op {G H J : Type}
      [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
      [NormedAddCommGroup H] [NormedSpace ℝ H] [Coord H]
      [NormedAddCommGroup J] [NormedSpace ℝ J] [Coord J]
      {a : Env S P → E → G} {b : Env S P → E → H}
      (ha : Term t a) (hb : Term t b)
      (k : G × H → J)
      (hk : ∀ w, M.ok w → ∀ x ∈ M.dom t, NCAt k (a w x, b w x)) :
      Term t (fun w x => k (a w x, b w x))
  | read {a : Env S P → E → E} (ha : Term t a) (u : T)
      (maps : ∀ w, M.ok w → MapsTo (a w) (M.dom t) (M.dom u))
      (contracts : ∀ x ∈ M.dom t, ‖fderiv ℝ (a none) x‖ ≤ 1/10) :
      Term t (fun w x => M.val u w (a w x))

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]

structure Valid : Prop where
  compact : IsCompact M.patch
  domain (t) : IsCompact (M.dom t)
  regular (t) : M.dom t ⊆ closure (interior (M.dom t))
  norm (x : E) : ‖Coord.e E x‖ = ‖x‖
  seed (t) : ∀ z ∈ M.patch ×ˢ M.dom t, NCAt (M.f t []) z
  step (t : T) (s : S) : ∃ a, M.Term t a ∧
    ∀ w p x, M.f t (s :: w) (p, x) = a (some (w, p)) x
  decay (t) : ∃ r > 0, ∃ C > 0, ∀ w, ∀ z ∈ M.patch ×ˢ M.dom t,
    ABound r (M.f t w) z (C * (2 ^ w.length)⁻¹)

/-- Algorithm, including on a fixed spatial thickening of the domain. -/
def Fast [Encode S] : Prop :=
  ∃ r > 0, ∀ t,
    ∀ ⦃α : Type⦄ ⦃C : Ctx α⦄ ⦃w : α → List S⦄ ⦃x : α → P × E⦄,
    Runs .nc C w → RunsR .nc C x →
    (∀ᶠ a in C.l, x a ∈ M.patch ×ˢ thickening r (M.dom t)) →
    RunsR .nc C (fun a => M.f t (w a) (x a))

end Model

def Spec : Prop :=
  ∀ {S T P E F : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    [Finite S] [Finite T] [Encode S]
    (M : Model S T P E F),
    M.Valid → M.Fast

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Grammar

/-!
## Term helpers; NC germs for *fixed* addresses
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Grammar.Model

open Set NC

variable {S T P E F G H : Type} {M : Model S T P E F}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H] [Coord H]
variable {t : T} {a b : Env S P → E → G}

namespace Term

lemma congr (ha : M.Term t a) (h : ∀ w x, a w x = b w x) : M.Term t b :=
  (show a = b from funext fun w => funext (h w)) ▸ ha

lemma pair {b : Env S P → E → H} (ha : M.Term t a) (hb : M.Term t b) :
    M.Term t (fun w x => (a w x, b w x)) :=
  .op ha hb id (fun _ _ _ _ => .id)

lemma map (ha : M.Term t a) (k : G → H)
    (hk : ∀ w, M.ok w → ∀ x ∈ M.dom t, NCAt k (a w x)) :
    M.Term t (fun w x => k (a w x)) :=
  .op ha ha (fun y => k y.1) fun w hw x hx =>
    NCAt.fun_comp (hf := .fst .id) (hk w hw x hx)

lemma mapG (ha : M.Term t a) (k : G → H) (hk : ∀ y, NCAt k y) :
    M.Term t (fun w x => k (a w x)) :=
  .map ha k fun _ _ _ _ => hk _

lemma fst {c : Env S P → E → G × H} (hc : M.Term t c) :
    M.Term t (fun w x => (c w x).1) :=
  hc.mapG Prod.fst (fun _ => .fst .id)

lemma snd {c : Env S P → E → G × H} (hc : M.Term t c) :
    M.Term t (fun w x => (c w x).2) :=
  hc.mapG Prod.snd (fun _ => .snd .id)

lemma const {y : G} (hy : NCConst y) : M.Term t (fun _ _ => y) :=
  mapG input (fun _ => y) fun _ => .const hy

lemma zero : M.Term t (fun _ _ => (0 : G)) :=
  mapG input (fun _ => 0) fun _ => .zero

lemma add (ha : M.Term t a) (hb : M.Term t b) :
    M.Term t (fun w x => a w x + b w x) :=
  .op ha hb (fun y => y.1 + y.2) fun _ _ _ _ => .add (.fst .id) (.snd .id)

lemma sub (ha : M.Term t a) (hb : M.Term t b) :
    M.Term t (fun w x => a w x - b w x) :=
  .op ha hb (fun y => y.1 - y.2) fun _ _ _ _ => .sub (.fst .id) (.snd .id)

lemma smul {b : Env S P → E → ℝ} (hb : M.Term t b) (ha : M.Term t a) :
    M.Term t (fun w x => b w x • a w x) :=
  .op hb ha (fun y => y.1 • y.2) fun _ _ _ _ => .smul (.fst .id) (.snd .id)

lemma nominal (ha : M.Term t a) (x : E) (hx : x ∈ M.dom t) : NCAt (a none) x := by
  induction ha with
  | input => exact .id
  | op _ _ k hk iha ihb =>
    exact NCAt.fun_comp (hf := iha.pair ihb) (hk none trivial _ hx)
  | read => exact .zero

end Term

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [Coord P]

lemma Term.actual (ha : M.Term t a) {w : List S}
    (hf : ∀ u, ∀ z ∈ M.patch ×ˢ M.dom u, NCAt (M.f u w) z)
    (z : P × E) (hz : z ∈ M.patch ×ˢ M.dom t) :
    NCAt (fun y => a (some (w, y.1)) y.2) z := by
  induction ha with
  | input => exact .snd .id
  | op _ _ k hk iha ihb =>
    exact NCAt.fun_comp (hf := iha.pair ihb) (hk (some (w, z.1)) hz.1 _ hz.2)
  | read _ u maps _ ih =>
    exact NCAt.fun_comp (hf := NCAt.pair (.fst .id) ih)
      (hf u _ ⟨hz.1, maps (some (w, z.1)) hz.1 hz.2⟩)

lemma Valid.ncAt (h : M.Valid) (t : T) (w : List S) :
    ∀ z ∈ M.patch ×ˢ M.dom t, NCAt (M.f t w) z := by
  induction w generalizing t with
  | nil => exact h.seed t
  | cons s w ih =>
    obtain ⟨a, ha, hf⟩ := h.step t s
    have he : M.f t (s :: w) = (fun y => a (some (w, y.1)) y.2) :=
      funext fun y => hf w _ _
    rw [he]
    exact ha.actual ih

end OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Parallel.Grammar.Model
