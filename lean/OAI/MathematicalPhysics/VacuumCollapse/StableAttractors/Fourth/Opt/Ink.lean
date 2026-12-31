module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

/-!
# Soft symbol bookkeeping

Implementation tool for constructing the optical boxes. The main predicates
here are jet bounds of the type in `Gauge.Sym`, with two tiers of prices
and a soft loss chosen from a ladder, thus avoiding having to give a
formula for the precise loss absorbed at each step of a derivation.

The sharp tier measures the jets up to specified (or all) orders.
The coarse tier, also carried, contains all jets but permits larger losses.

Thus the ledger.

### Usage

* `B.Ink n i f x c s`: size s, cap (derivative costs) c. In each tier,
  the price is this with current fee applied both to size and cap.
  E.g., in sharp tier, fee `q := B.loss .sharp i`; through n derivatives
  (or all if `B.full`), bound in gauge `B.g` by `q * s` times product
  of `q * c l`, l ranging over the derivative word. UCAt regularity
  as usual.
* `Stroke` for drift; `Route` to pull estimates through a map.
* Same size and cap across tiers. Can be a compromise; you might start
  with larger cap/sizes for the coarse tier and spend a tick to absorb
  this into a coarser fee (`B.wide`). See e.g. `Sheaf.lean` on buying widths.
* Fee increases with tick, absorbing a factor of itself, its 10th power etc.
  Thus arithmetic is as with ordinary symbols, just spending ticks.
  E.g., bilinear product +1, additive 0, pd +1, composition +1.
* Use `est` or the specialist wrapper `stain`.
  For Ink, tick and size are output, cap and derivative budget input.
  E.g., `stain` proves an Ink bound on a product by weakening the one
  using the product size and the max tick plus one (estimate synthesis);
  use `stain [hf, hg] using [h]` to give explicit Ink inputs and fact h
  for `dominance`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

@[expose] public section
noncomputable section

open Gauge Filter Topology
open scoped Accelerate

inductive Tier
  | sharp
  | coarse
  deriving DecidableEq

/-- Losses are allowed to escalate quickly from one tick to the next;
we will use instance ladders where a sufficiently large *fixed* number
of ticks still fit well before the final price. -/
structure Ledger where
  g : Gauge
  /-- Also need sharp results to every order? (On short arcs.) -/
  full : Bool
  loss : Tier → ℕ → ℋ ℝ
  paid (t i) : g.Dom (1 : ℋ ℝ) (loss t i)
  wide (t i) : g.Dom (loss t i ^ 100) (loss t (i + 1))
  rich (t i) : g.Dom (loss .sharp i) (loss t i)

namespace Ledger
open scoped Dominance Est

def order (B : Ledger) (t : Tier) (n : ℕ) : ℕ∞ :=
  if B.full ∨ t = .coarse then ⊤ else n

theorem order_mono (B : Ledger) (t : Tier) : Monotone (B.order t) := by
  intro i j h
  unfold order
  split
  · exact le_rfl
  · exact_mod_cast h

theorem order_succ (B : Ledger) (t : Tier) (n : ℕ) :
    B.order t (n + 1) = B.order t n + 1 := by
  unfold order
  split
  · exact (top_add _).symm
  · exact Nat.cast_add_one _

theorem order_coarse (B : Ledger) (n : ℕ) : B.order .coarse n = ⊤ := by
  simp [order]

theorem growth (B : Ledger) (t : Tier) {i j : ℕ} (h : i ≤ j) :
    B.g.Dom (B.loss t i) (B.loss t j) := by
  induction h with
  | refl => exact .refl
  | @step j _ ih =>
    refine ih.trans (?_ : B.g.Dom (B.loss t j) (B.loss t (j + 1)))
    dominance only [B.paid t j, B.wide t j]

private theorem accrue (B : Ledger) (t : Tier) (i : ℕ) (a : ℋ ℝ) :
    B.g.Dom a (B.loss t i * a) :=
  ((B.paid t i).mul_right a).congr (Ev.all (one_mul a))

private theorem advance (B : Ledger) (t : Tier) {i : ℕ} (a : ℋ ℝ) :
    B.g.Dom (B.loss t i * a) (B.loss t (i + 1) * a) :=
  (B.growth t (Nat.le_succ i)).mul_right a

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Two-tier symbol bound. A loss is allowed at the value level and
additionally per derivative, but with differing stringency depending
on the tier. Both precision and loss allowance can vary (and are
tracked separately): n = derivative budget, i = loss tick number. -/
@[estimate f +n +c -s -i]
def Ink (B : Ledger) (n i : ℕ) (f : ℋ (E → F)) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (s : ℋ ℝ) : Prop :=
  ∀ t, B.g.Sym (B.order t n) f x (fun l => B.loss t i * c l) (B.loss t i * s)

/-- As `Ink` but omitting value bounds; the positive-order strokes. -/
def Stroke (B : Ledger) (n i : ℕ) (f : ℋ (E → F)) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (s : ℋ ℝ) : Prop :=
  ∀ t, B.g.Drift (B.order t n) f x (fun l => B.loss t i * c l) (B.loss t i * s)

variable {B : Ledger} {n m i j : ℕ} {f f' : ℋ (E → F)} {x : ℋ E}
  {c c' : ℋ (ι → ℝ)} {s s' : ℋ ℝ}

/-! ### Basic manipulation

As for symbols, we provide parallel API for the positive-order version.
-/

theorem Ink.uc (h : B.Ink n i f x c s) : UCAt ⊤ f x :=
  B.order_coarse n ▸ (h .coarse).uc

theorem Ink.val (h : B.Ink n i f x c s) :
    B.g.Dom (f x) (B.loss .sharp i * s) :=
  (h .sharp).val

theorem Ink.stroke (h : B.Ink n i f x c s) : B.Stroke n i f x c s :=
  fun t => (h t).drift

theorem Stroke.ink (h : B.Stroke n i f x c s)
    (hv : B.g.Dom (f x) (B.loss .sharp i * s)) : B.Ink n i f x c s :=
  fun t => (h t).sym (hv.trans ((B.rich t i).mul_right s))

namespace Ink

theorem lower (h : B.Ink n i f x c s) (h' : m ≤ n) : B.Ink m i f x c s :=
  fun t => (h t).lower (B.order_mono t h')

theorem mono (h : B.Ink n i f x c s) (h' : B.g.Dom s s') : B.Ink n i f x c s' :=
  fun t => (h t).mono (h'.mul_left _)

theorem cost (h : B.Ink n i f x c s) (h' : ∀ l, B.g.Dom (c l) (c' l)) :
    B.Ink n i f x c' s :=
  fun t => (h t).cost fun l => (h' l).mul_left _

theorem tick (h : B.Ink n i f x c s) (h' : i ≤ j) : B.Ink n j f x c s :=
  fun t => ((h t).cost fun l => (B.growth t h').mul_right (c l)).mono
    ((B.growth t h').mul_right s)

theorem congr (h : B.Ink n i f x c s) (he : Ev (f' =ᶠ[𝓝 x] f)) :
    B.Ink n i f' x c s :=
  fun t => (h t).congr he

theorem add (h : B.Ink n i f x c s) (h' : B.Ink n i f' x c s) :
    B.Ink n i (fun y => f y + f' y) x c s :=
  fun t => (h t).add (h' t)

end Ink

namespace Stroke

theorem lower (h : B.Stroke n i f x c s) (h' : m ≤ n) : B.Stroke m i f x c s :=
  fun t => (h t).lower (B.order_mono t h')

theorem mono (h : B.Stroke n i f x c s) (h' : B.g.Dom s s') : B.Stroke n i f x c s' :=
  fun t => (h t).mono (h'.mul_left _)

theorem cost (h : B.Stroke n i f x c s) (h' : ∀ l, B.g.Dom (c l) (c' l)) :
    B.Stroke n i f x c' s :=
  fun t => (h t).cost fun l => (h' l).mul_left _

theorem tick (h : B.Stroke n i f x c s) (h' : i ≤ j) : B.Stroke n j f x c s :=
  fun t => ((h t).cost fun l => (B.growth t h').mul_right (c l)).mono
    ((B.growth t h').mul_right s)

theorem congr (h : B.Stroke n i f x c s) (he : Ev (f' =ᶠ[𝓝 x] f)) :
    B.Stroke n i f' x c s :=
  fun t => (h t).congr he

theorem add (h : B.Stroke n i f x c s) (h' : B.Stroke n i f' x c s) :
    B.Stroke n i (fun y => f y + f' y) x c s :=
  fun t => (h t).add (h' t)

end Stroke

@[est_weaken] theorem Ink.weaken (h : B.Ink n i f x c s) (h₁ : m ≤ n) (h₂ : i ≤ j)
    (hc : ∀ l, B.g.Dom (c l) (c' l)) (hs : B.g.Dom s s') : B.Ink m j f x c' s' :=
  (((h.lower h₁).tick h₂).cost hc).mono hs

theorem Stroke.coord_self (l : ι)
    (h : B.g.Dom (1 : ℋ ℝ) (B.loss .sharp i * (s * c l))) :
    B.Stroke n i (fun y => Axes.coord l y) x c s :=
  fun t => .coord_self _ (by dominance only [h, B.rich t i, B.paid t i])

theorem Ink.of_sym (h : B.g.Sym ⊤ f x c s) : B.Ink n i f x c s :=
  fun t => ((h.lower le_top).cost fun _ => B.accrue t i _).mono (B.accrue t i _)

/-! ### Earning against next tick

Typically, the sharp fee of the current tick is an available budget to pay
for a change of size or of derivative costs.
-/

theorem pay (B : Ledger) (t : Tier) {i j : ℕ} (h : i < j)
    {a b : ℋ ℝ} (h' : B.g.Dom a (B.loss .sharp i * b)) :
    B.g.Dom (B.loss t i * a) (B.loss t j * b) := by
  refine Dom.trans ?_ ((B.growth t (show i + 1 ≤ j from h)).mul_right b)
  dominance only [B.paid t i, B.wide t i, B.rich t i, h']

theorem Stroke.pay (h : B.Stroke n i f x c s)
    (hs : B.g.Dom s (B.loss .sharp i * s')) : B.Stroke n (i + 1) f x c s' :=
  fun t => ((h t).mono (B.pay t (Nat.lt_succ_self i) hs)).cost fun l => B.advance t (c l)

theorem Stroke.pay_cost (h : B.Stroke n i f x c s)
    (hc : ∀ l, B.g.Dom (c l) (B.loss .sharp i * c' l)) :
    B.Stroke n (i + 1) f x c' s :=
  fun t => ((h t).mono (B.advance t _)).cost fun l => B.pay t (Nat.lt_succ_self i) (hc l)

theorem Ink.pay (h : B.Ink n i f x c s)
    (hs : B.g.Dom s (B.loss .sharp i * s')) : B.Ink n (i + 1) f x c s' :=
  (h.stroke.pay hs).ink (h.val.trans (B.pay .sharp (Nat.lt_succ_self i) hs))

theorem Ink.pay_cost (h : B.Ink n i f x c s)
    (hc : ∀ l, B.g.Dom (c l) (B.loss .sharp i * c' l)) :
    B.Ink n (i + 1) f x c' s :=
  (h.stroke.pay_cost hc).ink (h.tick (Nat.le_succ i)).val

/-! ### Symbolic algebra -/

variable {G H κ : Type}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {g : ℋ (E → G)}

namespace Ink

private theorem heft (B : Ledger) (t : Tier) (i : ℕ) (s s' : ℋ ℝ) :
    B.g.Dom (B.loss t i * s * (B.loss t i * s'))
      (B.loss t (i + 1) * (s * s')) := by
  dominance only [B.paid t i, B.wide t i]

theorem bilinear (hf : B.Ink n i f x c s) (hg : B.Ink n j g x c s')
    (L : F →L[ℝ] G →L[ℝ] H) :
    B.Ink n (max i j + 1) (fun y => L (f y) (g y)) x c (s * s') := by
  intro t
  have h := hf.tick (le_max_left i j) t
  have h' := hg.tick (le_max_right i j) t
  exact ((h.bilinear h' L).mono (heft B t _ _ _)).cost fun l => B.advance t (c l)

@[est] theorem eval {f : ℋ (E → G →L[ℝ] F)} (hf : B.Ink n i f x c s)
    (hg : B.Ink n j g x c s') :
    B.Ink n (max i j + 1) (fun y => f y (g y)) x c (s * s') :=
  hf.bilinear hg (.id ..)

@[est] theorem smul {f : ℋ (E → ℝ)} (hf : B.Ink n i f x c s)
    (hg : B.Ink n j g x c s') :
    B.Ink n (max i j + 1) (fun y => f y • g y) x c (s * s') :=
  hf.bilinear hg (.lsmul ℝ ℝ)

@[est] theorem mul {f g : ℋ (E → ℝ)} (hf : B.Ink n i f x c s)
    (hg : B.Ink n j g x c s') :
    B.Ink n (max i j + 1) (fun y => f y * g y) x c (s * s') :=
  hf.smul hg

@[est] theorem clm (h : B.Ink n i f x c s) (L : F →L[ℝ] G) :
    B.Ink n i (fun y => L (f y)) x c s :=
  fun t => (h t).clm L

@[est] theorem neg (h : B.Ink n i f x c s) :
    B.Ink n i (fun y => -f y) x c s :=
  fun t => (h t).neg

private theorem comb
    (hf : B.Ink n i f x c s) (hg : B.Ink n j g x c s') :
    B.Ink n (max i j) f x c (max |s| |s'|) ∧
    B.Ink n (max i j) g x c (max |s| |s'|) :=
  ⟨(hf.tick (le_max_left i j)).mono (by dominance only),
   (hg.tick (le_max_right i j)).mono (by dominance only)⟩

@[est] theorem plus (hf : B.Ink n i f x c s) (hf' : B.Ink n j f' x c s') :
    B.Ink n (max i j) (fun y => f y + f' y) x c (max |s| |s'|) :=
  (comb hf hf').1.add (comb hf hf').2

@[est] theorem sub (hf : B.Ink n i f x c s) (hf' : B.Ink n j f' x c s') :
    B.Ink n (max i j) (fun y => f y - f' y) x c (max |s| |s'|) := by
  simp only [sub_eq_add_neg]
  exact hf.plus hf'.neg

theorem const {a : ℋ F} (h : B.g.Dom a (B.loss .sharp i * s)) :
    B.Ink n i (fun _ => a) x c s :=
  Stroke.ink (fun _ => .const _) h

theorem const' {a : ℋ F} (h : B.g.Dom a s) :
    B.Ink n i (fun _ => a) x c s :=
  const (h.trans (B.accrue .sharp i _))

@[est low] theorem fixed (a : F) :
    B.Ink n 0 (fun _ => a) x c 1 :=
  const' (Dom.const a)

@[est] theorem zero : B.Ink n 0 (fun _ => (0 : F)) x c 0 :=
  const .zero

@[est 10] theorem hyper (a : ℋ F) : B.Ink n 0 (fun _ => a) x c ‖a‖ :=
  const' .self_norm

@[est] theorem pair (hf : B.Ink n i f x c s) (hg : B.Ink n j g x c s') :
    B.Ink n (max i j) (fun y => (f y, g y)) x c (max |s| |s'|) :=
  fun t => ((comb hf hg).1 t).prodMk ((comb hf hg).2 t)

@[est] theorem fst {f : ℋ (E → F × G)} (h : B.Ink n i f x c s) :
    B.Ink n i (fun y => (f y).1) x c s :=
  h.clm (.fst ℝ F G)

@[est] theorem snd {f : ℋ (E → F × G)} (h : B.Ink n i f x c s) :
    B.Ink n i (fun y => (f y).2) x c s :=
  h.clm (.snd ℝ F G)

@[est] theorem apply [Fintype κ] {f : ℋ (E → κ → F)} (h : B.Ink n i f x c s)
    (p : κ) : B.Ink n i (fun y => f y p) x c s :=
  h.clm (.proj p)

theorem pi [Fintype κ] {f : ℋ (E → κ → F)}
    (h : ∀ p, B.Ink n i (fun y => f y p) x c s) : B.Ink n i f x c s :=
  fun t => Sym.pi fun p => h p t

@[est] theorem assemble [Fintype κ] {f : ℋ (κ → E → F)}
    (h : ∀ p, B.Ink n i (f p) x c s) :
    B.Ink n i (fun y p => f p y) x c s :=
  pi h

@[est] theorem sum (z : Finset κ) {f : ℋ (κ → E → F)}
    (h : ∀ p ∈ z, B.Ink n i (f p) x c s) :
    B.Ink n i (fun y => ∑ p ∈ z, f p y) x c s :=
  fun t => Sym.sum z fun p hp => h p hp t

end Ink

theorem Stroke.pd (h : B.Stroke (n + 1) i f x c s) (l : ι) :
    B.Ink n (i + 1) (pd l f) x c (s * c l) :=
  fun t => (((h t).pd l (B.order_succ t n).ge).mono (Ink.heft B t _ _ _)).cost
    fun _ => B.advance t _

@[est] theorem Ink.pd (h : B.Ink (n + 1) i f x c s) (l : ι) :
    B.Ink n (i + 1) (pd l f) x c (s * c l) :=
  h.stroke.pd l

/-! ### Composition -/

/-- Use one tick to reallocate more loss onto the costs and obtain
a precise size bound on positive derivatives. -/
theorem Stroke.shrink (h : B.Stroke n i f x c s) (t : Tier)
    (hs : B.g.Dom s (B.loss t i * s')) :
    B.g.Drift (B.order t n) f x (fun l => B.loss t (i + 1) * c l) s' :=
  (h t).reprice
    (fun l => B.advance t (c l))
    fun _ => by dominance only [B.paid t i, B.wide t i, hs]

theorem Stroke.clm (h : B.Stroke n i f x c s) (L : F →L[ℝ] G) :
    B.Stroke n i (fun y => L (f y)) x c s :=
  fun t => (h t).clm L

section
variable [Axes F κ]
  {d d' : ℋ (κ → ℝ)} {g : ℋ (F → G)}

/-- Receives symbols of destination costs d. Think: drift into
each coordinate of size at most the respective width (stroke at that
size; no condition on value). -/
@[estimate f +n +c +d -i]
def Route (B : Ledger) (n i : ℕ) (f : ℋ (E → F)) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (d : ℋ (κ → ℝ)) : Prop :=
  ∀ l, ∃ s : ℋ ℝ,
    B.Stroke n i (fun y => Axes.coord l (f y)) x c s ∧
    B.g.Dom (d l * s) 1

namespace Route

@[est_weaken] theorem weaken (h : B.Route n i f x c d) (h₁ : m ≤ n) (h₂ : i ≤ j)
    (hc : ∀ l, B.g.Dom (c l) (c' l)) (hd : ∀ l, B.g.Dom (d' l) (d l)) :
    B.Route m j f x c' d' := by
  intro l
  obtain ⟨s, hf, hs⟩ := h l
  exact ⟨s, ((hf.lower h₁).tick h₂).cost hc, ((hd l).mul_right _).trans hs⟩

theorem tick (h : B.Route n i f x c d) (h' : i ≤ j) : B.Route n j f x c d :=
  h.weaken le_rfl h' (fun _ => .refl) (fun _ => .refl)

theorem of_stroke (h : B.Stroke n i f x c s) (hd : ∀ l, B.g.Dom (d l * s) 1) :
    B.Route n i f x c d :=
  fun l => ⟨s, h.clm _, hd l⟩

theorem fits [Fintype κ] (h : B.Route n i f x c d) (t : Tier) :
    B.g.Fits (B.order t n) f x (fun l => B.loss t (i + 1) * c l)
      (fun l => B.loss t i * d l) := by
  refine Fits.of_coord fun l => ?_
  obtain ⟨s, hf, hs⟩ := h l
  exact ⟨s / B.loss t i, hf.shrink t (by dominance only [B.paid t i]),
    by dominance only [B.paid t i, hs]⟩

end Route

variable [Fintype κ]

theorem Stroke.comp (hg : B.Stroke n i g (f x) d s) (hf : B.Route n j f x c d) :
    B.Stroke n (max i j + 1) (fun y => g (f y)) x c s :=
  fun t => ((hg.tick (le_max_left i j) t).comp
    ((hf.tick (le_max_right i j)).fits t)).mono (B.advance t _)

@[est low] theorem Ink.comp (hg : B.Ink n i g (f x) d s) (hf : B.Route n j f x c d) :
    B.Ink n (max i j + 1) (fun y => g (f y)) x c s :=
  (hg.stroke.comp hf).ink (hg.tick ((le_max_left i j).trans (Nat.le_succ _))).val

theorem Route.comp {μ : Type} [Axes G μ] {e : ℋ (μ → ℝ)}
    (hg : B.Route n i g (f x) d e) (hf : B.Route n j f x c d) :
    B.Route n (max i j + 1) (fun y => g (f y)) x c e := by
  intro l
  obtain ⟨s, h, hs⟩ := hg l
  exact ⟨s, h.comp hf, hs⟩

end

/-- Use this abbrev at hypotheses of an `est` rule so that they are treated
as side conditions (as opposed to recursive estimate synthesis on `Dom`). -/
abbrev Pays (P : Gauge) (s s' : ℋ ℝ) := P.Dom s s'

@[est low] theorem Ink.route [Axes F κ] {d : ℋ (κ → ℝ)}
    (h : B.Ink n i f x c s) (hd : ∀ l, Pays B.g (d l * s) 1) : B.Route n i f x c d :=
  Route.of_stroke h.stroke hd

namespace Ink

/-- As in `Stroke.shrink`: extract a precise size bound in either tier,
given the corresponding value bound. -/
theorem sharp (h : B.Ink n i f x c s') (t : Tier) (hv : B.g.Dom (f x) s)
    (hs : B.g.Dom s' (B.loss t i * s)) :
    B.g.Sym (B.order t n) f x (fun l => B.loss t (i + 1) * c l) s :=
  (h.stroke.shrink t hs).sym hv

@[est] theorem inv {f : ℋ (E → ℝ)} (h : B.Ink n i f x c s)
    (hs : Pays B.g s (f x)) (hne : Ev (f x ≠ 0)) :
    B.Ink n (i + 1) (fun y => (f y)⁻¹) x c (f x)⁻¹ := by
  intro t
  have hd := h.sharp t .refl (hs.trans (B.accrue t i _))
  exact (hd.inv .self_norm hne).mono (B.accrue ..)

@[est] theorem div {f g : ℋ (E → ℝ)} (hf : B.Ink n i f x c s) (hg : B.Ink n j g x c s')
    (hs : Pays B.g s' (g x)) (hne : Ev (g x ≠ 0)) :
    B.Ink n (max i (j + 1) + 1) (fun y => f y / g y) x c (s * (g x)⁻¹) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hs hne)

@[est] theorem rpow {f : ℋ (E → ℝ)} (h : B.Ink n i f x c s)
    (hs : Pays B.g s (f x)) (hp : Ev (0 < f x)) (a : ℝ) :
    B.Ink n (i + 1) (fun y => f y ^ a) x c (f x ^ a) :=
  fun t => ((h.stroke.shrink t (hs.trans (B.accrue ..))).rpow .refl hp a).mono (B.accrue ..)

@[est] theorem sqrt {f : ℋ (E → ℝ)} (h : B.Ink n i f x c s)
    (hs : Pays B.g s (f x)) (hp : Ev (0 < f x)) :
    B.Ink n (i + 1) (fun y => Real.sqrt (f y)) x c (Real.sqrt (f x)) := by
  simp only [Real.sqrt_eq_rpow]
  exact h.rpow hs hp _

@[est] theorem pow {f : ℋ (E → ℝ)} (h : B.Ink n i f x c s) (p : ℕ) :
    B.Ink n (i + p) (fun y => f y ^ p) x c (s ^ p) := by
  induction p with
  | zero =>
    simp only [pow_zero]
    exact const' (Dom.const _)
  | succ p ih =>
    simp only [pow_succ]
    exact (ih.mul h).tick (by omega)

theorem smooth [FiniteDimensional ℝ F] (h : B.Ink n i f x c 1)
    {g : F → G} {S : Set F} (hg : COn ⊤ g S) (hs : B.g.Safe S (f x)) :
    B.Ink n (i + 1) (fun y => g (f y)) x c 1 := by
  intro t
  have hd := h.stroke.shrink t (B.accrue ..)
  exact (hd.smooth (fun y hy => (hg y hy).lower le_top) hs).mono (B.accrue ..)

end Ink

/-! ### Tactic -/

/-- `stain [hs] using [ds]` where each list of arguments is optional:
`est_core [hs]`, then try to close the side conditions by reflexivity
of domination, `est_basic` (fast assumption), `decide` on natural-number
inequalities, or `dominance only [ds]` (so facts needed here should be
given in this *second* list). Import Calc.Dominance in the elaboration
module too.

Primarily for use as a terminal tactic. As with `est` use `est_core`
instead if you want manual side discharge; given the simplicity of many
side conditions it's often convenient to let `stain` tackle these and
work manually on a remaining one. -/
scoped syntax &"stain" (" [" term,* "]")? (&" using" " [" term,* "]")? : tactic

macro_rules
  | `(tactic| stain $[[$hs,*]]? $[using [$ds,*]]?) =>
    `(tactic| est_core $[[$hs,*]]? <;> try
      intros
      first
      | with_reducible_and_instances apply Gauge.Dom.refl
      | est_basic
      | (guard_target = (_ : ℕ) ≤ _; decide)
      | dominance only $[[$ds,*]]?)

end Ledger

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
