module

public import OAI.NumberTheory.BSD.C02.Charge.Gauge
public import OAI.NumberTheory.BSD.C02.Timbre.Spec
public import OAI.NumberTheory.BSD.C02.Chime.Core
public import OAI.NumberTheory.BSD.C02.Charge.BranchDepth
public import OAI.NumberTheory.RankCircuits.WCompiler

noncomputable section
set_option autoImplicit false

/-!
## Realizing a held finite symbol in a world
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits Spectrum

abbrev baseFrame : Frame scene :=
  { E := ℝ, apt := baseApt }

namespace Bell

variable [Timbre]
variable {p : Nat.Primes} {α : Type} [Finite α]
variable {A : Type} [CommRing A] [Algebra (Cp p) A]

/-- Full record of the alphabet at a point in the base plane. -/
def Retains (b : Bell p A) (x : Base) (φ : (α → Cp p) →ₐ[Cp p] A) : Prop :=
  b.Absorbs (send φ (record p id (loc x)))

namespace Retains

variable {b : Bell p A} {x : Base} {φ : (α → Cp p) →ₐ[Cp p] A}

omit [Timbre] in
lemma read (h : b.Retains x φ) (f : α → Cp p) {r} (hf : ∀ a, ‖f a‖ ≤ Real.exp (-r)) :
    b.Absorbs (tap p (φ f) (loc x) r) := by
  rw [← send_tap]
  apply Absorbs.mono h
  exact (send φ).monotone' (tap_le_record p _ _ _ _ (fun _ _ => congrArg f) hf)

omit [Timbre] in
lemma live (h : b.Retains x φ) (f : α → Cp p) : b.Live x (φ f) := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun a => ‖f a‖)).bddAbove
  have he : r ≤ Real.exp (- -r) := by
    rw [neg_neg]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp r)
  exact ⟨-r, h.read _ (fun a => (hr (Set.mem_range_self a)).trans he)⟩

omit [Timbre] in
lemma obs (h : b.Retains x φ) {β : Type} (f : α → β) :
    b.Absorbs (send φ (record p f (loc x))) :=
  Absorbs.mono h ((send φ).monotone' (record_le p _ (fun _ _ => congrArg f)))

omit [Timbre] in
lemma pull (h : b.Retains x φ) {β : Type} (f : α → β) :
    b.Retains x (φ.comp (pullAlg _ f)) := by
  rw [Retains, ← send_send]
  exact h.obs f

def symbol (h : b.Retains x φ) : (Timbre.model b x).Symbol α where
  val := {
    toFun := fun f => Timbre.val b x (φ f)
    map_zero' := by rw [map_zero, Timbre.val_zero]
    map_add' f g := by rw [map_add, Timbre.val_add (h.live f) (h.live g)]
    map_one' := by rw [map_one, Timbre.val_one]
    map_mul' f g := by rw [map_mul, Timbre.val_mul (h.live f) (h.live g)]
    commutes' c := by rw [AlgHom.commutes, Timbre.val_scalar]
  }
  bound f c hc hf := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro d hd
    have e : Real.exp (- -Real.log d) = d := by rw [neg_neg, Real.exp_log (hc.trans_lt hd)]
    rw [← e]
    exact Timbre.norm_val_le (h.read f (fun a => by rw [e]; exact (hf a).trans hd.le))

end Retains

def world (b : Bell p A) (x : Base) (φ : (α → Cp p) →ₐ[Cp p] A)
    (h : b.Retains x φ) : World scene p α :=
  ⟨_, h.symbol⟩

variable (b : Bell p A) (x : Base) (φ : (α → Cp p) →ₐ[Cp p] A) (h : b.Retains x φ)

lemma world_model : (b.world x φ h).M = Timbre.model b x := rfl

lemma world_val (f) : (b.world x φ h).x.val f = Timbre.val b x (φ f) := rfl

lemma world_eval (w : Word scene (Cp p) α) :
    (b.world x φ h).x.eval w = Timbre.play b x (Timbre.Term.ofWord φ w) :=
  (Timbre.Term.eval_ofWord φ h.symbol (fun _ => rfl) w).symm

lemma world_pull {β : Type} [Finite β] (f : α → β) :
    b.world x _ (h.pull f) = (b.world x φ h).map f := rfl

variable {b x φ}

omit [Timbre] in
include h in
lemma Retains.term_live (w : Word scene (Cp p) α) :
    (Timbre.Term.ofWord φ w).All (b.Live x) :=
  (Timbre.Term.all_ofWord ..).mpr (Word.all_of_forall h.live w)

end Bell
end OAI.NumberTheory.BSD.C02

end

/-!
## Product integrals of cell actions

Raw definitions for interpreting profiles. Later, we prove convergence
and bounds for this construction on any `Rung` satisfying simple
properties, in particular:

1. Cut multiplicativity in the cell.
2. Monotone dependence only on positive parts of threshold.
3. Empty cell or zero threshold gives the common base.
4. Increasing threshold by t ≥ 0 on U costs at most `K * Λ(U) * t`.

In particular, we will verify these properties and use this convergence
theorem for every rung arising from the Cart semantics on finite alphabets.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C02.Sampler

open Filter Bell RankCircuits
open scoped Classical

variable {p : Nat.Primes} {A : Type} [CommRing A] [Algebra (Cp p) A]

/-- Convergence in the cash uniformity. -/
def Resolves {ι : Type*} (l : Filter ι) (X : ι → Bell p A) (x : Bell p A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, X i ≤ x * cash ε ∧ x ≤ X i * cash ε

/-- The sampled product for X tends to x. -/
def Quotes (X : Pane → Plane → Bell p A) (x : Bell p A) : Prop :=
  Resolves gauge (fun s => s.toll X) x

structure Rung (p : Nat.Primes) (A : Type) [CommRing A] [Algebra (Cp p) A] where
  base : Bell p A
  atCell : Pane → ℝ → Bell p A

namespace Rung

/-- Non-budgeted profiles are treated as zero. -/
def funded (u : Plane → ℝ) : Plane → ℝ := if Costed u then u else 0

variable (r : Rung p A)

def bill (u : Plane → ℝ) (U : Pane) (q : Plane) : Bell p A :=
  r.atCell U (funded u q)

/-- Run with a profile: take the product integral (default: base). -/
def consume (u : Plane → ℝ) : Bell p A :=
  if h : ∃ x, Quotes (r.bill u) x then Classical.choose h else r.base

end Rung
end OAI.NumberTheory.BSD.C02.Sampler

end

/-!
## Cart semantics
-/

namespace OAI.NumberTheory.BSD.C02

open RankCircuits Spectrum
open scoped NumberField Classical Pointwise

variable {p : Nat.Primes} {α : Type}

namespace Cart.Engine

open Bell Timbre Sampler

@[expose] public section

/-! ## Digit action -/

/-- A ghost eligible to test depth d satisfies this condition. -/
def Eligible (p : Nat.Primes) (j : ℤ) (d : ℝ) : Prop :=
  (p.val : ℝ)^j * d ≤ Real.log p.val

/-- Select an eligible ghost (existence proved later). -/
def picked (p : Nat.Primes) (d : ℝ) : ℤ :=
  if h : ∃ j, Eligible p j d then Classical.choose h else 0

/-- Sensor reading (including values of the held signal at the leaves). -/
def sensor (f : α → Ainf p) (U : Pane) (i : ℕ) (j : ℤ) :
    Term scene (α → Cp p) :=
  Term.ofWord (pullAlg _ f) (WLabel.sensorWord p baseFrame U.U U.cell i j)

variable [Timbre]

/-- Single test, for one digit at a particular ghost. Include a projection
at the end (semantically automatic since the sensor lives on this cell, but
syntactically useful for `Timbre`). -/
def request (x : Plane) (f : α → Ainf p) (U : Pane) (i : ℕ) (j : ℤ) (d : ℝ) :
    Bell p (α → Cp p) :=
  test p x (.cut baseFrame ((p.val : ℝ)^j • U.U)
    (U.cell.smul (Model.scale_pos p j)) (sensor f U i j)) ((p.val : ℝ)^j * d)

/-- Holding plus all k digit requests. -/
def digitsAt (x : Plane) (f : α → Ainf p) (k : ℕ)
    (U : Pane) (d : ℝ) (j : ℤ) : Bell p (α → Cp p) :=
  record p f (loc x) * ∏ i ∈ Finset.range k, request x f U i j d

def digits (x : Plane) (f : α → Ainf p) (k : ℕ) : Rung p (α → Cp p) where
  base := record p f (loc x)
  atCell U d := digitsAt x f k U d (picked p d)

/-! ## Branch action -/

variable {K : Type} [Field K] [NumberField K]

structure Pad (v : FinEmb K p) (j : ℤ) (m : ℕ) (bound : ℝ) where
  k : ℕ
  ι : Type
  [fin : Fintype ι]
  row : ι → 𝓞 K → Ainf p

  ok {α : Type} (w : World scene p α) (f : α → 𝓞 K) (U : Pane) {d : ℝ} (hd : d ≤ bound) :
    BranchDeep v j m d (w.M.oe baseFrame U.U (w.signal f)) ↔
      ∀ i, W.Deep k d (w.proj baseFrame U.U (row i ∘ f))

attribute [instance] Pad.fin

def Pad.atCell {v : FinEmb K p} {j : ℤ} {m : ℕ} {bound : ℝ}
    (pad : Pad v j m bound) (x : Plane) (f : α → 𝓞 K) (U : Pane) (d : ℝ) :
    Bell p (α → Cp p) :=
  record p f (loc x) * ∏ i, (digits x (pad.row i ∘ f) pad.k).atCell U d

/-- Existence of pads for all branch actions in carts proved later. -/
def branches (x : Plane) (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m : ℕ) :
    Rung p (α → Cp p) where
  base := record p f (loc x)
  atCell U d := if h : Nonempty (Pad v j m d)
    then (Classical.choice h).atCell x f U d
    else record p f (loc x)

def action : Cart.Action p α → Bell p (α → Cp p)
| .hold x f => record p f (loc x)
| .digit x f k u => (digits x f k).consume u
| @Action.branch _ _ x _ _ _ _ v j f m u => (branches x v j f m).consume u

end
end Cart.Engine

public section

namespace Cart

variable [Timbre]

/-- Interpret the cart as a Bell on its alphabet. -/
def run (C : Cart p α) : Bell p (α → Cp p) :=
  C.eval Engine.action

theorem run_def (C : Cart p α) : C.run = C.eval Engine.action := by
  unfold run
  exact Eq.refl _

/-- Equivalent as Bells (hence interchangeable for pricing). -/
@[expose] def Equiv (C D : Cart p α) : Prop := C.run = D.run

/-- C dominates D. -/
@[expose] def Gives (C D : Cart p α) : Prop := D.run ≤ C.run

/-- Incremental cost of adding D to C at most t (in any context). -/
@[expose] def Pays (C D : Cart p α) (t : ℝ) : Prop :=
  (C + D).run ≤ C.run * Bell.cash t

end Cart

class RunFacts [Timbre] : Prop where
  run_zero {p : Nat.Primes} {α : Type} :
    (0 : Cart p α).run = 1
  run_hold {α X : Type} (p : Nat.Primes) (x : Plane) (f : α → X) :
    (hold p x f).run = Bell.record p f (loc x)
  run_add {p : Nat.Primes} {α : Type} [Finite α] (C D : Cart p α) :
    (C + D).run = C.run * D.run
  stock {p : Nat.Primes} {α : Type} [Finite α] (C : Cart p α) :
    C.run.Stock

  run_pull {p : Nat.Primes} {α β : Type} [Finite α] [Finite β]
      (g : β → α) (C : Cart p α) :
    (C.pull g).run = Bell.pull p g C.run
  run_shift {p : Nat.Primes} {α : Type} [Finite α]
      (d : Plane) (C : Cart p α) :
    (C.shift d).run = Bell.slide d C.run

namespace Cart
export RunFacts (run_zero run_hold run_add stock run_pull run_shift)
end Cart

end
end OAI.NumberTheory.BSD.C02

/-!
## Semantic correctness of digit and branch cart actions

* Exact characterization on **any** noncentral cell (including unbounded).
* A local cell-by-cell criterion in a World, sufficient for realizing a
  profile to arbitrary small error **uniformly in all realizations of nearby
  Worlds** (pointwise topology on word norms). In particular, zero error
  for this World itself. Useful when passing from outer limits to sufficiently
  good approximants.
* And hence exact characterization of profiles continuous off 0 by their
  bounded subcell tests (stated for digits as needed).
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits Spectrum Momentum
open Filter MeasureTheory Bell
open scoped Topology NumberField

variable {p : Nat.Primes} {α : Type}

/-- A sufficient condition for digit/branch profiles.

Only strict lower bounds at the tag are needed. We allow skipping any null
set of tags, in particular any number of hyperplane boundaries (countably
many). Cells must be noncentral; the neighborhood V can be taken bounded.
-/
def Germinal (u : Plane → ℝ) (ok : Set Plane → ℝ → Prop) : Prop :=
  ∀ᵐ q ∂Λ Plane, ∀ d ∈ Set.Ioo 0 (u q), ∃ V ∈ 𝓝 q,
    ∀ U : Set Plane, IsCell U → 0 ∉ U → U ⊆ V → ok U d

/-- Approximate absorption for nearby World realizations at x. -/
def Cart.Persists [Timbre] [Finite α] (C : Cart p α)
    (x : Plane) (w : World scene p α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in 𝓝 w.N,
    ∀ {A : Type} [CommRing A] [Algebra (Cp p) A] (b : Bell p A)
      (φ : (α → Cp p) →ₐ[Cp p] A) (h : b.Retains x φ),
      (b.world x φ h).N = N →
      b * send φ C.run ≤ b * cash ε

theorem Cart.Persists.absorbs [Timbre] [Finite α] {C : Cart p α} {x : Plane}
    {A : Type} [CommRing A] [Algebra (Cp p) A] {b : Bell p A}
    {φ : (α → Cp p) →ₐ[Cp p] A} {h : b.Retains x φ}
    (hC : C.Persists x (b.world x φ h)) :
    b.Absorbs (send φ C.run) :=
  le_of_cash fun ε he => (hC ε he).self_of_nhds b φ h rfl

class SenseFacts [Timbre] : Prop where
  costed_cell {U : Set Plane} (hU : IsCell U) (h0 : 0 ∉ U) (d : ℝ) :
      Costed (U.indicator fun _ => d)

  digit_cell {p : Nat.Primes} {α : Type} [Finite α]
      {A : Type} [CommRing A] [Algebra (Cp p) A] {b : Bell p A}
      {x : Plane} {φ : (α → Cp p) →ₐ[Cp p] A} (h : b.Retains x φ)
      (f : α → Ainf p) (k : ℕ)
      {U : Set Plane} (hU : IsCell U) (h0 : 0 ∉ U) (d : ℝ) :
      b.Absorbs (send φ (digit x f k (U.indicator fun _ => d)).run) ↔
        W.Deep k d ((b.world x φ h).proj baseFrame U f)
  branch_cell {p : Nat.Primes} {α : Type} [Finite α]
      {A : Type} [CommRing A] [Algebra (Cp p) A] {b : Bell p A}
      {x : Plane} {φ : (α → Cp p) →ₐ[Cp p] A} (h : b.Retains x φ)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m : ℕ)
      {U : Set Plane} (hU : IsCell U) (h0 : 0 ∉ U) (d : ℝ) :
      b.Absorbs (send φ (branch x v j f m (U.indicator fun _ => d)).run) ↔
        BranchDeep v j m d
          ((b.world x φ h).M.oe baseFrame U ((b.world x φ h).signal f))

  digit_persists {p : Nat.Primes} {α : Type} [Finite α]
      (x : Plane) (w : World scene p α)
      (f : α → Ainf p) (k : ℕ) {u : Plane → ℝ} (hu : Costed u)
      (h : Germinal u (fun U d => W.Deep k d (w.proj baseFrame U f))) :
      (digit x f k u).Persists x w
  branch_persists {p : Nat.Primes} {α : Type} [Finite α]
      (x : Plane) (w : World scene p α)
      {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m : ℕ)
      {u : Plane → ℝ} (hu : Costed u)
      (h : Germinal u
        (fun U d => BranchDeep v j m d (w.M.oe baseFrame U (w.signal f)))) :
      (branch x v j f m u).Persists x w
  digit_continuous {p : Nat.Primes} {α : Type} [Finite α]
      {A : Type} [CommRing A] [Algebra (Cp p) A] {b : Bell p A}
      {x : Plane} {φ : (α → Cp p) →ₐ[Cp p] A} (h : b.Retains x φ)
      (f : α → Ainf p) (k : ℕ)
      {u : Plane → ℝ} (hu : Costed u) (hc : ∀ q, q ≠ 0 → ContinuousAt u q) :
      b.Absorbs (send φ (digit x f k u).run) ↔
        ∀ U : Set Plane, IsCell U → 0 ∉ U → Bornology.IsBounded U →
          ∀ d : ℝ, 0 ≤ d → (∀ q ∈ U, d ≤ u q) →
            W.Deep k d ((b.world x φ h).proj baseFrame U f)

end OAI.NumberTheory.BSD.C02

end
