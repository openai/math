module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Pod

/-!
# The rows to be solved at a junction

ADS jbelt. We sum readings from the prescribed-amplitude solve,
through a degree cap and with an optional mask on the words and
grades. This gives a `Bill`.

* We want to kill `jump` (trace discrepancy) and `pay` (for removal
  of slot residuals).
* `Gear` gives the **reduced** system we will solve:
  * trace discrepancy;
  * even payments;
  * odd payments tested on lock duals;
  * projected Ward moments at nonconstant slow tones.

Solutions are sought through a target price. Later recovery arguments,
including the Ward identity, will control all required residuals from
this system.

Here also some shorthand for stationary inputs, and two price milestones
for the secular economics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

namespace Pod

variable [Zoom]

abbrev Bill (b : Book) := Beat → Path b → KC

namespace Bill
variable {b : Book} (P : Bill b) (i : Beat)

abbrev jump : Soft.Ribbon := fun a => P i (.jump a)

abbrev pay (a : Atom b) : KC := P i (.pay a)

abbrev ww (l : b.Wave → K) : KC := P i (.ww l)
end Bill

structure Gear {b : Book} (k : b.Net) (P : Bill b) (p : ℝ) : Prop where
  jump (i) : Price p (P.jump i)
  even (i j) : Price p (P.pay i (1,j) + P.pay i (-1,j))
  lock (i h) :
    Price p (∫ᶻ j, k.dual (.inl h) j • (P.pay i (1,j) - P.pay i (-1,j)) ∂tabZ b.Wave)
  ward (i j) : i.1 = 0 → i ≠ 0 →
    Price p (∫ᶻ j', k.N j j' • P.ww i (k.N j') ∂tabZ b.Wave)

open Classical in
def dcRow (b : Book) (strike : Atom b → KC) (pace : b.Wave → K)
    (reset : MF) (needle : Soft.Ribbon) : Row b where
  strike a i := if i = 0 then strike a else 0
  pace j i := if i = 0 then (pace j : KC) else 0
  reset := reset
  thru := 0
  needle i := if i = 0 then needle else 0

variable {σ : Type} [Finite σ]

def settle (b : Book) (cap : ℕ) (f : Degree σ → Ink b.Wave → KC) : KC :=
  ∑ d ∈ MI.cap cap, ∫ᶻ m, f d m ∂Ink.countZ b.Wave cap

def Tree.tally {b : Book} (T : Tree σ b) (cap : ℕ) (r : Degree σ → Ink b.Wave → KC) : Bill b :=
  fun i path => settle b cap fun d m => r d m * T.read d m (i - b.cue m) path

/-! ## Checking admissibility of rotations -/

variable {b : Book} {A : Type} [AddCommGroup A] {f : b.Wave → A}

theorem ann_iff : Annihilates b f ↔
    (∀ h, (b.lock h).dot f = 0) ∧ (∀ p, (b.probe p).dot f = 0) := by
  constructor
  · intro ann
    constructor
    · intro h
      simpa only [Word.word_ink] using ann _ (.lock h)
    · intro p
      simpa only [Word.word_ink] using ann _ (.probe p)
  · rintro ⟨l,g⟩ m ⟨z, he,_⟩
    rw [he, Book.read, Word.dot_dot]
    refine Eq.trans ?_ z.dot_zero
    apply Word.dot_congr
    rintro (h|p) _
    · exact l h
    · exact g p

theorem Annihilates.side [Request] [Design] [Forecast] {s : Stage}
    (ann : Annihilates b f) (hb : b.Structural s) (o : ℤˣ) :
    Annihilates b (fun i => if b.side i = o then f i else 0) := by
  suffices test : ∀ (w : Word b.Wave), w.dot f = 0 →
      ∀ o', (∀ i ∈ w.support, b.side i = o') →
      w.dot (fun i => if b.side i = o then f i else 0) = 0 by
    rw [ann_iff] at ann ⊢
    constructor
    · intro h
      exact test _ (ann.1 h) _ (fun _ hi => congrArg Team.side (hb.lock_support h _ hi))
    · intro p
      apply test _ (ann.2 p) 1
      intro i hi
      rw [Book.side, hb.probe_support p i hi]; rfl
  intro w hw o' hi
  by_cases h : o' = o
  · exact Eq.trans (w.dot_congr fun i hi' => ite_eq_left ((hi i hi').trans h)) hw
  · refine Eq.trans (w.dot_congr fun i hi' => ?_) w.dot_zero
    exact ite_eq_right (fun he => h ((hi i hi').symm.trans he))

end Pod

variable [Request] [Design] [Forecast]

namespace Params

variable (p : Params)

/-- Basic price of a power on the given side. -/
abbrev reward (o : ℤˣ) := 2 * (if o = 1 then p.tCost else p.rCost)

/-- The price matched by the Reserve lock layout. -/
abbrev vault := p.rCost + 2*p.tCost

end Params

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
