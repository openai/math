module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Mechanics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipEar

/-!
# Indicial flat stationary Einstein solver

For an indicial density source `f` of degree k−2 in the linearized equation
we find an indicial metric correction `fix k f` of degree k. At k>0,
the residual of this right-inverse construction is controlled by the
incompatibility, i.e. divergence, of f. At k=0 there is also one
obstruction detected by a time flux of the residual; we organize
the k=0 solver to be axially equivariant.

See the stationary inverse and indicial steps ADS qscreen.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

open Ext

/-- Right inverse estimates at fixed width and nonnegative target degree. -/
structure Fixed [Zoom] (p : ℝ) (k : ℤ) (S : SS.Ten → SS.Ten) : Prop where
  good {f} : Chord p (k-2) f → Chord p k (S f)
  price {f q} : Chord p (k-2) f → InTune (k-2) q f → InTune k q (S f)
  grad {f q} : Chord p (k-2) f → InTune (k-2) q f →
    ∀ i, InTune (k-1) q (Cal.D i (S f))
  hess {f q} : Chord p (k-2) f → InTune (k-2) q f →
    ∀ i j, InTune (k-2) q (Cal.D i (Cal.D j (S f)))

  error {f e} : Chord p (k-2) f → InTune (k-3) e (EE.Spot.divDen level f) →
    (k = 0 → ∃ r : K, 0 < r ∧ Price e (flux level (chop level (S f) - f) (fun _ => dt) r)) →
    InTune (k-2) e (chop level (S f) - f)

  congr {f g} : Chord p (k-2) f → Set.EqOn f g punctured → S f = S g
  add {f g} : Chord p (k-2) f → Chord p (k-2) g → S (f + g) = S f + S g
  smul {f} : Chord p (k-2) f → ∀ c : K, S (c • f) = c • S f
  turn {f} : Chord p (k-2) f → k = 0 → ∀ z, S (SS.turnTen z f) = SS.turnTen z (S f)

  lifts : ∀page X, ∀ {U : Set X} {f : X → SS.Ten} {q},
    (∀ u ∈ U, Chord p (k-2) (f u)) → (∀ u ∈ U, InTune (k-2) q (f u)) →
    LiftsOn (Function.uncurry f) (U ×ˢ punctured) →
    LiftsOn (fun v => S (f v.1) v.2) (U ×ˢ punctured)

  arc {f : K → SS.Ten} {q} :
    (∀ t ∈ delta, Chord p (k-2) (f t)) → (∀ t ∈ delta, InTune (k-2) q (f t)) →
    (∀ x ∈ punctured, Arc (fun t => f t x)) →
    ∀ x ∈ punctured, Arc (fun t => S (f t) x)

def fix [Zoom] (k : ℤ) : SS.Ten → SS.Ten :=
  Classical.epsilon (fun S => ∀ p : ℝ, 0 ≤ p → Fixed p k S)

class FixTheory : Prop where
  fixed : ∀ [Zoom] {p k}, 0 ≤ p → 0 ≤ k → Fixed p k (fix k)

  -- Flat operator properties.
  div_note : ∀ [Zoom] {p k} {f : SS.Ten}, Note p k f → 0 ≤ p →
    Note p (k-1) (EE.Spot.divDen level f)
  chopped : ∀ [Zoom] {p k} {h : SS.Ten}, Chord p k h → 0 ≤ p →
    Chord p (k-2) (chop level h)
  div_chop : ∀ [Zoom] {p k} {h : SS.Ten}, Chord p k h → 0 ≤ p →
    Set.EqOn (EE.Spot.divDen level (chop level h)) 0 punctured
  price_chop : ∀ [Zoom] {p k} {h : SS.Ten} {q}, Chord p k h → 0 ≤ p →
    (∀ i j, InTune (k-2) q (Cal.D i (Cal.D j h))) →
    InTune (k-2) q (chop level h)
  chop_add_const : ∀ [Zoom] (C : KMat 4 4) {h : SS.Ten} {x}, HolAt h x →
    chop level (fun y => h y + C) x = chop level h x
  turn_chord : ∀ [Zoom] {p k} {f : SS.Ten}, Chord p k f → 0 ≤ p →
    ∀ z, Chord p k (SS.turnTen z f)

export FixTheory (fixed div_note chop_add_const)
namespace Chord
export FixTheory (chopped div_chop price_chop turn_chord)

variable [Zoom] [EarTheory] {p : ℝ} {k : ℤ} {f g : SS.Ten}

lemma zero : Chord p k 0 :=
  ⟨Note.zero, fun _ _ => Matrix.isSymm_zero, by simp [EvenAt]⟩

lemma smul (hf : Chord p k f) (c : K) : Chord p k (c • f) := by
  refine ⟨hf.const_smul c, fun x hx => (hf.symm x hx).smul c, ?_⟩
  intro x hx
  simp only [EvenAt, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg _ (hf.even x hx)

lemma neg (hf : Chord p k f) : Chord p k (-f) := by simpa using hf.smul (-1)

lemma add (hf : Chord p k f) (hg : Chord p k g) : Chord p k (f+g) := by
  refine ⟨hf.toNote.add hg.toNote, fun x hx => (hf.symm x hx).add (hg.symm x hx), ?_⟩
  intro x hx
  simp only [EvenAt, Pi.add_apply, mul_add, add_mul]
  exact congrArg₂ _ (hf.even x hx) (hg.even x hx)

lemma sub (hf : Chord p k f) (hg : Chord p k g) : Chord p k (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma congr (hf : Chord p k f) (hp : 0 ≤ p) (e : Set.EqOn f g punctured) : Chord p k g := by
  refine ⟨hf.toNote.congr hp e, ?_, ?_⟩
  · intro x hx
    rw [← e hx]
    exact hf.symm x hx
  intro x hx
  have hx' : parity x ∈ punctured := by simpa [punctured, parity, srad] using hx
  unfold EvenAt
  rw [← e hx', ← e hx]
  exact hf.even x hx

lemma const {C : KMat 4 4} (h : C.IsSymm) (he : C = parityM * C * parityM) :
    Chord p 0 (fun _ => C) :=
  ⟨Note.const _, fun _ _ => h, fun _ _ => he⟩

end Chord

namespace Fixed

variable [Zoom] {p : ℝ} {k : ℤ} {S : SS.Ten → SS.Ten} {f g : SS.Ten}

lemma error_pos (hS : Fixed p k S) (hf : Chord p (k-2) f) (hk : 0 < k) {e}
    (hd : InTune (k-3) e (EE.Spot.divDen level f)) :
    InTune (k-2) e (chop level (S f) - f) :=
  hS.error hf hd (fun h => (hk.ne' h).elim)

lemma neg (hS : Fixed p k S) (hf : Chord p (k-2) f) : S (-f) = -S f := by
  simpa using hS.smul hf (-1)

lemma sub [EarTheory] (hS : Fixed p k S) (hf : Chord p (k-2) f) (hg : Chord p (k-2) g) :
    S (f-g) = S f - S g := by
  rw [sub_eq_add_neg, hS.add hf hg.neg, hS.neg hg, sub_eq_add_neg]

end Fixed

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip
