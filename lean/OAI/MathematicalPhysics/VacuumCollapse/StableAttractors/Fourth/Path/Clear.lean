module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadius

/-!
# Clear-source problem (EPath)

Source on one window, solved on the wedge up to a slow residual, at any
requested accuracy. The different prices in the request are selected by:

* equation (`Job`, fixing also whether rough);
* long/short marking;
* optional incidence test, when unweighted.

Loss budgets: up to incidentals this is zero for the rough jobs; 2.06 (in
units b) generally; 1.04 for short parts in a marked response; the
threshold of the incidence test, when used (no long part).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

set_option autoImplicit false
@[expose] public section
noncomputable section

open I
variable [Epoch]

/-- Loss threshold `t` in b units. `γ` is the weight parameter.
`mark`: label long responses, paying 2.06 on them; threshold applies
to *short* responses (including all slow returns). -/
def Request (j : Job) (γ : ℋ ℝ) (mark : Bool) (t : ℝ) (f : ℋ j.Pair) : Prop :=
  (j.rough ∧ mark = false ∧ t = 0) ∨
    j = .nominal ∧ (
      (mark = false ∧ t = 2.06) ∨
      (Ev (γ = 0) ∧ mark = true ∧ t = 1.04) ∨
      (Ev (γ = 0) ∧ mark = false ∧ t ∈ Set.Icc 0.00001 2.06 ∧
        ∀ i, Ep.NoEntry t (fun x => f x i)))

/-- Clear-source conditions at cap `x`, cost `c`.
Times `o`: window center; `a`: rough job start bound. -/
structure Ready (j : Job) (γ : ℋ ℝ) (x c : ℝ) (mark : Bool) (t : ℝ) (o a : ℋ ℝ)
    (f : ℋ j.Pair) : Prop extends Source j γ x c 0.3 o a f where
  clear : ∀ y : ℋ (X 4), Ev (y ∈ tsupport f) → Ep.Clear y
  request : Request j γ mark t f

/-- Response. `x'`, `c'` are cap and cost after paying the incidental
charge (`c'` does not yet include the main loss).
Short displacement `u`, long `v`, slow source `g`; accuracy `N`. -/
structure Answer (j : Job) (γ : ℋ ℝ) (C : ℋ (Coupler j.shape)) (x' c' : ℝ)
    (mark : Bool) (t N : ℝ) (o a : ℋ ℝ) (f u v g : ℋ j.Pair) : Prop
    extends Reply j γ 25 x' (c' + t * Ep.b) 0.4 o a u g where
  long : (Ep.globalV γ).Band j.order x' (c' + 2.06 * Ep.b) v
  longTime : Timed j 0.4 o a v
  off : mark = false → Ev (v = 0)
  peeled : ∀ i, Ep.Peeled Ep.bendRadius (fun y => v y i)
  away : Ev (tsupport v ∩ Ep.work 20 ⊆ Ep.wedge 20)
  equation : (wed 25 γ).Bd (-N) ((C.op .interior).act (u + v) + g - f)

/-- Required on internal families of inputs. -/
def ClearService (j : Job) (γ : ℋ ℝ) (C : ℋ (Coupler j.shape)) : Prop :=
  ∀ (x fee c : ℝ), Ep.eps0 ≤ x → j.Toll x fee →
    ∀ (mark : Bool) (t N : ℝ) (o a : ℋ (ℤ → ℝ)) (f : ℋ (ℤ → j.Pair)),
    (∀ i : ℋ ℤ, Ready j γ x c mark t (o i) (a i) (f i)) →
      ∃ u v g : ℋ (ℤ → j.Pair),
        ∀ i : ℋ ℤ, Answer j γ C (x + Ep.χ/10) (c + fee) mark t N (o i) (a i)
          (f i) (u i) (v i) (g i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
