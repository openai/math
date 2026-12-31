module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut

/-!
# Piecewise prices

We just need to be able to prove a predicate by cutting a cell until
the price is affine on it. Only starting from noncentral cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Assembly

/-- Stability under gluing along a cut. -/
def Gluable (P : Cell Plane → Prop) : Prop :=
  ∀ {c v b} (h : Cell.CanCut c v b),
    P (c.cut v b h) → P (c.cut (-v) (-b) h.neg) → P c

/-- For proving predicates stable under gluing. -/
def PiecewisePrice (F : Plane → ℝ) : Prop :=
  ∀ ⦃P⦄, Gluable P → ∀ {c}, ¬Cell.IsCentral c →
    (∀ d ≤ c, ∀ f : Price, Set.EqOn F (eval f) d → P d) → P c

namespace PiecewisePrice

variable {F G : Plane → ℝ}

lemma affine (f) : PiecewisePrice (eval f) :=
  fun {_} _ _ _ h => h _ le_rfl f (fun _ _ => rfl)

lemma const (b : ℝ) : PiecewisePrice (fun _ => b) := by
  rw [show (fun _ : Plane => b) = eval (0,b) by ext; simp [eval]]
  exact affine _

lemma pair (hF : PiecewisePrice F) (hG : PiecewisePrice G)
    {P} (hp : Gluable P) {c} (hc : ¬Cell.IsCentral c)
    (h : ∀ d ≤ c, ∀ f g : Price,
      Set.EqOn F (eval f) d → Set.EqOn G (eval g) d → P d) : P c := by
  refine hF hp hc fun d hd f hf =>
    hG hp (fun k => hc (k.mono hd)) fun e he g hg =>
    h e (he.trans hd) f g (hf.mono he) hg

lemma neg (hF : PiecewisePrice F) : PiecewisePrice (fun q => -F q) :=
  fun {_} hp _ hc h => hF hp hc fun d hd f hf =>
    h d hd (-f) (fun _ hq => by dsimp only; rw [eval_neg,hf hq])

lemma add (hF : PiecewisePrice F) (hG : PiecewisePrice G) :
    PiecewisePrice (fun q => F q + G q) :=
  fun {_} hp _ hc h => pair hF hG hp hc fun d hd f g hf hg =>
    h d hd (f+g) (fun _ hq => by dsimp only; rw [eval_add,hf hq,hg hq])

lemma sub (hF : PiecewisePrice F) (hG : PiecewisePrice G) :
    PiecewisePrice (fun q => F q - G q) := by simpa [sub_eq_add_neg] using hF.add hG.neg

lemma max (hF : PiecewisePrice F) (hG : PiecewisePrice G) :
    PiecewisePrice (fun q => max (F q) (G q)) := by
  intro P hp c hc h
  refine pair hF hG hp hc fun d hd f g hf hg => ?_
  by_cases he : f = g
  · subst g
    exact h d hd f fun _ hq => by dsimp only; rw [hf hq,hg hq,max_self]
  have k : d.CanCut (f.1-g.1) (g.2-f.2) := by
    by_cases he' : g.2 = f.2
    · exact .inr ⟨sub_ne_zero.mpr (fun eq => he (Prod.ext eq he'.symm)), fun hd' => hc (hd'.mono hd)⟩
    · exact .inl (sub_ne_zero.mpr he')
  apply hp k
  · refine h _ ((Cell.cut_le _).trans hd) g fun q hq => ?_
    obtain ⟨hd,hq⟩ := Cell.mem_cut.mp hq
    dsimp only; rw [hf hd,hg hd,max_eq_right]
    rw [inner_sub_left] at hq
    dsimp only [eval]; linarith
  · refine h _ ((Cell.cut_le _).trans hd) f fun q hq => ?_
    obtain ⟨hd,hq⟩ := Cell.mem_cut.mp hq
    dsimp only; rw [hf hd,hg hd,max_eq_left]
    rw [inner_neg_left,inner_sub_left] at hq
    dsimp only [eval]; linarith

lemma min (hF : PiecewisePrice F) (hG : PiecewisePrice G) :
    PiecewisePrice (fun q => min (F q) (G q)) := by
  simpa [neg_sup] using (hF.neg.max hG.neg).neg

variable {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → Plane → ℝ}

lemma iSup (h : ∀ i, PiecewisePrice (f i)) : PiecewisePrice (fun q => ⨆ i, f i q) := by
  rw [show (fun q => ⨆ i, f i q) = Finset.univ.sup' Finset.univ_nonempty f by
    ext; rw [Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]]
  exact Finset.sup'_induction _ _ (fun _ h₁ _ => h₁.max) (fun i _ => h i)

lemma iInf (h : ∀ i, PiecewisePrice (f i)) : PiecewisePrice (fun q => ⨅ i, f i q) := by
  rw [show (fun q => ⨅ i, f i q) = Finset.univ.inf' Finset.univ_nonempty f by
    ext; rw [Finset.inf'_apply, Finset.inf'_univ_eq_ciInf]]
  exact Finset.inf'_induction _ _ (fun _ h₁ _ => h₁.min) (fun i _ => h i)

end PiecewisePrice

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
