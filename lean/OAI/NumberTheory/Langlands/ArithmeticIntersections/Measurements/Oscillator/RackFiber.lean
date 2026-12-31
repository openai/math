module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp

/-!
# Partitioning rack panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L : Type}

open scoped Pointwise

namespace Rack

variable (R : Rack s p L) {M : Osc p L}

/-- Simultaneous range of all entries, at a scale. -/
def range (i : s.ι) : Set (Poly p Var) :=
  {P | ∃ l y x, P = R.val l i y x}

variable {R}

lemma Legal.tame (h : R.Legal M) : Tame s R.range := by
  classical
  let := Fintype.ofFinite R.I
  let T (D : Finset R.I) (i : s.ι) : Set (Poly p Var) :=
    {P | ∃ l, ∃ y : R.dst.Row i, ∃ x : R.src.Row i,
      P = ∏ j ∈ D, (R.cell j).val l i (y j) (x j)}
  suffices ∀ D, Tame s (T D) from
    (this Finset.univ).subset (by
      rintro _ _ ⟨l, y, x, rfl⟩
      exact ⟨l, y, x, finprod_eq_prod_of_fintype _⟩)
  intro D
  induction D using Finset.induction with
  | empty =>
      exact (tame_const 1).subset (by
        rintro _ _ ⟨_, _, _, rfl⟩
        simp)
  | @insert j D hj ih =>
      exact ((h j).tame.mul ih).subset (by
        rintro _ _ ⟨l, y, x, rfl⟩
        exact ⟨_, ⟨l, y j, x j, rfl⟩, _, ⟨l, y, x, rfl⟩, by rw [Finset.prod_insert hj]⟩)

lemma Legal.grade (h : R.Legal M) : R.src.grade = R.dst.grade := by
  rw [Bundle.grade_pi, Bundle.grade_pi]
  exact finsum_congr fun j => (h j).grade

variable (R)

/-- Collect all panels as a single panel; legal when simultaneous. -/
abbrev gather (t : ℝ) : Panel s p L := ⟨t, R.src, R.dst, R.val⟩

lemma legal_gather (h : R.Legal M) (t : ℝ) (ht : ∀ j, (R.cell j).time = t) :
    (R.gather t).Legal M where
  src j := ((h j.1).src _).trans (ht j.1)
  dst j := ((h j.1).dst _).trans (ht j.1)
  grade := h.grade
  here l i y x := by
    let := Fintype.ofFinite R.I
    change M.Here t l (R.val ..)
    rw [val, finprod_eq_prod_of_fintype]
    exact Osc.here_prod fun j _ => (ht j) ▸ (h j).here _ _ _ _
  tame := h.tame

section
variable {J : Type} [Finite J] {K : J → Type} [∀ j, Finite (K j)]

def isoPiSigma (A : (Σ j, K j) → Bundle s) :
    Iso (.pi A) (.pi fun j => .pi fun k => A ⟨j, k⟩) where
  slot := (Equiv.sigmaAssoc fun j k => (A ⟨j, k⟩).Slot).symm
  wire _ _ := .refl _
  grade _ := rfl
  time _ := rfl
  row i := (Equiv.piCurry fun j k => (A ⟨j, k⟩).Row i)
  reads _ _ _ := rfl
  score i x := by
    simp only [Bundle.score_pi]
    exact (finsum_sigma fun a => (A a).score i (x a)).symm

private lemma prod_sigma {α : Type} [CommMonoid α] (f : (Σ j, K j) → α) :
    (∏ᶠ x, f x) = ∏ᶠ j, ∏ᶠ k, f ⟨j, k⟩ := by
  let := Fintype.ofFinite J
  let _ (j) := Fintype.ofFinite (K j)
  simp only [finprod_eq_prod_of_fintype]
  exact Fintype.prod_sigma f

end

variable {E : Type} [Finite E] (assign : R.I → E)

abbrev fiber (e : E) : Rack s p L :=
  ⟨.pack {j // assign j = e}, fun j => R.cell j.1⟩

def srcIso : Iso R.src (.pi fun e => (R.fiber assign e).src) :=
  (isoPiReindex (Equiv.sigmaFiberEquiv assign) _).trans (isoPiSigma _)

def dstIso : Iso R.dst (.pi fun e => (R.fiber assign e).dst) :=
  (isoPiReindex (Equiv.sigmaFiberEquiv assign) _).trans (isoPiSigma _)

lemma val_fiber (l i y x) :
    R.val l i y x = ∏ᶠ e, (R.fiber assign e).val l i
      ((R.dstIso assign).row i y e) ((R.srcIso assign).row i x e) := by
  let f j := (R.cell j).val l i (y j) (x j)
  exact ((finprod_comp_equiv (Equiv.sigmaFiberEquiv assign) (f := f)).symm).trans
    (prod_sigma fun a => f ((Equiv.sigmaFiberEquiv assign) a))

end Rack

namespace Stamp

variable {N : Type} (T : Stamp s p N L)

def range (l : L) (t : T.tag.Val) (i : s.ι) : Set (Poly p Var) :=
  {P | ∃ y x, P = T.tile l t i y x}

lemma Legal.tame {T : Stamp s p N L} {M : Osc p L} (h : T.Legal M) (l t) :
    Tame s (T.range l t) :=
  ((h.2 l t).tame.mul h.1.tame).subset (by
    rintro i _ ⟨y, x, rfl⟩
    exact ⟨_, rfl, _, ⟨l, y, x, rfl⟩, rfl⟩)

end Stamp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
