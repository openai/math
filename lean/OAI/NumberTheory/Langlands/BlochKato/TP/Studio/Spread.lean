module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tableau
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Veil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Clear.Sheet
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Geometry of tableaus
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter


private lemma batch_ball {E : Point} {I : Type} {X : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module E.R (X i)]
    {P : ∀ i, ℝ → Set (X i)} (h : ∀ i, Expense.Ball E (P i)) :
    Expense.Ball E (fun r => {x : ∀ i, X i | ∀ i, x i ∈ P i r}) where
  mono hr hs _ hx i := (h i).mono hr hs (hx i)
  stable hr m x hx i := by
    change (LinearMap.proj i : (∀ i, X i) →ₗ[E.R] _) (m • x) ∈ P i _
    rw [E.equivar_linearMap]
    exact (h i).stable hr m (hx i)
  zero hr i := (h i).zero hr
  add hr hs _ _ hx hy i := (h i).add hr hs (hx i) (hy i)
  zsmul hr a _ hx i := (h i).zsmul hr a (hx i)

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {I : ℕ → Type} {d : HD I K} {f : ∀ n, I n → Paint K}

variable {A : Aura K}

namespace Aura.Tableau

variable (t : A.Tableau d f)
include t

lemma canonical : A.Tableau d (reps d) :=
  ⟨t.rect,t.high,Studio.draw d⟩

lemma quarto : ∀ᶠ n in uf.f, ∀ i, Quarto A.P A.b (f n i) := by
  filter_upwards [(t.draw.snd.eq draw_zero).mp t.rect,
    (t.draw.high A.P A.b).mp t.high] with n g e i
  exact ⟨g i, e i⟩

variable (c : A.ink.Clear I)
include c

lemma domain : A.space.rectDomain I (reps d) :=
  ⟨c.good t.high, t.canonical.quarto.mono fun _ g i => (g i).1⟩

lemma sheet : Sheet A.P A.b f where
  finite := c.batch.finite
  quarto := t.quarto
  qp := by
    change QP (uf.cls _)
    have e : uf.cls (sheetMass A.P A.b (reps d)) = uf.cls (sheetMass A.P A.b f) := by
      rw [uf.cls_eq]
      filter_upwards [t.draw.eventually] with n g
      unfold sheetMass
      rw [funext g]
    rw [← e]
    exact (A.sheet_of_rectDomain (t.domain c)).qp

end Aura.Tableau
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.StageLights

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
include h

variable {I : ℕ → Type} {d : HD I K} {f : ∀ n, I n → Paint K}

lemma gauge_plate (hf : Sheet A.P A.b f) :
    Gauge (fun _ => A.E) (A.plate f) :=
  hf.gauge_cells (fun n => h.flare h.ok.choose_spec (mg n))

private lemma print (n : ℕ) :
    PrintOK A.b A.E (fun d => A.D.X (dark n) d.1) (mg n) h.ok.choose
      (fun d => A.dye.low (mg n) d.1) :=
  ⟨h.ok.choose_spec _⟩

lemma gauge_etch (hf : Sheet A.P A.b f) :
    Gauge (fun _ => A.E) (A.etching f) :=
  hf.gauge_cells h.print

lemma ball_plate {n} (hf : ∀ i, Quarto A.P A.b (f n i)) :
    Expense.Ball A.E (A.plate f n) :=
  batch_ball fun i => (h.flare h.ok.choose_spec (mg n)).ballW (hf i)

lemma ball_etch {n} (hf : ∀ i, Quarto A.P A.b (f n i)) :
    Expense.Ball A.E (A.etching f n) :=
  batch_ball fun i => (h.print n).ballW (hf i)

end Aura.StageLights

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
