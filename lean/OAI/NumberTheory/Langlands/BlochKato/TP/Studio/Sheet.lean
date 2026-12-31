module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Quarto
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Fit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Lobe

/-!
# Batches of high rectangles
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]


variable (P : Packets K) (b : ℕ → ℝ)
variable {I : ℕ → Type}

def sheetMass (f : ∀ n, I n → Paint K) (n : ℕ) :=
  ∑ᶠ i, Raw.vol P b (f n i)

structure Sheet (f : ∀ n, I n → Paint K) : Prop where
  finite : ∀ n, Finite (I n)
  quarto : ∀ᶠ n in uf.f, ∀ i, Quarto P b (f n i)
  qp : QP' (sheetMass P b f)

variable {P b}
variable {E : ℕ → Point} {V : ℕ → Type} [∀ n, AddCommGroup (V n)]
    [∀ n, Module (E n).R (V n)]
variable (X : ∀ n, Paint K → Submodule (E n).R (V n))
variable (low : ∀ n, Paint K → ℝ → Set (V n))

namespace Sheet

open Analysis.Langlands

abbrev pan (f : ∀ n, I n → Paint K) (n : ℕ) :=
  Submodule.pi Set.univ (fun i => X n (f n i))

def coating (f : ∀ n, I n → Paint K) (n : ℕ) (r : ℝ) : Set (I n → V n) :=
  {x | ∀ i, x i ∈ low n (f n i) r}

abbrev cells (f : ∀ n, I n → Paint K) (n : ℕ) :=
  ∀ i, X n (f n i)

def filling (f : ∀ n, I n → Paint K) (n : ℕ) (r : ℝ) : Set (cells X f n) :=
  {x | ∀ i, (x i).val ∈ low n (f n i) r}

variable {X low} {f : ∀ n, I n → Paint K} (h : Sheet P b f)

include h

section

variable {C : ℝ} (g : ∀ n, PrintOK b (E n) (X n) (mg n) C (low n))

include g

theorem gauge :
    Gauge E (restricted (pan X f) (coating low f)) := by
  refine ⟨C,_,h.qp,?_⟩
  filter_upwards [h.quarto] with n e
  have := h.finite n
  exact Radius.pi_sub (mg_pos n) (g n).one_le
    (P := fun i => low n (f n i)) (fun i => (g n).radius (e i))

theorem gauge_cells :
    Gauge E (filling X low f) := by
  refine ⟨C,_,h.qp,?_⟩
  filter_upwards [h.quarto] with n e
  have := h.finite n
  exact Radius.pi (mg_pos n) (g n).one_le (fun i => (g n).radius (e i))

end


variable {κ : ℕ → Cardinal.{0}} (T : Transfer E κ)
variable (fits : ∀ n d, Quarto P b d →
  Fits (E n) (X n d) (mg n) (2 * Raw.vol P b d))

include fits

lemma fits_pan :
    ∀ᶠ n in uf.f, Fits (E n) (pan X f n) (mg n) (2 * sheetMass P b f n) := by
  filter_upwards [h.quarto] with n e
  have := h.finite n
  rw [sheetMass, mul_finsum]
  exact Fits.pi_sub (mg_pos n) (fun i => fits _ _ (e i))

theorem clean : Clean (T.hz (fun n => pan X f n)) :=
  T.clean _ ((h.fits_pan fits).mono fun _ e => e.clear)

theorem short (hl : Limited (uf.cls (sheetMass P b f))) :
    Short (T.hz (fun n => pan X f n)) := by
  refine T.short _ (v := fun n => 2 * sheetMass P b f n) ?_
    ((h.fits_pan fits).mono fun _ e => e.cost)
  growth [hl]

end Sheet

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
