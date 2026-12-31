module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Display
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Resonance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.RealInk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scalar

/-! # Marker-polynomial actor hypothesis -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial

variable {P : Type} [AddCommGroup P] [Module ℝ P]

namespace Bills

/-- Charge marker y at (w y,0), on axis i. -/
def row (i : ℕ) (w : ℕ →₀ ℝ) : (ℕ × ℕ) →₀ (ℝ × ℝ) :=
  Finsupp.onFinset (w.support.image (Prod.mk i))
    (fun q => (if i = q.1 then w q.2 else 0, 0)) (by
      rintro ⟨j,x⟩ h
      change (if i = j then w x else 0, (0 : ℝ)) ≠ 0 at h
      split_ifs at h with he
      · subst j
        have hx : w x ≠ 0 := fun hx => h (Prod.ext hx rfl)
        exact Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hx)
      · exact (h rfl).elim)

variable (pin : Pin →ₗ[ℝ] P) (i : ℕ)

def up (r : ℝ) (w : ℕ →₀ ℝ) : Cost P :=
  (Finsupp.single i (r • pin Pin.H), row i w)

@[simp] theorem up_fst (r w) :
    (up pin i r w).1 = Finsupp.single i (r • pin Pin.H) := rfl

@[simp] theorem up_snd (r w) (q : ℕ × ℕ) :
    (up pin i r w).2 q = (if i = q.1 then w q.2 else 0, 0) := rfl

def principal (a : MPoly.K) : Cost P := poi i (pin (Pin.log a))

variable (P) in
def shift (x : ℕ) : Cost P := mark P (i,x) (1,-1)

end Bills

variable [Lattice P] {R : Type} [CommRing R] (B : Budget R (Cost P)) (E : Point) [Module E.R R]

/-- Actors: static, fixed, box bounded. -/
def Bills.ok (a : R) (d : Cost P) : Prop :=
  B.Static a ∧ (∀ m : E.M, m • a = a) ∧ a ∈ B.box d

variable (pin : Pin →ₗ[ℝ] P)

/-- RealInk system on arithmetic axis i, given writing function. -/
def Bills.ink (i : ℕ) (write : Film → ℝ → R) : RealInk R (Cost P) where
  ok := Bills.ok B E
  up := up pin i
  principal := principal pin i
  shift := shift P i
  write := write

/-- Input needed for Jet. -/
def Billed : Prop :=
  ∀ i, ∃ write, (Bills.ink B E pin i write).Realized

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
