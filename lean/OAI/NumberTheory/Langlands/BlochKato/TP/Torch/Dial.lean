module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import OAI.NumberTheory.Langlands.Score.Score
import OAI.NumberTheory.Langlands.LFieldCountable

/-!
# Dial syntax for pencil jet transfer

Finite expressions built in marker variables using pins, algebraic sites,
affine rescaling, minimum and **flag sum**.
Crucially, these are the operations whose cut ranks transfer; in particular
we do *not* assume preservation of all lattice expressions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

/-- Marker expression, primal orientation. -/
inductive Dial (μ : Type)
| const (c : ℝ)
| site (i : μ) (x : Option (AlgClosure ℚ))
| pin (e : Pin)
| shift (c : ℝ) (d : Dial μ)
| scale (c : ℝ) (d : Dial μ)
| min (d d' : Dial μ)
| plus (d d' : Dial μ)

/-- Interpretation of atom scores. -/
@[ext] structure Cartridge (μ L : Type) [CompleteLattice L] where
  site (i : μ) (x : Option (AlgClosure ℚ)) : Score L
  pin (e : Pin) : Score L

variable {μ L : Type}

section
variable [CompleteLattice L] [Ranked L] [CutOK L]

@[simp] def Cartridge.eval (c : Cartridge μ L) : Dial μ → Score L
  | .const r => .constant r
  | .site i x => c.site i x
  | .pin e => c.pin e
  | .shift r d => (c.eval d).addConst r
  | .scale r d => (c.eval d).scale r
  | .min d d' => c.eval d ⊓ c.eval d'
  | .plus d d' => c.eval d + c.eval d'

end

namespace Dial

/-- Pin-free expression. -/
@[simp] def Bare : Dial μ → Prop
  | .const _ => True
  | .site .. => True
  | .pin _ => False
  | .shift _ d => d.Bare
  | .scale _ d => d.Bare
  | .min d d' => d.Bare ∧ d'.Bare
  | .plus d d' => d.Bare ∧ d'.Bare

/-- All atoms defined over F (site coordinates lie in F, pin descends). -/
@[simp] def Over (F : GField) : Dial μ → Prop
  | .const _ => True
  | .site _ x => ∀ y ∈ x, y ∈ F.subfield
  | .pin e => e.Through F
  | .shift _ d => d.Over F
  | .scale _ d => d.Over F
  | .min d d' => d.Over F ∧ d'.Over F
  | .plus d d' => d.Over F ∧ d'.Over F

theorem Over.mono {F K : GField} {d : Dial μ} (hd : d.Over F) (h : F ≤ K) :
    d.Over K := by
  induction d with
  | const => trivial
  | site => exact fun y hy ↦ h (hd y hy)
  | pin => exact Pin.Through.mono hd h
  | shift _ _ ih | scale _ _ ih => exact ih hd
  | min _ _ ha hb | plus _ _ ha hb => exact ⟨ha hd.1, hb hd.2⟩

theorem eventually_over (d : Dial μ) : ∀ᶠ F in atTop, d.Over F := by
  induction d with
  | const => exact Eventually.of_forall fun _ ↦ trivial
  | site i x =>
    cases x with
    | none => simp
    | some x =>
      obtain ⟨K, y, rfl⟩ := GField.exists_emb x
      filter_upwards [eventually_ge_atTop K] with F h
      simpa using h (K.emb_mem_subfield y)
  | pin e => exact e.eventually_galois
  | shift _ _ ih | scale _ _ ih => exact ih
  | min _ _ ha hb | plus _ _ ha hb => exact ha.and hb

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
