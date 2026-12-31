module

public import OAI.NumberTheory.Langlands.Digit.DA
public import OAI.NumberTheory.Langlands.Digit.Shell

/-!
# Physical digit lattices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

variable (p : ℕ) [Fact p.Prime]
variable (D : Type) [AddCommGroup D]

/-- Raw representatives over a label. -/
abbrev DShell := Shell p (DA p D)

/-- Physical geometry at rate one. Use `[Finite D] [PPower p D]`. -/
abbrev physical := shell p (DA p D)

variable {p D}
variable {E : Type} [AddCommGroup E]

variable (p) in
/-- Induced map on localizations. -/
def DA.loc (f : D →+ E) : Loc p (DA p D) →ₗ[AinfC p] Loc p (DA p E) :=
  locMap (DA.map p f)

/-- Image. Preserves valid lattices along surjections. -/
def project (f : D →+ E) (U : DShell p D) : DShell p E :=
  fun u => (U u).map (DA.loc p f)

/-- Preimage. Preserves valid lattices along injections. -/
def restrict (f : D →+ E) (U : DShell p E) : DShell p D :=
  fun u => (U u).comap (DA.loc p f)

/-- Direct sum. -/
def direct (U : DShell p D) (V : DShell p E) : DShell p (D × E) :=
  project (AddMonoidHom.inl ..) U ⊔ project (AddMonoidHom.inr ..) V

/-- Grade: restriction to first factor. -/
abbrev left (U : DShell p (D × E)) : DShell p D :=
  restrict (AddMonoidHom.inl ..) U

/-- Grade: projection on second factor. -/
abbrev right (U : DShell p (D × E)) : DShell p E :=
  project (AddMonoidHom.snd ..) U

/-- Sum over a finite family of labels. -/
def directPi {ι : Type} [DecidableEq ι] {D : ι → Type} [∀ i, AddCommGroup (D i)]
    (U : ∀ i, DShell p (D i)) : DShell p ((i : ι) → D i) :=
  ⨆ i, project (AddMonoidHom.single _ i) (U i)

variable {M N : Type} [AddCommGroup M] [Module (AinfC p) M]
  [AddCommGroup N] [Module (AinfC p) N]

/-- Pullback along a frequency-dependent integral linear isomorphism. -/
def twist (e : ℝ → M ≃ₗ[AinfC p] N) (U : Shell p N) : Shell p M :=
  fun u => (U u).comap (locMap (e u).toLinearMap)

end OAI.NumberTheory.Langlands.Digit
