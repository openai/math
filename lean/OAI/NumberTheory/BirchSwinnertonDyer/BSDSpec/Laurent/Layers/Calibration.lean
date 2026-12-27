module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Tableau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Survey
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Arithmetic meaning of the tableau
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers

open SAC

variable {S : Finset Nat.Primes} {W : World S}
  {K : Type} [Field K] [NumberField K]

structure Calibrated (n : Nation W K)
    (t : Tableau S (fun v => n.proj.comp (n.loc v))) : Prop where
  supply : t.Supply
  arch (v) : t.arch v ↔ Arch (base (n.place v).val)
  mu (e) : Weight S e → ∀ h z, z ^ e = 1 →
    n.emb h z = z ^ (t.mu e (n.proj h)).val.val
  nu (v) (e) : e ≠ 0 → ∀ h z, z ^ e = 1 →
    n.emb (n.loc v h) z = z ^ (t.nu v e h).val.val
  size (J) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →ₐ[ℚ] Qbar),
    t.size J = NumberField.classNumber L ∧
    ∀ z, z ∈ Set.range j ↔ ∀ h, n.proj h ∈ J → n.emb h z = z

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers
