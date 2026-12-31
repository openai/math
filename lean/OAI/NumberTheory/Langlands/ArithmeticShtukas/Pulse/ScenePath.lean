module

public import OAI.NumberTheory.Langlands.PulseScene
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Fold
public import OAI.NumberTheory.Langlands.PlaceTower.Lens

/-!
# Folded modification at an arithmetic sector

`Scene.path` is used only at good sectors. For the unramified lift it uses
the (unique) `Lens` compatible with the embedding of the place tower.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

namespace ArithmeticShtukas.Pulse

open LatticeModifications Matrix.GeneralLinearGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField} {κ : Type} [Fintype κ]

open Classical in
def Lines.eye (L : Lines ι E) (P : PlaceTower) {p : Nat.Primes}
    (v : AbovePrime E p) : Fr p.val ι :=
  if h : Nonempty (P.Lens E v) then map h.some.fr.toRingHom (L.loc v) else 1

lemma Lines.eye_eq (L : Lines ι E) {P : PlaceTower} {p : Nat.Primes}
    {v : AbovePrime E p} (l : P.Lens E v) :
    L.eye P v = map l.fr.toRingHom (L.loc v) := by
  have h : Nonempty (P.Lens E v) := ⟨l⟩
  rw [eye, dite_eq_left h, Subsingleton.elim h.some l]

/-- The folded modification. -/
def Scene.path (s : Scene ι E κ) (P : PlaceTower) {p : Nat.Primes}
    (v : AbovePrime E p) : ℝ → Fr p.val ι :=
  s.S.path p.val (s.θ v) (s.L.eye P v) (s.Λ.fin p.val)

end ArithmeticShtukas.Pulse
end OAI.NumberTheory.Langlands
