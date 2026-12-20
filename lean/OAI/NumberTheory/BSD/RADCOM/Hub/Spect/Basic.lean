module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-! Spectator test with fixed spectator object. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}
variable {T P : C.Ob} {D : C.Cut} {K K' : Fin n → C.Cut} {r : ℝ}

/-- Test as in SpectBound for one spectator `X`, omitting typing hypotheses. -/
def SpectAt [C.Length] (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (X : C.Ob) : Prop :=
  ∀ M Z, M ≤ (P*X).full → (∀ j, Z j ≤ (P*X).full) →
    |len (spectCut T P D K X M Z) - len (spectCut T P D K' X M Z)| ≤ r * X.rk

theorem SpectBound.atObj [C.Length] (h : SpectBound T P D K K' r) (X : C.Ob) :
    SpectAt T P D K K' r X :=
  h.bound X

theorem spectCut_le (d : D ≤ (T * P).full) {X M Z} :
    spectCut T P D K X M Z ≤ (T * P * X).full := by
  unfold spectCut
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.fold_empty]
    exact le_trans inf_le_left (mul_le_full d le_rfl)
  | cons _ _ _ ih =>
    rw [Finset.fold_cons]
    exact le_trans inf_le_right ih

theorem spectFold_map {ι A B : Type*} [SemilatticeInf A] [SemilatticeInf B]
    {u : A} {v : B} {f : ι → A} {g : ι → B} {m : A → B} {s : Finset ι}
    (inf : ∀ a b, m (a ⊓ b) = m a ⊓ m b)
    (h1 : m u = v) (h2 : ∀ i, m (f i) = g i) :
    m (s.fold ((· ⊓ ·) : A → A → A) u f) = s.fold ((· ⊓ ·) : B → B → B) v g := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.fold_empty]
  | cons _ _ _ ih => rw [Finset.fold_cons, Finset.fold_cons, inf, ih, h2]

end OAI.NumberTheory.BSD.RADCOM.Sheet
