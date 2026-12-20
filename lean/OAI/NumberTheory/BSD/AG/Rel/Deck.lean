module
public import OAI.NumberTheory.BSD.AG.Rel.Forms

/-!
# Fourier matrices on auxiliary powers

`Deck` (gap) asserts invertibility of the matrices of evaluation
of line-bundle isomorphisms, on a fiber of multiplication.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}

class Deck : Prop where
  /-- On the curve. -/
  curve (n : ℕ) [NeZero n] [DecidableEq (Tors.grid n)] :
    ∃ e : ∀ p : Tors.grid n,
      (P (n • Map.id) (.const ((-p.val).pt))).Iso 0,
      ∀ z : M.K, IsUnit (Matrix.of fun i p : Tors.grid n =>
        atK (z + i.val.pt) (e p).val)
  /-- On a power, allowing a torsion offset line. -/
  pow {ι : Type} [Fintype ι] [DecidableEq ι] {L : Line (pow ι).sp}
    (h : Form L 0) (n : ℕ) [NeZero n] [DecidableEq (Tors.grid n)] :
    ∃ (t : ι → Tors)
      (e : ∀ p : ι → Tors.grid n,
        (pair (n • Map.id)
          (.const ((pow ι).pt (fun j => t j + (p j).val)))).Iso L),
      ∀ z : (pow ι).K, IsUnit (Matrix.of fun i p : ι → Tors.grid n =>
        atK (z + (pow ι).pt (fun j => (i j).val)) (e p).val)

end OAI.NumberTheory.BSD.C11.AuxGeom
