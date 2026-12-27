module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Duplicate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Ideal

/-!
# Bar cohomology reads path functionals via discrete holonomy
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory


namespace Bar.Reader
open Sing Common TruncPath PathSys
open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient

variable {B X : TopCat.{0}} {S : Reader B X} {x y : X} {d : ℕ}
  {R : Type} [CommRing R] [PathConnectedSpace X]

private def regular (x : X) (R : Type) [CommRing R] (d : ℕ) :
    Gauge X (P R d x x) where
  hol p := cls R d (radial x p)
  hol_refl y := by rw [radial_refl]; exact cls_refl ..
  hol_trans p q := by rw [mul_def, comp_cls, radial_trans]; rfl

namespace Ends
variable (s : S.Ends x y)

/-- Bar classes give all functionals on the path module. -/
theorem hears (f : P R d x y →ₗ[R] R) :
    ∃ c, ((S.W d).B R).Deg 0 c ∧ s.pair d R c = f := by
  let g := regular x R d
  let J (n) := (length n : Submodule R (P R d x x)).toAddSubgroup
  have mul : ∀ i, ∀ a∈J 1, ∀ b∈J i, a*b ∈ J (i+1) :=
    fun i _ ha _ hb ↦ add_comm 1 i ▸ mul_length ha hb
  have nil : J (d+1) = ⊥ := by simp [J, length_of_gt (show d < d+1 by omega)]
  obtain ⟨c,hc,e⟩ := Sheet.read_hol s g d J mul nil (fun _ _ _ ↦ cls_sub_one _)
  let l : P R d x x →ₗ[R] R :=
    f.comp ((append (spoke x y)).toLinearMap.comp rev)

  refine ⟨(S.W d).coeff l.toAddMonoidHom c,
    ((S.W d).coeff l.toAddMonoidHom).deg₀ hc, ?_⟩
  ext p
  rw [pair_cls, evArc_coeff, e]
  change f (append (spoke x y) (rev (cls R d (radial x p.symm)))) = _
  rw [rev_cls, append_cls, radial, spoke_self]
  simp [symm_comp, trans_assoc, symm_symm]

end Ends
end Bar.Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
