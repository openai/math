module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Smooth
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Group

/-!
# Relative Frobenius of a group scheme
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp.Cart

variable {S : Scheme.{0}} {p : ℕ} [Fact p.Prime] {n : ℕ} {h : (p : Γ(S, ⊤)) = 0}
  {G H : AGp S} (c : Cart (S.iterateFrobenius p h n) H G)

lemma fr_alg : c.fr.alg.hom = c.alg.pb.relFrob := by
  apply c.alg.pb.hom_ext
  · rw [c.alg.pb.relFrob_fst]
    apply Scheme.Hom.ext_pt
    intro R _ x
    let s := G.alg.π.pt x
    let a : G.pt s := G.mkPt x rfl
    rw [Scheme.pt.pt_comp, Scheme.iterateFrobenius_pt' _ _ _ _ (s.natCast_zero p h)]
    change c.alg.hom.pt (c.fr.alg.hom.pt a.val) = _
    rw [alg_val]
    exact congrArg AGp.pt.val (c.fr_pt rfl a)
  · rw [c.alg.pb.relFrob_snd]
    exact c.fr.alg.over

instance : IsFinite c.fr.alg.hom := by rw [fr_alg]; infer_instance

instance : Surjective c.fr.alg.hom := by rw [fr_alg]; infer_instance

instance : UniversallyInjective c.fr.alg.hom := by rw [fr_alg]; infer_instance

variable [Smooth G.alg.π]

instance : Flat c.fr.alg.hom := by rw [fr_alg]; infer_instance


instance : LocallyOfFinitePresentation c.fr.alg.hom := by rw [fr_alg]; infer_instance

lemma fr_finrank (y : H.alg.X) : c.fr.alg.hom.finrank y = (p^n) ^ G.alg.π.rdim (c.alg.hom y) := by
  rw [fr_alg]
  exact c.alg.pb.relFrob_finrank y

instance : Epi c.fr where
  left_cancellation f g e := by
    have e' := congrArg AGp.Hom.alg e
    rw [AGp.comp_alg, AGp.comp_alg] at e'
    have : Epi c.fr.alg.hom := Flat.epi_of_flat_of_surjective _
    exact alg_injective (SFT.Hom.ext ((cancel_epi c.fr.alg.hom).mp (congrArg SFT.Hom.hom e')))

end OAI.NumberTheory.Transcendence.AGp.Cart
