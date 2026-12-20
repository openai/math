module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Fro
public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ExactCriterion
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras

/-!
# Artin-Schreier systems

Over a strictly henselian ring of characteristic p, if L is an
endomorphism of R^ι with ι finite, the additive map
`x ↦ x - L (Frobenius ∘ x)` is surjective.
We argue via the vector group: the derivative is the identity, so this
map is smooth and surjective.
-/

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory AGp

lemma lang {p : ℕ} [Fact p.Prime] {R ι : Type}
    [CommRing R] [StrictHenselian R] (hp : (p : R) = 0)
    [Finite ι] (L : (ι → R) →ₗ[R] (ι → R)) :
    Function.Surjective (fun x => x - L (fro p hp ∘ x)) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨V, ⟨c⟩⟩ := exists_VectorCoords (Sp R) ι
  let M := LinearMap.toMatrix' L
  let a {T : Type} [CommRing T] (s : (Sp R).pt T) : V.pt s →+ V.pt s :=
    .id _ - (c.pt s).symm.toAddMonoidHom.comp
      ((M.map s.toRingHom).mulVecLin.toAddMonoidHom.comp
        (((fro p (fro_char s.toRingHom hp)).toAddMonoidHom.compLeft ι).comp
          (c.pt s).toAddMonoidHom))
  have ha {T : Type} [CommRing T] (s : (Sp R).pt T) (v) : c.pt s (a s v) =
      c.pt s v - (M.map s.toRingHom).mulVec
        (fro p (fro_char s.toRingHom hp) ∘ c.pt s v) := by
    simp only [a, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub,
      AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.apply_symm_apply]; rfl
  let g : V ⟶ V := ⟨a, by
    rintro T U _ _ s t φ rfl v
    apply (c.pt _).injective
    ext i
    rw [c.naturality, ha, ha, Pi.sub_apply, Pi.sub_apply, map_sub, c.naturality,
      φ.map_mulVec, Matrix.map_map]
    have e : fro p (fro_char (s.map φ).toRingHom hp) ∘ c.pt _ (V.map φ rfl v) =
        φ ∘ (fro p (fro_char s.toRingHom hp) ∘ c.pt s v) := by
      ext; simp [c.naturality, fro_apply]
    rw [e, Sp.toRingHom_map]
    rfl⟩
  have hg {T : Type} [CommRing T] (s : (Sp R).pt T) (v) : c.pt s (g.pt s v) =
      c.pt s v - (M.map s.toRingHom).mulVec
        (fro p (fro_char s.toRingHom hp) ∘ c.pt s v) := ha s v
  have hv := c.isVector.goodAffine.1
  have := hv.smooth
  have := hv.geo
  have : Smooth g.alg.hom := by
    apply Hom.smooth_of_d
    intro K _ s v
    refine ⟨v,dualPt_injective ((c.pt _).injective ?_)⟩
    have e : fro p (fro_char (thick s).toRingHom hp) ∘ c.pt _ v.dualPt = 0 := by
      funext i
      rw [Pi.zero_apply, Function.comp_apply, fro_apply]
      change c.val v.dualPt i ^ p = 0
      rw [c.val_dualPt]
      apply pow_eq_zero_of_le (Fact.out (p := p.Prime)).two_le
      let w : DualNumber K := TrivSqZeroExt.inr (c.lie s v i)
      change w ^ 2 = 0
      rw [pow_two]
      exact TrivSqZeroExt.inr_mul_inr K _ _
    rw [dualPt_d, hg, e, Matrix.mulVec_zero, sub_zero]
  have := Hom.surjective_of_open g
  intro y
  obtain ⟨v,rfl⟩ := (c.pt (Sp.pt (.id R))).surjective y
  obtain ⟨w,rfl⟩ := smooth_strict_pt_surj g _ v
  refine ⟨c.pt _ w, ?_⟩
  dsimp only
  rw [hg, Sp.toRingHom_pt, ← LinearMap.toMatrix'_mulVec]
  rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
