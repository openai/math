module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalFactors.Model
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Division
import OAI.NumberTheory.Transcendence.Deep.Et.Loc

/-! # Reduction induces an isomorphism of Tate modules -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly

variable {S : Scheme} {G : AGp S}

open IsLocalRing

variable {R L : Type} [CommRing R] [HenselianLocalRing R] [Field L] [IsAlgClosed L]

private lemma strict (p : R →+* L) (h : Function.Surjective p) :
    IsStrictCenter (Sp.map p default) := by
  have : IsLocalHom p := h.isLocalHom
  have surj : Function.Surjective (ResidueField.lift p) := by
    intro x
    obtain ⟨a,rfl⟩ := h x
    exact ⟨residue _ a, rfl⟩
  let e := RingEquiv.ofBijective _ ⟨(ResidueField.lift p).injective, surj⟩
  have : IsAlgClosed (ResidueField R) := IsAlgClosed.of_ringEquiv _ _ e.symm
  have : StrictHenselian R := ⟨by infer_instance⟩
  rw [show (default : Sp L) = closedPoint L from Subsingleton.elim _ _]
  rw [show Sp.map p (closedPoint L) = closedPoint R from comap_closedPoint p]
  exact isStrictCenter_closedPoint R

open Modularity.TateModule

lemma reduction [Smooth G.alg.π] {s : S.pt R} {t : S.pt L}
    {ℓ : ℕ} [Fact ℓ.Prime] (h : IsUnit (ℓ : Γ(S, ⊤)))
    (p : R →+* L) (hp : Function.Surjective p) (e : s.map p = t) :
    Function.Bijective (Tate.map ℓ (G.map p e)) := by
  refine Tate.map_bijective_of_tor ℓ (fun n => ?_)
  let f := ((ℓ ^ n : ℕ) : G.End)
  have : Etale f.alg.hom := G.division_etale (by rw [Nat.cast_pow]; exact h.pow _)
  have iff {A : Type} [CommRing A] {s : S.pt A} (x : G.pt s) :
      x ∈ torsion _ (ℓ^n) ↔ x.val.hom ≫ f.alg.hom = (0 : G.pt s).val.hom := by
    change _ ↔ (f.alg.hom.pt x.val).hom = _
    rw [AGp.alg_val, ← Scheme.pt.ext_iff, ← AGp.pt.ext_iff, AGp.natCast_pt]
    rfl
  constructor
  · intro x y hxy
    have hxy : G.map p e x.val = G.map p e y.val := congrArg Subtype.val hxy
    refine Subtype.ext (AGp.pt.ext (Scheme.pt.ext ?_))
    apply StrictUniqueLift.ext f.alg.hom (Sp.map p) (strict p hp)
    · rw [(iff _).mp x.property, (iff _).mp y.property]
    · exact congrArg (fun z : G.pt t => z.val.hom) hxy
  · intro x
    let z := (0 : G.pt s)
    obtain ⟨y,hy,hyx⟩ := StrictUniqueLift.exists_lift f.alg.hom
      (Sp.map p) (strict p hp) z.val.hom x.val.val.hom
      (by rw [(iff _).mp x.property, ← map_zero (G.map p e)]; rfl)
    let y' := G.mkPt (s := s) ⟨y⟩ (Scheme.pt.ext (by
      change y ≫ G.alg.π = _
      conv_lhs => rw [← f.alg.over]
      rw [← Category.assoc, hy]
      exact congrArg Scheme.pt.hom z.property))
    exact ⟨⟨y', (iff _).mpr hy⟩, Subtype.ext (AGp.pt.ext (Scheme.pt.ext hyx))⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.LocalPoly
