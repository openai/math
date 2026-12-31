module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cohomology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Derived
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Dense
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec

/-!
# Absolute comparison
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag

open CategoryTheory NumberTheory.Langlands.AG

variable [Concrete] {R : Type} [CommRing R] (d : ℕ) (X : Over (spec R))

abbrev hz (A : AffCoeff R) := A.extend.derived zariski
abbrev dn {A B : AffCoeff R} (f : A.Hom B) : (hz A).Hom (hz B) := f.extend.derived zariski


omit [Concrete] in
lemma square {A B C D : AffCoeff R}
    (f : A.Hom B) (g : B.Hom D) (u : A.Hom C) (v : C.Hom D)
    (h : ∀ {S : Type} [CommRing S] (x : R →+* S) (i z),
      (g.app x).f i ((f.app x).f i z) = (v.app x).f i ((u.app x).f i z))
    (i z) :
    ((dn g).app X.hom).H i (((dn f).app X.hom).H i z) =
      ((dn v).app X.hom).H i (((dn u).app X.hom).H i z) := by
  have k : g.extend.comp f.extend = v.extend.comp u.extend := by
    ext U t j y
    apply D.ext_pt (t ≫ sp (RingHom.id R))
    intro S _ x
    simp only [Coeff.Hom.comp_app,Cx.Hom.comp_f,AddMonoidHom.comp_apply]
    rw [AffCoeff.Along.at_app,AffCoeff.Along.at_app,
      AffCoeff.Along.at_app,AffCoeff.Along.at_app]
    exact h ..
  have l := (DR.derived_comp zariski g.extend f.extend).symm.trans
    ((congrArg _ k).trans (DR.derived_comp zariski v.extend u.extend))
  exact Cx.comm_H (fun j y ↦ congrArg
    (fun a => Cx.Hom.f (Coeff.Hom.app a X.hom) j y) l) i z

variable [IsScheme X.left]

lemma aff_qi {S T : Type} [CommRing S] [CommRing T] {A : AffCoeff S} {B : AffCoeff T}
    {σ : S →+* R} {τ : T →+* R} (f : A.Along B σ τ)
    (h : ∀ {F : Type} [CommRing F] (u : spec F ⟶ X.left), OpenImm u →
      ∀ x, u ≫ X.hom = sp x → (f.app x).QI) :
    ((f.extend.derived zariski).app X.hom).QI := by
  suffices (f.extend.pull X.hom).Local zariski from this.qi
  apply Coeff.Hom.local_zar
  intro F _ u hu
  change (f.extend.app (u ≫ X.hom)).QI
  obtain ⟨x,e⟩ := spec.sp_surjective (u ≫ X.hom)
  rw [← e]
  exact f.qi x (h u hu x e.symm)

abbrev lhsMap := (dn (left R d)).app X.hom
abbrev rhsMap := (dn (right R d)).app X.hom

lemma rhs_qi : (rhsMap d X).QI :=
  aff_qi X (right R d) (fun _ _ x _ ↦ qi_right d x)

def abs (i) : H 0 d X.hom i →+ DR.H (DR.head d) X i :=
  (AddEquiv.ofBijective _ (rhs_qi d X i)).symm.toAddMonoidHom.comp ((lhsMap d X).H i)

lemma abs_eq (i z) :
    (rhsMap d X).H i (abs d X i z) = (lhsMap d X).H i z :=
  (AddEquiv.ofBijective _ (rhs_qi d X i)).apply_symm_apply _

lemma abs_bijective (h : (lhsMap d X).QI) (i) :
    Function.Bijective (abs d X i) :=
  (AddEquiv.ofBijective _ (rhs_qi d X i)).symm.bijective.comp (h i)

lemma abs_map (Y : Over (spec R)) [IsScheme Y.left] (f : Y.left ⟶ X.left)
    (w : f ≫ X.hom = Y.hom) (i z) :
    abs d Y i (mapH _ _ f w i z) =
      DR.map (Y := Y) _ (.id R) f w i (abs d X i z) := by
  change _ = (DR.Raw.pull (v := Y.hom) _ (.id R) f w).H i _
  rw [DR.Raw.pull_linear]
  apply (rhs_qi d Y i).1
  rw [abs_eq]
  refine (Cx.comm_H ((dn (left R d)).res f w) i z).symm.trans ?_
  exact (congrArg _ (abs_eq d X i z).symm).trans
    (Cx.comm_H ((dn (right R d)).res f w) i (abs d X i z))

lemma abs_drop {a b} (h : a ≤ b) (i z) :
    abs a X i (dropH dvd_rfl h _ i z) =
      DR.lower (DR.head_le h) X i (abs b X i z) := by
  apply (rhs_qi a X i).1
  rw [abs_eq]
  refine (square X (left R b) (reduce R h) (drop dvd_rfl h) (left R a)
    (fun x ↦ reduce_left x h) i z).symm.trans ?_
  exact (congrArg _ (abs_eq b X i z).symm).trans
    (square X (right R b) (reduce R h) (DR.drop R (DR.head_le h)) (right R a)
      (fun x ↦ reduce_right x h) i (abs b X i z))

lemma abs_cup {i j k} (e : i+j=k) (x y) :
    abs d X k (cupH _ _ _ e x y) =
      DR.cup (DR.self _) X e (abs d X i x) (abs d X j y) := by
  apply (rhs_qi d X k).1
  rw [abs_eq]
  have l := (prod 0 d).commute (pair R d)
    (left R d) (left R d) (left R d) (pair_left d)
  have r := (DR.pair R (DR.self _)).commute (pair R d)
    (right R d) (right R d) (right R d) (pair_right d)
  refine ((l.derived zariski X.hom).H e x y).trans ?_
  refine Eq.trans ?_ ((r.derived zariski X.hom).H e (abs d X i x) (abs d X j y)).symm
  exact congrArg₂ (fun a b ↦
    (((pair R d).extend.derived zariski).app X.hom).H e a b)
    (abs_eq d X i x).symm (abs_eq d X j y).symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag

