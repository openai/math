module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Prescribe.Prescribe
import OAI.NumberTheory.BirchSwinnertonDyer.Cassels
import OAI.NumberTheory.BirchSwinnertonDyer.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe.Generators

/-!
# The prescription theorem
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe

open BSD.Common _root_.CategoryTheory CategoryTheory Function
open BSDSpec
open BSDSpec.Abelian hiding Sha
open BSDSpec.Prescribe (Optimal Splits Sha Orthogonal Direct Prescriptions)

section

variable {N : ℕ} {G : Type} [AddCommGroup G]
variable {A : AV ℚ} (C : Completions ℚ)

private lemma splits (x : Sha A.spec C) (K : FieldOf) :
    Splits x K ↔ Split (Sel.toSha _ C x) K.fixingSubgroup := by
  constructor
  · rintro ⟨_,h,rfl,g⟩
    obtain ⟨z,rfl⟩ := Sel.lift_sha A.toGS C h
    exact ⟨z,(Sel.toSha_shaCl _ C z h).symm,g⟩
  · rintro ⟨z,h,g⟩
    have hz := (Sel.locallySplit_iff _ C z).mpr (by rw [h]; exact (Sel.toSha _ C x).prop)
    exact ⟨_,hz,(Sel.toSha _ C).injective (Subtype.ext ((Sel.toSha_shaCl _ C z hz).trans h)),g⟩

private def upload (f : G →+ A.Sha) : G →+ Sha A.spec C :=
  (Sel.toSha _ C).symm.toAddMonoidHom.comp f

private lemma read (f : G →+ A.Sha) (x : G) :
    Sel.toSha _ C (upload C f x) = f x :=
  (Sel.toSha _ C).apply_symm_apply _

variable [NeZero N] {T : Tower N} (h : KilledBy N G)
include h

private lemma opt {f : G →+ A.Sha} (g : Quick T f) (i : Injective f) (x : G) :
    Optimal T.K (upload C f x) := by
  have d : addOrderOf (upload C f x) = addOrderOf (f x) := by
    conv_rhs => rw [← read C f]
    exact (addOrderOf_injective (Sel.toSha A.toGS C).toAddMonoidHom
      (Sel.toSha A.toGS C).injective (upload C f x)).symm
  constructor
  · intro K k
    rw [splits,read,d]
    exact Split.period_dvd K
  · obtain ⟨L,l,e,m⟩ := g.optimal i x (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h x))
    exact ⟨_,l,e.trans d.symm,(splits ..).mpr (by rw [read]; exact m)⟩

omit h in
private lemma pair (P : Line A) (x y) :
    P.specPairing C x y = P.ct (Sel.toSha _ C x) (Sel.toSha _ C y) := rfl

variable [Finite G] {b : Form G}

private lemma direct (P : Line A) (p : Perfect b)
    (i j : G →+ A.Sha) (a : Quick T i) (d : Quick T j)
    (e : ∀ x y, P.ct (i x) (j y) = b x y) :
    Direct T.K P.spec b := by
  intro C
  obtain ⟨r,l,m⟩ := p.retract P.ct i j e
  refine ⟨_,upload C i,upload C j,r.comp (Sel.toSha _ C).toAddMonoidHom,
    P.specPairing_ok C, fun x => ?_, fun x => ⟨opt C h a l.injective x,
      opt C h d (p.injective_right P.ct i j e) x⟩,
    fun x y => by rw [pair,read,read,e], fun x y => by rw [pair,read,m]; rfl⟩
  change r (Sel.toSha _ C _) = _
  rw [read,l]

private lemma orthogonal (T : Tower N) {s} (p : Perfect b) (g : Shape s b) :
    ∃ (A : AV ℚ) (P : Line A), Sound s P ∧ Orthogonal T.K P.spec b := by
  obtain ⟨A,P,t,i,r,a,l,e,m,m'⟩ := (realize T h p g).ortho p
    (g.imp_left fun x => ⟨x.1,x.2.1⟩)
  refine ⟨_,P,t,fun C => ⟨_,upload C i,r.comp (Sel.toSha _ C).toAddMonoidHom,
    P.specPairing_ok C,fun x => ?_,opt C h a l.injective, fun x y => by rw [pair,read,read,e],
    fun x y => by rw [pair,read,m']; rfl, fun x y => by rw [pair,read,m]; rfl⟩⟩
  change r (Sel.toSha _ C _) = _
  rw [read,l]

private lemma all_shapes (T : Tower N) : Prescriptions G T.K := by
  constructor
  · obtain ⟨b,p,A,P,t,i,j,a,d,-,e⟩ := simple T h
    exact ⟨_,P.spec,A.spec_isAV,P.spec_isDuality.mpr t.duality,b,p,direct h P p i j a d e⟩
  · intro o b s p
    obtain ⟨A,P,t,k⟩ := orthogonal h T p (.inl ⟨rfl,s,o⟩)
    exact ⟨_,P.spec,A.spec_isAV,P.spec_isDuality.mpr t.duality,
      (P.spec_isAdjoint ..).mpr (skew_adj t),k⟩
  · intro b s p
    obtain ⟨A,P,t,k⟩ := orthogonal h T p (.inr ⟨rfl,s⟩)
    exact ⟨_,P.spec,A.spec_isAV,P.spec_isDuality.mpr t.duality,
      (P.spec_isPolarization_linear (𝟙 _) P.linear_isAdjoint).mpr
        (by rw [Category.id_comp]; exact t.ample rfl),k⟩

end

public theorem prescribe_impl : BSDSpec.Prescribe.Theorem := by
  intro G _ _ L d g c e
  have : NeZero (AddMonoid.exponent G) := ⟨(e ▸ Module.finrank_pos).ne'⟩
  obtain ⟨T,r⟩ := @Tower.of_field _ _ L d g c e
  rw [← r]
  exact all_shapes (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp dvd_rfl) T

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe
