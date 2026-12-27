module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Punctures
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.SpreadTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryRelative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.SpreadEtale

/-!
# Good models detecting loop transport

Assemble the geometric input for the fibered-curve trace.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate

namespace BSD.Weight.Spread

variable {A : Type} [CommRing A]

open Filter

variable {B C : QP A}

theorem resolves_away [Ground A] (v : B ⟶ C) (h : C.Proj) :
    ∃ x : A, x ≠ 0 ∧ Resolves (v.bc (algebraMap A (Localization.Away x))) := by
  obtain ⟨x,hx,X,hX,D,j,g,hj,e⟩ := QP.exists_snc_away_one v h
  exact ⟨x,hx,X,hX,D,j,hj,g,e⟩

theorem eventually_resolves [Ground A] (v : B ⟶ C) (h : C.Proj) :
    ∀ᶠ t in Test.generic A, Resolves (v.bc t.a) := by
  obtain ⟨x,hx,r⟩ := resolves_away v h
  exact (Test.generic_away (Localization.Away x) x hx).mpr
    (Eventually.of_forall fun t => r.bc t.a)

variable {R : Type} [CommRing R] {W : Web R}

private lemma transfer {S : Type} [CommRing S] (p : B.space.PointMap R)
    {a a' : A →+* S} (e : a = a') {E D : QP S} {d : D ⟶ B.bc a'} (c : E ⟶ B.bc a)
    (i : E ≅ D) (w : i.hom ≫ d = c ≫ (B.bcEq e).hom)
    {hd : d.hom.IsEtCover} (h : Watches W (QP.paramBC p a') hd)
    (hc : c.hom.IsEtCover) :
    Watches W (QP.paramBC p a) hc := by
  subst a'
  exact h.iso i w hc

open IsLocalization

private lemma locComplex {S : Type} [CommRing S] [Algebra A S]
    [IsLocalization (denoms A) S] (x : A) (i : Localization.Away x →+* S)
    (hi : i.comp (algebraMap A _) = algebraMap A S)
    (a : Localization.Away x →+* ℂ) :
    ∃ b : S →+* ℂ, b.comp i = a := by
  refine ⟨IsLocalization.lift (Ground.unit_denoms (a.comp (algebraMap A _))), ?_⟩
  apply ringHom_ext (Submonoid.powers x)
  rw [RingHom.comp_assoc, hi, lift_comp]

private theorem watches_away [Ground A] [Ground R] (p : B.space.PointMap R)
    (h : Arithmetic W) :
    ∃ x : A, x ≠ 0 ∧
      ∃ (D : QP (Localization.Away x)) (d : D ⟶ B.bc (algebraMap _ _)) (hd : d.hom.IsEtCover),
        Watches W (QP.paramBC p _) hd := by
  obtain ⟨S,_,_,_,s,-⟩ := Ground.rat (A := A)
  obtain ⟨D,d,hd,hw⟩ := exists_frame (QP.paramBC p (algebraMap A S)) h s
  let N := RingNet.locNet S (denoms A)
  let b := RingNet.locBase S (denoms A)
  obtain ⟨x,E,c,hc₁,hc₂,i,w⟩ := (QP.eventually_finite_etale b d hd.finite hd.etale).exists
  have hx : x.val ≠ 0 := by
    have : ∀ z ∈ denoms A, z ≠ (0 : A) := by
      rintro _ ⟨z,hz,rfl⟩
      exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hz)
    exact this _ x.mem
  refine ⟨x.val,hx,E,c,⟨hc₁,hc₂⟩,?_⟩
  have hc : c.hom.IsEtCover := ⟨hc₁,hc₂⟩
  apply Watches.of_bc (N.ι x) (locComplex x.val _ (b.ι_of x))
  exact transfer p (b.ι_of x) (c.bc (N.ι x)) i w hw (hc.bc _)

theorem eventually_watches [Ground A] [Ground R] (p : B.space.PointMap R)
    (h : Arithmetic W) (j : B ⟶ C) (hC : C.Proj) :
    ∀ᶠ t in Test.generic A,
      ∃ (D : QP t.f.R) (d : D ⟶ B.bc t.a) (hd : d.hom.IsEtCover),
        Watches W (QP.paramBC p _) hd ∧ Resolves (d ≫ j.bc _) := by
  obtain ⟨x,hx,D,d,hd,hw⟩ := watches_away p h
  have := Ground.away hx
  apply (Test.generic_away (Localization.Away x) x hx).mpr
  filter_upwards [eventually_resolves (d ≫ j.bc _) (hC.bc (algebraMap _ _))] with t ht
  exact ⟨_,d.bc t.a,hd.bc t.a,hw.bc t.a,ht⟩

open scoped Analytic

/-- A good model and connected cover of the generic curve,
detecting loop action at a prescribed complex point. -/
def Model (W : Web R) {f : Fr} {B C : QP f.R}
    (p : B.space.PointMap R) (j : B ⟶ C) : Prop :=
  ∀ x : B.space.pt (cx.comp f.gen),
    ∃ (D : QP f.R) (d : D ⟶ B) (hd : d.hom.IsEtCover),
      Scalar.Compactifies f.gen f.red j.hom d.hom ∧
      ConnectedSpace (D.space.pt (cx.comp f.gen)) ∧
      ∃ y, Sees W p hd x y

theorem eventually_model [Ground A] [Ground R] (p : B.space.PointMap R)
    (h : Arithmetic W) (j : B ⟶ C) [IsOpenImmersion j.hom.scheme.left]
    (hB : B.Dim 1) (hC : C.Proj) :
    ∀ᶠ t in Test.generic A, Model W (QP.paramBC p t.a) (j.bc t.a) := by
  filter_upwards [eventually_watches p h j hC] with t ht
  obtain ⟨D,d,hd,hw,r⟩ := ht
  intro x
  obtain ⟨y,hy⟩ := hw _ x
  obtain ⟨V,i,ho,hc,yr,hV,hr⟩ := r.piece y.1
  rw [← Category.assoc] at hr
  have hi : i.hom.IsEtCover := ⟨inferInstance,inferInstance⟩
  have := j.prop_bc @IsOpenImmersion inferInstance t.a
  exact ⟨V, i ≫ d, hi.comp hd, hr.compactifies (hi.comp hd) (hB.bc _),
    hV, hy.of_mono i rfl _ yr⟩

end BSD.Weight.Spread

end OAI.NumberTheory.BirchSwinnertonDyer
