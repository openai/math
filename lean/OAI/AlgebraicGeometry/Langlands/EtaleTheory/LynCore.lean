module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CurveBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBeam
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BeamRefine
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LineDrop
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Carousel.Cover.Report
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sylow

/-!
# Projective-line dévissage
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Sh
set_option autoImplicit false

variable [ProperBC] [LynFacts] [Concrete] [CurveBeam] [CoverCompactAPI] [CarouselTheory]

section
variable {R : CommAlgCat.{0} ℤ} [IsDomain R] [IsNoetherianRing R]
variable {ℓ n : ℕ} [Fact ℓ.Prime] (inv : InvertibleOn (Spec R) ℓ)
include inv

private lemma beam_open {U : Spc} [LocNoetherianScheme U] [ConnectedSpace U.Pt]
    {j : U ⟶ Lyn (Spec R)} (hj : OpenImm j)
    {F : Sh etale U} (k : F.Killed (ℓ^n)) (l : F.FinLisse) :
    (F.extend (open_border hj)).BeamNear (Lyn.π (Spec R)) (origin R) 2 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty U.Pt)
  obtain ⟨p,_⟩ := etale.loc_surjective U x
  have e := open_border hj
  let P (A : Sh etale U) :=
    (A.extend e).BeamNear (Lyn.π (Spec R)) (origin R) 2
  suffices d : Devise ℓ n p (etale.pathBase U) P from
    d.all ⟨l,k.dvd (pow_dvd_pow _ (Nat.le_succ n))⟩
  unfold P
  constructor
  · intro A z
    have b : (A.extend e).Blank := .of_one ((Blank.killed z 1).extend _)
    exact b.beam.near _
  · intro A B C _ _ _ a b s
    exact (s.extend e).beamNear
  · intro A B _ _ a b r h
    exact h.retract (a.extend e) (b.extend e)
      (by rw [← Hom.comp_extend, r, id_extend])
  · intro I _ C _ _
    obtain ⟨D⟩ := CarouselTheory.cover (etale.pathBase U) C
    let A := C.packet (etale.pathBase U) (Peel.Mod ℓ)
    have o : A.Iso ((residue etale D.Y ℓ).image D.f 0) :=
      ⟨_,D.report_iso (Peel.Mod ℓ)⟩
    exact beam_permutation inv hj ⟨x⟩ D.finite D.etale'
      ⟨A.supported_extend e,(A.extension e).iso.trans o⟩

private lemma beam_generic {A : Sh etale (Lyn (Spec R))}
    (k : A.Killed (ℓ^n)) (c : A.Constructible) :
    A.BeamNear (Lyn.π (Spec R)) (origin R) 2 := by
  obtain ⟨T,_,_,j,hj,l,_⟩ := c.stratified.line
  have ht := Site.Spatial.chart (S := etale) hj
  refine (A.rim_ses ht).beamNear ?_
    (beam_boundary inv (k.rim ht) (c.rim ht) hj inferInstance (A.rim_blank ht))
  obtain ⟨a,e⟩ := (open_border hj).unique (A.cut_extension ht)
    ((A.pull j).extension (open_border hj))
  intro i
  exact (beam_open inv hj (k.pull j) l i).sub (a.image _ _) (fun p => (e.image _ _ p).injective)

end

theorem lyn_of_curve : LynBeam := by
  constructor
  intro X _ ℓ n _ inv A k c i
  apply Clear.test
  intro R _ _ u
  have e := ProperBC.base (Lyn.facts X).proper k (Lyn.pullback u) (inv.pull u) i
  exact (beam_generic (inv.pull u) (k.pull _) (c.pull _) i).sub _
    (fun p => (e p).injective)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
