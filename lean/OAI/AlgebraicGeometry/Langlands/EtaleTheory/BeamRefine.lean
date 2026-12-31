module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.ClearNear
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SplitBeam
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial

/-!
# Generic finiteness via split compactification
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Sh
set_option autoImplicit false

variable {R : CommAlgCat.{0} ℤ} [IsDomain R]
variable {ℓ n d : ℕ} {A : Sh etale (Lyn (Spec R))}

variable [ProperBC] [LynFacts] [Concrete] [Fact ℓ.Prime]
variable (inv : InvertibleOn (Spec R) ℓ)
include inv

lemma FiniteRefinement.beam (r : FiniteRefinement (Spec R)) (k : A.Killed (ℓ^n))
    (h : (A.pull (Lyn.map (r.v ≫ r.i))).Beam (Lyn.π _) d) :
    A.BeamNear (Lyn.π (Spec R)) (origin R) d := by
  intro t
  have sq := Lyn.pullback (r.v ≫ r.i)
  refine ⟨_,r.i,r.openImm,origin_mem r.openImm.pt.isOpen_range (Dense.nonempty r.dense),
    Clear.of_finite r.finite r.surj ((h t).sub _ (fun p =>
      (ProperBC.base (Lyn.facts _).proper k sq (inv.pull (r.v ≫ r.i)) t p).injective))⟩

variable [IsNoetherianRing R] [CurveBeam] [CoverCompactAPI]
variable {U Y : Spc} {j : U ⟶ Lyn (Spec R)} {g : Y ⟶ U}

private abbrev ca (T : Type) [CommRing T] : Algebra ℤ T := inferInstance

omit inv [ProperBC] [LynFacts] [Concrete] [CurveBeam] in
private lemma refine_cover (hj : OpenImm j) (hu : Nonempty U.Pt)
    (hg : FiniteMap g) (he : Etale g) :
    ∃ r : FiniteRefinement (Spec R), SplitAfter j g (r.v ≫ r.i) := by
  obtain @⟨T,c,a⟩ := R
  have e : a = ca T := Algebra.algebra_ext _ _ fun _ =>
    DFunLike.congr_fun (Subsingleton.elim ..) _
  subst a
  exact CoverCompactAPI.relative (A := T) hj hu hg he

omit [CurveBeam] in
lemma beam_boundary (k : A.Killed (ℓ^n)) (c : A.Constructible)
    (hj : OpenImm j) (hu : Nonempty U.Pt) (z : (A.pull j).Blank) :
    A.BeamNear (Lyn.π (Spec R)) (origin R) 2 := by
  obtain ⟨r,_,a,j',sq,_,_,_,_,⟨b⟩⟩ :=
    refine_cover hj hu (.of_isIso (𝟙 U)) (OpenImm.of_isIso _).etale
  refine r.beam inv k ?_
  have l := (Lyn.facts (spec r.B)).proper
  have := l.finiteType.locallyFiniteType.representable.scheme
  refine (b.below.beam l.separated (hj.base sq) (c.pull _) ?_).mono (by decide)
  change (A.pull (j' ≫ Lyn.map (r.v ≫ r.i))).Blank
  rw [← sq.w]
  exact fun p => z (p.map a)

lemma beam_permutation (hj : OpenImm j) (hu : Nonempty U.Pt)
    (hg : FiniteMap g) (he : Etale g)
    (h : A.Extension j ((residue etale Y ℓ).image g 0)) :
    A.BeamNear (Lyn.π (Spec R)) (origin R) 2 := by
  have k : A.Killed (ℓ^1) := by
    rw [pow_one]
    obtain ⟨a,e⟩ := h.iso
    exact h.support.killed (((killed_residue etale Y ℓ).image g 0).of_injective (f := a)
      (fun p => (e p).injective))
  obtain ⟨r,U',a,j',sq,Y',b,g',t,⟨sc⟩⟩ := refine_cover hj hu hg he
  have := (Lyn.facts (Spec R)).proper.finiteType.locallyFiniteType.representable.scheme
  have := hj.scheme
  have := (Lyn.facts (spec r.B)).proper.finiteType.locallyFiniteType.representable.scheme
  have := (hj.base sq).scheme
  have z := h.base sq
  refine r.beam inv k (sc.beam (hj.base sq) (inv.pull (r.v ≫ r.i))
    ⟨z.support,z.iso.trans ?_⟩)
  exact ⟨_,IntegralBC.base hg.integralMap (residue etale Y ℓ) t 0⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
