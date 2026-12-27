module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Good

/-!
# Translating the regular lattice theorem
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open Common Function CategoryTheory BSDSpec.Abelian BSDSpec.P8.VII

variable {K F : Type} [Field K] [Field F] [Algebra K F] (A : AV K)
  {χ : BSDSpec.P8.VII.Char Gal(F/K)}

def model (t : Twist A.spec F χ) : Form A χ where
  B := t.av.av
  φ := GS.specIso.symm t.φ
  gal g := by
    refine GS.spec_injective ((GS.NatHom.spec_gal _ g).trans ?_)
    exact t.gal _

variable {A}

def Form.spec (t : Form A χ) : Twist A.spec F χ where
  B := t.B.spec
  av := t.B.spec_isAV
  φ := GS.specIso t.φ
  gal g := (GS.NatHom.spec_gal _ g).symm.trans (congrArg GS.NatHom.spec (t.gal g))

variable [NumberField K] [NumberField F]

lemma model_point (t : Twist A.spec F χ) :
    ((model A t).point : t.B.rational →+ A.spec.pts F) = t.embed :=
  AddMonoidHom.ext (model A t).point_eq

variable [Places F]

section
variable [Places K]

lemma Sharp.clear (s : Sharp A) : Clear A.spec where
  points := s.dry
  sha C :=
    NoP.of_injective (p := two) s.vanishes
      (Sel.toSha A.toGS C).toAddMonoidHom (Sel.toSha A.toGS C).injective
  kummer C := by
    let e := A.specSelLev C 2
    let k := (e.symm.toAddMonoidHom).comp (gridMap s.dry)
    refine ⟨k, e.symm.surjective.comp s.onto, fun x => ?_, fun x => ?_⟩
    · exact (map_eq_zero_iff e.symm e.symm.injective).trans (gridMap_kernel s.dry x)
    · exact (A.specSel_kummer_iff (n := 2) x (k (project x))).mpr
        (e.apply_symm_apply _)

lemma Woven.regular [IsGalois K F] (w : Woven A F) : Regular A.spec F where
  rank := w.rank
  clear := w.upperSharp.clear
  twist χ := (exists_form A χ).map Form.spec
  twists t := by
    rw [← model_point t]
    exact ⟨w.formRank (model A t), (w.formSharp (model A t)).clear, (model A t).thread_injective,
      (model A t).thread_range w.toRay⟩
  lattice := w.lattice
  test := w.test

end

lemma ray_spec [IsGalois K F] (b : Binary Gal(F/K)) (d : Dry A) (C : Completions K)
    (s : Nat.card (SelTwo A.spec C) = 2) (h : Doors A.spec F C)
    (p : SymPol A) (hp : Odd p.degree) :
    letI := C.places; Ray A F := by
  let := C.places
  have r : Room A F := by
    refine ⟨fun v => h.arch v, fun v => ?_⟩
    rcases h.finite (FPlace.equivPrime v) with e|⟨g,p,h'⟩
    · exact Or.inl e
    · exact Or.inr ⟨(good_spec _ _).mp g, p, h'.imp_right fun hu w hw =>
        hu (FPlace.equivPrime w) ((w.below_eq_iff v).mp hw)⟩
  exact r.ray b d ((Nat.card_congr (A.specSelLev C 2).symm.toEquiv).trans s) p hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
