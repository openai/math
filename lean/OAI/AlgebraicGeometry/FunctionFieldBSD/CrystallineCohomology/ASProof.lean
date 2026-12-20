module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ASSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ASField
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ExactCriterion
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.Rational
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras
/-!
# Artin–Schreier sequence of a UVE

'ASField' proves left exactness on fibres, by a primitive
elements argument on the kernel algebra of Verschiebung.
Here we use 'ExactCriterion' to deduce smoothness and left
exactness everywhere.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp.UVE

variable {k R T : Type} [CommRing k] [CommRing R] [CommRing T]
    {A : AGp (Sp k)} (U : A.UVE)
    (p : ℕ) [Fact p.Prime] (h : (p : R) = 0)
    {s t : k →+* R} (e : (fro p h).comp s = t)
    {X Y Z : AGp (Sp R)}
    (a : Cart (Sp.map t) X A) (b : Cart (Sp.map s) Y U.E)
    (c : Z.VectorCoords (Fin U.n))

def vtilHom : X ⟶ Y := (U.vtilOver p h e).toHom a b

def pcOver (s : k →+* R) (c : Z.VectorCoords (Fin U.n)) : HomOver U.E s Z (.id R) where
  pt i := (c.pt _).symm.toAddMonoidHom.comp (U.pc p (fro_char i h) (i.comp s))
  naturality i φ x := by
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, comp_apply]
    apply (c.pt _).injective
    rw [AddEquiv.apply_symm_apply, pc_natural]
    ext j
    rw [mapPt_eq,c.naturality,AddEquiv.apply_symm_apply]
    rfl

def pcHom : Y ⟶ Z := ((U.pcOver p h s c).comp b.toOver).asHom

lemma vtilHom_pt (i : R →+* T) (x : X.atPt i) :
    b.overPt i ((U.vtilHom p h e a b).pt _ x) =
      U.vtil p _ (fro_over p i e) (a.overPt i x) := by
  rw [vtilHom, HomOver.overPt_toHom, vtilOver_pt]

lemma pcHom_pt (i : R →+* T) (x : Y.atPt i) :
    c.pt _ ((U.pcHom p h b c).pt _ x) =
      U.pc p (fro_char i h) (i.comp s) (b.overPt i x) := by
  rw [pcHom, HomOver.asHom_pt]
  exact (c.pt _).apply_symm_apply _

lemma vtilHom_pcHom :
    U.vtilHom p h e a b ≫ U.pcHom p h b c = 0 := by
  refine Hom.ext_atPt fun i x => ?_
  apply (c.pt _).injective
  rw [comp_pt, AddMonoidHom.comp_apply, pcHom_pt, vtilHom_pt, pc_vtil]
  exact (map_zero _).symm

private lemma exactHom_iff (i : R →+* T) :
    Injective ((U.vtilHom p h e a b).pt (Sp.pt i)) ∧
      Exact ((U.vtilHom p h e a b).pt (Sp.pt i)) ((U.pcHom p h b c).pt (Sp.pt i)) ↔
    Injective (U.vtil p _ (fro_over p i e)) ∧
      Exact (U.vtil p _ (fro_over p i e)) (U.pc p (fro_char i h) (i.comp s)) := by
  refine and_congr ?_ ?_
  · have hv := U.vtilHom_pt p h e a b i
    constructor
    · intro h' x y hw
      obtain ⟨x,rfl⟩ := (a.overPt i).surjective x
      obtain ⟨y,rfl⟩ := (a.overPt i).surjective y
      rw [← hv, ← hv] at hw
      rw [h' ((b.overPt i).injective hw)]
    · intro h' x y hw
      exact (a.overPt i).injective (h' (by rw [← hv, ← hv, hw]))
  · symm
    exact Exact.iff_of_ladder_addEquiv (a.overPt i) (b.overPt i) (c.pt (Sp.pt i))
      (AddMonoidHom.ext fun x => (U.vtilHom_pt p h e a b i x).symm)
      (AddMonoidHom.ext fun x => (U.pcHom_pt p h b c i x).symm)

variable [VerschDegree]

lemma smooth_surjective_isKernel :
    Smooth (U.pcHom p h b c).alg.hom ∧
    AlgebraicGeometry.Surjective (U.pcHom p h b c).alg.hom ∧
    IsKernel (U.vtilHom p h e a b) (U.pcHom p h b c) := by
  have : Smooth X.alg.π := MorphismProperty.of_isPullback a.alg.pb U.abVar.smooth
  have : Smooth Y.alg.π := MorphismProperty.of_isPullback b.alg.pb U.smooth
  have hZ := c.isVector.goodAffine.1
  have := hZ.smooth
  have := hZ.geo
  refine (smooth_isKernel_of_fibre _ _ (U.vtilHom_pcHom p h e a b c) ?_ ?_).elim
    (fun hs hk => ⟨hs, by have := hs; exact Hom.surjective_of_open _, hk⟩)
  · intro K _ q T _ i
    obtain ⟨j,rfl⟩ := Sp.ptEquiv.symm.surjective q
    rw [show Sp.ptEquiv.symm j = Sp.pt j from rfl, Sp.pt_map, exactHom_iff]
    have e' := fro_over p j e
    exact ⟨U.vtilOver_injective p _ e' i, U.exact_vtilOver p _ e' i⟩
  · intro K _ q
    rw [c.finrank, (a.d rfl).finrank_eq, (b.d rfl).finrank_eq,
        U.lie_finrank, U.lie_finrank_E, Fintype.card_fin, U.lie_finrank]

private lemma exact_pc :
    Injective (U.vtil p h e) ∧ Exact (U.vtil p h e) (U.pc p h s) := by
  obtain ⟨Z,⟨c⟩⟩ := exists_VectorCoords (Sp R) (Fin U.n)
  let a := A.cart (Sp.map t)
  let b := U.E.cart (Sp.map s)
  have hk := (U.smooth_surjective_isKernel p h e a b c).2.2
  exact (U.exactHom_iff p h e a b c (.id R)).mp ⟨hk.inj _, hk.exact _⟩

private lemma surjective_pc [StrictHenselian R] (s : k →+* R) :
    Function.Surjective (U.pc p h s) := by
  obtain ⟨Z,⟨c⟩⟩ := exists_VectorCoords (Sp R) (Fin U.n)
  let a := A.cart (Sp.map ((fro p h).comp s))
  let b := U.E.cart (Sp.map s)
  obtain ⟨_,_,_⟩ := U.smooth_surjective_isKernel p h rfl a b c
  let i := RingHom.id R
  intro v
  obtain ⟨z,rfl⟩ := (c.pt (Sp.pt i)).surjective v
  obtain ⟨y,rfl⟩ := smooth_strict_pt_surj (U.pcHom p h b c) _ z
  exact ⟨_, (U.pcHom_pt p h b c i y).symm⟩

end OAI.NumberTheory.Transcendence.AGp.UVE

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

instance [AGp.VerschDegree] : AS where
  vtil_injective U p _ h _ _ e := (U.exact_pc p h e).1
  exact_pc U p _ h _ _ e := (U.exact_pc p h e).2
  pc_surjective U p _ h s := U.surjective_pc p h s
  totality := AGp.UVE.totality

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
