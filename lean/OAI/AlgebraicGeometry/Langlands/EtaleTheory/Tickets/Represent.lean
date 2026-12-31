module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets

/-!
# Representing the tickets

On the étale site, a local system of labels with small index set
has a representing space. The universal property on affines extends
by testing agreement on probe points.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Site Filter Topology NumberTheory.Langlands.AG Space

namespace Tickets

variable {S : Site} [S.Spatial] {X U : Spc} {I : Type 1}
variable (T : Tickets S X I)

lemma of_affine {u : U ⟶ X} {s : S.Pt U → I}
    (h : ∀ {A : CommAlgCat.{0} ℤ} (f : Spec A ⟶ U),
      T.Mem (f ≫ u) (fun p => s (p.map f))) :
    T.Mem u s :=
  T.mem_of_agree (fun f _ k =>
    Pt.open_affine (fun g => T.agree (T.pull k g) (h (g ≫ f))))

variable {A B : CommAlgCat.{0} ℤ}

/-- Element over an affine. -/
@[ext]
structure Cell (A : CommAlgCat.{0} ℤ) where
  x : X A
  label : S.Pt (Spec A) → I
  valid : T.Mem (ofPoint x) label

variable [Small.{0} I]

private lemma small_cell : Small.{0} (T.Cell A) := by
  have h (q : PrimeSpectrum A) := S.loc_surjective _ ((ptSpec A).symm q)
  choose r hr using h
  refine small_of_injective (f := fun a : T.Cell A => (a.x, a.label ∘ r)) ?_
  rintro ⟨x,s,k⟩ ⟨y,t,l⟩ e
  obtain ⟨rfl,e⟩ := Prod.mk.inj e
  refine Cell.ext rfl (funext fun p => ?_)
  have g : (r (ptSpec A p.loc)).loc = p.loc := by rw [hr,Homeomorph.symm_apply_apply]
  exact ((Pt.insep g).mem_open_iff (T.agree k l)).mp (congrFun e _)

attribute [local instance] small_cell

private def Cell.map (φ : A ⟶ B) (a : T.Cell A) : T.Cell B where
  x := X.map φ a.x
  label p := a.label (p.map (Spec.map φ))
  valid := by rw [ofPoint_map]; exact T.pull a.valid _

private def house : Spc where
  obj A := Shrink.{0} (T.Cell A)
  map φ y := equivShrink _ (Cell.map T φ ((equivShrink _).symm y))
  map_id y := by
    rw [← Equiv.eq_symm_apply]
    exact Cell.ext (X.map_id _) rfl
  map_comp φ ψ y := by
    rw [Equiv.symm_apply_apply]
    exact congrArg _ (Cell.ext (X.map_comp ..) rfl)

private def unpack : T.house A ≃ T.Cell A := (equivShrink _).symm

private lemma unpack_map (φ : A ⟶ B) (a) :
    T.unpack (T.house.map φ a) = Cell.map T φ (T.unpack a) :=
  Equiv.symm_apply_apply _ _

private def project : T.house ⟶ X where
  app y := (T.unpack y).x
  naturality φ y := congrArg Cell.x (T.unpack_map φ y)

end Tickets

namespace Tickets

variable [Concrete] {X U : Spc} {I : Type 1} [Small.{0} I]
variable (T : Tickets etale X I) {A : CommAlgCat.{0} ℤ}

private def taut (p : etale.Pt T.house) : I :=
  (T.unpack (p.x.app (𝟙 _))).label (Pt.origin _)

private lemma taut_ofPoint (y : T.house A) (p : etale.Pt (Spec A)) :
    T.taut (p.map (ofPoint y)) = (T.unpack y).label p := by
  rw [taut]
  let φ := p.x.app (𝟙 _)
  change (T.unpack (T.house.map φ y)).label (Pt.origin _) = _
  erw [unpack_map]
  change (T.unpack y).label ⟨p.probe,Spec.map φ⟩ = _
  rw [show Spec.map φ = p.x from ofPoint_app_id _]

private lemma taut_valid : T.Mem T.project T.taut := by
  refine T.of_affine (fun f => ?_)
  rw [← ofPoint_app_id f]
  rw [ofPoint_comp]
  rw [funext (T.taut_ofPoint _)]
  exact (T.unpack _).valid

private def parcel {u : U ⟶ X} {s} (h : T.Mem u s) (x : U A) : T.Cell A where
  x := u.app x
  label p := s (p.map (ofPoint x))
  valid := by rw [← ofPoint_comp]; exact T.pull h _

private def build {u : U ⟶ X} {s} (h : T.Mem u s) : U ⟶ T.house where
  app x := T.unpack.symm (T.parcel h x)
  naturality φ x := by
    apply T.unpack.injective
    rw [unpack_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine Cell.ext (u.naturality φ x) (funext fun p => ?_)
    change s (p.map (ofPoint (U.map φ x))) = _
    rw [ofPoint_map]
    rfl

private lemma build_unpack {u : U ⟶ X} {s} (h : T.Mem u s) (x : U A) :
    T.unpack ((T.build h).app x) = T.parcel h x :=
  Equiv.apply_symm_apply _ _

theorem represent : Nonempty T.Display :=
  ⟨{ Y := T.house
     f := T.project
     taut := T.taut
     mem := T.taut_valid
     lift := by
       intro U u s h
       refine ⟨T.build h, hom_ext (fun _ x => congrArg Cell.x (T.build_unpack h x)), fun p => ?_⟩
       change (T.unpack ((T.build h).app (p.x.app (𝟙 _)))).label (Pt.origin _) = _
       rw [build_unpack]
       change s ⟨_,ofPoint (p.x.app (𝟙 _))⟩ = s p
       rw [ofPoint_app_id]
     ext := by
       intro U a b e h
       refine hom_ext (fun _ x => T.unpack.injective (Cell.ext ?_ (funext fun p => ?_)))
       · exact congrArg (fun v => v.app x) e
       · rw [← T.taut_ofPoint, ← T.taut_ofPoint, ← ofPoint_comp, ← ofPoint_comp]
         exact h (p.map (ofPoint x)) }⟩

end Tickets
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
