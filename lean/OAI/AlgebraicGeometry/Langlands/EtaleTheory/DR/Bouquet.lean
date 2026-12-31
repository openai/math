module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Grows
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolve.Transplant

/-! Blowup of a smooth center is locally standard. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Bouquet

open CategoryTheory NumberTheory.Langlands.AG Space QC Scene

variable {K : Type} [Field K] {X Y Z : Over (spec K)}
variable {M : QC Y.left} (c : M ⟶ QC.unit Y.left) (i : X ⟶ Y) {d : ℕ}

def scene : Scene Y :=
  let π : Over.mk (Rose.π c ≫ Y.hom) ⟶ Y := Over.homMk _ rfl
  let u := MVI.pull π i
  let v := u.choose_spec.choose_spec
  ⟨X,_,u.choose,i,π,u.choose_spec.choose,v.choose,v.choose_spec⟩

abbrev stamp : QIdeal.Stamp (scene c i).B.left := Rose.stamp c

variable {c i} (h : (imageIdeal c).Defines i.left)
include h

lemma properCenter : ProperCenter (scene c i) (stamp c i) (imageIdeal c) :=
  ⟨h,Rose.ideal_stamp c⟩

lemma off (f : Z ⟶ Y) (k : (imageIdeal c).pull f.left = ⊤)
    (s : Smooth Z.hom) :
    Grows (scene c i) (stamp c i) d f := by
  obtain ⟨_,pb⟩ := Resolve.rose_off k
  apply grows_total f (properCenter h) pb.flip (fun p => IsIso p) (by infer_instance)
  rw [k]
  exact fun b => badge_off b s

variable [Entree] [CartierAPI] [Grass.API]

lemma chart {A : CommAlgCat.{0} ℤ} {v : Spec A ⟶ spec K}
    (f : Over.mk v ⟶ Y) (j : Over.mk v ⟶ Over.mk (Model.base K d))
    (a : Smooth j.left)
    (k : (imageIdeal c).pull f.left = (Model.center K d).pull j.left)
    (inj : Function.Injective (c.app (f.left.app (𝟙 A)))) :
    Grows (scene c i) (stamp c i) d f := by
  let b := (QC.pull j.left).map (Model.c K d)
  obtain ⟨p,hp,w⟩ := Resolve.sprout b ((QC.pull f.left).map c) k.symm inj
  obtain ⟨t,pb,_⟩ := Resolve.transplant (Model.c K d) j.left
  have r : (Rose.stamp b).Regular := by
    have sp := (Model.spark K d).pull (a.base pb.flip)
    have e : ((Model.stamp K d).ideal).pull t = (Rose.stamp b).ideal := by
      erw [Rose.ideal_stamp, Rose.ideal_stamp, ← QIdeal.pull_comp,pb.w]
      rfl
    rw [e] at sp
    exact sp.regular
  obtain ⟨y,l⟩ := Resolve.rose_sq p hp w r
  apply grows_total f (properCenter h) l.flip
    (fun u => ∃ x, IsPullback u x j.left (Model.scene K d).π.left) ⟨t,pb.flip⟩
  rw [k]
  rintro T s h' ⟨x,e⟩
  exact badge_of_pb h' a e

def Tight (c : M ⟶ QC.unit Y.left) : Prop :=
  ∀ ⦃A⦄ (z : Y.left A), IsChart z → Function.Injective (c.app z)

lemma bouquet (y : Smooth Y.hom)
    (center : IsCenter d Y (imageIdeal c)) (inj : Tight c)
    (r : Representable (Rose.π c)) :
    Bond (scene c i) d (stamp c i) := by
  apply bond' (r.comp y.representable)
  have := y.representable.scheme
  intro z
  by_cases hz : z ∈ (imageIdeal c).good
  · obtain ⟨A,x,a,w,k⟩ := IsScheme.exists_chart_subset ((imageIdeal c).isOpen_good) hz
    rw [← range_ptMap_ofPoint] at w k
    let f : Over.mk (ofPoint x ≫ Y.hom) ⟶ Y := Over.homMk _ rfl
    exact ⟨_,f,a,w,off h f ((QIdeal.pull_eq_top _).mpr k)
      ((OpenImm.etale a).smooth.comp y)⟩
  · obtain ⟨U,g,t,o,⟨p,rfl⟩,e,sm⟩ := center.chart z (not_not.mp hz)
    have := o.scheme
    obtain ⟨A,x,a,k⟩ := IsScheme.exists_chart p
    rw [← range_ptMap_ofPoint] at k
    obtain ⟨q,rfl⟩ := k
    let f : Over.mk ((ofPoint x ≫ g) ≫ Y.hom) ⟶ Y := Over.homMk _ rfl
    let l : U ⟶ Model.Y K d := AffSpace.lift (g ≫ Y.hom) t
    let j : Over.mk ((ofPoint x ≫ g) ≫ Y.hom) ⟶ Over.mk (Model.base K d) :=
      Over.homMk (ofPoint x ≫ l) rfl
    have b := OpenImm.comp a o
    refine ⟨_,f,b,⟨q,ptMap_comp ..⟩,chart h f j ((OpenImm.etale a).smooth.comp sm) ?_
      (inj _ ?_)⟩
    · exact congrArg (fun I => I.pull (ofPoint x)) e
    · change OpenImm (ofPoint ((ofPoint x ≫ g).app (𝟙 A)))
      rwa [ofPoint_app_id]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Bouquet
