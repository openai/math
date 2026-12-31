module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Beam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Locus
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrataDesc

/-!
# Generic finiteness criterion
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open NumberTheory.Langlands

set_option autoImplicit false

open _root_.CategoryTheory AG Space

variable {S : Site} {X Y : Spc} {F G H : Sh S X} {P : Prop}

def ClearNear (F : Sh S X) (x : X.Pt) (P : Prop) : Prop :=
  ∃ (U : Spc) (u : U ⟶ X), OpenImm u ∧ x ∈ Set.range (ptMap u) ∧ (F.pull u).Clear P

lemma Clear.near (h : F.Clear P) (x : X.Pt) : F.ClearNear x P :=
  ⟨_,𝟙 _, OpenImm.of_isIso _, ⟨x, by simp⟩, h⟩

lemma Clear.test [S.Geo]
    (h : ∀ (A : CommAlgCat.{0} ℤ) [IsDomain A] [IsNoetherianRing A] (v : Spec A ⟶ X),
      (F.pull v).ClearNear (origin A) P) : F.Clear P := by
  have s : Stratified (fun _ u => (F.pull u).FinLisse ∧ (P → (F.pull u).Blank)) := by
    intro A _ _ v
    obtain ⟨_,u,hu,m,c⟩ := h A v
    obtain ⟨_,_,_,t,ht,k⟩ := shrink_test (hu.isOpen.mem_nhds m)
    obtain ⟨w,rfl⟩ := hu.exists_lift t k
    obtain ⟨_,i,j,r,hr,l⟩ := c.constructible w
    exact ⟨_,i,j,_,hr.comp ht,fun _ b => ⟨l b, (c.pull (b ≫ r ≫ w)).vanish⟩⟩
  exact ⟨s.mono (fun _ _ => And.left),fun z p => (s.probe p).2 z ⟨p.probe,𝟙 _⟩⟩

lemma Clear.of_finite [S.Spatial] {f : Y ⟶ X} (hf : FiniteMap f) (s : Function.Surjective (ptMap f))
    (h : (F.pull f).Clear P) : F.Clear P := by
  refine ⟨.of_finite hf s h.constructible, fun z p => ?_⟩
  obtain ⟨q,rfl⟩ := S.lift_integral hf.integralMap p (s _)
  exact h.vanish z q

def BeamNear (F : Sh S X) (f : X ⟶ Y) (y : Y.Pt) (d : ℕ) : Prop :=
  ∀ i, (F.image f i).ClearNear y (d < i)

variable {f : X ⟶ Y} {y : Y.Pt} {d : ℕ}

lemma Beam.near (h : F.Beam f d) (y : Y.Pt) : F.BeamNear f y d :=
  fun i => (h i).near y

variable [S.Generic] {x : X.Pt}

lemma ClearNear.sub (h : G.ClearNear x P) (a : F.Hom G) (e : a.Injective) :
    F.ClearNear x P := by
  obtain ⟨_,u,hu,m,c⟩ := h
  exact ⟨_,_,hu,m,c.sub (a.pull u) (fun _ => e _)⟩

lemma Exact.clearNear {a : F.Hom G} {b : G.Hom H} (e : Exact a b)
    (l : F.ClearNear x P) (r : H.ClearNear x P) : G.ClearNear x P := by
  obtain ⟨_,u,hu,⟨p,rfl⟩,l⟩ := l
  obtain ⟨_,v,hv,⟨q,d⟩,r⟩ := r
  obtain ⟨z,hz,_⟩ := (pb.isPullback u v).exists_pt _ _ d.symm
  have e' : Exact (a.pull (pb.fst u v ≫ u)) (b.pull (pb.fst u v ≫ u)) := fun _ => e _
  refine ⟨_,_, (hv.pb_fst u).comp hu, ⟨z,by rw [ptMap_comp,hz]⟩, e'.clear (l.pull (pb.fst u v)) ?_⟩
  rw [pb.condition]
  exact r.pull (pb.snd u v)

lemma SES.beamNear {a : F.Hom G} {b : G.Hom H} (s : SES a b)
    (l : F.BeamNear f y d) (r : H.BeamNear f y d) : G.BeamNear f y d :=
  fun i => (s.image_exact_middle f i).clearNear (l i) (r i)

lemma BeamNear.retract (h : G.BeamNear f y d)
    (a : F.Hom G) (b : G.Hom F) (e : b.comp a = F.id) : F.BeamNear f y d := by
  refine fun i => (h i).sub (a.image f i) (fun p => ?_)
  suffices Function.LeftInverse ((b.image f i).pt p) ((a.image f i).pt p) from this.injective
  intro t
  change ((b.image f i).comp _).pt p t = t
  rw [← Hom.comp_image,e,id_image]
  rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
