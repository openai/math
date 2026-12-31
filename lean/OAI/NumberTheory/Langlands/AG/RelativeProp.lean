module

public import OAI.NumberTheory.Langlands.RelativeLocal
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Representability over perfect local targets -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y : Space k} {f : X ⟶ Y}

lemma TargetLocal.of_perfect (P : MorProp k) [BaseStable P] [TargetLocal P]
    [PerfectLocal p Y] (hz : RelZariski f)
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (j : Spec A ⟶ Y),
      P (pb.snd f j)) : P f := by
  refine mk_local hz fun A y => ?_
  apply ((PerfectLocal.zarEquiv (p := p)).surj y).mono
  rintro B φ ⟨z,e⟩
  apply BaseStable.pb_factor P (h (core p B) (ofPoint z)) (Spec.map (core.proj ..))
  erw [coreProj_app] at e
  erw [← ofPoint_map,e]

lemma Representable.perfection [Zariski Y] [PerfectLocal p (Y.perfection p)]
    (h : Representable f) : Representable (f.perfection p) := by
  have := h.relZariski.dom
  refine TargetLocal.of_perfect p Representable (AG.relZariski _) ?_
  intro A _ j
  have s := pb.isPullback f (j ≫ perfection.proj ..)
  have := h s
  exact BaseStable.factor Representable (s.perfection_slice p) (representable_spec _)
    (pb.isPullback ..) (𝟙 _) rfl

variable [TargetLocal (k := k) Affine]

lemma Affine.perfection [Zariski Y] [PerfectLocal p (Y.perfection p)]
    (h : Affine f) : Affine (f.perfection p) := by
  refine TargetLocal.of_perfect p Affine (h.representable.perfection p).relZariski ?_
  intro A _ j
  have s := pb.isPullback f (j ≫ perfection.proj ..)
  exact BaseStable.factor Affine (s.perfection_slice p)
    (((h s).perfection p).affine (.spec _) _) (pb.isPullback ..) (𝟙 _) rfl

lemma Space.perfection.affine_proj (X : Space k) [IsScheme X] :
    Affine (proj p X) := by
  refine TargetLocal.of_chart Affine (AG.relZariski _) ?_
  intro A x h
  change OpenImm (ofPoint x) at h
  exact BaseStable.factor Affine (h.cartesian p)
    (((IsAffine.spec _).perfection p).affine (.spec _) _) (pb.isPullback ..) (𝟙 _) rfl

end OAI.NumberTheory.Langlands.AG
