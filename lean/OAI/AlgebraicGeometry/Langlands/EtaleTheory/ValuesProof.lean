module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Values
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tickets.Display.TicketTrace

/-!
# Construction of values

Evaluate regular functions on finite étale covers.
For traces, descend the sum function from a splitting cover.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory Site NumberTheory.Langlands.AG Space

variable {R : Type} [CommRing R] {h : etale.PathBase (spec R)} {p : etale.Pt (spec R)}
variable {I : Type 1}

namespace Carousel.Cover

section

variable [Finite I] {C : Carousel p I}
variable (D : C.Cover h)

private def point {q} (γ : Journey p q) (i : I) :=
  (D.mark q (C.ride h γ i)).app (𝟙 _)

private def values : (QC.unit D.Y).Sec →+* (∀ q, Journey p q → I → q.geo) where
  toFun b _ γ i := b.eval (D.point γ i)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private lemma along {q r} (γ : Journey p q) (s : Pt.Step q r)
    (b : (QC.unit D.Y).Sec) (i) :
    s.geoMap (D.values b q γ i) = D.values b r (γ.trans s.journey) i := by
  refine b.naturality_unit (s.σ.app (𝟙 _)) ?_
  rw [point,point,ride_trans,Equiv.Perm.mul_apply, ← step_mark]
  exact ((D.mark q _).naturality _ (𝟙 _)).symm

private def coord {B} (g : D.Y ⟶ Spec B) (x : B) : (QC.unit D.Y).Sec where
  eval y := (show B ⟶ _ from g.app y) x
  naturality {_ V y z} φ t := by
    subst z
    rw [g.naturality]
    rfl

private lemma coord_base (x : R) (q) (γ : Journey p q) (i) :
    D.values (D.coord D.f x) q γ i = q.baseValue x := by
  exact congrArg (fun g => (g.app (𝟙 _)).hom x) (D.mark_f q _)

private lemma separates {q} (γ : Journey p q) {i j} (n : i ≠ j) :
    ∃ f ∈ D.values.range, f q γ i ≠ f q γ j := by
  by_contra! k
  obtain ⟨B,⟨e⟩⟩ := D.finite.affine.isAffine (.spec _)
  have pt : D.point γ i = D.point γ j :=
    app_injective e.inv (ConcreteCategory.hom_ext (C := CommAlgCat ℤ) _ _
      (fun x => k _ ⟨D.coord e.inv x,rfl⟩))
  have m := congrArg ofPoint pt
  rw [point,point,ofPoint_app_id,ofPoint_app_id] at m
  apply n
  apply (C.ride h γ).injective
  exact (D.taut_mark q _).symm.trans
    ((congrArg (fun y => D.taut ⟨_,y⟩) m).trans (D.taut_mark q _))

private lemma preimage
    {J : Type 1} [Finite J] {C' : Carousel p J} (D' : C'.Cover h) (j : I → J)
    (comm : ∀ a i, j (C.act a i) = C'.act a (j i)) {f} (hf : f ∈ D'.values.range) :
    (fun q γ i => f q γ (j i)) ∈ D.values.range := by
  obtain ⟨b,rfl⟩ := hf
  obtain ⟨g,_,_,k⟩ := D.exists_map D' j comm
  refine ⟨QC.Sec.pullAlgHom g b, ?_⟩
  funext q γ i
  have eq : D.mark q (C.ride h γ i) ≫ g = D'.mark q (C'.ride h γ (j i)) :=
    (k q _).trans (congrArg _ (comm _ i))
  exact congrArg (fun y => b.eval (y.app (𝟙 _))) eq

private lemma lineup {q} (γ : Journey p q) :
    D.toDisplay.Lineup q.x (fun i => D.mark q (C.ride h γ i)) where
  proj _ := D.mark_f _ _
  bij r := by
    let a := Pt.Step.into q r
    have e (i : I) :
        D.taut (r.map (D.mark q (C.ride h γ i))) =
          C.ride h a.journey (C.ride h γ i) := by
      change D.taut ⟨_, a.σ ≫ _⟩ = _
      rw [step_mark, taut_mark]
    rw [funext e]
    exact (C.ride h a.journey).bijective.comp (C.ride h γ).bijective

end

private lemma values_trace [Concrete] [Fintype I] {C : Carousel p I}
    (D : C.Cover h) {f} (hf : f ∈ D.values.range) :
    ∃ r : R, ∀ q γ, ∑ i, f q γ i = q.baseValue r := by
  obtain ⟨b,rfl⟩ := hf
  obtain ⟨r,k⟩ := Tickets.Display.trace (D := D.toDisplay) b (𝟙 (spec R))
  refine ⟨r,fun q γ => Eq.symm (k (q.x.app (𝟙 _)) _ ?_)⟩
  rw [show Spec.map (q.x.app (𝟙 _)) = q.x from ofPoint_app_id _]
  exact D.lineup γ

end Carousel.Cover

theorem valuesAPI [Concrete] [CarouselTheory] : ValuesAPI where
  exists_sys h p := by
    let d {J} [Finite J] (C : Carousel p J) := (CarouselTheory.cover h C).some
    refine ⟨{
      vals C := (d C).values.range
      base C x := ⟨_, funext fun q => funext fun γ => funext ((d C).coord_base x q γ)⟩
      inv C := ?_
      step C := ?_
      separates C := (d C).separates
      pre C C' := (d C).preimage (d C')
      trace C := (d C).values_trace
    }⟩
    · rintro _ ⟨b,rfl⟩ q γ a i
      have e : C.ride h (a.trans γ) i = C.ride h γ (C.act a i) := by simp
      exact congrArg (fun j => b.eval (((d C).mark q j).app (𝟙 _))) e
    · rintro _ ⟨b,rfl⟩ q r γ s i
      exact ((d C).along γ s b i).symm

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
