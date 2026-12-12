module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.FiberCovers
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentClosure

/-!
# Special images and fibers measured by chart dimensions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG Analytic Module

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open scoped RealApproximation Matrix.Norms.Operator Satin Plot

namespace QuotientComponent
open PointedDomain
variable {s : System} {Y Z : Type} [Var Y] [Var Z]
    {p : QuotientComponent s Y} {q : QuotientComponent s Z} {n : PointedDomain}

lemma countable_fiber (p : QuotientComponent s Y) (y : Y) : (p.π ⁻¹' {y}).Countable := by
  obtain ⟨x,rfl⟩ := p.surj y
  exact ((p.m.Gamma_countable p.K).image (fun g => p.m.act g x)).mono
    (fun z h => (p.fiber x z).mp (Eq.symm h))

variable {i : n.Hom p.m}

lemma countable_emb (h : i.Emb) (y : Y) :
    ((p.π ∘ i.onDom) ⁻¹' {y}).Countable :=
  (p.countable_fiber y).preimage_of_injOn (fun _ _ _ _ e =>
    Subtype.ext (h.2 (congrArg Subtype.val e)))

lemma dim_camp (h : i.Emb) (x : n.dom) :
    dimZ (p.camp i) = finrank ℂ (black x) := by
  obtain ⟨v⟩ := face_exists x
  let L : Submodule ℂ (black x) := ⊤
  have d : Dress L (univ : Set n.dom) :=
    dress v L (fun _ _ _ => .of_forall fun _ => iff_of_true trivial trivial)
  have := n.second
  trans finrank ℂ L
  · exact Dress.dim (normE := (inferInstance : (NormedAddCommGroup L)))
      (fun _ : Unit => d) (p.special i).zc.zk
      (p.special i).zi.nonempty (fun x => (p.hol _).comp (i.hol x))
      (countable_emb h) (by rw [iUnion_const,image_univ])
  · exact finrank_top ..

lemma Arrow.dim_camp_fiber {f : Y → Z} (r : Arrow p q f) (h : i.Emb)
    {U} (o : ZO U) {y} (hy : y ∈ f '' (p.camp i ∩ U)) (x : n.dom) :
    dimZ (p.camp i ∩ U ∩ f ⁻¹' {y}) =
      finrank ℂ (LinearMap.ker ((r.hom.comp i).ray x)) := by
  have := (q.countable_fiber y).to_subtype
  have := n.second
  have v : IsOpen ((p.π ∘ i.onDom) ⁻¹' U) :=
    o.isOpen.preimage (p.quo.continuous.comp i.cont)
  refine Dress.dim (normE := (inferInstance :
    (NormedAddCommGroup (LinearMap.ker ((r.hom.comp i).ray x)))))
    (fun a : q.π ⁻¹' {y} => (r.hom.comp i).dress x v a.val)
    (((p.special i).zc.zk.inter o.zk).inter (zc_singleton.preimage r.morph).zk)
    ?_ (fun z => (p.hol _).comp (i.hol z)) (countable_emb h) ?_
  · obtain ⟨_,a,b⟩ := hy
    exact ⟨_,a,b⟩
  · refine subset_antisymm ?_ (iUnion_subset ?_)
    · rintro _ ⟨⟨⟨z,rfl⟩,u⟩,e⟩
      exact mem_iUnion.mpr ⟨⟨_,(r.sq _).trans e⟩,z,⟨u,rfl⟩,rfl⟩
    · rintro ⟨a,ha⟩ _ ⟨z,⟨u,e⟩,rfl⟩
      change (r.hom.comp i).onDom z = a at e
      subst a
      exact ⟨⟨⟨z,rfl⟩,u⟩,(r.sq _).symm.trans ha⟩
