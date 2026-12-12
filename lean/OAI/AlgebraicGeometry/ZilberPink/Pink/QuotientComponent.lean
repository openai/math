module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.QuotientMap

/-!
# Components presented by seat projections, a notion stable under products
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix AG Set Analytic Topology

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Component presented as a quotient at level, with morphism from
the corresponding standard component. (No need to know it's an iso.) -/
structure QuotientComponent (s : System) (Y : Type) [Var Y] where
  m : PointedDomain
  K : m.Level
  π : m.dom → Y
  quo : IsOpenQuotientMap π
  fiber (x y) : π x = π y ↔ ∃ g ∈ m.Gamma K, m.act g x = y
  factor : ∃ u : m.Base s K → Y, Morph u ∧ ∀ x, u (m.proj s K x) = π x

@[implicit_reducible]
def PointedDomain.chunk (m : PointedDomain) (s : System) (K : m.Level) : QuotientComponent s (m.Base s K) :=
  ⟨m,K,m.proj s K,m.proj_quotient s K,m.proj_fiber s K,
    id,Morph.id,fun _ => rfl⟩

namespace QuotientComponent
variable {s : System} {Y Z : Type} [Var Y] [Var Z]

/-- Morphism f with seat lift. -/
structure Arrow (p : QuotientComponent s Y) (q : QuotientComponent s Z) (f : Y → Z) where
  hom : p.m.Hom q.m
  morph : Morph f
  sq (x) : q.π (hom.onDom x) = f (p.π x)

variable (p : QuotientComponent s Y)

lemma hol (x) : HolAt p.π x := by
  obtain ⟨u,h,e⟩ := p.factor
  exact ((h.holAt _).comp (p.m.proj_hol ..)).congr (.of_forall e)

lemma surj : Function.Surjective p.π := p.quo.surjective

lemma factor_level {n : PointedDomain} (f : n.Hom p.m) (L : n.Level)
    (l : ∀ k ∈ L.val, f.φ.af k ∈ p.K.val) :
    ∃ u : n.Base s L → Y, Morph u ∧ ∀ x, u (n.proj s L x) = p.π (f.onDom x) := by
  obtain ⟨u,h,e⟩ := p.factor
  obtain ⟨v,k,r⟩ := (f.level _ _ l).2 s
  exact ⟨u ∘ v,h.comp k,fun x => (congrArg u (r x)).trans (e _)⟩

lemma factor_some {n : PointedDomain} (f : n.Hom p.m) :
    ∃ (L : n.Level) (u : n.Base s L → Y),
      Morph u ∧ ∀ x, u (n.proj s L x) = p.π (f.onDom x) := by
  obtain ⟨K⟩ : Nonempty n.Level := inferInstance
  exact ⟨K.cut f.φ p.K, p.factor_level f _ (fun _ h => h.2)⟩
