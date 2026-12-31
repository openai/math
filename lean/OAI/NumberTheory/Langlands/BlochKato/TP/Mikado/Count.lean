module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Drum

/-!
# Incidence kernel with forgotten observations

Given a Hilt and submodules of vertex/edge wide sections taken to be
unobservable, impose incidence in edge sections modulo unobservables,
on vertices also modulo unobservables. The kernel maps to the output
(target) by forgetting. Think of TP `fin:eliminate` kernel K
and map from K to the target quotients Y_i;
don't confuse the manuscript's K with our `Hilt.K`, which models
their H.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

variable {R : Type} [Ring R]

structure Shade (J : Hilt R) where
  vertex : Submodule R J.A
  edge : Submodule R J.B
  send : vertex ≤ edge.comap J.d
  forget : vertex ≤ LinearMap.ker J.o
  ample : LinearMap.range J.f ≤ edge

namespace Shade

variable {J : Hilt R} (s : Shade J)

def incident : J.A ⧸ s.vertex →ₗ[R] J.B ⧸ s.edge :=
  s.vertex.mapQ s.edge J.d s.send

def kernel := LinearMap.ker s.incident

def project : s.kernel →ₗ[R] J.T :=
  (s.vertex.liftQ J.o s.forget) ∘ₗ s.kernel.subtype

lemma mem_kernel (a) : s.vertex.mkQ a ∈ s.kernel ↔ J.d a ∈ s.edge := by
  change s.edge.mkQ (J.d a) = 0 ↔ _
  simp

lemma cover : J.K ≤ LinearMap.range s.project := by
  rintro _ ⟨a,ha,rfl⟩
  have h : s.vertex.mkQ a ∈ s.kernel := (s.mem_kernel a).mpr (s.ample ha)
  exact ⟨⟨_,h⟩,rfl⟩

/-- f presents the forgetful projection from the incidence kernel. -/
def Presents {X : Ob R} (f : X →ₗ[R] J.T) (matchesUp : X → J.A → Prop) : Prop :=
  ∃ e : X ≃ₗ[R] s.kernel, f = s.project ∘ₗ e.toLinearMap ∧
    (∀ x, ∃ a, matchesUp x a) ∧
    ∀ x a, matchesUp x a → (e x).val = s.vertex.mkQ a

lemma Presents.cover {s : Shade J} {X : Ob R} {f : X →ₗ[R] J.T} {m}
    (d : s.Presents f m) : J.K ≤ LinearMap.range f := by
  obtain ⟨e,rfl,-⟩ := d
  intro y hy
  obtain ⟨x,rfl⟩ := s.cover hy
  obtain ⟨x,rfl⟩ := e.surjective x
  exact ⟨x,rfl⟩

end Shade

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

/-!
## Local incidence kernel for the mill

Here `Shade.vertex`, `Shade.edge` are required local and in the respective
ranges:
* vertex: between split VM and `ker J.o` (= split after restore)
* edge: between `range J.f` = leg span and splitting in Y.

`Counts`: actual counting map presented as the natural one from that kernel,
with isomorphism characterized by a section criterion.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open FIN Tower

variable {P : Point} {V E : Type} [Finite V] [Finite E] {x y : E → V}
  {M : Mill P.R x y} {p : ℕ} {h : M.Ready p}

def Shade.Product {R : Type} [Ring R] {V : Type} [Finite V]
    (A : V → Tower R) (s : Submodule R ((pi A).L p)) : Prop :=
  ∃ w : ∀ i, Submodule R ((A i).L p), ∀ a,
    a ∈ s ↔ ∀ i, piL A p a i ∈ w i

def splits {R : Type} [Ring R] (X : Stop R)
    (z : (X.W.cycles 0).L p) : Prop :=
  ∃ a b, (X.hw.cycles 0).L p a + (X.sw.cycles 0).L p b = z

structure Shade.Local (s : Shade h.hilT) : Prop where
  vertex : Shade.Product M.A s.vertex
  edge : Shade.Product M.B s.edge
  split (a) : (∀ i, splits (M.v i) (piL M.A p a i)) → a ∈ s.vertex
  splits (b) : b ∈ s.edge → ∀ i, splits (M.w i) (piL M.B p b i)

variable (h) {X : Ob P.R}

def Counts (f : X →ₗ[P.R] h.hilT.T) (m : X → h.hilT.A → Prop) : Prop :=
  ∃ s : Shade h.hilT, s.Local ∧ s.Presents f m

lemma Counts.cover {h : M.Ready p} {f : X →ₗ[P.R] h.hilT.T} {m}
    (c : Counts h f m) : h.hilT.K ≤ LinearMap.range f := by
  obtain ⟨s,-,hs⟩ := c
  exact hs.cover

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
