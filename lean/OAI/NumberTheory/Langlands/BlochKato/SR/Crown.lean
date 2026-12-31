module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Grove.Orient
public import OAI.NumberTheory.Langlands.UltraRealization.Recovery

/-!
# Crown of a sequence of Groves

Interface for spaces after the anchor limit, restricted to the closed core.
They come equipped with realizing sequences for metrics.
We will want domain sequences: e.g., the domain assays manufacture points with
uniformly bounded costs at each anchor, and we want a core limit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {I : Type}

structure Crown (U : UFrame I) (G : I → Grove E) where
  g : Grove E
  rep (a : Rack E) : g.X a → ∀ i, (G i).X a
  tends (a : Rack E) (x y) : Tendsto (fun i => dist (rep a x i) (rep a y i)) U.f (𝓝 (dist x y))

variable {U : UFrame I} {G : I → Grove E}

namespace Crown

def view (Z : Crown U G) (a : Rack E) :
    UltraRealization U (Z.g.X a) (fun i => (G i).X a) where
  scale _ := 1
  rep := Z.rep a
  pos _ := one_pos
  tendsto_dist x y := (Z.tends a x y).congr (fun _ => (one_mul _).symm)

abbrev Sees (Z : Crown U G) {a : Rack E} := (Z.view a).Realizes

structure Seed (Z : Crown U G) : Prop where
  dense (a) : Dense (Z.g.d a).dom
  n_eq : ∀ᶠ i in U.f, (G i).n = Z.g.n
  recover (a : Rack E) : (Z.view a).RecoversPair (Z.g.d a) (fun i => (G i).d a) 0 0
  origin (a : Rack E) : Z.Sees (fun i => (G i).o a) (Z.g.o a)
  full (a : Rack E) (u : ∀ i, (G i).X a) (K : ℝ) :
    (∀ᶠ i in U.f, u i ∈ ((G i).d a).dom ∧ dist (u i) ((G i).o a) ≤ K ∧
      ∀ s, -K ≤ side ((G i).d a) s (u i)) → ∃ x, Z.Sees u x

structure Valid (Z : Crown U G) (C : ℝ) : Prop extends Z.Seed where
  ready : Z.g.Ready
  capped : Z.g.Capped C
  ins {a b c : Rack E} (j : Join a b c) (P) {x u} : Z.Sees u x →
    Z.Sees (fun i => (G i).ins j (u i) P) (Z.g.ins j x P)
  drop {a b c : Rack E} (j : Join a b c) {x u} : Z.Sees u x →
    Z.Sees (fun i => (G i).drop j (u i)) (Z.g.drop j x)

def Warm (Z : Crown U G) (F : ∀ i, (G i).Heat) (f : Z.g.Heat) : Prop :=
  ∀ (a : Rack E) {t u x}, 0 ≤ t → Z.Sees u x →
    Z.Sees (fun i => (F i).warm a (u i) t) (f.warm a x t)

abbrev orient (Z : Crown U G) (o : Bool) : Crown U (fun i => (G i).orient o) where
  g := Z.g.orient o
  rep := Z.rep
  tends := Z.tends

end Crown

/-- The two main outputs about taking the limit. -/
structure CrownTheory : Prop where
  grows {κ I : Type} {E : κ → Type} (U : UFrame I) [U.CI] (G : I → Grove E) (n C : ℝ) :
    (∀ᶠ i in U.f, (G i).Law ∧ (G i).Capped C ∧ (G i).n = n) →
    ∃ Z : Crown U G, Z.Valid C
  warms {κ I : Type} {E : κ → Type} {U : UFrame I} [U.CI] {G : I → Grove E}
      {Z : Crown U G} {C} :
    Z.Valid C → ∀ (R : ℝ) (F : ∀ i, (G i).Heat), (∀ᶠ i in U.f, (F i).Law R) →
      ∃ f, Z.Warm F f ∧ f.Law R

end OAI.NumberTheory.Langlands.BlochKato.SR
