module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Chord
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Cove

/-! A gate ride through the thin source gives capture. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

def Receives (x : Plan s) : Prop :=
  ∀ (f : x.Y → K), (∃ b, ∀ᶠ i in x.y.f, x.home.rank (f i) ≤ b) →
    (∃ b, ∀ᶠ i in x.y.f, s.D.W.rank (s.root (f i)) ≤ b) ∧
    (∃ b, ∀ᶠ i in x.y.f, x.east.rank (f i) ≤ b)

namespace Rod
variable {x : Plan s} (z : Chart x) (h : x.Helm)

abbrev sea := { z with p.c := .direct }
abbrev mastFlag (a : Aglet x.Y) : x.Flag := ⟨skiff a⟩
abbrev aft (a : Aglet x.Y) : Aglet x.tide.Slow :=
  ⟨fun i => a.w i.1, a.width⟩

variable {a : Aglet x.Y}

abbrev foreLive (l : (sea z).Live (mastFlag a)) :
    Live x.y x.base z.p.F z.m a := l.base

abbrev aftLive (l : (sea z).Live (mastFlag a)) :
    Live x.tide.slow x.slow z.p.F z.m.slow (aft a) := l.slow

abbrev WindRule := Fly h.thin ((sea z).thin h)

private theorem cargo (r : Receives x)
    (v : core x.y x.base z.p.F z.m) :
    ∃ (a : Aglet x.Y) (A : x.Cargo), v.val = a.bed A.X := by
  have b := v.property.bound
  obtain ⟨c, d⟩ := r v.val.aux b
  exact ⟨⟨_, _⟩, ⟨_, b, c, d⟩, rfl⟩

theorem captured (r : Receives x)
    (l : (sea z).Live (mastFlag a))
    {X Y Z W}
    (t : Strum (seed (foreLive z l) X) Z)
    (u : Strum (seed (aftLive z l) Y) W)
    (c : Chord (WindRule z h) t u) :
    Captured h l (B := Y) u := by
  obtain ⟨_, _, _, p, q, i, f, b, d, e⟩ := c
  cases f with
  | via G v =>
    obtain ⟨a', A, same⟩ := cargo z r v
    obtain ⟨_, v⟩ := v
    cases same
    have eq : a' = a := b.moon_eq
    subst a'
    refine ⟨G, A, Z, p.hom ≫ t, q, i, ?_, ?_⟩
    · exact Braid.manifest (h := aftLive z l) (X := A.slow) d
    · let g : (sea z).Gust h := G
      change ((g.chi (l.cleat A)).inv ≫ ((sea z).thin h).h.map _) ≫ _ = _
      erw [Category.assoc, e]
      exact Iso.inv_hom_id_assoc _ _
end Rod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
