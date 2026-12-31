module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Graph
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Geometry

/-!
# Rules on graph ideals

Interface: the conclusions about chart ideals we need directly from
the operator theory before imposing calibration. They don't require
the horizon theorem. See `fc:topos:regular`, `fc:topos:principal`,
`fc:topos:product`, `fc:topos:triangle`, `fc:topos:end`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context CategoryTheory
open scoped NNReal

variable {G : Ground} {k : Type} [Field k] (g : Game G k)

/-- Compatibility across a chart ring map (identity, translation,
interchange). -/
structure GraphMap {p q} (f : g.Chart (two G.Z p) →ₐ[k] g.Chart (two G.Z q))
    (change : Pattern G.Z → Pattern G.Z) : Prop where
  comap (b) : (g.graphIdeal q (change b)).comap f = g.graphIdeal p b
  gate {F U} {d} : g.Gate F U d → g.Gate (change F) (change U) (f d)
  map (b) : (g.graphIdeal p b).map f = g.graphIdeal q (change b)

/-- Rules on graph ideals valid for the curve constructed in Paper 2. -/
class GraphRules : Prop where
  nontrivial (c) : Nontrivial (g.Chart c)
  empty : Function.Bijective (algebraMap k (g.Chart (free G.Z 0)))
  mem_iff {p b} {a : g.Chart (two G.Z p)} :
    a ∈ g.graphIdeal p b ↔ G.Soft g.depth b (g.op₂ a)
  zero (p) : g.graphIdeal p 0 = ⊤
  add (p) (a b) : g.graphIdeal p (a + b) = g.graphIdeal p a * g.graphIdeal p b
  envelope {p b} {a : g.Chart (two G.Z p)} :
    a ∈ g.graphIdeal p b → ∃ F, b.Envelope F ∧ a ∈ g.graphIdeal p F
  smul {p b} {a : g.Chart (two G.Z p)} {s : ℝ≥0} :
    a ∈ g.graphIdeal p (s • b) → ∃ t : ℝ≥0, s < t ∧ a ∈ g.graphIdeal p (t • b)
  row {p} (r) : g.GraphMap ((g.stage (two G.Z p)).rowMap r) id
  keep {p q} {u : two G.Z q ⟶ two G.Z p}
    (h : ∀ x y : G.Z, u.act ![x,y] = ![x,y]) (r : g.Plan u) :
    g.GraphMap (g.map r) id
  shift {p q} {u : two G.Z q ⟶ two G.Z p}
    (v w : G.Z) (h : ∀ x y : G.Z, u.act ![x,y] = ![v*x,w*y]) (r : g.Plan u) :
    g.GraphMap (g.map r) (fun b => b.shift v w)
  flip {p q} {u : two G.Z q ⟶ two G.Z p}
    (h : ∀ x y : G.Z, u.act ![x,y] = ![y,x]) (r : g.Plan u) :
    g.GraphMap (g.map r) Pattern.flip
  exists_gate (p) {F U : Pattern G.Z} :
    F.IsCutoff → F.Envelope U → ∃ d : g.Chart (two G.Z p), g.Gate F U d
  exists_chain (p b) : Nonempty (g.Chain p b)
  regular {p} {d : g.Chart (two G.Z p)} {F U} :
    g.Gate F U d → IsRegular d
  regular_map {p} {d : g.Chart (two G.Z p)} {F U}
    (hd : g.Gate F U d) {c} {u : c ⟶ two G.Z p}
    (h : (u.label 0).leg ≠ (u.label 1).leg ∨
      ∀ x : c.Pose, U (u.act x 0 / u.act x 1) = 0)
    (r : g.Plan u) :
    IsRegular (g.map r d)
  dvd {p} {d : g.Chart (two G.Z p)} {F U} :
    g.Gate F U d → ∀ a ∈ g.graphIdeal p U, d ∣ a
  triangle {a b c : Pattern G.Z} (h : a.Triangle b c)
    {s} {i j l : Label s}
    (r : g.Plan (pair i j)) (t : g.Plan (pair j l)) (u : g.Plan (pair i l)) :
    (g.graphIdeal ⊥ c).map (g.map u) ≤
      (g.graphIdeal ⊥ a).map (g.map r) + (g.graphIdeal ⊥ b).map (g.map t)
  regular_tube {c} {i j : Label c} (h : i ≠ j) (r : g.Plan (pair i j)) :
    ∃ d ∈ g.graphIdeal ⊥ (Pattern.single 1 0), IsRegular (g.map r d)
  scalar {c} (a : g.Chart c)
    (h : ∀ x, ∃ m : k, g.read x a = algebraMap k g.R m) :
    ∃ m : k, a = algebraMap k _ m

variable {g} [g.GraphRules] {p : Setoid (Fin 2)} {F U : Pattern G.Z}
variable {d : g.Chart (two G.Z p)}

theorem Gate.regular (hd : g.Gate F U d) : IsRegular d :=
  GraphRules.regular hd

theorem Gate.dvd (hd : g.Gate F U d) {a} (ha : a ∈ g.graphIdeal p U) : d ∣ a :=
  GraphRules.dvd hd _ ha

namespace Chain

variable {b : Pattern G.Z} (c : g.Chain p b)

theorem dvd (n : ℕ) : c.gen (n+1) ∣ c.gen n :=
  (c.gate _).dvd (g.mem_graphIdeal ((c.gate n).tests.soft ⟨(c.gate n).inner,c.step n⟩))

theorem regular (n : ℕ) : IsRegular (c.gen n) :=
  (c.gate n).regular

theorem mem_iff (a : g.Chart (two G.Z p)) :
    a ∈ g.graphIdeal p b ↔ ∃ n, c.gen n ∣ a := by
  constructor
  · intro ha
    obtain ⟨U,hU,h⟩ := GraphRules.envelope ha
    obtain ⟨n,hn⟩ := c.cofinal _ hU
    exact ⟨n,(c.gate n).dvd (g.graphIdeal_anti _ hn.le h)⟩
  · rintro ⟨n,t,rfl⟩
    exact Ideal.mul_mem_right _ _ (c.mem n)

end Chain
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
