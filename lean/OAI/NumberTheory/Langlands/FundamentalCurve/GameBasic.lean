module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst
public import OAI.NumberTheory.Langlands.FundamentalCurve.Context
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Basic

/-!
# Stages for the curve

The `Game` signature for the operator stages in Paper 2 `fc:topos:records`.
The same ambient wires and model are used over each pose tuple. Thus labels
act purely by pose substitution. A record for a substitution is in addition
a row placement.

We include in the signature two operator notions: depth over a compact
place (to define graph ideal membership), and a denominator predicate
(to formulate graph gates and division). By depth we mean the order valid
at every evaluation above the point.

By choice we use a stage even for the empty context (with trivial background,
so its ring is canonically `k`). This still gives the required trivial object up
to canonical comparisons at the level of groupoids; see the record machinery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory Shadow

/-- Assign a pose to each leg of a context. -/
abbrev Context.Pose {Z : Type} (c : Context Z) : Type := Fin c.n → Z

/-- Stage data and operator predicates for the curve. -/
structure Game (G : Ground) (k : Type) [Field k] where
  Wire : Type
  pool : Pool Wire
  model : Model k pool
  stage (c : Context G.Z) : Stage (fun _ : c.Pose => model)
  bg_subst {c d : Context G.Z} (u : c ⟶ d)
      {s : Finset pool.I} {f : d.Pose → model.R} :
      f ∈ (stage d).bg s → f ∘ u.act ∈ (stage c).bg s
  depth : G.Pt → model.R → EReal
  Denom : Pattern G.Z → (G.Z → G.Z → model.R) → Prop

namespace Game

variable {G : Ground} {k : Type} [Field k] (g : Game G k)
variable {c d e : Context G.Z}

/-- Ambient operator ring. -/
abbrev R := g.model.R

/-- Chart ring in context `c`. -/
abbrev Chart (c : Context G.Z) := (g.stage c).Chart

/-- Read off the operator at a pose tuple. -/
abbrev read (p : c.Pose) : g.Chart c →ₐ[k] g.R := (g.stage c).read p

/-- The substitution attached to a leg substitution. -/
def subst (u : c ⟶ d) : (g.stage c).Subst (g.stage d) where
  index := u.act
  ident _ := .refl _
  bg := g.bg_subst u

theorem subst_id (c : Context G.Z) :
    g.subst (𝟙 c) = .refl (g.stage c) := by
  unfold subst Stage.Subst.refl
  erw [Stage.Subst.mk.injEq]
  refine ⟨?_, HEq.rfl⟩
  exact funext Context.id_act

theorem subst_comp (u : c ⟶ d) (v : d ⟶ e) :
    g.subst (u ≫ v) = (g.subst u).trans (g.subst v) := by
  unfold subst Stage.Subst.trans
  erw [Stage.Subst.mk.injEq]
  refine ⟨?_, HEq.rfl⟩
  exact funext (Context.comp_act u v)

/-- Row placement for a substitution. -/
abbrev Plan (u : c ⟶ d) := (g.subst u).Record

/-- Chart map, given the record. -/
abbrev map {u : c ⟶ d} (r : g.Plan u) : g.Chart d →ₐ[k] g.Chart c :=
  (g.subst u).map r

theorem read_map {u : c ⟶ d} (r : g.Plan u) (p : c.Pose) (a : g.Chart d) :
    g.read p (g.map r a) =
      g.model.move ((g.subst u).wireMove r) (g.read (u.act p) a) := rfl

end Game
end OAI.NumberTheory.Langlands.FundamentalCurve
