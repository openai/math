module

public meta import Lean.Meta.Tactic.Simp

public meta section

/-- Simp set for unfolding Bundle projections `obj`, `fiber`, `link`.
Typical usage: `simp [acproj]` or `dsimp only [acproj]`.
Rules should be definitional (rfl).
These rewrite types and can help match simp lemmas at the Stage level,
at the cost of possibly breaking matching of bundle lemmas. -/
register_simp_attr acproj
