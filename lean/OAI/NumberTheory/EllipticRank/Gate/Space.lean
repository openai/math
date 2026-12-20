module
public import OAI.NumberTheory.EllipticRank.Gate.Theater
public import OAI.NumberTheory.EllipticRank.ANG.Studio

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory
open ANG Housing

namespace Theater
variable (t : Theater)

abbrev spaceAt {D Z : ℝ} (h : 0 < D) (k : 0 < Z) : Studio (Axis t.d) where
  K := t.K
  S := t.scene
  C := t.C
  kit := t.kit
  a := t.frame
  D := D
  D_pos := h
  Z := Z
  Z_pos := k

variable (r : Shard)

abbrev space := t.spaceAt t.n_pos (t.Z_pos r)
abbrev Ω := (t.space r).Ω
/-- LEX pressure lab at stage normalization. -/
abbrev lab := (t.space r).lex

theorem DZ : (t.space r).D / (t.space r).Z = (t.E r)⁻¹ := by
  change (t.n : ℝ) / (t.E r * t.n) = _
  field_simp [t.n_pos.ne']
