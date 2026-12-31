module

public import OAI.NumberTheory.Langlands.AG.GrassTower
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Grass

/-! # Grassmannian towers in oriented theories -/

public section

namespace OAI.NumberTheory.Langlands.AG.GrassTower

open CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [GrassChowAPI k] {X Y : Space k} {f : X ⟶ Y} {n : ℕ}

lemma proper [BMLaws (Space k)] (hf : GrassTower f n) : BProper f := by
  induction hf with
  | iso _ _ => exact .iso _
  | grass h _ => exact grass_proper h.isBundle _
  | comp _ _ h h' => exact h.comp h'

lemma smooth [FlatBasic k] (hf : GrassTower f n) : BSmooth f n := by
  induction hf with
  | iso _ _ => exact .iso _
  | grass h _ => exact grass_smooth h _
  | comp _ _ h h' => exact h.comp h'

lemma flat [FlatBasic k] (hf : GrassTower f n) : BFlat f n := hf.smooth.flat

lemma strong [FlatAPI k] (hf : GrassTower f n) : (flatOp f).Strong (-n) := hf.smooth.strong

end OAI.NumberTheory.Langlands.AG.GrassTower
