module
public import OAI.NumberTheory.HeckeWeil.G.FactorDef
public import OAI.NumberTheory.HeckeWeil.G.Embed
public import OAI.NumberTheory.HeckeWeil.G.Setup

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

variable {P : Type} {ν : P → ℝ}

/-- Amplification and its properties independent of stages. -/
class Amplifier where
  amp : ∀ {F : Frame}, Web F → Web F
  inc {F} (W : Web F) : Emb W (amp W)
  curved {F} (W : Web F) [Curved W] : Curved (amp W)
  cat {F} (W : Web F) [CompleteCat W] : CompleteCat (amp W)
  factor {F} (W : Web F) [CompleteCat W] : Factor (amp W)
  extend {F G} {W : Web F} {V : Web G} {r : Recode F G} (j : Emb W (V.pull r)) :
    ∃ k : Emb (amp W) ((amp V).pull r),
      ∀ {A} (x : W A), k.run (inc W x) = inc V (j.run x)
  [lat {F} (W : Web F) [Lat W] : Lat (amp W)]
  law {F} (W : Web F) [Lat W] : (inc W).Law
  blocks {F} [Copies F] (W : Web F) [Lat W] [Blocks W] : Blocks (amp W)

attribute [implicit_reducible] Amplifier.lat Amplifier.blocks
attribute [instance] Amplifier.curved Amplifier.cat Amplifier.lat Amplifier.blocks

namespace Web
export Amplifier (amp inc)
end Web

/-- Quantitative splitting with individual height bounds. -/
def HeightFactor (S : Stage ν) : Prop :=
  ∀ {A B : S.F} (x : S.X (A ▣ B)), Center x →
    ∃ a : S.X A, ∃ b : S.X B, Center a ∧ Center b ∧ dist x (a ⊗ᵍ b) ≤ swapDefect x ∧
      S.h a ≤ S.h x ∧ S.h b ≤ S.h x

lemma HeightFactor.factor {S : Stage ν} (h : HeightFactor S) : Factor S.X := by
  intro A B x hx
  obtain ⟨a, b, ha, hb, e, -⟩ := h x hx
  exact ⟨a, b, ha, hb, e⟩

/-- Amplified stage over S. -/
structure Exhibit [Amplifier] (S : Stage ν) where
  X : Web S.F
  [lat : Lat X]
  [blocks : Blocks X]
  [cone : Conic X]
  [tight : AllTight X]
  [trivialCenter : TrivialCenter X]
  setup : Setup X (fun v => (S.Y v).amp) ν
  gen : Emb S.X X
  gen_law : gen.Law
  out : Emb X S.X.amp
  out_law : out.Law
  triangle {A} (x : S.X A) : out (gen x) = S.X.inc x

  R_gen {A} (v : P) (x : S.X A) :
    setup.stage.R v (gen x) = (S.Y v).inc (S.R v x)
  height {A} (x : S.X A) : setup.stage.h (gen x) ≤ S.h x
  factor : HeightFactor setup.stage

attribute [instance] Exhibit.lat Exhibit.blocks Exhibit.cone Exhibit.tight Exhibit.trivialCenter

namespace Exhibit

variable [Amplifier] {S : Stage ν} (d : Exhibit S)

abbrev stage : Stage ν := d.setup.stage

lemma solar {A} (v : P) (x : S.X A) :
    d.stage.R v (d.gen x) = (S.Y v).inc (S.R v x) :=
  d.R_gen ..

end Exhibit

/-- Spectator interface. -/
class SpectatorAPI extends Amplifier where
  exhibit {P : Type} {ν : P → ℝ} (S : Stage ν) : Exhibit S

end OAI.NumberTheory.HeckeWeil.G
