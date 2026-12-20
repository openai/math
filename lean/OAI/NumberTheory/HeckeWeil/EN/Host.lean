module
public import OAI.NumberTheory.HeckeWeil.EN.System
public import OAI.NumberTheory.HeckeWeil.EN.Frame
public import OAI.NumberTheory.HeckeWeil.G.Stage

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open G

variable {s : Scale} {P : Type} {ν : P → ℝ} {F : Frame}

/-- Embeds states in an ambient web. -/
structure Site (G : Geo s) (W : Web F) (r : Recode (frame s) F) where
  /-- Isometric embedding on each register. -/
  apply {A : Reg s} : G A → W (r A)
  dist {A} (x y : G A) : dist (apply x) (apply y) = dist x y
  zero {A} : apply (0 : G A) = 0
  act {A B} (g : Gate A B) (x : G A) :
    apply (g.act x) = r.map g.up ▷ᵍ apply x
  tensor {A B} (x : G A) (y : G B) :
    apply (x ⊗ₑ y) = r.zip A B ▷ᵍ (apply x ⊗ᵍ apply y)

instance {G : Geo s} {W : Web F} {r} :
    CoeFun (Site G W r) (fun _ => ∀ {A : Reg s}, G A → W (r A)) := ⟨Site.apply⟩

attribute [simp] Site.dist Site.zero Site.act Site.tensor

/-- Embeds an entropy system into the rank geometry of a stage. -/
structure Hosting (S : Sys s ν) (T : Stage ν) where
  /-- Recoding into stage frame. -/
  r : Recode (frame s) T.F
  /-- Generic embedding. -/
  gen : Site S.G T.X r
  /-- Local embeddings. -/
  loc (v) : Site (S.L v) (T.Y v) r
  solar {A} (v) (x : S.G A) : loc v (S.R v x) = T.R v (gen x)
  height {A} (x : S.G A) : T.h (gen x) ≤ S.h x

/-- Entropy system hosted somewhere. -/
def Hosted (S : Sys s ν) : Prop :=
  ∃ T : Stage ν, Nonempty (Hosting S T)

end OAI.NumberTheory.HeckeWeil.Ent
