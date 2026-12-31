module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.HueSwatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Face
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon.Balanced
public import OAI.NumberTheory.Langlands.BlochKato.TP.Song
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Swivel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Local

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {α : Type} [Fintype α]

set_option backward.isDefEq.respectTransparency.types false in
/-- Data to overfly all epochs. -/
structure Craft (R : Rates K) (χ : Chime K α) where
  D : Cadre K
  dye : D.Pigment
  W : D.Swivel dye
  fixture : W.L.Fixture R
  ok : dye.OK
  face : dye.Face R
  G : ℕ → Globe
  g : D.Gnomon G
  works : ∀ i, (G i).Works
  bal : g.Balanced dye
  B : Braid D dye
  scions : D.Scions dye B.sm
  S : Song B χ R
  all_sm (d) (m : ℕ) [NeZero m] : B.sm d m m = Set.univ

lemma Craft.fuse {R : Rates K} {χ : Chime K α} (C : Craft R χ) : Y.Fuse C.D C.dye χ R :=
  C.S.fuse C.B.oil

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
