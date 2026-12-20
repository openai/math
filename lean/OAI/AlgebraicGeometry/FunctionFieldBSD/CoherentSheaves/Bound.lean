module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Dual
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-!
# Regularity bounds

We track uniform vanishing thresholds under various operations, including
when ranks are very large. We need only slope control; bounds may lose
constants depending on fixed polarized schemes.
-/

@[expose] public section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}}

/-- Coarse regularity: higher cohomology vanishes in all twists ≥ b.
No generation included. Mind the indexing (not shifted as in CM regularity).
-/
def Regular (M : X.Mod) (L : X.Line) (b : ℤ) : Prop :=
  ∀ n : ℤ, b ≤ n → (M.twist (L ^ n)).Acyclic

/-- A vector bundle bounded in both directions. -/
structure HasBound (M : X.Mod) (L : X.Line) (b : ℤ) : Prop where
  vb : M.VB
  regular : M.Regular L b
  regular_dual : M.dual.Regular L b

variable {M : X.Mod} {L : X.Line} {b c : ℤ}

lemma Regular.mono (h : M.Regular L b) (le : b ≤ c) : M.Regular L c :=
  fun n hn => h n (le.trans hn)

lemma HasBound.mono (h : M.HasBound L b) (le : b ≤ c) : M.HasBound L c :=
  ⟨h.vb, h.regular.mono le, h.regular_dual.mono le⟩

end OAI.NumberTheory.Transcendence.ModSh
