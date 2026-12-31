module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Ports
public import OAI.Geometry.Langlands.EF.Tile.Setup.Label

/-!
# The mathematical tile expansion
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

def path (f : c.Fam) : Path c.p c.K c.v (c.h f) :=
  c.stage.path (c.valid f)

/-- Padded path tensor. -/
def piece (σ : c.Perm) (τ : c.Tokens) (z : c.Key) (j : c.PathJob z.1)
    (x : c.PathPins z.1) : ℤ :=
  if c.live τ z then (c.path z.1).tensor (c.arcTokens σ τ z) j x else iv (j = 0)

/-- Product of padded path tensors, for fixed tokens and jobs. The target
permutation here is an independent parameter. -/
def term (σ : c.Perm) (τ : c.Tokens) (J : c.Jobs) (x : c.Pins) : ℤ :=
  ∏ᶠ z, c.piece σ τ z (J z) (c.pathPins σ τ x z)

def batch (σ : c.Perm) (i : c.Lbl) (x : c.Pins) : ℤ :=
  ∑ᶠ τ, ∑ᶠ J, iv (c.label τ J = i) * c.term σ τ J x

/-- The grouped expansion. -/
def leaf (i : c.Lbl) (x : c.Pins) : ℤ :=
  ∑ᶠ σ, iv (c.targets x.2 = (σ : c.Perm)) * c.batch σ i x

lemma leaf_batch (σ : c.Perm) (i : c.Lbl) (x : c.Pins) (h : c.targets x.2 = σ) :
    c.leaf i x = c.batch σ i x := by
  unfold leaf
  rw [finsum_eq_single _ σ, h]
  · simp
  · intro σ' ne
    have h' : c.targets x.2 ≠ σ' := fun e =>
      ne (Equiv.ext fun a => congrFun (e.symm.trans h) a)
    simp [h']

lemma leaf_zero (i : c.Lbl) (x : c.Pins) (h : ¬Function.Bijective (c.targets x.2)) :
    c.leaf i x = 0 := by
  have ne (σ : c.Perm) : c.targets x.2 ≠ σ := fun e => h (e.symm ▸ σ.bijective)
  simp [leaf, ne]

end OAI.Geometry.Langlands.EF.Tile.Setup
