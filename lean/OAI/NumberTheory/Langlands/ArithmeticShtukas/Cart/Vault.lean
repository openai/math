module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind

/-! Minting contract for a pair of motions -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT _root_.CategoryTheory DG Supply Lab

variable {σ D ι : Type} [AddCommGroup D] {I J : Type} {M : Machine I} {N : Machine J}

/-- Yearwise minting and desk policy. -/
structure Vault (_ : Pattern σ D) (M : Machine I) where
  ink : ∀ i, Ink σ (M.R i)
  t : I → Print
  allow : Allow M D

namespace Vault

variable {p : Pattern σ D} (x : Vault p M) (y : Vault p N)
  (P : Playbill M D ι) (Q : Playbill N D ι) (L : Lab ι) {G : Graph}

abbrev count [Finite σ] := p.count x.t x.ink
abbrev marker := p.marker x.t

abbrev rig (seed : G.Map P.seeds) : Rig p P G where
  seed := seed
  ink := x.ink
  t := x.t
  allow := x.allow

/-- Full validity at one side (e.g. a sample). -/
structure Open [Finite σ] (s : Stencil σ ι) : Prop where
  covers : s.Covers L
  ready [Fintype σ] {G : Graph} (seed : G.Map P.seeds) : (x.rig P seed).Ready L s
  full : Pass.Full P.edict.st x.marker

variable {x P L}

theorem Open.valid [Forge.DialLaw] [Finite σ] {s} (h : x.Open P L s)
    (seed : G.Map P.seeds) :
    x.count.Valid P s 1 seed := by
  let := Fintype.ofFinite σ
  exact (h.ready seed).valid h.full

/-- Simultaneous calibration given any paired seeds.

For an incline (larger token set on the right), right validity may
require surjectivity. -/
structure Wire (x : Vault p M) (y : Vault p N) (B : Bridge M N)
    (P : Playbill M D ι) (Q : Playbill N D ι) (L : Lab ι) (incl : Prop) : Prop where
  coupled [Fintype σ] {G H : Graph} (v : G.Obj → H.Obj)
      (seed : G.Map P.seeds) (seed' : H.Map Q.seeds) :
    (incl → Function.Surjective v) →
    (∀ i, B.Pair (P.grove.sheet (seed.obj i)) (Q.grove.sheet (seed'.obj (v i)))) →
    Rig.Coupled B v (x.rig P seed) (y.rig Q seed') L

end Vault

namespace Pattern

variable (p : Pattern σ D) [Finite σ]

private lemma retake_tag (z : σ → ℚ) (f : J → I) :
    (Atlas.tag 0 (p.ray I) z).retake f = Atlas.tag 0 (p.ray J) z := by
  let ret : Entry I D →+ Entry J D :=
    { toFun := fun x => x.retake f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ret (Atlas.tag 0 (p.ray I) z) = _
  simp only [Atlas.tag, zero_add, map_sum]
  rfl

/-- Counts (not necessarily validity) retake arbitrarily. -/
lemma retake_count (t : I → Print) (ink : ∀ i, Ink σ (M.R i)) (f : J → I) :
    (p.count t ink).retake f = p.count (M := M.retake f) (t ∘ f) (fun j => ink (f j)) := by
  exact congrArg (Abacus.mk _) (congrArg (Ruler.mk _) (funext fun _ => p.retake_tag _ f))

end Pattern

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
