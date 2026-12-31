module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import OAI.CategoryTheory.Langlands.TensorContra

/-!
# Arithmetic reversal: core

A reversal consists essentially of a contravariant tensor equivalence of generic
categories carrying bundle structure contravariantly. It preserves rank and changes
the sign of the degree of bundles.

We put enough data for involutivity: `symm` gives the reversal the other way,
with unit (`bounce`) specified. This lets us use statements like
"the result for kernels also proves it for cokernels" by applying the same lemma
for the reverse operation (modulo canonical isomorphisms).

Later files include:
* reversal of cuts, slope laws and degree identities;
* torsion anti-equivalence;
* windows, profiles, local laws;
* construction of reversal via the envelope theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable {R S : Arith}

/-- One direction of a reversal. -/
structure ReverseHalf (R S : Arith) where
  g : Contra R.G S.G
  mon : g.Monoidal
  rank (P : R.G) : S.rank (g P) = R.rank P
  frame (A : R.Bundle) : Frame (g A.gen)
  integral' (A B : R.Bundle) (f : Mor A.gen B.gen) :
    (frame B).bundle.Integral (frame A).bundle (g.map f) ↔ A.Integral B f
  deg' (A : R.Bundle) : (frame A).bundle.deg = -A.deg
  fits_unit' : S.unit.Fits (frame R.unit).bundle mon.unit
  fits_mul' (A B : R.Bundle) :
    ((frame A).bundle.tensor (frame B).bundle).Fits (frame (A.tensor B)).bundle
      (mon.mul A.gen B.gen)

/-- Double reversal returns each bundle. -/
structure ReverseUnit (f : ReverseHalf R S) (g : ReverseHalf S R) where
  iso : AntiUnit f.g g.g
  respects : iso.Respects f.mon g.mon
  fits' (A : R.Bundle) :
    A.Fits (g.frame (f.frame A).bundle).bundle (iso.app A.gen)

/-- Arithmetic reversal. -/
structure Reversal (R S : Arith) extends ReverseHalf R S where
  back : ReverseHalf S R
  ret : ReverseUnit toReverseHalf back
  coret : ReverseUnit back toReverseHalf
  tri' : ∀ P, g.map (ret.iso.app P).hom = (coret.iso.app (g P)).inv
  cotri' : ∀ Q, back.g.map (coret.iso.app Q).hom = (ret.iso.app (back.g Q)).inv

namespace Reversal

variable (r : Reversal R S)

/-- Reverse reversal. -/
@[instance_reducible] def symm : Reversal S R :=
  ⟨r.back, r.toReverseHalf, r.coret, r.ret, r.cotri', r.tri'⟩

@[simp] theorem symm_symm : r.symm.symm = r := rfl

abbrev mul (P Q : R.G) : IsoA (r.g P ⊗ₒ r.g Q) (r.g (P ⊗ₒ Q)) :=
  r.mon.mul P Q

abbrev unit : IsoA (tUnit S.G) (r.g (tUnit R.G)) := r.mon.unit

/-- Double reversal isomorphism. -/
def bounce (P : R.G) : IsoA P (r.symm.g (r.g P)) := r.ret.iso.app P

/-- Contravariant equivalence on the generic category. -/
@[instance_reducible] def anti : AntiEquivA R.G S.G :=
  ⟨r.g, r.symm.g, r.ret.iso, r.coret.iso, r.tri', r.cotri'⟩

theorem natural {P Q : R.G} (f : Mor P Q) :
    f ≫ₐ (r.bounce Q).hom = (r.bounce P).hom ≫ₐ r.symm.g.map (r.g.map f) :=
  r.ret.iso.natural f

theorem tri (P : R.G) :
    r.g.map (r.bounce P).hom = (r.symm.bounce (r.g P)).inv := r.tri' P

/-- Reversed bundle (generic object definitionally given by `g`). -/
@[instance_reducible] def bundle (A : R.Bundle) : S.Bundle := (r.frame A).bundle

variable (A B : R.Bundle)

theorem deg_bundle : (r.bundle A).deg = -A.deg := r.deg' A

theorem rank_bundle : (r.bundle A).rank = A.rank := r.rank A.gen

theorem integral_iff (f : Mor A.gen B.gen) :
    (r.bundle B).Integral (r.bundle A) (r.g.map f) ↔ A.Integral B f :=
  r.integral' A B f

theorem fits (e : IsoA A.gen B.gen) (h : A.Fits B e) :
    (r.bundle B).Fits (r.bundle A) (r.g.iso e) :=
  ⟨(r.integral_iff A B _).mpr h.hom, (r.integral_iff B A _).mpr h.inv⟩

theorem fits_unit : S.unit.Fits (r.bundle R.unit) r.unit := r.fits_unit'

theorem fits_mul : ((r.bundle A).tensor (r.bundle B)).Fits (r.bundle (A.tensor B))
    (r.mul A.gen B.gen) := r.fits_mul' A B

theorem fits_bounce : A.Fits (r.symm.bundle (r.bundle A)) (r.bounce A.gen) := r.ret.fits' A

/-- Reversal on bundle arrows. -/
def map (f : Mor A.obj B.obj) : Mor (r.bundle B).obj (r.bundle A).obj :=
  ((r.integral_iff A B _).mpr (A.integral_map B f)).lift

theorem map_map (f : Mor A.obj B.obj) :
    (r.bundle B).map (r.bundle A) (r.map A B f) = r.g.map (A.map B f) :=
  Bundle.Integral.map_lift _

theorem map_aid : r.map A A (aid A.obj) = aid _ := by
  apply (r.bundle A).map_injective (r.bundle A)
  rw [map_map, Bundle.map_aid, Bundle.map_aid, Contra.map_aid]
  rfl

theorem map_seq (C : R.Bundle) (f : Mor A.obj B.obj) (g : Mor B.obj C.obj) :
    r.map A C (f ≫ₐ g) = r.map B C g ≫ₐ r.map A B f := by
  apply (r.bundle C).map_injective (r.bundle A)
  rw [map_map, Bundle.map_seq _ B, Contra.map_seq,
    Bundle.map_seq _ (r.bundle B), map_map, map_map]

theorem map_add (f g : Mor A.obj B.obj) :
    r.map A B (f + g) = r.map A B f + r.map A B g := by
  apply (r.bundle B).map_injective (r.bundle A)
  simp [map_map]

/-- Double reversal on bundles. -/
def bounceBundle : IsoA A.obj (r.symm.bundle (r.bundle A)).obj := (r.fits_bounce A).lift

/-- Tensorator on bundles. -/
def mulBundle : IsoA ((r.bundle A).obj ⊗ₒ (r.bundle B).obj) (r.bundle (A.tensor B)).obj :=
  (r.fits_mul A B).lift

def unitBundle : IsoA (tUnit S.C) (r.bundle R.unit).obj := r.fits_unit.lift

/-- Annihilator cut. -/
def cut {P} (X : Sb P) : Sb (r.g P) := (r.g.map X.proj).range

end Reversal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
