module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Atom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Strict
public import OAI.NumberTheory.Langlands.AG.AmpleBaseChange
import OAI.NumberTheory.Langlands.AG.GeoInt.GeometricIntegral
import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange

/-!
# Strict transport of source data of a bill atom
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG

variable {k l : Type} [Field k] [Field l]

open Space Function

structure Polar (k : Type) [Field k] (n : ℕ) where
  J : AV k
  L : QC.Line J.space
  ample : Ample L
  symmetric : Pic.pull J.neg L.cls = L.cls
  generated : L.sheaf.Generated
  basis : Nonempty (Module.Basis (Option (Fin n)) k L.sheaf.Sec)

variable {n : ℕ}

section

open ED
variable [Curve] [Algebra K0 k]

def Polar.arrow (a : Polar k n) (u : a.J.space ⟶ Ek k)
    (h : ∀ {R} (x y : a.J.space R), u.app (x+y) = u.app x + u.app y) : Atom k n :=
  { a with u, hom := h }

def Atom.polar (a : Atom k n) : Polar k n := { a with }

lemma Atom.arrow_repr (a : Atom k n) :
    ∃ b : Polar k n, ∃ u h, a = b.arrow u h :=
  ⟨a.polar, a.u, a.hom, rfl⟩

end

variable [IsAlgClosed l] (σ : l ≃+* k)

lemma AV.good_bc (J : AV l) :
    let X := J.space.baseChange σ.toRingHom
    Proper (toPt X) ∧ Reduced X ∧ IrreducibleSpace X.Pt := by
  let := σ.toRingHom.toAlgebra
  let := J.irreducible
  exact ⟨J.proper.baseChange σ.toRingHom,
    GeoInt.reduced k J.proper.finiteType.locallyFiniteType J.reduced,
    GeoInt.irreducible k J.proper.finiteType.locallyFiniteType J.reduced⟩

def AV.bc (J : AV l) : AV k where
  space := J.space.baseChange σ.toRingHom
  group _ := J.group _
  map_add f := J.map_add (restrictMap _ f)
  proper := (J.good_bc σ).1
  reduced := (J.good_bc σ).2.1
  irreducible := (J.good_bc σ).2.2

def Polar.bc (a : Polar l n) : Polar k n where
  J := a.J.bc σ
  L := a.L.baseChange σ.toRingHom
  ample := a.ample.baseChange σ.toRingHom
  symmetric := by
    have h := congrArg (Pic.baseChange σ.toRingHom) a.symmetric
    rw [Pic.baseChange_pull] at h
    exact h
  generated := QC.Generates.generated
    (s := fun s : a.L.sheaf.Sec => s.baseChange σ.toRingHom)
    (fun _ x => a.generated x)
  basis := ⟨((basisBC σ a.L.sheaf).1 a.basis.some).choose⟩

lemma Polar.surjective_bc [IsAlgClosed k] : Surjective (Polar.bc (n := n) σ) := by
  intro a
  use a.bc σ.symm
  change a.bc (σ.symm.trans σ) = a
  rw [σ.symm_trans_self]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
