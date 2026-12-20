module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Adjunction
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Vector
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Pull
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Realize
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Vector bundles realizing relative cohomology. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type} [Fintype m] [DecidableEq m]
variable {ι κ : Type}
variable {U : Type} [CommRing U]

namespace Line

variable [T.Admissible] (L : Line (T.prod Y)) (i : ℕ)

omit [T.Admissible] in
def fiberBase (q : FiberPt Y R) (f : R →+* S) :
    (q.fiber L).H i →ₛₗ[f] ((q.map f).fiber L).H i :=
  (q.fiber L).Hbase f i

/-- Family of cohomology groups of a line on `T` with parameters `Y`. -/
def cohomFam : LinFam Y where
  obj q := (q.fiber L).H i
  map q f := L.fiberBase i q f
  map_id q x := ((q.fiber L).Hbase_id (n := i) x : _)
  map_comp q f g x := (((q.fiber L).Hbase_Hbase (n := i) f g x).symm : _)

def cohomIso : L.sectionFam.Iso (L.cohomFam 0) where
  app q := (q.fiber L).equivH0
  natural q f s := (q.fiber L).Hbase_toH0 f s

end Line

namespace LinFam

private lemma local_rank {M : LinFam Y} {r : ℕ} (h : M.Cartesian)
    (hr : ∀ {F : Type} [Field F] [IsAlgClosed F] (p : FiberPt Y F), Module.finrank F (M p) = r)
    [IsLocalRing R] (q : FiberPt Y R) [Module.Free R (M q)] :
    Module.finrank R (M q) = r := by
  let f := (algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField R))).comp
    (IsLocalRing.residue R)
  let := f.toAlgebra
  exact Module.finrank_baseChange.symm.trans ((h q f).equiv.finrank_eq.trans (hr _))

lemma vector_of_rank {M : LinFam Y} {r : ℕ} (h : M.Cartesian)
    (fin : ∀ {R} [CommRing R] (q : FiberPt Y R), Module.Finite R (M q))
    (proj : ∀ {R} [CommRing R] (q : FiberPt Y R), Module.Projective R (M q))
    (hr : ∀ {F : Type} [Field F] [IsAlgClosed F] (p : FiberPt Y F), Module.finrank F (M p) = r) :
    Vector M (Fin r) :=
  ⟨h, @fin, @proj, fun {R} _ _ q => by
    let := fin q
    let := proj q
    have : Module.Free R (M q) := Module.free_of_flat_of_isLocalRing
    let b := Module.finBasisOfFinrankEq R (M q) (local_rank h hr q)
    exact ⟨b.equivFun.trans (Mat.columnEquiv _ _).symm⟩⟩

end LinFam

namespace Line

/-- Relative cohomology concentration and rank on geometric fibers. -/
def Relative (L : Line (T.prod Y)) (i r : ℕ) : Prop :=
  ∀ {F : Type} [Field F] [IsAlgClosed F] (p : FiberPt Y F),
    (p.fiber L).Concentrated i ∧ Module.finrank F ((p.fiber L).H i) = r

namespace Relative

variable [Cohigher]
variable {L : Line (T.prod Y)} {i r : ℕ} (h : L.Relative i r)
variable (hp : ∀ {R} [CommRing R] (f : A →+* R), (T.base f).Projective)
include h hp

lemma fibers (q : FiberPt Y R) :
    (q.fiber L).Concentrated i ∧ (q.fiber L).GoodBaseChange :=
  let := hp q.φ
  Cohigher.of_fibers _ _ fun f => (h (q.map f)).1

variable [T.Admissible]

lemma vector : (L.cohomFam i).Vector (Fin r) :=
  LinFam.vector_of_rank
    (fun q f => (h.fibers hp q).2.bc f i)
    (fun q => (h.fibers hp q).2.finite i)
    (fun q => (h.fibers hp q).2.projective i)
    (fun q => (h q).2)

lemma realize : ∃ V : Bundle Y (Fin r), Nonempty (V.fam.Iso (L.cohomFam i)) :=
  (h.vector hp).realize

omit h in
lemma hasRel (h : L.Relative 0 r) : HasRel L r := by
  obtain ⟨V, ⟨e⟩⟩ := h.realize hp
  obtain ⟨_,hv⟩ := exists_relRow (e.trans L.cohomIso.symm)
  exact hv.hasRel

end Relative
end Line

end OAI.NumberTheory.BSD.RADCOM.AG
