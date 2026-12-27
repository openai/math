module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericSmooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ValLift

/-!
# Coordinate slices of smooth schemes over valuation rings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

open IsLocalRing

variable {X : Sch R} {ι : Type} {f : R →+* S}

section
variable [IsLocalRing S]
abbrev reduce (X : Sch R) : X.pt f → X.pt ((residue S).comp f) :=
  X.map (residue S) rfl

structure Patch (p : X ⟶ affineSpace R ι) (x : X.pt f) : Prop where
  lift (v : ι → S) : (∀ i, residue S (v i) = residue S (p.app _ x i)) →
    ∃ y, X.reduce y = X.reduce x ∧ p.app _ y = v
  unique {y z} : X.reduce y = X.reduce x → X.reduce z = X.reduce x →
    ∀ {T : Type} [CommRing T] [IsLocalRing T] (k : S →+* T), [IsLocalHom k] →
      (∀ i, k (p.app _ y i) = k (p.app _ z i)) →
        (X.map k rfl y : X.pt (k.comp f)) = X.map k rfl z


lemma reduce_map_congr [IsLocalRing T] (k : S →+* T) [IsLocalHom k] {g : R →+* T} (hk : k.comp f = g)
    {x y : X.pt f} (h : X.reduce x = X.reduce y) :
    X.reduce (X.map k hk x) = X.reduce (X.map k hk y) := by
  subst g
  let p := ResidueField.map k
  have e : p.comp ((residue S).comp f) = (residue T).comp (k.comp f) := by
    rw [← RingHom.comp_assoc, ResidueField.map_comp_residue]; rfl
  have he (z : X.pt f) : X.map p e (X.reduce z) =
      X.reduce (X.map k (g := k.comp f) rfl z) := by
    unfold reduce
    rw [X.map_map (i:=k)]
    exact X.map_map_eq (ResidueField.map_comp_residue k) _
  rw [← he, ← he,h]

lemma reduce_coords (p : X ⟶ affineSpace R ι) (x : X.pt f) (i : ι) :
    p.app _ (X.reduce x) i = residue S (p.app _ x i) := by
  unfold reduce
  rw [p.naturality]
  rfl


end
variable [IsDomain S] [ValuationRing S] (K : Type) [Field K] [Algebra S K]
  [IsFractionRing S K] [IsAlgClosed K]

include K in
lemma patch_of_etale (p : X ⟶ affineSpace R ι) (x : X.pt f) (P : X.OpenSub)
    [Etale (P.ι ≫ p).scheme.left] (h : P.contains (X.reduce x)) :
    Patch p x := by
  let q := P.ι ≫ p
  have : Etale q.scheme.left := by unfold q; infer_instance
  constructor
  · intro v hv
    obtain ⟨y,e,r⟩ := q.val_lift K (f:=f) (residue S) rfl v ⟨_,h⟩
      (funext fun i => (hv i).trans (reduce_coords p x i).symm)
    exact ⟨y.val,congrArg Subtype.val r,e⟩
  · intro y z hy hz T _ _ k _ he
    have mk (y : X.pt f) (hy : X.reduce y = X.reduce x) : P.contains y :=
      (P.contains_map_local_iff (b:= (residue S).comp f) y (residue S) rfl).mp (show P.contains (X.reduce y) from hy.symm ▸ h)
    let Y : P.obj.pt f := ⟨y,mk y hy⟩
    let Z : P.obj.pt f := ⟨z,mk z hz⟩
    suffices h : (P.obj.map k rfl Y : P.obj.pt (k.comp f)) = P.obj.map k rfl Z from congrArg Subtype.val h
    apply q.ext_residue
    · exact reduce_map_congr k rfl (Subtype.ext (hy.trans hz.symm))
    · rw [q.naturality,q.naturality]
      exact funext he


include K in
lemma exists_patch (q : X ⟶ affineSpace R ι)
    (n : ℕ) [SmoothOfRelativeDimension n X.scheme.hom]
    (hq : ∀ {T : Type} [CommRing T] (g : R →+* T), Function.Injective (q.app g)) (x : X.pt f) :
    ∃ a : Fin n → ι, Patch (q ≫ affineCoord a) x := by
  have := SmoothOfRelativeDimension.smooth n X.scheme.hom
  obtain ⟨a,ha⟩ := q.exists_affineCoord (X.reduce x)
    (fun _ _ h => Subtype.ext (hq _ (congrArg Subtype.val h))) (X.finrank_tangent n _)
  let p := q ≫ affineCoord a
  have := p.etale_tangentLocus
  exact ⟨a, patch_of_etale K p x _ ((p.tangentLocus_contains _).mpr ha)⟩

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
