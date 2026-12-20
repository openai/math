module

public import OAI.NumberTheory.BSD.C08.Persist.EMap
public import OAI.NumberTheory.BSD.C07.Persistence.Map
public import OAI.NumberTheory.BSD.C03.Strong.Ops
public import OAI.NumberTheory.BSD.C03.Strong.Accompanies
public import OAI.NumberTheory.BSD.C03.Transport.Place

/-!
# Diagonal constant extension setting for renewal

Two systems of rotations in compatible place environments; transport from
the constant family, with accompanying strong extension, and compatibility of
place maps and rotations. We will apply this when transport is an unrestricted
limit. Packages context common to replacement and vertical extension.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD

variable {A A' : AC} [A.Tensor] [A'.Tensor]
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {G : PhaseGroup}
variable {I : Type} {u : Ultrafilter I}

structure ReSetting (R : Rot V G) (R' : Rot V' G)
    (S : AC.Strong A A') (T : AC.Transport u (fun _ => A) A') where
  diag : T.Accompanies S (fun _ => .id _)
  place (p : pr) : T.PlaceLink (fun _ => V.place p) (V'.place p)
  mapPlace (p : pr) : S.PlaceLink (V.place p) (V'.place p)
  transfer : ∃ e : V.EMap V', e.Compat S.toMap 1 ∧ R' = R.map e

namespace ReSetting

variable {R : Rot V G} {R' : Rot V' G} {S : AC.Strong A A'}
variable {T : AC.Transport u (fun _ => A) A'}
variable (K : ReSetting R R' S T)

@[implicit_reducible] def env : V.Map V' := ⟨S.toMap, K.mapPlace⟩

@[implicit_reducible] def fiber (X : A.G.Obj) :
    T.G.Link (fun _ => X) (S.G.obj X) :=
  K.diag.G.app X

@[implicit_reducible] def bundle (X : A.Bundle) :
    T.Link (fun _ => X) (S.bundle X) :=
  K.diag.app X

theorem rel_map {X Y} (f : X ⟶ₒ Y) :
    (K.fiber X).relHom (K.fiber Y) (fun _ => f) (S.G.map f) :=
  K.diag.G.rel_map f

theorem rel_cut {X : A.G.Obj} (U : X.Cut) :
    (K.fiber X).relCut (fun _ => U) (S.G.cut U) := by
  refine (K.diag.G.rel_cut U).congr ?_
  exact fun _ => U.range_incl

theorem bundle_fiber (X : A.Bundle) : (K.bundle X).fiber = K.fiber X.fiber := rfl

end ReSetting
end OAI.NumberTheory.BSD
