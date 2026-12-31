module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loupe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Read an operator on an exactly marked slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function

variable {R : Type} [Ring R]

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G : Fabric R D} {K L : Set D} {d e : D}

def selfReadRing (h : Bijective (F.castH K d)) : Op F F K 0 →+* Module.End R (F.W d) :=
  (LinearEquiv.ofBijective _ h).symm.conjRingEquiv.toRingHom.comp
    ((DC.End.hRing _ 0).comp (Op.diagRing d))

open Classical in
def selfRead (F : Fabric R D) (f : Op F F K 0) (d : D) : Module.End R (F.W d) :=
  if h : Bijective (F.castH K d) then selfReadRing h f else 0

theorem selfRead_eq (h : Bijective (F.castH K d)) (f : Op F F K 0) :
    F.selfRead f d = selfReadRing h f := dite_eq_left h

theorem castH_selfRead (h : Bijective (F.castH K d)) (f : Op F F K 0) (x : F.W d) :
    F.castH K d (F.selfRead f d x) = (f.diag d).H 0 (F.castH K d x) := by
  rw [selfRead_eq h]
  exact (LinearEquiv.ofBijective _ h).apply_symm_apply _

theorem selfRead_restrict (h : Bijective (F.castH K d)) (h' : Bijective (F.castH L d))
    (i : F.Covers K L) (f : Op F F K 0) :
    F.selfRead (f.restrict i) d = F.selfRead f d := by
  apply LinearMap.ext
  intro x
  apply h'.1
  rw [castH_selfRead h']
  have eq (y : F.W d) : F.castH L d y = (i.map d).H 0 (F.castH K d y) := rfl
  rw [eq, eq (F.selfRead _ _ _), castH_selfRead h, Op.diag,
    ← LinearMap.comp_apply, ← DC.Hom.comp_H, Op.restrict_map, DC.Hom.comp_H]
  rfl

omit [IsOrderedAddMonoid D] in
theorem Pos.castEmpty (p : F.Pos) (d) : Bijective (F.castH ∅ d) :=
  ((F.rf ∅ d).quasi_of_bijective (F.rf_empty_bij d) 0).comp
    ((p.w d).bij.comp (F.Wcycles d).bijective)

theorem selfRead_cut (h : Bijective (F.castH K d)) (h' : Bijective (F.castH L d))
    (i : K ⊆ L) (f : Op F F K 0) :
    F.selfRead (f.cut i) d = F.selfRead f d := selfRead_restrict h h' _ _

theorem selfRead_up (h : Bijective (F.castH K d)) (h' : Bijective (F.castH K e))
    (i : d ≤ e) (f : Op F F K 0) (x : F.W d) :
    F.selfRead f e (Submodule.inclusion (F.W_mono i) x) =
      Submodule.inclusion (F.W_mono i) (F.selfRead f d x) := by
  apply h'.1
  have eq (y : F.W d) : F.castH K e (Submodule.inclusion (F.W_mono i) y) =
      (F.up K i).H 0 (F.castH K d y) := rfl
  rw [castH_selfRead h', eq, eq, castH_selfRead h, ← LinearMap.comp_apply, ← LinearMap.comp_apply _ ((f.diag d).H 0),
    ← DC.Hom.comp_H, ← DC.Hom.comp_H, Op.diag, Op.diag, Op.pre, Op.post]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
