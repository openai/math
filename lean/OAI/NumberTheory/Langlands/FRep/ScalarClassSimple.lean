module

public import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
public import OAI.NumberTheory.Langlands.FRep.ScalarClass
import OAI.NumberTheory.Langlands.FRep.ScalarSimple

/-!
# Scalar extension on classes: simple and semisimple
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l m : Type} {G : Type*} [Field k] [Field l] [Field m] [Group G]
  (σ : k →+* l)

namespace Class

variable (x : Class k G)

theorem simple_map_iff [IsAlgClosed k] : (x.map σ).Simple ↔ x.Simple :=
  (simple_cl _).trans (FRep.simple_map_iff ..)

theorem semisimple_map_iff [PerfectField k] : (x.map σ).Semisimple ↔ x.Semisimple :=
  (semisimple_cl _).trans (FRep.semisimple_map_iff ..)

variable {x}

theorem Simple.map [IsAlgClosed k] (h : x.Simple) : (x.map σ).Simple :=
  (simple_map_iff ..).mpr h

theorem Semisimple.map [PerfectField k] (h : x.Semisimple) : (x.map σ).Semisimple :=
  (semisimple_map_iff ..).mpr h

variable {σ}

theorem Simple.of_map (h : (x.map σ).Simple) : x.Simple :=
  FRep.Simple.of_map ((simple_cl _).mp h)

theorem Semisimple.of_map (h : (x.map σ).Semisimple) : x.Semisimple :=
  FRep.Semisimple.of_map ((semisimple_cl _).mp h)

end Class

namespace Irr

variable [IsAlgClosed k] (i : Irr k G)

/-- Extend an irreducible class over an algebraically closed field. -/
def map : Irr l G := ⟨_, i.simple.map σ⟩

@[simp] theorem val_map : (i.map σ).val = i.val.map σ := rfl

theorem injective_map : Function.Injective (map (G := G) σ) := fun _ _ h =>
  ext (Class.injective_map σ (congrArg val h))

@[simp] theorem map_inj (j : Irr k G) : i.map σ = j.map σ ↔ i = j :=
  (injective_map _).eq_iff

@[simp] theorem map_id : i.map (RingHom.id k) = i := ext i.val.map_id

theorem map_map [IsAlgClosed l] (τ : l →+* m) :
    (i.map σ).map τ = i.map (τ.comp σ) :=
  ext (Class.map_map ..)

end Irr

end OAI.NumberTheory.Langlands.FRep
