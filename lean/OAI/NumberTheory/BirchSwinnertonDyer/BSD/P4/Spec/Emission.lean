module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Dock.Emission
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BanTower

/-!
# Emission in growth coordinates of the Context dock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

open Depth P3.Vol

variable (C : Context)
variable {X Y : EntCat (Ban ℂ C.R.sat)}

theorem emits_iff (f : X ⟶ Y) (s t : Speed) (n : ℕ)
    (g : X.seq.base.tower ⟶ Y.seq.base.tower) :
    (dock C).Emits f s t n g ↔ Emits (f.mat.coeff n) (X.seq.level s) (Y.seq.level t) g :=
  Iff.rfl

theorem emits_eq (f : X ⟶ Y) (s t : Speed) (n : ℕ)
    (g : X.seq.base.tower ⟶ Y.seq.base.tower)
    (h : Emits (f.mat.coeff n) (X.seq.level s) (Y.seq.level t) g) :
    (dock C).emit f s t n = g :=
  Emits.unique ((emits_iff C f s t n _).mp
    (Classical.epsilon_spec ⟨g, (emits_iff C f s t n g).mpr h⟩)) h

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
