module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Show
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Tape
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Repetition and detuning setup change

These change few fields. The period is data; a compatible repeat
uses a fold of copies of the page into one page (the apparatus and
slots remain literally unchanged).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching

variable {θ : Turf}

namespace Take

variable (s : Take θ) (n : ℕ) (d : He.Damp)

def rep : Take θ :=
  { s with P := n * s.P, tape := Cusp.repeatPage θ s.rates s.P n s.tape }

@[simp] lemma rep_P : (s.rep n).P = n * s.P := rfl
@[simp] lemma rep_scene : (s.rep n).scene = s.scene := rfl
@[simp] lemma rep_damp : (s.rep n).damp = s.damp := rfl
@[simp] lemma rep_k : (s.rep n).k = s.k := rfl
@[simp] lemma rep_cut : (s.rep n).cut = s.cut := rfl
@[simp] lemma rep_rates : (s.rep n).rates = s.rates := rfl
@[simp] lemma rep_tape : (s.rep n).tape = Cusp.repeatPage θ s.rates s.P n s.tape := rfl
@[simp] lemma rep_u : (s.rep n).u = s.u := rfl
@[simp] lemma rep_slots : (s.rep n).slots = s.slots := rfl

def retune : Take θ :=
  { s with damp := d }

@[simp] lemma retune_P : (s.retune d).P = s.P := rfl
@[simp] lemma retune_scene : (s.retune d).scene = s.scene := rfl
@[simp] lemma retune_damp : (s.retune d).damp = d := rfl
@[simp] lemma retune_k : (s.retune d).k = s.k := rfl
@[simp] lemma retune_cut : (s.retune d).cut = s.cut := rfl
@[simp] lemma retune_rates : (s.retune d).rates = s.rates := rfl
@[simp] lemma retune_tape : (s.retune d).tape = s.tape := rfl
@[simp] lemma retune_u : (s.retune d).u = s.u := rfl
@[simp] lemma retune_slots : (s.retune d).slots = s.slots := rfl

end Take

namespace Run

variable (s : Run θ) (n : ℕ) (d : He.Damp)

def rep : Run θ :=
  { s with toTake := s.toTake.rep n }

@[simp] lemma rep_toTake : (s.rep n).toTake = s.toTake.rep n := rfl
@[simp] lemma rep_cap : (s.rep n).cap = s.cap := rfl
@[simp] lemma rep_east : (s.rep n).east = s.east := rfl
@[simp] lemma rep_xi : (s.rep n).xi = s.xi := rfl
@[simp] lemma rep_v : (s.rep n).v = s.v := rfl

def retune : Run θ :=
  { s with toTake := s.toTake.retune d }

@[simp] lemma retune_toTake : (s.retune d).toTake = s.toTake.retune d := rfl
@[simp] lemma retune_cap : (s.retune d).cap = s.cap := rfl
@[simp] lemma retune_east : (s.retune d).east = s.east := rfl
@[simp] lemma retune_xi : (s.retune d).xi = s.xi := rfl
@[simp] lemma retune_v : (s.retune d).v = s.v := rfl

end Run

namespace Show

variable (s : Show θ) (n : ℕ) (d : He.Damp)

def rep : Show θ :=
  { s with toRun := s.toRun.rep n, site := s.site.rep n }

@[simp] lemma rep_toRun : (s.rep n).toRun = s.toRun.rep n := rfl
@[simp] lemma rep_site : (s.rep n).site = s.site.rep n := rfl

def retune : Show θ :=
  { s with toRun := s.toRun.retune d }

@[simp] lemma retune_toRun : (s.retune d).toRun = s.toRun.retune d := rfl
@[simp] lemma retune_site : (s.retune d).site = s.site := rfl

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
