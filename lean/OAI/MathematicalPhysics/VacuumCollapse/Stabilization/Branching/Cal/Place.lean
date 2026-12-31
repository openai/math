module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Site record

A site includes a program of optical circuitry (Hb, Hc3). The site condition
combines host, program and calibration assets such as ports.

Here we define the site without any environment data. In particular it needn't
depend on which orientation we're shooting a laser in. The shell has a preferred
orientation (chamber I, here always the **shrinking** one); when changing
orientations the two programs will switch roles.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

@[ext] structure Site where
  shell : Shell
  /-- Optics of chamber I. -/
  program : Hb.Program
  /-- Reserve for recording optics of the expanding chamber (needed in reverse). -/
  record : Hb.Program
  deriving Inhabited

namespace Site

variable (s : Site) (n m : ℕ)

abbrev p := s.shell.p
abbrev g := s.shell.g
abbrev f := s.shell.f
abbrev P := s.shell.P
abbrev i := s.shell.i
abbrev fi := s.shell.fi

def rep : Site := ⟨s.shell.rep n, s.program, s.record⟩

@[simp] lemma rep_shell : (s.rep n).shell = s.shell.rep n := rfl
@[simp] lemma rep_program : (s.rep n).program = s.program := rfl
@[simp] lemma rep_record : (s.rep n).record = s.record := rfl

@[simp] lemma rep_one : s.rep 1 = s := by simp [rep]
@[simp] lemma rep_rep : (s.rep n).rep m = s.rep (n * m) := by simp [rep]

def rev : Site := ⟨s.shell.rev, s.record, s.program⟩

@[simp] lemma rev_shell : s.rev.shell = s.shell.rev := rfl
@[simp] lemma rev_program : s.rev.program = s.record := rfl
@[simp] lemma rev_record : s.rev.record = s.program := rfl
@[simp] lemma rev_p : s.rev.p = s.p := rfl
@[simp] lemma rev_P : s.rev.P = s.P := rfl

@[simp] lemma rev_rev : s.rev.rev = s := by simp [rev]
@[simp] lemma rep_rev : (s.rep n).rev = s.rev.rep n := rfl

end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
