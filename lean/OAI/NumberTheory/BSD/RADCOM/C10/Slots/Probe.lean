module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Cfg
public import OAI.NumberTheory.BSD.RADCOM.QMat.Defs

/-! Probe vector of configurations on a finite family. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Cfg

variable {G : QGroup} {ι : Type*} {C : Type}

def allV (x : QCol C) : C → Cfg G ι := fun i => .V (x i ()) 1
def allH (x : QCol C) : C → Cfg G ι := fun i => .H (x i ())

theorem isV_allV (x : QCol C) (i : C) :
    (allV (G := G) (ι := ι) x i).IsV := trivial

theorem isH_allH (x : QCol C) (i : C) :
    (allH (G := G) (ι := ι) x i).IsH := trivial

variable [Finite C] (U : Ultrafilter ι)

/-- Effective probe vector. -/
def probe (c : C → Cfg G ι) : QCol C :=
  .ofMatrix (.of fun i _ => (c i).value U)

@[simp] theorem probe_apply (c : C → Cfg G ι) (i j) :
    probe U c i j = (c i).value U := rfl

@[simp] theorem probe_zero : probe U (0 : C → Cfg G ι) = 0 := by
  refine QMat.ext fun i j => ?_
  rfl

@[simp] theorem probe_allV (x : QCol C) :
    probe U (allV (G := G) x) = x := by
  refine QMat.ext fun i j => ?_
  exact value_V_one U _

@[simp] theorem probe_allH (x : QCol C) :
    probe U (allH (G := G) x) = x := by
  refine QMat.ext fun i j => ?_
  rfl

end OAI.NumberTheory.BSD.RADCOM.C10.Cfg
