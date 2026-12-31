module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.ArmsSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF
open Filter CE

variable {D : Dim} {A : CB.Alphabet D.d}

def Supports (E : CB.Engine A) (k : Knobs) : Prop :=
  ∀ (S : Setup D) (l : Lab E) (p : Lab.Physical D l) (c : Plug.Ctl D)
    (T : Tick.Row D → Tick.Data E) (P : CC.Packet) (rom : ℕ),
    p.Good S k D.maxMoment → Plug.Good S k c →
    Tick.Family l k S (Tick.machine k c) T →
    Tick.Hatches l k S P rom (Tick.machine k c) T →
      ∃ M b, Plug.Socket S k l.j c
        (CK.Arms.station S k p P (fun i side => Plug.hatch c side i) rom) M b

def Contract : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
    ∀ᶠ k in hierarchy, Supports E k

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
