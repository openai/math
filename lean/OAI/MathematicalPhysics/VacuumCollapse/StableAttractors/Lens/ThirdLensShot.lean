module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# Ray chart estimates on intermediate sections

Uniform way of recording sharp estimates through oscillatory zones.
`t` is ordinary cylinder time; the clock for better caps is a function
on spacetime (doesn't depend separately on launch pose).

Statements are pointwise, at an arbitrary sequence of start poses, start
and end cylinder times. See ELens.8–9.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Ep

/-- Position and spatial momentum on a fixed cylinder time slice. -/
abbrev Pose := Ray.Phase 3
abbrev Field := X 4 → Mat 4
/-- Time and pose; here, target time and launch pose. -/
abbrev Shot := ℝ × Pose

namespace Shot

variable (g : Field) (s : ℝ)

def pose (q : Shot) : Pose := Ray.flow g 0 s q.1 q.2
def pt (q : Shot) : X 4 := Ray.event q.1 (pose g s q)
def par (q : Shot) : Mat 4 := Ray.transport g 0 s q.1 q.2

/-- Read clock at the ray point. -/
def read (C : X 4 → ℝ) (q : Shot) : ℝ := C (pt g s q)

abbrev Index := Unit ⊕ (Fin 3 ⊕ Fin 3)
def rates (T Y : ℝ) (i : Index) : ℝ := Sum.elim (fun _ => T) (fun _ => Y) i

end Shot

/-- Bona fide ray to the target, regular slice and momentum there. -/
structure Traces (g : ℋ Field) (s t : ℋ ℝ) (z : ℋ Pose) : Prop where
  flows : Ev (Ray.Flows g 0 s t z)
  temporal : K.Bd 0 (temporalSize (g (Shot.pt g s (t, z))))
  freq : K.Mag 0 (Ray.freq (Shot.pose g s (t, z)))

/-- Clear at target even at varying cylinder target time. `c`: cost per derivative;
pose Jacobian, parallel transport and metric start at subpower size. -/
structure ClearFlight (g : ℋ Field) (s t : ℋ ℝ) (z : ℋ Pose) (c : ℋ ℝ) :
    Prop extends Traces g s t z where
  pose : K.g.Drift ⊤ (Shot.pose g s) (t, z) (fun _ => c) c⁻¹
  par : K.g.Sym ⊤ (Shot.par g s) (t, z) (fun _ => c) 1
  metric : K.g.Sym ⊤ g (Shot.pt g s (t, z)) (fun _ => c) 1

/--
Sharp ray estimates on an inverse germ: `F` goes from target clock reading
and launch pose to target cylinder time and the same launch pose.
Bounds in these adapted variables, costs `T` and `Y` respectively.
-/
structure Resection
    (g : ℋ Field) (C : ℋ (X 4 → ℝ)) (s : ℋ ℝ)
    (F : ℋ (Shot → Shot)) (q : ℋ Shot) (T Y : ℋ ℝ) : Prop where
  ok : Ev (∀ᶠ q' in 𝓝 q,
    Shot.read g s C (F q') = q'.1 ∧ (F q').2 = q'.2)
  uc : UCAt ⊤ F q
  jac (i) : K.g.Sym ⊤ (pd i (Shot.pt g s ∘ F)) q (Shot.rates T Y) 1
  cov : K.g.Sym ⊤ (fun r => (Shot.pose g s (F r)).2) q (Shot.rates T Y) 1
  metric : K.g.Sym ⊤ (g ∘ Shot.pt g s ∘ F) q (Shot.rates T Y) 1
  par : K.g.Sym ⊤ (Shot.par g s ∘ F) q (Shot.rates T Y) 1

/-- At target `t`: clock power-close, increasing with subpower speed
and reciprocal, and sharp estimates at that clock. -/
structure Bright
    (g : ℋ Field) (C : ℋ (X 4 → ℝ)) (s t : ℋ ℝ) (z : ℋ Pose)
    (T Y : ℋ ℝ) : Prop extends Traces g s t z where
  clock : ¬ K.Lo 0 (Shot.read g s C (t, z) - t)
  pos : Ev (0 < pd (.inl ()) (Shot.read g s C) (t, z))
  rate : K.Mag 0 (pd (.inl ()) (Shot.read g s C) (t, z))
  read : UCAt ⊤ (Shot.read g s C) (t, z)
  pose : UCAt ⊤ (Shot.pose g s) (t, z)
  germ : ∃ (F : ℋ (Shot → Shot)) (q : ℋ Shot),
    Ev (F q = (t, z)) ∧ Resection g C s F q T Y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
