module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Base
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CompactDefinition

/-!
# Wave trains

Lift compact-speed packet calculus to physical variables, including
the broad class with periodic profiles. Compare Paper II A15.3–4.
Here is the basic API with startup weights. The fields are complex;
the real form is that of physical fields (`star f = f`). Auxiliary
angles include one for tracking the nominal frequency shift.

Only the downstream wake needs genuinely new atoms. Through the
interaction region we still have ordinary compact-speed packet
representation and can propagate the startup charge conditions.
The physical field recovers its packets there; in particular this gives
a *canonical* local interpretation of weighted estimates.

`Train` at narrow width just means ordinary compact packet.
`TrainScale` adds pointwise size bounds and startup estimates.
`TrainBound` is the special case of a global bound.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

open Compact HarmonicTransfer.Frame

def Train.ordinary (w : Width) (f : PhysQ) : Prop :=
  ∃ g, CompactSym w g ∧ g.playQ = f

def Train.atoms : Set PhysQ := {f | ordinary .wide f ∨ Fat f}

def Train.space : Submodule 𝓒 PhysQ :=
  (Submodule.span 𝓒 atoms).topologicalClosure

def Train : Width → PhysQ → Prop
  | .narrow => Train.ordinary .narrow
  | .wide => fun f => f ∈ Train.space

/-- Where the ordinary packet representation is used. -/
def Train.front : Width → 𝓡 → Prop
  | .narrow, _ => True
  | .wide, z => ¬ ZRight ‖Bs‖ z

/-- A representation of a train on the front. -/
structure Train.Mirror (w : Width) (f : PhysQ) (g : Qpkt) : Prop where
  compact : CompactSym w g
  eq : ∀ x ∈ physQ.dom, front w (z x) → g.playQ x = f x

structure TrainScale (w : Width) (f : PhysQ) (u : Coord → Wt)
    (r : Coord → ℝ) : Prop where
  train : Train w f
  bound : ∀ x ∈ physQ.dom, ‖f x‖ ≤ r (deckQ.base x)
  over {g} : Train.Mirror w f g → ∀ x ∈ qSlab.dom, Train.front w (z x) →
    Packet.WAt g (u x) x (.const (r x))

abbrev TrainBound (w : Width) (f : PhysQ) (u : Coord → Wt) (C : ℝ) :=
  TrainScale w f u (fun _ => C)

variable {w : Width} {f : PhysQ} {u v : Coord → Wt} {r s : Coord → ℝ}
  {R S : ℝ}

theorem TrainScale.mono (hf : TrainScale w f u r) (h : ∀ x ∈ qSlab.dom, r x ≤ s x) :
    TrainScale w f u s where
  train := hf.train
  bound x hx := (hf.bound x hx).trans (h _ (deckQ.dom hx))
  over hm x hx hfront := (hf.over hm x hx hfront).mono ⟨h x hx, h x hx, h x hx⟩

theorem TrainScale.weight (hf : TrainScale w f u r) (h : u ≤ v) :
    TrainScale w f v r where
  train := hf.train
  bound := hf.bound
  over hm x hx hfront := (hf.over hm x hx hfront).mono_weight (h x)

theorem TrainBound.mono (hf : TrainBound w f u R) (h : R ≤ S) :
    TrainBound w f u S :=
  TrainScale.mono hf fun _ _ => h

theorem TrainBound.norm (hf : TrainBound w f u R) : ‖f‖ ≤ R := TrigonometricField.norm_le hf.bound

theorem TrainBound.nonneg (hf : TrainBound w f u R) : 0 ≤ R :=
  (norm_nonneg f).trans hf.norm

open Train

theorem CompactSym.mirror {p} (hp : CompactSym w p) : Mirror w p.playQ p :=
  ⟨hp, fun _ _ _ => rfl⟩

theorem CompactSym.train {p} (hp : CompactSym w p) : Train w p.playQ := by
  cases w
  · exact ⟨p, hp, rfl⟩
  · exact (Submodule.span 𝓒 atoms).le_topologicalClosure
      (Submodule.subset_span (.inl ⟨p, hp, rfl⟩))

theorem Fat.train (hf : Fat f) : Train .wide f :=
  (Submodule.span 𝓒 atoms).le_topologicalClosure (Submodule.subset_span (.inr hf))

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
