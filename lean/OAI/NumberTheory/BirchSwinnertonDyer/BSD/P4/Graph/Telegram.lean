module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Roll

/-!
# Local augmentation interface

At each place we will have local coordinates on the Lie lane.
After using those to add the augmentation, we get a local paired
complex and its admissible parity fold; `Telex` records both,
on top of the **unaugmented** arithmetic lanes.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe u

namespace BSD.P4.Graph

open P3.Vol P3.Paired Probe Fold

variable {P : Probe.{u}} [P.Saturated]

section
variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]

/-- Two differentials over a slim arithmetic pair, on its realization in
the target of `F` and on its fold there, with compatibility. The intended
use is for a *local* augmentation. -/
structure Telex (F : Lat P ⥤ C) where
  x : Pair (Lat P) ℤ
  slim : Slim x
  loud : Blocks (fun n => F.obj (x.R n))
  coda : Blocks (fun i => F.obj (slim.rolls i))
  loud_ok : IsDiff loud
  coda_ok : IsDiff coda
  steps : Steps (slim.π.map F) loud coda

variable {F : Lat P ⥤ C}

abbrev Telex.wave (t : Telex F) : Pair C ℤ :=
  ⟨_, t.loud, t.loud_ok⟩

abbrev Telex.reply (t : Telex F) : Pair C (ZMod 2) :=
  ⟨_, t.coda, t.coda_ok⟩

@[instance_reducible]
def Telex.map (t : Telex F) (G : C ⥤ D) [G.Additive] : Telex (F ⋙ G) where
  x := t.x
  slim := t.slim
  loud := t.loud.map G
  coda := t.coda.map G
  loud_ok := t.loud_ok.map G
  coda_ok := t.coda_ok.map G
  steps := t.steps.map G

end

namespace Telex

variable {F : Lat P ⥤ P.RAb}

abbrev Heard (t : Telex F) : Prop :=
  t.wave.complex.Acyclic

abbrev Returned (t : Telex F) : Prop :=
  t.reply.complex.Acyclic

/-- Torsion shift of the fold (meaningful when acyclic). -/
def shift (t : Telex F) : ℝ :=
  (haarDet P).rel t.reply

end Telex

abbrev Inland (P : Probe.{u}) [P.Saturated] (p : Nat.Primes) :=
  Telex (Lat.adicFunctor P p)

abbrev Flection (P : Probe.{u}) [P.Saturated] :=
  ∀ p, Inland P p

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
