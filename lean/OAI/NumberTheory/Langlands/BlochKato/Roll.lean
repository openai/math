module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Job
public import OAI.NumberTheory.Langlands.BlochKato.Log
public import OAI.NumberTheory.Langlands.BlochKato.HSSlate
public import OAI.NumberTheory.Langlands.UltraRealization.Recovery

/-!
# Running jobs on logged plans
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit}
  {K : Kit F} {P : Plan K.remote A}

/-- Ultra-realization given by evaluation, uncentered. -/
def Cart.run (C : Cart F) (w : Place A) (h : Isometry (C.draw w)) :
    UltraRealization UFrame.omega (State C.X A) (fun _ => Score2 F.Generic) where
  scale _ := 1
  rep x _ := C.draw w x
  pos _ := one_pos
  tendsto_dist x y := by simp only [one_mul, h.dist_eq]; exact tendsto_const_nhds

/-- Slate snapshot for a logged plan. -/
def Kit.Snap.slate (S : K.Snap A) (L : P.Log) : Slate F P.L :=
  ⟨fun k => S.cast (L.cell k) P.rig⟩

@[simp] theorem Kit.Snap.slate_model (S : K.Snap A) (L : P.Log) (k) :
    (S.slate L).model k = S.cast (L.cell k) P.rig := rfl

end OAI.NumberTheory.Langlands.BlochKato
