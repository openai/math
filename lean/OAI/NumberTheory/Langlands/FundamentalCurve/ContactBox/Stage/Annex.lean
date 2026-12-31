module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Negative.Screen

/-!
# Chip augmentation of negative
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K]
    [BorelSpace K] [IsTopologicalGroup K]
    {I C D : Type}

structure Annex (X : Stage K I C) (Y : Stage K I D) (g : C ↪ D)
    extends X.Pad Y (.refl _) g 1 where
  free (x) {y} (hy : Y.Built ∅ (Set.range g)ᶜ y) :
    rk (y ⊓ map x) = rk y * rk x

namespace Negative

variable {X : ℕ → Stage K I C} {Y : ℕ → Stage K I D} {U : UFrame ℕ}
    (P : Negative U X) (Q : Negative U Y)
    {g : C ↪ D} (h : ∀ n, (X n).Annex (Y n) g)

def raise : P.Lift Q where
  f n := (h n).map.toLatticeHom
  scale := 1
  comm n x y := by
    change 1 * gap ((h n).map _) ((h n).map _) = _
    rw [one_mul, one_mul, one_mul, gap, ← map_inf, (h n).rank, (h n).rank]; rfl

def annex : P.wall.Annex Q.wall g where
  map :=
    { __ := (P.raise Q h).lift
      map_top' := by
        change (P.raise Q h).lift ⊤ = (⊤ : Q.L)
        rw [P.top_cls,Q.top_cls,Roll.Lift.lift_cls]
        exact congrArg _ (funext fun n => map_top (h n).map)
      map_bot' := by
        change (P.raise Q h).lift ⊥ = (⊥ : Q.L)
        rw [P.bot_cls,Q.bot_cls,Roll.Lift.lift_cls]
        exact congrArg _ (funext fun n => map_bot (h n).map) }
  lit k := by
    change (P.raise Q h).lift (P.cls _) = Q.cls _
    rw [Roll.Lift.lift_cls]
    exact congrArg _ (funext fun n => (h n).lit _)
  rank x := by
    obtain ⟨x,rfl⟩ := P.onto x
    change rk ((P.raise Q h).lift (P.cls _)) = rk (P.cls x)
    rw [Roll.Lift.lift_cls]
    exact tendsto_nhds_unique ((Q.cast.rank _).congr fun n => (h n).rank _) (P.cast.rank _)
  free x y hy := by
    obtain ⟨x,rfl⟩ := P.onto x
    obtain ⟨a,ha,rfl⟩ := hy.script
    rw [Q.cast.reads]
    change rk (Q.cls _ ⊓ (P.raise Q h).lift (P.cls x)) = rk (Q.cls _) * rk (P.cls x)
    rw [Roll.Lift.lift_cls,Q.inf_cls]
    exact tendsto_nhds_unique
      ((Q.cast.rank _).congr fun n => (h n).free _ ((Y n).built_read ha))
      ((Q.cast.rank _).mul (P.cast.rank _))

end Negative
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage
