module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Tenant
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-! Exact invariance at a retagged guest. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
open LatticeModifications FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

lemma path_touch {a : S.QuakeShape} {u v : S.clock.Panel → StringTag p}
    {x : (a.play l u).Pair} {y : (a.play l v).Pair}
    (kin : l.Kinematics) (xy : Touch ⊥ x y)
    (like : ∀ i, Associated (u i).α (v i).α)
    (s) {d : S.Dial} (hd : d.Sorted p a s) (o b j) :
    (((x.site s).offset o).path d b j).Fully (((y.site s).offset o).path d b j) 1 := by
  intro r₀
  let r := max r₀ 1
  have rp : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨D₀,hD⟩ := (Set.finite_range (fun i => r * Real.exp j * S.clock.speed d.color i)).bddAbove
  let D := max D₀ 1
  have pos : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  let X := (x.site s).offset o
  let Y := (y.site s).offset o
  have near : X.plate.Near Y.plate (fun _ => D) :=
    (xy.mono bot_le).plate_near pos (.of_assoc like)
      ((a.play l u).presents_plate _ _) ((a.play l v).presents_plate _ _)
  refine (kin.near X.realized Y.realized ?_ hd rp near ?_ b).mono (le_max_left _ _)
  · exact X.toAuto_base.trans ((congrArg _ xy.label).trans Y.toAuto_base.symm)
  · intro i
    exact le_trans (hD (Set.mem_range_self i)) (le_max_left _ _)
