module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Geary

/-!
# Internal positive-branch solution operator

Solve the `flow` equation of `Geary` in powers; results in `Helm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false

public section
noncomputable section

open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise

@[expose] section
variable [Epoch]

/-- Standard interval for a launch. -/
def stage [Cur] (b : Birth) (t : ℝ) : Set ℝ :=
  Set.Icc (t - 3) (b.slot + 3)

/-- Slice restriction of the profile. -/
def berth (t : ℝ) (q : State) : X 3 → BranchVec :=
  fun x => q (X.cons t x)

/-- Flight region: a thick interval with initial time near its left end. -/
structure Reach (b : ℋ Birth) (I : ℋ (Set ℝ)) (t : ℋ ℝ) : Prop extends Sea b I where
  mem : Ev (t ∈ I)
  bound : Ev (I ⊆ Set.Icc (t - 3) (t + 3 * slotLag))

/-- Solved through all powers. -/
structure Cruise (b : ℋ Birth) (I : ℋ (Set ℝ)) (t : ℋ ℝ)
    (l : ℋ LF) (f : ℋ (X 3 → BranchVec)) (q : ℋ State) : Prop where
  roll : Rollable b I q
  eqn : Absent b I (flow b l q)
  start (x : ℋ (X 3)) : Ev (x ∈ b.parcel.box) → K.Negl (berth t q x - f x)

/-- Low input on arcs. -/
structure Trade (I : ℋ (Set ℝ)) (l : ℋ (ℝ → LF)) : Prop where
  bearing (s : ℋ ℝ) : K.Bd 0 s → Bearing I (l s)
  plots (t : ℋ ℝ) : Ev (t ∈ I) → ∀ x : ℋ (X 4), AxisBox t x →
    K.Plot .arc (fun s => l s (chart x))

/-- Leakage bound: upper blocks of the small generator symbol. -/
def Baffles (b : ℋ Birth) (I : ℋ (Set ℝ)) (l : ℋ LF) (m : ℝ) : Prop :=
  ∀ t : ℋ ℝ, Ev (t ∈ I) → ∀ x : ℋ (X 3), Ev (x ∈ b.parcel.box) →
    ∀ k : ℋ Net.Key, Ev (k ∈ b.parcel.band) →
    let M : ℋ (Matrix BIndex BIndex ℂ) := tailSym l (mode b t x k)
    K.Bd m (M.submatrix BIndex.c BIndex.y) ∧
    K.Bd m (M.submatrix BIndex.c BIndex.x) ∧
    K.Bd m (M.submatrix BIndex.y BIndex.x)

end

-- begin internal

private def Selects [Epoch]
    (F : ℋ (Birth → Set ℝ → ℝ → LF → (X 3 → BranchVec) → State)) : Prop :=
  ∀ (b : ℋ Birth) (I : ℋ (Set ℝ)) (t : ℋ ℝ) (l : ℋ LF)
    (f : ℋ (X 3 → BranchVec)) (q : ℋ State),
    Cruise b I t l f q → Roller b I 1e8 q → Cruise b I t l f (F b I t l f)

-- end internal

/-- Propagated normalized branch profile. An internal selection of an approximate
solution, for every problem which admits one at prescribed size. -/
def solve [Epoch] : ℋ (Birth → Set ℝ → ℝ → LF → (X 3 → BranchVec) → State) := /-impl-/
  @Classical.epsilon _ _ Selects

/-- Solver on the standard interval. -/
@[expose] def journey [Epoch] [Cur] (i : BID) (t : ℝ) (l : LF) (f : X 3 → BranchVec) : State :=
  solve (birth i) (stage (birth i) t) t l f

/-! ## Restriction -/

variable [Epoch] {b : ℋ Birth} {I J : ℋ (Set ℝ)} {l : ℋ LF} {r w : ℝ}

omit [Epoch] in
theorem Here.mono {y : ℋ (X 4)} (h : Here b I y) (s : Ev (I ⊆ J)) : Here b J y :=
  ⟨by evt [h.time, s] with ht s; exact s ht, h.box⟩

theorem Sea.restrict (h : Sea b I) (s : Ev (J ⊆ I)) (hw : Thick J fastT) :
    Sea b J :=
  ⟨h.shape, hw, fun ht => h.air (by evt [ht, s]; exact s ht)⟩

theorem Reach.restrict {t : ℋ ℝ} (h : Reach b I t) (s : Ev (J ⊆ I))
    (hw : Thick J fastT) (ht : Ev (t ∈ J)) : Reach b J t :=
  ⟨h.toSea.restrict s hw, ht, by evt [s, h.bound] with s hb; exact s.trans hb⟩

theorem Bearing.restrict (h : Bearing I l) (s : Ev (J ⊆ I)) : Bearing J l :=
  fun _ ht => h (by evt [ht, s]; exact s ht)

section
variable {E : Type} [Norm E] {f : ℋ (X 4 → E)}

omit [Epoch] in
theorem Sized.restrict (h : Sized b I r f) (s : Ev (J ⊆ I)) : Sized b J r f :=
  fun _ hy => h _ (hy.mono s)

theorem Budget.restrict (h : Budget b I w r f) (s : Ev (J ⊆ I)) : Budget b J w r f :=
  fun _ hy => h _ (hy.mono s)

omit [Epoch] in
theorem Absent.restrict (h : Absent b I f) (s : Ev (J ⊆ I)) : Absent b J f :=
  fun _ hy => h _ (hy.mono s)

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℋ (X 4 → E)}

theorem Roller.restrict (h : Roller b I r f) (s : Ev (J ⊆ I)) : Roller b J r f :=
  fun _ ht => h (by evt [ht, s]; exact s ht)

theorem Rollable.restrict (h : Rollable b I f) (s : Ev (J ⊆ I)) : Rollable b J f :=
  h.elim fun _ hf => ⟨_, hf.restrict s⟩

end

theorem Cruise.restrict {t : ℋ ℝ} {f : ℋ (X 3 → BranchVec)} {q : ℋ State}
    (h : Cruise b I t l f q) (s : Ev (J ⊆ I)) :
    Cruise b J t l f q :=
  ⟨h.roll.restrict s, h.eqn.restrict s, h.start⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
