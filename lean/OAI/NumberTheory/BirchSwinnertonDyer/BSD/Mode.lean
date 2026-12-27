module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.SimpleFunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Basic

/-!
# Seat readout modes and clock

We vary the time read at the seat; this file supplies the parameter.
We also need to adjoin invariant operators (the time events themselves,
and the Witt scalars). The convenience algebra for them is simple
functions. We give its universal property below.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.MeasureTheory MeasureTheory Set

namespace BSD.P3
open Common.Hodge

/-- A setting of the seat readout clock.
`time` takes the *actual* seat time to the time displayed in the readout. -/
structure SeatMode (p : Nat.Primes) where
  time : ℝ → ℝ
  measurable : Measurable time
  bound : (Ico 0 (Phase.period p)).MapsTo time (Ico 0 (Phase.period p))

variable {p : Nat.Primes}

/-- Read the actual seat time. -/
def SeatMode.absolute : SeatMode p :=
  ⟨id, measurable_id, mapsTo_id _⟩

/-- Only read the seat place; time fixed to zero. -/
def SeatMode.relative : SeatMode p :=
  ⟨fun _ => 0, measurable_const, fun _ _ => ⟨le_rfl, Phase.period_pos _⟩⟩

/-- Actual time-events and Witt action at the seat. -/
abbrev SeatTone (p : Nat.Primes) := SimpleFunc ℝ (AInf p)

end BSD.P3

namespace BSD.SharedCat.Events

variable {X A R : Type*} [MeasurableSpace X] [Ring A] [Ring R]

/-- The tautological events in the simple function ring. -/
def taut (X A : Type*) [MeasurableSpace X] [Ring A] : Events X (SimpleFunc X A) :=
  ofMeasurable (fun s _ => (1 : SimpleFunc X A).restrict s)
    (by simp)
    (by
      intro s hs
      ext x
      by_cases hx : x ∈ s <;>
        simp [SimpleFunc.restrict_apply _ hs, SimpleFunc.restrict_apply _ hs.compl, hx])
    (by
      intro s t hs ht
      ext x
      by_cases hx : x ∈ s <;> by_cases kx : x ∈ t <;>
        simp [SimpleFunc.restrict_apply _ hs, SimpleFunc.restrict_apply _ ht,
          SimpleFunc.restrict_apply _ (hs.inter ht), hx, kx, indicator])

open Classical in
theorem taut_apply {s : Set X} (hs : MeasurableSet s) (x : X) :
    taut X A s x = if x ∈ s then 1 else 0 := by
  rw [taut, ofMeasurable_apply _ _ _ _ hs]
  simp [SimpleFunc.restrict_apply _ hs, indicator]

variable (E : Events X R) (φ : A →+* R)

theorem eq_of_fibers {Y : Type*} (g : SimpleFunc X Y) {x y : R}
    (h : ∀ i ∈ g.range, x * E (g ⁻¹' {i}) = y * E (g ⁻¹' {i})) :
    x = y := by
  have d : (g.range : Set Y).PairwiseDisjoint fun i => g ⁻¹' {i} := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ ha hb => hij (Eq.trans (Eq.symm ha) hb)
  have u := E.biUnion_finset g.range (fun i _ => g.measurableSet_fiber i) d
  rw [show (⋃ i ∈ g.range, g ⁻¹' {i}) = Set.univ from by ext; simp, E.univ] at u
  rw [← mul_one x, ← mul_one y, u, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h

private def piece (g : SimpleFunc X A) := ∑ i ∈ g.range, φ i * E (g ⁻¹' {i})

private theorem at_piece (g : SimpleFunc X A) {s : Set X} (a : A) (h : ∀ x ∈ s, g x = a) :
    E.piece φ g * E s = φ a * E s := by
  obtain rfl|⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp
  have ha : a ∈ g.range := SimpleFunc.mem_range.mpr ⟨x, h x hx⟩
  rw [piece, Finset.sum_mul, Finset.sum_eq_single_of_mem a ha, mul_assoc,
    E.mul_of_subset' (show s ⊆ g ⁻¹' {a} from h) (g.measurableSet_fiber a)]
  intro b _ hba
  have d : Disjoint (g ⁻¹' {b}) s :=
    disjoint_left.mpr fun y hy ky => hba ((show g y = b from hy).symm.trans (h y ky))
  rw [mul_assoc, E.mul_of_disjoint d, mul_zero]

private theorem piece_const (a : A) : E.piece φ (SimpleFunc.const _ a) = φ a := by
  simpa using E.at_piece φ (SimpleFunc.const _ a) (s := Set.univ) a (fun _ _ => rfl)

omit [Ring A] in
private theorem eq_pair (f g : SimpleFunc X A) {x y : R}
    (h : ∀ a b s, (∀ x ∈ s, f x = a) → (∀ x ∈ s, g x = b) → x * E s = y * E s) :
    x = y := by
  refine E.eq_of_fibers (f.pair g) ?_
  rintro ⟨a, b⟩ _
  exact h a b _ (fun _ hx => congrArg Prod.fst hx) (fun _ hx => congrArg Prod.snd hx)

/-- The joint action from events and scalars. -/
@[no_expose] def onSimple (h : ∀ a, E.CommutesWith (φ a)) : SimpleFunc X A →+* R where
  toFun := E.piece φ
  map_zero' := (E.piece_const φ 0).trans (map_zero φ)
  map_one' := (E.piece_const φ 1).trans (map_one φ)
  map_add' f g := E.eq_pair f g fun a b s hf hg => by
    rw [add_mul, E.at_piece φ f a hf, E.at_piece φ g b hg,
      E.at_piece φ (f + g) (a + b) (fun x hx => by simp [hf x hx, hg x hx]), map_add, add_mul]
  map_mul' f g := E.eq_pair f g fun a b s hf hg => by
    rw [mul_assoc, E.at_piece φ g b hg, ← (h b s).eq, ← mul_assoc,
      E.at_piece φ f a hf, mul_assoc, (h b s).eq, ← mul_assoc,
      E.at_piece φ (f * g) (a * b) (fun x hx => by simp [hf x hx, hg x hx]), map_mul]

variable (h : ∀ a, E.CommutesWith (φ a))

theorem onSimple_const (a : A) :
    E.onSimple φ h (SimpleFunc.const _ a) = φ a :=
  E.piece_const φ a

theorem onSimple_taut (s : Set X) : E.onSimple φ h (taut X A s) = E s := by
  by_cases hs : MeasurableSet s
  · let g := taut X A s
    have p := E.at_piece φ g (s := s) 1 (fun x hx => by simp [g, taut_apply hs, hx])
    have n := E.at_piece φ g (s := sᶜ) 0 (fun x hx => by simp [g, taut_apply hs, show x ∉ s from hx])
    rw [E.compl hs, mul_sub, mul_one, p, map_zero, zero_mul, map_one, one_mul, sub_eq_zero] at n
    exact n
  · rw [not_measurable _ hs, map_zero, not_measurable _ hs]

/-- Generation by scalars and events. -/
theorem simple_induction {P : SimpleFunc X A → Prop}
    (scalar : ∀ a, P (SimpleFunc.const _ a))
    (event : ∀ s, P (taut X A s))
    (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ x y, P x → P y → P (x * y)) (f : SimpleFunc X A) : P f := by
  induction f using SimpleFunc.induction with
  | @const a s hs =>
    convert mul _ _ (scalar a) (event s) using 1
    ext x
    by_cases hx : x ∈ s <;> simp [SimpleFunc.piecewise_apply, hx, taut_apply hs]
  | add _ hf hg => exact add _ _ hf hg

end BSD.SharedCat.Events

end OAI.NumberTheory.BirchSwinnertonDyer
