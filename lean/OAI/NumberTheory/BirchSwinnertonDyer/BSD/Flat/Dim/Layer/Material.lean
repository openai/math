module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Layout

/-!
## Motif material for both stages (interface)

We take the two motifs up to macroscopic size by micro repetitions.
Each gives a palette, indexed by the brief labels. A palette entry
(`Panel`) consists of

* a wire network (the approximation term),
* a stamp for the correction degrees and power-of-two scaling.

To represent a wire network, we use a masked convention. Cables have
a fixed lane set; some lanes are active. Demand ends give words;
supply cable gets one word, duplicated to its two ends.

* The ideal wire predicate on a demand is that its words coincide
  and are canonical (inactive bits zero).
* Supply gate at source requires canonical; target gate ignores
  inactive bits (so masked delivery is fine).

`Material` packages the two macro palettes, batch and cost properties
and their low-cost evaluation. Also choice of tile profile, to
ensure the stage two demand covers stage one direction width.
-/

set_option synthInstance.maxSize 4096

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
noncomputable section

open Classical in
/-- Scalar indicator (as a digit). -/
def test (P : Prop) : ℚ := if P then 1 else 0

theorem test_pos {P : Prop} (h : P) : test P = 1 := _root_.ite_eq_left h

theorem test_neg {P : Prop} (h : ¬P) : test P = 0 := _root_.ite_eq_right h

@[simp] theorem test_true : test True = 1 := test_pos trivial
@[simp] theorem test_false : test False = 0 := test_neg not_false

theorem test_dig (P : Prop) : Dig (test P) := by unfold test; split <;> simp

theorem test_ne {P : Prop} : test P ≠ 0 ↔ P := by by_cases h : P <;> simp [h]

theorem test_and (P Q : Prop) : test (P ∧ Q) = test P * test Q := by
  by_cases h : P <;> simp [h]

theorem test_all {I : Type} [Fintype I] (P : I → Prop) :
    test (∀ i, P i) = ∏ i, test (P i) := by
  by_cases h : ∀ i, P i
  · simp [h]
  rw [test_neg h]
  obtain ⟨i,k⟩ := not_forall.mp h
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (test_neg k)).symm

variable {I P D S : Type}

/-- Ends of cables indexed D, lane set I. -/
abbrev Ports (I D : Type) := D → Bool → I → Bool

/-- Duplicate words for supply inputs. -/
def both (y : S → I → Bool) : Ports I S := fun j _ ↦ y j

/-- A single cable good. -/
def Tied (m : I → Bool) (x : Bool → I → Bool) : Prop :=
  x false = x true ∧ Canon m (x false)

/-- Wire predicate. -/
def wires (m : D → I → Bool) (x : Ports I D) : ℚ :=
  test (∀ i, Tied (m i) (x i))

/-- One palette entry. -/
structure Panel (I : Type) (dem : D → Bool → P) (sup : S → Bool → P) where
  mask : S → I → Bool
  gate : P → Ports I D → Ports I S → ℚ
  dig (p x y) : Dig (gate p x y)
  canonical {x y} (j) : gate (sup j false) x y ≠ 0 → Canon (mask j) (y j false)
  loc {p x x' y y'} :
    (∀ i b, dem i b = p → x i b = x' i b) →
    (∀ j, sup j false = p → y j false = y' j false) →
    (∀ j, sup j true = p →
      restrict (mask j) (y j true) = restrict (mask j) (y' j true)) →
    gate p x y = gate p x' y'
  stamp : Stamp Bool

variable {dem : D → Bool → P} {sup : S → Bool → P}

namespace Panel

variable (a : Panel I dem sup)

/-- Cable widths. -/
def width [Fintype I] (j) := pop (a.mask j)

variable [Fintype P]

/-- Product of gate factors. -/
def run (x y) := ∏ p, a.gate p x y

theorem dig_run (x y) : Dig (a.run x y) :=
  Dig.prod fun p ↦ a.dig p x y

theorem canonical_run {x y} (h : a.run x y ≠ 0) (j) :
    Canon (a.mask j) (y j false) :=
  a.canonical j (fun z ↦ h (Finset.prod_eq_zero (Finset.mem_univ _) z))

/-- Sum out supply. -/
def eval [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] (x) :=
  ∑ y, a.run x (both y)

end Panel

/-- Palette value polynomial. -/
def palette [Fintype P] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {J : Type} [Fintype J] (a : J → Panel I dem sup) (x : Ports I D) : Charged Bool :=
  ∑ j, (a j).stamp.term * sc ((a j).eval x)

/-- In a given signal setting a panel is affordable: masks and stamp
can be computed, and given ports, a gate digit can be computed. -/
structure Computes {Ω : Type} (Γ : Info Ω) (a : Ω → Panel I dem sup) (cost : ℕ) : Prop where
  mask : Pay Γ cost (fun ω ↦ (a ω).mask)
  stamp : Pay Γ cost (fun ω ↦ (a ω).stamp)
  gate (p : P) {x y} :
    Pay Γ 0 x → Pay Γ 0 y → Pay Γ cost (fun ω ↦ signBits ((a ω).gate p (x ω) (y ω)))

namespace Stamp

variable {C : Type}

/-- Total charge. -/
def charge [Fintype C] (t : Stamp C) := ∑ i, t.f i

theorem charge_sum [Fintype C] [Fintype I] (t : I → Stamp C) :
    charge (∑ i, t i) = ∑ i, (t i).charge := by
  simp only [charge, f, Finset.sum_apply]
  rw [Finset.sum_comm]

theorem charge_zip [Fintype C] (u v : Stamp C) :
    (u.zip v).charge = u.charge + v.charge := by
  simp [charge, Fintype.sum_prod_type, f, zip, add_comm]

theorem exponent_le {t : Stamp C} {n : ℕ} (h : ∀ i, t i ≤ n) :
    t.exponent.natAbs ≤ n := by
  have hp : t.pos ≤ n := h _
  have hn : t.neg ≤ n := h _
  unfold exponent
  omega

end Stamp

namespace Kit
open Motif

variable (s : Kit)

abbrev Rep := Fin s.reps

def cap := s.B^2*s.e

abbrev Slice := Fin s.cap

/-- Active band: first n bits per micro, up to capacity. -/
def band (n : ℕ) : s.Word := fun z ↦ decide (z.2.val < n)

theorem pop_band {n} (h : n ≤ s.cap) :
    pop (s.band n) = s.reps*n := by
  rw [pop_prod]
  have w (i : s.Rep) : pop (fun j ↦ s.band n (i,j)) = n :=
    pop_initial (Equiv.refl s.Slice) h
  simp [w]

/-- Demand masks. -/
def m₁ (i) := s.band (s.F.w₁ s.u i)
def m₂ (c) (i) := s.band (s.F.w₂ c s.u i)

theorem w₁_le : ∀ i, s.F.w₁ s.u i ≤ s.cap := by
  rintro (_|_) <;> rw [Frame.w₁] <;> kit_bounds s (unfold := [cap])

theorem w₂_le (c) : ∀ i, s.F.w₂ c s.u i ≤ s.cap := by
  rintro ⟨j, x|d⟩ <;> rw [Frame.w₂]
  · kit_bounds s (unfold := [cap])
  · kit_bounds s (unfold := [cap]) [s.F.wt_le c d]

abbrev Single := Panel s.Z (dem₁ (k := s.k)) sup₁
abbrev Long := Panel s.Z (dem₂ (k := s.k) (L := s.F.L)) sup₂

abbrev Pins₁ := Ports s.Z (Demand₁ s.k)
abbrev Pins₂ := Ports s.Z (Demand₂ s.k s.F.L)

def work := s.n^50*s.p

/-- Palettes for tile and path. -/
structure Material where
  one : s.Label → s.Single
  two : s.Color → s.Label → s.Long
  key : s.Label → s.F.Profile
  accurate₁ :
    Accurate s.D s.A s.p (s.B^1010) (wires s.m₁) (palette one)
  accurate₂ :
    Accurate s.D s.A s.p (2 * late s.B s.R₁)
      (fun p : s.Color × s.Pins₂ ↦ wires (s.m₂ p.1) p.2)
      (fun p ↦ palette (two p.1) p.2)
  price₁ (l) :
    s.F.cost₁ (one l).width ≤
      s.F.b₁ * s.p + s.F.C * (one l).stamp.charge
  price₂ (c l) :
    s.F.cost₂ (two c l).width ≤
      s.F.b₂ * s.F.L * s.p + s.F.C * (two c l).stamp.charge +
        (if c = none then (s.F.C : ℝ)*s.p else 0)
  cover (l c) : c = none ∨ c = some (key l) →
    ∀ j d, (one l).width (.inr d) ≤ pop (s.m₂ c (j, .inr d))
  bound₁ (l i) : (one l).stamp i ≤ (s.R₁^3+1)*s.p
  bound₂ (c l i) : (two c l).stamp i ≤ (s.R₂^3+1)*s.p
  compute₁ {Ω : Type} {Γ : Info Ω} {l} :
    Pay Γ 0 l → Computes Γ (fun ω ↦ one (l ω)) s.work
  compute₂ {Ω : Type} {Γ : Info Ω} {c l} :
    Pay Γ 0 c → Pay Γ 0 l → Computes Γ (fun ω ↦ two (c ω) (l ω)) s.work
  pay_key {Ω : Type} {Γ : Info Ω} {l} :
    Pay Γ 0 l → Pay Γ (s.n^60*s.p) (fun ω ↦ key (l ω))

open Fintype (card)

theorem card_Dir : card (Dir s.k) = s.k * 2 := by simp [Dir]

theorem card_Vert : card (Vert s.k) = card (Level s.k)^2 := by simp [Vert,pow_two]

theorem card_Link : card (Link s.k) = 2*card (Vert s.k)+card (Level s.k) := by simp [Link]

theorem thinWord : Thin (s.B^2 * s.p) s.Word :=
  (thinBits s.Z).mono s.card_Z.le

/-- Crude size caps. -/
theorem card_bounds :
    card (Dir s.k) ≤ s.B^8 ∧
    card (Vert s.k) ≤ s.B^8 ∧
    card (Link s.k) ≤ s.B^8 ∧
    card (CatIdx s.k) ≤ s.B^8 ∧
    card (Party₁ s.k) ≤ s.B^8 ∧
    card (Party₂ s.k s.F.L) ≤ s.B^8 ∧
    card (Demand₁ s.k) ≤ s.B^8 ∧
    card (Supply₁ s.k) ≤ s.B^8 ∧
    card (Demand₂ s.k s.F.L) ≤ s.B^8 ∧
    card (Supply₂ s.k s.F.L) ≤ s.B^8 := by
  simp [Party₂,Party₁,Demand₁,Demand₂,Supply₁,Supply₂,Dir,Vert,Link,CatIdx]
  repeat' apply And.intro
  all_goals trop only [s.big,s.k_le,s.L_le,s.level_le]

theorem card_std :
    card s.Phase = s.F.L ∧
    card s.Stripe = s.stripes ∧
    card s.Rep = s.reps ∧
    card s.Raw = s.N ∧
    card s.Slice = s.cap ∧
    card Bool = 2 :=
  ⟨Fintype.card_fin _,Fintype.card_fin _,Fintype.card_fin _,
   Fintype.card_fin _,Fintype.card_fin _,Fintype.card_bool⟩

/-- Like `kit_bounds`, with more size bounds. -/
syntax "lane_cost " term:max (" (" &"unfold" " := " "[" ident,* "]" ")")?
    (" [" term,* "]")? : tactic

macro_rules
| `(tactic| lane_cost $s $[(unfold := [$us,*])]? $[[$facts,*]]?) => do
  let us := us.map (·.getElems) |>.getD #[]
  let ts := facts.map (·.getElems) |>.getD #[]
  `(tactic| kit_bounds $s (unfold := [cap,work,wide,lanes,$us,*])
    [card_std $s, card_Grid $s, card_Color $s, card_Z $s,
     card_Dir $s, card_Vert $s, card_Link $s, card_bounds $s, $ts,*])

end Kit
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
