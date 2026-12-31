module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkySamples

/-!
# Profiles with virtual shifts

A finite formal sum of profiles, indexed by real numbers (`slots`). Its
realization translates each slot by that slot times a common spacing, before
adding. This organizes sparse translate arguments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Multiplicative
open scoped Analysis.Langlands.Frobenius Matrix Real Topology ContDiff

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

abbrev Virtual (G : Type*) [TopologicalSpace G] [MeasurableSpace G] := ℝ →₀ Profile G

variable {x y z : Virtual G}

def slot (d : ℝ) : Profile G →+ Virtual G := Finsupp.singleAddHom d

@[elab_as_elim] lemma via_slots (x : Virtual G) {P : Virtual G → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (single : ∀ d ∈ x.support, P (slot d (x d))) :
    P x := by
  rw [← x.sum_single]
  exact Finset.sum_induction _ P add zero single

lemma slot_apply (d) (f : Profile G) (e) :
    slot d f e = if d=e then f else 0 :=
  Finsupp.single_apply

lemma eq_of_mem_slot {f : Profile G} {d e} (he : e ∈ (slot d f).support) : d=e := by
  by_contra h
  simp [slot_apply, h] at he

variable [Group G]

def Shiny (x : Virtual G) := ∀ d, Bright (x d)

lemma Shiny.zero : Shiny (0:Virtual G) := fun _ ↦ Bright.zero

lemma Shiny.add (hx : Shiny x) (hy : Shiny y) : Shiny (x+y) :=
  fun d ↦ (hx d).add (hy d)

lemma Shiny.sum {ι : Type*} {s : Finset ι} {x : ι → Virtual G} (h : ∀ i ∈ s, Shiny (x i)) :
    Shiny (∑ i ∈ s, x i) :=
  Finset.sum_induction _ Shiny (fun _ _ ↦ add) zero h

lemma Bright.slot_shiny {f : Profile G} (hf : Bright f) (d) : Shiny (slot d f) := by
  intro e
  rw [slot_apply]
  split
  · exact hf
  · exact Bright.zero

lemma Shiny.erase (hx : Shiny x) (d) : Shiny (x.erase d) := by
  intro e
  rw [Finsupp.erase_apply]
  split
  · exact Bright.zero
  · exact hx e

variable [IsTopologicalGroup G] [BorelSpace G]

def realize (r : ℝ) : Virtual G →+ Profile G :=
  Finsupp.liftAddHom fun d ↦ roll (d*r)

@[simp] lemma realize_slot (r d) (f : Profile G) : realize r (slot d f) = roll (d*r) f :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma Shiny.realized (hx : Shiny x) (r) : Bright (realize r x) := by
  refine via_slots x ?_ ?_ ?_
  · rw [map_zero]; exact Bright.zero
  · intro a b i j
    rw [map_add]; exact i.add j
  · intro d _
    rw [realize_slot]; exact (hx d).rolled _

variable [CompactSpace G] [SecondCountableTopology G]

/-- Slotwise convolution with slot indices adding. -/
def fuse : Virtual G →+ Virtual G →+ Virtual G :=
  Finsupp.liftAddHom fun d ↦
    (Finsupp.liftAddHom fun e ↦
      ((AddMonoidHom.compHom (slot (d+e))).comp stir).flip).flip

@[simp] lemma fuse_slot (d e) (f g : Profile G) :
    fuse (slot d f) (slot e g) = slot (d+e) (stir f g) := by
  change fuse (Finsupp.single _ _) (Finsupp.single _ _) = _
  rw [fuse, Finsupp.liftAddHom_apply_single, AddMonoidHom.flip_apply,
    Finsupp.liftAddHom_apply_single]; rfl

lemma fuse_zero_left (y : Virtual G) : fuse 0 y = 0 := by rw [map_zero]; rfl

lemma fuse_add_left (x y z : Virtual G) : fuse (x+y) z = fuse x z + fuse y z := by
  rw [map_add]; rfl

lemma realize_fuse (r) (x y : Virtual G) :
    realize r (fuse x y) = stir (realize r x) (realize r y) := by
  refine via_slots x ?_ ?_ ?_
  · simp
  · intro a b i j; simp [i, j]
  · intro d _
    refine via_slots y ?_ ?_ ?_
    · simp
    · intro a b i j; simp [i, j]
    · intro e _; simp [add_mul, stir_roll]

lemma fuse_via_slots (x y : Virtual G) {P : Virtual G → Prop}
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (single : ∀ d ∈ x.support, ∀ e ∈ y.support, P (slot (d+e) (stir (x d) (y e)))) :
    P (fuse x y) := by
  refine via_slots x ?_ ?_ ?_
  · rw [fuse_zero_left]; exact zero
  · intro a b i j
    rw [fuse_add_left]
    exact add _ _ i j
  · intro d hd
    refine via_slots y ?_ ?_ ?_
    · rw [map_zero]; exact zero
    · intro a b i j
      rw [map_add]; exact add _ _ i j
    · intro e he
      rw [fuse_slot]
      exact single d hd e he

lemma Shiny.fuse_right [T2Space G] (hx : Shiny x) (y) : Shiny (fuse x y) :=
  fuse_via_slots x y zero (fun _ _ ↦ add) fun d _ _ _ ↦ ((hx d).stir_left _).slot_shiny _

lemma fuse_support {t} (ht : t ∈ (fuse x y).support) :
    ∃ d ∈ x.support, ∃ e ∈ y.support, d+e=t := by
  by_contra! h
  refine (Finsupp.mem_support_iff.mp ht) (fuse_via_slots x y (P := fun z ↦ z t = 0) rfl
    (by simp +contextual) (fun d hd e he ↦ ?_))
  simp [slot_apply, h d hd e he]

lemma fuse_sum_left {ι : Type*} (s : Finset ι) (x : ι → Virtual G) (y) :
    fuse (∑ i ∈ s, x i) y = ∑ i ∈ s, fuse (x i) y :=
  map_sum (fuse.flip y) x s

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
