module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Seats.Polish

/-!
# Removing all bins

Weave a patch on specified bins (every slot and the additional
argument) to get an unconditional patch.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Function (update)
open Air Mesh

variable {P Q : Type}

namespace Restore

open Seats
open Seats.Patch

def high := lax High
def free := lax any

def attire (z : Mask) (x : ℕ → Mask) : Masks
  | none => z
  | some i => x i

def naked : Masks := attire free (fun _ => high)

variable (μ : ℝ)

def clothed (s : Finset ℕ) (b : Bool) (l : ℕ) (j : ℕ → ℕ) : Masks :=
  attire (localBin μ (aisle b) false l)
    (fun i => if i ∈ s then localBin μ (aisle b) true (j i) else high)

variable (f : Bool → ℕ → Tile (P × ℕ)) (b : Bool) (l : ℕ)

/-! ## Slot bins -/

def spool (μ : ℝ) (b : Bool) : Shuttle P (P × ℕ) :=
  fun p D k _ x => ⟨_, .sum (Finset.range k)
    (fun j => .single (.keep (p,j) (slit μ D (aisle b) true j x)))⟩

def clothe (s t : Finset ℕ) (j : ℕ → ℕ) : Masks :=
  attire (localBin μ (aisle b) false l)
    (fun i => if i ∈ s \ t then localBin μ (aisle b) true (j i) else high)


lemma peel {s t i} (hi : i ∈ s) (ht : i ∉ t) (j k) :
    update (clothe μ b l s (insert i t) j) (some i)
      (localBin μ (aisle b) true k) =
      clothe μ b l s t (update j i k) := by
  funext a
  cases a with
  | none => simp [clothe, attire]
  | some d =>
    by_cases e : d=i <;> simp [clothe, attire,e,hi,ht]

def part (s t : Finset ℕ) (p : ℕ → P) (j) :=
  (f b l).part (spool μ b) s t (pair p j) p

lemma rev {s t i} (hi : i ∈ s) (ht : i ∉ t) (p j) :
    part μ f b l s (insert i t) p j =
      stitch Finset.range (fun k => part μ f b l s t p (update j i k)) (some i)
        (fun k D x => slit μ D (aisle b) true k x) := by
  funext D n w x z
  rw [part,Tile.pass _ _ hi ht,spool]
  dsimp [Combo.call]

  have e (k) : update (pair p j) i (p i,k) = pair p (update j i k) := by
    funext d
    by_cases h : d=i <;> simp [pair,h]
  simp_rw [e]
  rfl

variable {K : Regime} {p : ℕ → P} {d : ℕ}

lemma partial_patch
    (h : ∀ j, Patch K (clothed K.μ K.s b l j) d ((f b l).see K.s (pair p j)))
    {t} (ht : t ⊆ K.s) (j) :
    Patch K (clothe K.μ b l K.s t j) (d+t.card) (part K.μ f b l K.s t p j) := by
  induction t using Finset.induction generalizing j with
  | empty =>
    rw [part, Tile.start, Finset.card_empty, add_zero, clothe, Finset.sdiff_empty]
    exact h j
  | insert i t hi ih =>
    obtain ⟨hs,ht⟩ := Finset.insert_subset_iff.mp ht
    rw [Finset.card_insert_of_notMem hi, ← add_assoc, rev _ _ _ _ hs hi]
    refine bin (a := some i) hs (aisle b) true ?_ (fun k => ?_)
    · intro D x hand hx
      simp [clothe,attire] at hx
      rw [rung_high]; exact (hand.switch b).mpr hx
    · rw [peel _ _ _ hs hi]
      exact ih ht _


/-- Complete correction. -/
def repair : Tile P where
  raw D k w m z :=
    ∑ b : Bool, ∑ l ∈ Finset.range k,
      ((f b l).weave (spool μ b)).raw D k w m
        (slit μ D (aisle b) false l (cap D .bc (μ/2) b z))

lemma patch
    (h : ∀ b l j, Patch K (clothed K.μ K.s b l j) d ((f b l).see K.s (pair p j))) :
    Patch K naked (d+K.s.card+1+2) ((repair K.μ f).see K.s p) := by
  let low b := stitch Finset.range (fun l => ((f b l).weave (spool K.μ b)).see K.s p)
    none (fun l D x => slit K.μ D (aisle b) false l x)
  change Patch _ _ _ (stitch (fun _ => Finset.univ) low none
    (fun b D x => cap D .bc (K.μ/2) b x))
  refine cross (a := none) trivial fun b => bin (a := none) trivial (aisle b) false ?_ ?_
  · intro D x hand
    rw [Function.update_self,rung_low]
    exact id
  intro l
  have hp := partial_patch f b l (h b l) le_rfl 0
  rw [part,Tile.finish] at hp
  refine Eq.mp ?_ hp
  congr 1
  funext a
  cases a <;> simp [clothe,naked,attire]


/-! ## Final statement -/

/-- Restore a construction available on bins; ground is the baseline. -/
def restore (ground : Tile P) : Tile P :=
  ground + repair μ (fun b l => f b l - ground.pull Prod.fst)

structure Localized (K : Regime) (b : Bool) (l : ℕ) (j : ℕ → ℕ) (d : ℕ)
    (g : Loom) : Prop where
  solid : Solid K.s g
  display : Display K.μ K.s (fun i D => Bin K.μ D (aisle b) true (j i))
    (fun D => Bin K.μ D (aisle b) false l) d g
  agrees {c : Pixel} {f : ℕ → ℝ} {e} {x : ℕ → Air c.D} {z} :
    Row c.v K.s f e x z → K.hole (f,e) →
    (∀ i ∈ K.s, Bin K.μ c.D (aisle b) true (j i) (x i)) →
    Bin K.μ c.D (aisle b) false l z →
    c.eval g x z = c.eval K.base x z

structure Global (K : Regime) (d : ℕ) (g : Loom) : Prop where
  solid : Solid K.s g
  display : Perform K.μ K.s d g
  agrees {c : Pixel} {f : ℕ → ℝ} {e} {x : ℕ → Air c.D} {z} :
    Row c.v K.s f e x z → K.hole (f,e) → c.eval g x z = c.eval K.base x z


lemma Localized.patch {j g} (h : Localized K b l j d g) :
    Patch K (clothed K.μ K.s b l j) d (g-K.base) where
  solid := h.solid.sub K.solid
  hole := by
    intro c v x row k soft
    refine sub_eq_zero.mpr (h.agrees (c := c) row k ?_ (soft none trivial))
    intro i hi
    have := soft (some i) hi
    simp [clothed,attire,hi] at this
    exact this
  render := by
    rw [add_sub_cancel]
    refine h.display.via ?_ (fun _ _ _ => id)
    intro i hi D x _
    simp only [clothed,attire,hi,↓reduceIte]
    exact id

lemma complete {g} (h : Patch K naked d g) : Global K d (K.base+g) where
  solid := K.solid.add h.solid
  display := h.render
  agrees := by
    intro c f e x z row k
    have e' : c.eval g x z = 0 := h.hole (x := (x,z)) row k
      (fun a _ => by cases a <;> exact trivial)
    exact (congrArg (c.eval K.base x z + ·) e').trans (add_zero _)


theorem restore_global {ground : Tile P} (base : ground.see K.s p = K.base)
    (h : ∀ b l j, Localized K b l j d ((f b l).see K.s (pair p j))) :
    Global K (d+K.s.card+1+2) ((restore K.μ f ground).see K.s p) := by
  rw [restore,Tile.add_see,base]
  refine complete (patch _ ?_)
  intro b l j
  rw [Tile.sub_see,Tile.pull_see,show Prod.fst ∘ pair p j = p from rfl,base]
  exact Localized.patch b l (h b l j)

end Restore

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
