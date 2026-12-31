module

public import OAI.CategoryTheory.Langlands.Slicing.Grid.Echo

/-!
# Echoes on a deck
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open MeasureTheory Set Filter Topology
open scoped symmDiff

variable {I : Type*} {E : Type*}

structure Deck (I E : Type*) where
  grid : I → Grid
  hear : E → Filter I
  fine (e) : Tendsto (fun i => (grid i).width) (hear e) (𝓝 0)

namespace Deck
variable (d : Deck I E)

abbrev Card := ∀ i, Set (d.grid i).Cell

def event (B : Set ℝ) : d.Card := fun i => (d.grid i).echo B

def front (z : I → ℝ) : d.Card := fun i => (d.grid i).front (z i)

def fraction (s : d.Card) (i) := (d.grid i).fraction (s i)

def Shows (e : E) (s : d.Card) (B : Set ℝ) : Prop :=
  Tendsto (fun i => (d.grid i).error (s i) B) (d.hear e) (𝓝 0)

variable (e : E)

lemma event_shows {B} (h : MeasurableSet B) : d.Shows e (d.event B) B := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ h => .of_forall (fun _ => h.trans_le measureReal_nonneg)
  · intro ε hε
    obtain ⟨δ,p,u⟩ := Grid.accurate h hε
    exact ((d.fine e).eventually (gt_mem_nhds p)).mono fun _ he =>
      u _ (le_of_lt he)

lemma front_shows {z y} (h : Tendsto z (d.hear e) (𝓝 y)) :
    d.Shows e (d.front z) (Iic y) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun _ => Grid.err_front _ _ _) ?_
  simpa using ((h.sub_const y).abs.const_mul 2).add (d.fine e)

lemma top : d.Shows e ⊤ univ := by
  simpa only [Shows, Pi.top_apply, top_eq_univ, Grid.err_univ] using
    (tendsto_const_nhds : Tendsto (fun _ => (0 : ℝ)) (d.hear e) (𝓝 0))

variable {d e} {s t : d.Card} {B C : Set ℝ}

lemma Shows.compl (h : d.Shows e s B) : d.Shows e sᶜ Bᶜ := by
  unfold Shows
  simp only [Pi.compl_apply, Grid.err_compl]
  exact h

lemma Shows.inf (h : d.Shows e s B) (k : d.Shows e t C) :
    d.Shows e (s ⊓ t) (B ∩ C) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun _ => Grid.err_inter _ _ _ _ _) ?_
  simpa using Tendsto.add h k

lemma Shows.fraction (h : d.Shows e s B) :
    Tendsto (d.fraction s) (d.hear e) (𝓝 (area.real B)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro i
  rw [Real.dist_eq]
  exact Grid.err_close _ _ _

end Deck

end OAI.CategoryTheory.Langlands.Slicing
