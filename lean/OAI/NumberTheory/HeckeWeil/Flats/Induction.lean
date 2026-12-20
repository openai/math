module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.FeedbackAPI
public import OAI.NumberTheory.HeckeWeil.Flats.Goal

/-!
Inductive assembly of Euclidean flats (adapting ROB).
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Euc

theorem step [Press.FeedbackAPI] [SpeedAPI] [DiagonalAPI] [BarrierAPI]
    (k : ℕ) (hk : 2 ≤ k) (flat : Flat k) : Flat (k + 1) := by
  by_contra no
  have kpos : 1 ≤ k := by omega
  have h := Press.FeedbackAPI.feedback k kpos no
  have s := SpeedAPI.speed k hk no
  have d := DiagonalAPI.diagonal k hk
  have b := BarrierAPI.barrier k hk flat
  obtain ⟨c, _, ⟨⟨feed, speed⟩, diag⟩, barrier⟩ :=
    (((h.and s).and d).and b).exists_scale kpos
  exact barrier (diag feed speed)

private theorem subspace {k : ℕ} (plane : Flat 2) (f : Space k → Space 2)
    (e : ∀ x y, dist (f x) (f y) = dist x y) : Flat k := by
  obtain ⟨p, h⟩ := plane
  exact ⟨p.pull f, by funext x y; rw [Price.d_pull, h, e]⟩

theorem inductionAPI [Laws] [Press.FeedbackAPI] [SpeedAPI] [DiagonalAPI] [BarrierAPI] :
    API := by
  have plane : Flat 2 := Laws.plane ℚ
  constructor
  intro k
  change Flat k
  by_cases h : 2 ≤ k
  · induction k, h using Nat.le_induction with
    | base => exact plane
    | succ k hk ih => exact step k hk ih
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact subspace plane (fun _ => 0) (by simp [EuclideanSpace.dist_eq])
  · exact subspace plane (fun x => EuclideanSpace.single 0 (x 0))
      (by simp [EuclideanSpace.dist_eq])

end OAI.NumberTheory.HeckeWeil.Flats
