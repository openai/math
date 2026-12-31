module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Carousel
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Afloat
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.OpenTicket

/-!
# Tuple projection to witness tests

How to board a ticket with Carousel payload.
The incidence we demand at one directed edge is
the Ride in the opposite direction.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Filter TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

namespace Carousel

open Studio CX Stream Arc Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {F X : Fabric R (HD I K)}
  {S : Finset (Place ℚ)} {J Δ : Type} {spin : X.Spin}

private def deep (u : Tuple S J spin Δ) : Head X (J × Δ) S :=
  fun x j => (u x j.2).val 14 j.1

private lemma shallow (u : Tuple S J spin Δ) :
    spray S (deep u) = stamp u := by
  funext x j
  exact (u x j.2).property.1 (REC.nest_anti S 0 x (show 6 ≤ 14 by decide)) j.1

private lemma single (u : Tuple S J spin Δ) (x : ℕ) :
    SinglePort spin (deep u) x :=
  fun j => (u x j.2).property.2 14 j.1

variable [Fintype J] [Fintype Δ] [DecidableEq Δ] {M : Roll X J}

private lemma coin.ride {x y e} {u : Tuple S J spin Δ}
    (h : coin M x y e u) :
    RideOne (M.right Δ) (deep u) y x (turn e) := by
  intro f hf j
  have leg := h j.2 14 6 f (REC.more_relay hf (REC.fare_le ..))
    (by simp [fare, haul, pike])
  refine (leg.eqn (basin_le S y) (relay_due S y x) (toll_due S y x) j.1).trans ?_

  -- As Jolt.pile
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Roll.right, Fabric.Op.mr_apply]
  rw [Fintype.sum_eq_single j.2, ite_eq_left rfl]
  · rfl
  intro l hl
  rw [ite_eq_right (Ne.symm hl)]
  simp

theorem voyage {p : Panel K} {B : Finset ℕ} {z : ℕ}
    {v : Roll F (J × Δ)} {t : Roll F MonoT} {t' : Roll X MonoT} {sp : F.Spin}
    (tk : OpenTicket S (Trial p.P) (· ∈ B) z v t t' sp
      {ζ | OpenSurf S (· ∈ B) spin ζ} (OpenEdge S (M.right Δ) spin)) :
    Embark p B z v t t' sp stamp (coin (spin := spin) (Δ := Δ) (S := S) M) := by
  obtain ⟨r,tr,board⟩ := tk
  refine ⟨r,tr,fun u => ?_⟩
  obtain ⟨vertex,edge⟩ := board (stamp u) ⟨_, shallow u, fun _ _ => single u _⟩
  refine ⟨vertex, fun x y e hx hy ne card h => ?_⟩
  exact edge x y (HS.const I e) hx hy ne ⟨e,card,rfl⟩
    ⟨deep u,e,card,rfl,shallow u,single u x,h.ride⟩

end Carousel


end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
