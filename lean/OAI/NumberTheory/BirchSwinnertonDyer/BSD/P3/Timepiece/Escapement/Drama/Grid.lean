module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sky.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Support

/-!
# The grid attached to a family of physical charts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement Cast Ramp P2 Category BSDSpec.Timepiece.Comb

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ} [R.World]

namespace Drama

variable (A : Drama R z c p n) {K : Type}

theorem play_mem (i : Axis z) (v : Wet R p) (f : End (mark (Cinema R) passive)) :
    A.play i v f ∈ A.support {i} := by
  rw [A.mem_support]
  intro θ h
  obtain ⟨η⟩ := (h (blockAt i) (blockAt_s i).subset).sky (pure 0)
  have hη := η.play v v.rot_zero () f
  rw [SharedCat.Ultra.rawArrow_comp_rawArrow, SharedCat.Ultra.rawArrow_comp_rawArrow] at hη
  exact reel_eq _ hη

theorem rail_high_mem (i : Axis z) (X : Fob p) (m : ℤ) (a : ℝ) :
    (A.rail i X).high m a ∈ A.support {i} :=
  A.play_mem i (X.wet R) _

variable (charts : K → Fob p)

def grid : Grid (End (W R c n)) where
  Axis := Axis z
  infinite := (Set.finite_singleton z).infinite_compl.to_subtype
  Kind := K
  reg S := A.support S
  mono := fun _ _ h => A.support.mono (Finset.coe_subset.mpr h)
  commute h := A.support.commute (Finset.disjoint_coe.mpr h)
  size k := (charts k).kappa R
  rail i k := A.rail i (charts k)
  scale_rail _ _ := rfl
  high_mem i k m a := by rw [Finset.coe_singleton]; exact A.rail_high_mem _ _ _ _
  binary i k := by
    rw [Finset.coe_singleton]
    exact A.rail_binary i (charts k) (A.play_mem i _)

theorem grid_caged (P : (A.grid charts).Pair) : Caged P :=
  ⟨_, A.support_eq _⟩

section

variable {I : Type} (e : I ↪ Axis z) (k : I → K)

def frame : (A.grid charts).Frame I := ⟨e, k⟩

theorem frame_track (i : I) :
    (A.frame charts e k).track i = A.rail (e i) (charts (k i)) := rfl

theorem frame_reg [Fintype I] :
    (A.grid charts).reg (Finset.univ.map (A.frame charts e k).axis) =
      A.support (AxBlock.of e).s := by
  change A.support ↑(Finset.univ.map e) = _
  rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
  rfl

end

theorem frame_density (e : Bool ↪ Axis z) (k : Bool → K) :
    density SharedCat.len (A.frame charts e k) = pairDensity R c n (charts ∘ k) := by
  rw [density, len_W]
  rfl

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
