module
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Lens.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Lens.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tuned

/-!
# Normalization interface

Interoperability of Gauss systems and tuned systems.
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open _root_.CategoryTheory CategoryTheory BSD BSD.Common.Hodge BSD.SharedCat

variable {p : Nat.Primes} {M : Type}
variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
variable {L : Levels} {W : Windows p (len : C → ℝ) L}

variable {S : Stack (Cp p) M W}

open Lens Filter Topology
open scoped Classical

private theorem snap_mono (h : Gauss S) {τ : Tuning}
    (pay : ∀ F, (∀ T ∈ F, T.Rational) → Paid S τ F) (i : L.Index) (T : Test (Cp p) M) :
    Monotone fun j => S.cut i (snap j T) := by
  -- Compare lengths on a window sufficiently long.
  intro j l jl
  let k := i.atDepth (max i.D T.cost)
  have ik : i ≤ k := ⟨le_rfl, le_max_left ..⟩
  have d : T.cost ≤ k.dur := (le_max_right _ _).trans (le_max_left ..)
  have lift n := (h.cut _ (snap_rat n T)).onto ik rfl
  dsimp only
  rw [← lift, ← lift]
  apply Subobject.push_mono
  apply inf_eq_left.mp
  apply eq_of_le_of_size_eq inf_le_left
  have z : colen len (S.strict k {snap j T, snap l T}) =
      colen len (S.strict k {snap j T}) := by
    rw [pay, pay, bill_snap_pair τ S.width jl T] <;> simp [snap_cost, snap_rat, d]
  simpa [Stack.strict, colen, show mass len (X := W.V k) = size from rfl] using z

theorem Tuned.gauss {τ : Tuning} (h : Tuned τ S) (hw : Wide S.width Set.univ) :
    Gauss S := by exact back h hw

theorem Gauss.extend [Length.Complete C] (h : Gauss S) :
    ∃ (τ : Tuning) (S' : Stack (Cp p) M W), Tuned τ S' ∧ S'.width = S.width ∧
      ∀ i T, T.Rational → S'.cut i T = S.cut i T := by
  obtain ⟨τ, pay⟩ := global_tuning h
  let X := { S with cut := fun i T => ⨆ j, S.cut i (snap j T) }
  have t i T : Tendsto (fun j => S.cut i (snap j T)) atTop (𝓝 (X.cut i T)) :=
    tendsto_atTop_iSup (snap_mono h pay i T)
  have fixed i T (hr : T.Rational) : X.cut i T = S.cut i T := by
    simp only [X, snap_fixed hr, iSup_const]
  refine ⟨τ, X, ⟨?_, ?_, ?_⟩, rfl, fixed⟩
  · intro T
    have cut j := h.cut _ (snap_rat j T)
    have psh i k (le : k ≤ i) := ((continuous_push (W.lower le)).tendsto _).comp (t i T)
    exact {
      lower := fun le => le_of_tendsto_of_tendsto' (psh _ _ le) (t _ T)
        (fun j => (cut j).lower le)
      onto := fun le e => tendsto_nhds_unique ((psh _ _ le).congr (fun j => (cut j).onto le e))
        (t _ T)
      through := fun i => le_of_tendsto_of_tendsto' tendsto_const_nhds (t i T)
        (fun j => by simpa only [snap_cost] using (cut j).through i) }
  · intro i d
    rw [fixed, h.tail]
    exact fun _ => ⟨0, (Rat.cast_zero).symm⟩
  · intro i F hi
    have strict G : Tendsto (fun j => S.strict i (G.image (snap j))) atTop (𝓝 (X.strict i G)) := by
      simp only [Stack.strict, Finset.inf_image]
      induction G using Finset.induction_on with
      | empty => simp only [Finset.inf_empty]; exact tendsto_const_nhds
      | @insert T G _ ih =>
        simp only [Finset.inf_insert]
        exact (t i T).inf_nhds ih
    have co : Tendsto (fun j => colen len (S.strict i (F.image (snap j)))) atTop
        (𝓝 (colen len (X.strict i F))) :=
      ((continuous_size.tendsto _).comp (strict F)).const_sub _
    refine tendsto_nhds_unique (co.congr ?_)
      ((tendsto_snap τ S.width S.width_pos F).const_mul _)
    intro j
    apply pay
    · simp only [Finset.forall_mem_image]
      exact fun T _ => snap_rat j T
    · simpa only [Finset.forall_mem_image, snap_cost]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
