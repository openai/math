module

public import OAI.NumberTheory.Beal.SpectralBound.Setup
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.WindowPrice.Read
import OAI.NumberTheory.Beal.SpectralBound.Reserve
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open Calibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

open Eval

variable (L : ScaledModel v S.κ) {z : Scene s} {m : ℕ} {H : ℝ}

private theorem decouple [NeZero m] (P : Doors z L m) (hr : Ready z S m H) :
    ((S.flagTest z.U z.t v).read L).cost + (reserveReading P).cost ≤
      ((S.mixTest z.U z.t v).read L).cost + (S.archive.read L).cost := by
  conv_rhs => rw [← Read.prod_cost, ← Read.cost_comap (.of_forall fun _ => S.swapZ_isIso)]
  refine Read.cost_decouple ?_ (Read.tap (up H) (fun _ => id)) ?_
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local), World.sees_prod,
      World.sees_right]
    rintro ⟨ha,h,k⟩
    exact ⟨ha,reserveReading_unswap P (x := fun n w => (x n w).1)
      hr (World.assigns_prod.mp ha).2 h k⟩
  · refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_sup, World.sees_comap (.of_forall fun _ => S.swapZ_isIso.local),
      World.sees_prod, World.sees_left, World.sees_right, World.sees_tap]
    rintro ⟨⟨ha,h,k⟩,-,-,ht⟩
    obtain ⟨hx,hy⟩ := World.assigns_prod.mp ha
    exact ⟨ha,flag_unswap hr hx hy h k ht⟩

theorem exchange_lab [Nonempty A] [L.WindowLaws]
    (hz : Prepared z) (hv : v ∈ z.small) (hr : Ready z S m H) :
    S.cost L.testPrice (S.flagTest z.U z.t v) +
      S.cost L.testPrice (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost L.testPrice (S.mixTest z.U z.t v) + S.cost L.testPrice S.archive := by
  have : NeZero m := ⟨hr.m_pos.ne'⟩
  let P : Doors z L m := fun j =>
    (hz.flagOverlap v hv L S.κ_pos m hr.dvd S.P.angle.cut _ (hr.basal j.1)).some
  rw [show ∀ a b c : ℝ, a-b+c = a-(b-c) by intros; ring, sub_le_iff_le_add]
  unfold State.cost
  rw [← add_div, ← add_div, div_le_iff₀' hr.denom_pos, mul_add, mul_div_cancel₀ _ hr.denom_pos.ne',
    ← Asymptotic.const_le (u := L.U)]
  simp only [map_add, L.const_testPrice]
  calc
    _ ≤ _ := add_le_add le_rfl (Read.UB.cost (upgrade P hr))
    _ ≤ _ := by rw [← add_assoc]; exact add_le_add (decouple L P hr) le_rfl

end OAI.NumberTheory.Beal.SpectralBound
