module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeF

/-!
# Reading plus arbitrary spectator (F:act full form)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Amplitude

open ArithmeticGeometry.Langlands

open Set Real Filter MeasureTheory Measurements Beam Cuts Epoch Lineup
open scoped Topology


variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N]
variable [VerticalSystem] [TestAPI] [Pricing]
variable (e : Epoch p N)

variable {D : Type} [Finite D]
variable (x : Reading) (ι : ℕ → x.F →+* Cp p) (z : ℕ → D → unitBall (Cp p))

def sing (s : ℕ) : Measurements.Reading p (x.lab × D) :=
  .physical (fun i => z s i.2 + integerMap (ι s) (x.y i.1))

def side : Beam p (x.lab × D) D where
  t := ⟨x.a,x.b,2,.sharp,x.a_pos,x.lt,x.le⟩
  read := sing x ι z
  weight := 1
  side := Prod.snd
  wt _ := rfl
  ok _ := Measurements.Reading.valid_physical _
  valid s := by
    obtain ⟨B,hB,r,h⟩ := x.active_pair (ι s)
    let f : x.lab × D ≃ ((B × Unit) × D) × Bool := {
      toFun := fun i => (((r i.1).1,i.2),(r i.1).2)
      invFun := fun i => (r.symm (i.1.1,i.2),i.1.2)
      left_inv := by intro i; simp
      right_inv := by intro i; simp }
    refine ⟨one_ne_zero,x.a_pos,one_lt_two,.active f (fun _ => rfl) ?_ _ ?_ rfl⟩
    · simp
    rintro ⟨i,c⟩ ⟨j,d⟩ hij ne
    obtain ⟨he,rfl⟩ := Prod.mk.inj hij
    change ‖((_ : Cp p) + _) - (_ + _)‖ = 1
    rw [add_sub_add_left_eq_sub]
    exact h i j he (fun e => ne (by rw [e]))

def two (σ : Rise) (u : Mode) : e.Clip (fun _ => x.lab × D) :=
  fun s => one e (sing x ι z) x.a x.b σ u.m u.h s ⊔
    (e.c s).D.record (e.ap.atTime 0 u.n) Prod.snd

local notation "allCost" => log (Nat.card (x.lab × D))
local notation "spectator" => log (Nat.card D)

theorem act [Nonempty D] (σ τ : Rise) {u v : Mode} (hu : u.Ok) (hv : v.Ok) :
    Letters (two e x ι z σ u) (two e x ι z τ v)
      (cost x.a x.b allCost spectator 1 σ u) (cost x.a x.b allCost spectator 1 τ v)
      (energy x.a x.b allCost spectator 1 σ τ u v) :=
  letters (side x ι z) e σ τ hu hv

end Amplitude
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
