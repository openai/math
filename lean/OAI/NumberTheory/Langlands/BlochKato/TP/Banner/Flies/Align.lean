module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Tangent
public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Spread
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Pitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Held
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Dose
import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Linear

/-!
# The digit estimate for marker operations

Suppose we take on the input side a lattice approximation for digitization
(at denominator one). Then the digit of the note output can be represented
by applying the lattice operator to that element, for a large marker
amplitude; use that amplitude also as denominator.

This file proves the core estimate, the rounding condition needed for
that representation. The note output itself need not be assumed bounded
here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter Scale Amp
open scoped NNReal ENNReal

set_option autoImplicit false

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open scoped TargetRingTC

variable {E : Point} (T : TanShift E) (U : Zoom T.target) (I : Batch)
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : ℕ → Type} [∀ j, AddCommGroup (Y j)] [∀ j, Module E.R (Y j)]

variable {A : ProLattice E X} {B : ∀ j, ProLattice E (Y j)}
variable {f : ∀ j : ℕ, ℕ → X →ₗ[E.R] Y j} {k : ℕ → ℕ}

variable {x : U.Obj (fun n => I n → A.Fiber T)}
variable {y : U.Obj (fun n => I n → (B (k n)).Fiber T)}

lemma Flies.align (ok : Flies A B f) (eq : ∀ j, (B j).C = A.C)
    (hk : QP' (fun n => (2:ℝ)^(k n)))
    {d : ℕ → ℕ} {z : HZ} (hd : uf.cls (fun n => (d n:ℤ)) = z)
    (hz : topCut ≤ z.intReal)
    (hx : x ∈ U.ice (tray I fun _ => A.cloud T) room)
    (hy : ∀ᶠ ω in U.env, ∀ i, ∃ h,
      U.rep y ω i = (note A T B f (k (U.idx ω)) ⟨U.rep x ω i, h⟩).val)
    {p : (T.zoom U).Obj (fun n => I n → X)}
    (hp : T.spread U I (fun _ => A) p - U.hz _ drone x ∈
      U.ice (tray I fun _ => A.cloud T) 1) :
    y ∈ U.ice (tray I fun n => (B (k n)).cloud T) room ∧
      T.spread U I (fun n => B (k n))
          ((T.zoom U).lin (fun n => LinearMap.piMap fun _ : I n => f (k n) (d n)) p) -
        U.hz _ (z * drone) y ∈ U.ice (tray I fun n => (B (k n)).cloud T) z.intReal := by
  have pos : ∀ᶠ n in uf.f, 0 < d n := by
    have a := (show 0 < topCut by rw [← pitch_mul_room]; exact mul_pos pitch_pos room_pos).trans_le hz
    rw [← hd] at a
    ultra at a
    simpa using a
  let g (n) (_ : I n) := A.map (B (k n)) T (f (k n) (d n))
  rw [T.spread_map U I (fun _ => A) _ _ g (pos.mono (fun n hn _ => (ok.lip _ hn).map_lat T))]
  have fl := ok.flutter T eq
  have err1 := fl.batch U I hk hd pos hp
  rw [map_sub, U.lin_hz, mul_one] at err1
  obtain ⟨u,err2⟩ := fl.discrepancy U I hk hd pos hx hy
  have err := U.ice_mono _ (show drone.intReal * room ≤ z.intReal from pitch_mul_room.trans_le hz)
    ((U.hz_bijOn_ice _ pitch_pos room).1 err2)
  rw [map_sub] at err
  have total := Submodule.sub_mem _ err1 err
  rw [sub_sub_sub_cancel_right] at total
  rw [mul_comm z, map_mul]
  exact ⟨u,total⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
