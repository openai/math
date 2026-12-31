module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.VialBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Mink
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumBatch
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumAction
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumUnseal
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumDry

/-!
# Mode transversality from the Vial criterion
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Droplet
open Scale Filter

variable {p : ℕ} [Fact p.Prime]
variable {Pack Mode : Type} [Fintype Pack] [Fintype Mode]
variable [DecidableEq Pack] [DecidableEq Mode]
variable {η : Matrix Pack Mode ℝ} {π : Matrix Mode Pack ℤ_[p]}
variable {R P X : Type} [Ring R] [AddCommGroup P] [Module R P]
  [AddCommGroup X] [Module R X]
  {pair : P → X → Prop} {x : raindrop →+* Module.End R X}
  {y : (ℕ → ℤ_[p]) →+* Module.End R P}

theorem Vial.cross (h : Vial pair x y) (k : Mink η π)
    (a : Pack → P) (w : Mode → X)
    (hp : ∀ j, pair (a j) (∑ i, x (raindrop.const (η j i)) (w i)))
    (hk : ∀ i, ∑ j, y (fun _ => π i j) (a j) = 0) :
    w = 0 := by
  obtain ⟨A, _, _, j, C, T, U, ⟨B, hB⟩, e⟩ := prepare k
  obtain ⟨t, ratio, tiny⟩ := droplets C T (η.submatrix j id)
    (e.mono fun _ s => s.size) (e.mono fun _ s => s.face)
  apply play_cancel (x.comp raindrop.const) _ _ hB
  rw [← play_map]
  refine h.joint den_bin gap (pour T) t ratio ?_ _ (a ∘ j)
    (fun i => hp (j i)) ?_ ?_
  · exact seamless T (e.mono fun _ s => ⟨s.nz, s.size⟩)
  · have nil := play_z x (fun i k => h.tiny _ (tiny i k)) w
    rw [play_mul] at nil
    exact fun i => congr_fun nil i
  · exact finite_kill h (e.mono fun _ s => s.residue) a hk

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
