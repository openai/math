module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Slim
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Space.Volume
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Leak

/-!
# Observed images at a fresh mark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {x y : ℕ} {m : P} {d e : Twist P S}
variable {s : Space P S} {E : Point} {M : Model s E}

namespace Model

def mist (M : Model s E) (x : ℕ) (m : P) (d : Twist P S) : Submodule E.R M.V :=
  M.ker x m 0 ⊔ M.W (s.slim x m d)

theorem ker_le_mist : M.ker x m 0 ≤ M.mist x m d := le_sup_left

theorem mist_eq (h : Parallel x d e) : M.mist x m d = M.mist x m e := by
  rw [mist, mist, Space.slim_eq h]

namespace OK

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable (ok : M.OK)
include ok

theorem le_mist (hd : s.Broad x d) (h : Agree x m d 0) :
    M.W d ≤ M.mist x m d := by
  have ht := ok.space.slim_thin hd h.off.right
  rw [mist, ← M.ker_eq ht.fresh]
  exact ok.reach hd.1 Space.slim_par.symm (h.trans ht.fresh.symm) ht.high.1 ht.cut

theorem mist_wide (hd : s.High d) (h : Agree x m d 0) (hw : s.bed.pole m ≤ s.bed.w d x) :
    M.mist x m d = M.ker x m 0 ⊔ M.W d := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le ker_le_mist (ok.le_mist hd.broad h))
  have ht := ok.space.slim_thin hd.broad h.off.right (x := x)
  rw [← M.ker_eq h]
  exact ok.reach ht.high.1 Space.slim_par (ht.fresh.trans h.symm) hd.1 (hd.cut hw)

theorem mist_thin (hd : s.Thin x m d) :
    M.mist x m d = M.ker x m 0 ⊔ M.W d :=
  ok.mist_wide hd.high hd.fresh hd.width.ge

theorem thin_detect (hd : s.Thin x m d) {z : M.V}
    (hz : z ∈ M.W d) (hk : z ∈ M.ker x m 0) : z = 0 :=
  ok.detect hd.high hd.nonneg hd.width.symm hz (M.ker_mono hd.fresh.symm hk)

theorem length_mist (hd : s.Broad x d) (hm : 0 ≤ m) :
    leak (M.mist x m d) (M.ker x m 0) =
      ENNReal.ofReal (M.c * (s.bed.pole m * s.frame d {x})) := by
  have ht := ok.space.slim_thin hd hm
  have hinf : M.W (s.slim x m d) ⊓ M.ker x m 0 = ⊥ :=
    le_bot_iff.mp (fun _ hz ↦ ok.thin_detect ht hz.1 hz.2)
  have hv : s.frame (s.slim x m d) {x} = s.frame d {x} := by
    apply Space.frame_eq
    simp only [Finset.mem_singleton]
    exact fun _ hi ↦ Space.slim_par.width hi
  have h := E.h_add_length_inf (M.W (s.slim x m d)) (M.ker x m 0)
  rw [hinf, E.length_bot, add_zero, ok.length ht.high, ok.space.peel_vol ht.high x,
    ht.width, hv] at h
  rw [mist, sup_comm, leak, E.h_sup_left]
  exact h

end OK
end Model

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
