module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Theorem
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Criterion
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Diagonal
import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Unpack
import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Garden
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.TestFacts
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Grid

/-!
# Assemble the recovered full packet restriction systems

The packet definitions are independent of finite axes, so after both
price bounds are established on any finite axes we recover the package
on all identity paddings with a common constant.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery
open FA OAI.NumberTheory.BSD.RADCOM.C04.Budget

variable {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {s : Finset ℕ} {C : ℝ}

namespace Hamper.Valid


lemma number (hC : 0 ≤ C) (B : Box) {n : ℕ} (hn : 0 < n)
    (I : Finset ℕ) (a : ℕ → ℝ) (pos : ∀ i ∈ I, 0 < a i) :
    boxRate C n B B.mass + 2 * ∑ i : I, margin C n B (a i) ≤
      PacketGrid.bound B (2 + 4*C) a I n := by
  have nu := (B.avgNu_lt_nuHi.trans B.nuHi_lt_two_mul_nuLo).le
  rw [PacketGrid.bound, mul_add _ (B.h / B.ell)]
  apply add_le_add
  · have an := B.allowance_nonneg
    have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    have mass := B.mass_le_allowance.trans (le_mul_of_one_le_left an one)
    calc
      boxRate C n B B.mass ≤ 2 * B.nuLo *
          (n * B.allowance + C * (n+n:ℝ) * B.allowance) := by
        unfold boxRate; gcongr
      _ = (2 + 4*C) * B.nuLo * n * B.allowance := by ring
      _ ≤ _ := by
        gcongr
        exact (le_div_iff₀' B.ell_pos).mpr B.ell_mul_allowance_le
  · rw [← Finset.sum_attach I, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have p := pitch_pos n (pos _ i.2)
    calc
      2 * margin C n B (a i) ≤ 2 * (2 * B.nuLo * (C * n * pitch n (a i))) := by
        unfold margin; gcongr
      _ = 4*C * B.nuLo * n * pitch n (a i) := by ring
      _ ≤ _ := by change _ ≤ _ * pitch n (a i); gcongr; linarith

variable {H : Hamper W Ps E} (h : H.Valid s C)
include h

section
variable {r : GridTest E} (hr : r.Valid s)
include hr

local notation "D" => H.deck r.A
local notation "v" => fun i : r.I => r.v i
local notation "a" => fun i : r.I => r.a s i

lemma nursery : (D).Nursery Ps C (v) (a) where
  rf := W.isRF _
  ord i := h.ordinary hr.valid hr.pd (hr.row _ i.2)
  budget := (h.basis hr.valid hr.pd).grid (v) (fun i => probe (hr.row _ i.2))

lemma event (t : Term r.I (grid E r.n)) :
    PacketGrid.ker ⊥ (H.recover.gS r.A r.B r.B.mass).full (r.a s)
      (fun i => H.recover.cut r.A r.B r.B.mass (r.v i)) r.I r.n t.event =
      (D).garden Ps (v) (a) r.n r.B t := by
  have fam := h.basic.grid_fam hr r.B r.B.mass
  induction t with
  | bot => exact PacketGrid.ker_empty ..
  | top => exact fam.grid_univ _
  | atom i g => exact fam.grid_fiber _ i g
  | sup t u ht hu =>
    exact (PacketGrid.ker_union ..).trans (congrArg₂ _ ht hu)
  | inf t u ht hu =>
    exact (fam.grid_inter ..).trans (congrArg₂ _ ht hu)

lemma gridBound [SlotTheory] :
    H.recover.gridPrice s r ≤ (H.recover.gS r.A r.B r.B.mass).rk *
      PacketGrid.bound r.B (2 + 4*C) (r.a s) r.I r.n := by
  have nur := h.nursery hr
  have rank : (H.recover.gS r.A r.B r.B.mass).rk = (D).rank r.B := nur.rf.rank_S ..
  rw [rank]
  refine le_trans (nur.event hr.pos r.cells ?_) ?_
  · intro t eq
    rw [← h.event hr, eq]
    rfl
  · exact mul_le_mul_of_nonneg_left
      (number h.nonneg r.B hr.pos _ _ (fun _ => hr.a_pos))
      ((D).rank_nonneg r.B)

end

lemma full [SlotTheory] [Diagonal.Criterion] : H.recover.Full s 1 (2 + 4*C) where
  toBasic := h.basic
  K_nonneg := by have := h.nonneg; positivity
  priceBound := by
    refine h.core.priceBound_iff'.mpr ⟨fun _ hr => h.gridBound hr, ?_⟩
    intro _ _ ok pd row _ ht _ B w
    exact (h.ordinary ok pd row).db (fun _ => h.good) B w ht

end Hamper.Valid

public theorem provide [SlotTheory] [Diagonal.Criterion] : Theorem where
  recover {_} _ {_} _ {_ H C} h :=
    ⟨H.recover, rfl, 2 + 4*C, (h ∅).full.K_nonneg, fun s => (h s).full⟩

end OAI.NumberTheory.BSD.RADCOM.C04.Recovery
