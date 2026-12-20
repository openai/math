module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CostProfile
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Exhaust

/-!
# Shrinking packet graphs
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Filter
open scoped Topology

variable {ι : Type} {G : QGroup} {a : ℕ}

namespace Edges

def shrink (B : Edges ι Packet) (n : ℕ) : Edges ι Packet :=
  B.map (fun p => p.shrink n) (Packet.shrink_zero n)
    (fun p => (p.star_shrink n).symm)

@[simp] lemma shrink_apply (B : Edges ι Packet) (n : ℕ) (i j : ι) :
    B.shrink n i j = (B i j).shrink n := rfl

@[simp] lemma shrink_zero (n : ℕ) : (0 : Edges ι Packet).shrink n = 0 := map_zero ..

@[simp] lemma shrink_add (A B : Edges ι Packet) (n : ℕ) :
    (A + B).shrink n = A.shrink n + B.shrink n := by ext; simp

@[simp] lemma shrink_single (x y : ι) (p : Packet) (n : ℕ) :
    (single x y p).shrink n = single x y (p.shrink n) := by
  ext
  simp only [shrink_apply, single_apply, Packet.star_shrink]
  split_ifs <;> simp

lemma tendsto_fee_shrink [Finite ι] (B : Edges ι Packet) :
    Tendsto (fun n => (B.shrink n).fee) atTop (𝓝 B.fee) := by
  let := Fintype.ofFinite ι
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp_rw [fee_eq]
  exact tendsto_finsetSum _ fun j _ => (B j i).tendsto_mass_shrink

end Edges

namespace Sky

class ShrinkLaw (S : Sky G a) : Prop where
  raw_shrink {ι : Type} [Finite ι] (B : Edges ι Packet) (w : ι → ℝ) :
    Tendsto (fun n => S.raw ((B.shrink n).profile G) w) atTop (𝓝 (S.raw (B.profile G) w))

variable (S : Sky G a) [S.Basic] [S.ShrinkLaw]

lemma v_shrink [Finite ι] (B : Edges ι Packet) {k : ℕ → ι → ℝ} {l : ι → ℝ}
    (hk : Tendsto k atTop (𝓝 l)) :
    Tendsto (fun n => S.v (B.shrink n) (k n)) atTop (𝓝 (S.v B l)) := by
  have t := tendsto_const_nhds (x := l + B.fee) |>.sub B.tendsto_fee_shrink
  rw [add_sub_cancel_right] at t
  have h := ShrinkLaw.raw_shrink (S := S) B (l + B.fee)
  simp only [raw_profile, add_sub_cancel_right] at h
  simpa only [sub_add_cancel, zero_add] using (S.v_sub_tendsto B.shrink hk t).add h

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
