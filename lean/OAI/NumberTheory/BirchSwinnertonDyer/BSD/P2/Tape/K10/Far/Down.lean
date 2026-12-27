module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

variable [Shifts A] [H.Good A] {X : A.C} [Neutral X]

lemma Act.inf_low {f : TimeAxis → Cut X} (hf : Act f)
    {B} (hB : Visible B) (u : TimeAxis) :
    Tendsto (fun n => size (lo f u n ⊓ B)) atTop (𝓝 (⨅ z, size (f z ⊓ B))) := by
  let x n := lo f u n ⊓ B
  change Tendsto (fun n => size (x n)) _ _
  have vf := (hf.cheap u).visible
  have vx n : Visible (x n) := (vf n).inf hB
  refine (tendsto_iff_ultrafilter ..).mpr fun ω hω => ?_
  suffices e : meanRank ω x = ⨅ z, size (f z ⊓ B) by rw [← e]; exact lim_rank ..
  refine le_antisymm (le_ciInf fun z => ?_) (ge_of_tendsto' (lim_rank ..) fun _ =>
    ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => size_nonneg _⟩ _)
  obtain ⟨G,theta,rfl⟩ := exists_germ (u⁻¹ * z) ω hω
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨δ,pos,k⟩ := hf.match' ε he
  let b := δ * z.R
  have hb := mul_pos pos z.R_pos
  specialize k G z b hb (mul_div_cancel_right₀ _ z.R_pos.ne').le
  rw [theta,mul_inv_rev,inv_inv,mul_inv_cancel_left,dist_comm] at k
  have vz := hf.visible z
  apply le_of_mul_le_mul_left _ hb
  rw [mul_add, ← G.size_bar hb.le vx (lim_rank ..),
    ← G.size_bar hb.le (fun _ => vz.inf hB) tendsto_const_nhds,
    G.bar_const_inf hb.le vz hB]
  refine (size_mono (le_inf (G.bar_mono b vx vf (fun _ => inf_le_left))
    (G.bar_mono b vx (fun _ => hB) (fun _ => inf_le_right)))).trans ?_
  rw [← sub_le_iff_le_add']
  exact (size_sub_le_dist ..).trans ((dist_inf_le_add ..).trans (by rwa [dist_self,add_zero]))

variable {T : Tape A} [T.Good] {w : ℝ}

lemma Solution.visible {ts : List (Test X)} {U}
    (s : Solution T w ts U) : Visible U := by
  obtain ⟨_,h,rfl,_⟩ := s.orbit
  exact h.visible _

private lemma place {ts : List (Test X)} {U B} (s : Solution T w ts U) (hB : Visible B)
    (t : Test X) (z : TimeAxis) {ε} (he : 0 < ε) :
    ∀ᶠ n in atTop, size (U ⊓ (t.rect T w (low n) ⊓ B)) ≤
      size (t.rect T w z ⊓ U ⊓ B) + ε := by
  have a := (t.rect_act T w).inf_low (s.visible.inf hB) 1
  simp only [lo,one_mul] at a
  filter_upwards [a.eventually (ge_mem_nhds
    ((ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => size_nonneg _⟩ z).trans_lt
      (lt_add_of_pos_right _ he)))] with n h
  rw [inf_left_comm U,inf_assoc]
  exact h

lemma simultaneous {ts : List (Test X)} {U V B C}
    (s : Solution T w ts U) (r : Solution T w ts V)
    (hb : Visible B) (hc : Visible C)
    {ε} (he : 0 < ε) :
    ∃ Y, Solution T w ts Y ∧ size (Y ⊓ B) ≤ size (U ⊓ B) + ε ∧
      size (Y ⊓ C) ≤ size (V ⊓ C) + ε := by
  induction ts generalizing U V B C ε with
  | nil =>
    cases s; cases r
    exact ⟨_,.nil,by simp [he.le],by simp [he.le]⟩
  | cons t ts ih =>
    cases s; cases r
    rename_i x _ s y _ r
    obtain ⟨n,h,k⟩ := ((place s hb t x (half_pos he)).and
      (place r hc t y (half_pos he))).exists
    have v := (t.rect_act T w).visible (low n)
    obtain ⟨Y,e,b,c⟩ := ih s r (v.inf hb) (v.inf hc) (half_pos he)
    refine ⟨_,.cons t (low n) e, ?_, ?_⟩ <;>
      rw [inf_assoc,inf_left_comm]
    · linarith only [b,h]
    · linarith only [c,k]

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
