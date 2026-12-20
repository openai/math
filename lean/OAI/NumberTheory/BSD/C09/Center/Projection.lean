module

public import OAI.NumberTheory.BSD.C09.Pivot.BoxAPI
public import OAI.NumberTheory.BSD.C09.Center.Spec
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C09.Vol.SilkAPI
import OAI.NumberTheory.BSD.C09.Center.Limit
import OAI.NumberTheory.BSD.C09.Center.Transfer
import OAI.NumberTheory.BSD.C09.Width.Cells
import OAI.NumberTheory.BSD.C09.Vol.Pair
import OAI.NumberTheory.BSD.Cat.Grid.RectStage
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Center

open HeckeWeil.AR
open Numerics

variable {A : AC} [A.Tensor]
variable {G : PhaseGroup} {T : Kernel A G} {N : Numerics}
variable {ι : Type} [Fintype ι]

section Snoc

theorem Fits.snoc {a : Arena T ι} {B : WGraph ι} {k : ι → ℝ} {q p : ι → WaveSum}
    (hw : Fits a B (k + baseFee q) p) (s : ℝ) (e : Unit → WaveSum) :
    Fits (a.snoc (s + (e ()).comass + probeFee q)) (B.aug q)
      (Sum.elim k (fun _ => s)) (Sum.elim p e) := by
  rw [Fits, Arena.snoc_w, hw]
  funext i
  cases i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Edges.width_apply, Pi.add_apply,
      Edges.mass_aug_l, Edges.mass_aug_r, EdgeMass.val_wave, baseFee,
      probeFee, WaveSum.mass_star]
  abel

abbrev grid (a : Arena T ι) (w : ℝ) :
    Rect a.X.Cut (T.tape w).Cut (a.snoc w).X.Cut :=
  a.X.fiber.rect (T.tape w).fiber

theorem slots'_last [ArenaAPI] (a : Arena T ι) (s : Silks T) (w : ℝ) (F : Profile G) :
    (a.snoc w).slots' s (Sum.elim 0 (fun _ => F)) = (grid a w).right (s.K' w F) := by
  refine le_antisymm (iInf_le _ (Sum.inr ())) (le_iInf ?_)
  rintro (i|_)
  · rw [Arena.K', Sum.elim_inl, Pi.zero_apply, s.K'_zero, (a.snoc w).cyl_top]
    exact le_top
  · exact le_rfl

variable (a : Arena T ι) (w : ℝ) (B : WGraph ι) (q : ι → WaveSum)

/-- Clear conditions: section for a base augmented by the second probe. -/
def second : (a.snoc w).X.Cut :=
  (a.snoc w).sec ((B.aug q).profile G)

theorem second_le_cross [A.Ambient] [T.Sound] [SilkAPI]
    (h : Model T N) (s : Silks T)
    {F : Profile G} {c : ι → Profile G} (hr : ∀ i, (oprof G q i).Rect F (c i)) :
    second a w B q ≤ (grid a w).cross (a.slots' s c) (s.K' w F) := by
  rw [Arena.slots', (grid a w).cross_iInf_left]
  refine le_iInf fun i =>
    ((a.snoc w).sec_le _ (.inr ()) (.inl i)).trans ?_
  change (a.snoc w).diag (.inr ()) (.inl i) (oprof G q i) ≤ _
  rw [(a.snoc w).diag_eq_silk s (by simp) (regular_oprof h q i), Rect.cross, sup_comm]
  exact iInf_le_of_le F (iInf_le_of_le (c i) (iInf_le _ (hr i)))

variable [ArenaAPI] [T.Sound] (p : ι → WaveSum)

theorem opp_split (e : Unit → WaveSum) :
    opp (a.snoc w) (B.aug q) (Sum.elim p e) =
      (grid a w).left (opp a B p) ⊓ second a w B q ⊓
      (grid a w).right (T.K w (oprof G e ())) := by
  have hY : second a w B q ≤ (grid a w).left (a.sec (B.profile G)) := by
    rw [second, Edges.profile_aug, a.sec_aug]
    exact inf_le_left
  have hs : (a.snoc w).slots (oprof G (Sum.elim p e)) =
      (grid a w).box (a.slots (oprof G p)) (T.K w (oprof G e ())) := by
    have he : oprof G (Sum.elim p e) = Sum.elim (oprof G p) (oprof G e) := by
      funext i; cases i <;> rfl
    unfold Arena.snoc
    rw [he, a.slots_elim, Arena.single_slots]
    rfl
  unfold opp Arena.opp
  rw [← second, hs, Rect.box_eq_inf, map_inf,
    inf_right_comm _ _ (second ..), inf_eq_right.mpr hY, inf_assoc]

theorem opp_le (e : Unit → WaveSum) :
    opp (a.snoc w) (B.aug q) (Sum.elim p e) ≤ (grid a w).left (opp a B p) := by
  rw [opp_split]
  exact inf_le_left.trans inf_le_left

theorem opp_two :
    opp (a.snoc w) (B.aug q) (Sum.elim p 0) =
      (grid a w).left (opp a B p) ⊓ second a w B q := by
  have hz : oprof G (0 : Unit → WaveSum) () = 0 := by simp [oprof]
  rw [opp_split, hz, T.K_zero, map_top, inf_top_eq]

end Snoc

section Cells

variable {w : ℝ} (s : Silks T)

theorem colength_K' [T.Sound] {F : Profile G} (hF : F.mass ≤ w) :
    total (T.tape w).Cut - len (s.K' w F) = F.mass := by
  change (T.tape w).rank - _ = _
  rw [T.rank, s.len_K']
  cash only [hF, F.mass_nonneg]

variable {J : Type}

theorem iInf_K'_eq_bot [Fintype J] {F : J → Profile G}
    (hd : Pairwise (fun i j => Disjoint (F i) (F j))) (hm : ∑ j, (F j).mass = w) :
    (⨅ j, s.K' w (F j)) = ⊥ := by
  suffices h : ∀ t : Finset J, ∃ M : Profile G,
      (t.inf (fun j => s.K' w (F j)) = s.K' w M) ∧
      M.mass = ∑ j ∈ t, (F j).mass by
    obtain ⟨M, hK, hm'⟩ := h Finset.univ
    rw [← Finset.inf_univ_eq_iInf, hK, ← len_eq_zero, s.len_K', hm', hm, sub_self, max_self]
  intro t
  refine ⟨t.sup F, ?_⟩
  induction t using Finset.cons_induction_on with
  | empty => simp [show (⊥ : Profile G) = 0 from rfl, s.K'_zero]
  | cons i t hi ih =>
    rw [Finset.sup_cons, Finset.inf_cons, Finset.sum_cons, s.K'_sup, ih.1]
    have hdis : Disjoint (F i) (t.sup F) :=
      Finset.disjoint_sup_right.mpr fun _ hj => hd (ne_of_mem_of_not_mem hj hi).symm
    have hh := (F i).mass_sup_add_mass_inf (t.sup F)
    rw [hdis.eq_bot, show (⊥ : Profile G) = 0 from rfl, Profile.mass_zero,
      add_zero, ih.2] at hh
    exact ⟨rfl, hh⟩

end Cells

variable [A.Ambient] [T.Sound]

variable [Pivot.BoxAPI] [SectionAPI] [SilkAPI]

section Second

open Filter Topology

variable (h : Model T N) (s : Silks T)

include h

/-- Cell summand estimate in the two-probe inequality. -/
theorem Fits.cell_bound {a : Arena T ι} {w : ℝ}
    {B : WGraph ι} {k k' : ι → ℝ} {p : ι → WaveSum} (hw : Fits a B k p)
    {F : Profile G} (hF : F.mass ≤ w)
    {c : ι → Profile G} (hc : ∀ i, T.cost.Regular (c i))
    (hm : ∀ i, k i - (c i).mass = k' i) (t : ℝ) :
    (a.snoc w).X.D.callLoss
      ((grid a w).cross (opp a B p ⊓ a.slots' s c) (s.K' w F)) (t + probeFee p) ≤
        F.mass * N.rawLoss B k' p t := by
  have hg : a.X.Good (opp a B p ⊓ a.slots' s c) :=
    a.good_oppSilk s _ (regular_oprof h p) c
  have ht : (T.tape w).Clear ⊤ := s.K'_zero w ▸ s.clear w 0
  rw [← hw.callLoss_inf h s hc hm, ← colength_K' s hF]
  apply Degree.callLoss_cross
  · exact callLoss_nonpos ((a.snoc w).clear_cyl (.inr ()) (s.clear w F)) _
  · exact Pivot.BoxAPI.callOn_tens_clear hg (s.clear w F) _
  · exact Pivot.BoxAPI.callOn_tens_clear hg ht _

include s

/-- Decompose the loss on a split arena. Section conditions induce base
slots from shrunk profiles via rectangles against a full family of clear
cells. Use the sum bound on losses from `Cap`. -/
theorem Fits.second_le_trim {a : Arena T ι} {w : ℝ} (hw0 : 0 ≤ w)
    {B : WGraph ι} {k : ι → ℝ} {p : ι → WaveSum} (hw : Fits a B k p)
    (q : ι → WaveSum) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (a.snoc w).X.D.callLoss
      ((grid a w).left (opp a B p) ⊓ second a w B q) (t + probeFee p) ≤
        w * N.rawLoss B (k - baseFee (trim q m)) p t := by
  obtain ⟨n,F,z,_,hr,hs,hd⟩ := T.cost_good.cells _ _ (inside_trim q G m) w hw0
  let c (j) (i) := (oprof G (trim q m) i).tr (z j)
  have hc : (a.snoc w).X.Clear (second a w B q) := (a.snoc w).clear_sec _
  refine ((a.snoc w).X.D.callLoss_le_sum_cross (grid a w)
    (callLoss_nonneg hc.1 (add_nonneg ht (probeFee_nonneg p))) _ _ (callLoss_nonpos hc _)
    (fun j => a.slots' s (c j)) _ (iInf_K'_eq_bot s hd hs)
    (fun j => second_le_cross a w B q h s (hr j))).trans ?_
  apply le_trans (b := ∑ j, (F j).mass * N.rawLoss B (k - baseFee (trim q m)) p t)
  · refine Finset.sum_le_sum fun j hj => hw.cell_bound h s ?_ ?_ ?_ t
    · exact (Finset.single_le_sum (f := fun j => (F j).mass)
        (fun j _ => (F j).mass_nonneg) hj).trans_eq hs
    · intro i
      exact T.cost_good.regular_tr (regular_oprof h _ _) _
    · intro i
      simp only [c, Profile.mass_tr, mass_oprof h, Pi.sub_apply]
  · rw [← Finset.sum_mul, hs]

/-- Two-probe estimate for ordinary losses. Pass to the limit in the
cell estimate as the interior shrink exhausts the second probe family;
induced slots then restore the original effective widths. -/
theorem rawLoss_two [VolumeAPI] [ArenaAPI] [N.Basic] (B : WGraph ι) (k : ι → ℝ)
    (q p : ι → WaveSum) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    N.rawLoss (B.aug q) (Sum.elim k (fun _ => r)) (Sum.elim p 0) t ≤
      (r + probeFee q) * N.rawLoss B k p t := by
  have hc : Continuous (fun k' => N.rawLoss B k' p t) := by
    unfold rawLoss
    refine (continuous_const.mul (N.vol_continuous B)).sub ((N.vol_continuous _).comp ?_)
    refine continuous_pi ?_
    rintro (i|_)
    · exact continuous_apply i
    · exact continuous_const
  have hk := (baseFee_trim q).const_sub (k + baseFee q)
  rw [add_sub_cancel_right] at hk
  obtain ⟨a, hw⟩ := exists_fits T B (k + baseFee q) p
  have hw' := hw.snoc r 0
  rw [Pi.zero_apply, WaveSum.comass_zero, add_zero] at hw'
  rw [← hw'.callLoss_eq h, probeFee_elim, Pi.zero_apply, WaveSum.mass_zero, add_zero,
    opp_two]
  apply ge_of_tendsto' (((hc.tendsto k).comp hk).const_mul (r + probeFee q))
  exact fun m => hw.second_le_trim h s (add_nonneg hr (probeFee_nonneg q)) q m ht

end Second

section Last

variable [VolumeAPI] [ArenaAPI] (h : Model T N) (s : Silks T)
include h s

theorem proj_last (B : WGraph ι) (k : ι → ℝ) (q p : ι → WaveSum) (e : WaveSum)
    (r : ℝ) {d t t' : ℝ} (hd : 0 ≤ d) (ht : t ≤ t') :
    let C := B.aug q
    let f := Sum.elim p (fun _ : Unit => e)
    let k₀ := Sum.elim k (fun _ : Unit => r)
    let k₁ := Sum.elim k (fun _ : Unit => r + d)
    N.vol (C.aug f) (Sum.elim k₁ fun _ => t') - N.vol (C.aug f) (Sum.elim k₀ fun _ => t') ≤
      (t' - t) * (N.vol C k₁ - N.vol C k₀) +
      d * N.vol (B.aug p) (Sum.elim (k + baseFee q) (fun _ => t + e.mass)) := by
  intro C f k₀ k₁
  obtain ⟨a, hw⟩ := exists_fits T B (k + baseFee q) p
  let w := r + d + e.comass + probeFee q
  have hw' : Fits (a.snoc w) C k₁ f := hw.snoc (r + d) (fun _ => e)
  obtain ⟨F,hF,hm⟩ := exists_regular_mass h hd
  have hc (i : ι ⊕ Unit) : T.cost.Regular (Sum.elim 0 (fun _ => F) i) := by
    cases i
    · exact T.cost_good.regular_zero
    · exact hF
  have hm' (i) : k₁ i - (Sum.elim (0 : ι → Profile G) (fun _ => F) i).mass = k₀ i := by
    cases i <;> simp [k₀, k₁, hm]
  rw [← hw'.call_eq h, ← hw'.call_inf h s hc hm', ← hw'.len_eq h,
    ← hw'.len_inf h s hc hm', slots'_last, ← hw.call_eq h]
  have hg : a.X.Good (opp a B p) := a.good_opp _ (regular_oprof h p)
  have hf : t + e.mass + probeFee p = t + probeFee f := by
    rw [probeFee_elim]
    abel
  rw [hf, show t' - t = -(t + probeFee f) - -(t' + probeFee f) by abel,
    add_comm _ (d * _), mul_comm d]
  refine (Pivot.BoxAPI.callOn_meet_tens_le hg (s.clear w F) (opp_le a w B q p (fun _ => e))
    (neg_le_neg (add_le_add ht (le_refl (probeFee f))))).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (a.X.D.callOn_nonneg ..)) le_rfl)
  change (T.tape w).rank - _ ≤ d
  rw [T.rank, s.len_K', hm]
  cash -zeta only [hd]

end Last

theorem centerInputs [ArenaAPI] [VolumeAPI] [N.Basic] [N.Compare]
    (h : Model T N) (s : Silks T) : N.CenterInputs where
  quiet_aug := Center.quiet_aug h
  rawLoss_mono := Center.rawLoss_mono h s
  proj_last B k q p e r _ _ _ hd _ ht := Center.proj_last h s B k q p e r hd ht
  rawLoss_two := Center.rawLoss_two h s
  loss_step := Center.loss_step h

end OAI.NumberTheory.BSD.C09.Center

namespace OAI.NumberTheory.BSD.C09.Center

public theorem proofAPI [ArenaAPI] [SectionAPI] [VolumeAPI] [SilkAPI] [Pivot.BoxAPI] :
    API where
  centered h s := by
    let := centerInputs h s
    exact Numerics.centered _

end OAI.NumberTheory.BSD.C09.Center
