module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Lower
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI

/-!
# Escape of positive tail means positive degree on small cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

open OAI.NumberTheory.HeckeWeil.AR

theorem Adm.of_no_escape {ι : Type*} {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Metric] {B : ∀ i, (W i).C.Ob}
    (bun : ∀ᶠ i in U, (W i).Bundle (B i))
    {r d : ℝ}
    (rank : Tendsto (fun i => (W i).r (B i)) U (𝓝 r))
    (deg : Tendsto (fun i => (W i).d (B i)) U (𝓝 d))
    (ui : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in U, ((W i).slope (B i)).put (-t) ≤ ε)
    (no : ∀ (Y : ∀ i, (W i).G.Cut), (∀ᶠ i in U, (W i).Reg (B i) (Y i)) →
      Tendsto (fun i => len (Y i)) U (𝓝 0) →
      ∀ δ, (∀ᶠ i in U, δ ≤ (W i).deg (B i) (Y i)) → δ ≤ 0) :
    Adm U W B := by
  refine ⟨bun, SLaw.UI.mk' ?_ ?call ?put⟩
  · refine ⟨r+1, ?_⟩
    filter_upwards [bun,rank.eventually (ge_mem_nhds (lt_add_one _))] with i b h
    rwa [b.slope_mass]
  case put =>
    intro ε e
    obtain ⟨t,h⟩ := ui ε e
    exact ⟨_,h⟩
  case call =>
    intro ε e
    by_contra fail
    obtain ⟨t,ht⟩ := ui ε e
    obtain ⟨n,hn,h⟩ := FreeUl.diagonal (U := U)
      (P := fun m i => ε < ((W i).slope (B i)).call (m-t)) (fun m => by
        have := (not_exists.mp fail) (m-t)
        rw [not_eventually, Ultrafilter.frequently_iff_eventually] at this
        exact this.mono fun _ k => lt_of_not_ge k)
    have N : Tendsto (fun i => (n i : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
    let Y i := (W i).hi (B i) (n i-t)
    have reg : ∀ᶠ i in U, (W i).Reg (B i) (Y i) := bun.mono fun _ b => b.good.hi_reg _
    have o : ∀ᶠ i in U, ε ≤ (W i).deg (B i) (Y i) - (n i - t) * len (Y i) := by
      filter_upwards [bun,h] with i b h
      rw [b.slope_call, ← (b.good.hi_opt _).2] at h
      exact h.le
    refine e.not_ge (no Y reg ?_ ε ?_)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((deg.add (rank.const_mul t)).div_atTop N) (.of_forall fun _ => Cut.len_nonneg _) ?_
      filter_upwards [reg,ht,o,N.eventually (eventually_gt_atTop 0)] with i g p q pos
      apply (le_div_iff₀' pos).mpr
      rw [g.bundle.slope_put,← g.bundle.slope_call] at p
      linarith [g.call_bound (-t)]
    · filter_upwards [o,N.eventually (eventually_ge_atTop t)] with i q l
      exact q.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr l) (Cut.len_nonneg _)))

end OAI.NumberTheory.BSD.RADCOM.Coh
