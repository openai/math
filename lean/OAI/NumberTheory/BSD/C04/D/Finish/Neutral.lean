module
public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits

public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC}
  {X : ∀ i, (A i).Bundle}

lemma ui_of_slopesGE_zero
    (h : ∀ᶠ i in (u : Filter ι), (X i).SlopesGE 0)
    {r : ℝ} (hr : Tendsto (fun i => (X i).rank) u (𝓝 r))
    (hm : Tendsto (fun i => (X i).mass) u (𝓝 0)) : UI u X := by
  constructor
  · exact ⟨r+1, (hr.eventually_le_const (show r < r+1 by linarith)).mono fun i hi => by
      simpa only [Bundle.mass_law]⟩
  · intro ε hε
    refine ⟨0, ?_⟩
    filter_upwards [h,hm.eventually_le_const hε] with i hi he
    rw [Bundle.call_law, Bundle.put_law, neg_zero, hi.put_eq]
    linarith only [(X i).put_eq 0, hi.put_eq, he]

variable {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
  {P : Transport u A B} {x : B.Bundle}

lemma Transport.Link.neutral_of_slopesGE_zero (l : P.Link X x)
    (h : ∀ᶠ i in (u : Filter ι), (X i).SlopesGE 0)
    (hm : Tendsto (fun i => (X i).mass) u (𝓝 0)) : x.Neutral := by
  have hp := l.tendsto_law.law_put 0
  simp only [Bundle.put_law] at hp
  have hv : x.put 0 = 0 := tendsto_nhds_unique_of_eventuallyEq hp tendsto_const_nhds h
  refine x.semistable_iff_slopes.mpr ⟨?_, hv⟩
  rw [x.put_eq, tendsto_nhds_unique l.tendsto_mass hm, zero_mul,
    add_zero, sub_zero] at hv
  exact hv

end OAI.NumberTheory.BSD.AC
