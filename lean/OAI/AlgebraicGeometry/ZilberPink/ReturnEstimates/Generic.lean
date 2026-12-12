module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ChartExtension
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Mass
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Components
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.RootHeight
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Gap
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
import all OAI.NumberTheory.Transcendence.PeriodLemmas.Branch.Eliminate

/-!
# Genericity by local diophantine gap

Modification of local techniques in PeriodLemmas.Branch.Eliminate and
ReturnBounds.Heights.SamplingProof, for root loci.
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith Dioph Elim MvPolynomial AG Real Topology
open Filter hiding map

variable {ι : Type} [Fintype ι] {d h : ℝ}

lemma finite_intSize (d h : ℝ) : {p : MvPolynomial ι ℤ | IntMvSize d h p}.Finite :=
  have hf : {p : MvPolynomial ι ℤ | IntMvSize (max d h) (max d h) p}.Finite :=
    PeriodLemmas.Branch.fin_fits _
  hf.subset fun _ hp => IntMvSize.mono hp (le_max_left ..) (le_max_right ..)

private lemma soothed_of_avoids
    (hd : Nat.card ι + (2:ℝ) ≤ d) (hh : 1 ≤ h)
    {x : ι → ℂ} (ha : Avoids (d^6) (d^6*h) x)
    {B : Type} {l : Filter B} {a : B → ι → ℂ} (ht : Tendsto a l (𝓝 x)) :
    GapControlled d h l a := by
  let S := {p : MvPolynomial ι ℤ | IntMvSize (d^6) (d^6*h) p}
  have : Finite S := finite_intSize ..
  have each (p : S) : ∀ᶠ M in atTop, ∀ᶠ z in l, |log ‖aeval (a z) p.1‖| ≤ M := by
    by_cases hz : p.1 = 0
    · simpa [hz] using (eventually_ge_atTop (0:ℝ)).mono
        (fun _ h => Eventually.of_forall (f := l) fun _ => h)
    have ne := mt (ha _ p.2) hz
    have hc : Continuous (fun u : ι → ℂ => aeval u p.1) :=
      (Morph.aeval Morph.id.apply _).continuous
    filter_upwards [eventually_gt_atTop |log ‖aeval x p.1‖|] with M hm
    exact ht.eventually ((hc.norm.continuousAt.log (norm_ne_zero_iff.mpr ne)).abs.eventually
      (ge_mem_nhds hm))
  obtain ⟨M,ge,all⟩ := ((eventually_ge_atTop 1).and (eventually_all.mpr each)).exists
  refine ⟨3*M, by linarith, (eventually_all.mpr all).mono fun _ hz =>
    Bi.of_int hd hh ge (fun _ hp _ => hz ⟨_,hp⟩)⟩

/-- Cheap equations through x vanish on its hull. -/
lemma Root.generic (r : Root ι) {x} (hx : x ∈ r.base)
    (hd : 2*Fintype.card ι + (2:ℝ) ≤ d) (hh : 1 ≤ h)
    (hs : r.Size d h)
    (ha : let t := d^(12^Fintype.card ι : ℕ)
          Avoids (t^6) (t^6*(t*h)) (x ∘ r.idx))
    {p : MvPolynomial ι ℂ} (hp : Mass d h p) (zero : eval x p = 0) :
    ∀ y ∈ r.hull x, eval y p = 0 := by
  have one : 1 ≤ d := by linarith
  have bound : (Nat.card r.σ : ℝ) + Nat.card ι + 2 ≤ d := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    linarith [(Nat.cast_le (α := ℝ)).mpr (Fintype.card_le_of_injective _ r.inj)]
  have smooth : GapControlled d h (𝓝[r.base] x) id := by
    refine GapControlled.lift (x := fun y => y ∘ r.idx) bound hh ?_ ?_
    · rw [Nat.card_eq_fintype_card]
      exact soothed_of_avoids (le_trans (by linarith) (le_self_pow₀ one (by positivity)))
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) hh) ha
        ((continuous_pi <| fun _ => continuous_apply _).continuousWithinAt)
    · filter_upwards [self_mem_nhdsWithin] with y hy i
      refine ⟨map (algebraMap ℤ qbar) (r.e.P i),
        ((hs i).mvSize _ (zero_le_one.trans hh)).mono le_rfl one le_rfl, ?_⟩
      rw [Holds, atTuple_map]
      exact r.holds hy i
  obtain ⟨q,rfl,hq⟩ := hp.lift
  rw [eval_map] at zero
  simp_rw [eval_map]
  suffices r.hull x ⊆ {y | aeval y q = 0} from fun _ hy => this hy
  exact r.hull_minimal hx (zc_singleton.preimage (Morph.aeval Morph.id.apply q))
    ((smooth.stable continuousWithinAt_id hq).mono fun _ hz => hz.mpr zero)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
