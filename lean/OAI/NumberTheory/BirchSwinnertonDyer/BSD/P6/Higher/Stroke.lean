module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Impulse.Travel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Moment

/-!
# Stroke calculus

* Lie brackets on the operators.
* Contragredient formula; travel lemmas for periods seen in homological coordinates.
* Trimming to weight −2.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher

open Module Filter Plate
open scoped Topology

variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  {r : GalAbs ℚ → End ℂ M}

section

/-- The contragredient. -/
def counter (r : GalAbs ℚ → End ℂ M) (g : GalAbs ℚ) : End ℂ (Dual ℂ M) :=
  (r g⁻¹).dualMap

omit [FiniteDimensional ℂ M] in
lemma LocalRep.counter (hr : LocalRep r) : LocalRep (counter r) := by
  constructor
  · ext e v
    change e (r (1⁻¹) v) = e v
    rw [inv_one, hr.one, End.one_apply]
  · obtain ⟨H, h⟩ := hr.exists_repOn
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod H.mem_nhds_one H.mem_nhds_one] with p hp
    ext e v
    change e (r (p.1*p.2)⁻¹ v) = e (r p.2⁻¹ (r p.1⁻¹ v))
    rw [mul_inv_rev, h.mul (H.inv_mem hp.2) (H.inv_mem hp.1), End.mul_apply]

lemma LocalRep.pulses_inv (hr : LocalRep r) (e : Dual ℂ M) (v) :
    Pulses (fun g => e (r g⁻¹ v)) :=
  hr.counter.pulses (evalEquiv ℂ M v) e

end

namespace Impulse

variable (t s : Impulse)

lemma diff
    (e : GalAbs ℚ → Dual ℂ M) (v : GalAbs ℚ → M)
    (he : ∀ w, Pulses (fun g => e g w))
    (hv : ∀ L : Dual ℂ M, Pulses (fun g => L (v g))) :
    t.apply (fun g => e g (v g)) =
      t.apply (fun g => e g (v 1)) + t.apply (fun g => e 1 (v g)) := by
  let b := Module.finBasis ℂ M
  have expand (e' : GalAbs ℚ → Dual ℂ M) (v' : GalAbs ℚ → M) :
      t.apply (fun g => e' g (v' g)) =
        ∑ i, t.apply (fun g => b.coord i (v' g) * e' g (b i)) := by
    rw [← map_sum]
    refine congrArg _ (funext fun g => ?_)
    rw [Finset.sum_apply]
    calc
      _ = e' g (∑ i, b.repr (v' g) i • b i) := by rw [Basis.sum_repr]
      _ = _ := by rw [map_sum]; simp only [map_smul]; rfl
  rw [expand, expand e (fun _ => v 1), expand (fun _ => e 1), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [t.product (hv _) (he _), t.scale]
  rw [show (fun g => b.coord i (v g) * e 1 (b i)) =
    (fun g => e 1 (b i) * b.coord i (v g)) from funext fun _ => mul_comm .., t.scale]

lemma apply_inv (hr : LocalRep r) (e : Dual ℂ M) (v) :
    t.apply (fun g => e (r g⁻¹ v)) = -e (kick r t v) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, row_kick]
  have h := t.diff (fun g => e ∘ₗ r g) (fun g => r g⁻¹ v)
    (hr.pulses e) (fun L => hr.pulses_inv L v)
  simp only [inv_one, hr.one, LinearMap.comp_apply, End.one_apply] at h
  rw [← h]
  obtain ⟨H, h⟩ := hr.exists_repOn
  refine (t.same ?_).trans (t.const (e v))
  filter_upwards [H.mem_nhds_one] with g hg
  rw [← End.mul_apply, h.cancel hg, End.one_apply]

lemma kick_counter (hr : LocalRep r) (e : Dual ℂ M) (v) :
    kick (counter r) t e v = -e (kick r t v) :=
  (t.row_kick _ (evalEquiv ℂ M v) e).trans (t.apply_inv hr e v)

/-- Travel lemma for periods seen through cycles. -/
lemma travel_inv {x : ℂ} (hr : LocalRep r) (e : Dual ℂ M) (v)
    (h : See x (fun g => e (r g⁻¹ v)))
    (hs : ∀ w, kick r t (kick r t w) = 0) :
    t.journey.Travel x (e v - e (kick r t v)) := by
  rw [sub_eq_add_neg, ← kick_counter _ hr]
  apply travel hr.counter (evalEquiv ℂ M v) e h
  ext w
  rw [kick_counter _ hr, kick_counter _ hr, hs, map_zero, neg_zero, neg_zero, LinearMap.zero_apply]

/-- An impulse giving the Lie bracket in every action — the derivative of conjugation. -/
def bracket : Impulse :=
  collect t.apply s.turn

lemma kick_bracket (hr : LocalRep r) (v) :
    kick r (t.bracket s) v = kick r t (kick r s v) - kick r s (kick r t v) := by
  apply test_rows
  intro e
  rw [bracket, row_collect, map_sub, sub_eq_add_neg, ← LinearMap.comp_apply e (kick r s),
    ← t.apply_inv hr, row_kick]
  have h := t.diff (fun g => e ∘ₗ r g) (fun g => kick r s (r g⁻¹ v)) (hr.pulses e)
    (fun L => hr.pulses_inv (L ∘ₗ kick r s) v)
  simp only [inv_one, hr.one, LinearMap.comp_apply, End.one_apply] at h
  refine (t.same ?_).trans h
  obtain ⟨H, hr⟩ := hr.exists_repOn
  filter_upwards [H.mem_nhds_one] with g hg
  rw [s.kick_turn _ H.mem_nhds_one hr hg]

open Weight

/-- Trim to weight −2. -/
def bell : Impulse :=
  collect (mean Fr.filter) fun f => t.trim f.q (· = -2) f.g

lemma bell_preserve (hr : LocalRep r)
    (h : ∀ᶠ f in Fr.filter, ∀ v, r f.g (kick r t (r (f.g⁻¹) v)) =
      (f.q : ℂ) • kick r t v) :
    kick r t.bell = kick r t := by
  obtain ⟨H, hr⟩ := hr.exists_repOn
  ext v
  apply kick_collect_eq
  filter_upwards [h, Fr.tendsto_g.eventually H.mem_nhds_one] with f h hf
  apply test_rows
  intro e
  rw [t.row_trim _ _ H.mem_nhds_one hr hf]
  have tone : Tone (f.q : ℂ)
      (fun n => e ((r f.g ^ n) (kick r t ((r f.g⁻¹ ^ n) v)))) := by
    rw [Tone, End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, sub_eq_zero]
    ext n : 1
    simp only [Tone.shift_apply, LinearMap.smul_apply, End.one_apply, Pi.smul_apply]
    rw [pow_succ, pow_succ', End.mul_apply, End.mul_apply, h, map_smul, map_smul]
  rw [tone.listen_eq, Set.indicator_of_mem
    (show (f.q : ℂ) ∈ {z | wt f.q z = -2} from wt_self f.one_lt_q)]
  simp

lemma bell_zero (hr : LocalRep r)
    (h : ∀ᶠ f in Fr.filter, ∀ z w, (r f.g).HasEigenvalue z → (r f.g).HasEigenvalue w →
      wt f.q z - wt f.q w ≠ -2) :
    kick r t.bell = 0 := by
  ext v
  apply kick_collect_eq
  obtain ⟨H, hr⟩ := hr.exists_repOn
  filter_upwards [h, Fr.tendsto_g.eventually H.mem_nhds_one] with f h hf
  rw [t.trim_avoid _ _ H.mem_nhds_one hr hf h]

lemma bell_stationary
    {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
    (hx : X.Eligible) {z : ℂ} (hz : X.Period z)
    (h : ∀ᶠ f in Fr.filter, ∀ z w, (X.rhoC f.g).HasEigenvalue z → (X.rhoC f.g).HasEigenvalue w →
      wt f.q z - wt f.q w ≠ -2) :
    z ∈ t.bell.journey.stationary := by
  have := X.finite
  obtain ⟨e, v, hv, rfl⟩ := hz
  have hr := rhoC_localRep X
  have ht := travel (t := t.bell) hr _ _ (see hx e hv)
  rw [t.bell_zero hr h] at ht
  rw [LinearMap.zero_apply, LinearMap.zero_apply, add_zero] at ht
  exact ht rfl

end Impulse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
