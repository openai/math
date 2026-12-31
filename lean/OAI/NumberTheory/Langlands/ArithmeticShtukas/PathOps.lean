module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Crosswalk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park

/-!
# Flight geometry of parkable paths

Take the lag **after** each year. Paths give flights to their
remote plan (long plan with two visits). Remote colors are eligible
by `SparkPlan`.

For comparisons at two paths through their shared helper visit
the critical observation is this: the starting palette of the
reference path may be moved *first* by the comparison motion.
Then that moved palette and the intended target palette are twined also
along the comparison path motion. We needn't move the target or check
that new target colors are eligible at both primary visits.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

section Compact

variable {x y : Lander g K s I}

omit [Evaluators K] in
private lemma converges (m : I → s.Packet → TimeGroup K) (d)
    (h : Tendsto (fun i => g.lag s (m i)) U.f (𝓝 d)) :
    ∃ e, Tendsto m U.f (𝓝 e) := by
  obtain ⟨k, _, hk⟩ : ∃ k ∈ Set.univ, Tendsto (fun i a => (m i a).2) U.f (𝓝 k) :=
    isCompact_univ.ultrafilter_le_nhds'
      (U.ultra.map (fun i a => (m i a).2)) (show Set.univ ∈ U.f from univ_mem)
  refine ⟨fun a => (Multiplicative.ofAdd (d (.inr (s.head a))), k a),
    tendsto_pi_nhds.mpr fun a => ?_⟩
  rw [Prod.tendsto_iff]
  refine ⟨?_, tendsto_pi_nhds.mp hk a⟩
  have h' := tendsto_pi_nhds.mp h (.inr (s.head a))
  simp only [Config.lag_inr, s.pack_head] at h'
  exact h'

lemma Lander.lag_motion (x : Lander g K s I) (i) :
    g.lag s (x.motion i) = x.lag i :=
  g.lag_frobs ..

lemma Lander.Meets.compares (h : x.Meets y U) :
    ∃ e, x.Compares y U e := by
  obtain ⟨_, _, _, _, ht⟩ := h.offset
  refine converges _ _ (ht.congr fun i => ?_)
  simp [Config.lag_mul, Config.lag_inv, lag_motion, sub_eq_add_neg]

lemma Lander.Compares.lag {e} (h : x.Compares y U e) :
    Tendsto (x.lag - y.lag) U.f (𝓝 (g.lag s e)) := by
  refine (((g.continuous_lag s).tendsto e).comp h).congr fun i => ?_
  simp [Config.lag_mul, Config.lag_inv, lag_motion, sub_eq_add_neg]

end Compact

namespace Lander

variable {L : Type} {W : UFrame L}
    {x y z : Lander g K s L} {v : L → Vista g K} {e : s.Packet → TimeGroup K}
    {b : U.Branch V} {r : V.Reindex W}

/-- Lag taken after year. -/
def Late (b : U.Branch V) (r : V.Reindex W) : Prop :=
  ∀ᶠ i in U.f, Tendsto r (b.over i).f W.f

lemma Path.flight (h : Path S W x y v) (hl : Late b r) :
    g.Flight S s b (x.motion ∘ r) ((x.map r).remote (y.map r) (v ∘ r)) where
  stabilizes := r.tendsto.eventually h.primary.visit.restores
  visits a ha := by
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨_, rfl, h.prime, hl.mono (fun _ hi => h.primary.map ⟨_,hi⟩), 1,
        .of_forall fun i => tendsto_const_nhds.congr fun j => ?_⟩
      exact (mul_inv_cancel (x.motion (r j))).symm
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨d, hd⟩ := h.toMeets.compares
    exact ⟨_, rfl, h.helper_prime, hl.mono (fun _ hi => h.helper.map ⟨_,hi⟩), d,
      hl.mono fun _ hi => Tendsto.comp hd hi⟩

lemma Compares.near (h : x.Compares z W e) (hl : Late b r) :
    g.WindNear s b (x.motion ∘ r) (fun j => e * z.motion (r j)) := by
  filter_upwards [hl] with i hi
  have h' := (Tendsto.comp h hi).mul_const e⁻¹
  rw [mul_inv_cancel] at h'
  simpa [Function.comp_def, mul_assoc] using h'

lemma Compares.twine (h : x.Compares z W e) (hl : Late b r)
    {p : Ramp g.clock I} {q : Ramp g.clock J}
    (ht : g.Twine s b (x.motion ∘ r) p q) :
    g.Twine s b (z.motion ∘ r) (g.relagRamp s (fun _ => e) p) q where
  shape := ht.shape
  weft a ha := Config.Weft.relag_iff.mpr ((h.near hl).weft (ht.weft a ha))

end Lander
end OAI.NumberTheory.Langlands.ArithmeticShtukas
