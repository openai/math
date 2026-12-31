module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.CoreContract
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut.LawSourceProduction
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.LawSourceCandidate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Cue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Law pattern

Select what is to be shared across an AF row and hence across cores.
The contract is uniform on `row.reply`: no continuity of the choice
of asymptotic constants needs to be invoked after row extraction.
To target finitely many labels we have two additional devices:

* the cue: it lets us declare a label safe as soon as we see
  success at a finite stage;
* thinning: preserve these finite-stage successes near the chosen
  labels. This uses the angle continuity in `Achieved` and works
  across *all* replies with inputs close enough to the sample’s,
  not just a selected approximating sequence of replies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section

section
namespace Law
open SmoothBranching SmoothBranching.Extensions

open Core CoreOut SmoothBranching.ADS.Star _root_.Filter _root_.Set
open scoped Topology

local notation "G" => (Set.ofPred (fun x : V 3 => rad x = 1))

@[reducible] def pattern [Candidate] : Pattern where
  Code := Tune × Cue
  holds p c :=
    Candidate.challenge.chases p.1.L p.1.j ∧ Windowable c p.1.j ∧
    p.2.Ready c ∧ ∀ S, (p.2.promise S).Prize p.1.j p.1.L⁻¹

/-- From an achieved launch to targeted row production. -/
private lemma productive [Candidate] {k} : @Achieved pattern k →
    ∃ L j, Candidate.challenge.chases L j ∧ Productive k j L⁻¹ := by
  rintro ⟨row, ⟨tune,q⟩, hv, hr, ok⟩
  obtain ⟨hc, _, ready, prize⟩ := ok _ hv.sample
  change q.Ready row.sample at ready
  refine ⟨tune.L, tune.j, hc, ?_⟩
  let S := interior (q.safe row.sample)
  refine ⟨row, S, hv, isOpen_interior, ready.dense.trans (closure_mono ?_), ?_⟩
  · rintro x ⟨hx, n, hn⟩
    refine ⟨hx, mem_interior_iff_mem_nhds.mpr ?_⟩
    have h := (hv.cert hv.sample).horizon.cd_flow (ready.beat n) hx
    filter_upwards [(h.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually (ready.zone.mem_nhds hn)] with y hy
    exact ⟨n, hy⟩
  intro Z hz hs
  obtain ⟨K, hk, hz', hks⟩ := exists_compact_between hz.isCompact isOpen_interior
    (hs.trans inter_subset_right)
  have cmp : IsCompact (G ∩ K) := hk.inter_left (isClosed_eq continuous_rad continuous_const)
  obtain ⟨o, ho, e, all⟩ : ∃ o : Offer, o.Valid (k + 50000) ∧ o.sample = row.sample ∧
      ∀ c, o.reply c → row.reply c ∧ ∀ x ∈ G ∩ K, x ∈ q.safe c := by
    refine hv.toValid.thin _ ?_
    intro c hc ht
    refine cmp.eventually_all fun x hx => ?_
    obtain ⟨n, hn⟩ := interior_subset (hks hx.2)
    have h := (hr c hc ht _ (ready.beat n) x hx.1).tendsto
    filter_upwards [(h.comp (tendsto_fst.prodMk
      (tendsto_const_nhds.prodMk_nhds tendsto_snd))).eventually (ready.zone.mem_nhds hn)] with y hy
    exact ⟨n, hy⟩
  refine ⟨⟨o, row.leg, row.mass⟩, q.promise (interior K),
    ⟨ho, hv.leg, e.symm ▸ hv.sample_match⟩, e, rfl,
    by rw [ready.promise]; exact isOpen_interior, by rwa [ready.promise], prize _, ?_⟩
  intro c hc
  obtain ⟨_, hw, h, _⟩ := ok _ (all c hc).1
  exact ⟨h.success _ (fun x hx => (all c hc).2 x ⟨hx.1, interior_subset hx.2⟩), hw⟩

/-- Solve the quantitative challenge. Negating the desired uniform
width assertion gives a cofinal sequence of orders to try for each
width; run the calibration and launch with that challenge. -/
lemma production [Stat.StochasticTarget]
    (h : ∀ [Target] [Candidate] [CandidateOK], 50100 ≤ Target.r →
      @Achieved pattern (Target.r - 50000)) : Production where
  exists_row k hk := by
    by_contra! no
    obtain ⟨Q, win⟩ := Stat.StochasticTarget.exists_target
    let : Target := ⟨k + 50000, by omega⟩
    let : Candidate := {
      Q := Q
      challenge := {
        chases L j := ¬ Productive k j L⁻¹
        often := (eventually_gt_atTop (0:ℝ)).mono fun _ hL => no _ (inv_pos.mpr hL)
      }
    }
    have : CandidateOK := ⟨win⟩
    have high : 50100 ≤ k + 50000 := by omega
    obtain ⟨_, _, hc, yes⟩ := productive (h high)
    exact hc ((show Target.r - 50000 = k from Nat.add_sub_cancel ..) ▸ yes)

end Law
end

namespace Assembly.Core

attribute [scoped instance] BlackHoleFormation.Law.pattern

end Assembly.Core

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
