module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Sound

/-!
# From `Reads` to the local fast-shift characterization
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open SharedCat FM Jump
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {p : Nat.Primes} {X : C}
  {L : Levels} {W : Windows p (len : C → ℝ) L}
  {M : Type} {k : Keys (Cp p) M W} {i : L.Index} {μ : M} {rev : Bool}
  {u : Pitch} {c : Console (Cp p) (End (W.V i)) u}

open Phase (wave)
open Set

/-- Fit the given measurable band, as far as relevant, inside a spec
band without losing the wave bounds. -/
lemma fit_speed (A : Actor p X) {S : Set ℝ} (hS : MeasurableSet S) {f : El X}
    (hf : f ∈ A.space S) (hn : f ≠ 0) {j lo hi}
    (h : ∀ x ∈ S, wave p j x ∈ Icc lo hi) :
    ∃ B, Valid p B ∧ lo ≤ slow p B j ∧
      ((p : ℕ) : ℝ)^j * B.snd ≤ hi ∧ f ∈ A.space (times B) := by
  let E := S ∩ Ico 0 (Phase.period p)
  have hE := hS.inter (show MeasurableSet (Ico 0 (Phase.period p)) from measurableSet_Ico)
  have ef : A.time E ❯ f = f := by
    rw [A.time.inter hS measurableSet_Ico, A.range, mul_one]
    exact Actor.mem_space.mp hf
  have : E.Nonempty := by
    by_contra! hn'
    rw [hn', A.time.empty, zero_act] at ef
    exact hn ef.symm
  obtain ⟨x,hx⟩ := this
  have hp := p.prop.pos
  let q := ((p : ℕ) : ℝ)^j
  have hq : 0 < q := by unfold q; positivity
  let l := max ((p : ℕ) : ℝ)⁻¹ (lo / q)
  let r := min 1 (hi / q)
  have enc (y) (hy : y ∈ E) : Real.exp (-y) ∈ Icc l r := by
    have ⟨a,b⟩ := h y hy.1
    refine ⟨max_le ?_ ((div_le_iff₀' hq).mpr a), le_min ?_ ((le_div_iff₀' hq).mpr b)⟩
    · have e := Real.exp_le_exp.mpr (neg_le_neg hy.2.2.le)
      rwa [Real.exp_neg,Phase.period,Real.exp_log (by positivity)] at e
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.2.1)
  let B : Band := ⟨(l,r), (enc x hx).1.trans (enc x hx).2⟩
  refine ⟨B, ⟨le_max_left .., min_le_left ..⟩, (div_le_iff₀' hq).mp (le_max_right ..),
    (le_div_iff₀' hq).mp (min_le_right ..), Actor.mem_space.mpr ?_⟩
  have em : E ⊆ times B := fun y hy => enc y hy
  have hm : MeasurableSet (times B) := measurableSet_Icc.preimage measurable_id'.neg.exp
  rw [← ef, ← mul_act, ← A.time.inter hm hE, inter_eq_self_of_subset_right em]

lemma Reads.resonates {a : Action (timbre p) len (W.V i)}
    (r : Reads k i a) (s : Sounds k i μ rev c) :
    a.actor.Resonates c i.dur where
  time S := c.central_of fun _ _ => by rw [← s.taylor]; exact r.commute (.inl S) ..
  scalar t := c.central_of fun _ _ => by rw [← s.taylor]; exact r.commute (.inr t) ..
  near {x j lo hi w} hl hr hw := by
    have cv : Continuous (wave p j) := by unfold wave; fun_prop
    refine ⟨_, cv.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (max_lt hl (lt_sub_iff_add_lt.mp hw)) hr), ?_⟩
    intro S hS sub b I J hI hJ hwide hh hj f hf
    obtain ⟨ht,hf⟩ := FM.mem_inf.mp hf
    by_cases hz : f = 0
    · simp [hz]
    obtain ⟨B,hB,hlo,hhi,hfB⟩ := fit_speed a.actor hS ht hz
      (lo := max lo (w + i.dur)) (hi := hi) (j := j) (fun _ h => sub h)
    have ⟨le,gew⟩ := max_le_iff.mp hlo
    have ge := le_sub_iff_add_le.mpr gew
    have posI : 0 < I.length := by
      by_contra! e
      rw [c.band_zero (e.antisymm I.length_nonneg)] at hf
      exact hz ((FM.mem_bot _).mp hf)
    have posJ : 0 < J.length := by
      apply sub_pos.mpr
      linarith [I.fst_le_snd]
    have ha := r.fast μ rev B hB j I J
      ⟨s.span.mpr hI, s.span.mpr hJ, posI, posJ, hwide.trans ge,
        hh.trans (add_le_add le_rfl le), (add_le_add le_rfl hhi).trans hj⟩ b
    rw [residue_eq,s.H,s.taylor,s.jet] at ha
    refine FM.le_iff.mp (sup_le_sup (c.van_anti _ ge) le_rfl) ?_
    exact sends_push.mpr ha (FM.mem_inf.mpr ⟨hfB,hf⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
