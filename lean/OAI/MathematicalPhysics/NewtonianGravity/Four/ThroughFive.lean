module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Law
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Gaussian
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Small
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Pos.Lifetime
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.Exclusions
import OAI.MathematicalPhysics.NewtonianGravity.Four.Windows
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow

/-!
# Finite readings through five bodies

`Results.short` in general; in particular `Results.computable_through_five`,
Theorem 1.1(i). Doesn't require the existential construction of Papers II, III and I.

Lower approximations for the reading law are in `Finite.Law`.
Here we combine them with computability of survival: from the exclusions for
admissible levels or, in the radial exception, semidecision (up to null events)
of failure to survive.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

open MeasureTheory Filter Topology

/-! ## Finite tables -/

namespace TVEffective

variable {o o' : Oracle} {α β : Type} [Rep α] [Rep β] {p : α → ℝ} {x : ℝ}

theorem mono (hp : TVEffective o p) (h : Comp o' o) : TVEffective o' p := by
  obtain ⟨k, w, hk, hw, rest⟩ := hp
  exact ⟨k, w, hk.mono h, hw.mono h, rest⟩

theorem pullback {f : β → α} {g : α → β} (hp : TVEffective o p)
    (hf : Comp o f) (hg : Comp o g) (h : Function.LeftInverse g f) :
    TVEffective o (p ∘ f) := by
  obtain ⟨k, w, hk, hw, hn, hz, hs⟩ := hp
  refine ⟨fun j => (k j).map g, fun j i => w j (f i), by effective, by effective,
    fun _ _ => hn .., fun j i hi => hz _ _ (fun he => hi (List.mem_map.mpr ⟨_, he, h i⟩)),
    fun j => ?_⟩
  obtain ⟨_, hlt, hw⟩ := hs j
  have hsub := hw.summable.comp_injective h.injective
  refine ⟨_, ?_, hsub.hasSum⟩
  rw [← hw.tsum_eq] at hlt
  exact lt_of_le_of_lt (Summable.tsum_le_tsum_of_inj f h.injective (fun _ _ => abs_nonneg _)
    (fun _ => le_rfl) hsub hw.summable) hlt

variable [Disc α]

theorem total (hp : TVEffective o p) (hs : HasSum p x) : Comp o x := by
  classical
  obtain ⟨k, w, hk, hw, -, hz, hw'⟩ := hp
  have : Comp o (fun _ : Unit => x) := by
    apply Comp.of_error (s := fun _ j => ∑ i ∈ (k j).toFinset, (w j i : ℝ))
      (e := fun _ j => 2⁻¹ ^ j)
    · effective
    · effective
      exact fun _ => two_ne_zero
    · intro _ j
      obtain ⟨_, hlt, hε⟩ := hw' j
      apply le_trans _ hlt.le
      refine (hs.sub (hasSum_sum_of_ne_finset_zero ?_)).norm_le_of_bounded hε (fun _ => le_rfl)
      intro i hi
      rw [hz _ _ (mt List.mem_toFinset.mpr hi), Rat.cast_zero]
    · exact fun _ _ h => exists_pow_lt_of_lt_one h (by norm_num)
  exact this.app (Disc.comp ())

/-- Lower approximations suffice if the total mass is computable: search for a large enough
subtotal; its deficit bounds the total error. -/
theorem of_lower (hp : Comp o (fun w => lower (p w))) (hn : ∀ w, 0 ≤ p w)
    (hs : HasSum p x) (hx : Comp o x) : TVEffective o p := by
  classical
  obtain ⟨q, hq, -, hle, hlim⟩ := hp.approx_lower
  let enough (n : ℕ) (a : List α × ℕ) :=
    x - 2⁻¹ ^ n < ∑ w ∈ a.1.toFinset, (q w a.2 : ℝ)
  have : Comp o enough := by
    unfold enough; effective
    exact fun _ => two_ne_zero
  obtain ⟨a, ha, ht⟩ := this.search fun n => by
    obtain ⟨k, hk⟩ := (hs.eventually
      (lt_mem_nhds (sub_lt_self x (show 0 < (2 : ℝ)⁻¹ ^ n by positivity)))).exists
    obtain ⟨s, hs⟩ := ((tendsto_finsetSum k (fun w _ => hlim w)).eventually
      (lt_mem_nhds hk)).exists
    exact ⟨(k.toList, s), by simpa only [enough, Finset.toList_toFinset] using hs⟩
  let weight n w := if w ∈ (a n).1 then max 0 (q w (a n).2) else 0
  have hz n w (h : w ∉ (a n).1) : weight n w = 0 := ite_eq_right h
  refine ⟨fun n => (a n).1, weight, by effective, by unfold weight; effective, ?_, hz, ?_⟩
  · intro n w
    unfold weight
    split
    · exact le_max_left ..
    · exact le_rfl
  · intro n
    let S := (a n).1.toFinset
    refine ⟨x - ∑ w ∈ S, (weight n w : ℝ), ?_, ?_⟩
    · rw [sub_lt_comm]
      refine lt_of_lt_of_le (ht n) (Finset.sum_le_sum fun w hw => Rat.cast_le.mpr ?_)
      unfold weight; rw [ite_eq_left (List.mem_toFinset.mp hw)]
      exact le_max_right ..
    · refine (hs.sub (hasSum_sum_of_ne_finset_zero ?_)).congr_fun ?_
      · intro w hw
        rw [hz _ _ (mt List.mem_toFinset.mpr hw), Rat.cast_zero]
      · intro w
        apply abs_of_nonneg
        rw [sub_nonneg]
        unfold weight
        split
        · rw [Rat.cast_max, Rat.cast_zero]
          exact max_le (hn w) (hle w _).le
        · rw [Rat.cast_zero]
          exact hn w

end TVEffective

/-! ## Radial exception -/

variable {o : Oracle} {N d n : ℕ} {m : Mass (Fin N)} {l : Level d}
    {μ : Measure (Phase (Fin N) d)} {r : Readings N d n}

/-- Survival in the radial exception: a.e., non-survival can be certified
by a strict test for collision strictly before the horizon. -/
private lemma collision_test (h : Setup m d) (hm : Comp o m)
    (hn : N = 2) (E : ℝ) (s : Side) {a : ℝ} (ha : Comp o a) (ha' : 0 ≤ a) :
    Detection.Decides o (m.vol (.joint E 0)) (fun _ : Unit => (m.vf d).source (s.time a)) := by
  refine ⟨by effective, fun _ => {z | ∃ t : ℚ, (0 : ℝ) < t ∧ (t : ℝ) < a ∧
    ∃ _ : s.time t ∈ (m.vf d).times z,
      let x := (m.vf d).flow (s.time t) z
      m.inertia x.1 + (a - t) * s.time (m.pairing x.1 x.2) < 0}, ?_, ?_⟩
  · effective
    exact fun x => x.property
  · intro _
    have := h.nontrivial
    filter_upwards [m.ae_mem_locus _, h.pos.ae_life_ne _ s (a := ENNReal.ofReal a)
      ENNReal.ofReal_ne_top] with z hz hne
    obtain ⟨ho, hc, -, hj, -⟩ := m.mem_locus_joint.mp hz
    rw [not_iff_comm] -- ¬survives ↔ cert
    symm
    change _ ↔ s.time a ∉ (m.vf d).times z
    rw [(m.vf d).time_mem_times s ha', not_lt, le_iff_lt_or_eq, or_iff_left hne,
      h.pos.binary_life_lt ((Fintype.card_fin _).trans hn) ho hc hj]
    simp only [exists_prop]

private lemma radial (h : LevelExperiment m l μ) (hn : N = 2)
    {E : ℝ} (hl : l = .joint E 0) (hr : r.Effective (volumeOracle m l)) :
    Comp (volumeOracle m l) (μ.real (r.source m)) := by
  have := h.prob
  have hm := Comp.volumeOracle_masses m l
  have past := collision_test h.toSetup hm hn E .past (EffReal.comp_neg.app hr.lo)
    (neg_nonneg.mpr r.span.1)
  rw [Side.time_past, neg_neg] at past
  have future := collision_test h.toSetup hm hn E .future hr.hi r.span.2
  subst l
  exact ((past.inter future).price h.density.ac h.comp).app (Disc.comp ())

/-! ## Survival and the law -/

private lemma survival (h : LevelExperiment m l μ)
    (hn : N ≤ 5) (hr : r.Effective (volumeOracle m l)) :
    Comp (volumeOracle m l) (μ.real (r.source m)) ∧
      (μ.real (r.source m) = 1 ∨ N = 2 ∧ d = 2 ∧ ∃ E, l = .joint E 0) := by
  have := h.prob
  rcases h.pos.admissible_or_exception (by rw [Fintype.card_fin]; exact h.count)
      h.dim h.ae_locus.exists with hl | ⟨hN, hd, E, hl⟩
  · have hae : r.source m =ᵐ[μ] Set.univ := by
      apply ae_eq_univ.mpr
      apply h.density.ac.ae_le
      filter_upwards [(One.exclusions h.count h.dim h.pos h.total hl).ae_complete hn] with z hz
      have has t := completeEnds_subset_source t (mem_completeEnds.mpr hz)
      exact ⟨has _, has _⟩
    rw [measureReal_congr hae, probReal_univ]
    exact ⟨by effective, Or.inl rfl⟩
  · rw [Fintype.card_fin] at hN
    exact ⟨radial h hN hl hr, Or.inr ⟨hN, hd, E, hl⟩⟩

namespace Results

/-- Finite readings through five bodies. -/
theorem short : ShortLaws := by
  intro N d n m l μ h hN r hn hr
  have := h.prob
  have hs := survival h hN hr
  have ht := TVEffective.of_lower (hr.lower_law h) (fun _ => measureReal_nonneg)
    (r.hasSum_law m μ) hs.1
  have hc : TVEffective (volumeOracle m l) (r.consensus m μ) :=
    TVEffective.pullback (p := r.law m μ) ht (f := fun w _ => w) (g := fun u => u ⟨0, hn⟩)
      (by effective) (by effective) (fun _ => rfl)
  exact ⟨ht, hc, hc.total (r.hasSum_consensus m μ hn), hs⟩

open Readings

theorem computable_through_five (h : Experiment m μ)
    (hN : N ≤ 5) {t : ℝ} (ht : Comp (massOracle m) t) (a : Coordinate N d) :
    (∀ᵐ z ∂μ, ∃ w, z ∈ outputEvent m t a w) ∧
      TVEffective (massOracle m) (outputLaw m μ t a) := by
  have := h.prob
  obtain ⟨-, tv, -, -, hp⟩ :=
    short h hN Nat.zero_lt_one (effective_tuple (fun _ => a) ht)
  rw [tuple_source] at hp
  have hae : (m.vf d).source t ∈ ae μ := by
    rw [mem_ae_iff_prob_eq_one ((m.vf d).isOpen_source t).measurableSet,
      ← ENNReal.toReal_eq_one_iff]
    exact hp.resolve_right (by rintro ⟨-, -, _, he⟩; cases he)
  refine ⟨Eventually.mono hae (fun _ hz => ⟨_, hz, rfl⟩), ?_⟩
  unfold outputLaw
  rw [← tuple_agree]
  exact tv

theorem gaussian_through_five (hN : 2 ≤ N) (hd : d = 2 ∨ d = 3)
    (hn : N ≤ 5) (a : Coordinate N d) :
    let m := equalMass N
    let μ := gaussianLaunch N d
    (∀ᵐ z ∂μ, ∃ w, z ∈ outputEvent m 1 a w) ∧ TVEffective 0 (outputLaw m μ 1 a) :=
  have h := computable_through_five (equal_experiment hN hd) hn (t := 1) (by effective) a
  ⟨h.1, h.2.mono (equal_comp N)⟩

end Results
end OAI.MathematicalPhysics.NewtonianGravity.Four
