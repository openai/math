module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Uncolored
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Disintegrate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Line

/-!
# Recovering masses at prime powers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level} {C : Casting} {ω : Sample}

variable (v : FPlace F) {j : ℕ}

def atTick (j : ℕ) (g : F.G) : F.Time := ⟨beat v j,g⟩

lemma atTick_mass (g : F.G) :
    gamma F (.finite v) {atTick v j g} = ENNReal.ofReal (weight v j g) := by
  rw [show atTick v j g = atom v j g from TimeType.ext (by simp [atTick, beat_eq]) rfl]
  exact gamma_finite_atom ..

def price : ℝ≥0∞ := ENNReal.ofReal (Real.log v.p / v.ramificationIdx ℚ)

lemma atTick_eq (hj : 0 < j) (g : F.G) :
    gamma F (.finite v) {atTick v j g} = (v.frobCoset ℚ j).indicator (fun _ => price v) g := by
  rw [atTick_mass]
  by_cases hg : g ∈ v.frobCoset ℚ j
  · rw [indicator_of_mem hg, weight_ne_zero_eq _ (by positivity) hg, min_eq_left, mul_one]
    · rfl
    · exact Real.one_le_exp (mul_nonneg (by positivity) (log_pos v).le)
  rw [indicator_of_notMem hg, weight_eq_zero _ hg, ENNReal.ofReal_zero]

lemma free_tick (hj : 0 < j) (g : F.G) : Free (atTick v j g) := by
  obtain ⟨L,h,hL⟩ := ((eventually_ge_atTop F).and (Level.eventually_inertiaDeg_gt v.p j)).exists
  refine ⟨fun e => (beat_pos v hj).ne' (congrArg TimeType.t e), L,h,?_⟩
  rw [gammaTotal_apply]
  apply ENNReal.tsum_eq_zero.mpr
  intro w
  refine mul_eq_zero_of_right _ ?_
  by_cases hw : w.below ℚ = (Place.finite v).below ℚ
  · obtain x|x := w; swap; · cases hw
    have e : x.below ℚ = v.below ℚ := Place.finite.inj hw
    have nx : 1 ∉ x.frobCoset ℚ j := by
      rw [x.one_mem_frobCoset ℚ]
      have xe : x.p = v.p := by simpa using congrArg FPlace.p e
      exact_mod_cast (Nat.not_dvd_of_pos_of_lt hj (hL x xe))
    apply measure_mono_null (t := {atTick x j 1})
    · exact fun y hy => TimeType.ext ((trail_t _ hy).trans (by simp [atTick,beat,e])) hy.1
    rw [atTick_eq x hj,indicator_of_notMem nx]
  · refine measure_mono_null ?_ (gamma_wrong _ hw)
    intro y hy
    change y.t ∈ window ((Place.finite v).below ℚ)
    rw [trail_t _ hy]
    exact beat_mem v hj

lemma Law.tick_mean (hc : C.Law) (hj : 0 < j) (g : F.G) :
    Paid C.P ((C.event F (.finite v)).indicator fun ω => C.xi F ω {atTick v j g})
      (ENNReal.ofReal (F.mass (.finite v)) * (v.frobCoset ℚ j).indicator (fun _ => price v) g) := by
  rw [← atTick_eq v hj]
  refine hc.disintegrate (free_tick v hj g) ?_ _
  filter_upwards [hc.trueAxis] with ω h res
  obtain ⟨_,a⟩ := h
  refine measure_mono_null ?_ (a.dark_nz res F)
  exact singleton_subset_iff.mpr (beat_pos v hj).ne'

lemma Scene.power (S : C.Scene ω) {x : F.Time} (pos : 0 < x.t) {n : ℕ} (hn : 0 < n) :
    C.xi F ω {x} ≤ C.xi F ω {x^n} := by
  have good {m : ℕ} (hm : 0 < m) : Good ({x^m} : Set F.Time) := by
    have : 0 < (x^m).t := by simp; positivity
    exact ⟨isCompact_singleton,fun e => this.ne (congrArg TimeType.t e)⟩
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have step := S.composes F {x^n} {x} 1 (good hn)
      (by simpa using good (m := 1) one_pos)
    rw [singleton_mul_singleton, ← pow_succ] at step
    have e := step (good (by omega)) (by
      rw [disjoint_singleton,pow_succ]
      simpa [eq_comm] using (good (m := 1) one_pos).2) one_pos (by
        simp
        exact Real.one_le_exp (by simp; positivity))
    rw [ENNReal.ofReal_one,one_mul] at e
    exact (le_min ih le_rfl).trans e

def root (v : FPlace F) (j : ℕ) := atTick v (j * Nat.card F.G) 1

lemma Law.same (hc : C.Law) (hj : 0 < j) (g : F.G) :
    ∀ᵐ ω ∂C.P, C.Lit ω (.finite v) →
      C.xi F ω {atTick v j g} =
        (v.frobCoset ℚ j).indicator (fun _ => C.xi F ω {root v j}) g := by
  have a := hc.tick_mean v hj g
  by_cases h : g ∈ v.frobCoset ℚ j
  · let n := Nat.card F.G
    have hn : 0 < n := Nat.card_pos
    have h' : 1 ∈ v.frobCoset ℚ ((j*n : ℕ) : ℤ) := by
      simpa [n,pow_card_eq_one'] using v.zpow_mem_frobCoset ℚ h n
    have b := hc.tick_mean v (mul_pos hj hn) 1
    rw [indicator_of_mem h] at a
    rw [indicator_of_mem h'] at b
    have e : atTick v (j * n) 1 = atTick v j g ^ n := by
      ext
      · simp [atTick,beat_eq]; ring
      · simp [atTick,n]
    have sat := a.saturate b (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (by
      filter_upwards [hc.scene] with ω s
      rw [e]
      by_cases k : ω ∈ C.event F (.finite v)
      · rw [indicator_of_mem k,indicator_of_mem k]
        exact s.power (beat_pos v hj) hn
      · simp [k])
    filter_upwards [sat] with ω z k
    rw [indicator_of_mem h]
    rwa [indicator_of_mem k,indicator_of_mem k] at z
  · rw [indicator_of_notMem h,mul_zero] at a
    filter_upwards [(lintegral_eq_zero_iff' a.meas).mp a.mean] with ω z k
    rw [indicator_of_notMem h]
    exact (indicator_of_mem k _).symm.trans z

lemma box_mass (μ : Measure F.Time) (c)
    (eq : ∀ g, μ {atTick v j g} = (v.frobCoset ℚ j).indicator (fun _ => c) g) :
    μ (box F {beat v j}) = Nat.card (v.frobCoset ℚ j) * c := by
  have cover : box F {beat v j} = ⋃ g, ({atTick v j g} : Set F.Time) := by
    ext ⟨t,g⟩
    simp [box,atTick,eq_comm]
  rw [cover, measure_iUnion _ (fun _ => measurableSet_singleton _)]
  · simp_rw [eq]
    let := Fintype.ofFinite (v.frobCoset ℚ j)
    rw [← tsum_subtype, tsum_fintype]; simp [Nat.card_eq_fintype_card]
  · intro g g' ne
    exact disjoint_singleton.mpr fun e => ne (congrArg TimeType.g e)

lemma Law.agree_tick (hc : C.Law) (hj : 0 < j) :
    ∀ᵐ ω ∂C.P, C.Lit ω (.finite v) →
      Agree (C.xi F ω) (ENNReal.ofReal (C.e F (.finite v) ω) • gamma F (.finite v))
        (box F {beat v j}) := by
  filter_upwards [ae_all_iff.mpr (hc.same v hj), hc.trueAxis] with ω eq h k
  obtain ⟨_,A⟩ := h
  have e := A.uncolored k (measurableSet_singleton _) (beat_pos v hj).ne
  rw [box_mass v _ _ (fun g => eq g k),box_mass v _ _ (atTick_eq v hj),mul_left_comm] at e
  have hp : 0 < Nat.card (v.frobCoset ℚ j) := by rw [v.card_frobCoset ℚ]; exact Nat.card_pos
  replace e := (ENNReal.mul_right_inj (by positivity) (by simp)).mp e
  refine (Agree.iUnion (u := fun g => {atTick v j g}) (fun g => Agree.singleton ?_)).mono ?_
  · rw [eq _ k,e,Measure.smul_apply,atTick_eq v hj]
    by_cases h : g ∈ v.frobCoset ℚ j <;> simp [h]
  · exact fun x hx => mem_iUnion.mpr ⟨x.g,TimeType.ext hx rfl⟩

lemma Law.nonzero (hc : C.Law) (w : Place F) :
    ∀ᵐ ω ∂C.P, C.Lit ω w →
      Agree (C.xi F ω) (ENNReal.ofReal (C.e F w ω) • gamma F w) (box F {0}ᶜ) := by
  cases w with
  | infinite v => exact hc.trueAxis.mono fun _ ⟨_,a⟩ => a.dawn
  | finite v =>
    filter_upwards [ae_all_iff.mpr fun j : {j : ℕ // 0 < j} => hc.agree_tick v j.prop,
      hc.trueAxis] with ω eq h k
    obtain ⟨_,a⟩ := h
    apply (a.inverts F).assemble (.gamma_smul _ _)
    intro u
    by_cases e : (Place.finite v).below ℚ = u
    · subst u
      refine (Agree.iUnion (fun j => eq j k)).mono ?_
      rintro x ⟨j,hj,e⟩
      exact mem_iUnion.mpr ⟨⟨j,hj⟩,e.symm⟩
    exact Agree.of_null (a.off _ (a.separate k e)) (by simp [gamma_wrong _ e])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
