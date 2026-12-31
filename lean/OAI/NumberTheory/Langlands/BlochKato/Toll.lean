module

public import OAI.NumberTheory.Langlands.BlochKato.Echo
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Wash
public import OAI.NumberTheory.Langlands.BlochKato.Radar.Deposit
import OAI.NumberTheory.Langlands.BlochKato.EngineBounds
import OAI.NumberTheory.Langlands.BlochKato.Cart.Temp
import OAI.NumberTheory.Langlands.BlochKato.Smelt
import OAI.NumberTheory.Langlands.BlochKato.Section.External.Suspension
import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalPaint
import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}
  {p : Nat.Primes} {m : Mesh} {C : Script.Chart B A}

/-!
## Driving wind by bends
-/

section

lemma Cart.Valid.temp_flat [StabilizeAPI] [Fam.SweepAPI] {c : Cart F} (k : c.Valid)
    (w : Place A) {I : Type} [Fintype I] {L : I → Lab finiteKit} (p : Parts A L) :
    Gesture.Flat (c.X.rate ∘ L) (c.temp w ∘ Tone.ofParts p) where
  zero := by simp [k.temp_zero]
  sq x y := by
    rw [Function.comp_apply, Function.comp_apply, k.temp_dist, Tone.state_ofParts,
      Tone.state_ofParts]
    change dist (Tone.flat _ p x) (Tone.flat _ p y) ^ 2 = _
    rw [Tone.flat_dist_sq]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [Fam.BasicAPI] [Fam.AxisAPI]

lemma Cart.Valid.suspends {c : Cart F} (k : c.Valid) : Suspends c.hom :=
  letI := k.sound
  c.ext.suspends c.exact k.localized (c.ext.standard c.exact k.localized) k.regular_hom

namespace Kit

@[expose]
noncomputable def tuning (K : Kit F) (w : Place A) (t : Bend G m p A) (j : m.Index) (z) :=
  K.draw w ((t.chosen j z).state K.X)

variable [StabilizeAPI] [Fam.SweepAPI]

open Radar

lemma Valid.draft (k : K.Valid) {w : Place A} {S : K.Snap A}
    (v : S.Valid) (e : S.Exact w) (hp : p ∈ B.good) (h : C.Good)
    {t : Bend G m p A} (ht : t.Valid K.X.rate C.script) {y} (hy : (S.cast C y).Tame)
    {n} (c : FlagChain F.Generic n) (hc : ∀ i, F.Regular (c.cut i)) :
    ∀ᵐ z ∂legMeasure G p, z ∈ t.active →
      strain c (K.radar.wind (S.cast C y) p z (fun j => K.tuning w t j z)) ≤
      2 * K.radar.defect (S.cast C y) c p z +
        (Real.sqrt (t.twice z) + ∑ i, ‖B.footCurve m z (C.d i)‖ *
          dist (K.temp w (C.t i)) (S.clip (C.d i) (C.t i))) ^ 2 := by
  let := k.cart.sound
  have hd (s) := k.radar.toEnergyLaws.wind_strain k.cart.suspends hy (h.splitOver s)
    (fun i => (h.slot i).age_compact) (X := fun i => K.temp w (C.t i))
    (Y := fun i => S.clip (C.d i) (C.t i)) (fun i => e (h.slot i) (h.tone i))
    (K.ghost_nonneg h s) (K.compact_ghost h s) (v.near_ghost h y s) m c hc hp
  filter_upwards [ae_all_iff.mpr hd] with z hz ha

  have hv := hz (C.seen z) (K.ghost_curve C hp z)
    (h.allows ht ha (K.temp w) (fun q => k.cart.temp_flat w q))
  have ef : (fun j => K.tuning w t j z) = K.hom.mapScore2 ∘ (fun j => K.temp w (t.target j z)) :=
    funext fun j => by simp [k.cart.temp_eval, tuning, Bend.chosen, ha]
  rw [ef]
  refine hv.trans (add_le_add le_rfl (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) dist_nonneg))
    (add_le_add le_rfl ?_) _))
  refine le_trans (Finset.sum_coe_sort _ (fun i => ‖B.footCurve m z (C.d i)‖ *
    dist (K.temp w (C.t i)) (S.clip (C.d i) (C.t i)))).le ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => mul_nonneg (norm_nonneg _) dist_nonneg)

end Kit
end

/-!
## Deposits for a tilted wind
-/

section

lemma CanTilt.twice_nonneg {X : Geo finiteKit}
    {b : Beam → Tone A} {v : Tilt.Factors m} {f t} (h : CanTilt X.rate b v f t) : 0 ≤ t := by
  obtain ⟨q,-,hq⟩ := h
  have h : 0 ≤ q.normSq X.rate :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (rate_nonneg ..) (Curve.pair_pos _).1
  rcases hq with hq|⟨u,-,-,hq⟩
  · exact h.trans hq.2
  · exact (add_nonneg h (mul_nonneg (rate_nonneg ..) (Curve.pair_pos _).1)).trans hq

lemma Surface.bounded_curve (B : Surface G) (m : Mesh) (p : Nat.Primes)
    {d} (hd : (B.age d).Compact) :
    ∃ D, ∀ z : PhasePair G p, ‖B.footCurve m z d‖ ≤ D := by
  choose a ha using fun i : m.Index => B.bounded_foot (p := p) i.pos.le hd
  let L := (Curve.valueEquiv (M := m)).symm.toContinuousLinearEquiv
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn
    L.continuous.continuousOn
  exact ⟨D, fun z => hD _ ⟨fun i => (abs_le.mp (ha i z)).1,
    fun i => (abs_le.mp (ha i z)).2⟩⟩

namespace Kit

@[expose]
noncomputable def tollable (K : Kit F) (w : Place A) (C : Script.Chart B A) (S : K.Snap A)
    (t : Bend G m p A) (a : ℝ) : Prop :=
  ∃ f, Integrable f (legMeasure G p) ∧
    (∫ z, f z ∂legMeasure G p) ≤ a ∧ Function.support f ⊆ t.active ∧
    ∀ z ∈ t.active, (Real.sqrt (t.twice z) + ∑ i, ‖B.footCurve m z (C.d i)‖ *
      dist (K.temp w (C.t i)) (S.clip (C.d i) (C.t i))) ^ 2 ≤ f z

variable {w : Place A} {t : Bend G m p A}

lemma tolls (h : C.Good) (ht : t.Valid K.X.rate C.script)
    {J : K.Job A} (v : J.Valid w) :
    ∃ a, Tendsto a atTop (𝓝 t.bill) ∧ ∀ n, K.tollable w C (J n) t (a n) := by
  choose D hD using fun i => B.bounded_curve m p (h.slot i).age_compact
  obtain ⟨r,hr⟩ := ht.bounded_twice
  let e n := ∑ i, D i * dist (K.temp w (C.t i)) ((J n).clip (C.d i) (C.t i))
  let b n := 2 * Real.sqrt r * e n + (e n)^2
  have he : Tendsto e atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => (tendsto_const_nhds (x := D i)).mul
      ((tendsto_const_nhds (x := K.temp w (C.t i))).dist (v.clip (h.slot i) (h.tone i))))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa using (he.const_mul (2*Real.sqrt r)).add (he.pow 2)

  refine ⟨fun n => t.bill + (legMeasure G p).real t.active * b n, ?_, fun n => ?_⟩
  · simpa using (hb.const_mul ((legMeasure G p).real t.active)).const_add t.bill
  · have it : Integrable t.twice (legMeasure G p) :=
      Integrable.of_bound ht.meas_twice.aestronglyMeasurable r (.of_forall hr)
    refine ⟨t.active.indicator (fun z => t.twice z + b n),
      (it.add (integrable_const _)).indicator ht.active, ?_, Set.support_indicator_subset ..,
      fun z hz => ?_⟩
    · rw [integral_indicator ht.active, integral_add it.integrableOn (integrable_const _),
        setIntegral_const]
      exact le_rfl
    · rw [Set.indicator_of_mem hz]
      calc
        _ ≤ (Real.sqrt (t.twice z) + e n)^2 :=
          pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (norm_nonneg _) dist_nonneg)) (add_le_add le_rfl
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hD i z) dist_nonneg)) _
        _ ≤ _ := by
          have hen : 0 ≤ e n := Finset.sum_nonneg fun i _ =>
            mul_nonneg ((norm_nonneg _).trans (hD i z)) dist_nonneg
          rw [add_sq, Real.sq_sqrt (ht.can z hz).twice_nonneg, add_assoc]
          have hl := Real.sqrt_le_sqrt (abs_le.mp (hr z)).2
          dsimp only [b]
          gcongr

open Radar

variable [Fam.BasicAPI] [Fam.AxisAPI] [Fam.SweepAPI] [StabilizeAPI]

lemma Valid.deposit (k : K.Valid) {S : K.Snap A} (v : S.Valid) (e : S.Exact w)
    (hp : p ∈ B.good) (h : C.Good) (ht : t.Valid K.X.rate C.script) {y}
    (hy : (S.cast C y).Tame) {a} (ha : K.tollable w C S t a)
    (d : F.Generic → PhasePair G p → Curve m)
    (ed : ∀ x z, d x z =
      K.radar.wind (S.cast C y) p z (fun j => K.tuning w t j z) x)
    (hb : d ⊥ =ᵐ[legMeasure G p] 0)
    (hm : ∀ x, F.Regular x → AEStronglyMeasurable (d x) (legMeasure G p)) :
    K.radar.Deposit (S.cast C y) p (fun x => t.active.indicator (d x)) a := by
  obtain ⟨f,hf,hfa,hfs,fee⟩ := ha
  refine Deposit.of_fee k.radar.toEnergyLaws hy hp ?_
    (fun hx => (hm _ hx).indicator ht.active) hf hfa ?_
  · exact (hb.indicator).trans (Eventually.of_forall (by simp))
  · intro n c hc
    filter_upwards [k.draft v e hp h ht hy c hc] with z hz
    by_cases ha : z ∈ t.active
    · simp only [Set.indicator_of_mem ha, ed]
      exact (hz ha).trans (add_le_add le_rfl (fee z ha))
    · simp [ha, stress, not_not.mp (mt (@hfs z) ha), K.radar.defect_nonneg]

end Kit
end

end OAI.NumberTheory.Langlands.BlochKato
