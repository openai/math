module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Mean
import OAI.NumberTheory.BirchSwinnertonDyer.LatticeClosed


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
open P2 SharedCat Set MeasureTheory Filter
open scoped Topology BigOperators

variable {ι X : Type*} [CompleteLattice X]

/-- Stability of a family of subobjects under meets and joins. -/
public structure Closed (P : X → Prop) : Prop where
  inf {α : Type} (f : α → X) : (∀ i, P (f i)) → P (⨅ i, f i)
  sup {α : Type} (f : α → X) : (∀ i, P (f i)) → P (⨆ i, f i)

namespace Closed
variable {P : X → Prop} (hp : Closed P)
include hp

lemma top : P ⊤ := by simpa [iInf_of_empty] using hp.inf (α := Empty) Empty.elim (by simp)
lemma bot : P ⊥ := by simpa [iSup_of_empty] using hp.sup (α := Empty) Empty.elim (by simp)
lemma join {x y} (hx : P x) (hy : P y) : P (x ⊔ y) := by
  simpa [iSup_bool_eq] using hp.sup (fun b : Bool => if b then x else y) (by simp [hx, hy])

variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] [Fintype ι] [Nonempty ι]

lemma mean {T : Score X} (F : ι → Score X) (hF : ∀ i, (F i).L2)
    (hf : ∀ i t, P ((F i).level t)) (hT : T.L2)
    (min : ∀ R : Score X, R.L2 → (𝔼 i, T.d₂ (F i) ^ 2) ≤ 𝔼 i, R.d₂ (F i) ^ 2)
    (t : ℝ) : P (T.level t) := by
  let S := {R : Score X // R.L2 ∧ ∀ t, P (R.level t)}
  have : Nonempty S := ‹Nonempty ι›.map fun i => ⟨F i, hF i, hf i⟩
  let m := 𝔼 i, T.d₂ (F i) ^ 2
  let a := ⨅ R : S, R.val.d₂ T ^ 2
  have low (R : S) : a ≤ R.val.d₂ T ^ 2 :=
    ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact sq_nonneg _⟩ R
  have close : a ≤ 0 := by
    apply ge_of_tendsto (f := fun s => s * m) (b := a) (x := 𝓝[>] 0)
    · simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        ((show Tendsto id (𝓝 (0 : ℝ)) _ from tendsto_id).mul_const m)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s ⟨hs, hs'⟩
    have hs'' : 0 < 1 - s := sub_pos.mpr hs'
    have ub : a - s ^ 2 * m ≤ a * (1 - s) := by
      rw [← div_le_iff₀ hs'']
      refine le_ciInf fun ⟨R, hR, hr⟩ => (div_le_iff₀ hs'').mpr ?_
      have avg : a ≤ 𝔼 i, ((1 - s) * R.d₂ T ^ 2 + s * T.d₂ (F i) ^ 2 -
          s * (1 - s) * R.d₂ (F i) ^ 2) := by
        refine Finset.le_expect Finset.univ_nonempty fun i _ => ?_
        rw [Score.d₂_comm T]
        apply le_trans _ (Score.cat hR (hF i) hT ⟨hs.le, hs'.le⟩)
        refine low ⟨_, (hR.scale (1 - s)).add ((hF i).scale s), fun u => ?_⟩
        rw [Score.level_add]
        refine hp.inf _ fun b => ?_
        rw [iInf_subtype']
        refine hp.inf _ fun c => ?_
        rw [Score.level_scale _ hs'', Score.level_scale _ hs]
        exact hp.join (hr _) (hf ..)
      rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect, ← Finset.mul_expect] at avg
      linarith only [avg, mul_le_mul_of_nonneg_left (min R hR) (mul_pos hs hs'').le]
    apply le_of_mul_le_mul_left _ hs
    linarith only [ub]
  refine (LengthLattice.isClosed {x | P x} hp.sup hp.inf).closure_subset ?_
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  by_contra! hdist
  obtain ⟨b, hb, hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (T.tendsto_level_left t (Metric.ball_mem_nhds _ (half_pos hε)))
  have ht : 0 < t - b := sub_pos.mpr hb
  have hn : 0 < size (⊤ : X) + 1 := by linarith [size_nonneg (⊤ : X)]
  have lb : ((t - b) * (ε / 2)) ^ 2 / (size (⊤ : X) + 1) ≤ a := by
    refine le_ciInf fun ⟨R, hR, hr⟩ => (div_le_iff₀ hn).mpr ?_
    have hd : (t - b) * (ε / 2) ≤ R.d₁ T := by
      have hi := Score.integrable_gap hR.l1 hT.l1
      calc
        _ = ∫ _ in Ioo b t, ε / 2 := by simp [Real.volume_real_Ioo_of_le (show b < t from hb).le]
        _ ≤ ∫ s in Ioo b t, dist (R.level s) (T.level s) := by
          refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hi.integrableOn
            measurableSet_Ioo fun s hs => ?_
          have h : dist (T.level s) (T.level t) < ε / 2 := hb' hs
          have hd := hdist _ (hr s)
          rw [dist_comm] at hd
          linarith only [h, hd, dist_triangle (R.level s) (T.level s) (T.level t)]
        _ ≤ _ := setIntegral_le_integral hi (.of_forall fun _ => dist_nonneg)
    refine (pow_le_pow_left₀ (by positivity) hd _).trans ((Score.d₁_sq_le hR hT).trans ?_)
    linarith [sq_nonneg (R.d₂ T)]
  exact not_lt_of_ge (lb.trans close) (by positivity)

end Closed

variable (q : Cut) (K : Test ι X)

namespace Cut

variable (i : ι)

def clip (s : ℝ) :=
  if s ≤ -q.h then (⊤ : X) else if s ≤ q.h then readTest K i s else ⊥

lemma clip_anti : Antitone (q.clip K i) := by
  intro a b h
  unfold clip
  split_ifs <;> first | exact le_top | exact bot_le | exact readTest_anti _ _ h | exfalso; linarith

lemma clip_top : q.clip K i (-q.h) = ⊤ := _root_.ite_eq_left le_rfl

lemma clip_bot {s} (h : q.h < s) : q.clip K i s = ⊥ := by
  rw [clip, _root_.ite_eq_right (q.lo.trans_lt h).not_ge, _root_.ite_eq_right h.not_ge]

def testScore : Score X :=
  .ofAnti _ (q.clip_anti K i) (top_unique (le_iSup_of_le _ (q.clip_top K i).ge))
    (bot_unique (iInf_le_of_le (q.h + 1) (q.clip_bot K i (by linarith)).le))

lemma level (s : ℝ) : (q.testScore K i).level s = ⨅ b < s, q.clip K i b := rfl

lemma le_level (s : ℝ) : q.clip K i s ≤ (q.testScore K i).level s :=
  le_iInf₂ fun _ h => q.clip_anti _ _ h.le

lemma lo_score : Score.const (-q.h) ≤ q.testScore K i :=
  (Score.const_le_iff ..).mpr (top_unique ((q.clip_top ..).ge.trans (q.le_level ..)))

lemma hi_score : q.testScore K i ≤ Score.const q.h :=
  (Score.le_const_iff ..).mpr (by
    rw [testScore, Score.strict_ofAnti]
    exact bot_unique (iSup₂_le fun _ h => (q.clip_bot _ _ h).le))

lemma closed_level {P : X → Prop} (hp : Closed P) (h : ∀ s, P (readTest K i s)) (s : ℝ) :
    P ((q.testScore K i).level s) := by
  rw [level, iInf_subtype']
  refine hp.inf _ fun b => ?_
  rw [clip]
  split_ifs
  · exact hp.top
  · exact h _
  · exact hp.bot

lemma agree [MetricSpace X] [LengthLattice X] :
    (q.testScore K i).level =ᵐ[volume.restrict (Ioc (-q.h) q.h)] readTest K i := by
  have : ∀ᵐ s ∂volume, ContinuousAt (size ∘ q.clip K i) s :=
    ae_iff.mpr ((size_mono.comp_antitone (q.clip_anti K i)).countable_not_continuousAt.measure_zero _)
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [this] with s hs hi
  rw [← show q.clip K i s = readTest K i s by rw [clip, _root_.ite_eq_right hi.1.not_ge, _root_.ite_eq_left hi.2]]
  by_contra hne
  apply (size_strictMono ((q.le_level ..).lt_of_ne (Ne.symm hne))).not_ge
  refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio s) hs) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [level]
  exact size_mono (iInf_le_of_le b (iInf_le _ hb))

end Cut

variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] [Fintype ι] [Nonempty ι]

/-- The cost is attained on a test object in the complete sublattice
generated by the levels. -/
public lemma Cut.attain_closed {P : X → Prop} (hp : Closed P) (K : Test ι X)
    (h : ∀ i s, P (readTest K i s)) :
    ∃ U, P U ∧ q.value K = q.fee U + q.gap (fixed U) K := by
  let E : Energy.Ensemble X ι q.h :=
    ⟨q.testScore K, fun i => ⟨q.lo_score K i, q.hi_score K i⟩, q.nonneg⟩
  let U := E.mean.level q.t
  have hu : P U := hp.mean E.f (fun i => (E.box i).l2)
    (fun i => q.closed_level K i hp (h i)) E.mean_l2 (fun _ => E.minimal) q.t
  refine ⟨U, hu, (q.value_le K U).antisymm (q.le_value _ fun V => ?_)⟩
  have e (x : X) : q.fee x + q.gap (fixed x) K =
      objective q.h q.t (fun i => (E.f i).level) x := by
    simp only [Cut.fee, Cut.gap, readTest_fixed, objective, add_right_inj]
    refine Finset.expect_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le q.lo, intervalIntegral.integral_of_le q.lo]
    exact integral_congr_ae ((q.agree K i).symm.fun_comp (dirDist x))
  rw [e, e, E.obj, E.obj]
  exact sub_le_sub le_rfl (E.best ..)

public lemma Cut.attain (K : Test ι X) :
    ∃ U, q.value K = q.fee U + q.gap (fixed U) K := by
  obtain ⟨U, -, he⟩ := q.attain_closed (P := fun _ => True)
    ⟨by intros; trivial, by intros; trivial⟩ K (fun _ _ => trivial)
  exact ⟨U, he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
