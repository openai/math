module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicaAPI
public import OAI.Analysis.Langlands.WeakMean.WeakCompact
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Eye.Law.Measurable
import OAI.NumberTheory.Langlands.BlochKato.Tone.Good.ToneReplica
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Weak recovery through replication

Allow a variable solar aging parameter. Formulate thermal and
solar convergence for the `Bill`-based weak mean framework.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Eye

open Analysis.Langlands

open _root_.Filter MeasureTheory Lab EN WeakMean

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma fromWeakly (b : Bill μ) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : Weakly μ UFrame.omega.f f g)
    (hf : ∀ i t, Integrable t μ → Integrable (f i * t) μ)
    (hg : ∀ t, Integrable t μ → Integrable (g * t) μ) :
    Weak UFrame.omega.ultra (fun _ => b) f g where
  integrable ht := hg _ ht
  tendsto {t} ht := by
    rw [mul_comm g]
    refine (h t ht).congr fun i => ?_
    rw [b.integral (hf i t ht), mul_comm (f i) t]; rfl

variable {X : Geo finiteKit} [IsCone X] {e : Eye X Ω}
  {A : Lab finiteKit} {d : PosReal}

namespace Law

variable (h : e.Law μ) (x y : State X A) (ω : Ω) {s t : ℝ}

include h

lemma δ_time (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |e.δ x y s ω - e.δ x y t ω| ≤ (dist x 0 + dist y 0) * |s-t| := by
  have l := h.law ω
  obtain ⟨I⟩ := l.exists_image A
  rw [h.δ_eq, h.δ_eq, ← I.dist_pt, ← I.dist_pt]
  rw [← Real.dist_eq]
  refine (dist_dist_dist_le _ _ _ _).trans ?_
  rw [I.dist_pt,I.dist_pt]
  refine (add_le_add (l.le ..) (l.le ..)).trans ?_
  rw [dist_dilate_dilate _ hs ht, dist_dilate_dilate _ hs ht, ← mul_add, mul_comm]

lemma δ_sq_bound (c : ℝ) (hs : 0 ≤ s) {T} (le : s ≤ T) :
    c^2 * e.δ x y s ω ^ 2 ≤ (T * (c * dist x y))^2 := by
  rw [mul_left_comm T, mul_pow]
  gcongr
  · exact h.δ_nonneg ..
  exact (h.δ_le _ _ hs _).trans (mul_le_mul_of_nonneg_right le dist_nonneg)

lemma δ_sq_time (c : ℝ) {T} (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    |c^2 * e.δ x y s ω ^ 2 - c^2 * e.δ x y t ω ^ 2| ≤
      2 * T * (c * dist x y) * (c * dist x 0 + c * dist y 0) * |s-t| := by
  rw [← mul_sub, sq_sub_sq, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
    abs_of_nonneg (add_nonneg (h.δ_nonneg ..) (h.δ_nonneg ..))]
  have d (a : ℝ) (ha : a ∈ Set.Icc 0 T) : e.δ x y a ω ≤ T * dist x y :=
    (h.δ_le _ _ ha.1 _).trans (mul_le_mul_of_nonneg_right ha.2 dist_nonneg)
  have := hs.1.trans hs.2
  calc
    _ ≤ c^2 * ((T * dist x y + T * dist x y) * ((dist x 0 + dist y 0) * |s-t|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add (d _ hs) (d _ ht))
        (h.δ_time x y ω hs.1 ht.1) (abs_nonneg _) (by positivity)) (sq_nonneg _)
    _ = _ := by ring

private lemma δ_sq_integrable (hs : 0 ≤ s) {g : Ω → ℝ} (hg : Integrable g μ) :
    Integrable ((fun z => e.δ x y s z ^ 2) * g) μ := by
  have m : AEMeasurable (fun z => e.δ x y s z ^ 2) μ :=
    (h.δ_aemeasurable aestronglyMeasurable_const aestronglyMeasurable_const
      aemeasurable_const).pow_const _
  refine hg.bdd_mul (c:=(s * dist x y)^2) m.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (h.δ_nonneg ..) (h.δ_le _ _ hs _) _

private lemma J_integrable {t : Ω → Tone A} (ht : AEMeasurable t μ)
    {M} (bd : ∀ᵐ z ∂μ, dist ((t z).state X) 0 ≤ M)
    {g : Ω → ℝ} (hg : Integrable g μ) :
    Integrable ((fun z => e.J x (t z) z) * g) μ := by
  have m : AEMeasurable (fun z => e.J x (t z) z) μ :=
    h.J_aemeasurable aestronglyMeasurable_const ht
  refine hg.bdd_mul (c:=dist x 0 * M) m.aestronglyMeasurable (bd.mono fun z hz => ?_)
  have := h.J_lip x 0 (t z) z
  rw [h.J_zero_left,sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left hz dist_nonneg)

end Law

namespace RepLaw

variable [ReplicaAPI] (h : e.RepLaw μ d) (l : e.Law μ)
  {u v : RepSeq X A} {x y : State (replica d X) A}
  (b : Bill μ)

include h l

theorem J_weak (hu : RepTo u x) {t : Ω → Tone A} (ht : AEMeasurable t μ)
    (good : ∀ᵐ z ∂μ, (t z).Good)
    {M} (bdd : ∀ᵐ z ∂μ, dist ((t z).state (replica d X)) 0 ≤ M) :
    Weak UFrame.omega.ultra (fun _ => b)
      (fun n ω => repScale d n ^ 2 * e.J (u n) ((t ω).copies n) ω)
      (fun ω => (e.repl μ d).J x (t ω) ω) := by
  refine fromWeakly b (h.weak_J hu ht good bdd) ?_ (fun _ => h.law.J_integrable x ht bdd)
  intro n g hg
  have hi : Integrable ((fun ω => e.J (u n) ((t ω).copies n) ω) * g) μ := by
    apply l.J_integrable _ ((Tone.continuous_copies n).measurable.comp_aemeasurable ht)
      (M := M / repScale d n) _ hg
    filter_upwards [good,bdd] with z hz hz'
    rw [← hz.repEmbed d X n, ← repEmbed_zero d X A n,dist_repEmbed] at hz'
    exact (le_div_iff₀' (repScale_pos ..)).mpr hz'
  exact (hi.const_mul (repScale d n ^ 2)).congr
    (.of_forall fun _ => (mul_assoc ..).symm)

theorem δ_weak [SigmaFinite μ] (hu : RepTo u x) (hv : RepTo v y)
    {s : Ω → ℝ} (ms : Measurable s) {T} (nt : 0 ≤ T) (bs : ∀ z, s z ∈ Set.Icc 0 T) :
    Weak UFrame.omega.ultra (fun _ => b)
      (fun n ω => repScale d n ^ 2 * e.δ (u n) (v n) (s ω) ω ^ 2)
      (fun ω => (e.repl μ d).δ x y (s ω) ω ^ 2) := by
  let K := Set.Icc 0 T
  have : Nonempty K := ⟨⟨0,le_rfl,nt⟩⟩
  let F (r : K) (n : ℕ) (z) := repScale d n ^ 2 * e.δ (u n) (v n) r z ^ 2
  let f (r : K) (z) := (e.repl μ d).δ x y r z ^ 2
  have dxy := hu.dist hv
  obtain ⟨C,hC⟩ := ((dxy.const_mul T).pow 2).isBoundedUnder_le
  have hz := repTo_zero d X A
  obtain ⟨A,hA⟩ := ((dxy.const_mul (2*T)).mul ((hu.dist hz).add (hv.dist hz))).isBoundedUnder_le
  refine weak_eval_compact (F:=F) (f:=f) (s:=fun z => ⟨_,bs z⟩) ?_
    ms.subtype_mk.aemeasurable ?_ (A:=A) ?_ ?_
  · intro r
    refine fromWeakly b (h.weak_δ hu hv r) ?_ (fun _ => h.law.δ_sq_integrable x y r.property.1)
    intro n g hg
    exact ((l.δ_sq_integrable (u n) (v n) r.property.1 hg).const_mul (repScale d n ^ 2)).congr
      (.of_forall fun _ => (mul_assoc ..).symm)
  · refine ⟨C,?_⟩
    change ∀ᶠ n in UFrame.omega.f, _ at hC
    exact hC.mono fun n hn => .of_forall fun z => by
      unfold F
      rw [abs_of_nonneg (by positivity)]
      exact (l.δ_sq_bound _ _ _ _ (bs z).1 (bs z).2).trans hn
  · change ∀ᶠ n in UFrame.omega.f, _ at hA
    exact hA.mono fun n hn => .of_forall fun z a b =>
      (l.δ_sq_time _ _ _ _ a.property b.property).trans
        (mul_le_mul_of_nonneg_right hn (abs_nonneg _))
  · refine .of_forall fun z => ?_
    unfold f
    have lip : LipschitzWith ⟨dist x 0 + dist y 0, by positivity⟩
        (fun r : K => (e.repl μ d).δ x y r z) :=
      LipschitzWith.of_dist_le_mul fun a b => h.law.δ_time _ _ _ a.property.1 b.property.1
    exact lip.continuous.pow 2

end RepLaw
end OAI.NumberTheory.Langlands.BlochKato.Eye
