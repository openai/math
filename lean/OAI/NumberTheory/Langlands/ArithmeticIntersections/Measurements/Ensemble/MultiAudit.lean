module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.MultiState
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.MultiLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Detecting row tests at a vertical origin
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Classical Filter MeasureTheory Reading Tensor
open scoped ENNReal RealInnerProductSpace

namespace Ensemble

variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Finite ι] [Finite X]
variable {b : Pack p ι X} {s : Finset Plane} {P Q : Pattern p ι} {t : ℝ}
variable {N : Type} {c : LocalScene p N} {a : Apt N}
variable {z : State c.D.data X}
variable [Nontrivial N] [VerticalSystem] [Nonempty X]

lemma Admissible.test_iff [TestAPI] {l : Line p ι} (h : Admissible b s l)
    (hs : recs c a s ≤ z) (ht : axis t ∈ s) :
    l.test b c a ≤ z ↔ ∀ᵐ q ∂b.μ, ENNReal.ofReal (l.d t q) ≤
      (c.spectrum z).profile a t id (l.read.comap b.mat) q := by
  have h₁ := held_center hs h.site
  have h₂ := held_center hs ht
  have hr := h.allowed.1.comap b.mat
  rw [Line.test, ← State.pull_id (c.etest ..), c.etest_le_iff hr h.lsc, and_iff_right h₁]
  simp only [(c.spectrum z).profile_transport h₂ h₁ a hr, Line.d, add_sub_cancel_right]
  constructor
  · intro he
    filter_upwards [ae_restrict_of_ae he] with q hq
    exact ENNReal.ofReal_toReal_le.trans hq
  · intro he
    filter_upwards [h.off, (ae_restrict_iff' b.open_shell.measurableSet).mp
      (he.and h.ae_lt)] with q hq ha
    by_cases hmem : q ∈ b.shell
    · rw [← ENNReal.ofReal_toReal (ha hmem).2.ne]
      exact (ha hmem).1
    · exact (hq hmem).trans (g_le_profile hs h.site hr q)

namespace Pattern

def scan (P : Pattern p ι) (b : Pack p ι X) (i : P.Index) : Reading p X :=
  (P.read b i).comap b.mat

/-- Prior fulfillment at a center, tested on shell. -/
def Audit (P : Pattern p ι) (b : Pack p ι X) (c : LocalScene p N) (a : Apt N)
    (t : ℝ) (z : State c.D.data X) : Prop :=
  ∀ i, ∀ᵐ q ∂b.μ, ENNReal.ofReal (P.levels t q i) ≤
    (c.spectrum z).profile a t id (P.scan b i) q

omit [VerticalSystem] [Nonempty X] in
lemma Valid.scan [ProfileAPI] (h : P.Valid b t) (i) : (P.scan b i).Valid :=
  (h.read i).comap _

lemma Valid.state_iff [TestAPI] (h : P.Valid b t) :
    P.state b c a ≤ z ↔ recs c a P.sites ≤ z ∧ P.Audit b c a t z := by
  constructor
  · intro hle
    have hs := recs_le.trans hle
    refine ⟨hs, ?_⟩
    rintro (i | l)
    · exact ae_of_all _ fun q => g_le_profile hs h.center (h.scan _) q
    · exact ((h.rows _ l.2).test_iff hs h.center).mp ((test_le l.2).trans hle)
  · rintro ⟨hs,ha⟩
    exact sup_le hs (iSup₂_le fun l hl =>
      ((h.rows l hl).test_iff hs h.center).mpr (ha (.inr ⟨l,hl⟩)))

lemma Valid.credit_zero [ProfileAPI] (h : P.Valid b t) (ha : P.Audit b c a t z) :
    ∀ᵐ q ∂b.μ, ((c.spectrum z).capacity a t id q).map b.mat (P.joint b t q) = 0 := by
  filter_upwards [ae_all_iff.mpr ha] with q hq
  exact (Capacity.iInf_eq_zero ..).mpr fun i =>
    (Capacity.le_depth _ (h.scan i)).mp (hq i)

open ExtendedTest

def target (P : Pattern p ι) (b : Pack p ι X) (t : ℝ) (n : ℕ) (i : P.Index) :=
  b.shell.indicator (Sum.elim (fun _ => g P.sites t)
    (fun l : P.rows => fun q => (clip l.1.f n q)⁺ + (l.1.time-t)*q.im) i)

section
omit [VerticalSystem] [Finite X] [Nonempty X]

omit [Finite ι] in
lemma target_mono {n m} (h : n ≤ m) (i) (q) :
    P.target b t n i q ≤ P.target b t m i q := by
  unfold target
  by_cases hq : q ∈ b.shell
  · rw [Set.indicator_of_mem hq,Set.indicator_of_mem hq]
    rcases i with i | l
    · exact le_rfl
    rw [Sum.elim_inr, Sum.elim_inr]
    refine add_le_add (sup_le_sup_right ?_ _) le_rfl
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp) (min_le_right ..)) ?_
    gcongr
  simp [hq]

lemma Valid.depth_target (h : P.Valid b t) (n) : ∀ i, IsDepth (P.target b t n i) := by
  intro i
  refine IsDepth.indicator ?_ b.open_shell
  refine LowerSemicontinuous.sup ?_ lowerSemicontinuous_const
  rcases i with i | l
  · exact (continuous_g ..).lowerSemicontinuous
  rw [Sum.elim_inr]
  exact LowerSemicontinuous.add (depth_clip (h.rows _ l.2).lsc n)
    (Continuous.lowerSemicontinuous (by fun_prop))

lemma Valid.ae_target (h : P.Valid b t) (i) : ∀ᵐ q ∂b.μ, ∀ᶠ n in atTop,
    P.target b t n i q = P.levels t q i := by
  rcases i with i | l
  · filter_upwards [b.ae_shell] with q hq
    exact Eventually.of_forall fun _ => Set.indicator_of_mem hq _
  · filter_upwards [b.ae_shell,(h.rows _ l.2).ae_lt] with q hq hl
    filter_upwards [ENNReal.tendsto_nat_nhds_top.eventually (le_mem_nhds hl)] with n hn
    rw [target, Set.indicator_of_mem hq,Sum.elim_inr,clip,min_eq_left hn,
      posPart_of_nonneg ENNReal.toReal_nonneg]
    rfl

end

def purchase (P : Pattern p ι) (b : Pack p ι X) (c : LocalScene p N) (a t) :=
  ⨆ n, ⨆ i, c.test a t (P.scan b i) (P.target b t n i)

variable [TestAPI]

lemma Valid.audit_purchase (h : P.Valid b t) (hle : P.purchase b c a t ≤ z) :
    P.Audit b c a t z := by
  simp only [purchase,iSup_le_iff] at hle
  intro i
  have he (n) := ((c.spectrum z).accepts_iff (x := id) (a := a) (t := t)
    (h.scan i) (h.depth_target n i)).mp
    ((c.test_le_iff (h.scan _) (h.depth_target n i)).mp (by simpa using hle n i)) |>.2
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr he), h.ae_target i] with q hq ht
  obtain ⟨n,e⟩ := ht.exists
  exact e ▸ hq n

lemma Valid.purchase_cost (h : P.Valid b t) (hQ : Q.Valid b t) (hle : P ≤ Q)
    (hz : P.state b c a ≤ z) :
    z.gap (Q.purchase b c a t) ≤ ENNReal.ofReal (Q.credit b t - P.credit b t) := by
  obtain ⟨hs,ha⟩ := h.state_iff.mp hz
  rw [purchase,State.gap_iSup_of_directed]
  swap
  · exact Monotone.directed_le fun n m hn => iSup_mono fun i =>
      c.test_mono _ _ (hQ.scan i) (hQ.depth_target n i)
        (ae_of_all _ fun q => (target_mono hn i q).trans (le_posPart _))
  refine iSup_le fun n => ?_
  have buy := c.colength (a := a) (held_center hs h.center) hQ.scan (hQ.depth_target n)
  simp only [State.pull_id] at buy
  rw [credit, credit, ← integral_sub hQ.integrable_L h.integrable_L,
    ofReal_integral_eq_lintegral_ofReal (f := fun q => Q.L b t q - P.L b t q)
      (hQ.integrable_L.sub h.integrable_L)
      (ae_of_all _ fun q => sub_nonneg.mpr (h.L_mono hQ hle q)),
    Pack.μ, ← lintegral_indicator b.open_shell.measurableSet]
  refine buy.trans (lintegral_mono_ae ?_)
  filter_upwards [(ae_restrict_iff' b.open_shell.measurableSet).mp
    ((h.credit_zero ha).and (ae_all_iff.mpr hQ.ae_target))] with q hq
  by_cases hm : q ∈ b.shell
  · rw [Set.indicator_of_mem hm, ← h.out_joint hQ hle q]
    obtain ⟨hc,ht⟩ := hq hm
    refine le_trans ?_ (Capacity.le_boxOut _ hc _)
    rw [Capacity.map_apply]
    refine Capacity.anti _ ?_
    rw [joint, balls, Submodule.comap_iInf]
    refine iInf_mono fun i => (hQ.scan i).anti ?_
    obtain ⟨m,he,hm⟩ := ((ht i).and (eventually_ge_atTop n)).exists
    exact (target_mono hm i q).trans_eq he
  · simp [balls,target,hm,(hQ.scan _).ball_top le_rfl]

end Pattern

end Ensemble

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
