module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Licensed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Weights
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.SupportingPlane
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Stretch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Losses
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Concluding sensor comparison from a wide market
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open Filter Arith
open scoped Topology PrimeCentral

variable [VerticalSystem] [TestAPI] {N L : Type} [Nontrivial N] [Finite L]

namespace Batch

variable {B : Samples N} {M : Market B} [M.Law]
variable {b : Batch N L} {bg : B.Pack L}

omit [TestAPI] in
lemma grow_one (b : Batch N L) (x : ℝ → B.Pack L) :
    b.grow B x 1 = b.support B (x 1) 0 := by
  rw [← shiftAt_one, shiftAt_zero]

omit [TestAPI] in
lemma Valid.regular_zero (hb : b.Valid) (wm : M.Widen) (hg : M.Regular bg) :
    M.Regular (b.support B bg 0) := by
  obtain ⟨δ,h⟩ := (hb.regular wm zero_lt_one hg 0).exists
  rwa [smul_zero, shiftAt_one] at h

lemma convex_bary (b : Batch N L) (bg : B.Pack L)
    (w : Weight Bool) (v : Bool → b.Param) :
    b.price B bg (w.bary v) ≤ w.ebary (fun i => b.price B bg (v i)) := by
  simp only [price,← shiftAt_one]
  exact (b.blend_shiftAt B bg _ w v).price

lemma Valid.exists_sub (hb : b.Valid) (wm : M.Widen) (hg : M.Regular bg)
    (h : b.price B bg 0 ≠ ⊥) : ∃ d, b.Subgrad B bg d := by
  obtain ⟨l,hl⟩ := exists_support _ (bot_lt_iff_ne_bot.mpr h) (b.convex_bary bg) (fun v => by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (hb.regular wm zero_lt_one hg v)] with t ht
    rw [shiftAt_one] at ht; exact ht.lt_top)
  obtain ⟨d,hd⟩ := b.linear_pair l
  exact ⟨d, Eventually.of_forall fun z => by rw [hd]; exact hl z⟩

variable {d : b.Param}

lemma Subgrad.all (hs : b.Subgrad B bg d) (h : ∃ u : ℝ, b.price B bg 0 = u)
    (z : b.Param) : b.price B bg 0 + b.pair d z ≤ b.price B bg z := by
  obtain ⟨u,hu⟩ := h
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_id.smul continuousAt_const :
        Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 ((0 : ℝ) • z))))
  refine support_of_ray _ (b.convex_bary bg) hu ?_
  filter_upwards [ht.eventually hs] with t ht
  rwa [← pair_smul]

lemma Subgrad.weights (hs : b.Subgrad B bg d) (hb : b.Valid)
    (h : ∃ u : ℝ, b.price B bg 0 = u) : b.Weights d := by
  refine b.bounded_weights hb zero_lt_one bg fun z c hz => ?_
  rw [shiftAt_one,shiftAt_one] at hz
  have hd := (hs.all h z).trans (B.price_mono hz)
  obtain ⟨u,hu⟩ := h
  unfold price at hu hd
  rw [B.price_shift, hu, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hd
  exact le_of_add_le_add_left hd

lemma Subgrad.pf (hs : b.Subgrad B bg d) (hb : b.Valid) (wm : M.Widen)
    (h : ∃ u : ℝ, b.price B bg 0 = u)
    {E y e} (hne : Finset.Nonempty E) (hc : M.Compare E (fun _ => bg) y e)
    {v fee} (hv : b.Balanced E v) (hp : b.Pays E v d fee) :
    E.card * b.price B bg 0 ≤ (∑ p ∈ E, B.av p (b.measure B y v)) +
      ((e + ∑ g, fee g : ℝ) : EReal) := by
  rw [← EReal.coe_natCast]
  refine cancel_secant (by obtain ⟨u,hu⟩ := h; simp [hu])
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)) fun ε hε => ?_
  obtain ⟨z,hz⟩ := hb.compare wm zero_lt_one hc (fun g => (hv g).at_one _)
    (hs.weights hb h) hp (half_pos hε)
  filter_upwards [hz.bound hne (half_pos hε),self_mem_nhdsWithin] with δ hl hd
  simp only [zero_smul, shiftAt_one] at hl
  have ht := (hs.all h _).trans hl
  rw [pair_smul, add_assoc (∑ p ∈ E, B.av p (b.measure B y v)), ← EReal.coe_add,
    show e + (∑ g, fee g) + b.pair d z + ε/2 + ε/2 =
      (e + (∑ g, fee g) + ε) + b.pair d z by ring,
    EReal.coe_add, ← add_assoc, EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (show 0 < δ from hd).le) (by simp), ← EReal.coe_mul, add_right_comm (_ * _)] at ht
  rw [add_assoc (∑ p ∈ E, B.av p (b.measure B y v)), ← EReal.coe_add]
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp ht

end Batch

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {X : Roster B N} {S : Station X} {M : Market S.samples} [M.Law]

lemma Licensed.results (h : Licensed S M) : Results S where
  bare := h.price
  comparison b x hb hx := by
    have bg := h.dil x hx
    have hg := bg.regular zero_le_one
    rw [S.play_one] at hg
    have hr := hb.regular_zero h.widen hg
    have fin (hp : b.P S x ≠ ⊥) : ∃ u : ℝ, b.P S x = u :=
      ⟨_,(EReal.coe_toReal hr.lt_top.ne hp).symm⟩
    exact
      { price_lt := hr.lt_top
        losses := hr.losses
        homogeneous := fun {t} ht => by
          have k := (hb.dil h.widen bg).price ht zero_le_one
          rw [mul_one, b.grow_one, S.play_one] at k
          exact k
        exists_sub := hb.exists_sub h.widen hg
        global_support := fun hp _ hs => Batch.Subgrad.all hs (fin hp)
        weight := fun hp _ hs => Batch.Subgrad.weights hs hb (fin hp)
        pf := fun hne _ y _ e _ hp hs hbg => Batch.Subgrad.pf hs hb h.widen (fin hp)
          hne (h.settle x hne y e hx hbg) }

theorem sensorTheorem [LicenseTheorem] : SensorTheorem where
  results S := by
    obtain ⟨M,_,h⟩ := LicenseTheorem.license S
    exact h.results

omit [TestAPI] in
theorem sourceTheorem [LicenseTheorem] : SourceTheorem where
  source S := by
    obtain ⟨M,w,h⟩ := LicenseTheorem.license S
    exact ⟨M,w,h.toHasPlayLaw⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
