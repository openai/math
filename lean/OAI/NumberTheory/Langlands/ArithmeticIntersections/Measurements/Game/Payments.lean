module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Game.Supports
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window
import OAI.NumberTheory.Langlands.Tensor.Support

/-!
# Spectator and test increments
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory Tensor
open scoped ENNReal RealInnerProductSpace

namespace Game

section
variable {L : Type} [Finite L] {D : ProbeData}

structure Pays (x y : State D L) (b : ℝ) : Prop where
  nonneg : 0 ≤ b
  gap : x.gap y ≤ ENNReal.ofReal b

namespace Pays

variable {x y z : State D L} {a b c : ℝ}

lemma mono (h : Pays x y b) (le : z ≤ y) : Pays x z b :=
  ⟨h.nonneg, (State.gap_mono le_rfl le).trans h.gap⟩

lemma keep (h : Pays x y b) : Pays x (x ⊔ y) b :=
  ⟨h.nonneg, by rw [State.gap_sup]; exact h.gap⟩

lemma more (h : Pays x y b) (h' : Pays (x ⊔ y) z c) : Pays x (y ⊔ z) (b+c) :=
  ⟨add_nonneg h.nonneg h'.nonneg, by
    rw [ENNReal.ofReal_add h.nonneg h'.nonneg]
    exact (State.gap_sup_increment ..).trans (add_le_add h.gap h'.gap)⟩

lemma more_sub (h : Pays x y (b-a)) (h' : Pays (x ⊔ y) z (c-b)) :
    Pays x (y ⊔ z) (c-a) := by
  rw [show c-a = b-a + (c-b) by ring]
  exact h.more h'

lemma sup (h : Pays x y b) (h' : Pays x z c) : Pays x (y ⊔ z) (b+c) :=
  h.more ⟨h'.nonneg, (State.gap_mono le_sup_left le_rfl).trans h'.gap⟩

lemma le_shift (h : Pays x y b) : y.val ≤ x.val.shift b :=
  (Probe.gap_le_ofReal_iff h.nonneg).mp h.gap

end Pays
end
variable {p : ℕ} [Fact p.Prime] {X D N : Type} [Finite X] [Finite D]
variable {G : Game p X D} {c : LocalScene p N} {ap : Apt N}
variable {s : State c.D.data X} {g j d : Plane → ℝ}

def diff (G : Game p X D) (g g' : Plane → ℝ) : ℝ :=
  (∫ q, g' q ∂G.μ) - (∫ q, g q ∂G.μ)

abbrev reach (g : Plane → ℝ) (v : Plane) := g ⊔ fun q => ⟪v,q⟫

omit [Finite X] [Finite D] in
lemma diff_self : G.diff g g = 0 := sub_self _

omit [Finite X] [Finite D] in
lemma diff_nonneg {g'} (hi : Integrable g G.μ)
    (hi' : Integrable g' G.μ) (he : g ≤ g') :
    0 ≤ G.diff g g' :=
  sub_nonneg.mpr (integral_mono hi hi' he)

omit [Finite D] in
lemma Valid.diff_reach (hv : G.Valid) (hi : Integrable g G.μ) (v) :
    0 ≤ G.diff g (reach g v) :=
  diff_nonneg hi (hi.sup (hv.integrable_inner _)) le_sup_left

variable [VerticalSystem] [Nontrivial N]

lemma Run.bill_sub (h : G.Run c ap s g j d) {s' g' j' d'}
    (h' : G.Run c ap s' g' j' d') (hv : G.Valid) :
    G.bill g' j' d' - G.bill g j d =
    (G.wt * G.diff g g' + G.r.weight * G.diff j j') + G.dwt * G.diff d d' := by
  rw [G.bill_eq (h'.ig hv) (h'.ij hv) (h'.iD hv), G.bill_eq (h.ig hv) (h.ij hv) (h.iD hv)]
  unfold diff
  ring

omit [Finite D] [VerticalSystem] in
lemma Sites.pay [LocalScene.RecordIncrement] (hv : G.Valid)
    {Y : Type} [Finite Y] {x : X → Y} (h : Sites ap c s x g) (v) :
    Pays s (c.D.record (ap.site v) x) (G.rate Y * G.diff g (reach g v)) := by
  classical
  obtain ⟨S, t, ht, rfl, hc⟩ := h
  refine ⟨mul_nonneg (hv.rate_nonneg _) (hv.diff_reach (hv.integrable_supp S) v), ?_⟩
  have he : reach (suppFun S) v = suppFun (Insert.insert v S) := by
    ext
    rw [suppFun_insert ⟨_,ht⟩, real_inner_comm v, max_comm]
    rfl
  rw [he, diff, mul_sub, hv.rate_supp, hv.rate_supp, ← sub_mul]
  refine (State.gap_mono ?_ ?_).trans (c.records_gap ap (Finset.subset_insert v S)
    ⟨axis t,ht,rfl⟩ x)
  · refine Finset.sup_le ?_
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact hc u hu
  · exact c.D.record_mem (Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)) _

lemma Run.pay_side [LocalScene.RecordIncrement] (h : G.Run c ap s g j d)
    (hv : G.Valid) (v) :
    Pays s (c.D.record (ap.site v) G.side) (G.bill g j (reach d v) - G.bill g j d) := by
  rw [h.bill_sub (h.spectator v) hv]
  rw [diff_self, diff_self, mul_zero, mul_zero, zero_add, zero_add]
  exact h.sideSites.pay hv v

omit [Finite X] [Finite D] [VerticalSystem] in
lemma fee_eq {w : ℝ} (hw : 0 ≤ w) {k}
    (hi : Integrable j G.μ) (hi' : Integrable k G.μ) (hle : j ≤ k) :
    ENNReal.ofReal (w * G.diff j k) =
      ∫⁻ q, ENNReal.ofReal w * ENNReal.ofReal (k q - j q) ∂G.μ := by
  rw [diff, ← integral_sub hi' hi, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal]
  · simp only [ENNReal.ofReal_mul hw]
  · exact (hi'.sub hi).const_mul _
  · exact ae_of_all _ fun q => mul_nonneg hw (sub_nonneg.mpr (hle q))

omit [VerticalSystem] in
lemma deficit {f l : ℝ≥0∞} {j k b : ℝ}
    (hf : f ≤ ENNReal.ofReal (k-b)) (hl : ENNReal.ofReal (j-b) ≤ l) :
    f - l ≤ ENNReal.ofReal (k-j) := by
  refine tsub_le_iff_right.mpr (hf.trans (le_trans ?_ (add_le_add le_rfl hl)))
  rw [show k-b = k-j + (j-b) by ring]
  exact ENNReal.ofReal_add_le

variable [Nonempty X] [TestAPI]

/-- Test increment. Off shell, assume already covered; on shell, charge
the difference of supports. -/
lemma Run.pay_read (h : G.Run c ap s g j d)
    (hv : G.Valid) {t} (hc : c.D.record (0,t) id ≤ s)
    {F} (hf : LowerSemicontinuous F) {k} (hi : Integrable k G.μ) (hle : j ≤ k)
    (hon : ∀ᵐ q ∂Λ Plane, q ∈ G.shell → F q ≤ ENNReal.ofReal (k q - t*q.im))
    (hoff : ∀ᵐ q ∂Λ Plane, q ∉ G.shell → F q ≤ ENNReal.ofReal (j q - t*q.im)) :
    Pays s (c.etest ap t G.r F) (G.r.weight * G.diff j k) := by
  refine ⟨mul_nonneg hv.weight_nonneg (diff_nonneg (h.ij hv) hi hle), ?_⟩
  rw [fee_eq hv.weight_nonneg (h.ij hv) hi hle, μ,
    ← lintegral_indicator G.measurableSet_shell, ← State.pull_id (c.etest ..)]
  refine (c.etest_cost (c.held_iff.mpr hc) hv.valid hf).trans (lintegral_mono_ae ?_)
  filter_upwards [hon, hoff, h.profile_j hv le_rfl (c.held_iff.mpr hc)] with q hon hoff hj
  by_cases hq : q ∈ G.shell
  · rw [Set.indicator_of_mem hq]
    exact mul_le_mul_right (deficit (hon hq) hj) _
  · rw [tsub_eq_zero_of_le ((hoff hq).trans hj), mul_zero]
    exact zero_le

lemma Run.pay_test (h : G.Run c ap s g j d)
    (hv : G.Valid) {t} (hc : c.D.record (0,t) id ≤ s) (ht : ∀ q : Plane, t*q.im ≤ g q)
    {F} (hf : LowerSemicontinuous F) {f : Plane → ℝ}
    (he : ∀ᵐ q ∂Λ Plane, F q = ENNReal.ofReal (f q))
    (hi : Integrable (fun q => (f q)⁺) G.μ)
    (hoff : ∀ᵐ q ∂Λ Plane, q ∉ G.shell → f q + t*q.im ≤ g q) :
    Pays s (c.etest ap t G.r F)
      (G.bill g (j ⊔ fun q => f q + t*q.im) d - G.bill g j d) := by
  have h' := h.test t hc ht hf he hi hoff
  rw [h.bill_sub h' hv, diff_self, diff_self, mul_zero, mul_zero, zero_add, add_zero]
  refine h.pay_read hv hc hf (h'.ij hv) le_sup_left ?_ ?_
  · filter_upwards [he] with q he _
    exact he.le.trans (ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.mpr le_sup_right))
  · filter_upwards [he,hoff] with q he hoff hq
    exact he.le.trans (ENNReal.ofReal_le_ofReal
      (le_sub_iff_add_le.mpr ((hoff hq).trans (h.g_le_j q))))

end Game
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
