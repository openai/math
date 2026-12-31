module

public import OAI.NumberTheory.Langlands.BlochKato.Calibrate
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Lane
public import OAI.NumberTheory.Langlands.BlochKato.Gauge.Reads.GaugeSplice

/-!
# Ordinary charge readings

Saturation by scalar windows. Applies to any calibrated gauge; in
particular, both axes and horizontal charge for the relative gauge.

`Gauge.delta g M N` denotes the height difference field (from M to N).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Gauge

open Analysis.Langlands

open Section Fam Model _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {Ω : Type}

/-- Height change. -/
def delta (g : Ω → Gauge F) (M N : F.Model) (z) :=
  (g z).ht N - (g z).ht M

lemma delta_trans (g : Ω → Gauge F) (M P N z) :
    delta g M P z + delta g P N z = delta g M N z := by
  unfold delta; ring

variable {M N P : F.Model}

namespace Fits

variable [MeasurableSpace Ω] {sym : F.Aut → Prop} {i μ v} {g : Ω → Gauge F}
  (k : Fits sym i μ v g)

include k

lemma delta_int (M N) : Integrable (delta g M N) μ :=
  (k.integrable N).sub (k.integrable M)

lemma delta_nn (h : M ≤ N) (z) : 0 ≤ delta g M N z :=
  sub_nonneg.mpr ((k.reads z).mono h)

lemma delta_twist (d M) : delta g M (twist d M) =ᵐ[μ] v d := by
  filter_upwards [k.val d] with z hz
  rw [delta, (k.reads z).twist, hz]; ring

lemma delta_le {d} (h : N ≤ twist d M) : ∀ᵐ z ∂μ, delta g M N z ≤ v d z := by
  filter_upwards [k.delta_twist d M] with z hz
  rw [← hz]
  exact sub_le_sub ((k.reads z).mono h) le_rfl

variable [F.Sound] [AxisAPI]

/-- If the integrated scalar upper bound is sharp, we cannot undercharge,
even for an unordered pair. -/
lemma budget_lower {d} (h : N ≤ twist d M) (rate : ∫ z, v d z ∂μ = B.D.deg d i) :
    N.charges i - M.charges i ≤ ∫ z, delta g M N z ∂μ := by
  have t : ∫ z, delta g M (twist d M) z ∂μ = B.D.deg d i :=
    (integral_congr_ae (k.delta_twist d M)).trans rate
  have a := integral_add (k.delta_int M N) (k.delta_int N (twist d M))
  simp_rw [delta_trans, t] at a
  have b : ∫ z, delta g N (twist d M) z ∂μ ≤ _ := k.cost h
  rw [F.ax.charges_twist, Pi.add_apply] at b
  linarith

lemma budget {d} (h : Near d M N)
    (rate : ∀ a : ℝ, ∫ z, v (a • d) z ∂μ = B.D.deg (a • d) i) :
    ∫ z, delta g M N z ∂μ = N.charges i - M.charges i := by
  obtain ⟨⟨a,_,ha⟩,⟨b,_,hb⟩⟩ := h
  refine le_antisymm ?_ (k.budget_lower hb (rate b))
  have e (z) : delta g M N z = -delta g N M z := by simp [delta]
  simp_rw [e]
  rw [integral_neg, neg_le, neg_sub]
  exact k.budget_lower ha (rate a)

end Fits

variable [F.Sound] [AxisAPI] {sym : F.Aut → Prop}

lemma AxisFits.bill {i p} {g} (k : AxisFits sym i p g)
    {t} (h : Near (B.lane i p t) M N) :
    ∫ z, delta g M N z ∂phaseMeasure G p = N.charges i - M.charges i := by
  apply k.budget h
  intro a
  simp_rw [← map_smul (B.lane i p), ← B.strip_eq, B.strip_lane, B.deg_lane, wp_self]

lemma RelFits.bill {g} (k : RelFits sym g)
    {f} (h : Near (B.rel f) M N) :
    ∫ z, delta g M N z ∂TimeGroup.kappa G = N.charges false - M.charges false := by
  apply k.budget h
  intro a
  simp_rw [← map_smul B.rel, B.age_rel, B.deg_rel, Surface.moment_h, Age.H_def]

omit [F.Sound] [AxisAPI] in
lemma near_spec {d} (hd : 0 ≤ d) (h : Near d M N) (x) :
    Near d ((M ⊓ N).spec M x) ((M ⊓ N).spec N x) := by
  have h1 : Near d (M ⊓ N) N := by simpa using h.inf (.refl N) hd
  have h2 : Near d (M ⊓ N) M := h1.trans h.symm
  exact ⟨(LeOff.of_le (spec_le inf_le_left)).trans (h2.symm.1.trans (.of_le (le_spec ..))),
    (LeOff.of_le (spec_le inf_le_right)).trans (h1.symm.1.trans (.of_le (le_spec ..)))⟩

variable [BasicAPI]

lemma prefix_price (i) (h : M ≤ N) {x} (hx : F.Actual x) :
    N.axis i x = M.axis i x + ↑((M.spec N x).charges i - M.charges i) := by
  rw [F.ax.axis_change h i hx, F.ax.charges_sub (le_spec ..),
    EReal.coe_ennreal_toReal (F.basic.beta_finite _ (M.spec N x).small M.large).ne,
    val_spec, Gap.congr_left _ (F.beta_bd ..) (Gap.zero _ (F.le_bd _)), sup_comm, Gap.sup]

variable [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]

lemma readIntegral [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℝ)
    {g : Ω → Gauge F} (hr : ∀ z, (g z).Reads)
    (hm : P ≤ M) (hn : P ≤ N) (i) {x} (hx : F.Actual x)
    (e : ∫ z, w z * delta g (P.spec M x) (P.spec N x) z ∂μ =
      (P.spec N x).charges i - (P.spec M x).charges i) :
    N.axis i x = M.axis i x + ↑(∫ z, w z * ((g z).J x N - (g z).J x M) ∂μ) := by
  have d z : (g z).J x N - (g z).J x M = delta g (P.spec M x) (P.spec N x) z := by
    unfold delta
    linarith only [(hr z).J_spec hm hx, (hr z).J_spec hn hx]
  simp_rw [d, e]
  rw [prefix_price i hn hx, prefix_price i hm hx, add_assoc, ← EReal.coe_add,
    add_comm (_ - P.charges i), sub_add_sub_cancel]

lemma AxisFits.change {i p} {g} (k : AxisFits sym i p g)
    {t} (ht : 0 ≤ t) (h : Near (B.lane i p t) M N) {x} (hx : F.Actual x) :
    N.axis i x = M.axis i x +
      ↑(∫ z, (g z).J x N - (g z).J x M ∂phaseMeasure G p) := by
  have e := k.bill (near_spec ((B.lane i p).nonneg ht) h x)
  simpa only [one_mul] using readIntegral (phaseMeasure G p) (fun _ => 1) k.reads
    (inf_le_left (a := M) (b := N)) inf_le_right i hx (by simpa only [one_mul])

end OAI.NumberTheory.Langlands.BlochKato.Gauge
