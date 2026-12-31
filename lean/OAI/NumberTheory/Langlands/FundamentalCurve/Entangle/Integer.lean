module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Interior
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Probes.ProbeDensity
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.MorePacket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Models

/-!
# Integer criterion

For the rectangle axiom it suffices to test on integer probe families
that give interior tests and include a fixed deck of integer probes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal
open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

lemma Models.smul {p : L → Prop} {d : L → ℝ} {D : Degree L}
    (h : Models p d D) {r : ℝ≥0} (hr : 0 < r) :
    Models p ((r:ℝ) • d) (r • D) where
  on hx := by simp [h.on hx]
  off hx := by
    rw [Degree.smul_apply,h.off hx]
    exact EReal.mul_bot_of_pos (by exact_mod_cast hr)

namespace Chart

variable {K : Type} [Fintype K] {Z : Probes ι K} {c : Chart L ι}

lemma interior_models (hZ : Z.Integral) (P : Degree L → Prop)
    (hadd : ∀ {D E}, P D → P E → P (D+E))
    (hsmul : ∀ {r : ℝ≥0}, 0 < r → ∀ {D}, P D → P (r • D))
    (h : ∀ {J : Type} [Fintype J] (Y : Probes ι J),
      Y.Carries Z → Y.test ∈ interior (tests ι) →
      ∃ D, Models c.reg (c.d Y.test) D ∧ P D)
    {x} (hx : x ∈ interior (tests ι)) :
    ∃ D, Models c.reg (c.d x) D ∧ P D := by
  apply Z.pd_induction hZ (fun x => ∃ D, Models c.reg (c.d x) D ∧ P D) _ _ _ h hx
  · rintro a b ⟨D,hD,hD'⟩ ⟨E,hE,hE'⟩
    rw [d_add]
    exact ⟨_,hD.add (fun _ => hE.on),hadd hD' hE'⟩
  · rintro r hr a ⟨D,hD,hD'⟩
    let s : ℝ≥0 := ⟨r,hr.le⟩
    have hs : 0 < s := hr
    rw [d_smul]
    exact ⟨_,hD.smul hs,hsmul hs hD'⟩
  · rintro a b he ⟨D,hD,hD'⟩
    refine ⟨D,hD.congr (fun x hx => ?_),hD'⟩
    unfold d
    rw [← c.deg_sym hx,he,c.deg_sym hx]

lemma closed_integer (hZ : Z.Integral)
    (h : ∀ {J : Type} [Fintype J] (Y : Probes ι J),
      Y.Carries Z → Y.test ∈ interior (tests ι) →
      ∃ D, Models c.reg (c.d Y.test) D) : c.Closed := by
  intro x hx
  simpa using interior_models (c:=c) hZ (fun _ => True) (by simp) (by simp)
    (fun Y hY hy => by simpa using h Y hY hy) hx

variable [CutOK L]

lemma interior_finite (hZ : Z.Integral)
    (h : ∀ {J : Type} [Fintype J] (Y : Probes ι J),
      Y.Carries Z → Y.test ∈ interior (tests ι) → c.w Y.test ≠ ∞) :
    ∀ X ∈ interior (tests ι), c.w X ≠ ∞ := by
  intro X hx
  apply And.right
  apply Z.pd_induction hZ (fun Y => Y ∈ tests ι ∧ c.w Y ≠ ∞) _ _ _ _ hx
  · rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨(tests_cone ι).add ha hb, ?_⟩
    have hw := Warm.add ⟨c.goodRaw ha,ha'⟩ ⟨c.goodRaw hb,hb'⟩
    rw [w,d_add]; exact hw.finite
  · rintro r hr a ⟨ha,ha'⟩
    refine ⟨(tests_cone ι).smul hr.le ha,?_⟩
    rw [w_smul c ha hr.le]
    exact ENNReal.mul_ne_top (by finiteness) ha'
  · rintro a b he ⟨ha,ha'⟩
    rw [←sym_mem_tests, ←w_sym, ←he, sym_mem_tests,w_sym]
    exact ⟨ha,ha'⟩
  · intro J _ Y hy hy'
    exact ⟨Y.mem,h Y hy hy'⟩

lemma Rect.scale {κ e} {I J : Type} [Fintype I] [Fintype J]
    {X : Probes ι I} {Y : Probes ι J} (h : c.Rect κ e X Y)
    (hx : c.w X.test ≠ ∞) (hy : c.w Y.test ≠ ∞) {s : ℝ} (hs : 0 < s) :
    c.Rect κ e (X.scale s) (Y.scale s) := by
  rw [rect_iff_reach,packet_scale]
  intro R hr
  have h2 : 0 < s^2 := by positivity
  obtain ⟨Q,hQ,rfl⟩ := Packet.reach_scale h2.ne'
    (fun h => ⟨h.1,h.2.smul (inv_nonneg.mpr h2.le)⟩) hr
  have hw := warm_reach (X:=X) (Y:=Y)
    ⟨c.goodRaw X.mem,hx⟩ ⟨c.goodRaw Y.mem,hy⟩ hQ
  intro t ht
  rw [Packet.scale_a,Packet.scale_b,smul_comm t, ←smul_add,
    real_fuel_smul hw.1.base h2.le, real_fuel_smul (hw.1.add (hw.2.smul ht.le)).base h2.le]
  simp only [Packet.scale]
  linear_combination (s^2)^2 * rect_iff_reach.mp h hQ t ht

open Filter

lemma of_integer {κ : Fin 2 → ℝ} {e : Form (Test ι)}
    (hZ : Z.Integral)
    (hκ : ∀ b, κ b ∈ Set.Ioc 0 1)
    (hs : ∀ X Y, e (sym X) Y = e X Y)
    (hf : ∀ {J : Type} [Fintype J] (Y : Probes ι J),
      Y.Carries Z → Y.test ∈ interior (tests ι) → c.w Y.test ≠ ∞)
    (hr : ∀ {I J : Type} [Fintype I] [Fintype J] (X : Probes ι I) (Y : Probes ι J),
      X.Carries Z → X.test ∈ interior (tests ι) →
      Y.Carries Z → Y.test ∈ interior (tests ι) → c.Rect κ e X Y) :
    AX c κ e := by
  have hi := interior_finite hZ hf
  apply of_interior hκ hs hi
  intro I J _ _ X Y hx hy
  have h0 : (Z.scale 0).test = 0 := by simp
  apply Rect.unpad h0 h0
  apply Rect.limit (X.augment_conv Z) (Y.augment_conv Z)
  · intro t ht
    apply tracks_pd hi
    · simp only [Probes.sum_test,h0,add_zero]
      rw [add_comm]
      exact (tests_cone ι).add_int ((tests_cone ι).smul ht Y.mem) hx
    · exact (X.augment_conv Z).test.add
        (tendsto_const_nhds.smul (Y.augment_conv Z).test)
  · filter_upwards [eventually_gt_atTop 0, X.eventually_augment_pd Z hx,
      Y.eventually_augment_pd Z hy] with s hs ha hb
    exact Rect.scale (hr _ _ (X.augment_carries Z hZ s) ha (Y.augment_carries Z hZ s) hb)
      (hi _ ha) (hi _ hb) (inv_pos.mpr hs)
