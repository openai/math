module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Endpoint penalty limit

On a regular endpoint we can approximate the upper semicontinuity bound
by a linear distance error with arbitrarily small constant. Supermodularity
against the two endpoints then gives a call upper bound for the penalized
degree.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Topology Sheet

variable {C : Sheet} [C.Length]

section charge

variable {ι : Type*} [Fintype ι] {d : Deg C.Cut ℝ}

private lemma charge_supermod (F : ι → C.Cut) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (X Y : C.Cut) :
    let f := fun Z ↦ ∑ i, a i * len (Z ⊓ F i)
    f X + f Y ≤ f (X ⊓ Y) + f (X ⊔ Y) := by
  dsimp
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (ha i)
  rw [← len_val]
  apply add_le_add
  · apply len_mono
    exact le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  · exact len_mono (sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl))

lemma Law.addCuts (hd : d.Law) (F : ι → C.Cut) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (d.addCuts F a).Law :=
  hd.plus _ (by simp) (charge_supermod F ha)

lemma Good.addCuts (hd : d.Good) (F : ι → C.Cut) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (d.addCuts F a).Good := by
  apply hd.plus _ (by simp) (charge_supermod F ha)
  · exact continuous_finsetSum _ (fun _ _ ↦ continuous_const.mul
      (continuous_len.comp (continuous_id.inf continuous_const)))
  · exact ⟨∑ i, a i * len (F i), fun _ _ ↦ Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (len_mono inf_le_right) (ha i)⟩

lemma FullOn.addCuts {V} (hd : d.FullOn V) (F : ι → C.Cut) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (d.addCuts F a).FullOn V :=
  ⟨hd.toGood.addCuts F ha, hd.top, hd.le⟩

lemma FullOn.penalizeSeg {V} (hd : d.FullOn V) (A B : C.Cut) {r} (hr : 0 ≤ r) :
    (d.penalizeSeg A B r).FullOn V :=
  (hd.addCuts _ (fun _ ↦ hr)).shift _

end charge

lemma feasible_of_subdegree {L : Type*} [LE L] {d D : Deg L ℝ} (hD : D.Feasible)
    (hd : ∃ x, d.Reg x) (h : ∀ x, d.Reg x → D.Reg x ∧ D.deg x = d.deg x) :
    d.Feasible where
  nonempty := hd
  bdd := by
    obtain ⟨c,hc⟩ := hD.bdd
    exact ⟨c, fun x hx ↦ (h x hx).2 ▸ hc (h x hx).1⟩
  host := by
    obtain ⟨u,hu⟩ := hD.host
    exact ⟨u, fun x hx ↦ hu (h x hx).1⟩

private lemma approx {D : Deg C.Cut ℝ} (hD : D.Good) (A : C.Cut)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ Y, D.Reg Y → D.deg Y ≤ D.deg A + ε + r * dist Y A := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (hD.usc.eventually (x := A) (fun _ ↦ lt_add_of_pos_right (D.deg A) he))
  obtain ⟨c,hc⟩ := hD.bdd
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((c - D.deg A) / δ)] with r hr hr'
  intro Y hY
  by_cases hy : dist Y A < δ
  · exact (h hy hY).le.trans (le_add_of_nonneg_right (by positivity))
  · have h₁ := (div_le_iff₀ hδ).mp hr'
    have h₂ := mul_le_mul_of_nonneg_left (not_lt.mp hy) hr
    linarith only [he, hc hY, h₁, h₂]

variable {d D : Deg C.Cut ℝ}
  (hd : d.Law) (hD : D.Good)
  (h : ∀ Y, d.Reg Y → D.Reg Y ∧ D.deg Y = d.deg Y)
  {A B : C.Cut} (le : A ≤ B) (ha : d.Reg A) (hb : d.Reg B) (t : ℝ)

include hD h in
private lemma approx_score {A : C.Cut} (ha : d.Reg A) (t : ℝ) {ε} (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ Y, d.Reg Y → d.score t Y ≤ d.score t A + ε + r * dist Y A := by
  filter_upwards [approx (hD.shift (-t)) A he] with r hr
  intro Y hY
  simpa only [shift, deg_plus, neg_mul, (h Y hY).2, (h A ha).2, score, sub_eq_add_neg]
    using (hr Y (h Y hY).1)

private lemma dist_sup (Y B : C.Cut) : dist (Y ⊔ B) B = gap Y B := by
  rw [Cut.dist_eq, d1, gap_sup]
  simp [gap]

private lemma dist_inf (Y A : C.Cut) : dist (Y ⊓ A) A = gap A Y := by
  rw [Cut.dist_eq, d1]
  simp [gap, inf_comm]

lemma penalizeSeg_score (d : Deg C.Cut ℝ) (A B : C.Cut) (r t : ℝ) (Y : C.Cut) :
    (d.penalizeSeg A B r).score t Y =
      d.score t Y + r * len A - r * (gap A Y + gap Y B) := by
  unfold score; rw [penalizeSeg_deg]; ring

include hd hD h le ha hb

lemma eventually_penalizeSeg_score_le {ε} (he : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ Y, d.Reg Y →
      (d.penalizeSeg A B r).score t Y ≤ d.score t ((Y ⊓ B) ⊔ A) + r * len A + ε := by
  filter_upwards [approx_score hD h ha t (half_pos he), approx_score hD h hb t (half_pos he)]
    with r h₁ h₂
  intro Y hY
  specialize h₁ _ (hd.inf hY ha)
  specialize h₂ _ (hd.sup hY hb)
  rw [dist_inf] at h₁
  rw [dist_sup] at h₂
  have h₃ := hd.score_supermod hY hb t
  have h₄ := hd.score_supermod (hd.inf hY hb) ha t
  rw [inf_assoc Y B A, inf_eq_right.mpr le] at h₄
  rw [penalizeSeg_score]
  linarith only [h₁, h₂, h₃, h₄]

lemma tendsto_penalty :
    Tendsto (fun r ↦ (d.penalizeSeg A B r).H t - r * len A) atTop
      (𝓝 ((d.interval A B).H t + d.score t A)) := by
  let : Fact (A ≤ B) := ⟨le⟩
  let : LenZero (Set.Icc A B) := ⟨sub_self (len A)⟩
  have fi : (d.interval A B).Feasible := by
    apply feasible_of_subdegree (hD.interval (y := B) (h A ha).1).feasible
    · exact ⟨⟨A, le_rfl, le⟩, ha⟩
    · intro y hy
      exact ⟨(h _ hy).1, by rw [deg_interval, deg_interval, (h _ hy).2, (h A ha).2]⟩
  have isc (y : Set.Icc A B) :
      (d.interval A B).score t y = d.score t y - d.score t A := by
    unfold score
    rw [deg_interval, show len y = len y.val - len A from rfl]
    ring
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_ge_atTop 0,
    eventually_penalizeSeg_score_le hd hD h le ha hb t (half_pos he)] with r hr hu
  have fp : (d.penalizeSeg A B r).Feasible := by
    have hf : (D.penalizeSeg A B r).Good :=
      (hD.addCuts _ (fun _ ↦ hr)).shift _
    refine feasible_of_subdegree hf.feasible ⟨A, ha⟩ ?_
    intro y hy
    exact ⟨(h _ hy).1, by rw [penalizeSeg_deg, penalizeSeg_deg, (h _ hy).2]⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · suffices (d.interval A B).H t ≤ (d.penalizeSeg A B r).H t - r * len A - d.score t A by
      linarith only [he, this]
    apply fi.H_le_iff.mpr
    intro y hy
    have hs := fp.score_le_H (x := y.val) t hy
    rw [penalizeSeg_score] at hs
    rw [isc]
    simpa [gap, inf_eq_left.mpr y.property.1, inf_eq_left.mpr y.property.2, le_sub_iff_add_le]
      using hs
  · suffices (d.penalizeSeg A B r).H t ≤
        (d.interval A B).H t + d.score t A + r * len A + ε / 2 by
      linarith only [he, this]
    apply fp.H_le_iff.mpr
    intro Y hY
    let y : Set.Icc A B := ⟨(Y ⊓ B) ⊔ A, le_sup_right, sup_le inf_le_right le⟩
    have hs := fi.score_le_H (x := y) t (hd.sup (hd.inf hY hb) ha)
    rw [isc] at hs
    exact (hu Y hY).trans (add_le_add_left (add_le_add_left (sub_le_iff_le_add.mp hs) _) _)

end OAI.NumberTheory.BSD.RADCOM.Deg

namespace OAI.NumberTheory.BSD.RADCOM.C11

theorem clamp : Clamp where
  addCuts hd := hd.addCuts
  penalizeSeg hd := hd.penalizeSeg
  limit hd hD := Deg.tendsto_penalty hd hD.toGood

end OAI.NumberTheory.BSD.RADCOM.C11
