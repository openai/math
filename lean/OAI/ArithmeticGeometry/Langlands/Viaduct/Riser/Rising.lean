module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Riser.Packing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Extract a flat witness to a profitable bid

The rising tier has a projected price window ending at `t`, so the high bid
on this tier is thin at `t` by optimality of the upper level, yet against a low cut
it reads above `t` (even pricing a phantom extra amount `c`).
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Riser

open NumberTheory.Langlands

open _root_.MeasureTheory WireSys

variable {W : Ac.{0}} [Tensor W] {H L B : WireSys W} [H.Complete] [L.Complete]
  {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
  (J : Joint H L Ω) (μ : Measure Ω)
  {X : W}

def pay (F : Score (H.pred X)) (x : L.pred X) :=
  ∫ ω, J.pair ω F (.ind x) ∂μ

theorem pay_bot (F : Score (H.pred X)) : pay J μ F ⊥ = 0 := by
  simp [pay, Joint.pair]

theorem pay_cyl (F : Score (H.pred X)) (x : L.pred X) (Y : W) :
    pay J μ ((H.rankCyl Y).mapScore F) (L.ten.cyl Y x) =
      L.mass Y * pay J μ F x := by
  rw [pay, pay, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have e : ((J.left ω).rankHom _).mapScore ((H.rankCyl Y).mapScore F) =
      ((J.world ω).rankCyl Y).mapScore (((J.left ω).rankHom X).mapScore F) :=
    Score.ext (funext fun _ => (J.left ω).app_cyl _ _)
  simp only [Joint.pair, e, RankHom.mapScore_ind, Emb.rankHom_apply]
  rw [(J.right ω).app_cyl, ← rankCyl_apply, ← RankHom.mapScore_ind, RankHom.pair_mapScore,
      rankCyl_scale, (J.right ω).mass_eq]

variable [OpensMeasurableSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ]
  {F : Score (H.pred X)}

theorem pay_super (h : F.L2) : Supermodular (pay J μ F) := by
  intro x y
  have m (x : L.pred X) : Integrable (fun ω => J.pair ω F (.ind x)) μ :=
    J.integrable_pair h (Score.bounded_ind _).l2
  unfold pay
  rw [← integral_add (m _) (m _), ← integral_add (m _) (m _)]
  apply integral_mono ((m x).add (m y)) ((m _).add (m _))
  intro ω
  simp only [Joint.pair, RankHom.mapScore_ind, map_sup, map_inf, Pi.add_apply]
  exact Score.supermodular_pair_ind (h.l1.mapScore _) ..

variable [B.Attained] (i : B.Emb H) (j : B.Emb L)

/-- A profitable tier: `F` is the high bid; data on [a, b] suffice. -/
private def Rising (c t : ℝ) (NeedsPin : Prop) (a b : B.pred X) : Prop :=
  ∃ (F : Score (H.pred X)) (x : L.pred X),
    F.Bounded ∧ (NeedsPin → Pin F) ∧ Bearing.Best (i.rankHom X) F t a ∧
    j a ≤ x ∧ x ≤ j b ∧
    t * (rk x - rk a + c * (rk b - rk a)) < pay J μ F x - pay J μ F (j a)

variable {J i j μ} {c t : ℝ} {NeedsPin : Prop}

omit [OpensMeasurableSpace Ω] [CompactSpace Ω] [IsFiniteMeasure μ] in
private theorem rising_amp {a b : B.pred X} (h : Rising J μ i j c t NeedsPin a b)
    (Y : W) (hY : 0 < B.mass Y) :
    Rising J μ i j c t NeedsPin (B.ten.cyl Y a) (B.ten.cyl Y b) := by
  obtain ⟨F, x, hF, hP, hopt, h₁, h₂, hw⟩ := h
  refine ⟨(H.rankCyl Y).mapScore F, L.ten.cyl Y x, hF.mapScore _, fun hp => (hP hp).map _,
          Cylinder.best_cyl _ _ hF.l2.l1 hopt, ?_, ?_, ?_⟩
  · rw [j.app_cyl]; exact (L.rankCyl Y).monotone h₁
  · rw [j.app_cyl]; exact (L.rankCyl Y).monotone h₂
  · rw [j.app_cyl, pay_cyl, pay_cyl, rk_cyl, rk_cyl, rk_cyl, ← j.mass_eq]
    linear_combination B.mass Y * hw

variable [B.HasTransverse]

private theorem rise (ha : J.Agree i j)
    {a b : B.pred X} (h : Rising J μ i j c t NeedsPin a b) (hab : a < b) :
    ∃ (Y : W) (G : Score (H.pred Y)) (y : L.pred Y),
      B.mass Y = 1 ∧ G.Bounded ∧ (NeedsPin → Pin G) ∧ Thin i G t ∧
      t * (rk y + c) < pay J μ G y := by
  obtain ⟨X, Y, a, b, ⟨F, x, hF, hP, hopt, h₁, h₂, hw⟩, width, ⟨r⟩⟩ :=
    amplify (Rising J μ i j c t NeedsPin) rising_amp h hab
  refine ⟨Y, (r.rebase i).drop F, (r.rebase j).pack x, r.mass.trans width,
    (r.rebase i).bounded hF, fun hp => (r.rebase i).pin (hP hp), r.thin hF.l2.l1 hopt, ?_⟩
  rw [Rail.rk_pack _ h₁ h₂, j.rk_app]
  rw [width, mul_one] at hw
  refine hw.trans_eq ?_
  unfold pay
  rw [← integral_sub (J.integrable_pair hF.l2 (Score.bounded_ind _).l2)
    (J.integrable_pair hF.l2 (Score.bounded_ind _).l2)]
  exact integral_congr_ae (.of_forall fun ω => (r.mixed ha hF.l2.l1 h₁ h₂ ω).symm)

theorem extract (ha : J.Agree i j) {u v} (hF : F.InRange u v)
    (hc : 0 ≤ c) {x : L.pred X}
    (hw : ((j.rankHom X).mapScore (proj i F)).pair (.ind x) + c * F.mean < pay J μ F x) :
    ∃ (t : ℝ), u < t ∧ ∃ (Y : W) (G : Score (H.pred Y)) (y : L.pred Y),
      B.mass Y = 1 ∧ G.Bounded ∧ (Pin F → Pin G) ∧ Thin i G t ∧
      t * (rk y + c) < pay J μ G y := by
  have hP := Bearing.inRange (i.rankHom X) rfl hF
  have mean : ((j.rankHom X).mapScore (proj i F)).mean = F.mean := by
    simp [proj, Bearing.mean _ hF.l2.l1]
  rw [← mean] at hw
  obtain ⟨s, t, hs, ht, hab, z, h₁, h₂, h⟩ := Grading.locate (hP.mapScore (j.rankHom X))
    (pay_bot ..) (pay_super _ _ hF.l2) hc hw
  refine ⟨t, hs.trans_lt ht, rise ha (a := (proj i F).ge t) (b := (proj i F).ge s)
    ⟨F, z, hF.bounded, id, Bearing.opt _ hF.l2.l1 t, h₁, h₂, ?_⟩ ?_⟩
  · simpa only [RankHom.ge_mapScore, Emb.rankHom_apply, Emb.rk_app, proj] using h
  · exact lt_of_le_not_ge ((proj i F).ge_antitone ht.le)
      fun h => hab.not_ge ((j.rankHom X).monotone h)

/-- Extract a flat pin at level 1 (divide out the tier price). -/
theorem extract_pin (ha : J.Agree i j) (hp : Pin F)
    (hc : 0 ≤ c) {x : L.pred X}
    (hw : ((j.rankHom X).mapScore (proj i F)).pair (.ind x) + c * F.mean < pay J μ F x) :
    ∃ (Y : W) (G : Score (H.pred Y)) (y : L.pred Y),
      B.mass Y = 1 ∧ Pin G ∧ Thin i G 1 ∧ rk y + c < pay J μ G y := by
  obtain ⟨v, hF⟩ : ∃ v, F.InRange 0 v := by
    obtain ⟨x, k, hk, rfl⟩ := hp
    exact ⟨k, by simpa using (Score.inRange_ind x).scale hk.le⟩
  obtain ⟨t, ht, Y, G, y, hm, -, hG, hthin, hy⟩ := extract ha hF hc hw
  have hi := inv_pos.mpr ht
  refine ⟨Y, G.scale (t⁻¹), y, hm, ?_, ?_, ?_⟩
  · obtain ⟨x, k, hk, rfl⟩ := hG hp
    exact ⟨x, _, mul_pos hi hk, Score.scale_scale _ hk.le hi.le⟩
  · intro z
    rw [Score.scale_pair _ _ hi.le, one_mul, inv_mul_le_iff₀ ht]
    exact hthin z
  · unfold pay Joint.pair
    simp only [RankHom.mapScore_scale, Score.scale_pair _ _ hi.le, integral_const_mul]
    rw [lt_inv_mul_iff₀ ht]
    exact hy

omit [B.Attained] [B.HasTransverse] in
theorem pin_estimate (hp : Pin F) (h : Thin i F 1) (hm : J.Test i μ)
    (E : Set Ω) (y : L.pred X) :
    F.mean ≤ B.mass X ∧ pay J (μ.restrict E) F y ≤ rk y ∧
    pay J (μ.restrict E) F y ≤ μ.real E * F.mean := by
  have hF : F.Bounded := by
    obtain ⟨x, k, -, rfl⟩ := hp
    exact (Score.bounded_ind _).scale _
  have band (ω) : J.pair ω F (.ind y) ∈ Set.Icc 0 F.mean := by
    obtain ⟨x, k, hk, rfl⟩ := hp
    rw [Score.mean_scale _ hk.le, Score.mean_ind, Joint.pair, RankHom.mapScore_scale,
        RankHom.mapScore_ind, RankHom.mapScore_ind, Score.scale_pair _ _ hk.le,
        Score.ind_pair_ind, Emb.rankHom_apply]
    exact ⟨mul_nonneg hk.le ((J.world ω).rk_nonneg _),
      mul_le_mul_of_nonneg_left
        ((rk_mono inf_le_left).trans_eq ((J.left ω).rk_app _)) hk.le⟩
  have hint := J.integrable_pair (μ := μ) hF.l2 (Score.bounded_ind y).l2
  refine ⟨by simpa using h ⊤, ?_, ?_⟩
  · rw [← one_mul (rk y)]
    exact (integral_mono_measure Measure.restrict_le_self
      (.of_forall fun ω => (band ω).1) hint).trans (hm hF h y)
  · rw [← smul_eq_mul, ← setIntegral_const]
    exact integral_mono hint.integrableOn (integrable_const _) fun ω => (band ω).2

omit [OpensMeasurableSpace Ω] [CompactSpace Ω] in
private theorem twice (m : Measure Ω) {X : W} (F : Score (H.pred X)) (y : L.pred X) :
    pay J ((2 : NNReal) • m) F y = 2 * pay J m F y := by
  simp [pay, NNReal.smul_def]

theorem flatten (hm : J.Test i μ) (ha : J.Agree i j)
    {E : Set Ω} (he : 0 < μ.real E)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (X : W) (x : H.pred X) (y : L.pred X) (k : ℝ),
      0 ≤ k ∧ k * rk x = 1 ∧
      let F := (Score.ind x).scale k
      μ.real E - δ ≤ 2 * (∫ ω in E, J.pair ω F (.ind y) ∂μ) -
        ((j.rankHom X).mapScore (proj i F)).pair (.ind y))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (X : W) (x : H.pred X) (y : L.pred X) (k : ℝ),
      0 ≤ k ∧ B.mass X = 1 ∧ 1 - ε ≤ k * rk x ∧ rk y ≤ μ.real E + ε ∧
      Thin i ((Score.ind x).scale k) 1 ∧
      μ.real E - ε ≤ ∫ ω in E, J.pair ω ((Score.ind x).scale k) (.ind y) ∂μ := by
  obtain ⟨c, hc, hεc, hmul, hce⟩ :
      ∃ c, 0 ≤ c ∧ μ.real E - ε ≤ c ∧ μ.real E * (1 - ε) ≤ c ∧ c < μ.real E :=
    ⟨max 0 (max _ _), le_max_left .., (le_max_left ..).trans (le_max_right ..),
      (le_max_right ..).trans (le_max_right ..),
      max_lt he (max_lt (sub_lt_self _ hε) (by nlinarith))⟩
  obtain ⟨X, x, y, k, hk, hx, hw⟩ := h _ (half_pos (sub_pos.mpr hce))
  dsimp only at hw
  let F := (Score.ind x).scale k
  have hp : Pin F :=
    ⟨x, k, lt_of_le_of_ne hk (by rintro rfl; simp at hx), rfl⟩
  have hmu : F.mean = 1 := by simpa [F, Score.mean_scale _ hk] using hx
  have beat : ((j.rankHom X).mapScore (proj i F)).pair (.ind y) + c * F.mean <
      pay J ((2 : NNReal) • (μ.restrict E)) F y := by
    rw [hmu, twice, pay]
    linarith only [hw, hce]
  obtain ⟨Y, G, z, hmass, hG, hthin, hz⟩ := extract_pin ha hp hc beat
  rw [twice] at hz
  obtain ⟨one, p, q⟩ := pin_estimate hG hthin hm E z
  rw [hmass] at one
  have read : c ≤ pay J (μ.restrict E) G z := by linarith only [hz, p]
  have avg : 1 - ε ≤ G.mean := (mul_le_mul_iff_right₀ he).mp (hmul.trans (read.trans q))
  have small : rk z ≤ μ.real E + ε := by
    linarith only [hz, q, hεc, mul_le_mul_of_nonneg_left one he.le]
  obtain ⟨w, k, hk, rfl⟩ := hG
  rw [Score.mean_scale _ hk.le, Score.mean_ind] at avg
  exact ⟨Y, w, z, k, hk.le, hmass, avg, small, hthin, hεc.trans read⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Riser
