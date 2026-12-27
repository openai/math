module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.PrismAPI


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels

open Set Filter Choir MeasureTheory Center
open scoped Topology

variable {I : Type} [Fintype I] (X : I → Voice)

def boxImage (a : I → ℂ) (d w y : ℝ) : Image (mix X a) (box d w y) where
  poles := (mix_compact X a _ (compact_box d w y)).toFinset
  correct := Set.Finite.coe_toFinset _
  left _ hz := ((Set.Finite.mem_toFinset _).mp hz).1.1.2

lemma Grid.size (g : Grid) {K J N : ℝ}
    (hd : g.d/g.t ≤ K) (hw : g.w/g.t ≤ J*N) (hN : 1 ≤ N) :
    (g.col : ℝ) ≤ K+2 ∧ (g.nodes.card : ℝ) ≤ (K+2) * (2*J+2) * N := by
  have col := (add_le_add_left hd 2)
  refine ⟨g.col_le.trans col, g.card_le.trans ?_⟩
  have := g.ht
  have := g.hw
  have hk : 0 < K := (div_pos g.hd g.ht).trans_le hd
  rw [mul_assoc (K+2), mul_div_assoc]
  exact mul_le_mul col (by linarith) (by positivity) (by positivity)

namespace Resolution

variable {θ H B δ : ℝ}

abbrev size (R Y : ℝ) := R * m R Y

abbrev frame (a : I → ℂ) (B R Y : ℝ) : Image (mix X a) (window B R Y) :=
  boxImage X a (depth B R Y) R Y

lemma costs (hθ : 0 < θ) (hH : 1 ≤ H) (hB : 1 ≤ B) :
    ∃ G M : ℝ, 0 < G ∧ 0 < M ∧ ∀ᶠ R in atTop, ∀ Y, θ * m R Y ≤ Real.log R →
      Eligible R Y ∧ 1 ≤ size R Y ∧ depth B R Y * m R Y ≤ G ∧
      ∀ a, h X a ≤ H → (frame X a B R Y).tv ≤ M * size R Y := by
  obtain ⟨C,hC,bound⟩ := tapered.mass X hH hB
  have Bp := zero_lt_one.trans_le hB
  have Cp := zero_lt_one.trans_le hC
  let K := Real.exp (2*(1/θ))
  have Kp : 0 < K := Real.exp_pos _
  refine ⟨B*(1/θ)*(1/θ), C*K, by positivity, by positivity, ?_⟩
  filter_upwards [bound, eventually_wide, eventually_ge_atTop 1,
    eventually_ge_atTop (100000*(1/θ))] with R tv hw hr scale
  intro Y hy
  have hp := hw.logRpos
  have hm := hw.mpos Y
  have rp := hw.Rpos
  have hL := hw.Lpos
  have ratio : m R Y / Real.log R ≤ 1/θ := by
    rw [div_le_div_iff₀ hp hθ, one_mul, mul_comm]
    exact hy
  have hb := (hw.beta_le Y).trans ratio
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right scale hp.le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_self hm.le).trans ((div_le_iff₀ hp).mp ratio)) (by norm_num)
  · exact one_le_mul_of_one_le_of_one_le hr
      ((by norm_num : (1:ℝ) ≤ 100).trans (hw.logR.trans (hw.logR_le Y)))
  · rw [depth, div_mul_eq_mul_div, mul_div_assoc]
    gcongr
  · intro a ha
    refine (tv Y a ha _ (frame X a B R Y).subset).trans ?_
    have hl : L R ≤ m R Y :=
      le_trans (div_le_self hp.le (by norm_num)) (hw.logR_le Y)
    rw [mul_right_comm C K]
    unfold size K
    gcongr

variable {R Y c C M : ℝ}

lemma valid (f : FieldOfView B R Y c C) (A : Alphabet) (a : I → ℂ)
    (hδ : 0 < δ) (hc : 0 < c) (hw : Wide R) (hy : θ * m R Y ≤ Real.log R)
    (mesh : 2*c*M ≤ δ) (radius : M / A.H ≤ δ*θ/2) (step : C*A.s ≤ δ*θ)
    (tv : (frame X a B R Y).tv ≤ M * size R Y) {p r}
    (hr : r ≤ δ*θ/2) (hp : f.Reads (mix X a) A.letters (r * size R Y) p) :
    Valid B R Y δ (mix X a) (f.observation p) := by
  have hm := hw.mpos Y
  have rp := hw.Rpos
  have big : 0 ≤ size R Y := mul_nonneg rp.le hm.le
  have budget : δ*θ*size R Y ≤ δ*R*Real.log R := by
    rw [size, mul_assoc, mul_left_comm θ R, ← mul_assoc]
    gcongr
  refine f.rounded (fun _ hz => hz.1.2) (frame X a B R Y) A
    (by positivity) hp ?_ ?_ ?_
  · refine le_trans ?_ budget
    refine (add_le_add (div_le_div_of_nonneg_right tv A.hH.le)
      (mul_le_mul_of_nonneg_right hr big)).trans ?_
    rw [← div_mul_eq_mul_div, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [radius]) big
  · refine (mul_le_mul_of_nonneg_right f.card A.hs.le).trans (le_trans ?_ budget)
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right step big
  · refine (mul_le_mul_of_nonneg_right tv (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right mesh rp.le)
    apply le_of_eq
    unfold size
    field_simp

lemma resolves (A : Alphabet) {K err τ : ℝ} (he : τ ≤ err) (hs : τ ≤ A.s/2)
    (hτ : 0 < τ) (cover : K * 2 * τ ≤ err) (hK : 0 < K)
    (hH : 1 ≤ H) (dd : 0 < depth B R Y) (rw' : 0 < R) (ct : 0 < c / m R Y)
    (big : 0 ≤ size R Y)
    (sizes :
      let g : Grid := ⟨depth B R Y, R, Y, c / m R Y, dd, rw', ct⟩
      (g.col : ℝ) ≤ K ∧ (g.nodes.card : ℝ) ≤ C * size R Y)
    (hn : ∀ a, h X a = 1 → ¬ Valid B R Y δ (mix X a) 0)
    (read : ∀ a (f : FieldOfView B R Y c C) p, h X a ≤ H →
      ∀ r, r ≤ err → f.Reads (mix X a) A.letters (r * size R Y) p →
      Valid B R Y δ (mix X a) (f.observation p)) :
    Resolves X H B R Y δ c C A.letters τ := by
  let g : Grid := ⟨depth B R Y, R, Y, c / m R Y, dd, rw', ct⟩
  obtain ⟨q,qsub,qe⟩ := g.screen sizes.2
  have many (a) (ha : h X a = 1) (f : FieldOfView B R Y c C) :
      err * size R Y ≤
        (f.nodes.filter fun w => τ ≤ ‖f.mass (mix X a) w‖).card := by
    refine f.erase A (fun hf => hn _ ha ?_) hs
    have obs : f.observation 0 = 0 := by ext1; simp [Screen.observation]
    rw [← obs]
    exact read a f 0 (ha.le.trans hH) err le_rfl hf
  refine ⟨⟨q⟩, fun a f p ha => read a f p ha τ he,
    fun a f ha => (mul_le_mul_of_nonneg_right he big).trans (many a ha f), ?_⟩
  intro a ha
  let S := q.nodes.filter fun w => τ ≤ ‖q.mass (mix X a) w‖
  have sm (u : ℂ) (hu : u ∈ S) : q.mass (mix X a) u ≠ 0 :=
    norm_pos_iff.mp (hτ.trans_le (Finset.mem_filter.mp hu).2)
  obtain ⟨T,sub,card,sep⟩ := g.parity q qe ((Finset.filter_subset ..).trans qsub) sm
  refine ⟨T, (mul_le_mul_iff_right₀ (mul_pos hK two_pos)).mp ?_, sub, sep⟩
  rw [← mul_assoc (K*2) τ]
  refine (mul_le_mul_of_nonneg_right cover big).trans
    ((many a ha q).trans (card.trans ?_))
  have col : (g.col : ℝ) ≤ K := sizes.1
  gcongr

end Resolution

open Resolution

theorem resolution : Resolution := by
  intro I _ X θ H B δ hθ hH hB hδ
  obtain ⟨G,M,gp,mp,bound⟩ := costs X hθ hH hB
  let c := (δ/2)/(2*M)
  have hc : 0 < c := by unfold c; positivity
  have mesh : 2*c*M ≤ δ := by
    apply le_trans _ (half_le_self hδ.le)
    unfold c; apply le_of_eq; field_simp
  refine ⟨c,hc, ?_⟩
  let K := G/c + 2
  have kp : 0 < K := by unfold K; positivity
  let err := δ*θ/2
  have ep : 0 < err := by unfold err; positivity
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (K * (2*(1/c)+2))]
    with C cp hC
  let A : Alphabet := ⟨M / err, min 1 (err/C), by positivity, by positivity, min_le_left ..⟩
  have radius : M / A.H ≤ err := by
    change M / (M / err) ≤ err
    apply le_of_eq; field_simp
  have step : C * A.s ≤ δ*θ := by
    have : A.s ≤ err/C := min_le_right ..
    exact ((le_div_iff₀' cp).mp this).trans (half_le_self (by positivity))
  let τ := min err (min (A.s/2) (err/(K*2)))
  have tp : 0 < τ := lt_min ep (lt_min (half_pos A.hs) (by positivity))
  have cover : K * 2 * τ ≤ err := (le_div_iff₀' (by positivity)).mp
    (min_le_of_right_le (min_le_right ..))
  refine ⟨A.letters, τ, ⟨_,A.zero⟩, tp, ?_⟩
  filter_upwards [bound, eventually_wide] with R cost hw
  intro Y hy
  obtain ⟨el,hN,hd,tv⟩ := cost Y hy
  have hm := hw.mpos Y
  have big := zero_le_one.trans hN
  refine ⟨el, fun hn => resolves X A (min_le_left ..)
    (min_le_of_right_le (min_le_left ..)) tp cover kp hH (hw.depth_pos Y hB)
    hw.Rpos (div_pos hc hm) big ?_ hn ?_⟩
  · intro g
    have gd : g.d / g.t ≤ G/c := by
      change depth B R Y / (c / m R Y) ≤ _
      rw [div_div_eq_mul_div]
      gcongr
    have gw : g.w / g.t ≤ (1/c) * Resolution.size R Y := by
      change R / (c / m R Y) ≤ _
      rw [div_div_eq_mul_div, one_div_mul_eq_div]
    obtain ⟨col,card⟩ := g.size gd gw hN
    exact ⟨col, card.trans (mul_le_mul_of_nonneg_right hC big)⟩
  · intro a f p ha r hr
    exact valid X f A a hδ hc hw hy mesh radius step (tv a ha) hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Pixels
