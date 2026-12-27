module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Eye.Aperture
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.ScaleAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.PrismAPI


set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center
namespace Eye

open Choir Matrix Set Filter
open scoped Topology

variable {I : Type} [Fintype I] {X : I → Voice}
variable {H g B C M t R Y : ℝ} {row : Row R} {F : ℝ → ℂ}

/-! ### Counting using robust rank -/

lemma rank_spots {n : ℕ} (s : Finset ℂ) (ρ : ℂ → ℂ) (v w : ℂ → Fin n → ℂ) :
    (∑ z ∈ s, ρ z • vecMulVec (v z) (w z)).rank ≤ s.card :=
  (Deck.rank_sum_le ..).trans <|
    (Finset.sum_le_sum fun _ _ => (Deck.rank_smul_le ..).trans (rank_vecMulVec_le ..)).trans
      (by simp)

def Robust (X : I → Voice) (g Y : ℝ) (row : Row R) : Prop :=
  ∀ a, h X a = 1 → ∀ P : Sq (N R), nuclear (exactMatrix Y row (mix X a) - P) ≤ g →
    g*R*Real.log R ≤ P.rank

lemma counting (X : I → Voice) (hH : 1 ≤ H) (hg : 0 < g)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hM : 1 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ g ∧ 202*C*δ ≤ g ∧
      ∀ {R Y t : ℝ} {F} {row : Row R}, Wide R → Mass X H M B R Y →
        Focus X C H t B R Y F row → Robust X g Y row →
        ∀ a, 0 < h X a → Counts B R Y δ (mix X a) := by
  have cp := zero_lt_one.trans_le hC
  obtain ⟨D, hD, len⟩ := length B C M g cp (zero_lt_one.trans_le hM) hg
  let δ := min (g/(202*C)) (g/((D+1)*4))
  have dp : 0 < δ := by unfold δ; positivity
  have noise : 202*C*δ ≤ g := (le_div_iff₀' (by positivity)).mp (min_le_left ..)
  have dc : δ * (D+1) * 4 ≤ g := by
    rw [mul_assoc]; exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have dg : δ ≤ g := (le_mul_of_one_le_left dp.le (by linarith : 1 ≤ 202*C)).trans noise
  refine ⟨δ, dp, dg, noise, ?_⟩
  intro R Y t F row hw hm hf hr
  refine unscale fun a ha => ?_
  obtain ⟨s, hs, spot, full⟩ := exact_sum hf a
  have sub : (s : Set ℂ) ⊆ window B R Y := hs ▸ inter_subset_left
  have bound := hm _ (ha.le.trans hH) _ sub
  have rp := hw.Rpos
  have lp := hw.Lpos
  constructor
  · refine le_trans (b := g*R*Real.log R) ?_ ?_
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dg rp.le) hw.logRpos.le
    refine (hr a ha _ (by rw [sub_self, nuclear_zero]; exact hg.le)).trans ?_
    rw [spot, full]
    exact_mod_cast rank_spots s (mix X a) (column R Y) row
  intro k S y _ hk hS hy
  obtain ⟨n, hn, long, cheap⟩ := len _ (hw.one_le_beta Y)
  obtain ⟨f, hfS, spotsf⟩ := assign hw hs k S hS
  let v := fun z => col R Y n (y (f z)) z
  let P := ∑ z ∈ s, mix X a z • vecMulVec (v z) (row z)
  have cost : nuclear (exactMatrix Y row (mix X a) - P) ≤ g := by
    let price := Real.exp (-n : ℝ) * (C / (R * L R))
    have price_nonneg : 0 ≤ price := by dsimp [price]; positivity
    dsimp only [P]
    rw [full, ← Finset.sum_sub_distrib]
    refine (nuclear_sum ..).trans ?_
    calc
      _ ≤ ∑ z ∈ s, ‖mix X a z‖ * price := by
        refine Finset.sum_le_sum fun z hz => ?_
        rw [← smul_sub, kernel, ← sub_vecMulVec, nuclear_smul]
        gcongr
        refine nuclear_of_rank_one (rank_vecMulVec_le ..) price_nonneg fun i j => ?_
        rw [vecMulVec_apply, norm_mul]
        exact mul_le_mul (col_diff hw hB long _ z (sub hz) (hy _ _ (hfS z hz)) i)
          (hf.row_le z (sub hz) j) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ M * (R * L R) * Real.exp (2 * beta R Y) * price := by rw [← Finset.sum_mul]; gcongr
      _ ≤ g := le_trans (by unfold price; field_simp; exact le_rfl) cheap
  refine many hD dp dc hw hB k hk n hn
    (fun i => spots (window B R Y ∩ {z | z.im ∈ S i}) (mix X a))
    ((hr a ha P cost).trans ?_)
  rw [Nat.cast_le]
  dsimp only [P]
  rw [← Finset.sum_fiberwise _ f]
  refine (Deck.rank_sum_le ..).trans <| Finset.sum_le_sum fun i _ =>
    le_min ?_ ((rank_spots ..).trans (spotsf i))
  apply le_trans _ (rank_stripe row (mix X a) Y n (y i) (s.filter fun z => f z = i))
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  dsimp [v]
  rw [(Finset.mem_filter.mp hz).2]

/-! ### Choosing tolerance -/

variable {K η : ℝ}

/-- g allows three g-size nuclear errors plus proportional rank. -/
def Allows (K H η g : ℝ) : Prop :=
  ∀ {R : ℝ}, Wide R → ∀ {A P T : Sq (N R)}, hs A ≤ 2*H → fourth A ≤ K * hs A →
    Blurs (P-A) (g*R*Real.log R) (3*g) → Sonar.Trim K P T → hs (T-A) ≤ η

lemma tolerance (hK : 1 ≤ K) (H : ℝ) (hη : 0 < η) :
    ∃ g : ℝ, 0 < g ∧ Allows K H η g := by
  obtain ⟨c, J, hc, hJ, h⟩ := decoder hK
  let f := fun g : ℝ =>
    J * (2*H * (200*g) ^ (1/4 : ℝ) + (2*H) ^ (2/3 : ℝ) * (3*g) ^ (1/3 : ℝ) + 3*g)
  have cf : Continuous f := by unfold f; fun_prop (disch := positivity)
  have small : ∀ᶠ g in 𝓝[>] 0, f g < η :=
    (cf.continuousAt.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa [f, Real.zero_rpow] using hη))
  obtain ⟨g, fg, gp, gc⟩ :=
    (small.and (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < c/200))).exists
  refine ⟨g, gp, fun {R} hw {A P T} hs4 hfour blur trim => ?_⟩
  have r : g*R*Real.log R ≤ 200*g*(N R : ℝ) := calc
    _ = 200*g*(R*L R/2) := by unfold L; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw.scale.le_d (by positivity)
  refine ((h hfour ?_ ?_ (blur.mono r le_rfl)).2 trim).trans ?_
  · positivity
  · linarith
  · have := hs_nonneg A
    exact le_trans (by unfold f; gcongr) fg.le

/-! ### An observation matrix for a single tone -/

/-- Tolerance on the observed matrix. -/
def Takes (X : I → Voice) (H g Y : ℝ) (row : Row R) (a : I → ℂ) (P : Sq (N R)) : Prop :=
  h X a ≤ H ∧ Blurs (P - exactMatrix Y row (mix X a)) (g*R*Real.log R) g

variable {ε δ : ℝ}

lemma takes_report (hf : Focus X C H t B R Y F row) (hw : Wide R) (hC : 1 ≤ C)
    (dg : δ ≤ g) (noise : 202*C*δ ≤ g)
    {a obs} (ha : h X a ≤ H) (hv : Valid B R Y δ (mix X a) obs) :
    Takes X H g Y row a (observe obs (kernel Y row)) := by
  have rp := hw.Rpos
  have lp := hw.Lpos
  have cp := zero_lt_one.trans_le hC
  refine ⟨ha, (Fits.blurs hv (mix_compact X a _ (compact_window ..))
    ?_ ?_ (fun _ => rank_vecMulVec_le ..) hf.test).mono ?_ ?_⟩
  · positivity
  · gcongr
    exact le_mul_of_one_le_right rp.le hw.one_le_L
  · have := hw.logRpos
    gcongr
  · refine le_trans (le_of_eq ?_) noise
    rw [show Real.log R = 100*L R by unfold L; ring]
    field_simp
    ring

lemma takes_zero (hw : Wide R) (X : I → Voice) (hH : 1 ≤ H) (hg : 0 < g) (Y : ℝ) (row : Row R) :
    Takes X H g Y row 0 0 := by
  have := hw.Rpos
  have := hw.logRpos
  refine ⟨by rw [h_zero]; exact zero_le_one.trans hH, ⟨0, by simp; positivity, ?_⟩⟩
  simpa [mix_zero, exactMatrix, nuclear_zero] using hg.le

lemma decode (hf : Focus X C H g B R Y F row) (hw : Wide R)
    {A project} (hr : Ready (R := R) X K H ε η g Y F A project) (ht : Allows K H η g)
    {a P T} (ok : Takes X H g Y row a P) (trim : Sonar.Trim K P T) :
    hs (T - A a) ≤ η := by
  refine ht hw (hr.small a ok.1) (hr.fourth a ok.1) ?_ trim
  have e := blurs_of_nuclear (hf.error a ok.1)
  have d := blurs_of_nuclear ((nuclear_le_hs _).trans (hr.trim a ok.1))
  simpa only [sub_add_sub_cancel, add_zero, show g+g+g = 3*g by ring]
    using (ok.2.add e).add d

lemma extinction (hf : Focus X C H g B R Y F row) (hw : Wide R)
    {A project} (hr : Ready (R := R) X K H ε η g Y F A project) (ht : Allows K H η g)
    (hH : 1 ≤ H) (hg : 0 < g) (hε : ε ≤ 1/4)
    {T} (trim : Sonar.Trim K (0 : Sq (N R)) T) :
    ∀ a, h X a = 1 → ¬ Takes X H g Y row a 0 := by
  intro a ha ok
  let b := paired R (project T) (project T)
  have acc {u} (ok : Takes X H g Y row u 0) : ‖b - pairing X u u‖ < ε := by
    have e := decode hf hw hr ht ok trim
    exact hr.pair ok.1 ok.1 _ _ e e
  have a₁ : ‖b - 1‖ < ε := by simpa [pairing_self, ha] using acc ok
  have a₀ : ‖b‖ < ε := by simpa [pairing_self, h_zero] using acc (takes_zero hw X hH hg Y row)
  have := norm_sub_le b (b-1)
  rw [sub_sub_cancel, norm_one] at this
  linarith

lemma robust (hH : 1 ≤ H) (avoid : ∀ a, h X a = 1 → ¬ Takes X H g Y row a 0) :
    Robust X g Y row := by
  intro a ha P hP
  by_contra! cheap
  refine avoid a ha ⟨ha.le.trans hH, ?_⟩
  rw [zero_sub]
  exact Blurs.neg ⟨P, cheap.le, hP⟩

lemma uses (hf : Focus X C H t B R Y F row) (give : Sq (N R) → Table) :
    Uses (fun obs => give (observe obs (kernel Y row))) (window B R Y) := by
  let probe := fun p : Fin (N R) × Fin (N R) => fun z => kernel Y row z p.1 p.2
  have h := Set.finite_range probe
  refine ⟨h.toFinset, fun f hf' => ?_, fun _ _ e => congrArg give (Matrix.ext fun i j => ?_)⟩
  · obtain ⟨⟨i, j⟩, rfl⟩ := h.mem_toFinset.mp hf'
    exact ⟨_, _, hf.test i j⟩
  · exact e _ (h.mem_toFinset.mpr ⟨⟨i, j⟩, rfl⟩)

end Eye

open Eye Filter

public theorem everyProof : Every := by
  refine ⟨primes_eq, score.total, ?_⟩
  obtain ⟨K, hK, project, arithmetic⟩ := score.read
  choose trim _ htrim using fun n => trimming.exists_measurable (n := n) hK
  obtain ⟨F, row, C, hC, spectral⟩ := tapered.localize
  let read : Reader := fun B R Y obs =>
    project R Y (F R) (trim _ (observe obs (kernel Y (row B R Y))))
  refine ⟨read, ?_⟩
  intro I _ X H ε hH hε
  have e : 0 < min ε (1/4) := by positivity
  obtain ⟨η, hη, arith⟩ := arithmetic X hH e
  obtain ⟨g, hg, ht⟩ := tolerance hK H hη
  filter_upwards [eventually_ge_atTop 1, spectral X hH hg] with B hB spec
  obtain ⟨M, hM, mass⟩ := tapered.mass X hH hB
  obtain ⟨δ, dp, dg, noise, count⟩ := counting X hH hg hB hC hM
  refine ⟨δ, dp, ?_⟩
  filter_upwards [arith g hg, spec, mass, eventually_wide] with R ready focus mass hw
  intro Y hY
  have hf := focus Y hY
  obtain ⟨A, hr⟩ := ready Y _ hf.shape
  have avoid := extinction hf hw hr ht hH hg (min_le_right ..) (htrim _ 0)
  have decoded {a obs} (ha : h X a ≤ H) (hv : Valid B R Y δ (Choir.mix X a) obs) :=
    decode hf hw hr ht (takes_report hf hw hC dg noise ha hv) (htrim ..)
  constructor
  · exact uses hf (fun P => project R Y (F R) (trim _ P))
  · intro a obs ha hv
    exact (hr.table ha _ (decoded ha hv)).trans_le
      (pow_le_pow_left₀ e.le (min_le_left ..) _)
  · intro a a' obs obs' ha hv ha' hv'
    exact (hr.pair ha ha' _ _ (decoded ha hv) (decoded ha' hv')).trans_le (min_le_left ..)
  · exact count hw (mass Y) hf (robust hH avoid)
  · intro a ha hv
    have z := takes_report hf hw hC dg noise (ha.le.trans hH) hv
    rw [show observe 0 (kernel Y (row B R Y)) = 0 from rfl] at z
    exact avoid a ha z

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center
