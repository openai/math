module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC.SignWaveRegion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroLinearUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Limited region estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {b : Budget} {k : ℕ}

section
variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {A : Hy ℝ}

lemma jetCentered (x : Hy E) : JetAt b k 1 (fun y => y - x) x := by
  have h : JetAt b k 1 (fun y => y) (-x + x) := by
    simp only [neg_add_cancel]
    exact .id (.const _)
  simpa only [← sub_eq_neg_add] using h.comp_add_left (-x)

lemma jetPre {x : Hy E} (L : E →L[ℝ] F) {f : Hy (F → G)}
    (hf : JetAt b k A f (L x)) : JetAt b k A (fun y => f (L y)) x := by
  apply hf.comp_centered _ (.const _)
  simp only [← map_sub]
  exact (jetCentered _).map L

lemma jetSlice {t : Hy F} {x : Hy E} {f : Hy (F → E → G)}
    (hf : JetAt b k A (Function.uncurry f) (t,x)) : JetAt b k A (f t) x :=
  hf.comp_centered (f := fun y => (t,y)) (by
    simp only [Prod.mk_sub_mk, sub_self]
    exact (JetAt.const (.const _)).prodMk (jetCentered _)) (.const _)

variable {t : Hy ℝ}

lemma jetTx {x : Hy (V 3)} {f : Hy (Ground E)}
    (hf : JetAt b k A f.uncurry (tx t x)) :
    JetAt b k A (Function.uncurry f) (t,x) := by
  simpa only [ContinuousLinearEquiv.coe_coe, txCLE_apply, Ground.uncurry_tx] using!
    (jetPre (x := (t,x)) (txCLE 3).toContinuousLinearMap hf)

variable {x : Hy E} {f : Hy (ℝ → E → F)}

open Function

lemma jetDeriv {g : Hy (ℝ × E → F)} (hf : JetAt b (k+1) A g (t,x)) :
    JetAt b k A (fun y => deriv (fun s => g (s,y.2)) y.1) (t,x) := by
  refine (hf.fderiv.map (ContinuousLinearMap.apply ℝ F (1,0))).congr ?_
  filter_upwards [hf.cd] with i h
  filter_upwards [h.eventually (by simp)] with y hy
  have hd : HasDerivAt (fun t => (t,y.2)) (1,0) y.1 :=
    ((hasFDerivAt_id (𝕜 := ℝ) y.1).prodMk (hasFDerivAt_const ..)).hasDerivAt
  exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hd).deriv

lemma jetTime (hf : JetAt b k A (uncurry f) (t,x)) {j l : ℕ} (h : j+l ≤ k) :
    JetAt b l A (fun y => timeJet f y.1 j y.2) (t,x) := by
  induction j generalizing l with
  | zero => exact hf.of_le (.of_forall (by simpa using h))
  | succ j ih =>
    simp only [timeJet_succ]
    exact jetDeriv (ih (by omega))

end

namespace WC.Limited

variable {I : Type} [Fintype I]
variable {S T : Hy (Set ℝ)} {w : Hy (ℝ → WC 3 I)} {t : Hy ℝ} {r : ℝ}

lemma torTime (hw : Limited b S k w) (ht : Ev (t ∈ S)) {j : ℕ}
    (hp : Ev (TPer (timeJet w t j))) (hj : j ≤ k) (hr : r + j ≤ k) :
    timeJet w t j ≲g[b, torGauge (sob r)] 1 := by
  obtain ⟨C,hC,hb⟩ := GBound.tor_of_jet hp (fun x =>
    jetSlice (f := fun t => timeJet w t j)
      (jetTime (jetTx (hw.jet ht x)) (l := k-j) (by omega)))
  have h : r ≤ ↑(k-j) := by rw [Nat.cast_sub hj]; linarith
  exact ⟨C,hC.mono (fun g => TorBall.wmono g (sob_mono h)),hb⟩

lemma tor_noGap (hw : Limited b S k w) (ht : Ev (t ∈ S)) (hp : Ev (TPer (w t)))
    (hr : r ≤ k) : w t ≲g[b, torGauge (sob r)] 1 :=
  hw.torTime ht (j := 0) hp (by omega) (by simpa)

lemma cdTime (hw : Limited b S k w) {j l : ℕ} (h : j + l ≤ k) :
    Ev (∀ x t, t ∈ S → ContDiffAt ℝ l (fun s => timeJet w s j x) t) :=
  ev_forall.mpr fun x => ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    (jetTime (jetTx (hw.jet ht x)) h).cd.mono fun g =>
      ContDiffAt.comp (f := fun s => (s,x)) (g := fun y => timeJet w y.1 j y.2)
        t g (contDiffAt_id.prodMk contDiffAt_const)

lemma contTime (hw : Limited b S k w) {j : ℕ} (hj : j ≤ k) :
    Ev (∀ x, ContinuousOn (fun t => timeJet w t j x) S) :=
  (hw.cdTime (j := j) (l := 0) (by omega)).mono fun g x t ht =>
    (g x t ht).continuousAt.continuousWithinAt

lemma derivTime (hw : Limited b S k w) {j : ℕ} (hj : j < k) :
    Ev (∀ t ∈ S, ∀ x, HasDerivWithinAt (fun s => timeJet w s j x) (timeJet w t (j+1) x) S t) :=
  (hw.cdTime (l := 1) hj).mono fun g t ht x => by
    rw [timeJet_succ]
    exact ((g x t ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt

variable {m : ℕ}

lemma torTime_of_region (hw : Limited b S k w) (hm : Ev (Region T m w))
    (hs : Ev (S ⊆ T)) (ht : Ev (t ∈ S)) {j : ℕ}
    (hj : j ≤ k) (hr : r + j ≤ k) :
    timeJet w t j ≲g[b, torGauge (sob r)] 1 :=
  hw.torTime ht ((hm.and (hs.and ht)).mono fun p => p.1.per_jet (p.2.1 p.2.2) _) hj hr

lemma waveJetOn' (hw : Limited b S k w) (hm : Ev (Region T m w)) (hs : Ev (S ⊆ T))
    (hc : Ev (IsPreconnected S)) (l : ℕ) (hl : l + 51000 ≤ k) :
    WaveJetOn b l S (timeJet w) where
  conn := hc
  ok {t} ht := by
    have h (j : ℕ) (hj : j ≤ l+1) : timeJet w t j ≲g[b, torGauge (sob 50000)] 1 :=
      hw.torTime_of_region hm hs ht (by omega)
        (by exact_mod_cast show 50000 + j ≤ k by omega)
    exact ⟨⟨by decide, h 0 (by omega), hw.hyp ht⟩, h⟩
  cont j hj := hw.contTime (by omega)
  deriv j hj := hw.derivTime (by omega)

lemma pathC1' (hw : Limited b S k w) (hm : Ev (Region T m w)) (hs : Ev (S ⊆ T))
    (r : ℝ) (hr : r + 100 ≤ k) (hk : 100 ≤ k) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (PathC1 S r M w (Ground.dt w)) := by
  obtain ⟨C,bC,pC,hC⟩ := b.uniform_mono (fun t => t ∈ S) (fun t M => (w t).Hyp M)
    (.of_forall (fun _ _ _ h g => g.mono h)) (fun _ ht => hw.hyp ht)
  have aux (j : ℕ) (hj : j ≤ 1) :=
    b.uniform_mono (fun t => t ∈ S) (fun t M => TorBall (sob r) (timeJet w t j) M)
      (.of_forall (fun _ _ _ h g => g.mono h))
      (fun _ ht => by
        have h : (j:ℝ) ≤ 1 := by exact_mod_cast hj
        obtain ⟨A,hA,bA⟩ := hw.torTime_of_region hm hs ht (j := j) (r := r)
          (by omega) (by linarith)
        exact ⟨A,bA,hA⟩)
  obtain ⟨A,bA,pA,hA⟩ := aux 0 (by decide)
  obtain ⟨B,bB,pB,hB⟩ := aux 1 le_rfl
  refine ⟨A+B+C, (bA.add bB).add bC, ?_⟩
  filter_upwards [pA,pB,pC,hA,hB,hC,
    hw.contTime (j := 0) (by omega), hw.contTime (j := 1) (by omega),
    hw.derivTime (j := 0) (by omega)] with i pa pb pc hA hB hC p q d
  exact
    { hyp := fun t ht => (hC t ht).mono (by linarith only [pa,pb,pc])
      tor := fun t ht => (hA t ht).mono (by linarith only [pa,pb,pc])
      tor' := fun t ht => (hB t ht).mono (by linarith only [pa,pb,pc])
      cont := p
      cont' := q
      deriv := fun x t ht => d t ht x }

end WC.Limited

/-! ## Shell criterion for quantitative hyperbolicity -/

namespace WC
open scoped Ultra.Grow
variable {I : Type}

section
variable {n : ℕ}

lemma hyp_of_shell {w : WC n I} {M : ℝ}
    (hM : 1 ≤ M)
    (hs : ∀ x, (w.a x).IsSymm) (ht : ∀ x, w.a x 0 0 = -1)
    (h : ∀ z : PS n, rad z.2 = 1 → 1 ≤ M * w.Hsq z) :
    w.Hyp M := by
  refine ⟨hM,hs,ht,fun x ξ => ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ]
  change _ ≤ M * w.Hsq (x,ξ)
  have e : dilPhase (rad ξ) (x,dir ξ) = (x,ξ) :=
    Prod.ext rfl (smul_inv_smul₀ (rad_eq_zero.not.mpr hξ) _)
  rw [← e, Hsq_dil, ← rad_sq, mul_left_comm]
  exact le_mul_of_one_le_right (sq_nonneg _) (h (x,dir ξ) (rad_dir hξ))

lemma limited_hyp_of_shell {w : Hy (WC n I)}
    (hs : Ev (∀ x, (w.a x).IsSymm)) (ht : Ev (∀ x, w.a x 0 0 = -1))
    (h : ∀ z : Hy (PS n), Ev (rad z.2 = 1) →
      Ev (0 < w.Hsq z) ∧ 1 ≲[b] w.Hsq z) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (w.Hyp M) := by
  have hp : Ev (∀ z : PS n, rad z.2 = 1 → 0 < w.Hsq z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  obtain ⟨C,hC,pC,hb⟩ := b.uniform (fun z : PS n => rad z.2 = 1)
    (fun _ => 1) (fun z => w.Hsq z) fun z hz => (h z hz).2
  have hC' : C ≲[b] 1 := by ugrow [hC,pC]
  refine ⟨C+1,hC'.add .rfl, ?_⟩
  filter_upwards [pC, hb, hp, hs, ht] with i p hb hp hs ht
  apply hyp_of_shell (by linarith) hs ht
  intro z hz
  have g := hb z hz
  rw [abs_one, abs_of_pos (hp z hz)] at g
  rw [add_mul, one_mul]
  exact g.trans (le_add_of_nonneg_right (hp z hz).le)

end

section
open SmoothBranching.Extensions
variable {T S : Set ℝ}

/-- Jet estimate uniform in arbitrary (not necessarily limited) spatial x,
using periodicity. -/
lemma jet_limit_ground {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Ground E)} {f₀ : Ground E} {t₀ : ℝ}
    (ht₀ : T ∈ 𝓝 t₀)
    (hp : Ev (∀ t ∈ T, TPer (f t)))
    (hf : ∀ x, TendsCAt k uf (fun i => (@f i).uncurry) f₀.uncurry (tx t₀ x))
    {t : Hy ℝ} (ht : Near (𝓝 t₀) t) (x : Hy (V 3)) :
    JetAt b k 1 f.uncurry (tx t x) := by
  obtain ⟨i,hi⟩ := ev_exists.mp (.of_forall (exists_norm_add_grid_le x))
  have hm : Ev (x + grid i ∈ Metric.closedBall 0 1) :=
    hi.mono fun h => by rw [Metric.mem_closedBall, dist_zero_right]; exact h.trans (by norm_num)
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds
    (ultra.map (fun j => @x j + grid (@i j))) (le_principal_iff.mpr hm)
  have hx : Near (𝓝 y) (x + grid i) := hy
  have hz : Near (𝓝 (tx t₀ y)) (tx t (x + grid i)) :=
    (txCLE 3).continuous.continuousAt.tendsto.comp (ht.prodMk_nhds hx)
  have e (t : ℝ) (x u : V 3) : tx 0 u + tx t x = tx t (x + u) := by
    rw [add_comm (tx 0 u)]
    change txCLE 3 (t,x) + txCLE 3 (0,u) = _
    rw [← map_add, Prod.mk_add_mk, add_zero, txCLE_apply]
  have g := (jetAt_of_tendsCAt (b := b) (hf y) hz).congr_point
    (.of_forall (e t x (grid i)).symm)
  refine (g.comp_add_left _).congr ?_
  filter_upwards [hp, ht.eventually (eventually_eventually_nhds.mpr ht₀)]
    with j hp ht
  have ht' : ∀ᶠ z : V 4 in 𝓝 (tx t x), z 0 ∈ T :=
    (continuous_apply 0).continuousAt.tendsto (x := tx t x) (U := T)
      (show T ∈ 𝓝 (tx t x 0) by rw [tx_zero]; exact ht)
  filter_upwards [ht'] with z hz
  conv => rw [← tx_sp z]
  rw [e, Ground.uncurry_tx, Ground.uncurry_tx]
  exact (hp _ hz _ _).symm

lemma Hsq_deck {u : WC 3 I} (hp : TPer u) (i : Λ 3) (z : PS 3) :
    u.Hsq (deckPhase i z) = u.Hsq z := by
  simp only [Hsq, D_deck hp]
  simp only [deckPhase, c, a, hp _ _]

variable [Fintype I]
variable {w : Hy (ℝ → WC 3 I)} {w₀ : ℝ → WC 3 I}

lemma limited_limit (h₀ : Region T k w₀)
    (he : Ev (∀ t ∈ T, TPer (w t) ∧ ∀ x, ((w t).a x).IsSymm ∧ (w t).a x 0 0 = -1))
    (hw : ∀ t ∈ T, ∀ x : V 3,
      TendsCAt k uf (fun i => Ground.uncurry (@w i)) (Ground.uncurry w₀) (tx t x))
    (hS : IsCompact S) (hs : S ⊆ T) :
    Limited b S k w where
  jet {t} ht x := by
    obtain ⟨t₀,ht₀,hn⟩ := hS.ultrafilter_le_nhds (ultra.map @t) (le_principal_iff.mpr ht)
    exact jet_limit_ground (h₀.isOpen.mem_nhds (hs ht₀))
      (he.mono fun h t ht => (h t ht).1) (hw _ (hs ht₀)) hn _
  hyp {t} ht := by
    have h := (he.and ht).mono (fun ⟨g,h⟩ => g _ (hs h))
    refine limited_hyp_of_shell (h.mono fun g x => (g.2 x).1)
      (h.mono fun g x => (g.2 x).2) ?_
    intro z hz
    obtain ⟨t₀,ht₀,hn⟩ := hS.ultrafilter_le_nhds (ultra.map @t) (le_principal_iff.mpr ht)
    obtain ⟨i,y,hy,hz'⟩ := exists_near_deckPhase_unit hz
    have ht' : Near (𝓝 t₀) t := hn
    have hn : Near (𝓝 ((w₀ t₀).Hsq y)) ((w t).Hsq z) :=
      ((tendsCAt_Hsq (z := y) (tends_uncurry (hw _ (hs ht₀) y.1)).fst).tendsto.comp
        (tendsto_id.prodMk (ht'.prodMk_nhds hz'))).congr'
        (h.mono fun g => Hsq_deck g.1 i z)
    have hp := Real.sqrt_pos.mp (h₀.H_pos (hs ht₀)
      (z := y) (rad_eq_zero.not.mp (ne_zero_of_eq_one hy)))
    refine ⟨hn.eventually (lt_mem_nhds hp), ?_⟩
    have hm : Ev ((w₀ t₀).Hsq y / 2 < (w t).Hsq z) := hn.eventually (lt_mem_nhds (half_lt_self hp))
    ugrow [hm,hp]

lemma Region.toLimited (h : Region T k w₀) (hS : IsCompact S) (hs : S ⊆ T) (b : Budget) :
    Limited b S k w₀ :=
  limited_limit h
    (.of_forall (fun _ ht =>
      let p := (h.hyp ht).choose_spec
      ⟨h.per ht, fun x => ⟨p.symm x, p.time x⟩⟩))
    (fun _ ht x => (h.cd ht x).tendsCAt) hS hs

lemma Limited.ev_region (h : Limited b S k w) {R : Set ℝ} (hr : R ⊆ S)
    (ho : IsOpen R) (hc : IsPreconnected R)
    (hp : Ev (∀ t ∈ R, TPer (w t))) :
    Ev (Region R k w) := by
  have d : Ev (∀ t ∈ R, ∀ x, ContDiffAt ℝ k (Ground.uncurry w) (tx t x)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht => ev_forall.mpr fun x =>
      (h.jet (ht.mono fun p => hr p) x).cd
  have g : Ev (∀ t ∈ R, ∃ M, (w t).Hyp M) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      (h.hyp (ht.mono fun p => hr p)).choose_spec.2.mono fun p => ⟨_,p⟩
  filter_upwards [hp,d,g] with i hp d g
  exact ⟨ho,hc,fun ht => d _ ht,fun ht => hp _ ht,fun ht => g _ ht⟩

end

end WC

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
