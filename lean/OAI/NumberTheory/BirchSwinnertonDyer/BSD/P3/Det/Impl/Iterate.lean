module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Impl.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sections

/-! # Summation over scales -/

@[expose] public section
noncomputable section
universe u


namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Det.Impl

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol Probe Probe.RAb
open scoped ENNReal Topology

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

/-- Closed graph in Part form. -/
private lemma sep_T (f : X ⟶ Y) :
    (⨅ s, T f s s) = ⊥ := by
  apply bot_unique
  intro U y hy
  rw [Part.bot_apply]
  refine Y.gauge.eq_zero (fun r hr => ?_)
  let t := Real.log r
  have hb : h (⨅ s, T f s s) (B Y t) ≤ 0 := by
    refine ge_of_tendsto (ocost_tendsto f) ?_
    filter_upwards [eventually_ge_atTop 0] with u hu
    let s := t-1-u
    have hm : B Y (t-1) + B Y s ≤ B Y t :=
      B_add (by linarith) (by unfold s; linarith)
    refine (h_mono (iInf_le _ s) hm).trans ((h_add_r ..).trans ?_)
    rw [K, h_image, h_ocost _ (show u+s = t-1 by unfold s; ring)]
  have he := h_eq_zero.mp (nonpos_iff_eq_zero.mp hb) hy
  simpa [B,t,Real.exp_log hr] using he

/-- Complete a series of corrections on a single section. -/
private lemma complete_lift (f : X ⟶ Y) {U : P.C} (y : ℕ → Y.obj U)
    (r : ℕ → ℝ) (t : ℝ) (hr : Summable (fun n => Real.exp (r n)))
    (ht : ∑' n, Real.exp (r n) ≤ Real.exp t)
    (hy : ∀ n, B Y (r n) (y n))
    (hs : ∀ n, ∃ x, B X (r n) x ∧ f.hom x + y (n+1) = y n) :
    K f t (y 0) := by
  choose x hx he using hs
  let S (n : ℕ) := ∑ i ∈ Finset.range n, x i
  have e (n) : f.hom (S n) + y n = y 0 := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      simp only [S, Finset.sum_range_succ, f.hom.app_add, add_assoc, he]
      exact ih
  have ds (n) : B X (r n) (S (n+1) - S n) := by
    simpa [S, Finset.sum_range_succ] using hx n
  obtain ⟨z,hz⟩ := X.gauge.complete S _ (fun n => (Real.exp_pos _).le) hr ds
  have hz0 : B X t z := by
    refine X.gauge.rightCont.mem fun a ha => ?_
    simpa [S] using hz 0 a (by simpa using lt_of_le_of_lt ht ha)
  suffices hf : f.hom z = y 0 by
    rw [← hf]
    exact Part.mem_image _ hz0
  rw [← sub_eq_zero, ← Part.bot_apply, ← sep_T f, Part.iInf_apply]
  intro s
  obtain ⟨n,ha,hb⟩ := ((hr.tendsto_atTop_zero.eventually (gt_mem_nhds (Real.exp_pos s))).and
    ((tendsto_sum_nat_add (fun i => Real.exp (r i))).eventually
      (gt_mem_nhds (Real.exp_pos s)))).exists
  have hyn : B Y s (-y n) :=
    Y.gauge.neg_mem (Y.gauge.mono_mem (le_of_lt ha) (hy n))
  have hzn : K f s (f.hom (z - S n)) :=
    Part.mem_image _ (hz n _ (by simpa only [add_comm n] using hb))
  rw [← e n, sub_add_eq_sub_sub, ← f.hom.app_sub, sub_eq_add_neg]
  exact Part.mem_add hzn hyn

variable {f : X ⟶ Y} {g : Y ⟶ Z}

omit [P.Saturated] in
private lemma T_loc {U : P.C} {y : Y.obj U} {r s : ℝ}
    (hfg : f ≫ g = 0) (hy : g.hom y = 0) (ht : T f r s y) :
    Loc (fun {V} p => ∃ y' : Y.obj V, Cy g s y' ∧ ∃ x : X.obj V,
       B X r x ∧ f.hom x + y' = Y.obj.res p y) := by
  rw [T, Part.add_apply] at ht
  apply ht.bind
  rintro V p ⟨z,y',hz,hy',e⟩
  rw [K,Part.image_apply] at hz
  apply hz.mono
  rintro W q ⟨x,hx,e'⟩
  have ef : f.hom x + Y.obj.res q y' = Y.obj.res (q ≫ p) y := by
    simp [e', ← e]
  refine ⟨_,⟨(B Y s).res q hy', ?_⟩,x,hx,ef⟩
  rw [Part.preimage_apply, Part.bot_apply]
  have eg : g.hom (f.hom x) = 0 := by
    rw [← RAb.comp_apply, ← Ban.comp_hom, hfg]
    simp
  rw [← zero_add (g.hom _), ← eg, ← g.hom.app_add, ef, ← g.hom.natural, hy]
  simp [eg]

private lemma fill_iterate (hfg : f ≫ g = 0)
    (a b s : ℕ → ℝ) (t : ℝ)
    (hs0 : s 0 = 0) (hs : ∀ n, a n + s n - b n = s (n+1))
    (ha : ∀ n, 0 ≤ a n)
    (hr : Summable (fun n => Real.exp (a n + s n)))
    (ht : ∑' n, Real.exp (a n + s n) ≤ Real.exp t) :
    fill f g t ≤ ∑' n, alpha f g (a n) (b n) := by
  rw [fill_eq, ← hs0]
  apply h_le
  intro U y hy
  refine (cost_mono ?_).trans <| cost_seq (fun _ => Y.obj.toPre)
    (fun n {_} y => Cy g (s n) y)
    (fun n {V} y y' => ∃ x : X.obj V, B X (a n + s n) x ∧ f.hom x + y' = y)
    _ y (fun n _ _ p _ hg => (Cy g _).res p hg) ?_ ?_ hy
  · rintro V p ⟨z,e,hz,hz'⟩
    rw [← e]
    refine complete_lift f z (fun n => a n + s n) t hr ht (fun n => ?_) hz'
    exact B_mono (le_add_of_nonneg_left (ha n)) (hz n).1
  · rintro n V W p z z' ⟨x,hx,rfl⟩
    exact ⟨_,(B X _).res p hx,by simp⟩
  · intro n V z hz
    have hA : A g (s n) (s n - b n) z :=
      ⟨hz.1, Part.preimage_mono _ bot_le hz.2⟩
    refine LE.le.trans cost_loc <| le_trans ?_ ((cost_le_h _ hA).trans (h_A ..))
    apply cost_mono
    intro W p hp
    rw [hs] at hp
    simpa only [Pre.res_comp] using T_loc hfg ((Cy g _).res p hz).2 hp

private lemma step_sum (u : ℕ → ℝ) (t : ℝ) (h0 : u 0 + 1 ≤ t)
    (hs : ∀ n, u (n+1) + 1 ≤ u n) :
    Summable (fun n => Real.exp (u n)) ∧ ∑' n, Real.exp (u n) ≤ Real.exp t := by
  have h2 {a b : ℝ} (h : a+1 ≤ b) : Real.exp a ≤ Real.exp b / 2 := by
    have e := Real.exp_le_exp.mpr h
    rw [Real.exp_add] at e
    nlinarith [Real.exp_pos a, Real.add_one_le_exp 1]
  have he (n : ℕ) : Real.exp (u n) ≤ Real.exp t / 2 * (1/2)^n := by
    induction n with
    | zero => simpa using h2 h0
    | succ n ih =>
      rw [pow_succ]
      linarith [h2 (hs n)]
  have hS := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
    (Real.exp t / 2)
  have hE := hS.summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) he
  refine ⟨hE,(hasSum_le he hE.hasSum hS).trans ?_⟩
  exact le_of_eq (by ring)

theorem fill_exact (hfg : f ≫ g = 0) {k : ℕ} (hk : 2 ≤ k) :
    let b (n : ℕ) : ℝ := 2^(n+k)
    ∃ t ≤ 2^k, HasSum (fun n => Real.exp (b n/4 + 3*(b 0 - b n)/4)) (Real.exp t) ∧
      fill f g t ≤ ∑' n, alpha f g (b n/4) (b n) := by
  let b (n : ℕ) : ℝ := 2^(n+k)
  let s (n : ℕ) := 3*(b 0 - b n)/4
  have hb (n : ℕ) : 2^2 ≤ b n := pow_le_pow_right₀ (by norm_num) (by omega)
  have h0 : b 0 = 2^k := by simp [b]
  have hs (n : ℕ) : b (n+1) = b n * 2 := by
    unfold b; rw [add_right_comm n, pow_succ]
  have hr := step_sum (fun n => b n/4 + s n) (2^k)
      (by unfold s; linarith [hb 0]) (fun n => by unfold s; linarith [hb n, hs n])
  let t := Real.log (∑' n, Real.exp (b n/4 + s n))
  have ht : Real.exp t = ∑' n, Real.exp (b n/4 + s n) :=
    Real.exp_log ((Real.exp_pos (b 0/4 + s 0)).trans_le (hr.1.le_tsum 0 (by intros; positivity)))
  exact ⟨t, (Real.exp_le_exp.mp (ht.le.trans hr.2)), (by rw [ht]; exact hr.1.hasSum),
    fill_iterate hfg (fun n => b n/4) b s _ (by simp [s])
      (fun n => by unfold s; rw [hs]; ring) (fun n => by linarith [hb n]) hr.1 ht.ge⟩

theorem fill_le_alpha (hfg : f ≫ g = 0) {k : ℕ} (hk : 2 ≤ k) :
    fill f g (2^k) ≤ ∑' n : ℕ, alpha f g (2^(n+k)/4) (2^(n+k)) :=
  let ⟨_,ht,_,p⟩ := fill_exact hfg hk
  (fill_mono _ _ ht).trans p

theorem tendsto_fill_of_alpha (hfg : f ≫ g = 0) {k : ℕ}
    (hs : ∑' n : ℕ, alpha f g (2^(n+k)/4) (2^(n+k)) ≠ ⊤) :
    Tendsto (fill f g) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => (not_lt_bot ha).elim, fun a ha => ?_⟩
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop 2).and
    ((ENNReal.tendsto_sum_nat_add _ hs).eventually (gt_mem_nhds ha))).exists
  filter_upwards [eventually_ge_atTop (2^(n+k))] with b hb
  refine lt_of_le_of_lt ((fill_mono _ _ hb).trans (fill_le_alpha hfg (by omega))) ?_
  simpa only [add_assoc] using h

/-! ## Sum bound -/

lemma telescope4 (x y : ℕ → ℝ≥0∞) (M : ℝ≥0∞)
    (hs : ∀ n, x n + y (n+4) ≤ y n) (hy : ∀ n, y n ≤ M) :
    ∑' n, x n ≤ 20 * M := by
  open Finset in
  have h (n : ℕ) :
      ∑ i ∈ range n, x i + y n + y (n+1) + y (n+2) + y (n+3) ≤ 20 * M := by
    induction n with
    | zero =>
      rw [sum_range_zero, zero_add]
      calc
        _ ≤ M+M+M+M := add_le_add (add_le_add (add_le_add (hy _) (hy _)) (hy _)) (hy _)
        _ = 4*M := by ring
        _ ≤ _ := mul_le_mul_left (by norm_num) M
    | succ n ih =>
      rw [sum_range_succ]
      refine le_trans ?_ (le_trans
        (add_le_add (add_le_add (add_le_add (add_le_add le_rfl (hs n)) le_rfl) le_rfl) le_rfl) ih)
      exact le_of_eq (by ac_rfl)
  refine le_of_tendsto' (ENNReal.summable.hasSum.tendsto_sum_nat) fun n => le_trans ?_ (h n)
  exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))

omit [P.Saturated] in
theorem alpha_sum_le {i : Z ⟶ W}
    (hfg : f ≫ g = 0) (hgi : g ≫ i = 0) {k : ℕ} (hk : 6 ≤ k)
    {t : ℝ} (ht : t ≤ 2^k/5 - 5) :
    ∑' n : ℕ, alpha f g (2^(n+k)/5) (2^(n+k)) ≤ 20 * (fill f g t + fill g i t) := by
  let s (n : ℕ) : ℝ := 2^(n+k)/5 - 5
  have hk' : (2:ℝ)^6 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  have hb (n : ℕ) : (2:ℝ)^k ≤ 2^(n+k) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine telescope4 _ (fun n => fill f g (s n) + fill g i (s n)) _ (fun n => ?_) (fun n => ?_)
  · have h : 2^(n+k)+5 ≤ s (n+4) := by
      unfold s
      rw [add_right_comm n 4, pow_add _ (n+k)]
      linarith [hb n]
    rw [← add_assoc]
    exact (add_le_add (add_le_add le_rfl (fill_mono _ _ h)) (fill_mono _ _ h)).trans
      (alpha_le_fill_diff hfg hgi (by linarith [hb n]))
  · have h : t ≤ s n := by unfold s; linarith [hb n]
    exact add_le_add (fill_mono _ _ h) (fill_mono _ _ h)

end BSD.P3.Det.Impl

/-! ## From vanishing filling cost to exactness -/

namespace BSD.P3.Det.Impl

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol Probe Probe.RAb
open scoped ENNReal Topology

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

theorem fill_of_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g.hom] (a : ℝ) :
    fill f g a = 0 := by
  rw [fill_eq, h_eq_zero]
  rintro U y ⟨_,hy⟩
  rw [Part.preimage_apply, Part.bot_apply] at hy
  have ey : y = 0 := RAb.injective g.hom (by simp [hy])
  simp [ey]

theorem exact_of_tendsto_fill {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : f.hom ≫ g.hom = 0) (hs : Tendsto (fill f g) atTop (𝓝 0)) :
    (ShortComplex.mk f.hom g.hom hfg).Exact := by
  have hCy (s : ℝ) : Cy g s ≤ Part.image ⊤ f.hom := by
    rw [← h_eq_zero, ← nonpos_iff_eq_zero]
    refine ge_of_tendsto' hs fun t => ?_
    calc
      _ ≤ h (Cy g s) (K f (t+s)) := h_anti_right _ (Part.image_mono _ le_top)
      _ = _ := by rw [h_Cy, add_sub_cancel_right]
  rw [exact_iff_part]
  change Part.image ⊤ f.hom = Part.preimage ⊥ g.hom
  apply le_antisymm
  · rw [Part.image_le_iff]
    intro U x _
    rw [Part.preimage_apply, ← RAb.comp_apply, hfg]; simp
  · intro U y hy
    apply Part.of_loc
    refine (Y.gauge.loc y).mono ?_
    rintro V p ⟨t,ht,hb⟩
    refine hCy (Real.log t) ⟨?_,(Part.preimage ⊥ g.hom).res p hy⟩
    simpa [B, Ban.ball, Real.exp_log ht] using hb

theorem isIso_of_tendsto_fill {f : X ⟶ Y}
    (hf : Tendsto (fill f (0 : Y ⟶ Y)) atTop (𝓝 0))
    (hc : Tendsto (fill (0 : X ⟶ X) f) atTop (𝓝 0)) :
    IsIso f := by
  rw [← Ban.isIso_hom_iff, isIso_iff_mono_and_epi]
  exact ⟨(exact_of_tendsto_fill (by simp) hc).mono_g rfl,
    (exact_of_tendsto_fill (by simp) hf).epi_f rfl⟩

theorem interval_iso [P.Saturated] (f : X ⟶ Y) (k : ℕ)
    (hl : ∑' n : ℕ, lowerInterval f (2^(n+k)/4) (2^(n+k)) ≠ ∞)
    (hu : ∑' n : ℕ, upperInterval f (2^(n+k)/4) (2^(n+k)) ≠ ∞) :
    IsIso f :=
  isIso_of_tendsto_fill (tendsto_fill_of_alpha (by simp) hu) (tendsto_fill_of_alpha (by simp) hl)

end BSD.P3.Det.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
