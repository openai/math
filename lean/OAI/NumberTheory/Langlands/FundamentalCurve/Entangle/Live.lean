module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Read

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


structure Live (κ : Fin 2 → ℝ) (δ L : ℝ) (B : Bank) (w : Thread) : Prop extends Tight B w where
  params : Params κ δ
  good : Bank.Good κ δ L 0 B

/-- Saturation parameter on a lane. -/
def amp (w : Thread) (g : Lane) : ℝ :=
  Channel.G.same w (route g) (route g)

/-- Saturation score. -/
def ampSum (w : Thread) : ℝ := ∑ g, amp w g

lemma continuous_ampSum : Continuous ampSum := by
  unfold ampSum amp Channel.same
  exact continuous_finsetSum _ fun g _ =>
    (Form.cont ..).comp (State.g_cont.comp (continuous_apply 1))

namespace Live

variable {κ : Fin 2 → ℝ} {δ L : ℝ} {B : Bank} {w : Thread}
variable (h : Live κ δ L B w) {n : ℕ}
include h

lemma legal (n) : Legal (tests _) (w n) := h.good.legal (h.mem n)
lemma seed (n) : Seed κ δ L 0 (w n) := h.good.seed (h.mem n)

lemma w_part (g : Lane) (P : Finset (Fin n)) :
    (w n).w ((route g).part P) = P.card := by
  let f : Fin P.card ↪ Fin n :=
    (Fintype.equivFinOfCardEq (α:=P) (by simp : Fintype.card P = P.card)).symm.toEmbedding.trans
      (Function.Embedding.subtype _)
  have he : Finset.univ.map f = P :=
    Finset.eq_of_subset_of_card_le (fun _ hx => by
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact Subtype.property _) (by simp)
  have ht := h.lane P.card g

  rw [← h.proj (frame_posts f),project_def,State.w_pull _ _ (Route.total_mem _),
    Route.turn_posts_total,he] at ht
  exact ht

lemma w_avg (g : Lane) (n) :
    (w n).w ((route g).avg _) = (n:ℝ)⁻¹ := by
  rw [Route.avg,Fintype.card_fin,(h.legal n).w_smul (Route.total_mem _) (by positivity),
    h.lane,sq,mul_assoc]
  by_cases e : (n:ℝ) = 0
  · simp [e]
  · rw [inv_mul_cancel₀ e,mul_one]

lemma w_one_bd (n) : (w n).w 1 ≤ 16*n :=
  (h.legal n).w_one fun g => (h.lane n g).le

lemma w_spike (g : Lane) (i : Fin n) :
    (w n).w ((route g).atV (spike i)) = 1 := by
  simpa [Route.part] using h.w_part g {i}

lemma amp_le (g) : amp w g ≤ 1 :=
  ((h.legal 1).w_ge ((route g).atV_mem (spike 0))).trans (h.w_spike g 0).le

lemma apart_nil (g : Lane) (b : Route) : Channel.G.apart w (route g) b = 0 := by
  have : Channel.G.apart w (route g) b ^ 2 ≤ 0 * Channel.G.apart w b b := by
    apply le_of_tendsto_of_tendsto (((h.toTight.avg_limit _ _ _).pow 2))
      ((tendsto_natCast_atTop_atTop.inv_tendsto_atTop).mul (h.toTight.avg_limit _ _ _))
    filter_upwards with n
    exact (Form.sq_le (h.legal n).g_pos ((route g).avg _) (b.avg _)).trans
      (mul_le_mul_of_nonneg_right (((h.legal n).w_ge (Route.avg_mem _)).trans
        (h.w_avg g n).le) ((h.legal n).g_pos _))
  nlinarith

lemma g_lane (g : Lane) (b : Route) (x y : Fin n → ℝ) :
    (w n).g ((route g).atV x) (b.atV y) =
      Channel.G.same w (route g) b * (x ⬝ᵥ y)^2 :=
  h.toTight.eval_of_apart_zero _ _ _ (h.apart_nil g b) x y

lemma g_same (g : Lane) (x y : Fin n → ℝ) :
    (w n).g ((route g).atV x) ((route g).atV y) = amp w g * (x ⬝ᵥ y)^2 :=
  h.g_lane g _ x y

lemma g_part (g : Lane) (P Q : Finset (Fin n)) :
    (w n).g ((route g).part P) ((route g).part Q) = (P ∩ Q).card * amp w g := by
  have hK := h.toTight.kernel Channel.G (route g) (route g) (n:=n)
  rw [h.apart_nil] at hK
  simpa [amp,Channel.read] using hK.part P Q

lemma h_same (g : Lane) (x y : Fin n → ℝ) :
    (w n).h ((route g).atV x) ((route g).atV y) =
      κ g.1 * amp w g * (((x ⬝ᵥ y)^2 + (x ⬝ᵥ x)*(y ⬝ᵥ y))/2) := by
  rw [Route.atV,Route.atV,(h.seed n).toCorrect.h_probe,ite_eq_left rfl]
  change κ g.1 * (w n).g ((route g).both x y) ((route g).both x y) = _
  rw [show (route g).both x y =
    (1/4:ℝ) • ((route g).atV (x+y) - (route g).atV (x-y)) by
      rw [Route.atV_add,Route.atV_sub]
      module]
  rw [Form.smul1,Form.smul2,Form.sub1,Form.sub2,Form.sub2]
  simp only [h.g_same,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
    dotProduct_comm y x]
  ring

lemma apart_h (g : Lane) :
    Channel.H.apart w (route g) (route g) = κ g.1 * amp w g * (1/2) := by
  simp [Channel.apart, Channel.read, h.h_same]

end Live

structure TopThread (κ : Fin 2 → ℝ) (δ L : ℝ) (B : Bank) (w : Thread) : Prop
    extends Live κ δ L B w where
  maximal : ∀ w', Tight B w' → ampSum w' ≤ ampSum w

variable {κ : Fin 2 → ℝ} {δ L : ℝ} {B : Bank} {w : Thread}

lemma Live.exists_top (h : Live κ δ L B w) :
    ∃ w', TopThread κ δ L B w' := by
  obtain ⟨w',hw,m⟩ := (compact_tight h.good).exists_isMaxOn
    ⟨w,h.toTight⟩ continuous_ampSum.continuousOn
  exact ⟨w',⟨hw,h.params,h.good⟩,fun _ hi => m hi⟩

lemma TopThread.stable_limit (h : TopThread κ δ L B w)
    {I : Type*} {u : Ultrafilter I} {n : I → ℕ} {v : ∀ i, SS (Fin (n i))}
    (hn : Tendsto n ↑u atTop) (hm : ∀ i, v i ∈ B _)
    (hr : ∀ i, Refines (tests _) (w (n i)) (v i))
    (hs : ∀ g, Tendsto (fun i => (v i).w ((route g).avg _)) ↑u (𝓝 0))
    (g : Lane) :
    Tendsto (fun i => ((v i).h - (w (n i)).h) ((route g).avg _) ((route g).avg _)) ↑u
      (𝓝 0) := by
  have ht : Track κ δ L u (fun _ => B) v :=
    ⟨h.params,hn, fun _ he => Eventually.of_forall fun _ => h.good.mono he.le,
     Eventually.of_forall hm⟩
  obtain ⟨v',hv,hv'⟩ := ht.roundize hs
  obtain ⟨w',hw,hc⟩ := hv.compress_const
  have hw' : Live κ δ L B w' := ⟨hw,h.params,h.good⟩
  have t1 g : Tendsto (fun i => (v i).h ((route g).avg _) ((route g).avg _))
      ↑u (𝓝 (κ g.1 * amp w' g * (1/2))) := by
    rw [← hw'.apart_h]
    refine (hv.avg_limit _ _ _ hc).congr' ?_
    filter_upwards [hv'] with i hi
    exact (route g).central_avg.h (route g).central_avg hi
  have t0 g := (h.toTight.avg_limit Channel.H (route g) (route g)).comp hn
  simp_rw [h.apart_h] at t0
  have mono g : amp w g ≤ amp w' g := by
    have le := le_of_tendsto_of_tendsto (t0 g) (t1 g)
      (Eventually.of_forall fun i => (hr i).h_le (route g).avg_mem (route g).avg_mem)
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right le (by norm_num)) (h.params.pos _)
  have eq : amp w g = amp w' g := by
    refine (mono g).eq_of_not_lt fun hlt => (h.maximal _ hw).not_gt ?_
    exact Finset.sum_lt_sum (fun i _ => mono i) ⟨g,Finset.mem_univ _,hlt⟩
  have t := (t1 g).sub (t0 g)
  rw [eq, sub_self] at t
  exact t

lemma TopThread.stable (h : TopThread κ δ L B w) (g : Lane) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ m : ℕ, ∀ n ≥ m, ∀ t ∈ B n, Refines (tests _) (w n) t →
      (∀ j, t.w ((route j).avg _) ≤ η) →
        (t.h - (w n).h) ((route g).avg _) ((route g).avg _) < ε := by
  by_contra! hc
  choose n hn t ht hr hs hlt using fun i : ℕ =>
    hc (1/(i+1)) (by positivity) i
  let u := Ultrafilter.of (atTop (α:=ℕ))
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hh := h.stable_limit ((tendsto_atTop_mono hn tendsto_id).mono_left hu)
    ht hr (fun j => (squeeze_zero
      (fun i => (h.good.legal (ht i)).w_pos _) (fun i => hs i j)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hu) g
  exact he.not_ge (ge_of_tendsto hh (Eventually.of_forall hlt))

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
