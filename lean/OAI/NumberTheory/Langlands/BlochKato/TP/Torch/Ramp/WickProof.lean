module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.WickAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.WickStock
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.WickGap
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.WickSpan

/-!
# Wick proof
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MPoly ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

namespace Kiln

open scoped Topology

variable [Finite μ] [SceneAPI] (B : Kiln a L)
variable {F : GField} {v : InfinitePlace F} {s δ : ℝ}

omit [Finite μ] [SceneAPI] in
private theorem stud_pos (z : Place F) {d : ℝ} (hd : 0 < d) :
    0 < d • Pin.stud F z := by
  refine lt_of_le_not_ge (fun x => mul_nonneg hd.le (Pin.stud_nonneg _ _ x)) (fun h => ?_)
  have := Pin.width_mono h
  rw [map_smul,Pin.width_stud,map_zero] at this
  exact (mul_pos hd z.weight_pos).not_ge this

private theorem burn (P : Plank a) {q N : ℕ} {D : F} {d₀ t : Pin}
    (hq : (4:ℝ) ≤ q) (H : Stock v s δ (q:ℝ)⁻¹ N P.η D)
    (ht : Toll N t) (hd₀ : 0 ≤ d₀)
    (wd : Pin.width d₀ + P.η * Pin.width (fee N t) < B.w) :
    Burn B.w (tag B.c) B.clear B.anchor q N d₀ (markHot v s δ) P.η D := by
  have qp : (0:ℝ) < q := by linarith
  have hp := inv_pos.mpr qp
  have h4 : (q:ℝ)⁻¹ ≤ 1/4 := by rw [← one_div]; gcongr
  have y := mate_ne (N:=N) (H.large v)
  refine ⟨fun i => B.cut (P.branch (root i)) (q:ℝ)⁻¹,
    fun i => B.cut (P.flame (mate D i) (sky (δ/8))) (1/2), d₀ + P.η • fee N t,
    fun i => P.clear_branch .., fun i => P.clear_flame ..,
    le_add_of_nonneg_right (fun x => mul_nonneg P.thin.le (fee_nn ht x)),
    by rwa [map_add,map_smul], ?_,?_,?_,?_⟩
  · exact fun i => P.heat B (y i) H.sky_pos H.shield (mate_diff H.ne i)
      (H.oil i) (by linarith)
  · intro j S hj hS
    refine P.span_tag B j hj ht (le_add_of_nonneg_left hd₀) ?_
    have le : (#S:ℝ) + 1 ≤ q := by exact_mod_cast hS
    linarith [mul_le_mul_of_nonneg_right le hp.le,mul_inv_cancel₀ qp.ne']
  · intro i j _ z hz
    rw [mul_smul]
    exact P.cool B H.cover (mate_water P H.ne i j z) (y i) H.sky_pos (stud_pos _ hz)
      (by rw [div_eq_mul_inv 2]; linarith)
      (by rw [div_eq_mul_inv 2]; linarith)
  · exact ⟨1,zero_lt_one,fun _ _ hm _ hk i => P.gap_branch B i (by linarith) hp hk hm⟩

theorem wick [Nonempty μ] (ha : ∀ i, 0 < a i) (hr : ∀ i, Ruler (a i)) :
    Wick B.w (tag B.c) B.clear B.anchor where
  clean p _ := B.tag_clear p
  sup _ _ := B.tag_sup
  rank _ := B.tag_rank
  gap _ hp _ _ _ := B.tag_gap hp
  hot := by
    obtain ⟨i⟩ := ‹Nonempty μ›
    let η (n : ℕ) := a i / n
    have thin : Tendsto η atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine ⟨a i,ha i,?_⟩
    intro F v s δ hs hd _
    have late : ∀ᶠ q : ℕ in atTop, (q:ℝ)⁻¹ * (2*s+δ) < δ/4 :=
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const _).eventually
        (gt_mem_nhds (by linarith))
    filter_upwards [eventually_ge_atTop 4,late] with q hq l
    intro N d₀ hd₀ _ wd D jets
    obtain ⟨t,ht⟩ := toll_exists N
    have w : ∀ᶠ n in atTop, Pin.width d₀ + η n * Pin.width (fee N t) < B.w :=
      ((thin.mul_const _).const_add _).eventually (gt_mem_nhds (by simpa))
    filter_upwards [eventually_gt_atTop 0,w,stock (N:=N) hs.le hd l thin jets]
      with n hn w h using B.burn ⟨i,n,hn,ha,hr i⟩ (by exact_mod_cast hq) h ht hd₀ w

end Kiln

public theorem WickAPI.of_scene [SceneAPI] : WickAPI where
  wick ha hr _ hu _ _ _ _ _ _ _ anchor _ unit tells anc top inf site pin :=
    Kiln.wick ⟨_,hu,_,_,unit,_,anchor,_,tells,fun h => anc _ _ h,top,inf,site,pin⟩ ha hr

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
