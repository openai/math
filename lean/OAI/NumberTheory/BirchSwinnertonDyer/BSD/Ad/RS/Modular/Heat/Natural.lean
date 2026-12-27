module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Heat.Sweep

/-! # Naturality and bounds

Laws passing from the sweep construction to any successful iteration
(`Cool`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular.Heat
open scoped UpperHalfPlane MatrixGroups

variable {r : ℝ} {L : ℝ≥0}
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  {f g : ℍ → X}
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
  {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
  {L' : ℝ≥0}

lemma disk_pre (hr : Tiny r) (hf : Continuous f) (a : SL(2,ℝ)) (z) :
    disk r (f ∘ (a • ·)) z = disk r f (a • z) := by
  let p := hr.patch (a • z)
  let u := p.symm ∘ (a • ·) ∘ pane r z
  have hu : HolOn u W.disk := fun _ hw ↦
    (p.symm.holAt (by simp [p])).comp ((holAt_SL a _).comp (hr.hol z _ hw))
  have hn w (hw : w ∈ W.disk) : ‖u w‖ = ‖w‖ := by
    simp only [u,p,Function.comp_apply]
    rw [hr.inv_norm,(isometry_SL a).dist_eq, ← hr.inv_norm,
      ← Tiny.patch_fun hr, Patch.left_inv _ (hr.patch_mem z hw)]
  rw [disk,disk, ← center_reparam (boundary_cont hr hf (a • z)) hu hn]
  congr 1
  funext w
  exact congrArg f (p.right_inv (by simp [p])).symm

lemma sweep_pre (hr : Tiny r) (hf : LipschitzWith L f) (a : SL(2,ℝ)) (z) :
    sweep r (f ∘ (a • ·)) z = sweep r f (a • z) := by
  refine tendsto_nhds_unique (tendsto_sweep hr (hf.comp (isometry_SL a).lipschitzWith) z)
    ((tendsto_sweep hr hf (a • z)).congr (fun n ↦ ?_))
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have he : run r (f ∘ (a • ·)) n = _ := (show run r f n ∘ (a • ·) = _ from funext ih).symm
    rw [run_succ,run_succ, he,update,update,disk_pre hr (run_lip hr hf n).continuous]
    rfl

lemma sweep_period {K : Subgroup group} (hr : Tiny r) (hf : LipschitzWith L f)
    (hp : IsPeriod K f) : IsPeriod K (sweep r f) := by
  intro γ hγ z
  let a : SL(2,ℝ) := γ.val
  change sweep r f (a • z) = _
  rw [← sweep_pre hr hf, show f ∘ (a • ·) = f from funext (hp γ hγ)]

lemma sweep_post₂ {p : X → Y → Z} (hp : W.Preserves₂ p)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ x x' y y',
      p (mix t x x') (mix t y y') = mix t (p x y) (p x' y'))
    {g : ℍ → Y} {K : ℝ≥0}
    (hf : LipschitzWith L f) (hg : LipschitzWith L' g)
    (hk : LipschitzWith K (fun z ↦ p (f z) (g z)))
    (hr : Tiny r) (z) :
    sweep r (fun z ↦ p (f z) (g z)) z = p (sweep r f z) (sweep r g z) := by
  refine tendsto_nhds_unique (tendsto_sweep hr hk z) ?_
  refine (hp.continuous.continuousAt.tendsto.comp
    ((tendsto_sweep hr hf z).prodMk_nhds (tendsto_sweep hr hg z))).congr ?_
  intro n
  change p (run r f n z) (run r g n z) = _
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [run_succ,run_succ,run_succ,update,update,update,hm _ hr.delta_mem]
    congr 1
    rw [disk,disk,disk, hp.map_center (boundary_cont hr (run_lip hr hf _).continuous z)
      (boundary_cont hr (run_lip hr hg _).continuous z)]
    exact congrArg W.center (funext fun w ↦ ih _)

lemma sweep_post {p : X → Y} (hp : W.Preserves p) (hd : Isometry p)
    (hf : LipschitzWith L f) (hr : Tiny r) (z) :
    sweep r (p ∘ f) z = p (sweep r f z) := by
  refine sweep_post₂ hp.dup ?_ hf hf ((hd.lipschitzWith_iff L).mpr hf) hr z
  intro t ht x x' y y'
  exact IsMix.eq_mix (by simpa [IsMix, hd.dist_eq] using isMix_mix ht x x') ht

lemma step_eq {z} {x : X}
    (ht : Tendsto (fun r ↦ sweep r f z) (𝓝[>] 0) (𝓝 x)) : step f z = x :=
  ht.limUnder_eq

lemma cool_paths (hl : LipschitzWith L f) (p : ℕ → ℍ → X) (hp : f = p 0)
    (h : ∀ T z, Tendsto (fun r ↦ sweep r (p T) z) (𝓝[>] 0) (𝓝 (p (T+1) z))) :
    Cool f ∧ ∀ T, prox T f = p T := by
  have he (T) : prox T f = p T := by
    induction T with
    | zero => exact hp
    | succ T ih => rw [prox_succ,ih]; exact funext fun z ↦ step_eq (h T z)
  exact ⟨⟨⟨_,hl⟩,fun T z ↦ by simpa only [he] using h T z⟩,he⟩

namespace Proof

lemma prox_lip (hf : Cool f) (hl : LipschitzWith L f) (T : ℕ) :
    LipschitzWith (2^T * L) (prox T f) := by
  induction T with
  | zero => simpa
  | succ T ih =>
    rw [pow_succ',mul_assoc]
    exact lip_limit (tiny_often.mono (fun _ hr ↦ sweep_lip hr ih)) (hf.converges T)

lemma prox_move (hf : Cool f) (hl : LipschitzWith L f) (T : ℕ) (z : ℍ) :
    dist (prox T f z) (f z) ≤ 2 * 2^T * L := by
  induction T with
  | zero => rw [prox_zero,dist_self]; positivity
  | succ T ih =>
    apply le_of_tendsto ((hf.converges T z).dist tendsto_const_nhds)
    filter_upwards [tiny_often] with r hr
    have he := sweep_move hr (prox_lip hf hl T) z
    apply (dist_triangle _ (prox T f z) _).trans
    push_cast at he
    rw [pow_succ]
    linarith

lemma prox_dist_le (hf : Cool f) (hg : Cool g) {D : ℝ} (h : ∀ z, dist (f z) (g z) ≤ D)
    (T : ℕ) (z : ℍ) :
    dist (prox T f z) (prox T g z) ≤ D := by
  obtain ⟨_,hl⟩ := hf.lipschitz
  obtain ⟨_,hm⟩ := hg.lipschitz
  induction T generalizing z with
  | zero => exact h z
  | succ T ih =>
    exact le_of_tendsto ((hf.converges T z).dist (hg.converges T z)) (tiny_often.mono fun _ hr ↦
      sweep_dist hr (prox_lip hf hl T) (prox_lip hg hm T) ih z)

lemma prox_mem (hf : Cool f) {s : Set X} (hs : W.Stable s) (h : ∀ z, f z ∈ s)
    (T : ℕ) (z : ℍ) : prox T f z ∈ s := by
  obtain ⟨_,hl⟩ := hf.lipschitz
  induction T generalizing z with
  | zero => exact h z
  | succ T ih =>
    exact hs.closed.mem_of_tendsto (hf.converges T z)
      (tiny_often.mono fun _ hr ↦ sweep_mem hr (prox_lip hf hl T) hs ih z)

lemma prox_pre_smul (hf : Cool f) (g : SL(2,ℝ)) :
    Cool (f ∘ (g • ·)) ∧
      ∀ T, prox T (f ∘ (g • ·)) = prox T f ∘ (g • ·) := by
  obtain ⟨_,hl⟩ := hf.lipschitz
  exact cool_paths (hl.comp (isometry_SL g).lipschitzWith) _ rfl (fun T z ↦
    (hf.converges T (g • z)).congr' (tiny_often.mono
      fun _ hr ↦ (sweep_pre hr (prox_lip hf hl T) g z).symm))

lemma comp_aux (hf : Cool f) {p : X → Y} (hp : W.Preserves p) (hd : Isometry p) :
    Cool (p ∘ f) ∧ ∀ T, prox T (p ∘ f) = p ∘ prox T f := by
  obtain ⟨_,hl⟩ := hf.lipschitz
  exact cool_paths ((hd.lipschitzWith_iff _).mpr hl) _ rfl (fun T z ↦
    (hd.continuous.continuousAt.tendsto.comp (hf.converges T z)).congr'
      (tiny_often.mono fun _ hr ↦ (sweep_post hp hd (prox_lip hf hl T) hr z).symm))

lemma prox_comp (hf : Cool f) {p : X → Y} (hp : W.Preserves p) (hd : Isometry p)
    (T : ℕ) :
    prox T (p ∘ f) = p ∘ prox T f := (comp_aux hf hp hd).2 T

lemma comp_iff {p : X → Y} (hp : W.Preserves p) (hd : Isometry p) :
    Cool (p ∘ f) ↔ Cool f := by
  refine ⟨fun h ↦ ?_,fun hf ↦ (comp_aux hf hp hd).1⟩
  obtain ⟨L,hl⟩ := h.lipschitz
  have ht T (ih : prox T (p ∘ f) = p ∘ prox T f) z :
      Tendsto (fun r ↦ p (sweep r (prox T f) z)) (𝓝[>] 0) (𝓝 (prox (T+1) (p ∘ f) z)) := by
    have hl' := prox_lip h hl T
    rw [ih, hd.lipschitzWith_iff] at hl'
    exact (h.converges T z).congr' (tiny_often.mono fun r hr ↦ by
      rw [ih,sweep_post hp hd hl' hr])
  have he T : prox T (p ∘ f) = p ∘ prox T f := by
    induction T with
    | zero => rfl
    | succ T ih =>
      funext z
      obtain ⟨x,hx⟩ := hd.isClosedEmbedding.isClosed_range.mem_of_tendsto (ht T ih z)
        (.of_forall fun _ ↦ mem_range_self _)
      have hx' : Tendsto (fun r ↦ sweep r (prox T f) z) (𝓝[>] 0) (𝓝 x) := by
        rw [hd.isEmbedding.isInducing.tendsto_nhds_iff,hx]
        exact ht T ih z
      rw [← hx,Function.comp_apply,prox_succ, step_eq hx']
  refine ⟨⟨L,(hd.lipschitzWith_iff _).mp hl⟩,fun T z ↦ ?_⟩
  rw [hd.isEmbedding.isInducing.tendsto_nhds_iff]
  have h' := ht T (he T) z
  rw [he] at h'
  exact h'

lemma prox_tensor (hf : Cool f) {g : ℍ → Y} (hg : Cool g)
    {p : X → Y → Z} (hp : W.Preserves₂ p)
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2) :
    Cool (fun z ↦ p (f z) (g z)) ∧
      ∀ T, prox T (fun z ↦ p (f z) (g z)) = (fun z ↦ p (prox T f z) (prox T g z)) := by
  have hl {f : ℍ → X} {g : ℍ → Y} {L M : ℝ≥0}
      (hf : LipschitzWith L f) (hg : LipschitzWith M g) :
      LipschitzWith (L+M) (fun z ↦ p (f z) (g z)) := by
    refine LipschitzWith.of_dist_le_mul fun z w ↦
      (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [hd, NNReal.coe_add, add_mul]
    apply (add_le_add (pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul ..) _)
      (pow_le_pow_left₀ dist_nonneg (hg.dist_le_mul ..) _)).trans
    rw [add_sq]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hm t (ht : t ∈ Icc (0:ℝ) 1) x x' y y' :
      p (mix t x x') (mix t y y') = mix t (p x y) (p x' y') := by
    apply IsMix.eq_mix _ ht
    have := ht.1; have := sub_nonneg.mpr ht.2
    constructor <;> apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    · rw [hd, mul_pow,hd,dist_mix_left ht,dist_mix_left ht]; exact le_of_eq (by ring)
    · rw [hd, mul_pow,hd,dist_mix_right ht,dist_mix_right ht]; exact le_of_eq (by ring)
  obtain ⟨_,hx⟩ := hf.lipschitz
  obtain ⟨_,hy⟩ := hg.lipschitz
  refine cool_paths (hl hx hy) _ rfl fun T z ↦ ?_
  refine (hp.continuous.continuousAt.tendsto.comp
    ((hf.converges T z).prodMk_nhds (hg.converges T z))).congr' (tiny_often.mono fun _ hr ↦ ?_)
  have hx' := prox_lip hf hx T
  have hy' := prox_lip hg hy T
  exact (sweep_post₂ hp hm hx' hy' (hl hx' hy') hr z).symm

end Proof
end Modular.Heat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
