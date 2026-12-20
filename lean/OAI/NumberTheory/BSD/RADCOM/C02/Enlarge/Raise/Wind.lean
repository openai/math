module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Echo
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Shear

/-!
# Pairing a separated stack against shear

Choose a large positive additional velocity for the first ray.
Then at all sufficiently large times, shear distance applies, provided
both rays (before velocity adjustment) are clipped to velocity bounds.
Taking time → ∞ gives an error bound proportional to the clipping
error (in velocity units). We do this uniformly across samples.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise

open OAI.NumberTheory.HeckeWeil G AR C02 Mark Web Lat Loose Filter
open scoped Classical Topology

variable {F : Frame} [Copies F] {τ : Type} {X : Mark.frame F τ}

section
variable {W : Web (Mark.frame F τ)} [Lat W] [Loose W]

lemma capped_cue {A : F} (m : Cue A) (t : ℝ) :
    Capped (m.run (base W) t) := by
  induction m with
  | anchor => exact capped_anchor _
  | act _ _ h => exact h.gact _
  | ten _ _ h k => exact h.gten k
  | @stack A I _ h =>
    exact capped_lstk (W := W) (A := A ⌢ₘ Layout.empty) I h
  | @mix A I g _ h =>
    exact capped_lmix (W := W) (A := A ⌢ₘ Layout.empty) I g h

lemma deltaQ_duo {t : ℝ} (ht : 0 < t) (u v a b : W X) (s : ℝ) :
    deltaQ t (shift u (t*s) ⊕ₘ v) 0 (a ⊕ₘ b) =
      (deltaQ t u 0 a + deltaQ t v 0 b + s * len a) / 2 := by
  have e : (0 : W (Slots.two ▤ X)) = 0 ⊕ₘ 0 := by
    rw [← lstk_zero]; unfold lpair; congr 1; funext i; cases i <;> rfl
  unfold deltaQ
  rw [e, dist_lpair, dist_lpair, dist_sq_shift, dist_sq_shift, len_zero]
  field_simp
  ring

end

variable {σ : Type*} {W : σ → Web (Mark.frame F τ)} [∀ i, Lat (W i)] [∀ i, Loose (W i)]

abbrev gust (p q : ∀ i, ℝ → W i X) (s : ℝ) :=
  fun i t => shift (p i t) (t*s) ⊕ₘ q i t

variable {p q : ∀ i, ℝ → W i X}
  (hp : Sound p) (hq : Sound q) (hg : ∀ s, Sound (gust p q s))

include hp hq hg

lemma gust_duo (i) (s : ℝ) (a b : W i X) :
    rayPair (gust p q s i) (a ⊕ₘ b) =
      (rayPair (p i) a + rayPair (q i) b + s * len a) / 2 := by
  exact tendsto_nhds_unique_of_eventuallyEq
    (deltaQ_tendsto ((hg s).ray i) ((hg s).zero i) _)
    ((((deltaQ_tendsto (hp.ray i) (hp.zero i) _).add
      (deltaQ_tendsto (hq.ray i) (hq.zero i) _)).add_const _).div_const _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht => deltaQ_duo ht ..)

variable [∀ i, AllTight (W i)]

lemma gust_shear (ε : ℝ) (hε : 0 < ε) :
    ∃ s, ∀ i (x y : W i X), Capped x → Capped y →
      |rayPair (gust p q s i) (sorted x y) - rayPair (gust p q s i) (lshear x y)| ≤
        ε * dist (lshear x y) (sorted x y) := by
  obtain ⟨P,hP,dP⟩ := hp.tails_all ε hε
  obtain ⟨Q,hQ,dQ⟩ := hq.tails_all ε hε
  let s := P + Q + 1
  refine ⟨s, fun i x y hx hy => ?_⟩
  obtain ⟨l,h,hx,hy⟩ := cap_pair hx hy
  refine le_of_tendsto (deltaQ_change ((hg s).ray i) ((hg s).zero i) _ _).abs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (h - l)] with t ht ht'
  let u := clip (p i t) (-(t*P)) (t*P)
  let v := clip (q i t) (-(t*Q)) (t*Q)
  let z := shift u (t*s) ⊕ₘ v
  have dz : dist (gust p q s i t) z ≤ t * ε := by
    rw [dist_comm]
    apply dist_lstk_le
    intro j; cases j
    · simpa [dist_shift] using dP i ht.le
    · exact dQ i ht.le
  have hu : anchor (-(t*P)) ≤ u :=
    (inCap_clip _ (neg_le_self (by positivity))).1
  have hv : v ≤ anchor (t*Q) :=
    (inCap_clip _ (neg_le_self (by positivity))).2
  have hu' := shift_mono (t*s) hu
  simp only [shift_anchor] at hu'
  have e : deltaQ t z (lshear x y) (sorted x y) = 0 := by
    unfold deltaQ z
    rw [shear_distance hx hy hu' hv (by dsimp [s]; linarith), sub_self, zero_div]
  have k := deltaQ_bound ht (gust p q s i t) z (lshear x y) (sorted x y)
  rw [e, sub_zero] at k
  apply k.trans
  rw [div_le_iff₀ ht, mul_comm _ t, ← mul_assoc t]
  exact mul_le_mul_of_nonneg_right dz dist_nonneg

lemma average [Nonempty σ] {Δ : (σ → ℝ) →ₗ[ℝ] ℝ} (hd : TestDiff Δ)
    {x y : ∀ i, W i X} (hx : ∀ i, Capped (x i)) (hy : ∀ i, Capped (y i))
    (hl : ∀ i j, len (x i ⊓ y i) = len (x j ⊓ y j))
    (hdist : ∀ i j,
      dist (lshear (x i) (y i)) (sorted (x i) (y i)) =
        dist (lshear (x j) (y j)) (sorted (x j) (y j)))
    {r : ℝ}
    (hr : ∀ s, Δ (fun i => rayPair (gust p q s i) (lshear (x i) (y i))) ≤ r) :
    Δ (fun i => rayPair (p i) (x i ⊓ y i)) +
      Δ (fun i => rayPair (q i) (x i ⊔ y i)) ≤ 2*r := by
  obtain ⟨a⟩ := ‹Nonempty σ›
  let C := dist (lshear (x a) (y a)) (sorted (x a) (y a))
  rw [← map_add, ← inv_mul_le_iff₀ zero_lt_two, ← smul_eq_mul, ← map_smul]
  refine hd.pass_le _ _ C (fun ε hε => ?_)
  obtain ⟨s,h⟩ := gust_shear hp hq hg ε hε
  refine ⟨(fun i => rayPair (gust p q s i) (lshear (x i) (y i))) -
    (fun _ => s * len (x a ⊓ y a) / 2), ?_, fun i => ?_⟩
  · rw [map_sub, hd.const, sub_zero]
    exact hr s
  · have e := h i (x i) (y i) (hx i) (hy i)
    rw [hdist i a, sorted, gust_duo hp hq hg, hl i a] at e
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    apply le_trans _ e
    exact le_of_eq (congrArg _ (by ring))

end OAI.NumberTheory.BSD.RADCOM.Enlarge.Raise
