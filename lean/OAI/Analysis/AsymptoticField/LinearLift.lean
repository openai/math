module

public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
import OAI.Analysis.AsymptoticField.ValuationHistory.MCad.Control
import OAI.Analysis.AsymptoticField.KSet

/-!
# Primitive-bounded readouts lift to linear operators

For a nearly-internal linear map on histories, controlled by the
sup norm of the primitive, obtain a representative consisting of
actual continuous linear maps (`ILinear`). Source and target value
spaces finite dimensional.

Scalar case: maximize the functional minus integral of squares
(with large coefficient). Primitive bound ensures we can truncate
at unit height; thus existence by internal maximum attainment on
a big enough KSet. So in fact there's a density which is a
model history itself!

Also a simple parametric lift for use even without histories:
on a finite-dimensional source, an NI family of linear maps has a
representative continuous jointly and linear fiberwise.
-/

open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField.ValuationHistory
open Set Hyperfinite.Hyper
open scoped FastCol

variable [Scale]

namespace MCad

/-! ## Scalar -/

local notation "S" => MCad 𝓡

private lemma majorant {a b : 𝓡} (hab : a ≤ b) {f g : S}
    (h : ∀ t, |f t| ≤ g t) : |ii a b f| ≤ ii a b g := by
  rcases hab.eq_or_lt with rfl | lt
  · simp
  obtain ⟨x, hx⟩ := exists_projectsTo a
  obtain ⟨y, hy⟩ := exists_projectsTo b
  rw [← hx.col, ← hy.col, ← cmag_real]
  exact cmag_ii_le hx.moderate hy.moderate (hx.lt hy lt).le f g
    (fun t _ => (cmag_real _).trans_le (h t))

private lemma height (f : S) :
    ∃ w : S, ‖w‖ ≤ 1 ∧ ∀ t, |(f - w) t| ≤ (overlay f f - overlay w w) t := by
  let g (x : 𝓡) := max (-1) (min x 1)
  have hg : NearlyInternal g := (NearlyInternalOn.const _).max (NearlyInternalOn.id.min (NearlyInternalOn.const _))
  refine ⟨post g f, norm_le fun t => ?_, fun t => ?_⟩
  · rw [post_apply hg]
    apply le_trans _ (norm_one (α := 𝓡)).le
    apply norm_le_of_abs_le
    exact abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_right ..)⟩
  · rw [sub_apply, sub_apply, overlay_apply, overlay_apply, post_apply hg]
    simp only [smul_eq_mul, g]
    rcases lt_or_ge (f t) (-1) with h | h
    · rw [max_eq_left (min_le_of_left_le h.le), abs_of_neg (sub_neg.mpr h)]
      nlinarith
    rw [max_eq_right (le_min h (by norm_num))]
    rcases lt_or_ge 1 (f t) with p | p
    · rw [min_eq_right p.le, abs_of_pos (sub_pos.mpr p)]
      nlinarith
    · rw [min_eq_left p, sub_self, abs_zero, sub_self]

/-- Global quadratic energy maximum. -/
private lemma energy {a b : 𝓡} (hab : a ≤ b) (L : S →ₗ[𝓡] 𝓡) (n : NearlyInternal L)
    {M : ℝ} (h : ∀ (f : S) C, (∀ s ∈ Icc a b, ‖ii a s f‖ ≤ C) → ‖L f‖ ≤ M * C) :
    ∃ c : 𝓡, ∃ v : S, ∀ f : S,
      L f - c * ii a b (overlay f f) ≤ L v - c * ii a b (overlay v v) := by
  let c := cpowN (Real.log (max M 0 + 1))
  have hc : M < ‖c‖ :=
    (lt_add_of_le_of_pos (le_max_left ..) zero_lt_one).trans_eq
      (norm_cpowN_log (by positivity)).symm
  let F (f : S) := L f - c * ii a b (overlay f f)
  have ns : NearlyInternal (fun f : S => overlay f f) := by unfold overlay; fun_prop
  have nF : NearlyInternal F := n.sub ((NearlyInternalOn.const _).mul ((iLinear_ii a b).ni.after ns))
  obtain ⟨K, hK, sub, -⟩ := exists_kSet_between_balls (0 : S) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨v, _, m⟩ := hK.exists_isMaxOn ⟨0, sub (Metric.mem_closedBall_self zero_le_one)⟩
    (nF.mono (subset_univ _))
  refine ⟨c, v, fun f => ?_⟩
  -- Any history can be shortened to the unit ball without losing score.
  obtain ⟨w, hw, hg⟩ := height f
  refine le_trans ?_ (m (sub (show w ∈ _ by simpa using hw)))
  let g := overlay f f - overlay w w
  have hp := (abs_nonneg _).trans (majorant hab hg)
  have cost : ‖L (f - w)‖ ≤ M * ‖ii a b g‖ := by
    refine h _ _ fun s hs => norm_le_of_abs_le ((majorant hs.1 hg).trans ?_)
    rw [← sub_nonneg, ii_sub]
    exact (abs_nonneg _).trans (majorant hs.2 hg)
  unfold F
  rw [← sub_nonpos, sub_sub_sub_comm, ← mul_sub, ← map_sub, ← map_sub, sub_nonpos]
  change L (f - w) ≤ c * ii a b g
  by_cases hz : ii a b g = 0
  · rw [hz, norm_zero, mul_zero, norm_le_zero_iff] at cost
    rw [cost, hz, mul_zero]
  by_contra! bad
  have low := norm_mono (mul_nonneg (cpowN_pos _).le hp) bad.le
  rw [norm_mul] at low
  exact (mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr hz)).not_ge (low.trans cost)

private lemma iLinear_overlay (v : S) : ILinear (overlay v : S → S) := by
  obtain ⟨w, hw⟩ := exists_represents v
  let T i : Cad ℝ →ₗ[ℝ] Cad ℝ :=
    { toFun := fun f => .mk (fun t => w i t * f t)
        (((w i).isCad.prod f.isCad).map continuous_mul)
      map_add' := fun _ _ => Cad.ext fun _ => mul_add ..
      map_smul' := fun _ _ => Cad.ext fun _ => mul_left_comm .. }
  refine ⟨fun i => (T i).mkContinuous ‖w i‖ (fun f => Cad.norm_le fun t =>
    (norm_mul_le ..).trans (mul_le_mul ((w i).norm_apply_le _) (f.norm_apply_le _)
      (norm_nonneg _) (norm_nonneg _))),
    fun _ _ _ hf => MCad.represents_iff.mpr fun t => ?_⟩
  rw [overlay_apply, smul_eq_mul]
  exact (Rep.atMk hw t).mul (Rep.atMk hf t)

private lemma scalar {a b : 𝓡} (hab : a ≤ b) (L : S →ₗ[𝓡] 𝓡) (n : NearlyInternal L)
    {M : ℝ} (h : ∀ (f : S) C, (∀ s ∈ Icc a b, ‖ii a s f‖ ≤ C) → ‖L f‖ ≤ M * C) :
    ILinear L := by
  obtain ⟨c, v, m⟩ := energy hab L n h
  -- Vary the maximizer in both directions.
  have formula : (L : S → 𝓡) = fun f => 2 * c * ii a b (overlay v f) := by
    funext f
    rw [← sub_eq_zero, ← sq_eq_zero_iff]
    apply le_antisymm _ (sq_nonneg _)
    suffices discrim (-(c * ii a b (overlay f f))) (L f - 2 * c * ii a b (overlay v f)) 0 ≤ 0 by
      simpa [discrim, sq] using this
    apply discrim_le_zero_of_nonpos
    intro r
    have p := m (v + r • f)
    have : overlay (v + r • f) (v + r • f) =
        overlay v v + (2 * r) • overlay v f + (r * r) • overlay f f := by
      apply ext
      intro t
      simp only [overlay_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [this] at p
    simp only [map_add, map_smul, smul_eq_mul] at p
    linear_combination p
  rw [formula]
  exact ((iLinear_ii a b).comp (iLinear_overlay v)).smul _

end MCad

/-! ## Reduction to rank one -/

variable {X Y : Type} {E F : ℕ → Type}
  [Model X E] [Model Y F]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedSpace ℝ (F i)]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F]

namespace MCad

variable {a b : 𝓡} {M : ℝ}

private lemma iLinear_post {g : X → Y} (n : ILinear g) :
    ILinear (post g) := by
  obtain ⟨T, h⟩ := n
  let U i : Cad (E i) →ₗ[ℝ] Cad (F i) :=
    { toFun := Cad.map _ (T i).continuous
      map_add' := fun _ _ => Cad.ext fun _ => (T i).map_add ..
      map_smul' := fun _ _ => Cad.ext fun _ => (T i).map_smul .. }
  exact ⟨fun i => (U i).mkContinuous ‖T i‖ fun f =>
    Cad.norm_le fun t => (T i).le_opNorm_of_le (f.norm_apply_le t),
    fun _ _ _ hf => represents_post h (fun i => (T i).continuous) hf (fun _ => trivial)⟩

variable [FiniteDimensional 𝓡 X] [∀ i, CompleteSpace (E i)]

private lemma functional (hab : a ≤ b) (L : MCad X →ₗ[𝓡] 𝓡) (n : NearlyInternal L)
    (h : ∀ f C, (∀ s ∈ Icc a b, ‖ii a s f‖ ≤ C) → ‖L f‖ ≤ M * C) :
    ILinear L := by
  let P (A : X →L[𝓡] X) := ILinear (fun f => L (post A f))
  suffices P (.id ..) by
    have e (f : MCad X) : post (fun x => x) f = f :=
      ext fun t => post_apply .id f t
    simpa only [P, ContinuousLinearMap.coe_id', e, Function.id_def] using this
  refine resolve_id P ?_ ?_
  · intro x hx l _
    let R := (ContinuousLinearMap.id 𝓡 𝓡).smulRight x
    have nr := ILinear.clm R
    let D := postCLM R nr.ni
    have hr : ILinear (fun f => L (D f)) := by
      refine scalar hab (L.comp D.toLinearMap) (n.after (ni_postCLM ..)) (M := M)
        (fun f C hp => h (D f) C fun s hs => ?_)
      rw [ii_map (f := f) nr (fun t _ => postCLM_apply ..)]
      exact (norm_smul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans (hp _ hs))
    have e (f : MCad X) : post (l.smulRight x) f = D (post l f) := by
      apply ext
      intro t
      rw [post_apply (ILinear.clm _).ni, postCLM_apply, post_apply (ILinear.clm _).ni]
      rfl
    simp only [P, e]
    exact hr.comp (iLinear_post (ILinear.clm l))
  · intro A B ha hb
    have e (f : MCad X) : post (A + B : X →L[𝓡] X) f = post A f + post B f := by
      apply ext
      intro t
      rw [post_apply (ILinear.clm _).ni, add_apply, post_apply (ILinear.clm _).ni,
        post_apply (ILinear.clm _).ni]
      rfl
    simp only [P, e, map_add]
    exact ILinear.add ha hb

/-- Nearly-internal linear readout from histories, with primitive control,
has continuous linear representatives (finite-dimensional value spaces). -/
public theorem primitive_lift [FiniteDimensional 𝓡 Y]
    (hab : a ≤ b) (L : MCad X →ₗ[𝓡] Y) (n : NearlyInternal L)
    (h : ∀ f C, (∀ s ∈ Icc a b, ‖ii a s f‖ ≤ C) → ‖L f‖ ≤ M * C) :
    ILinear L := by
  refine resolve_id (fun A => ILinear (fun f => A (L f))) ?_
    (fun _ _ ha hb => ILinear.add ha hb)
  intro y _ l hl
  refine (functional hab (l.toLinearMap.comp L) (n.clm l) (M := M) ?_).smul_const y
  intro f C hp
  exact (l.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans (h _ _ hp))

end MCad

/-! ## Parametric lift -/

variable {U : Type} {D : ℕ → Type} [Model U D]
  [∀ i, NormedAddCommGroup (D i)] [∀ i, NormedSpace ℝ (D i)]
  [NormedAddCommGroup U] [NormedSpace 𝓡 U] [ModelNorm U D]
  [FiniteDimensional 𝓡 X]

/-- Lift families on a finite-dimensional space preserving linearity. -/
public theorem _root_.OAI.Analysis.AsymptoticField.NearlyInternalOn.exists_rep_linear {f : U × X → Y} {s : Set U}
    (n : NearlyInternalOn f (s ×ˢ univ)) (hf : ∀ u, IsLinearMap 𝓡 (fun x => f (u, x))) :
    ∃ g, RepOn g f (s ×ˢ univ) ∧ (∀ i, Continuous (g i)) ∧
      ∀ i u, IsLinearMap ℝ (fun x => g i (u, x)) := by
  refine resolve_moving (f := Prod.snd) (fun v : U × X → Y => ∃ g, RepOn g v (s ×ˢ univ) ∧
    (∀ i, Continuous (g i)) ∧ ∀ i u, IsLinearMap ℝ (fun x => g i (u, x))) (fun p => hf p.1) ?_ ?_
  · rintro _ _ ⟨a, ha, ca, la⟩ ⟨b, hb, cb, lb⟩
    exact ⟨fun i p => a i p + b i p, fun _ _ hs hp => (ha hs hp).add (hb hs hp),
      fun i => (ca i).add (cb i),
      fun i u => ((la i u).mk' _ + (lb i u).mk' _).isLinear⟩
  · intro x _ l _
    obtain ⟨g, h, c⟩ := n.exists_rep_continuous
    obtain ⟨x₀, hx⟩ := exists_represents x
    obtain ⟨L, hL⟩ := ILinear.clm l
    exact ⟨fun i p => L i p.2 • g i (p.1, x₀ i),
      fun _ _ hs hp => (hL trivial hp.snd).smul (h ⟨hs.1, trivial⟩ (hp.fst.prod hx)),
      fun _ => by fun_prop,
      fun i u => ((L i).toLinearMap.smulRight (g i (u, x₀ i))).isLinear⟩

end OAI.Analysis.AsymptoticField.ValuationHistory
