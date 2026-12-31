module

public import OAI.Analysis.NormEstimates.ScopedInstances
public import OAI.Analysis.Calculus.JetBounds.Limit
public import OAI.Analysis.Calculus.JetBounds.Derivative


open OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace JetBounds

open scoped FastNormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scaled C^{k,α} jet bounds. For nonpositive radius the Hölder condition is ignored. -/
structure HolderJetOn (k : ℕ) (α r : ℝ) (f : E → F) (S : Set E) (A : ℝ) : Prop where
  jetOn : JetBoundOn k 1 r f S A
  sub_le : 0 < r → ∀ x ∈ S, ∀ y ∈ S,
    JetBoundAt k 1 r (fun z => f (x + z) - f (y + z)) 0 (A * (dist x y / r) ^ α)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {k l : ℕ} {α r s A B : ℝ}
variable {f : E → F} {S : Set E} {x y : E}

namespace HolderJetOn

theorem nonneg (h : HolderJetOn k α r f S A) (hS : S.Nonempty) : 0 ≤ A :=
  h.jetOn.nonneg hS

theorem smooth (h : HolderJetOn k α r f S A) (hx : x ∈ S) : ContDiffAt ℝ k f x :=
  h.jetOn.smooth hx

theorem norm_le (h : HolderJetOn k α r f S A) (hx : x ∈ S) : ‖f x‖ ≤ A :=
  (h.jetOn x hx).norm_le

theorem djet_le (h : HolderJetOn k α r f S A) (hr : 0 < r) (hx : x ∈ S) (hy : y ∈ S) :
    djet k 1 r f x f y ≤ A * (dist x y / r) ^ α :=
  (djet_iff (h.smooth hx) (h.smooth hy)).mpr (h.sub_le hr x hx y hy)

theorem dist_le (h : HolderJetOn k α r f S A) (hr : 0 < r) (hx : x ∈ S) (hy : y ∈ S) :
    dist (f x) (f y) ≤ A * (dist x y / r) ^ α :=
  dist_le_djet.trans (h.djet_le hr hx hy)

theorem of_djet (h : JetBoundOn k 1 r f S A)
    (hd : 0 < r → ∀ x ∈ S, ∀ y ∈ S, djet k 1 r f x f y ≤ A * (dist x y / r) ^ α) :
    HolderJetOn k α r f S A :=
  ⟨h, fun hr x hx y hy => (djet_iff (h.smooth hx) (h.smooth hy)).mp (hd hr x hx y hy)⟩

/-- Smallness of spatial differences. -/
theorem shift_sub (hf : HolderJetOn k α r f S A) (hr : 0 < r) {x y z : E}
    (hx : x + z ∈ S) (hy : y + z ∈ S) :
    JetBoundAt k 1 r (fun v => f (x + v) - f (y + v)) z (A * (dist x y / r) ^ α) := by
  have h := hf.sub_le hr _ hx _ hy
  rw [dist_add_right, ← neg_add_cancel z] at h
  simpa [add_assoc] using h.shift

theorem subset (h : HolderJetOn k α r f S A) {T : Set E} (hs : T ⊆ S) :
    HolderJetOn k α r f T A :=
  ⟨h.jetOn.subset hs, fun hr x hx y hy => h.sub_le hr x (hs hx) y (hs hy)⟩

theorem empty : HolderJetOn k α r f ∅ A :=
  ⟨fun _ hx => hx.elim, fun _ _ hx => hx.elim⟩

theorem weaken (h : HolderJetOn k α r f S A) (hab : A ≤ B) : HolderJetOn k α r f S B :=
  ⟨h.jetOn.weaken hab, fun hr x hx y hy =>
    (h.sub_le hr x hx y hy).weaken (mul_le_mul_of_nonneg_right hab (by positivity))⟩

theorem order (h : HolderJetOn k α r f S A) (hl : l ≤ k) : HolderJetOn l α r f S A :=
  ⟨h.jetOn.order hl, fun hr x hx y hy => (h.sub_le hr x hx y hy).order hl⟩

theorem shrink (h : HolderJetOn k α r f S A) (hα : 0 ≤ α) (hs : s ≤ r) :
    HolderJetOn k α s f S A := by
  refine ⟨h.jetOn.shrink hs, fun hs' x hx y hy =>
    ((h.sub_le (hs'.trans_le hs) x hx y hy).shrink hs).weaken ?_⟩
  have := h.nonneg ⟨x, hx⟩
  have := hs'.trans_le hs
  gcongr

theorem scale (h : HolderJetOn k α r f S A) {a : ℝ} (hα : 0 ≤ α) (ha : 1 ≤ a) :
    HolderJetOn k α (a * r) f S (a ^ k * a ^ α * A) := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact empty
  have := h.nonneg ne
  have ha' : 0 < a := by positivity
  refine ⟨(h.jetOn.scale ha).weaken (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ha hα)) this),
    fun hr x hx y hy => ?_⟩
  have hr' := pos_of_mul_pos_right hr ha'.le
  refine ((h.sub_le hr' x hx y hy).scale ha).weaken ?_
  rw [mul_right_comm (a ^ k) (a ^ α), mul_assoc, mul_assoc, ← Real.mul_rpow ha'.le (by positivity),
    show a * (dist x y / (a * r)) = dist x y / r by field_simp]

theorem congr {g : E → F} (hf : HolderJetOn k α r f S A)
    (h : ∀ x ∈ S, g =ᶠ[𝓝 x] f) :
    HolderJetOn k α r g S A := by
  refine ⟨fun x hx => (hf.jetOn x hx).congr (h x hx), fun hr x hx y hy => ?_⟩
  refine (hf.sub_le hr x hx y hy).congr ?_
  have shift (z : E) (hz : z ∈ S) : (fun u => g (z + u)) =ᶠ[𝓝 0] fun u => f (z + u) :=
    (h z hz).comp_tendsto (by simpa using tendsto_const_nhds (x := z) |>.add (@tendsto_id E (𝓝 0)))
  exact (shift x hx).sub (shift y hy)

/-- Prove Hölder estimates at distances below the jet radius. -/
theorem local_djet (hα : 0 ≤ α)
    (hg : JetBoundOn k 1 r f S B) (hab : 2 * B ≤ A)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y < r →
      djet k 1 r f x f y ≤ A * (dist x y / r) ^ α) :
    HolderJetOn k α r f S A := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact .empty
  have := hg.nonneg hS
  refine .of_djet (hg.weaken (by linarith)) ?_
  intro hr x hx y hy
  rcases lt_or_ge (dist x y) r with hxy | hxy
  · exact h x hx y hy hxy
  have h0 : djet k 1 r f x f y ≤ 2 * B := by
    rw [two_mul]
    exact djet_le_add.trans (add_le_add (hg x hx).le (hg y hy).le)
  exact (h0.trans hab).trans <| le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow ((le_div_iff₀ hr).2 (by simpa)) hα)

/-- Glue from small balls. -/
theorem glue (hα : 0 ≤ α) (hr : 0 < r)
    (h : ∀ x ∈ S, HolderJetOn k α r f (S ∩ Metric.ball x r) A) :
    HolderJetOn k α r f S (2 * A) := by
  have self x hx : x ∈ S ∩ Metric.ball x r := ⟨hx, Metric.mem_ball_self hr⟩
  refine .local_djet hα (fun x hx => (h x hx).jetOn x (self x hx)) le_rfl ?_
  intro x hx y hy hxy
  have := (h x hx).nonneg ⟨_, self x hx⟩
  exact ((h x hx).weaken (show A ≤ 2 * A by linarith)).djet_le hr (self x hx)
    ⟨hy, by simpa [Metric.mem_ball, dist_comm x y] using hxy⟩

/-- Pass to a lower Hölder exponent. -/
theorem softer {β : ℝ} (hf : HolderJetOn k α r f S A)
    (hβ : 0 ≤ β) (hβα : β ≤ α) :
    HolderJetOn k β r f S (2 * A) := by
  refine .local_djet hβ hf.jetOn le_rfl ?_
  intro x hx y hy hxy
  have hA := hf.nonneg ⟨_, hx⟩
  have hr := dist_nonneg.trans_lt hxy
  refine (hf.djet_le hr hx hy).trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
  exact Real.rpow_le_rpow_of_exponent_ge' (by positivity)
    ((div_le_one hr).mpr hxy.le) hβ hβα

theorem orderZero (hs : ∀ x ∈ S, ContDiffAt ℝ (0 : ℕ) f x)
    (h : ∀ x ∈ S, ‖f x‖ ≤ A)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ A * (dist x y / r) ^ α) :
    HolderJetOn 0 α r f S A :=
  .of_djet (fun x hx => ⟨hs x hx, by simpa using h x hx⟩)
    (fun _ x hx y hy => by simpa using hd x hx y hy)

section Linear

theorem const (c : F) : HolderJetOn k α r (fun _ => c) S ‖c‖ := by
  refine ⟨.const c, fun hr x hx y hy => ?_⟩
  simp only [sub_self]
  exact JetBoundAt.zero.weaken (by positivity)

theorem zero : HolderJetOn k α r (fun _ => (0 : F)) S 0 := by
  simpa using (HolderJetOn.const (S := S) (r := r) (α := α) (k := k) (0 : F))

theorem neg (h : HolderJetOn k α r f S A) : HolderJetOn k α r (fun x => -f x) S A :=
  ⟨h.jetOn.neg, fun hr x hx y hy => (h.sub_le hr x hx y hy).neg.congr
    (Eventually.of_forall fun z => by dsimp only; abel)⟩

theorem add {g : E → F} (hf : HolderJetOn k α r f S A) (hg : HolderJetOn k α r g S B) :
    HolderJetOn k α r (fun x => f x + g x) S (A + B) := by
  refine ⟨hf.jetOn.add hg.jetOn, fun hr x hx y hy => ?_⟩
  rw [add_mul]
  exact ((hf.sub_le hr x hx y hy).add (hg.sub_le hr x hx y hy)).congr
    (Eventually.of_forall fun z => by dsimp only; abel)

theorem sub {g : E → F} (hf : HolderJetOn k α r f S A) (hg : HolderJetOn k α r g S B) :
    HolderJetOn k α r (fun x => f x - g x) S (A + B) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → E → F} {B : ι → ℝ}
    (h : ∀ i ∈ s, HolderJetOn k α r (f i) S (B i)) :
    HolderJetOn k α r (fun x => ∑ i ∈ s, f i x) S (∑ i ∈ s, B i) := by
  refine ⟨.sum fun i hi => (h i hi).jetOn, fun hr x hx y hy => ?_⟩
  simp_rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact .sum fun i hi => (h i hi).sub_le hr x hx y hy

theorem map (L : F →L[ℝ] G) (h : HolderJetOn k α r f S A) :
    HolderJetOn k α r (fun x => L (f x)) S (‖L‖ * A) := by
  refine ⟨h.jetOn.map L, fun hr x hx y hy => ?_⟩
  simpa [mul_assoc] using (h.sub_le hr x hx y hy).map L

theorem prodMk {g : E → G} (hf : HolderJetOn k α r f S A) (hg : HolderJetOn k α r g S B) :
    HolderJetOn k α r (fun x => (f x, g x)) S (A + B) := by
  refine ⟨hf.jetOn.prodMk hg.jetOn, fun hr x hx y hy => ?_⟩
  rw [add_mul]
  exact (hf.sub_le hr x hx y hy).prodMk (hg.sub_le hr x hx y hy)

theorem const_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] (c : 𝕜) (h : HolderJetOn k α r f S A) :
    HolderJetOn k α r (fun x => c • f x) S (‖c‖ * A) := by
  refine ⟨h.jetOn.const_smul c, fun hr x hx y hy => ?_⟩
  simpa [mul_assoc, smul_sub] using (h.sub_le hr x hx y hy).const_smul c

theorem pull (L : G →L[ℝ] E) {a : E} {T : Set G} (h : HolderJetOn k α r f S A)
    (hr : 0 < r) (hα : 0 ≤ α) (hs : ‖L‖ * s ≤ r) (hst : MapsTo (fun y => a + L y) T S) :
    HolderJetOn k α s (fun y => f (a + L y)) T A := by
  refine ⟨h.jetOn.pull L hs hst, fun hs' x hx y hy => ?_⟩
  have h' := h.sub_le hr _ (hst hx) _ (hst hy)
  rw [dist_add_left, ← map_zero L] at h'
  have d : dist (L x) (L y) / r ≤ dist x y / s := by
    rw [div_le_div_iff₀ hr hs']
    apply (mul_le_mul_of_nonneg_right (L.lipschitzWith.dist_le_mul x y) hs'.le).trans
    rw [mul_assoc, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs dist_nonneg
  simpa only [map_add, ← add_assoc] using (h'.precomp L hs).weaken
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) d hα) (h.nonneg ⟨_, hst hx⟩))

theorem shift {a : E} {T : Set E} (h : HolderJetOn k α r f S A)
    (hst : MapsTo (fun y => a + y) T S) :
    HolderJetOn k α r (fun y => f (a + y)) T A := by
  refine ⟨(fun _ hx => (h.jetOn _ (hst hx)).shift), fun hr x hx y hy => ?_⟩
  simpa [add_assoc] using h.sub_le hr _ (hst hx) _ (hst hy)

end Linear

section Bilin

open ContinuousLinearMap

theorem bilin {g : E → G} (L : F →L[ℝ] G →L[ℝ] H)
    (hf : HolderJetOn k α r f S A) (hg : HolderJetOn k α r g S B) :
    HolderJetOn k α r (fun x => L (f x) (g x)) S (2 * (‖L‖ * (A * B))) := by
  constructor
  · intro x hx
    exact ((hf.jetOn x hx).bilin L (hg.jetOn x hx)).weaken (le_mul_of_one_le_left
      (mul_nonneg (norm_nonneg L) (mul_nonneg (hf.nonneg ⟨_, hx⟩) (hg.nonneg ⟨_, hx⟩))) one_le_two)
  · intro hr x hx y hy
    have h1 := (hf.sub_le hr x hx y hy).bilin L (hg.jetOn x hx).rebase
    have h2 := (hf.jetOn y hy).rebase.bilin L (hg.sub_le hr x hx y hy)
    refine ((h1.add h2).weaken (le_of_eq ?_)).congr ?_
    · ring
    · exact Eventually.of_forall fun z => by simp [sub_add_sub_cancel]

theorem bilin_one {g : E → G} (L : F →L[ℝ] G →L[ℝ] H) (hL : ‖L‖ ≤ 1)
    (hf : HolderJetOn k α r f S A) (hg : HolderJetOn k α r g S B) :
    HolderJetOn k α r (fun x => L (f x) (g x)) S (2 * (A * B)) := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · exact empty
  exact (hf.bilin L hg).weaken (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (mul_nonneg (hf.nonneg ne) (hg.nonneg ne)) hL) (by norm_num))

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : E → R}
    (hf : HolderJetOn k α r f S A) (hg : HolderJetOn k α r g S B) :
    HolderJetOn k α r (fun x => f x * g x) S (2 * (A * B)) :=
  hf.bilin_one (ContinuousLinearMap.mul ℝ R) (opNorm_mul_le ..) hg

theorem smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {f : E → 𝕜} {g : E → F}
    (hf : HolderJetOn k α r f S A) (hg : HolderJetOn k α r g S B) :
    HolderJetOn k α r (fun x => f x • g x) S (2 * (A * B)) :=
  hf.bilin_one (lsmul ℝ 𝕜) opNorm_lsmul_le hg

theorem clm_apply {f : E → F →L[ℝ] G} {g : E → F}
    (hf : HolderJetOn k α r f S A) (hg : HolderJetOn k α r g S B) :
    HolderJetOn k α r (fun x => f x (g x)) S (2 * (A * B)) :=
  hf.bilin_one (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (norm_id_le ..) hg

end Bilin

private lemma fderiv_difference
    (hx : ContDiffAt ℝ (k + 1 : ℕ) f x) (hy : ContDiffAt ℝ (k + 1 : ℕ) f y) :
    fderiv ℝ (fun z => f (x + z) - f (y + z)) =ᶠ[𝓝 0]
      fun z => fderiv ℝ f (x + z) - fderiv ℝ f (y + z) := by
  filter_upwards [(contDiffAt_rebase hx).eventually (by simp),
    (contDiffAt_rebase hy).eventually (by simp)] with z hx' hy'
  rw [fderiv_fun_sub (hx'.differentiableAt (by simp)) (hy'.differentiableAt (by simp)),
    fderiv_comp_add_left, fderiv_comp_add_left]

theorem fderiv (h : HolderJetOn (k + 1) α r f S A) (hr : 0 < r) :
    HolderJetOn k α r (fderiv ℝ f) S (((k : ℝ) + 1) / r * A) := by
  refine ⟨by simpa using h.jetOn.fderiv hr, fun _ x hx y hy => ?_⟩
  have hw := (h.sub_le hr x hx y hy).fderiv hr
  rw [mul_assoc]
  simp only [max_self, Real.rpow_one] at hw
  exact hw.congr (fderiv_difference (h.smooth hx) (h.smooth hy)).symm

theorem dir (h : HolderJetOn (k + 1) α r f S A) (hr : 0 < r) (v : E) :
    HolderJetOn k α r (fun x => _root_.fderiv ℝ f x v) S (((k : ℝ) + 1) / r * A * ‖v‖) := by
  constructor
  · exact (h.fderiv hr).jetOn.clm_apply (.const v)
  · intro _ x hx y hy
    rw [mul_right_comm]
    exact ((h.fderiv hr).sub_le hr x hx y hy).clm_apply (.const v)

/-- Raise Hölder order from the derivative. -/
theorem of_fderiv (h : HolderJetOn 0 α r f S A)
    (hf : HolderJetOn k α r (_root_.fderiv ℝ f) S B)
    (hs : ∀ x ∈ S, ContDiffAt ℝ (k + 1 : ℕ) f x) (hr : 0 < r) :
    HolderJetOn (k + 1) α r f S (A + r * B) := by
  constructor
  · intro x hx
    apply ((hf.jetOn x hx).of_fderiv (hs x hx)).weaken
    rw [max_eq_right hr.le]
    gcongr
    exact h.norm_le hx
  intro _ x hx y hy
  have hs' := (contDiffAt_rebase (hs x hx)).sub (contDiffAt_rebase (hs y hy))
  have hd := (hf.sub_le hr x hx y hy).congr (fderiv_difference (hs x hx) (hs y hy))
  apply (hd.of_fderiv hs').weaken
  rw [max_eq_right hr.le, add_mul, mul_assoc]
  exact add_le_add_left (h.sub_le hr x hx y hy).norm_le _

end HolderJetOn
end JetBounds

end

end OAI.Analysis.Calculus
