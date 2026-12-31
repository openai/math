module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Tracking
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Qual
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.SynthMotion
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Split.Lead
import OAI.Analysis.VectorCalculus.LieDerivative
import OAI.Analysis.VectorCalculus.ScopedInstances
import Mathlib.Analysis.SpecialFunctions.SmoothTransition


open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Filter Set Metric Function
open scoped Topology ContDiff

namespace VorticityPreparation.PotentialSynthesis

open Split
open scoped FastVector

/-! ## Accumulation of autonomous steps -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Qual

def DBound (g : X → X) (K : ℝ) : Prop :=
  ∀ x, ‖fderiv ℝ g x‖ ≤ K

/-- Uniform derivative bounds on all of space (through Lipschitz derivative). -/
structure Stable (g : X → X) (K : ℝ) : Prop where
  diff : Differentiable ℝ g
  dg : DBound g K
  lip (x y) : dist (g x) (g y) ≤ K * dist x y
  lipD (x y) : dist (fderiv ℝ g x) (fderiv ℝ g y) ≤ K * dist x y

end Qual

namespace CloseC1
open Qual ContinuousLinearMap
variable {f g w : X → X} {δ ε K : ℝ}

theorem mono (h : CloseC1 δ f g) (le : δ ≤ ε) : CloseC1 ε f g :=
  ⟨fun x => (h.1 x).trans le, fun x => (h.2 x).trans le⟩

theorem refl : CloseC1 0 f f := by simp [CloseC1]

theorem trans (h : CloseC1 δ f g) (k : CloseC1 ε g w) : CloseC1 (δ + ε) f w :=
  ⟨fun x => (dist_triangle ..).trans (add_le_add (h.1 x) (k.1 x)),
   fun x => (dist_triangle ..).trans (add_le_add (h.2 x) (k.2 x))⟩

theorem nonneg (h : CloseC1 δ f g) : 0 ≤ δ := dist_nonneg.trans (h.1 0)

theorem dbound (h : CloseC1 δ f g) (k : DBound g K) : DBound f (δ + K) := by
  intro x
  rw [← dist_zero_right]
  refine (dist_triangle ..).trans (add_le_add (h.2 x) ?_)
  simpa only [dist_zero_right] using k x

theorem comp (h : CloseC1 δ f g) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hw : Differentiable ℝ w)
    (dw : DBound w K) (hK : 1 ≤ K) :
    CloseC1 (δ * K) (f ∘ w) (g ∘ w) := by
  refine ⟨fun x => (h.1 _).trans (le_mul_of_one_le_right h.nonneg hK), ?_⟩
  intro x
  rw [fderiv_comp x (hf _) (hw x), fderiv_comp x (hg _) (hw x), dist_eq_norm, ← sub_comp]
  apply (opNorm_comp_le ..).trans
  rw [← dist_eq_norm]
  exact mul_le_mul (h.2 _) (dw x) (norm_nonneg _) h.nonneg

theorem comp_left (h : CloseC1 δ f g) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (dg : DBound g K)
    (hw : Stable w K) (hK : 0 ≤ K) :
    CloseC1 (K * δ * (1 + K)) (w ∘ f) (w ∘ g) := by
  have he x := mul_le_mul_of_nonneg_left (h.1 x) hK
  have hz := mul_nonneg hK h.nonneg
  constructor
  · exact fun x => (hw.lip ..).trans ((he x).trans
      (le_mul_of_one_le_right hz (le_add_of_nonneg_right hK)))
  intro x
  rw [fderiv_comp x (hw.diff _) (hf x), fderiv_comp x (hw.diff _) (hg x), mul_add, mul_one]
  refine (dist_triangle _ ((fderiv ℝ w (f x)).comp (fderiv ℝ g x)) _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm, ← comp_sub]
    apply (opNorm_comp_le ..).trans
    rw [← dist_eq_norm]
    exact mul_le_mul (hw.dg _) (h.2 x) dist_nonneg hK
  rw [dist_eq_norm, ← sub_comp]
  apply (opNorm_comp_le ..).trans
  rw [← dist_eq_norm]
  exact mul_le_mul ((hw.lipD ..).trans (he x)) (dg x) (norm_nonneg _) hz

end CloseC1

namespace Qual

/-- C¹ error from a perturbed step after n steps. The constant depends
only on C² bounds for the iterates of the exact step. -/
theorem accumulate {ε K h δ : ℝ} {f g : X → X} {n : ℕ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hK : 0 ≤ K) (hh : 0 ≤ h)
    (hn : n * h ≤ 1)
    (hδ : K * (h * δ) * (1 + K) * (1 + K) ≤ h * ε)
    (hf : Differentiable ℝ f)
    (hg : ∀ i ≤ n, Stable (g^[i]) K)
    (hc : CloseC1 (h * δ) f g) :
    ∀ i ≤ n, CloseC1 ε (f^[i]) (g^[i]) := by
  have size {i : ℕ} (hi : i ≤ n) : i * (h * ε) ≤ ε := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hε.1.le ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hi) hh).trans hn)
  -- Also compare after composing on the left with any remaining exact steps.
  suffices aux : ∀ i j : ℕ, j + i ≤ n →
      CloseC1 (i * (h * ε)) (g^[j] ∘ f^[i]) (g^[j + i]) by
    intro i hi
    simpa only [zero_add, iterate_zero, id_comp] using
      (aux i 0 (by omega)).mono (size hi)
  intro i
  induction i with
  | zero =>
    intro j hj
    simpa only [iterate_zero, comp_id, Nat.cast_zero, zero_mul, add_zero] using
      CloseC1.refl (f := g^[j])
  | succ i ih =>
    intro j hj
    have hi : i ≤ n := by omega
    have hs : Stable g K := by simpa using hg 1 (by omega)
    have ht := hg j (by omega)
    have ci : CloseC1 1 (f^[i]) (g^[i]) := by
      simpa only [zero_add, iterate_zero, id_comp] using
        (ih 0 (by omega)).mono ((size hi).trans hε.2)
    -- Replace the step in the middle, f → g. Pay a factor coming from
    -- C² on the left. Then pay an additional derivative of f^[i] on the
    -- right; by the induction hypothesis this is bounded by 1 + K.
    have h₁ := hc.comp_left hf hs.diff hs.dg ht hK
    have h₂ := h₁.comp (ht.diff.comp hf) (ht.diff.comp hs.diff)
      (hf.iterate i) (ci.dbound (hg i hi).dg) (le_add_of_nonneg_right hK)
    rw [iterate_succ', ← comp_assoc, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _) (_ * _),
      show j + i.succ = j.succ + i by omega]
    exact (h₂.mono hδ).trans (ih j.succ (by omega))

/-! ## Uniformity in smooth compact families -/

lemma tube {Y : Type} [TopologicalSpace Y] {s : Set Y} {f : ℝ × Y → ℝ} {c : ℝ}
    (hs : IsCompact s) (hf : Continuous f) (hc : ∀ x ∈ s, f (0, x) < c) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ s, f (t, x) ≤ c := by
  exact hs.eventually_forall_of_forall_eventually fun _ hx =>
    hf.continuousAt.eventually (ge_mem_nhds (hc _ hx))

lemma smooth_der {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → X → E} (hF : ContDiff ℝ ∞ (uncurry F)) :
    ContDiff ℝ ∞ (uncurry fun t => fderiv ℝ (F t)) := by
  rw [← contDiffOn_univ, ← univ_prod_univ]
  exact contDiffOn_partial hF.contDiffOn isOpen_univ (by simp)

lemma differentiable_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → X → E} (hF : ContDiff ℝ ∞ (uncurry F)) (t : ℝ) :
    Differentiable ℝ (F t) :=
  (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem stable_field {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set X} (hs : IsCompact s)
    {F : ℝ → X → E} (hf : ContDiff ℝ ∞ (uncurry F))
    {u : X → E} (he : ∀ t, EqOn (F t) u sᶜ)
    {L : X →L[ℝ] E} (hu : ∀ x, fderiv ℝ u x = L) :
    (∀ t, EqOn (fderiv ℝ (F t)) (fun _ => L) sᶜ) ∧
    ∀ᶠ K : ℝ in atTop, ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ x, ‖fderiv ℝ (F t) x‖ ≤ K) ∧ (∀ x y, dist (F t x) (F t y) ≤ K * dist x y) := by
  have d t : EqOn (fderiv ℝ (F t)) (fun _ => L) sᶜ := fun _ hx =>
    ((he t).eventuallyEq_of_mem (hs.isClosed.isOpen_compl.mem_nhds hx)).fderiv_eq.trans (hu _)
  refine ⟨d, ?_⟩
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hs).exists_bound_of_continuousOn
    (smooth_der hf).continuous.continuousOn
  filter_upwards [eventually_ge_atTop ‖L‖, eventually_ge_atTop B] with K hL hK t ht
  have db x : ‖fderiv ℝ (F t) x‖ ≤ K := by
    by_cases hx : x ∈ s
    · exact (hB (t, x) ⟨ht, hx⟩).trans hK
    rw [d t hx]; exact hL
  exact ⟨db, (lipschitzWith_of_nnnorm_fderiv_le
    (C := ⟨K, (norm_nonneg _).trans hL⟩) (differentiable_slice hf _) db).dist_le_mul⟩

theorem stable_motion {F : ℝ → X → X} {s : Set X} (hs : IsCompact s)
    (smooth : ContDiff ℝ ∞ (uncurry F)) (hF : ∀ t x, x ∉ s → F t x = x) :
    ∃ K, 0 < K ∧ ∀ t ∈ Icc (-1 : ℝ) 1, Stable (F t) K := by
  obtain ⟨d, h⟩ := stable_field hs smooth (fun t _ hx => hF t _ hx) (fun _ => fderiv_id)
  have k := (stable_field hs (smooth_der smooth) d (fun _ => fderiv_const_apply ..)).2
  obtain ⟨K, hK, b, c⟩ := ((eventually_gt_atTop (0 : ℝ)).and (h.and k)).exists
  exact ⟨K, hK, fun t ht => ⟨differentiable_slice smooth _, (b _ ht).1, (b _ ht).2, (c _ ht).2⟩⟩

/-- Turn the smooth discrepancy factorization into an actual small-step estimate. -/
theorem close_step {m : ℕ} {F G : ℝ → X → X} {w v : X → X} {s : Set X} {δ : ℝ}
    (hf : Lead m F (fun _ => id) w) (hg : Lead m G (fun _ => id) v)
    (hs : IsCompact s) (hF : ∀ t x, x ∉ s → F t x = x) (hG : ∀ t x, x ∉ s → G t x = x)
    (hc : CloseC1 (δ / 2) w v) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t → CloseC1 (t ^ m * δ) (F t) (G t) := by
  have d {F : ℝ → X → X} {w} (hf : Lead m F (fun _ => id) w) : Differentiable ℝ w := by
    obtain ⟨H, hH, -, z⟩ := hf.factor
    rw [← funext z]
    exact differentiable_slice (F := curry H) hH _
  obtain ⟨H, hH, e, z⟩ := (hf.trans hg.symm).factor
  let f (t : ℝ) (x : X) := H (t, x)
  have z' : f 0 = w - v := (funext z).trans (sub_eq_add_neg ..).symm
  have h₁ := tube hs hH.continuous.norm (c := δ) fun x _ => by
    rw [show H (0, x) = w x - v x from congrFun z' x, ← dist_eq_norm]
    exact (hc.1 x).trans_lt (half_lt_self hδ)
  have h₂ := tube hs (smooth_der (F := f) hH).continuous.norm (c := δ) fun x _ => by
    change ‖fderiv ℝ (f 0) x‖ < δ
    rw [z', fderiv_sub (d hf x) (d hg x), ← dist_eq_norm]
    exact (hc.2 x).trans_lt (half_lt_self hδ)
  filter_upwards [h₁, h₂] with t h1 h2 ht
  have hp := pow_nonneg ht m
  constructor
  · intro x
    by_cases hx : x ∈ s
    · rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (h1 _ hx) hp
    rw [hF t x hx, hG t x hx, dist_self]
    exact mul_nonneg hp hδ.le
  intro x
  by_cases hx : x ∈ s
  · rw [dist_eq_norm, ← fderiv_sub (differentiable_slice hf.lhs.smooth t x)
        (differentiable_slice hg.lhs.smooth t x),
      show F t - G t = t ^ m • f t from funext (e t), fderiv_const_smul_field,
      Pi.smul_apply, norm_smul, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (h2 _ hx) hp
  have he : F t =ᶠ[𝓝 x] G t := by
    filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy using
      (hF t y hy).trans (hG t y hy).symm
  rw [he.fderiv_eq, dist_self]
  exact mul_nonneg hp hδ.le

end Qual

/-! ## Words with shrinking excursions -/

open Motion

namespace Commanded
variable {F G : Motion} {a b c a' b' : ℝ} {S : Submodule ℝ (R3 → R3)}

public theorem refl : Commanded S Motion.refl a b :=
  ⟨Motion.refl_isMove, fun t => Motion.velocity_refl t ▸ S.zero_mem⟩

public theorem enlarge (h : Commanded S F a b) (ha : a' ≤ a) (hb : b ≤ b') :
    Commanded S F a' b' :=
  ⟨h.toIsMove.enlarge ha hb, h.allowed⟩

public theorem reverse (h : Commanded S F) : Commanded S F.reverse :=
  ⟨h.toIsMove.reverse, fun t => by
    rw [Motion.reverse, Motion.velocity_back]
    exact S.neg_mem (h.allowed _)⟩

public theorem slot (h : Commanded S F) (hab : a < b) : Commanded S (F.slot a b) a b :=
  ⟨h.toIsMove.slot hab, fun t => by
    rw [funext (Motion.velocity_slot _ _ _ _)]
    exact S.smul_mem _ (h.allowed _)⟩

public theorem seq (h : Commanded S F a b) (g : Commanded S G b c)
    (hab : a ≤ b) (hbc : b ≤ c) : Commanded S (F.trans G) a c :=
  ⟨h.toIsMove.seq g.toIsMove hab hbc, fun t => by
    rw [h.velocity_seq g.toIsMove]
    exact S.add_mem (h.allowed _) (g.allowed _)⟩

end Commanded

namespace Qual
open Scene (Regular Auto)

abbrev Space := Submodule ℝ (R3 → R3)

structure Small (S : Space) (ε : ℝ) (F : Motion) : Prop extends Commanded S F where
  amplitude : ∀ t x, dist (F t x) x ≤ ε

theorem Small.rev {S ε F} (h : Small S (ε / 2) F) : Small S ε F.reverse where
  toCommanded := h.toCommanded.reverse
  amplitude t x := by
    rw [Motion.reverse_apply]
    let y := F.symm 1 x
    have := h.amplitude 1 y
    rw [show F 1 y = x from F.apply_symm_apply _ _, dist_comm] at this
    exact (dist_triangle ..).trans ((add_le_add (h.amplitude _ _) this).trans_eq (add_halves ε))

variable {S : Space} {K : Set R3} {ε : ℝ} {F G : Motion}

theorem Small.cat (hF : Small S (ε / 2) F) (hG : Small S (ε / 2) G) :
    ∃ V, Small S ε V ∧ V 1 = G 1 ∘ F 1 := by
  have a : (0 : ℝ) < 1 / 2 := by norm_num
  have b : (1 : ℝ) / 2 < 1 := by norm_num
  refine ⟨_, ⟨(hF.toCommanded.slot a).seq (hG.toCommanded.slot b) a.le b.le, ?_⟩, ?_⟩
  · intro t x
    change dist (G _ (F _ x)) x ≤ _
    exact (dist_triangle ..).trans ((add_le_add (hG.amplitude _ _) (hF.amplitude _ _)).trans_eq
      (add_halves ε))
  · funext x
    rw [Motion.trans_apply, hF.after a b.le, hG.after b le_rfl]
    rfl

/-- For small s, F(s) is the endpoint of a word, with shrinking intermediate excursions. -/
structure Gesture (S : Space) (K : Set R3) (F : Motion) : Prop where
  start : F 0 = id
  support : F.SupportedIn K
  perform : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 0, ∃ V, Small S ε V ∧ V 1 = F t

namespace Gesture

theorem path (h : Gesture S K F) : Path F := ⟨F.smooth, h.start⟩

theorem trans (h : Gesture S K F) (k : Gesture S K G) :
    Gesture S K (F.trans G) where
  start := by ext x; rw [Motion.trans_apply, h.start, k.start]; rfl
  support := h.support.trans k.support
  perform ε he := by
    filter_upwards [h.perform _ (half_pos he), k.perform _ (half_pos he)] with t hF hG
    obtain ⟨A, hA, a⟩ := hF
    obtain ⟨B, hB, b⟩ := hG
    change ∃ V, Small S ε V ∧ V 1 = G t ∘ F t
    rw [← a, ← b]; exact hA.cat hB

theorem symm (h : Gesture S K F) : Gesture S K F.symm where
  start := Motion.symm_eq_of_eq (G := Motion.refl) (s := 0) h.start
  support := h.support.symm
  perform ε he := by
    filter_upwards [h.perform _ (half_pos he)] with t hF
    obtain ⟨A, hA, a⟩ := hF
    exact ⟨A.reverse, hA.rev, hA.toIsMove.reverse_one.trans (Motion.symm_eq_of_eq a)⟩

theorem reparam (h : Gesture S K F) {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (z : p 0 = 0) :
    Gesture S K (F.reparam p hp) where
  start := by rw [Motion.reparam_apply, z, h.start]
  support := h.support.reparam _ _
  perform ε he := by
    have l : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [z] using hp.continuous.tendsto 0
    exact l.eventually (h.perform ε he)

end Gesture

/-- Can play endpoints with leading displacement term s^n v. -/
def Attains (S : Space) (K : Set R3) (n : ℕ) (v : R3 → R3) : Prop :=
  ∃ F, Gesture S K F ∧ Lead n F (fun _ => id) v

variable {n m : ℕ} {v w : R3 → R3}

theorem Attains.pow (h : Attains S K n v) (hm : m ≠ 0) :
    Attains S K (m * n) v := by
  obtain ⟨F, hF, l⟩ := h
  obtain ⟨U, c, e, z⟩ := l.factor
  have g := hF.reparam (contDiff_id.pow m) (zero_pow hm)
  refine ⟨_, g, g.path, path_id, fun p => U (p.1 ^ m, p.2),
    c.comp ((contDiff_fst.pow _).prodMk contDiff_snd), fun t x => ?_, by simp [hm, z]⟩
  rw [pow_mul]; exact e _ _

theorem Attains.add (h : Attains S K n v) (k : Attains S K n w) :
    Attains S K n (v + w) := by
  obtain ⟨F, hF, l⟩ := h
  obtain ⟨G, hG, l'⟩ := k
  exact ⟨_, hG.trans hF, l.comp l'⟩

theorem Attains.swap (h : Attains S K n v) (k : Attains S K m w) :
    Attains S K (n + m) (lieBracket v w) := by
  obtain ⟨F, hF, l⟩ := h
  obtain ⟨G, hG, l'⟩ := k
  have j := (hG.trans hF).symm
  refine ⟨_, (hF.trans hG).trans j, ?_⟩
  have e : (fun t => (G.trans F).symm t ∘ (F t ∘ G t)) = fun _ => id :=
    funext fun t => funext ((G.trans F).symm_apply_apply t)
  rw [← e]
  rw [show lieBracket v w = fun x => fderiv ℝ w x (v x) - fderiv ℝ v x (w x) from
    funext fun _ => by rw [lieBracket, advect_eq_fderiv, advect_eq_fderiv]]
  exact (l.swap l').left j.path

def CanDo (S : Space) (K : Set R3) (v : R3 → R3) : Prop :=
  ∃ n, n ≠ 0 ∧ Attains S K n v

/-! ## The generators -/

section

variable (h : Auto K v F)
include h

lemma as_path : Path F := ⟨F.smooth, h.init⟩

lemma baseDer (x : R3) : HasDerivAt (fun t => F t x) (v x) 0 := by
  simpa only [h.velocity, h.init, id_eq] using F.hasDerivAt 0 x

lemma iter (t : ℝ) (i : ℕ) : (F t)^[i] = F (i * t) := by
  induction i with
  | zero => simp [h.init]
  | succ i ih =>
    rw [iterate_succ, ih, Nat.cast_succ, add_mul, one_mul]
    exact funext (h.add _ _)

/-- A δ which works for accumulation in either direction. -/
theorem grid (hK : IsCompact K) (he : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {g : R3 → R3} {r t : ℝ}, |t| ≤ r → Differentiable ℝ g → CloseC1 (r * δ) g (F t) →
        ∀ i : ℕ, i * r ≤ 1 → CloseC1 ε (g^[i]) (F (i * t)) := by
  obtain ⟨L, hL, st⟩ := stable_motion hK F.smooth h.support
  let δ := ε / (L * (1 + L) * (1 + L))
  have u : δ * (L * (1 + L) * (1 + L)) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ, div_pos he.1 (by positivity), ?_⟩
  intro g r t ht hg near i hi
  rw [← iter h]
  refine accumulate he hL.le ((abs_nonneg _).trans ht) hi ?_ hg ?_ near i le_rfl
  · rw [← u]
    exact le_of_eq (by ac_rfl)
  · intro j hj
    rw [iter h]
    apply st
    rw [mem_Icc, ← abs_le, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (Nat.cast_le.mpr hj) ht (abs_nonneg _) (by positivity)).trans hi

lemma small (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, dist (F t x) x ≤ ε := by
  filter_upwards [tube hK (F.smooth.continuous.dist continuous_snd)
    (c := ε) (by simp [h.init, he])] with t ht x
  by_cases hx : x ∈ K
  · exact ht x hx
  rw [h.support t x hx, dist_self]; exact he.le

open Real.smoothTransition in
theorem gesture (hK : IsCompact K) (hv : v ∈ S) :
    Gesture S K F where
  start := h.init
  support := h.support
  perform ε he := by
    obtain ⟨δ, p, a⟩ := Metric.mem_nhds_iff.mp (small h hK he)
    filter_upwards [ball_mem_nhds _ p] with t ht
    let P (z : ℝ) := Real.smoothTransition z * t
    have d : ContDiff ℝ ∞ P := Real.smoothTransition.contDiff.mul contDiff_const
    have b z (hz : z ≤ 0) : P z = 0 := by simp [P, zero_of_nonpos hz]
    have c z (hz : 1 ≤ z) : P z = t := by simp [P, one_of_one_le hz]
    refine ⟨F.reparam P d, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, by rw [Motion.reparam_apply, c _ le_rfl]⟩
    · intro z hz; rw [Motion.reparam_apply, b z hz, h.init]
    · intro z hz; rw [Motion.reparam_apply, Motion.reparam_apply, c z hz, c 1 le_rfl]
    · intro z; rw [funext (Motion.velocity_reparam _ _ _ _), h.velocity]
      exact S.smul_mem _ hv
    intro z x
    have hz : P z ∈ ball 0 δ := by
      rw [mem_ball, Real.dist_eq, sub_zero] at ht ⊢
      unfold P; rw [abs_mul, abs_of_nonneg (nonneg z)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (le_one z)) ht
    exact a hz x

end

theorem generated (gen : ∀ v ∈ S, Regular K v)
    (h : Generated S w) : CanDo S K w := by
  suffices ∀ a : ℝ, CanDo S K (a • w) by simpa using this 1
  induction h with
  | @leaf v hv =>
    intro a
    have u := S.smul_mem a hv
    obtain ⟨_, hf⟩ := (gen _ u).motion
    exact ⟨1, one_ne_zero, _, gesture hf (gen _ u).compact u, (as_path hf).lead (baseDer hf)⟩
  | add _ _ left right =>
    intro a
    obtain ⟨n, p, f⟩ := left a
    obtain ⟨m, q, g⟩ := right a
    rw [smul_add]
    refine ⟨m * n, mul_ne_zero q p, (f.pow q).add ?_⟩
    rw [mul_comm]
    exact g.pow p
  | scale _ _ ih =>
    intro a
    rw [smul_smul]
    exact ih _
  | bracket _ _ left right =>
    intro a
    obtain ⟨n, p, f⟩ := left a
    obtain ⟨m, q, g⟩ := right 1
    rw [one_smul] at g
    rw [← lieBracket_op.const_smul_left_pi]
    exact ⟨n + m, by omega, f.swap g⟩

/-! ## Repetition -/

/-- Repeat n times on intervals of length d, using only the middle
third of each interval, so we also have rest at both ends. -/
theorem Small.loop (h : Small S ε F) {d : ℝ} (hd : 0 < d) (he : 0 ≤ ε) (n : ℕ) :
    ∃ V, Commanded S V (d / 3) (n * d - d / 3) ∧
      (∀ t, n * d ≤ t → V t = (F 1)^[n]) ∧
      ∀ t ∈ Icc 0 (n * d), ∃ i ≤ n, t - i * d ∈ Icc 0 d ∧
        ∀ x, dist (V t x) ((F 1)^[i] x) ≤ ε := by
  induction n with
  | zero =>
    refine ⟨_, .refl, fun _ _ => rfl, fun t ht => ⟨0, le_rfl, ?_, by simpa using he⟩⟩
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨ht.1, ht.2.trans (by simpa using hd.le)⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    obtain ⟨V, u, endpt, path⟩ := ih
    have hab : n * d + d / 3 < n * d + d - d / 3 := by linarith
    have tail := h.toCommanded.slot hab
    refine ⟨_, (u.enlarge le_rfl (by linarith)).seq tail (le_add_of_nonneg_left (by positivity))
      hab.le, ?_, ?_⟩
    · intro t ht; funext x
      rw [Motion.trans_apply, h.after hab (by linarith), endpt t (by linarith), iterate_succ']
      rfl
    · intro t ht
      rcases le_total t (n * d) with ht' | ht'
      · rw [tail.left V (ht'.trans (le_add_of_nonneg_right (by positivity)))]
        obtain ⟨i, hi, m, e⟩ := path t ⟨ht.1, ht'⟩
        exact ⟨i, Nat.le_succ_of_le hi, m, e⟩
      refine ⟨n, Nat.le_succ _, ⟨sub_nonneg.mpr ht', (sub_le_iff_le_add').mpr ht.2⟩, fun x => ?_⟩
      rw [Motion.trans_apply, endpt t ht']
      exact h.amplitude _ _

/-! ## Putting it together -/

theorem invLead (h : Lead m F (fun _ => id) v) : Lead m F.symm (fun _ => id) (-v) :=
  h.inverse
    ⟨F.smooth_inv, Motion.symm_eq_of_eq (G := Motion.refl) (s := 0) h.lhs.start⟩
    (fun t => funext (Motion.symm_apply_apply F t)) path_id (fun _ => rfl)

/-- Find one step whose length divides 1. -/
theorem find_step {δ ε : ℝ} (hK : IsCompact K)
    (hf : Auto K v F) (hd : 0 < δ) (he : 0 < ε)
    (hw : CanDo S K w) (hc : CloseC1 (δ / 2) w v) :
    ∃ n : ℕ, 0 < n ∧
      let h := (n : ℝ)⁻¹
      (∀ t ∈ Icc (0 : ℝ) h, ∀ x, dist (F t x) x ≤ ε) ∧
      ∃ A, Small S ε A ∧ CloseC1 (h * δ) (A 1) (F h) ∧ CloseC1 (h * δ) (A.symm 1) (F.symm h) := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (small hf hK he)
  obtain ⟨m, hm, G, hg, l⟩ := hw
  -- Reparametrize to compare the smooth families of endpoint maps
  -- G(s) and B(s) = F(s^m). Their respective leading terms (at
  -- order m) are w and v.
  let B := F.reparam (· ^ m) (contDiff_id.pow m)
  have hb : Lead m B (fun _ => id) v := (as_path hf).lead_pow (baseDer hf) hm
  have bs : B.SupportedIn K := hf.support.reparam _ _
  have step := close_step l hb hK hg.support bs hc hd
  have nc : CloseC1 (δ / 2) (-w) (-v) := by simpa [CloseC1, fderiv_neg] using hc
  have back := close_step (invLead l) (invLead hb) hK hg.support.symm bs.symm nc hd
  have sn : ∀ᶠ t : ℝ in 𝓝 0, t ^ m < r :=
    (continuous_id.pow m).continuousAt.eventually (gt_mem_nhds (by
      simpa only [Pi.pow_apply, id_eq, zero_pow hm] using hr))
  obtain ⟨k, hk, sm, j, b, A, hA, e⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (tendsto_inv_atTop_nhds_zero_nat.eventually
      (sn.and (step.and (back.and (hg.perform ε he)))))).exists
  have hp : 0 < (k : ℝ)⁻¹ := by positivity
  refine ⟨k ^ m, pow_pos hk m, ?_⟩
  rw [Nat.cast_pow, ← inv_pow]
  refine ⟨?_, A, hA, ?_, ?_⟩
  · intro t ht
    apply hr'
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt sm
  · rw [e]
    exact j hp.le
  · rw [Motion.symm_eq_of_eq e]
    exact b hp.le

/-- Track F by repeating one step. -/
theorem follow {ε : ℝ} (hK : IsCompact K) (he : 0 < ε)
    (hf : Auto K v F)
    (dense : ∀ δ : ℝ, 0 < δ → ∃ w, CanDo S K w ∧ CloseC1 δ w v) :
    ∃ A, Tracks S v ε A := by
  let e := min (ε / 3) 1
  have ep : 0 < e := by unfold e; positivity
  have ee : e ≤ ε := (min_le_left ..).trans (by linarith only [he])
  obtain ⟨δ, hd, grid⟩ := grid hf hK ⟨ep, min_le_right ..⟩
  obtain ⟨w, hw, hc⟩ := dense _ (half_pos hd)
  obtain ⟨n, hn0, sm, A, hA, c, c'⟩ := find_step hK hf hd ep hw hc
  set h := (n : ℝ)⁻¹
  have p : 0 < h := by unfold h; positivity
  have hn : n * h = 1 := mul_inv_cancel₀ (by positivity)
  have fwd := grid (abs_of_pos p).le (A.diff 1) c
  have runs := hA.loop p ep.le n
  rw [hn] at runs
  obtain ⟨V, hV, endpt, path⟩ := runs
  have v1 := endpt 1 le_rfl
  have hp : 0 < h / 3 := by positivity
  refine ⟨V, hV.enlarge hp.le (sub_le_self _ hp.le), ⟨_, hp, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    rcases not_and_or.mp ht with ht | ht
    · exact hV.velocity_start _ (le_of_not_ge ht)
    exact hV.velocity_stop _ (le_of_not_ge ht)
  · rw [← Split.act, ← hf.act, v1]
    have last := fwd n hn.le
    rw [hn] at last
    exact last.mono ee
  · have z : V.symm 1 = (A.symm 1)^[n] := by
      funext x
      conv_rhs => rw [← V.apply_symm_apply 1 x, v1]
      exact ((LeftInverse.iterate (A.left_inv 1) n) _).symm
    rw [z, hf.flow_back, hf.symm]
    rw [hf.symm] at c'
    have bwd := grid (le_of_eq ((abs_neg h).trans (abs_of_pos p))) (A.symm.diff 1) c' n hn.le
    rw [mul_neg, hn] at bwd
    exact bwd.mono ee
  -- Between steps: small excursion, good agreement at the slot start
  -- i*h, and small motion under the exact flow for time t - i*h.
  intro t ht x
  obtain ⟨i, hi, m, c₀⟩ := path t ht
  have hi' : i * h ≤ 1 := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p.le).trans hn.le
  have c₁ := (fwd i hi').1 x
  have z : dist (F (i * h) x) (F t x) ≤ e := by
    have := sm _ m (F (i * h) x)
    rwa [hf.add, sub_add_cancel, dist_comm] at this
  rw [← Split.act, ← hf.act]
  have b : e + e + e ≤ ε := by linarith only [show e ≤ ε / 3 from min_le_left ..]
  exact (dist_triangle ..).trans ((add_le_add
    ((dist_triangle ..).trans (add_le_add (c₀ x) c₁)) z).trans b)

end Qual

/-- Global tracking by extended harmonic gradients (autonomous form, as in §6). -/
public theorem tracking (x : R3) (r R : ℝ) (hr : 0 < r) (hl : r < R) :
    ∃ S, IsControlSpace (ball x r) (ball x R) S ∧
      ∀ v : R3 → R3, ContDiff ℝ ∞ v → coordDivergence v = 0 →
        (∀ y ∉ ball x r, v y = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ F, Tracks S v ε F := by
  obtain ⟨S, ctrl, dense⟩ := qual_density x r R hr hl
  refine ⟨S, ctrl, ?_⟩
  obtain ⟨k, -, hk, sp⟩ := ctrl.support
  have hK := isCompact_closedBall x R
  intro v sm d s ε ep
  have reg : Scene.Regular (closedBall x R) v :=
    ⟨hK, sm, d, fun y hy => s y fun h => hy (ball_subset_closedBall (ball_subset_ball hl.le h))⟩
  obtain ⟨_, hf⟩ := reg.motion
  refine Qual.follow hK ep hf fun δ p => ?_
  obtain ⟨w, hw, c⟩ := dense v sm d s δ p
  refine ⟨w, Qual.generated ?_ hw, c⟩
  exact fun u h => ⟨hK, ctrl.smooth u h, ctrl.divg_zero u h, fun y hy =>
    sp u h y fun hy' => hy (ball_subset_closedBall (hk hy'))⟩

end VorticityPreparation.PotentialSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
