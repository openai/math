module

public import OAI.NumberTheory.Langlands.EN.Screen.ScreenLimit
import OAI.NumberTheory.Langlands.EN.Screen.LossLimit
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BTProb.Limit.ProbLimitBasic

/-!
# Guards pass through scale limits

This proves `Screen.LimitTheory`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Screen

open Geometry.Langlands Probability.Langlands

open Lab Filter ProbabilityTheory MeasureTheory
open scoped Topology

lemma gauss_call (r t : ℝ) :
    callPayoff (gaussianReal 0 (r ^ 2).toNNReal) t =
      ∫ x, max (r * x - t) 0 ∂(gaussianReal 0 1) := by
  have h : Measure.map (r * ·) (gaussianReal 0 1) = gaussianReal 0 (r ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  rw [callPayoff, ← h, integral_map (by fun_prop) (by fun_prop)]

lemma gauss_cont (t : ℝ) :
    Continuous (fun r : ℝ => callPayoff (gaussianReal 0 (r ^ 2).toNNReal) t) := by
  simp only [gauss_call]
  rw [continuous_iff_continuousAt]
  intro r
  have hi : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  refine continuousAt_of_dominated (.of_forall fun _ => by fun_prop)
    ?_ ((hi.abs.const_mul (|r| + 1)).add (integrable_const |t|))
    (.of_forall fun _ => by fun_prop)
  have hb : ∀ᶠ s in 𝓝 r, |s| < |r| + 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by linarith))
  refine hb.mono fun s hs => .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  dsimp
  refine max_le ?_ (by positivity)
  calc
    _ ≤ |s * x| + |t| := add_le_add (le_abs_self _) (neg_le_abs _)
    _ ≤ _ := by rw [abs_mul]; gcongr

/-- Preservation of centered Gaussian displacement laws along weak representation. -/
lemma gaussianLimit :
  ∀ {I : Type} {u : UFrame I} {D : I → PosReal}
    {Xs : I → BTProb} {X : BTProb} (H : BTProb.Limit u D Xs X)
    {xs x} {r : I → ℝ} {d : ℝ}, 0 ≤ d →
    H.Rep xs x → Tendsto (fun i => r i / D i) u.f (𝓝 d) →
    (∀ i, Langlands.displacement 0 (xs i) = gaussianReal 0 (r i ^ 2).toNNReal) →
    Langlands.displacement 0 x = gaussianReal 0 (d ^ 2).toNNReal ∧ dist x 0 = d := by
  intro I u D Xs X H xs x r d hd hx h hg
  have he : Langlands.displacement 0 x = gaussianReal 0 (d ^ 2).toNNReal := by
    refine displacement_eq 0 x ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl) fun t => ?_
    refine tendsto_nhds_unique ?_ (hx.gap (H.zero.shift_mul t))
    refine (((gauss_cont t).tendsto d).comp h).congr fun i => ?_
    dsimp
    rw [← callPayoff_displacement, hg, gauss_call, gauss_call, ← integral_div]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp
    rw [← max_div_div_right (D i).property.le, zero_div, sub_div,
      mul_div_cancel_right₀ _ (D i).property.ne', div_mul_eq_mul_div]
  refine ⟨he, ?_⟩
  have v := variance_fun_id_gaussianReal (μ := 0) (v := (d ^ 2).toNNReal)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal, ← he] at v
  rw [dist_comm, ← sq_eq_sq₀ dist_nonneg hd, dist_eq_d₂,
    ← integral_sq_displacement]
  simpa only [sub_zero, Real.coe_toNNReal _ (sq_nonneg d)] using v

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K}
variable {Gs : (i : I) → Geo (F.K i)} {G : Geo K}
variable {Xs : I → BTProb} {X : BTProb} {D : I → PosReal} {σ : ULScale I}

section
variable {A : Lab K} {L : GeoUL E σ Gs G} {H : BTProb.Limit F.U D Xs X}
variable {s : ∀ i, Screen (Gs i) (E.seq A i) (Xs i)} {S : Screen G A X}

lemma Views.limit (h : Views L H s S.view) : Limit L H s S where
  scale := h.scale
  view := h.rep
  strong hx := h.strong hx
  normal hx hs := by
    have d := hx.dist (L.zero _)
    simp only [h.scale] at d
    obtain ⟨g, t⟩ := gaussianLimit H dist_nonneg (h.rep hx) d (fun i => (hs i).gaussian)
    exact ⟨t, g⟩

lemma Limit.loss (h : Limit L H s S) {xs} {x : State G A} (hx : L.Rep xs x)
    {t} (ht : 0 ≤ t) :
    Tendsto (fun i => (s i).loss (xs i) (t * D i) / D i) F.U.f (𝓝 (S.loss x t)) := by
  have v : Views L H s S.view := ⟨h.scale, h.view⟩
  simp only [loss_eq_tailedResidual]
  exact v.tendsto_tailed hx (L.zero _) ht

abbrev Rotor (A : Lab K) := Gate (A.prod A) (A.prod A)

abbrev err (g : Rotor A) (x y : State G A) := displacement g (x ⊗ₑ y)

abbrev blade (B : ALab K) : Rotor B.lab := shear B (.id _)

structure Spins (g : Rotor A) (s : Screen G A X) : Prop where
  normal t : s.Normal (anchor G A t)
  bound (x : State G A) (l h : ℝ) {t} (ht : 0 ≤ t) :
    s.loss x (6 * t) ≤
      6 * (err g x (anchor G _ l) + err g (anchor G _ h) x +
        s.loss (anchor G _ l) t + s.loss (anchor G _ h) t)

lemma guard_iff (B : ALab K) (s : Screen G B.lab X) :
    Guard B s ↔ Spins (blade B) s :=
  ⟨fun h => ⟨h.anchor_normal, h.bound⟩, fun h => ⟨h.normal, h.bound⟩⟩

lemma tendsto_temp (t : ℝ) :
    Tendsto (fun i => t * σ.T i / σ.T i) F.U.f (𝓝 t) := by
  simp [fun i => mul_div_cancel_right₀ t (σ.T_pos i).ne']

lemma Limit.spin (k : Limit L H s S) (g : Rotor A) (gs : ∀ i, Rotor (E.seq A i))
    (hg : let c := (E.base A).prod (E.base A); c.Reps c g (fun i => gs i))
    (hs : ∀ i, Spins (gs i) (s i)) : Spins g S where
  normal t := k.normal (L.anchor _ (tendsto_temp t)) (fun i => (hs i).normal _)
  bound x l h t ht := by
    have er {xs ys} {x y : State G A} (hx : L.Rep xs x) (hy : L.Rep ys y) :
        Tendsto (fun i => err (gs i) (xs i) (ys i) / D i) F.U.f (𝓝 (err g x y)) := by
      have d := ((hx.tens hy).pushAt _ g gs hg).dist (hx.tens hy)
      simp only [k.scale] at d
      exact d
    have rl := L.anchor A (tendsto_temp l)
    have rh := L.anchor A (tendsto_temp h)
    obtain ⟨_, rx⟩ := L.exists_rep x
    refine le_of_tendsto_of_tendsto' (k.loss rx (by positivity))
      (((((er rx rl).add (er rh rx)).add (k.loss rl ht)).add (k.loss rh ht)).const_mul 6)
      (fun i => ?_)
    rw [← add_div, ← add_div, ← add_div, ← mul_div_assoc, mul_assoc]
    exact div_le_div_of_nonneg_right
      ((hs i).bound _ _ _ (mul_nonneg ht (D i).property.le)) (D i).property.le

end

lemma Limit.guard_replica {G' : Geo F.kit} {L : GeoUL F.lens σ Gs G'}
    {H : BTProb.Limit F.U D Xs X}
    (R : Replica F) (s : ∀ i, Screen (Gs i) (R.seq i).lab (Xs i))
    (S : Screen G' R.obj.lab X) (k : Limit L H s S)
    (hs : ∀ i, Guard (R.seq i) (s i)) : Guard R.obj S := by
  rw [guard_iff]
  refine k.spin _ (fun i => blade (R.seq i)) (fun x => ?_)
    (fun i => (guard_iff ..).mp (hs i))
  exact Prod.ext rfl
    (R.cls_add (fun i => (x i).2) (fun i => (x i).1)).symm

lemma solid_fixed {U : UFrame I}
    {Gs : I → Geo finiteKit} {G : Geo finiteKit}
    {L : GeoUL U.fixedLens σ Gs G} {H : BTProb.Limit U D Xs X}
    {A : Lab finiteKit} {s : ∀ i, Screen (Gs i) A (Xs i)} {S : Screen G A X}
    (k : Limit L H s S) (hs : ∀ i, (s i).Solid) : S.Solid where
  normal {B} p t := by
    have rep : L.Rep (fun i => readLine (Gs i) p (t * σ.T i)) (readLine G p t) :=
      ((L.anchor B (tendsto_temp t)).tens (L.zero _)).push_const p.coord.symm
    exact k.normal rep (fun i => (hs i).normal ..)
  guard B e := by
    have v : Views L H (fun i => (s i).pull e) (S.pull e).view :=
      ⟨k.scale, fun hx => k.view (hx.push_const e)⟩
    rw [guard_iff]
    exact v.limit.spin _ (fun _ => blade B) (U.reps_fixed _)
      (fun i => (guard_iff ..).mp ((hs i).guard _ _))

public theorem limitTheory : LimitTheory where
  fixed L H scale A s hs := by
    obtain ⟨S, v⟩ := exists_screen (A := A) L H s scale
    have k := v.limit
    exact ⟨S, solid_fixed k hs, k, k.keys⟩
  replica L H scale R s hs := by
    obtain ⟨S, v⟩ := exists_screen (A := R.obj.lab) L H s scale
    have k := v.limit
    exact ⟨S, k.guard_replica _ _ _ hs, k⟩

end OAI.NumberTheory.Langlands.EN.Screen
