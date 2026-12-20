module
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Fan

open Metric Set MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace ENNReal


private def area : ℝ := volume.real (ball (0 : Plane) 1)
private def vol : ℝ := volume.real (ball (0 : E) 1)

private lemma area_nonneg : 0 ≤ area := measureReal_nonneg

private lemma vol_pos : 0 < vol :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

private lemma slice_bound {l r : ℝ} (h : l ≤ r) :
    volume {x : Plane | ‖x‖^2 ∈ Ico l r} ≤ ENNReal.ofReal ((r-l)*area) := by
  let b (t : ℝ) := ball (0 : Plane) (Real.sqrt t)
  rw [show {x : Plane | ‖x‖^2 ∈ Ico l r} = b r \ b l from by
    ext x; simp [b, Real.lt_sqrt (norm_nonneg _), and_comm]]
  have sub : b l ⊆ b r := ball_subset_ball (Real.sqrt_le_sqrt h)
  have f (t : ℝ) : volume.real (b t) = max t 0 * area := by
    rw [measureReal_def, Measure.addHaar_ball volume _ (Real.sqrt_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,
      Real.sq_sqrt']; rfl
  have fin : volume (b r \ b l) < ∞ :=
    (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  rw [← ENNReal.ofReal_toReal fin.ne]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def, measureReal_sdiff sub measurableSet_ball measure_ball_lt_top.ne,
    f, f, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ area_nonneg
  cases max_choice r 0 <;> linarith [le_max_left l 0, le_max_right l 0]

open scoped InnerProductSpace in
private lemma split_axis (e : E) (he : ‖e‖ = 1) :
    ∃ f : ℝ × Plane → E, MeasurePreserving f volume volume ∧
      (∀ t y, ⟪e, f (t,y)⟫ = t) ∧
      ∀ t y, ‖f (t,y)‖^2 = t^2 + ‖y‖^2 := by
  let X := WithLp 2 (ℝ × Plane)
  have dim : Module.finrank ℝ X = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
    simp [Plane, Module.finrank_prod]
  let g : X ≃ₗᵢ[ℝ] E := ((stdOrthonormalBasis ℝ X).reindex (finCongr dim)).repr
  let v : X := WithLp.toLp 2 (1,0)
  have hv : ‖g v‖ = ‖e‖ := by simp [v, X, he]
  let k := g.trans (ℝ ∙ (g v - e))ᗮ.reflection
  have hk : k v = e := Submodule.reflection_sub hv
  refine ⟨_, k.measurePreserving.comp (WithLp.volume_preserving_toLp _ _), ?_, ?_⟩
  · intro t y
    rw [← hk, Function.comp_apply, k.inner_map_map]
    simp [v,X]
  · intro t y
    rw [Function.comp_apply, k.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    simp

private lemma slab_bound (e : E) (he : ‖e‖ = 1) {a b l r : ℝ} (hl : l ≤ r) :
    volume {x | ⟪e,x⟫ ∈ Icc a b ∧ ‖x‖^2 ∈ Ico l r} ≤ ENNReal.ofReal ((r-l)*area*(b-a)) := by
  obtain ⟨f,hf,heq,hn⟩ := split_axis e he
  have meas : MeasurableSet {x | ⟪e,x⟫ ∈ Icc a b ∧ ‖x‖^2 ∈ Ico l r} :=
    (measurableSet_Icc.preimage (by fun_prop)).inter (measurableSet_Ico.preimage (by fun_prop))
  rw [← hf.measure_preimage meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (meas.preimage hf.measurable)]
  calc
    _ ≤ ∫⁻ t, (Icc a b).indicator (fun _ => ENNReal.ofReal ((r-l)*area)) t := by
      apply lintegral_mono
      intro t
      dsimp only
      by_cases h : t ∈ Icc a b
      · rw [indicator_of_mem h, show r-l = (r-t^2) - (l-t^2) by ring]
        refine (measure_mono ?_).trans (slice_bound (by linarith))
        intro y hy
        have hz := hy.2
        rw [hn] at hz
        constructor <;> linarith [hz.1,hz.2]
      · rw [indicator_of_notMem h]
        refine (measure_mono ?_).trans (le_of_eq measure_empty)
        intro y hy
        exact False.elim (h (by simpa only [heq] using hy.1))
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hl) area_nonneg)]

private lemma slab_count {I : Type} [Finite I] (p : I → E)
    {u v : ℝ} (hu : u ∈ Ioc (0:ℝ) (1/100)) (hv : u ≤ v)
    (unit : ∀ i, ‖p i‖ = 1) (sep : Pairwise fun i j => u ≤ dist (p i) (p j))
    (e : E) (he : ‖e‖ = 1) (c : ℝ) (hits : ∀ i, |⟪e,p i⟫ - c| ≤ 12*v) :
    (Nat.card I : ℝ) * u^2 ≤ (832*area/vol)*v := by
  obtain ⟨hu,hu1⟩ := hu
  have hv0 := hu.trans_le hv
  let := Fintype.ofFinite I
  have hs : (⋃ i, ball (p i) (u/2)) ⊆ {x | ⟪e,x⟫ ∈ Icc (c-13*v) (c+13*v) ∧
      ‖x‖^2 ∈ Ico (1-2*u) (1+2*u)} := by
    refine iUnion_subset fun i x hx => ?_
    rw [mem_ball, dist_eq_norm] at hx
    constructor
    · have h := abs_real_inner_le_norm e (x - p i)
      rw [he, inner_sub_right] at h
      constructor <;> linarith [abs_le.mp h, abs_le.mp (hits i)]
    · have h := (abs_norm_sub_norm_le x (p i)).trans_lt hx
      rw [unit] at h
      obtain ⟨hl,hr⟩ := abs_lt.mp h
      constructor
      · linarith [sq_nonneg (‖x‖-1)]
      · have hz : ‖x‖^2 ≤ (1 + u/2)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
        linarith [mul_le_mul_of_nonneg_left hu1 hu.le]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hs).trans (slab_bound e he (by linarith)))
  rw [show c+13*v-(c-13*v) = 26*v by ring, show 1+2*u-(1-2*u) = 4*u by ring] at h
  rw [← measureReal_def, measureReal_iUnion_fintype
      (fun _ _ h => ball_disjoint_ball ((add_halves u).le.trans (sep h)))
      (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne),
    ENNReal.toReal_ofReal (by have := area_nonneg; positivity)] at h
  have b (x : E) : volume.real (ball x (u/2)) = (u/2)^3 * vol := by
    rw [measureReal_def, Measure.addHaar_ball volume x (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      show Module.finrank ℝ E = 3 from finrank_euclideanSpace_fin]; rfl
  simp only [b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [Nat.card_eq_fintype_card, div_mul_eq_mul_div, le_div_iff₀ vol_pos,
    ← mul_le_mul_iff_left₀ hu]
  linarith

private lemma sphere_net {u : ℝ} (hu : u ∈ Ioc (0:ℝ) (1/100)) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ)*u^2 ∈ Icc (1/4) 1 ∧ ∃ p : Fin n → E,
      (∀ i, ‖p i‖ = 1) ∧ Pairwise fun i j => u ≤ dist (p i) (p j) := by
  obtain ⟨hu,hu1⟩ := hu
  let m := ⌈(1/2) / u⌉₊
  have ml : 1/2 ≤ m*u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have mr : m*u < 1/2 + u := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (show 0 ≤ (1/2)/u from by positivity)) hu
    rwa [add_mul, div_mul_cancel₀ _ hu.ne', one_mul] at h
  let x := fun (i : Fin m) => (i.val : ℝ)*u
  have hx (i) : x i ^ 2 ≤ (1/2)^2 := by
    have h : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
    refine pow_le_pow_left₀ (by unfold x; positivity) ?_ _
    unfold x; linarith [mul_le_mul_of_nonneg_right h hu.le]
  have gap {i j : Fin m} (h : i ≠ j) : u ≤ |x i - x j| := by
    rw [show x i - x j = ((i.val:ℝ)-j.val)*u by unfold x; ring, abs_mul, abs_of_pos hu]
    apply le_mul_of_one_le_left hu.le
    have : (1:ℤ) ≤ |(i.val:ℤ)-j.val| := by rw [le_abs]; omega
    exact_mod_cast this
  let e : Fin (m*m) ≃ Fin m × Fin m := finProdFinEquiv.symm
  let p : Fin (m*m) → E := fun i =>
    !₂[x (e i).1, x (e i).2, Real.sqrt (1 - x (e i).1 ^2 - x (e i).2 ^2)]
  refine ⟨m*m, by unfold m; positivity, ?_, p, ?_, ?_⟩
  · rw [Nat.cast_mul, ← sq, ← mul_pow]
    constructor
    · rw [show (1:ℝ)/4 = (1/2)^2 by norm_num]
      exact pow_le_pow_left₀ (by norm_num) ml _
    · exact pow_le_one₀ (by positivity) (by linarith)
  · intro i
    have h : ‖p i‖^2 = 1^2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, p,
        Real.sq_sqrt (show 0 ≤ 1 - x (e i).1 ^2 - x (e i).2 ^2 from by
          linarith [hx (e i).1, hx (e i).2])]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h
  intro i j h
  rw [dist_eq_norm]
  by_cases h1 : (e i).1 = (e j).1
  · have h2 : (e i).2 ≠ (e j).2 := fun h' => h (e.injective (Prod.ext h1 h'))
    exact le_trans (gap h2) (PiLp.norm_apply_le (p i - p j) 1)
  · exact le_trans (gap h1) (PiLp.norm_apply_le (p i - p j) 0)

private lemma exists_tilt (p : E) (hp : ‖p‖ = 1) :
    ∃ ι : Tilt, slanted ι ∧ ∀ q, 2*⟪z ι,q⟫ = ⟪p,q.snd⟫ - Real.sqrt 3 * q.fst := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let f : Plane → Base := fun x => WithLp.toLp 2
    ((x 1 - Real.sqrt 3 * x 0)/2, ((x 0 + Real.sqrt 3 * x 1)/2) • p)
  have ha (x y) : f (x+y) = f x + f y := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp [f]; ring
    · simp [f, ← add_smul]; congr 1; ring
  have hm (c : ℝ) (x) : f (c • x) = c • f x := by
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp [f]; ring
    · simp [f, smul_smul]; congr 1; ring
  have hn (x) : ‖f x‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq x]
    simp [f, Fin.sum_univ_succ, norm_smul, hp, div_pow]
    linear_combination ((x 0)^2 + (x 1)^2) / 4 * hs
  let ι : Tilt := ⟨⟨⟨f,ha⟩,hm⟩,hn⟩
  refine ⟨ι, ?_, ?_⟩
  · change WithLp.toLp 2 (1,0) = (1/2 : ℝ) • f rad - (Real.sqrt 3/2) • f zen
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp [f, zen, rad]; linarith
    · simp [f, zen, rad, smul_smul, ← sub_smul]
      rw [mul_comm, sub_self, zero_smul]
  · intro q
    change 2*⟪f zen,q⟫ = _
    simp [f, zen, real_inner_smul_left]; ring

private lemma hit (A : Ap) (p : E) (hp : ‖p‖ = 1) (ι : Tilt) (hi : slanted ι)
    (q : Base) (he : 2*⟪z ι,q⟫ = ⟪p,q.snd⟫ - Real.sqrt 3 * q.fst)
    (hq : q ∈ A.wedge ι) :
    0 < ‖q.snd‖ ∧
    |⟪‖q.snd‖⁻¹ • q.snd,p⟫ - Real.sqrt 3 * q.fst / ‖q.snd‖| ≤ 12*A.v := by
  have hx := A.fst_pos hi hq
  have h : |⟪p,q.snd⟫ - Real.sqrt 3 * q.fst| ≤ 12*A.v * q.fst := by
    rw [← he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [A.abs_z_lt hq, mul_le_mul_of_nonneg_left (A.r_lt hi hq).le A.v_pos.le]
  have hc := (le_abs_self _).trans (abs_real_inner_le_norm p q.snd)
  rw [hp] at hc
  have hs : 3/2 ≤ Real.sqrt 3 := by rw [Real.le_sqrt]; all_goals norm_num
  have le : q.fst ≤ ‖q.snd‖ := by
    linarith [abs_le.mp h, mul_le_mul_of_nonneg_right hs hx.le,
      mul_le_mul_of_nonneg_right A.v_le hx.le]
  have pos := hx.trans_le le
  refine ⟨pos, ?_⟩
  rw [real_inner_smul_left, real_inner_comm, ← div_eq_inv_mul, ← sub_div, abs_div,
    abs_of_pos pos, div_le_iff₀ pos]
  exact h.trans (mul_le_mul_of_nonneg_left le (by have := A.v_pos; positivity))

/-- One grid works simultaneously for all apertures of size ≥ u. -/
theorem exists_grid :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u ∈ Ioc (0:ℝ) (1/100), ∃ g : Grid,
      (g.n:ℝ) ≤ C / u^2 ∧ ∀ A : Ap, u ≤ A.v → g.Fits C A := by
  let C := max 1 (4 * (832*area/vol))
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C,hc,fun u hu => ?_⟩
  obtain ⟨n,hn,hn',p,hp,sep⟩ := sphere_net hu
  choose ι hi he using fun i => exists_tilt (p i) (hp i)
  have pos := sq_pos_of_pos hu.1
  refine ⟨⟨n,hn,ι,hi⟩, (le_div_iff₀ pos).mpr (hn'.2.trans hc), fun A hv q => ?_⟩
  let I := {i // q ∈ A.wedge (ι i)}
  change (Nat.card I : ℝ) ≤ n * (C * A.v)
  have cv : 0 ≤ C * A.v := mul_nonneg (zero_le_one.trans hc) A.v_pos.le
  cases isEmpty_or_nonempty I with
  | inl h =>
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact mul_nonneg (by positivity) cv
  | inr h =>
    obtain ⟨i₀⟩ := h
    have good (i : I) := hit A _ (hp i) _ (hi i) q (he i q) i.property
    apply (mul_le_mul_iff_left₀ pos).mp
    apply (slab_count (fun i : I => p i) hu hv (fun i => hp i)
      (fun _ _ h => sep (mt Subtype.ext h))
      (‖q.snd‖⁻¹ • q.snd)
      (by simp [norm_smul, inv_mul_cancel₀ (good i₀).1.ne'])
      _ (fun i => (good i).2)).trans
    have hc2 : 4 * (832*area/vol) ≤ C := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_right hc2 A.v_pos.le,
      mul_le_mul_of_nonneg_right hn'.1 cv]

end OAI.NumberTheory.BSD.RADCOM.Fan
