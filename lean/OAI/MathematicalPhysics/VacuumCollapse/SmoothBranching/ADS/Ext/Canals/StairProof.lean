module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Stair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig

/-!
# Simple trail steps: proofs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals

set_option autoImplicit false

public section

section
open ZoomCalc AxK Set

variable [Zoom]

private theorem clip (x c : K) {r : K} (hr : 0 ≤ r) :
    ∃ y ∈ uIcc x c, |y-c| ≤ r ∧ ∀ t ∈ uIcc x y, |t-c| < r → y = x := by
  rcases lt_or_ge x (c-r) with h|h
  · refine ⟨_, mem_uIcc_of_le h.le (by linarith), abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [uIcc_of_le h.le]
    exact fun t ht g => by linarith [ht.2, (abs_lt.mp g).1]
  rcases lt_or_ge (c+r) x with g|g
  · refine ⟨_, mem_uIcc_of_ge (by linarith) g.le, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [uIcc_of_ge g.le]
    exact fun t ht h => by linarith [ht.1, (abs_lt.mp h).2]
  exact ⟨x, left_mem_uIcc, abs_le.mpr ⟨by linarith, by linarith⟩, fun _ _ _ => rfl⟩

private theorem slowed {h : K} {U : Set (KV 4)} {a b L : K} {C : ℝ} {f : K → KV 4} :
    h ∈ Set.Ioc 0 1 → 0 < C → 0 < L →
    LiftsOn f (Set.uIcc a b) →
    Set.MapsTo f (Set.uIcc a b) U →
    (∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b, Cart.size (f t - f s) ≤ L * |t - s|) →
    L * |b-a| ≤ K.real C / 3 →
    (∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b,
      Hot h (f s) → Hot h (f t) → L * |t-s| ≤ K.real C * K.sqrt (K.sqrt h) / 10) →
    Trail h U (f a) (f b) C := by
  intro h₁ hC hL hf maps lip hcost short
  have hcp : 0 < K.real C := map_zero K.real ▸ K.real_strictMono hC
  let μ := K.sqrt (K.sqrt h)
  have hp : 0 < μ := K.sqrt_pos.mpr (K.sqrt_pos.mpr h₁.1)
  have cost : K.real (C/3) = K.real C / 3 := by simp [map_ofNat]
  -- Spend a third of the cost on each of three pieces:
  -- an initial and final cold leg, a short middle leg.
  have step {x y} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b)
      (safe : ∀ t ∈ uIcc x y, Hot h (f t) → L * |y-x| ≤ K.real C / 3 * μ) :
      Trail h U (f x) (f y) (C/3) := by
    let p : K → K := fun t => x + t * (y-x)
    have sub := uIcc_subset_uIcc hx hy
    have mp : MapsTo p (Icc 0 1) (uIcc x y) := by
      rw [← segment_eq_uIcc, segment_eq_image_lineMap]
      exact fun t ht => ⟨_, ht, by simp only [AffineMap.lineMap_apply_ring, p]; ring⟩
    have mp' := mp.mono_right sub
    refine .single ⟨by positivity, fun t => f (p t), by simp [p], by simp [p], maps.comp mp',
      hf.comp (.add (.const _) (.mul .id (.const _))) mp', fun s hs t ht => ?_⟩
    rw [cost]
    have H := lip _ (mp' hs) _ (mp' ht)
    rw [show p t - p s = (y-x)*(t-s) by unfold p; ring, abs_mul, ← mul_assoc] at H
    refine ⟨H.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)), fun hot _ => H.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_left (abs_sub_le_of_uIcc_subset_uIcc sub) hL.le).trans hcost
    · rw [mul_right_comm (_ / _) _]
      exact mul_le_mul_of_nonneg_right (safe _ (mp hs) hot) (abs_nonneg _)
  by_cases hh : ∃ c ∈ uIcc a b, Hot h (f c)
  swap
  · exact (step left_mem_uIcc right_mem_uIcc (fun t ht hot => (hh ⟨_, ht, hot⟩).elim)).raise
      (by linarith only [hC])
  obtain ⟨c, hc, hhot⟩ := hh
  let r := (K.real C * μ / 6)/L
  have rp : 0 ≤ r := by unfold r; positivity
  obtain ⟨x, hx₀, xc, left⟩ := clip a c rp
  obtain ⟨y, hy₀, yc, right⟩ := clip b c rp
  have hx := uIcc_subset_uIcc left_mem_uIcc hc hx₀
  have hy := uIcc_subset_uIcc right_mem_uIcc hc hy₀
  have near {t} (ht : t ∈ uIcc a b) (hot : Hot h (f t)) : |t-c| < r := by
    apply (lt_div_iff₀' hL).mpr
    exact (short c hc t ht hhot hot).trans_lt
      (div_lt_div_of_pos_left (mul_pos hcp hp) (by norm_num) (by norm_num))
  rw [uIcc_comm] at right
  refine ((step left_mem_uIcc hx ?_).trans ((step hx hy ?_).trans
    (step hy right_mem_uIcc ?_))).raise (by linarith only)
  · intro t ht hot
    rw [left t ht (near (uIcc_subset_uIcc left_mem_uIcc hx ht) hot), sub_self, abs_zero, mul_zero]
    positivity
  · intro t ht hot
    have d : |y-x| ≤ r+r :=
      (abs_sub_le y c x).trans (add_le_add yc (by rwa [abs_sub_comm]))
    refine (mul_le_mul_of_nonneg_left d hL.le).trans ?_
    unfold r
    rw [mul_add, mul_div_cancel₀ _ hL.ne']
    exact le_of_eq (by ring)
  · intro t ht hot
    rw [right t ht (near (uIcc_subset_uIcc hy right_mem_uIcc ht) hot), sub_self, abs_zero, mul_zero]
    positivity

section
variable [GenericTheory]

private theorem short {h : K} {U : Set (KV 4)} {x y : KV 4} {C : ℝ} :
    h ∈ Set.Ioc 0 1 → 0 < C →
    Cart.size (y - x) ≤ K.real C * K.sqrt (K.sqrt h) →
    (∀ t ∈ Set.Icc (0:K) 1, x + t • (y-x) ∈ U) →
    Trail h U x y C := by
  intro hh hC d m
  refine .single ⟨hC, fun t => x + t • (y-x), by simp, by simp, fun _ ht => m _ ht,
    .add (.const _) (.smul .id (.const _)), fun s _ t _ => ?_⟩
  have p : 0 ≤ K.real C := map_zero K.real ▸ K.real_strictMono.monotone hC.le
  have l : K.sqrt h ≤ 1 := by nlinarith only [hh.2, K.sq_sqrt hh.1.le]
  have l₂ : K.sqrt (K.sqrt h) ≤ 1 := by nlinarith only [l, K.sq_sqrt (K.sqrt_nonneg h)]
  have d₂ := d.trans (mul_le_of_le_one_right p l₂)
  rw [add_sub_add_left_eq_sub, ← sub_smul, Cart.size_smul, mul_comm]
  rw [mul_right_comm (K.real C)]
  exact ⟨mul_le_mul_of_nonneg_right d₂ (abs_nonneg _),
    fun _ _ => mul_le_mul_of_nonneg_right d (abs_nonneg _)⟩

end

private theorem small {h : K} (hh : h ∈ Ioc 0 0.0001) :
    h ∈ Ioc 0 1 ∧ K.sqrt h ≤ K.sqrt (K.sqrt h) / 10 := by
  have z : K.sqrt h ≤ 0.01 := by nlinarith only [K.sq_sqrt hh.1.le, hh.2]
  refine ⟨⟨hh.1, hh.2.trans (by norm_num)⟩, ?_⟩
  have p := K.sqrt_nonneg (K.sqrt h)
  have eqn := K.sq_sqrt (K.sqrt_nonneg h)
  have l : K.sqrt (K.sqrt h) ≤ 0.1 := by nlinarith only [eqn, z]
  nlinarith only [eqn, l, p]

private theorem ray {n : KV 3} (hn : n ⬝ᵥ n = 1) (t : K) {r : K} (hr : 0 ≤ r) :
    srad (ktx t (r • n)) = r := by
  rw [srad, ksp_ktx, smul_dotProduct, dotProduct_smul, hn, smul_eq_mul, smul_eq_mul, mul_one,
    ← sq, K.sqrt_sq hr]

private theorem ray_bound {n : KV 3} (hn : n ⬝ᵥ n = 1) (i) : |n i| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, one_pow, sq_abs, ← hn, sq]
  exact Finset.single_le_sum (f:=fun j => n j * n j) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

section
variable [GenericTheory]

private theorem radial {h : K} {U : Set (KV 4)} {a b t : K} {n : KV 3} :
    h ∈ Set.Ioc 0 0.0001 → a ∈ Set.Icc 1 5 → b ∈ Set.Icc 1 5 →
    n ⬝ᵥ n = 1 → (∀ r ∈ Set.uIcc a b, ktx t (r • n) ∈ U) →
    Trail h U (ktx t (a • n)) (ktx t (b • n)) 100 := by
  intro hh ha hb hn m
  have bound {s} (hs : s ∈ uIcc a b) (hot : Hot h (ktx t (s • n))) : |s-3| ≤ 2*K.sqrt h := by
    have p := zero_le_one.trans ((le_min ha.1 hb.1).trans hs.1)
    rw [Hot, ray hn _ p] at hot
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hot
  refine slowed (f:=fun r => ktx t (r • n)) (small hh).1 (by norm_num)
    zero_lt_one (.pi ?_) (fun _ hs => m _ hs) ?_ ?_ ?_
  · intro i
    cases i using Fin.cases with
    | zero => exact .const t
    | succ i => exact LiftsOn.id.mul (.const (n i))
  · intro s _ r _
    rw [one_mul]
    refine Cart.size_le_iff.mpr ⟨abs_nonneg _, ?_⟩
    rintro ⟨i, _⟩
    cases i using Fin.cases with
    | zero => change |t-t| ≤ _; simp
    | succ i =>
      change |r*n i-s*n i| ≤ _
      rw [← sub_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (ray_bound hn i)
  · rw [one_mul, map_ofNat, abs_le]
    rcases ha with ⟨_, _⟩; rcases hb with ⟨_, _⟩; constructor <;> linarith
  · intro s hs r hr h₁ h₂
    rw [one_mul, map_ofNat]
    refine (abs_sub_le r 3 s).trans ?_
    rw [abs_sub_comm 3]
    linarith only [bound hs h₁, bound hr h₂, (small hh).2, K.sqrt_nonneg h]
end

private theorem unit_lip (z a b : K) (i : Fin 3) : |unit z a i - unit z b i| ≤ |a-b| := by
  have prod {c : K} (hc : |c| ≤ 1) : |a.cos*c - b.cos*c| ≤ |a-b| := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans (K.abs_cos_sub_cos_le a b)
  fin_cases i
  · exact prod (K.abs_cos_le_one z)
  · exact prod (K.abs_sin_le_one z)
  · exact K.abs_sin_sub_sin_le a b

private theorem height (t z r y : K) :
    polar (vec4 t z r y) 3 = r*K.sin y := rfl

section
variable [AxK.Theory] [GenericTheory]

private theorem meridian {h : K} {U : Set (KV 4)} {a b t r z : K} :
    h ∈ Set.Ioc 0 0.0001 → r ∈ Set.Icc 1 5 →
    |a| ≤ K.pi/2 → |b| ≤ K.pi/2 →
    (∀ y ∈ Set.uIcc a b, polar (vec4 t z r y) ∈ U) →
    Trail h U (polar (vec4 t z r a)) (polar (vec4 t z r b)) 100 := by
  intro hh hr ha hb m
  let f y := polar (vec4 t z r y)
  have rp : 0 ≤ r := zero_le_one.trans hr.1
  have bound {y} (hy : y ∈ uIcc a b) (hot : Hot h (f y)) : |y| ≤ 4 * K.sqrt h := by
    have vert : |f y 3| ≤ 2*K.sqrt h := (le_add_of_nonneg_left (abs_nonneg _)).trans hot
    unfold f at vert
    rw [height, abs_mul, abs_of_nonneg rp] at vert
    have l : |y| ≤ K.pi / 2 :=
      abs_le.mpr ⟨(le_min (abs_le.mp ha).1 (abs_le.mp hb).1).trans hy.1,
        hy.2.trans (max_le (abs_le.mp ha).2 (abs_le.mp hb).2)⟩
    have v : |K.sin y| ≤ 2*K.sqrt h :=
      (le_mul_of_one_le_left (abs_nonneg _) hr.1).trans vert
    linarith only [K.abs_le_two_abs_sin l, v]
  refine slowed (f:=f) (L:=5) (small hh).1 (by norm_num)
    (by norm_num) ?_ (fun _ hy => m _ hy) ?_ ?_ ?_
  · refine LiftsOn.comp (f:=fun y => vec4 t z r y) ⟨_, AxK.model_polar⟩ (.pi ?_) (mapsTo_univ _ _)
    intro i
    fin_cases i
    · exact .const t
    · exact .const z
    · exact .const r
    · exact .id
  · intro s _ y _
    refine Cart.size_le_iff.mpr ⟨by positivity, ?_⟩
    rintro ⟨i, _⟩
    cases i using Fin.cases with
    | zero =>
      change |t-t| ≤ _
      rw [sub_self, abs_zero]
      positivity
    | succ i =>
      change |r*unit z y i - r*unit z s i| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg rp]
      exact mul_le_mul hr.2 (unit_lip z y s i) (abs_nonneg _) (by norm_num)
  · have l : K.pi ≤ 4 := by
      simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
    rw [map_ofNat]; linarith only [abs_sub b a, ha, hb, l]
  · intro s hs y hy h₁ h₂
    rw [map_ofNat]
    linarith only [abs_sub y s, bound hs h₁, bound hy h₂, (small hh).2, K.sqrt_nonneg h]

end

private theorem sin_mono {a b : K} (ha : -(K.pi/2) ≤ a) (hb : b ≤ K.pi/2)
    (hab : a ≤ b) : K.sin a ≤ K.sin b := by
  have p := Reads.pi_const.div (.ofNat 2) two_ne_zero
  have ar := p.neg.max ((Reads.rep a).min p)
  rw [min_eq_left (hab.trans hb), max_eq_right ha] at ar
  have br := ar.max ((Reads.rep b).min p)
  rw [min_eq_left hb, max_eq_right hab] at br
  exact ar.sin.le br.sin (.of_forall (Real.sin_le_sin_of_le_of_le_pi_div_two
    (le_max_left ..) (max_le (max_le (neg_le_self (by positivity)) (min_le_right ..))
      (min_le_right ..)) (le_max_left ..)))

private theorem height_mono (t z r : K) {a b : K} (ha : |a| ≤ K.pi/2) (hb : b ∈ uIcc a 0) :
    |polar (vec4 t z r b) 3| ≤ |polar (vec4 t z r a) 3| := by
  rw [height, height, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg _)
  have p := K.pi_pos
  rcases mem_uIcc.mp hb with ⟨l, u⟩ | ⟨l, u⟩
  · have lb := (abs_le.mp ha).1
    have h₁ := sin_mono lb (by linarith) l
    have h₂ := sin_mono (lb.trans l) (by linarith) u
    rw [K.sin_zero] at h₂
    exact ⟨(neg_abs_le _).trans h₁, h₂.trans (abs_nonneg _)⟩
  · have ub := (abs_le.mp ha).2
    have h₁ := sin_mono (by linarith) (u.trans ub) l
    have h₂ := sin_mono (by linarith) ub u
    rw [K.sin_zero] at h₁
    exact ⟨(neg_nonpos.mpr (abs_nonneg _)).trans h₁, h₂.trans (le_abs_self _)⟩

private theorem represent [AxK.Theory] (x : KV 4) :
    ∃ t z a : K, |a| ≤ K.pi/2 ∧ polar (vec4 t z (srad x) a) = x := by
  rcases (cylrad_nonneg x).eq_or_lt with h | h
  swap
  · obtain ⟨q, hq, rfl⟩ := exists_polar h
    refine ⟨q 0, q 1, q 3, hq.2.le, ?_⟩
    rw [srad_polar hq, show vec4 (q 0) (q 1) (q 2) (q 3) = q by ext i; fin_cases i <;> rfl]
  have e := cylrad_sq x
  rw [← h] at e
  have x₁ : x 1 = 0 := by nlinarith only [e, sq_nonneg (x 2)]
  have x₂ : x 2 = 0 := by nlinarith only [e, sq_nonneg (x 1)]
  have e₃ : x 3 ^ 2 = srad x ^ 2 := by rw [srad_sq' x, ← h]; ring
  have p : 0 ≤ K.pi/2 := by linarith [K.pi_pos]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e₃ with z|z
  · refine ⟨x 0, 0, K.pi/2, (abs_of_nonneg p).le, ?_⟩
    rw [polar_eq]
    ext i; fin_cases i <;> simp [x₁, x₂, z]
  · refine ⟨x 0, 0, -(K.pi/2), by rw [abs_neg, abs_of_nonneg p], ?_⟩
    rw [polar_eq]
    ext i; fin_cases i <;> simp [x₁, x₂, z]

omit [Zoom] in
theorem stairTheory [AxK.Theory] [GenericTheory] : StairTheory where
  trail := slowed
  trail_short := short
  trail_radial := radial
  trail_latitude := meridian
  trail_equator := by
    intro _ _ _ x hh hr stackU
    obtain ⟨t, z, a, ha, eqn⟩ := represent x
    let f y := polar (vec4 t z (srad x) y)
    have rad (y) : srad (f y) = srad x :=
      ray (dot_unit _ _) _ (srad_nonneg x)
    refine ⟨f 0, by simp [f, height], rad _, ?_⟩
    conv => arg 3; rw [← eqn]
    refine meridian hh hr ha (by rw [abs_zero]; linarith [K.pi_pos]) ?_
    intro b hb
    have l := height_mono t z (srad x) ha hb
    rw [eqn] at l
    exact stackU ⟨rad _, l⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Canals.stairTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals
