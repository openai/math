module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTimeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Local price tags for the Jacobi construction

We need bounds up to subpower losses (`puff`) on operators and fields. All
actual quantitative estimates can tolerate subpower losses. With this much
slack it suffices to use the very weak localization provided by
`Deep`, with no further quantitative window decay. We can essentially
work as if estimates on whole galaxies were global estimates.

`Bay i w x a`: on the galaxy of `i`, the field x has Sobolev cost (`w`)
at most M^a on unit tiles. In addition we require a global bound to keep
multiple operations cheap; only polynomial, and for **the same** Sobolev
order so it's easy to handle even in finite-regularity situations.

* Operations, monotonicity and interpolation.
* Stability under operators preserving locality.
* Pasting from local fields by bandlimited windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll

open Ultra Micro RM

variable [Request] [Design] [Scene] {I J : Type}

/-! ## Prices -/

theorem puff_M {a b : ℝ} (h : a ≤ b) : M ^ b ≲[puff] M ^ a := by price [h]

theorem huge_M : Huge 0 M⁻¹ := by
  intro x hx; obtain ⟨a, ha⟩ := std_zero_iff.mp hx; price [ha]

theorem huge_m : Huge 0 m⁻¹ := by
  intro x hx; obtain ⟨a, ha⟩ := std_zero_iff.mp hx; price [ha]

theorem mist_coarse : mist ≤ coarse := by
  apply (huge_M.poly_le_iff (Budget.poly_powers _ _)).mpr
  apply Budget.Bound.trans _ huge_m.same_poly.1
  price []

theorem puff_coarse : puff ≤ coarse := (Budget.subpow_le_poly _ _).trans mist_coarse

theorem mist_M (a : ℝ) : M ^ a ≐[mist] 1 := by
  have e : ∀ [Moment], M⁻¹ ^ (-a) = M ^ a := by
    intro; rw [Real.inv_rpow M_pos.le, Real.rpow_neg M_pos.le, inv_inv]
  simpa only [e] using huge_M.same_poly_rpow (.const (-a))

theorem coarse_M (a : ℝ) : M ^ a ≲[coarse] 1 := (mist_M a).1.mono mist_coarse
theorem coarse_M' (a : ℝ) : 1 ≲[coarse] M ^ a := (mist_M a).2.mono mist_coarse

theorem puff_d [Sparse] : d⁻¹ ≲[puff] 1 := by
  refine puff.bound_one.mpr <| huge_M.subpow_ok_iff.mpr ?_
  intro ε he hp; obtain ⟨a, ha⟩ := std_zero_iff.mp he; price [hp, ha]

theorem wide_puff [Sparse] [PaneAPI] (i : HPane) : Nat.cast (wideSet i).card ≲[puff] 1 := by
  have h : Nat.cast (wideSet i).card ≲ 4 * d⁻¹ + 1 :=
    .of_le (.of_forall (Nat.cast_nonneg _)) (.of_forall <| mark_count _ (inv_nonneg.mpr d_pos.le))
  price [puff_d, h]

theorem count_coarse [GalaxyAPI] (s : [UIdx] → Finset Pane) :
    Nat.cast s.card ≲[coarse] 1 := by
  apply Budget.Bound.trans _ paneCount_coarse
  apply coarse.of_bound
  apply Bound.of_le (.of_forall (Nat.cast_nonneg _))
  exact .of_forall <| Nat.cast_le.mpr (s.card_le_univ.trans_eq (Fintype.card_fin _))

section

variable {w : Hy (Wt I)} {x : Hy (Arr I)}

theorem tiny_ball (h : RBall coarse.Little w x 1) (a : ℝ) : OBall puff w x (M ^ a) := by
  refine RBall.iff.mpr ⟨h.fits, ?_⟩
  price [h.norm, coarse_M' a]

end

/-! ## Galaxy summation -/

section

variable {w : Hy (Wt I)} {α : Hy Type} [∀ [UIdx], Nonempty α]
variable {s : [UIdx] → Finset α} {x : [UIdx] → α → Arr I}
variable {R : Hy ℝ → Hy ℝ → Prop} {g : Budget} [GRel R g] {A C : Hy ℝ}

omit [Request] [Design] [Scene]

theorem ball_sum (hc : Nat.cast s.card ≲[g] C)
    (hx : ∀ j : [UIdx] → α, Ev (j ∈ s) → RBall R w (x j) A) :
    RBall R w (∑ j ∈ s, x j) (C * A) := by
  obtain ⟨t, ht, _, h⟩ := (wg_evValid w).uniform_const (· ∈ s) x A hx
  refine ⟨_, ?_, GRel.mul_right hc ht⟩
  exact h.mono fun h => show Ball _ _ _ from by simpa using Ball.sum h

theorem ball_sum₁ (hc : Nat.cast s.card ≲[g] 1)
    (hx : ∀ j : [UIdx] → α, Ev (j ∈ s) → RBall R w (x j) A) :
    RBall R w (∑ j ∈ s, x j) A := by simpa only [one_mul] using ball_sum hc hx

end

section

variable [Sparse] [GalaxyAPI] [PaneAPI]

theorem galaxy_sum (i : HPane) {w : Hy (Wt I)} {x : [UIdx] → Pane → Arr I} {a : ℝ}
    (near : ∀ j : HPane, Galaxy i j → OBall puff w (x j) (M ^ a))
    (far : ∀ j : HPane, ¬ Galaxy i j → RBall coarse.Little w (x j) 1) :
    OBall puff w (∑ j, x j) (M ^ a) := by
  have h : OBall puff w (∑ j ∈ wideSet i, x j) (M ^ a) := by
    refine ball_sum₁ (wide_puff i) fun j _ => ?_
    by_cases hj : Galaxy i j
    · exact near j hj
    · exact tiny_ball (far j hj) a
  have k : OBall puff w (∑ j ∈ (wideSet i)ᶜ, x j) (M ^ a) := by
    refine tiny_ball (ball_sum₁ (count_coarse _) fun j hj => far j fun g => ?_) a
    obtain ⟨_, h₁, h₂⟩ := (hj.and g.wide).exists_point
    exact Finset.mem_compl.mp h₁ h₂
  exact (h.add k).congr (.of_forall (Finset.sum_add_sum_compl _ _))

end

/-! ## Local price tag -/

/-- On the galaxy of i, all unit tiles cost M^a (up to subpower losses).
In addition we have a global polynomial bound in the same Sobolev norm. -/
structure Bay (i : HPane) (w : Hy (Wt (CIdx × I))) (x : Hy (CField I)) (a : ℝ) : Prop where
  world : OBall coarse w x 1
  cost (j : HPane) : Galaxy i j → OBall puff w (tile j x) (M ^ a)

variable {w z : Hy (Wt (CIdx × I))} {i j : HPane}
variable {x y : Hy (CField I)} {a b : ℝ}

namespace Bay

theorem fits (h : Bay i w x a) : Ev (Fits w x) := h.world.fits

theorem congr (h : Bay i w x a) (e : Ev (x = y)) : Bay i w y a where
  world := h.world.congr e
  cost k hk := (h.cost k hk).congr (e.mono fun e => by rw [e])

theorem move (h : Bay i w x a) (g : Galaxy i j) : Bay j w x a :=
  ⟨h.world, fun k hk => h.cost k (g.trans hk)⟩

theorem pay (h : Bay i w x a) (l : b ≤ a) : Bay i w x b :=
  ⟨h.world, fun k hk => (h.cost k hk).trans (puff_M l)⟩

theorem lower (h : Bay i w x a) (l : Ev (z ≤ w)) : Bay i z x a := by
  have g (b : Budget) (k : Hy (CIdx × I)) : z k ≲[b] w k :=
    b.of_bound (.of_le (.of_forall (z.pos k).le) (l.mono fun l => l k))
  exact ⟨h.world.wmono (g _), fun k hk => (h.cost k hk).wmono (g _)⟩

theorem zero : Bay i w 0 a :=
  ⟨.zero, fun _ _ => by simp only [map_zero]; exact .zero⟩

theorem add (h : Bay i w x a) (g : Bay i w y a) : Bay i w (x + y) a :=
  ⟨h.world.add g.world, fun k hk => ((h.cost k hk).add (g.cost k hk)).congr <|
    .of_forall (map_add ..).symm⟩

theorem neg (h : Bay i w x a) : Bay i w (-x) a :=
  ⟨h.world.neg, fun k hk => (h.cost k hk).neg.congr <| .of_forall (map_neg ..).symm⟩

theorem sub (h : Bay i w x a) (g : Bay i w y a) : Bay i w (x - y) a := by
  simp only [sub_eq_add_neg]; exact h.add g.neg

theorem smul (h : Bay i w x a) {c : Hy ℂ} (hc : ‖c‖ ≲[puff] M ^ b) :
    Bay i w (c • x) (b + a) where
  world := (h.world.smul ((hc.mono puff_coarse).trans (coarse_M b))).trans_base (by simp; exact .rfl)
  cost k hk := by
    apply RBall.congr _ (.of_forall (map_smul ..).symm)
    exact ((h.cost k hk).smul hc).trans_base (.of_ev_eq (.of_forall (Real.rpow_add M_pos _ _).symm))

theorem sum {α : Hy Type} [∀ [UIdx], Nonempty α] {s : [UIdx] → Finset α}
    {x : [UIdx] → α → CField I}
    (hc : Nat.cast s.card ≲[puff] M ^ b)
    (hx : ∀ j : [UIdx] → α, Ev (j ∈ s) → Bay i w (x j) a) :
    Bay i w (∑ j ∈ s, x j) (b + a) where
  world := ball_sum₁ ((hc.mono puff_coarse).trans (coarse_M b)) fun j hj => (hx j hj).world
  cost k hk := by
    simp only [map_sum]
    exact (ball_sum hc fun j hj => (hx j hj).cost k hk).trans_base
      (.of_ev_eq (.of_forall (Real.rpow_add M_pos _ _).symm))

end Bay

/-! ## Lane weights -/

variable {l l' : Lane} {s t : ℝ}

theorem Bay.lowerF (h : Bay i (full s) x a) (p : t ≤ s) : Bay i (full t) x a :=
  h.lower (.of_forall (Lane.F.wt_mono p))

theorem Bay.lowerT (h : Bay i (temp s) x a) (p : t ≤ s) : Bay i (temp t) x a :=
  h.lower (.of_forall (Lane.T.wt_mono p))

theorem Bay.temp (h : Bay i (full s) x a) (p : 0 ≤ s) : Bay i (temp s) x a :=
  h.lower (.of_forall (temp_le_full p))

/-! ## Mapping properties -/

section

variable [GalaxyAPI] [RoughAPI] [Fintype I] {g : Budget} {A : Hy ℝ}

theorem omb_tile (g : Budget) (j : HPane) :
    OMB g (l.wt s) (l.wt s) (tile (I := I) j) 1 :=
  (Coeff.rough_scalarOp (coeff_tileFn g j)).shift.omb (by simp)

theorem ball_tile (j : HPane) (hx : OBall g (l.wt s) x A) :
    OBall g (l.wt s) (tile j x) A := by
  simpa only [one_mul] using (omb_tile g j).ap hx

theorem omb_pane (g : Budget) (j : HPane) :
    OMB g (l.wt s) (l.wt s) (pane (I := I) j) 1 :=
  (Coeff.rough_scalarOp (coeff_paneFn g j)).shift.omb (by simp)

theorem ball_pane (j : HPane) (hx : OBall g (l.wt s) x A) :
    OBall g (l.wt s) (pane j x) A := by
  simpa only [one_mul] using (omb_pane g j).ap hx

theorem bay_of_ball (hx : OBall puff (l.wt s) x (M ^ a)) : Bay i (l.wt s) x a :=
  ⟨(hx.mono puff_coarse).trans (coarse_M _), fun j _ => ball_tile j hx⟩

variable [Sparse] [PaneAPI] [Fintype J] {T : Hy (COp I J)}

/-- Bay is preserved by deep operators.
The order at which we measure DeepLane can be arbitrarily shifted;
here we only use the two specified weights. -/
theorem Bay.ap (hx : Bay i (l.wt s) x a) (dT : DeepLane l l' T)
    (hT : OMB puff (l.wt s) (l'.wt t) T (M ^ b)) :
    Bay i (l'.wt t) (T x) (b + a) where
  world := by
    simpa only [one_mul] using ((hT.mono puff_coarse).trans (coarse_M b)).ap hx.world
  cost k hk := by
    suffices OBall puff (l'.wt t) (∑ j, tile k (T (tile j x))) (M ^ (b + a)) by
      simp only [← map_sum, ← MatOp.sum_ap, sum_tile] at this
      simpa using this
    apply galaxy_sum k
    · intro j hj
      apply ball_tile
      exact (hT.ap (hx.cost j (hk.trans hj))).trans_base
        (.of_ev_eq (.of_forall (Real.rpow_add M_pos _ _).symm))
    · intro j hj
      have h := (dT k j (distant_of_not_galaxy hj) s t).ap hx.world
      simp only [one_mul] at h
      apply h.congr
      filter_upwards [hx.fits, hT.maps, (omb_tile (l := l') (s := t) (I := J) puff k).maps,
        (omb_tile (l := l) (s := s) (I := I) puff j).maps] with n hf hT hk hj
      rw [hk.mul_ap (hT.mul hj) hf, hT.mul_ap hj hf]

variable {r : ℝ}

theorem Bay.map_price (hx : Bay i (l.wt s) x a) (hT : Rough .base A r l l' T) (dT : Deep T)
    (hb : A ≲[puff] M ^ b) (h : t + r ≤ s) :
    Bay i (l'.wt t) (T x) (b + a) := by
  have ht := (hT.mono_budget puff.base_le).mono hb
  exact hx.ap (dT.lane <| (ht.mono_budget puff_coarse).mono (coarse_M b)) (ht.shift.omb h)

theorem Bay.map (hx : Bay i (l.wt s) x a) (hT : Rough .base 1 r l l' T) (dT : Deep T)
    (h : t + r ≤ s) : Bay i (l'.wt t) (T x) a := by
  simpa only [zero_add] using hx.map_price (b := 0) hT dT (by simp; exact .rfl) h

end

/-! ## Interpolation -/

omit [Request] [Design] [Scene] in
theorem ball_blend [Period] {θ : ℝ} (h : θ ∈ Set.Icc (0:ℝ) 1) {v : CField I}
    (p : Ball (l.wt s) v a) (q : Ball (l.wt t) v b) :
    Ball (l.wt (s * (1-θ) + t * θ)) v (a ^ (1-θ) * b ^ θ) := by
  rw [l.wt_eq] at *
  rw [SobWt.add, SobWt.mul, SobWt.mul]
  exact p.interp q h

omit [Request] [Design] [Scene] in
theorem blend_pow {g : Budget} {A B : Hy ℝ} (h : A ≲[g] B)
    (p : Ev (0 ≤ A)) (q : Ev (0 ≤ B)) (ha : 0 ≤ a) :
    A ^ a ≲[g] B ^ a := by price [h, p, q, ha]

omit [Request] [Design] [Scene] in
theorem blend_pow' {g : Budget} {A : Hy ℝ} (h : A ≺₀[g] 1)
    (p : Ev (0 ≤ A)) (ha : 0 < a) :
    A ^ a ≺₀[g] 1 := by price [h, p, ha]

omit [Request] [Design] [Scene] in
theorem blend_pow_one {g : Budget} {A : Hy ℝ} (h : A ≲[g] 1)
    (p : Ev (0 ≤ A)) (ha : 0 ≤ a) :
    A ^ a ≲[g] 1 := by
  simpa only [Real.one_rpow] using blend_pow h p (.of_forall zero_le_one) ha

theorem Bay.blend (p : Bay i (l.wt s) x a) (q : Bay i (l.wt t) x b)
    {θ : ℝ} (h : θ ∈ Set.Icc (0:ℝ) 1) :
    Bay i (l.wt (s * (1-θ) + t * θ)) x (a * (1-θ) + b * θ) where
  world := by
    obtain ⟨_, u, hu⟩ := p.world
    obtain ⟨_, v, hv⟩ := q.world
    refine ⟨_, filter_all _ => ball_blend h ¡u ¡v, ?_⟩
    simpa only [one_mul] using
      (blend_pow_one hu (u.mono Ball.nonneg) (sub_nonneg.mpr h.2)).mul
        (blend_pow_one hv (v.mono Ball.nonneg) h.1)
  cost j hj := by
    obtain ⟨_, u, hu⟩ := p.cost j hj
    obtain ⟨_, v, hv⟩ := q.cost j hj
    refine ⟨_, filter_all _ => ball_blend h ¡u ¡v, ?_⟩
    apply Budget.Bound.trans
      ((blend_pow hu (u.mono Ball.nonneg) (.of_forall (Real.rpow_nonneg M_pos.le _))
        (sub_nonneg.mpr h.2)).mul
        (blend_pow hv (v.mono Ball.nonneg) (.of_forall (Real.rpow_nonneg M_pos.le _)) h.1))
    apply puff.of_bound
    apply Bound.of_ev_eq
    apply Ev.of_forall
    intro
    rw [Real.rpow_add M_pos, Real.rpow_mul M_pos.le, Real.rpow_mul M_pos.le]

theorem raise_tiny (lo : Moot x) (hi : OBall coarse (l.wt s) x 1) (ht : 0 ≤ t) (h : t < s) :
    RBall coarse.Little (l.wt t) x 1 := by
  have hs := ht.trans_lt h
  let θ := t / s
  have h₁ : 0 ≤ θ := div_nonneg ht hs.le
  have h₂ : θ < 1 := (div_lt_one hs).mpr h
  have e : (0 : ℝ) * (1-θ) + s * θ = t := by rw [zero_mul, zero_add, mul_div_cancel₀ _ hs.ne']
  rw [← e]
  have low : RBall coarse.Little (l.wt 0) x 1 := by simpa only [Lane.wt_zero]
  obtain ⟨_, u, hu⟩ := low
  obtain ⟨_, v, hv⟩ := hi
  refine ⟨_, filter_all _ => ball_blend ⟨h₁, h₂.le⟩ ¡u ¡v, ?_⟩
  simpa only [one_mul] using
    GRel.mul_left (blend_pow' hu (u.mono Ball.nonneg) (sub_pos.mpr h₂))
      (blend_pow_one hv (v.mono Ball.nonneg) h₁)

/-! ## Pasting -/

/-- Paste with the bandlimited partition. -/
def paste [Period] (x : Pane → CField I) : CField I := ∑ j, pane j (x j)

section

variable [GalaxyAPI] [RoughAPI] [Fintype I]

omit [RoughAPI] [Request] [Design] [Scene] [Fintype I] in
theorem paste_sub_const [Period] (y : Pane → CField I) (v : CField I) :
    paste (fun j => y j - v) = paste y - v := by
  simp only [paste, map_sub, Finset.sum_sub_distrib, ← MatOp.sum_ap, sum_pane]
  simp

variable {f : [UIdx] → Pane → CField I}

theorem paste_world (g : ∀ j : HPane, OBall coarse (l.wt s) (f j) 1) :
    OBall coarse (l.wt s) (paste f) 1 :=
  ball_sum₁ (count_coarse _) fun j _ => ball_pane j (g j)

omit [GalaxyAPI] [RoughAPI] [Fintype I] in
theorem lower_world (g : OBall coarse (l.wt s) x 1) (h : t ≤ s) :
    OBall coarse (l.wt t) x 1 :=
  g.wmono fun _ => coarse.of_bound (.of_le (.of_forall (Wt.pos ..).le) (.of_forall (l.wt_mono h _)))

variable [BrightSky] [Sparse] [PaneAPI]

/-- Paste at order t with polynomial control at a slightly higher order. -/
theorem bay_paste
    (g : ∀ j : HPane, OBall coarse (l.wt s) (f j) 1) (ht : 0 ≤ t) (h : t < s)
    (hf : ∀ j : HPane, Galaxy i j → Bay i (l.wt t) (f j) a) :
    Bay i (l.wt t) (paste f) a where
  world := lower_world (paste_world g) h.le
  cost k hk := by
    simp only [paste, map_sum]
    have world (j : HPane) : OBall coarse 1 (f j) 1 := by
      simpa only [Lane.wt_zero] using lower_world (g j) (ht.trans h.le)
    have comm (j : HPane) : Ev (pane j (tile k (f j)) = tile k (pane j (f j))) := by
      refine (world j).fits.mono fun e => ?_
      have u := (pane_narrow j).toShutter
      have v := tile_shutter k
      rw [← u.mbd.maps.mul_ap v.mbd.maps e, ← v.mbd.maps.mul_ap u.mbd.maps e, u.comm v]
    apply galaxy_sum k
    · intro j hj
      exact (ball_pane j <| (hf j (hk.trans hj)).cost k hk).congr (comm j)
    · intro j hj
      exact (raise_tiny (near_tile k (world j) j hj)
        (ball_pane j (ball_tile k (g j))) ht h).congr (comm j)

end

/-! ## Local evaluation -/

section

variable [TimeAPI] [GalaxyAPI]

omit [Request] [Design] [Scene] in
theorem tile_time [Period] (j : Pane) {u : CField I} (h : Fits 1 u) (r : ℝ) :
    atTime (tile j u) r = (tileFn j r : ℂ) • atTime u r :=
  atTime_scalarOp_time ((tile_shutter j).periodic.comp Complex.ofReal)
    (Complex.ofRealCLM.differentiable.comp ((tile_shutter j).smooth.differentiable (by simp)))
    (sliceable_of_one h) r

variable [PaneAPI]

omit [TimeAPI] [GalaxyAPI] [Request] [Design] [Scene] in
theorem paneAt_spec [Period] (r : ℝ) : arc r (mark (paneAt r)) ≤ 1 := by
  unfold paneAt
  exact Classical.epsilon_spec (p := fun j => arc r (mark j) ≤ 1) <| by
    obtain ⟨j, h⟩ := mark_near r
    exact ⟨j, h.trans (by linarith only [paneStep_le])⟩

variable [Sparse]

theorem bay_read {r : Hy ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hx : Bay (paneAt r) (full (v+1)) x a) :
    OBall puff (spat v) (atTime x r) (M ^ a) := by
  have f : Ev (Fits 1 x) := by
    simpa only [Lane.wt_zero] using
      (lower_world (l := .F) hx.world (show (0:ℝ) ≤ v + 1 by linarith)).fits
  suffices OBall puff (spat v) (∑ j, atTime (tile j x) r) (M ^ a) by
    refine this.congr (.of_forall ?_)
    intro
    rw [← Finset.sum_apply, ← map_sum, ← MatOp.sum_ap, sum_tile]
    simp
  apply galaxy_sum (paneAt r)
  · intro j hj
    obtain ⟨c, hb, hc⟩ := hx.cost j hj
    exact ⟨4*c, hb.mono fun h => ball_atTime_spat hv h r, by price [hc]⟩
  · intro j hj
    have g := (distant_of_not_galaxy hj).symm.large 2
    apply RBall.zero.congr
    filter_upwards [f, g] with n hf hg
    have d : 3 / 4 ≤ arc r (mark j) := by
      rw [arc_comm]
      linarith only [hg, paneAt_spec r, arc_triangle (mark j) r (mark (paneAt r))]
    rw [tile_time _ hf, tileFn_zero d, Complex.ofReal_zero, zero_smul]

end

/-! ## Importing L² estimates from slices -/

section

open MeasureTheory

variable [TimeAPI] [GalaxyAPI]

omit [Request] [Design] [Scene] in
theorem tile_l2 : ∃ C : ℝ, ∀ [Period] {I : Type} [Fintype I] (j : Pane)
    {v : CField I} (_ : Fits 1 v) {A : ℝ} (_ : 0 ≤ A),
    (∀ r, arc r (mark j) ≤ 1 → Ball 1 (atTime v r) A) →
    Ball 1 (tile j v) (C * A) := by
  obtain ⟨c, hc, h⟩ := paneFn_lower
  refine ⟨√(c⁻¹), ?_⟩
  intro _ I _ j v hv A hA g
  have f : Fits 1 (tile j v) := ((tile_shutter j).mbd.ap hv.self).fits
  apply f.self.mono
  apply le_of_sq_le_sq _ (by positivity)
  rw [wnorm_sq_eq_atTime_one f, mul_pow, Real.sq_sqrt (by positivity)]
  have hp : Integrable (paneFn j) timeVol :=
    (pane_narrow j).smooth.continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc
    _ ≤ ∫ r, (c⁻¹ * A ^ 2) * paneFn j r ∂timeVol := by
      apply integral_mono (tl2_atTime_one f).integrable (hp.const_mul _)
      intro r
      dsimp only
      rw [tile_time j hv]
      by_cases hr : arc r (mark j) ≤ 1
      · have e := (g r hr).smul (tileFn j r : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at e
        have k := e.mono (mul_le_of_le_one_left hA ((tile_shutter j).bound r))
        calc
          _ ≤ A ^ 2 := pow_le_pow_left₀ (wnorm_nonneg ..) k.wnorm_le _
          _ = c⁻¹ * A ^ 2 * c := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (h hr) (by positivity)
      · rw [tileFn_zero ((by norm_num : (3:ℝ)/4 ≤ 1).trans (le_of_not_ge hr)),
            Complex.ofReal_zero, zero_smul, wnorm_zero]
        have := paneFn_nonneg j r
        norm_num
        positivity
    _ = (c⁻¹ * A ^ 2) * paneStep := by
      have k : ∫ r, paneFn j r ∂timeVol = paneStep := by
        simpa only [zero_add, timeVol] using integral_paneFn j 0
      rw [integral_const_mul, k]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) paneStep_le

variable [Fintype I]

theorem tile_of_atTime {g : Budget} {A : Hy ℝ} (hx : Ev (Fits 1 x))
    (h : ∀ r : Hy ℝ, Ev (arc r (mark j) ≤ 1) → OBall g 1 (atTime x r) A) :
    OBall g 1 (tile j x) A := by
  obtain ⟨t, ht, hp, hb⟩ := (wg_evValid 1).uniform_const (fun r => arc r (mark j) ≤ 1)
    (atTime x) A h
  obtain ⟨C, hC⟩ := tile_l2
  exact ⟨C*t, filter_all _ => hC j ¡hx ¡hp ¡hb, by price [ht]⟩

end

/-! ## Dates -/

def SameSky (r r' : Hy ℝ) : Prop := arc r r' ≲ d ^ (-0.5 : ℝ)

variable {r r' r'' : Hy ℝ}

namespace SameSky

theorem refl : SameSky r r := by
  simp only [SameSky, arc_self]
  exact Bound.zero

theorem symm (h : SameSky r r') : SameSky r' r :=
  (Bound.of_ev_eq (.of_forall (arc_comm r' r))).trans h

theorem trans (h : SameSky r r') (k : SameSky r' r'') : SameSky r r'' :=
  (arc_tri_bound ..).trans (Bound.add h k)

theorem of_close (h : Ev (arc r r' ≤ 1)) : SameSky r r' := by
  refine (Bound.of_le (.of_forall (arc_nonneg ..)) h).trans ?_
  price []

theorem paneAt [PaneAPI] : SameSky r (mark (paneAt r)) :=
  of_close (.of_forall (paneAt_spec _))

end SameSky

theorem same_sky [PaneAPI] (h : SameSky r r') : Galaxy (paneAt r) (paneAt r') :=
  SameSky.paneAt.symm.trans (h.trans .paneAt)

theorem bay_of_atTime [TimeAPI] [GalaxyAPI] [PaneAPI] [Fintype I]
    (hx : OBall coarse 1 x 1)
    (h : ∀ r' : Hy ℝ, SameSky r r' → OBall puff 1 (atTime x r') (M ^ a)) :
    Bay (paneAt r) 1 x a :=
  ⟨hx, fun _ hj => tile_of_atTime hx.fits fun r' hr' =>
    h r' ((SameSky.paneAt.trans hj).trans (SameSky.of_close hr').symm)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
