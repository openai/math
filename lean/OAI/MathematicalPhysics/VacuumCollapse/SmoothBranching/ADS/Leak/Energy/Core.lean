module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsCorners
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsEnergy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy.Snow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPINorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice

/-!
# Space-time localization and frequency windows

Core calculus for the energy estimate. First descend the path norm
to the space used in the estimate. We then keep track of locality
and commutation with two kinds of local frequency windows through
the calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy

set_option autoImplicit false

public section
noncomputable section

open scoped Ultra.Auction

open Ultra RM Micro Years Action Front

variable [Request] [Design] [Scene]
variable {x y : Hy Wave} {u v w : Snow} {S T : Op} {A B : Hy Mat} {a b : Ash} {i : HPane}

section
variable [Sparse]

theorem huge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, h⟩ := std_zero_iff.mp hx
  price [h]

end

section

variable [Kit]

theorem diff_X (hx : Ev (Fits (full 1) x)) (hy : Ev (Fits (full 1) y)) :
    Ev (|X opPath x - X opPath y| ≤ X opPath (x-y)) := by
  filter_upwards [hx, hy] with _ h g
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  refine ⟨?_, ?_⟩
  · simpa only [sub_add_cancel] using Xr_add_le opPath 1 (h.sub g) g
  · simpa only [sub_add_cancel, ← Xr_neg opPath 1 (x-y), neg_sub] using
      Xr_add_le opPath 1 (g.sub h) h

/-- Path norm. -/
def Z (v : Snow) : Ash := ash (X opPath v.rep)

variable [GraphAPI]

theorem Load.path (h : Load x v) : Carry (X opPath x) (Z v) :=
  (carry_ash (X_le_full (v.silk 1))).change (Tiny.of_bound
    (X_small ((h.silk 1).sub (v.silk 1)) (tiny_wnorm h.diff))
    (.of_abs_le ((diff_X (h.silk 1).fits (v.silk 1).fits).mono
      (fun g => g.trans (le_abs_self _)))))

theorem LZ (v : Snow) : L v ≤ Z v :=
  v.p.mass.le v.p.path ((v.silk 1).fits.mono (wnorm_le_Xr _ _))

theorem Z_nonneg (v : Snow) : 0 ≤ Z v :=
  (L_nonneg v).trans (LZ v)

theorem Cost.Lof (h : Z v ≾ a) : L v ≾ a :=
  (of_le (L_nonneg _) (LZ v)).trans h

theorem Z_add (v w : Snow) : Z (v+w) ≤ Z v + Z w :=
  (v.p.add w.p).path.le (v.p.path.add w.p.path)
    (((v.silk 1).fits.and (w.silk 1).fits).mono (fun p => Xr_add_le _ _ p.1 p.2))

theorem Z_neg (v : Snow) : Z (-v) = Z v :=
  v.p.neg.path.eq v.p.path (.of_forall (Xr_neg ..))

theorem Z_smul (a : Ash) (v : Snow) : Z (a • v) = |a| * Z v :=
  (v.p.smul a.c).path.eq (a.c.abs.mul v.p.path) (.of_forall (Xr_rsmul ..))

theorem Z_rot (v : Snow) : Z (J v) = Z v :=
  v.p.rot.path.eq v.p.path (.of_forall (by intro; rw [X, Xr_smul, Complex.norm_I, one_mul]))

theorem Cost.Zadd (h : Z v ≾ a) (g : Z w ≾ a) : Z (v+w) ≾ a :=
  (of_le (Z_nonneg _) (Z_add ..)).trans (h.add g)

theorem Cost.Zsub (h : Z v ≾ a) (g : Z w ≾ a) : Z (v-w) ≾ a := by
  rw [sub_eq_add_neg]
  exact h.Zadd ((Z_neg _).symm ▸ g)

end

theorem reg_of_shift {m : ℝ} (h : Shift coarse 1 m .F .F A) : Reg A :=
  fun k => ⟨_, h.bound k⟩

theorem lbd_shift {b : Budget} {p : Hy ℝ} (h : Shift b p 0 .F .F A) :
    OMB b 1 1 A p := by
  simpa only [Lane.wt_F, zero_add, SobWt.zero] using h.bound 0

theorem L_free (h : Rep A S) (g : OMB faint 1 1 A 1) (v : Snow) :
    L (S v) ≾ L v := by
  refine (h.ap v.p).mass.cost v.p.mass ?_
  simpa only [one_mul] using (g.ap (RBall.iff.mpr ⟨v.silk.ball.fits, .rfl⟩)).norm

section
variable [Kit]

/-- Cheap application on both norms. -/
structure Free (S : Op) : Prop where
  mass (v : Snow) : L (S v) ≾ L v
  path (v : Snow) : Z (S v) ≾ Z v

theorem Free.mul (h : Free S) (g : Free T) : Free (S*T) where
  mass v := (h.mass _).trans (g.mass v)
  path v := (h.path _).trans (g.path v)

theorem Free.one : Free 1 := ⟨fun _ => .rfl, fun _ => .rfl⟩

variable [GraphAPI]

theorem Free.sub (h : Free S) (g : Free T) : Free (S-T) where
  mass v := (h.mass v).Lsub (g.mass v)
  path v := (h.path v).Zsub (g.path v)

theorem Free.of (h : Rep A S) (g : OMB faint 1 1 A 1)
    (e : ∀ x : Hy Wave, Silk x → X opPath (A x) ≲[faint] X opPath x) :
    Free S :=
  ⟨L_free h g, fun v => (h.ap v.p).path.cost v.p.path (e _ v.silk)⟩

theorem Rep.free (h : Rep A S) (g : Steady faint 1 A) : Free S :=
  .of h (lbd_shift g.shift) (fun _ f => by simpa only [one_mul] using g.bound 1 (f 1).fits)

theorem freeJ : Free J where
  mass v := by rw [L_rot]
  path v := by rw [Z_rot]

end

/-! ## Time localization -/

section
variable [RoughAPI]

theorem reg_of_smooth {m : ℝ} (h : Smooth faint 1 m A) : Reg A :=
  reg_of_shift (h.shift.mono_budget finer)

theorem steady_faint [Kit] (h : Steady .base 1 A) : Steady faint 1 A :=
  ⟨h.shift.mono_budget faint.base_le, h.comm.mono_budget faint.base_le⟩

variable [GalaxyAPI]

def stamp (i : HPane) : Op := hoist (pane i)

def wide (i : HPane) : Op := hoist (Wide i)

theorem stamp_rep (i : HPane) : Rep (pane i) (stamp i) :=
  (reg_of_smooth (smooth_pane _ i)).rep

theorem wide_rep (i : HPane) : Rep (Wide i) (wide i) :=
  (reg_of_smooth (smooth_Wide _ i)).rep

theorem stamp_symm (i : HPane) : SymmOp (stamp i) :=
  (stamp_rep i).symm (.of_forall (pane_narrow i).dag)

theorem stamp_free [Kit] [GraphAPI] (i : HPane) : Free (stamp i) :=
  (stamp_rep i).free (steady_faint (steady_pane i))

theorem Germ.stamped (h : Germ i v w) : stamp i v = stamp i w := by
  have e := (v.p.germ w.p).mp h
  exact (((stamp_rep i).ap v.p).eq_iff ((stamp_rep i).ap w.p)).mpr
    (e.moot_pane.congr (.of_forall (map_sub ..)))

section
variable [BrightSky]

theorem stamp_local (i : HPane) : Local (stamp i) :=
  (stamp_rep i).on_germs (deep_pane i)

theorem stamp_here (i : HPane) (v : Snow) : Here i (stamp i v) :=
  ((stamp_rep i).ap v.p).here.mpr (near_pane i v.silk.ball)

theorem wide_region (i : HPane) (v : Snow) : Region i (wide i v) :=
  ((wide_rep i).ap v.p).region.mpr (around_Wide i v.silk.ball)

theorem wide_germ (i : HPane) (v : Snow) : Germ i v (wide i v) :=
  (v.p.germ ((wide_rep i).ap v.p)).mpr (agree_Wide i v.silk.ball).symm

end

variable [Sparse]

omit [RoughAPI] in
theorem all_stamps {p : Hy ℝ} {f : [UIdx] → Pane → ℝ}
    (h : Ev (|p| ≤ ∑ i, |f i|)) :
    ∃ i : HPane, p ≲[faint] f i := by
  obtain ⟨i, e⟩ := ev_exists'.mp (.of_forall
    (Finset.exists_max_image Finset.univ (fun j => |f j|) Finset.univ_nonempty))
  refine ⟨i, .trans (.of_abs_le ?_) (paneCount_faint.mul_left (.abs .rfl))⟩
  filter_upwards [h, e] with _ h e
  have l : ∑ j, |f j| ≤ ∑ _j : Pane, |f i| := Finset.sum_le_sum e.2
  simp only [Finset.sum_const, Finset.card_univ, Pane, Fintype.card_fin, nsmul_eq_mul] at l
  exact (h.trans l).trans (le_abs_self _)

omit [Request] [Design] [Scene] [RoughAPI] [Sparse] in
theorem stamped_sum [Period] (x : Wave) : ∑ i, pane i x = x := by
  rw [← MatOp.sum_ap, sum_pane, MatOp.one_ap]

theorem ip_stamps (g : ∀ i, ip v (stamp i w) ≾ a) : ip v w ≾ a := by
  have e : Ev (|(pair v.rep w.rep).re| ≤ ∑ i, |(pair v.rep (pane i w.rep)).re|) :=
    .of_forall (by
      intro
      nth_rw 1 [← stamped_sum w.rep, pair_sum_right, Complex.re_sum]
      exact Finset.abs_sum_le_sum_abs ..)
  obtain ⟨i, h⟩ := all_stamps e
  exact ((v.p.pairing w.p).cost (v.p.pairing ((stamp_rep i).ap w.p)) h).trans (g i)

theorem L_stamps (g : ∀ i, L (stamp i v) ≾ a) : L v ≾ a := by
  by_cases hv : L v = 0
  · rw [hv]
    exact .zero
  have f : L v * L v ≾ L v * a := by
    rw [← sq, ← ip_self]
    exact ip_stamps fun i => (ip_bound ..).trans (.mul .rfl (g i))
  simpa only [inv_mul_cancel_left₀ hv] using (Cost.refl (L v)⁻¹).mul f

theorem stamp_zero (g : ∀ i, stamp i v = 0) : v = 0 :=
  of_L_zero ((L_stamps (a := 0) (fun i => by rw [g, L_zero])).eq_zero rfl)

section
variable [Kit] [GraphAPI]

theorem Z_stamps (g : ∀ i, Z (stamp i v) ≾ a) : Z v ≾ a := by
  have e : Ev (|X opPath v.rep| ≤ ∑ i, |X opPath (pane i v.rep)|) :=
    (v.silk 1).fits.mono fun h => by
      rw [abs_of_nonneg (Xr_nonneg ..)]
      nth_rw 1 [← stamped_sum v.rep]
      exact (Xr_sum_le _ _ (fun i _ => ((pane_narrow i).full_maps 1).ap h)).trans
        (Finset.sum_le_sum fun _ _ => le_abs_self _)
  obtain ⟨i, h⟩ := all_stamps e
  exact (v.p.path.cost ((stamp_rep i).ap v.p).path h).trans (g i)

theorem L_germ (g : ∀ i, ∃ w, Germ i v w ∧ L w ≾ a) : L v ≾ a := by
  apply L_stamps
  intro i
  obtain ⟨w, e, f⟩ := g i
  rw [e.stamped]
  exact ((stamp_free i).mass w).trans f

theorem Z_germ (g : ∀ i, ∃ w, Germ i v w ∧ Z w ≾ a) : Z v ≾ a := by
  apply Z_stamps
  intro i
  obtain ⟨w, e, f⟩ := g i
  rw [e.stamped]
  exact ((stamp_free i).path w).trans f

end

end

/-! ## Narrow, low, and above

Besides the two axes of narrowness we will have a further, broader
full-frequency working seam in the leakage estimate. Vectors even
higher, annihilating the latter bandwidth, are "above". To do
both estimates together, outside the leakage case we'll just use an
infinite seam (no constraint).

We're using *local* subspaces: e.g., "low" if at each galaxy
one can be represented by a vector concentrated in its halo,
narrow at bandwidths for that galaxy.
-/

theorem Silk.of_nat (h : ∀ k : ℕ, OBall coarse (full k) x 1) : Silk x :=
  fun r => (h ⌈r⌉₊).wmono (fun j => .of_le (.of_forall ((full r).pos j).le)
    (.of_forall (full.mono (Nat.le_ceil r) j)))

theorem of_band [BandAPI] {l p : Hy ℝ} (h : FullBw l p x) : Silk x := by
  obtain ⟨A, g, r⟩ := h.reg_width
  have b : OBall faint 1 x (max 1 |A|) :=
    r.ball.trans (.of_abs_le (.of_forall ((le_max_right ..).trans (le_abs_self _))))
  apply Silk.of_nat
  intro k
  have t := h.full_ball b (by aprice []) k
  exact (t.mono finer).trans (by simpa only [one_pow] using
    (Budget.Bound.mul_right (h.axes.p_hi.pow k) (.max .rfl g.abs)))

@[expose] def Thin (l p : Hy ℝ) (v : Snow) := ∃ x : Hy Wave, Load x v ∧ FullBw l p x

namespace Thin

variable {l p : Hy ℝ}

theorem widen {l' p' : Hy ℝ} (h : Thin l p v)
    (a : Axes l' p') (b : l ≲[faint] l') (c : p ≲[faint] p') : Thin l' p' v :=
  let ⟨_, f, g⟩ := h; ⟨_, f, g.widen a b c⟩

theorem zero (h : Axes l p) : Thin l p 0 := ⟨_, .zero, .zero h⟩

theorem sub (h : Thin l p v) (g : Thin l p w) : Thin l p (v-w) :=
  let ⟨_, a, b⟩ := h
  let ⟨_, c, d⟩ := g
  ⟨_, a.sub c, b.sub d⟩

theorem add (h : Thin l p v) (g : Thin l p w) : Thin l p (v+w) :=
  let ⟨_, a, b⟩ := h
  let ⟨_, c, d⟩ := g
  ⟨_, a.add c, b.add d⟩

theorem rot (h : Thin l p v) : Thin l p (J v) :=
  let ⟨_, a, b⟩ := h; ⟨_, a.rot, b.smul_const _⟩

theorem smul (h : Thin l p v) (a : Ash) : Thin l p (a • v) := by
  obtain ⟨_, f, g⟩ := h
  refine ⟨_, f.smul a.c, ?_⟩
  simp only [← Complex.coe_smul]
  exact g.smul (by simpa only [Complex.norm_real, Real.norm_eq_abs] using a.poly.abs)

end Thin

section

variable [Pace] [Span]

@[expose] section

structure Narrow (s : SeasonSlot) (q : Slide) (i : HPane) (v : Snow) : Prop where
  region : Region i v
  thin : Thin (axle s q (mark i)) (wheel s q (mark i)) v

structure Through (s : SeasonSlot) (p : Slide) (i : HPane) (v : Snow) : Prop where
  region : Region i v
  thin : s = none → Thin (seam p (mark i)) (seam p (mark i)) v

def Low (s : SeasonSlot) (q : Slide) (v : Snow) :=
  ∀ i, ∃ w, Germ i v w ∧ Narrow s q i w

def Above (s : SeasonSlot) (p : Slide) (v : Snow) :=
  ∀ ⦃i w⦄, Through s p i w → ip v w = 0

/-- Operators respecting local frequency subspaces. -/
structure Gentle (s : SeasonSlot) (S : Op) : Prop where
  loc : Local S
  narrow {q : Slide} {i : HPane} {v : Snow} : Narrow s q i v → Narrow s q i (S v)
  through {p : Slide} {i : HPane} {v : Snow} : Through s p i v → Through s p i (S v)

end

variable {s : SeasonSlot} {q p : Slide}

namespace Gentle

theorem one : Gentle s 1 := ⟨fun _ _ _ h => h, fun h => h, fun h => h⟩

theorem mul (h : Gentle s S) (g : Gentle s T) : Gentle s (S*T) :=
  ⟨h.loc.mul g.loc, fun f => h.narrow (g.narrow f), fun f => h.through (g.through f)⟩

theorem low (h : Gentle s S) (g : Low s q v) : Low s q (S v) :=
  fun i =>
    let ⟨_, e, a⟩ := g i
    ⟨_, h.loc e, h.narrow a⟩

theorem above_adj (h : Gentle s S) (e : Adj T S) (g : Above s p v) : Above s p (T v) :=
  fun _ _ a => (e ..).trans (g (h.through a))

theorem direct (h : Local S)
    (g : ∀ ⦃l p v⦄, Thin l p v → Thin l p (S v)) : Gentle s S :=
  ⟨h, fun a => ⟨h.region a.region, g a.thin⟩, fun a => ⟨h.region a.region, fun e => g (a.thin e)⟩⟩

end Gentle

variable [GalaxyAPI]

theorem gentleJ : Gentle s J :=
  .direct localJ (fun _ _ _ h => h.rot)

theorem Rep.gentle [BrightSky] [BandAPI] {c : Hy ℝ} {k : ℝ} (h : Rep A S)
    (r : Rough faint c k .F .F A) (hc : c ≲[coarse] 1) (d : Deep A) :
    Gentle s S := by
  refine .direct (h.on_germs d) ?_
  rintro _ _ _ ⟨_, f, g⟩
  exact ⟨_, h.ap f, g.rough r hc⟩

theorem Narrow.out (h : Narrow s q i v) :
    ∃ x : Hy Wave, Load x v ∧ Around x i ∧ Fine s q i x :=
  let ⟨_, f, g⟩ := h.thin
  ⟨_, f, f.region.mp h.region, g⟩

theorem Gentle.add (h : Gentle s S) (g : Gentle s T) : Gentle s (S+T) :=
  let l := h.loc.add g.loc
  ⟨l, fun a => ⟨l.region a.region, (h.narrow a).thin.add (g.narrow a).thin⟩,
    fun a => ⟨l.region a.region, fun e => ((h.through a).thin e).add ((g.through a).thin e)⟩⟩

omit [GalaxyAPI] in
theorem Through.out (h : Through none p i v) :
    ∃ x : Hy Wave, Load x v ∧ FullBw (seam p (mark i)) (seam p (mark i)) x := h.thin rfl

-- From here on we carry common analytic assumptions for these
-- internal lemmas of the energy proof.

set_option linter.unusedSectionVars false

open scoped Years.TimePrice

theorem Region.sub (h : Region i v) (g : Region i w) : Region i (v-w) :=
  fun j e => by simpa only [sub_zero] using (h j e).sub (g j e)

theorem Narrow.sub (h : Narrow s q i v) (g : Narrow s q i w) : Narrow s q i (v-w) :=
  ⟨h.region.sub g.region, h.thin.sub g.thin⟩

theorem Through.sub (h : Through s p i v) (g : Through s p i w) : Through s p i (v-w) :=
  ⟨h.region.sub g.region, fun e => (h.thin e).sub (g.thin e)⟩

theorem Region.smul (h : Region i v) (a : Ash) : Region i (a • v) :=
  fun j e => by simpa only [smul_zero] using (h j e).smul a

theorem Narrow.smul (h : Narrow s q i v) (a : Ash) : Narrow s q i (a • v) :=
  ⟨h.region.smul a, h.thin.smul a⟩

theorem Through.smul (h : Through s p i v) (a : Ash) : Through s p i (a • v) :=
  ⟨h.region.smul a, fun e => (h.thin e).smul a⟩

theorem Gentle.sub (h : Gentle s S) (g : Gentle s T) : Gentle s (S-T) :=
  ⟨h.loc.sub g.loc, fun a => (h.narrow a).sub (g.narrow a),
    fun a => (h.through a).sub (g.through a)⟩

theorem Low.sub (h : Low s q v) (g : Low s q w) : Low s q (v-w) :=
  fun i =>
    let ⟨_, a, b⟩ := h i
    let ⟨_, c, d⟩ := g i
    ⟨_, a.sub c, b.sub d⟩

theorem Low.smul (h : Low s q v) (a : Ash) : Low s q (a • v) :=
  fun i => let ⟨_, e, g⟩ := h i; ⟨_, e.smul a, g.smul a⟩

variable [RatioAPI] [GoodSpan] [Timing] {t : Slide}

theorem Narrow.zero : Narrow s q i 0 :=
  ⟨fun _ _ => .rfl, .zero (RatioAPI.axes ..).toAxes⟩

theorem Narrow.mono (h : Narrow s q i v) (hq : q ≤ t) : Narrow s t i v := by
  rcases hq.eq_or_lt with rfl | hq
  · exact h
  · exact ⟨h.region, h.thin.widen (RatioAPI.axes ..).toAxes
      (RatioAPI.axle_lt s hq _).bound (RatioAPI.wheel_lt s hq _).bound⟩

theorem Low.zero : Low s q 0 :=
  fun _ => ⟨0, .rfl, .zero⟩

theorem Low.mono (h : Low s q v) (hq : q ≤ t) : Low s t v :=
  fun i => let ⟨_, e, g⟩ := h i; ⟨_, e, g.mono hq⟩

theorem Low.add (h : Low s q v) (g : Low s q w) : Low s q (v+w) := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub (Low.zero.sub g)

variable [Sparse]

theorem axes_seam (p : Slide) (z : Hy ℝ) : Axes (seam p z) (seam p z) :=
  let lo := (RatioAPI.boot_axes z).p_lo.trans (RatioAPI.boot_lt_seam p z).bound
  let hi := ((RatioAPI.seam_lt_P p z).bound.mono finer).trans
    (show P z ≲[coarse] 1 by price [huge.same_poly, Timing.P_upper z])
  ⟨lo, hi, lo, hi⟩

theorem Narrow.through (h : Narrow s q i v) (p : Slide) : Through s p i v := by
  refine ⟨h.region, ?_⟩
  rintro rfl
  have a := (RatioAPI.wheel_lt_boot q (mark i)).bound.trans (RatioAPI.boot_lt_seam p _).bound
  exact h.thin.widen (axes_seam ..) ((RatioAPI.axle_wheel ..).trans a) a

theorem Through.mono (h : Through s p i v) (hp : p ≤ t) : Through s t i v := by
  rcases hp.eq_or_lt with rfl | hp
  · exact h
  have a := (RatioAPI.seam_lt hp (mark i)).bound
  exact ⟨h.region, fun e => (h.thin e).widen (axes_seam ..) a a⟩

/-! ## The gate -/

variable [BrightSky] [RoughAPI]

theorem ip_ext (h : ∀ i z, Region i z → ip v z = 0) : v = 0 := by
  have f : ip v v ≾ 0 := ip_stamps (fun i => by rw [h i _ (stamp_here i _).region])
  rw [ip_self] at f
  exact of_L_zero (sq_eq_zero_iff.mp (f.eq_zero rfl))

variable [Kit] [Press] [GraphAPI]

structure Gate (s : SeasonSlot) (q : Slide) where
  mat : Hy Mat
  good : WaveOK s q mat
  comm : WaveComm s mat

namespace Gate

def get [CommAPI] (s : SeasonSlot) (q : Slide) : Gate s q :=
  Classical.choice (by
    obtain ⟨Q, h, g⟩ := CommAPI.wave s q
    exact ⟨Q, h, g⟩)

variable (Q : Gate s q)

theorem mass : OMB faint 1 1 Q.mat 1 := by
  simpa only [Nat.cast_zero, SobWt.zero] using Q.good.ob 0

def op : Op := hoist Q.mat

theorem rep : Rep Q.mat Q.op := by
  apply Reg.rep
  exact fun k => ⟨_, ((Q.good.ob ⌈k⌉₊).mono finer).wmono_ev (.of_forall le_rfl)
    (.of_forall (full.mono (Nat.le_ceil k)))⟩

theorem sym : SymmOp Q.op := Q.rep.symm Q.good.adj

theorem free : Free Q.op :=
  .of Q.rep Q.mass (fun _ h => Q.good.Xbound h.all)

theorem pos (v : Snow) : L (Q.op v) ^ 2 ≤ ip v (Q.op v) :=
  let f := Q.rep.ap v.p
  f.mass.sq.le (v.p.pairing f) (Q.comm.qpos v.silk.ball.fits)

theorem loc : Local Q.op := Q.rep.on_germs Q.good.deep

theorem kills (ht : t < q) (h : Narrow s t i v) : Q.op v = 0 :=
  let ⟨_, a, b, c⟩ := h.out
  (Q.rep.ap a).eq_zero.mpr (Q.good.kills ht c b)

theorem kills_low (ht : t < q) (h : Low s t v) : Q.op v = 0 := by
  refine Germ.eq (fun i => ?_)
  obtain ⟨w, e, f⟩ := h i
  simpa only [Q.kills ht f] using Q.loc e

theorem smooths (h : Region i v) : Narrow s q i (v - Q.op v) :=
  ⟨h.sub (Q.loc.region h), _, v.p.sub (Q.rep.ap v.p),
    Q.good.smooths v.silk.all v.silk.ball (v.p.region.mp h)⟩

theorem smooths_low (v : Snow) : Low s q (v - Q.op v) :=
  fun i =>
    let e := wide_germ i v
    ⟨_, e.sub (Q.loc e), Q.smooths (wide_region i v)⟩

theorem above_fixed (h : Above s p v) : Q.op v = v := by
  refine (sub_eq_zero.mp (ip_ext (v := v - Q.op v) ?_)).symm
  intro i z g
  rw [sub_ip, Q.sym, ← ip_sub, h (((Q.smooths g).through p))]

theorem gentle : Gentle s Q.op where
  loc := Q.loc
  narrow := by
    intro t i v h
    rcases lt_or_ge t q with ht | ht
    · rw [Q.kills ht h]; exact .zero
    · simpa only [sub_sub_cancel] using h.sub ((Q.smooths h.region).mono ht)
  through := by
    intro p i v h
    simpa only [sub_sub_cancel] using h.sub ((Q.smooths h.region).through p)

end Gate

/-! ## Seam cutter -/

@[expose] def pen : SeasonSlot → Slide → Hy Mat
  | none, p => comb p
  | some _, _ => 1

def cut (s : SeasonSlot) (p : Slide) : Op := hoist (pen s p)

variable [CombAPI]

theorem comb_reg (p : Slide) : Reg (comb p) :=
  reg_of_shift ((CombAPI.steady p).shift.mono_budget finer)

theorem cut_rep (s : SeasonSlot) (p : Slide) : Rep (pen s p) (cut s p) := by
  apply Reg.rep
  cases s with
  | none => exact comb_reg p
  | some _ => exact Reg.one

theorem cut_one (e : Season) (p : Slide) : cut (some e) p = 1 :=
  (cut_rep (some e) p).eq .one (.of_forall rfl)

theorem cut_sym (s : SeasonSlot) (p : Slide) : SymmOp (cut s p) := by
  apply (cut_rep s p).symm
  cases s with
  | none => exact CombAPI.adj p
  | some _ => exact .of_forall MatOp.dag_one

theorem cut_free (s : SeasonSlot) (p : Slide) : Free (cut s p) := by
  cases s with
  | none => exact (cut_rep _ _).free (CombAPI.steady p)
  | some _ => rw [cut_one]; exact .one

theorem cut_loc (s : SeasonSlot) (p : Slide) : Local (cut s p) := by
  cases s with
  | none => exact (cut_rep _ _).on_germs (CombAPI.deep p)
  | some _ => rw [cut_one]; exact fun _ _ _ h => h

theorem cut_fixes (ht : t < p) (h : Through s t i v) : cut s p v = v := by
  cases s with
  | none =>
    obtain ⟨_, f, g⟩ := h.out
    exact (((cut_rep _ _).ap f).eq_iff f).mpr
      (CombAPI.kills g (RatioAPI.seam_lt ht _) (f.region.mp h.region))
  | some _ => rw [cut_one]; rfl

theorem Narrow.cut_fixes (h : Narrow s q i v) (p : Slide) : cut s p v = v :=
  let ⟨_, ht⟩ := exists_lt p
  Energy.cut_fixes ht (h.through _)

theorem Low.cut_fixes (h : Low s q v) (p : Slide) : cut s p v = v := by
  refine Germ.eq fun i => ?_
  obtain ⟨w, f, g⟩ := h i
  apply ((cut_loc s p) f).trans
  rw [g.cut_fixes]
  exact f.symm

theorem cut_through (s : SeasonSlot) (p : Slide) (h : Region i v) :
    Through s p i (cut s p v) := by
  refine ⟨(cut_loc s p).region h, ?_⟩
  rintro rfl
  exact ⟨_, (cut_rep _ _).ap v.p,
    CombAPI.smooths p v.silk.ball (v.p.region.mp h)⟩

theorem cut_gentle (s : SeasonSlot) (p : Slide) : Gentle s (cut s p) where
  loc := cut_loc s p
  narrow h := by rw [h.cut_fixes]; exact h
  through := by
    intro t i v h
    rcases lt_or_ge t p with ht | ht
    · rw [cut_fixes ht h]; exact h
    · exact (cut_through s p h.region).mono ht

theorem Above.cut_zero (h : Above s p v) : cut s p v = 0 :=
  ip_ext fun _ _ g => (cut_sym s p _ _).trans (h (cut_through s p g))

theorem above_cut (ht : t < p) (v : Snow) : Above s t (v - cut s p v) := by
  intro _ _ h
  rw [sub_ip, cut_sym, cut_fixes ht h, sub_self]

end

/-! ## Scale facts

We'll take an energy gain `gain = N ^ (-kap/4)`, with
`gain^2` in the error bounds. After recovery we only need
`stepGain = N ^ (-kap/10)` to take a step in the iteration.
-/

set_option linter.unusedSectionVars false

section
variable [Sparse]

namespace ScaleRules

theorem coarse_bit : m⁻¹ ≐[coarse] 1 := huge.same_poly
theorem faint_bit : 1 ≺[faint] m⁻¹ := huge.one_strict
attribute [scoped price_rule coarse] coarse_bit
attribute [scoped price_rule faint] faint_bit

end ScaleRules

open scoped Years.TimePrice ScaleRules

theorem gain_unit : N ^ (-kap/4) ≐[coarse] 1 := by price []
theorem step_unit : N ^ (-kap/10) ≐[coarse] 1 := by price []

def gain := ash (N ^ (-kap/4))
def stepGain := ash (N ^ (-kap/10))

theorem c_gain : Carry (N ^ (-kap/4)) gain := carry_ash gain_unit.1
theorem c_step : Carry (N ^ (-kap/10)) stepGain := carry_ash step_unit.1

theorem gain_pos : 0 < gain := c_gain.pos (by price []) gain_unit.2
theorem step_pos : 0 < stepGain := c_step.pos (by price []) step_unit.2
theorem gain_bound : gain ≾ 1 := c_gain.cost .one (by price [])
theorem gain_step : gain ≾ stepGain := c_gain.cost c_step (by price [])

theorem c_eps : Carry (N ^ (-kap/2)) (gain^2) :=
  c_gain.sq.congr (by
    apply Ev.of_forall
    intro
    rw [sq, ← Real.rpow_add N_pos]
    congr 1
    ring)

theorem eps_bound : gain^2 ≾ gain := by
  rw [sq]
  exact gain_bound.mul_left .rfl

theorem toll_eps : toll ≲[faint] N ^ (-kap/2) := by unfold toll; price []

theorem recovery_step :
    N ^ (kap/1000) * N ^ (-kap/4) ≲[faint] N ^ (-kap/10) := by price []

section
variable [Pace] [Timing]

/-- The positive rate in the commutator. -/
def rate : Ash := ash (g * sigma)

theorem rate_scale : g * sigma ≐[faint] 1 := by
  have s : M⁻¹ ≲[faint] 1 := by
    refine huge.bound_subpow_iff.mpr ?_
    intro r hr h
    obtain ⟨a, ha⟩ := std_zero_iff.mp hr
    price [ha, h]
  price [Timing.rates, s]

theorem c_rate : Carry (g * sigma) rate :=
  carry_ash (rate_scale.1.mono finer)

theorem rate_pos : 0 < rate := c_rate.pos (by price [Timing.rates]) (rate_scale.2.mono finer)
theorem rate_lb : 1 ≾ rate := Carry.one.cost c_rate rate_scale.2

variable [Span] [GoodSpan]

def coin (i : HPane) : Ash := ash (W (mark i))

theorem W_bound (i : HPane) : W (mark i) ≲[faint] m ^ (-3 : ℝ) := by
  price [Timing.W_amp (mark i), Timing.amp_lower (mark i), Timing.mu_lower (mark i)]

theorem c_coin (i : HPane) : Carry (W (mark i)) (coin i) :=
  carry_ash (((W_bound i).mono finer).trans (by price []))

theorem coin_nonneg (i : HPane) : 0 ≤ coin i :=
  (c_coin i).nonneg (.of_forall (W_pos _).le)

end

section
variable [Pace] [Timing] [Span] [GoodSpan] [RatioAPI]
variable {s : SeasonSlot}

theorem N_axle (hs : s ≠ some .medium) (q : Slide) (t : Hy ℝ) :
    N ≲[faint] axle s q t := by
  match s with
  | none =>
    simp only [axle]
    have h : Ev (-d ≤ slow t) := (Timing.slow_bound t).mono And.left
    have g : 1 ≲ Real.exp (iota * slow t) := by
      have l : Ev (-1 ≤ iota * slow t) := by price [h]
      have k : Ev (Real.exp (-1) ≤ Real.exp (iota * slow t)) := l.mono Real.exp_le_exp.mpr
      aprice [k]
    have a : N ≲[faint] N ^ (2 + (0.1 * q.val) * Years.b) := by price [q.property.1]
    simpa only [mul_one] using a.mul (faint.of_bound g)
  | some .medium => contradiction
  | some .hard =>
    refine .trans ?_ (RatioAPI.low_lt_axle .hard q t).bound
    simp only [Season.low]
    price []

theorem N_seam (p : Slide) (t : Hy ℝ) : N ≲[faint] seam p t :=
  (((N_axle (s := none) (by simp) p t).trans (RatioAPI.axle_wheel ..)).trans
    (RatioAPI.wheel_lt_boot p t).bound).trans (RatioAPI.boot_lt_seam p t).bound

end

/-! ### Auxiliary cutoff radii -/

structure Radius where
  val : Hy ℝ
  pos : Ev (0 < val)
  big : 1 ≺[faint] val
  poly : val ≲[coarse] 1

namespace Radius

theorem axes (r : Radius) : Axes r.val r.val :=
  ⟨r.big.bound, r.poly, r.big.bound, r.poly⟩

@[expose] def small : Radius where
  val := N ^ kap
  pos := by price []
  big := by price []
  poly := by price []

theorem small_gain : small.val⁻¹ ≲[faint] N ^ (-kap/2) :=
  show (N ^ kap)⁻¹ ≲[faint] N ^ (-kap/2) by price []

@[expose] def phase : Radius where
  val := N ^ (0.85 : ℝ)
  pos := by price []
  big := by price []
  poly := by price []

theorem phase_pos_band : Ev (2 * phase.val ≤ N ^ (0.9 : ℝ) / 32) := by
  simp only [phase]
  price []

@[expose] def lo (e : Season) : Radius where
  val := e.low
  pos := by cases e <;> simp only [Season.low] <;> price []
  big := by cases e <;> simp only [Season.low] <;> price []
  poly := by cases e <;> simp only [Season.low] <;> price []

@[expose] def hi (e : Season) : Radius where
  val := e.high
  pos := by cases e <;> simp only [Season.high] <;> price []
  big := by cases e <;> simp only [Season.high] <;> price []
  poly := by cases e <;> simp only [Season.high] <;> price []

section
variable [Pace] [Span] [GoodSpan] [RatioAPI]

theorem phase_wheel (q : Slide) (t : Hy ℝ) :
    wheel (some .medium) q t ≺[faint] phase.val := by
  have h : Season.medium.high ≲[faint] phase.val := by
    simp only [Season.high, phase]
    price []
  intro b
  exact RatioAPI.axle_lt_high _ q t (h.trans b)

theorem small_axle (s : SeasonSlot) (q : Slide) (t : Hy ℝ) :
    small.val ≲[faint] axle s q t := by
  have h := RatioAPI.axle_toll s q t
  simp only [toll] at h
  simp only [small]
  price [h, (RatioAPI.axes s q t).l_ne]

end

end Radius

/-! ## Isotropic auxiliary cuts -/

variable [BandAPI]

namespace Radius

variable (r : Radius)

def high : Op := hoist (hicut r.val)

theorem rep : Rep (hicut r.val) r.high := by
  apply Reg.rep
  exact fun k => ⟨k, .of_mbd (.of_forall (mbd_hicut ..))⟩

theorem deep [FlashGate] : Deep (hicut (I := WaveIx) r.val) :=
  deep_lam_high _ r.pos r.big.strict.bound

theorem sym : SymmOp r.high :=
  r.rep.symm (.of_forall (dag_hicut _))

theorem smooths (v : Snow) : Thin r.val r.val (v - r.high v) :=
  ⟨_, v.p.sub (r.rep.ap v.p), bw_sub_hicut r.pos r.axes v.silk.ball⟩

theorem kills {l p : Hy ℝ} (hp : p ≺[faint] r.val) (h : Thin l p v) :
    r.high v = 0 :=
  let ⟨_, f, g⟩ := h
  (r.rep.ap f).eq_zero.mpr (moot_hicut r.pos hp g)

theorem loc [GalaxyAPI] [BrightSky] [FlashGate] : Local r.high :=
  r.rep.on_germs r.deep

end Radius

variable [GalaxyAPI] [BrightSky] [RoughAPI] {l p : Hy ℝ}

theorem Thin.wide (h : Thin l p v) (i : HPane) : Thin l p (wide i v) :=
  let ⟨_, a, b⟩ := h
  ⟨_, (wide_rep i).ap a, b.rough₁ (smooth_Wide faint i).rough⟩

theorem Thin.one_of_sob (hx : Load x v) {c : Hy ℝ} (hc : c ≲[coarse] 1)
    (h : ∀ k : ℕ, OBall faint (full k) x c) : Thin 1 1 v :=
  ⟨_, hx, Band.of_sob .one (fun k => by simpa only [one_pow, one_mul] using h k) hc⟩

variable [Pace] [Span] [GoodSpan] [RatioAPI]

theorem Thin.low {s : SeasonSlot} {q : Slide} (h : Thin p p v)
    (a : ∀ t : Hy ℝ, p ≲[faint] axle s q t) : Low s q v :=
  fun i => ⟨_, wide_germ i _, wide_region i _, (h.wide i).widen
    (RatioAPI.axes ..).toAxes (a _) ((a _).trans (RatioAPI.axle_wheel ..))⟩

theorem Thin.ultra (h : Thin 1 1 v) (s : SeasonSlot) (q : Slide) : Low s q v :=
  h.low (fun _ => (RatioAPI.axes ..).l_lo)

theorem small_low (v : Snow) (s : SeasonSlot) (q : Slide) :
    Low s q (v - Radius.small.high v) :=
  (Radius.small.smooths v).low (Radius.small_axle s q)

variable [Kit] [GraphAPI] [Press] [Timing]

/-- A one-derivative smoothing error costs little when measured after a gate. -/
theorem Gate.after_gain {s : SeasonSlot} {q : Slide} (Q : Gate s q)
    (h : Rep A S) (g : OMB faint 1 (full 1) A 1) (v : Snow) :
    L (Q.op (S v)) ≾ gain^2 * L v := by
  obtain ⟨q', lt⟩ := exists_lt q
  have e := Q.kills_low lt (small_low (S v) s q')
  rw [map_sub, sub_eq_zero] at e
  rw [e]
  apply (Q.free.mass _).trans
  refine (Radius.small.rep.ap (h.ap v.p)).mass.cost (c_eps.mul v.p.mass) ?_
  have b : OMB faint (full 1) 1 (hicut (I := WaveIx) Radius.small.val) (N ^ (-kap/2)) :=
    (.trans (.of_mbd (Radius.small.pos.mono mbd_hicut_one)) Radius.small_gain)
  simpa only [one_mul] using (b.ap (g.ap (RBall.iff.mpr ⟨v.silk.ball.fits, .rfl⟩))).norm

end

/-! ## Halo agreement -/

@[expose] def HaloEq (i : HPane) (v w : Snow) :=
  ∀ j, Halo i j → Germ j v w

section
variable [GalaxyAPI]

theorem Local.halo (h : Local S) (g : HaloEq i v w) : HaloEq i (S v) (S w) :=
  fun j e => h (g j e)

theorem HaloEq.eq (h : HaloEq i v w) (f : Region i v) (g : Region i w) :
    v = w := by
  refine Germ.eq fun j => ?_
  by_cases e : Halo i j
  · exact h j e
  · exact (f j e).trans (g j e).symm

theorem HaloEq.sub {z : Snow} (h : HaloEq i v w) (g : HaloEq i u z) :
    HaloEq i (v-u) (w-z) :=
  fun j e => (h j e).sub (g j e)

theorem Region.recenter {j} (h : Region i v) (e : Halo i j) : Region j v :=
  fun k f => h k (fun g => f (e.symm.trans g))

theorem Region.near_zero {j} (h : Region i v) (f : Here j v) (e : ¬ Halo i j) : v = 0 :=
  f.eq_zero (h j e)

variable [Sparse] [Pace] [Span] [GoodSpan] [RatioAPI] [Timing]

theorem coin_halo {j} (e : Halo i j) : coin i ≾ coin j :=
  (c_coin i).cost (c_coin j) (faint.of_bound (RatioAPI.W_flow.halo e).1)

variable [Kit] [GraphAPI] [RoughAPI] [BrightSky] [BandAPI]

theorem wide_sym (i : HPane) : SymmOp (wide i) :=
  (wide_rep i).symm (.of_forall (Wide_narrow i).dag)

theorem wide_free (i : HPane) : Free (wide i) :=
  (wide_rep i).free (steady_faint (steady_Wide i))

theorem wide_gentle (s : SeasonSlot) (i : HPane) : Gentle s (wide i) :=
  (wide_rep i).gentle (smooth_Wide faint i).rough .rfl (deep_Wide i)

theorem stamp_gentle (s : SeasonSlot) (i : HPane) : Gentle s (stamp i) :=
  (stamp_rep i).gentle (smooth_pane faint i).rough .rfl (deep_pane i)

end

/-! ## Form perturbations and their composition

In the recovery we allow a commutator error bounded on L², plus
a contribution with gain in the path spaces. The two costs thus
appear in `Error`.
-/

@[expose] def bracket (S T : Op) := S*T - T*S

theorem br (S T : Op) (v : Snow) : bracket S T v = S (T v) - T (S v) := rfl

theorem Rep.br (h : Rep A S) (g : Rep B T) :
    Rep (A ⊚ B - B ⊚ A) (bracket S T) := (h.mul g).sub (g.mul h)

variable {S' T' U : Op}

theorem Adj.sub (h : Adj S S') (g : Adj T T') : Adj (S-T) (S'-T') := by
  intro v w
  rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_ip, ip_sub, h, g]

theorem Adj.add (h : Adj S S') (g : Adj T T') : Adj (S+T) (S'+T') := by
  intro v w
  rw [LinearMap.add_apply, LinearMap.add_apply, add_ip, ip_add, h, g]

section
variable [Kit]

@[expose] def Error (S : Op) : Prop :=
  ∀ ⦃v w : Snow⦄ ⦃a⦄,
    L v * L w ≾ a → gain^2 * (Z v * Z w) ≾ a → ip v (S w) ≾ a

namespace Error

theorem of_L (h : ∀ w : Snow, L (S w) ≾ L w) : Error S :=
  fun _ w _ a _ => (ip_bound ..).trans ((Cost.rfl.mul (h w)).trans a)

theorem add (h : Error S) (g : Error T) : Error (S+T) := by
  intro v w a l z
  rw [LinearMap.add_apply, ip_add]
  exact (h l z).add (g l z)

theorem sub (h : Error S) (g : Error T) : Error (S-T) := by
  intro v w a l z
  rw [LinearMap.sub_apply, ip_sub]
  exact (h l z).sub (g l z)

theorem left (h : Error S) (g : Adj T T') (e : Free T') : Error (T*S) := by
  intro v w a l z
  rw [Module.End.mul_apply, ← g.symm]
  exact h (((e.mass v).mul .rfl).trans l)
    ((Cost.rfl.mul ((e.path v).mul .rfl)).trans z)

theorem right (h : Error S) (e : Free T) : Error (S*T) :=
  fun _ w _ l z => h ((Cost.rfl.mul (e.mass w)).trans l)
    ((Cost.rfl.mul (Cost.rfl.mul (e.path w))).trans z)

theorem add_br (h : Error (bracket S U)) (g : Error (bracket T U)) :
    Error (bracket (S+T) U) := by
  rw [bracket, add_mul, mul_add, add_sub_add_comm]
  exact h.add g

end Error

variable [Pace] [Span]

/-- Operator pair for recovery against equation operator `U`. -/
structure Weave (s : SeasonSlot) (U S S' : Op) : Prop where
  adj : Adj S S'
  free : Free S
  back : Free S'
  forward : Gentle s S
  reverse : Gentle s S'
  error : Error (bracket U S)

variable {s : SeasonSlot}

theorem Weave.sym (h : SymmOp S) (f : Free S) (g : Gentle s S)
    (e : Error (bracket U S)) : Weave s U S S := ⟨h, f, f, g, g, e⟩

theorem Weave.mul (h : Weave s U S S') (g : Weave s U T T') :
    Weave s U (S*T) (T'*S') where
  adj := h.adj.mul g.adj
  free := h.free.mul g.free
  back := g.back.mul h.back
  forward := h.forward.mul g.forward
  reverse := g.reverse.mul h.reverse
  error := by
    have e := (h.error.right g.free).add (g.error.left h.adj h.back)
    simp only [bracket, sub_mul, mul_sub, mul_assoc, sub_add_sub_cancel] at e
    simpa only [bracket, mul_assoc] using e

end

/-! ## Further cost rules -/

variable {c d : Ash}

theorem Cost.of_nonneg (h : 0 ≤ a) (g : a ≤ b) (f : b ≾ c) : a ≾ c :=
  (.trans (.of_le h g) f)

theorem Cost.mul3 (x : a ≾ c) (y : b ≾ c) (z : d ≾ 1) :
    d * (a*b) ≾ c^2 := by
  rw [pow_two]
  exact z.mul_left (x.mul y)

theorem Cost.two : (2 : Ash) ≾ 1 := by
  rw [show (2 : Ash) = 1 + 1 by norm_num]
  exact .add .rfl .rfl

theorem Cost.of_twice (h : 2 * a ≾ b) : a ≾ b := by
  have f : (2 : Ash)⁻¹ ≾ 1 := .of_le (by norm_num) (by norm_num)
  simpa only [inv_mul_cancel_left₀ (by norm_num : (2 : Ash) ≠ 0)] using f.mul_left h

theorem Cost.max_zero (h : a ≾ b) : max 0 a ≾ b := by
  rcases le_total 0 a with g | g
  · rwa [max_eq_right g]
  · rw [max_eq_left g]; exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Energy
