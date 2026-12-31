module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreezeAction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Spinning the observer

For symmetry arguments (in particular varying observers through coil
geometry in ADS dann), here is how to change the observer of one wing.
Once again rotation is levered by spatial
radius. We require a weak compactness for chart fields, transverse to
the axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Breeze.Spin

set_option autoImplicit false

@[expose] public section
noncomputable section

open Rotate DSL Ultra ZoomCalc
open scoped Matrix

variable [Zoom] {r : Stave.Gear} {w η : ℝ}
variable {ρ : Type}
local notation "V" => (ρ → K)

/-- Moderate lever arm. -/
def Axis (x : K4) : Prop := Price 0 (x 1) ∧ Price 0 (x 2)

structure Compact (c : Chart K) : Prop where
  pad {x} : ¬ Axis x → c.pad x = 0
  back (j) {x y} : ¬ Axis x → ¬ Axis y → c.back j x = c.back j y
  share (j) {x y} : ¬ Axis x → ¬ Axis y → c.share j x = c.share j y

/-- We can also allow time dependence in the far fields. -/
structure CompactT (c : Chart K) : Prop where
  pad {x} : ¬ Axis x → c.pad x = 0
  back (j) {x y : K4} : x 0 = y 0 → ¬ Axis x → ¬ Axis y → c.back j x = c.back j y
  share (j) {x y : K4} : x 0 = y 0 → ¬ Axis x → ¬ Axis y → c.share j x = c.share j y

lemma Compact.time {c : Chart K} (h : Compact c) : CompactT c where
  pad := h.pad
  back j _ _ _ := h.back j
  share j _ _ _ := h.share j

/-! ## Widths -/

lemma axis_pos (t z : K) {x} (h : Axis x) : Axis ((Iso.az t z).pos x) := by
  simp only [Axis, Iso.pos_az, Matrix.cons_val]
  constructor <;> zprice [h.1, h.2]

lemma axis_pos_iff (t z : K) (x) : Axis ((Iso.az t z).pos x) ↔ Axis x := by
  refine ⟨fun h => ?_, axis_pos _ _⟩
  have := axis_pos (-t) (-z) h
  rwa [← Iso.symm_az, Iso.pos_symm_pos] at this

lemma width_axis_t [ElemTheory] {B S : Type} [Arcs B] [Reps B S] {f : V × K4 → B}
    (hf : UniformZ w f)
    (far : ∀ v, ∀ {x y : K4}, x 0 = y 0 → ¬ Axis x → ¬ Axis y → f (v, x) = f (v, y))
    (hw : 0 ≤ w) (a b : ρ) :
    UniformZ w (fun p : V × K4 => f (p.1, (Iso.az (p.1 a) (p.1 b)).pos p.2)) where
  lifts := hf.lifts.comp (.pair LiftsOn.id.fst (Iso.pos_lifts
    (LiftsOn.id.fst.apply _) (LiftsOn.id.fst.apply _) LiftsOn.id.snd)) (Set.mapsTo_univ ..)
  hol p g hg hd := by
    by_cases e : Axis p.2
    · apply (hf.hol (p.1, (Iso.az (p.1 a) (p.1 b)).pos p.2)).arc
      · apply hg.fst.pair
        apply Iso.pos_arc (y := p.1 b) (hg.fst.apply _) (hg.fst.apply _) hg.snd
        intro t ht
        have h : High w (g t - p) := hd ht
        exact (h.fst.apply b).mono hw
      · intro t ht
        have h : High w (g t - p) := hd ht
        exact h.fst.pair (Iso.pos_high_sub (h.fst.apply _) (h.fst.apply _) h.snd e.1 e.2)
    · -- In the far field use an unrotated proxy.
      let q (z : V × K4) : K4 := ![z.2 0 + z.1 a, p.2 1, p.2 2, p.2 3]
      have aq : Arc (fun t => q (g t)) := by
        apply arc_pi_iff.mpr
        intro i
        fin_cases i
        · exact (hg.snd.apply 0).add (hg.fst.apply a)
        · exact Arc.const _
        · exact Arc.const _
        · exact Arc.const _
      have mq : Set.MapsTo (fun t => ((g t).1, q (g t))) delta (disc w (p.1, q p)) := by
        intro t ht
        have h : High w (g t - p) := hd ht
        rw [mem_disc]
        refine h.fst.pair (high_pi_iff.mpr fun i => ?_)
        fin_cases i
        · change High w (((g t).2 0 + (g t).1 a) - (p.2 0 + p.1 a))
          rw [add_sub_add_comm]
          exact (h.snd.apply 0).add (h.fst.apply a)
        all_goals simp [q]
      refine ((hf.hol _).arc (hg.fst.pair aq) mq).congr fun t ht => ?_
      have he : ¬ Axis (g t).2 := by
        intro hx
        have h : High w (g t - p) := hd ht
        have hi (i) : High w ((g t).2 i - p.2 i) := h.snd.apply i
        apply e
        exact ⟨by zprice [hi 1, hw, hx.1], by zprice [hi 2, hw, hx.2]⟩
      refine far _ ?_ e ((axis_pos_iff ..).not.mpr he)
      rw [Iso.pos_az]
      rfl

lemma width_axis [ElemTheory] {B S : Type} [Arcs B] [Reps B S] {f : V × K4 → B}
    (hf : UniformZ w f)
    (far : ∀ v, ∀ {x y}, ¬ Axis x → ¬ Axis y → f (v, x) = f (v, y))
    (hw : 0 ≤ w) (a b : ρ) :
    UniformZ w (fun p : V × K4 => f (p.1, (Iso.az (p.1 a) (p.1 b)).pos p.2)) :=
  width_axis_t hf (fun v _ _ _ => far v) hw a b

/-! ## Chart velocities -/

lemma velocity [ElemTheory] {A : Type} [Add A] [SMul K A] {x h : A}
    {t z : A → K} {f : A → K4} {i j u}
    (ht : HasDifZ t x h i) (hz : HasDifZ z x h j) (hf : HasDifZ f x h u)
    (hi : Price η i) (hj : Price η j) (hu : Price η u) (ax : Axis (f x)) :
    ∃ v, HasDifZ (fun x => (Iso.az (t x) (z x)).pos (f x)) x h v ∧ Price η v := by
  have k (n : Fin 4) :
      ∃ v, HasDifZ (fun x => (Iso.az (t x) (z x)).pos (f x) n) x h v ∧ Price η v := by
    simp only [Iso.pos_az]
    fin_cases n
    · exact ⟨_, (hf.apply 0).add ht, (hu.apply 0).add hi⟩
    · exact ⟨_, (hz.cos.mul (hf.apply 1)).sub (hz.sin.mul (hf.apply 2)),
        by zprice [hj, hu, ax.1, ax.2]⟩
    · exact ⟨_, (hz.sin.mul (hf.apply 1)).add (hz.cos.mul (hf.apply 2)),
        by zprice [hj, hu, ax.1, ax.2]⟩
    · exact ⟨_, hf.apply 3, hu.apply 3⟩
  choose v d p using k
  exact ⟨v, hasDifZ_pi_iff.mpr d, price_pi_iff.mpr p⟩

section
variable {c : Chart K} {p : Warp K} (i : Iso) {x y : Coord K}

lemma same : (chart i c).Same x y ↔ c.Same x y :=
  ⟨fun h => ⟨h.left, h.right, Function.LeftInverse.injective i.pos_pos_symm h.pos⟩, fun h =>
    ⟨h.left, h.right, congrArg i.symm.pos h.pos⟩⟩

lemma warp_legal (h : p.Legal c) : p.Legal (chart i c) :=
  { h with
    deck_slope := fun e => h.deck_slope ((same i).mp e)
    deck_g := fun e => h.deck_g ((same i).mp e)
    deck_plus := fun e => h.deck_plus ((same i).mp e)
    deck_minus := fun e => h.deck_minus ((same i).mp e) }

lemma chart_legal [ArcTheory] (h : c.Legal) (reg : ∀ a, HolAt c.pos a) :
    (chart i c).Legal where
  light := h.light
  pad _ := h.pad _
  share _ _ := h.share _ _
  sum_share := h.sum_share
  pad_at hx := by simpa only [chart, Iso.pos_pos_symm] using h.pad_at hx
  pos_back hx hj := by
    simp only [chart] at *
    rw [h.pos_back hx hj, Iso.pos_symm_pos]
  light_back := h.light_back
  deck_snd e := h.deck_snd ((same i).mp e)
  deck_light e := h.deck_light ((same i).mp e)
  deck_pos e _ hx := congrArg i.symm.pos (h.deck_pos ((same i).mp e) hx)
  deck_dif e := by
    funext v
    rw [chart_dif_pos _ _ _ _ (reg _), chart_dif_pos _ _ _ _ (reg _),
      h.deck_dif ((same i).mp e)]

end

variable [ArcTheory] [Finite ρ]

lemma chart_reg {c : V → Chart K} (hc : Chart.Quality w η c) (v a) :
    HolAt (c v).pos a :=
  have d : HolAt _ _ := ⟨_, hc.pos.hol (v, a)⟩
  d.comp ((HolAt.const v).pair .id)

theorem chart_quality_t [ElemTheory] {c : V → Chart K}
    (hw : 0 ≤ w) (he : 0 ≤ η) (hc : Chart.Quality w η c)
    (hk : ∀ v, CompactT (c v)) (a b : ρ) :
    Chart.Quality w η (fun v => chart (Iso.az (v a) (v b)) (c v)) where
  legal v := chart_legal _ (hc.legal v) (chart_reg hc v)
  pos := by
    simp only [chart, Iso.symm_az]
    refine ⟨Iso.pos_lifts (LiftsOn.id.fst.apply _).neg
      (LiftsOn.id.fst.apply _).neg hc.pos.lifts, fun p g hg hd => ?_⟩
    apply Iso.pos_arc (y := -(p.1 b)) (hg.fst.apply a).neg (hg.fst.apply b).neg
      ((hc.pos.hol p).arc hg hd)
    intro t ht
    have h : High w (g t - p) := hd ht
    rw [mem_disc, ← neg_sub']
    exact ((h.fst.apply b).mono hw).neg
  back j := width_axis_t (hc.back j) (fun v => (hk v).back j) hw a b
  share j := width_axis_t (hc.share j) (fun v => (hk v).share j) hw a b
  light := hc.light
  pad := width_axis hc.pad (fun v _ _ hx hy => ((hk v).pad hx).trans ((hk v).pad hy).symm) hw a b
  dif_pos {v x} hx u hp := by
    change 0 < (c v).light x at hx
    simp only [chart, Iso.symm_az]
    have ax : Axis ((c v).pos x) := by
      by_contra e
      rw [← (hc.legal v).pad_at hx, (hk v).pad e] at hx
      exact lt_irrefl _ hx
    have hv : HolAt _ _ := ⟨_, hc.pos.hol (v, x)⟩
    have hn := hp.mono (neg_nonpos.mpr he)
    have hu : HasDifZ (fun x => x) (v, x) u u := .id
    obtain ⟨_, d, p⟩ := velocity (hu.fst.apply a).neg (hu.fst.apply b).neg
      (hv.hasDifZ _) (hn.fst.apply a).neg (hn.fst.apply b).neg (hc.dif_pos hx hp) ax
    rwa [d.difZ]
  dif_back {v j x} hx hj u hp := by
    simp only [chart] at *
    have ax : Axis x := (axis_pos_iff _ _ _).mp
      (by_contradiction fun e => hx.ne' ((hk v).pad e))
    have hu : HasDifZ (fun x => x) (v, x) u u := .id
    obtain ⟨_, d, p⟩ := velocity (hu.fst.apply a)
      (hu.fst.apply b) hu.snd (hp.fst.apply a) (hp.fst.apply b) hp.snd ax
    rw [((hu.fst.pair d).comp ⟨_, (hc.back j).hol _⟩).difZ]
    exact hc.dif_back hx hj (hp.fst.pair p)

theorem wing_quality_t [ElemTheory] {f : V → Wing K}
    (hb : 0 ≤ r.b) (hc : Wing.Quality r f) (hk : ∀ v, CompactT (f v).chart) (a b : ρ) :
    Wing.Quality r (fun v => wing (Iso.az (v a) (v b)) (f v)) :=
  { hc with
    chart := chart_quality_t hb hb hc.chart hk a b
    warp := { hc.warp with legal := fun v => warp_legal _ (hc.warp.legal v) }
    rates := fun hx => { hc.rates hx with } }

theorem chart_quality [ElemTheory] {c : V → Chart K}
    (hw : 0 ≤ w) (he : 0 ≤ η) (hc : Chart.Quality w η c)
    (hk : ∀ v, Compact (c v)) (a b : ρ) :
    Chart.Quality w η (fun v => chart (Iso.az (v a) (v b)) (c v)) :=
  chart_quality_t hw he hc (fun v => (hk v).time) a b

theorem wing_quality [ElemTheory] {f : V → Wing K}
    (hb : 0 ≤ r.b) (hc : Wing.Quality r f) (hk : ∀ v, Compact (f v).chart) (a b : ρ) :
    Wing.Quality r (fun v => wing (Iso.az (v a) (v b)) (f v)) :=
  wing_quality_t hb hc (fun v => (hk v).time) a b

/-! ## The pose -/

section
variable (i : Iso)

omit [ArcTheory] in
lemma m_price : Price 0 i.m := by
  refine price_matrix_iff.mpr fun j k => ?_
  have t : i.m j k ^ 2 ≤ 1 := by
    rw [← Matrix.one_apply_eq k, ← i.orth, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, ← pow_two]
    exact Finset.single_le_sum (f := fun r => i.m r k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  zprice +sign [t]

omit [ArcTheory] in
lemma m_low : Low 0 i.m.det := by
  have t : i.m.det ^ 2 = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, pow_two]
      using congrArg Matrix.det i.orth
  zprice [t]

structure Regular (f : Wing K) : Prop where
  pos (a) : HolAt f.chart.pos a
  hit (p) : HolAt (Function.uncurry f.hit) p

variable {f : Wing K} (reg : Regular f)
include reg

theorem wing_jac (z a) : (wing i f).jac z a = i.mᵀ * f.jac z a := by
  ext j k
  have h := (((reg.hit (z, a)).hasDifZ (f.direction a k)).linear
    (Matrix.mulVecLin i.mᵀ)).add (.const i.symm.a)
  rw [add_zero] at h
  exact congrFun h.difZ j

lemma wing_frame (δ z a) : (wing i f).frame δ z a = i.mᵀ * f.frame δ z a := by
  rw [Wing.frame, wing_jac i reg, mul_assoc]
  rfl

lemma wing_metric (g δ z a) : (wing i f).metric (base i g) δ z a = f.metric g δ z a := by
  simp only [Wing.metric, wing_frame i reg, Matrix.transpose_mul, Matrix.transpose_transpose,
    base, wing_hit, Iso.pos_pos_symm]
  simp only [mul_assoc]
  rw [← mul_assoc i.m, i.orth', one_mul, ← mul_assoc i.m, i.orth', one_mul]

lemma wing_screen (g δ z) : (wing i f).screen (base i g) δ z = f.screen g δ z := by
  funext a
  rw [Wing.screen, wing_metric i reg, Wing.screen]

variable {g : K4 → RM} {a : Coord K} {z : K}

lemma wing_pose (h : f.Pose r g z a) : (wing i f).Pose r (base i g) z a :=
  { h with
    jac := by
      rw [wing_jac i reg]
      zprice [m_price i, h.jac]
    jac_low := by
      rw [wing_jac i reg, Matrix.det_mul, Matrix.det_transpose]
      zprice [m_low i, h.jac_low]
    jac_small := by
      rw [wing_jac i reg, wing_jac i reg, ← mul_sub]
      zprice [m_price i, h.jac_small]
    rosen := fun j => by rw [wing_metric i reg]; exact h.rosen j
    screen := by rw [wing_screen i reg]; exact h.screen
    screen_inv := by rw [wing_screen i reg]; exact h.screen_inv
    orthonormal := by rw [wing_screen i reg]; exact h.orthonormal
    dif_w := by rw [wing_screen i reg]; exact h.dif_w
    dif_pol := by rw [wing_screen i reg]; exact h.dif_pol }

lemma wing_calibration (h : f.Calibration r g a) :
    (wing i f).Calibration r (base i g) a :=
  { h with
    q_pos := by rw [wing_screen i reg]; exact h.q_pos
    q_low := by rw [wing_screen i reg]; exact h.q_low }

theorem legal (h : Wing.Legal r g f) : Wing.Legal r (base i g) (wing i f) :=
  { h with
    chart := chart_legal i h.chart reg.pos
    warp := warp_legal i h.warp
    aperture := { h.aperture with }
    diagram := { h.diagram with }
    periods := { h.periods with }
    plain := fun e => { h.plain e with }
    deck := fun ha e =>
      let d := h.deck ha ((same i).mp e)
      { d with shift := fun hx => (same i).mpr (d.shift hx) }
    pose := fun hz ha => wing_pose i reg (h.pose hz ha)
    calibration := fun ha => wing_calibration i reg (h.calibration ha)
    mesh := fun ha => { h.mesh ha with } }

end

variable {f : (ρ → K) → Wing K}

theorem regular (h : Wing.Quality r f) (v) : Regular (f v) where
  pos := chart_reg h.chart v
  hit p := by
    have d : HolAt (fun x => (f v).skew x.1 x.2) p := by
      refine ⟨max r.offset r.b, fun g hg hd => ?_⟩
      apply (h.skew.hol p.1 (v, p.2)).arc (hg.fst.pair ((Arc.const v).pair hg.snd))
      intro t ht
      have hx := hd ht
      rw [mem_disc] at hx
      have hz : High r.b (v - v) := by rw [sub_self]; exact .zero
      exact ⟨hx.fst.mono (le_max_left ..), hz.pair (hx.snd.mono (le_max_right ..))⟩
    exact (chart_reg h.chart v _).comp (HolAt.id.snd.add d)

theorem wing_legal (h : Wing.Quality r f) {v g}
    (hc : Wing.Legal r g (f v)) (i : Iso) : Wing.Legal r (base i g) (wing i (f v)) :=
  legal i (regular h v) hc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Breeze.Spin
