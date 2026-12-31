module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif

/-!
# Proof of the sharp primitive estimate

* Convert affine parameter into a cheaper replacement parametrization,
  which has better conditioning in terms of spacetime. Show along
  a probe encountering light that the replacement coordinates in
  fact move very little: use the inverse differential estimate
  rather than a bound from direct coordinate conversion.
* Integrate with respect to the replacement affine difference, so
  sibling position motion along the probe is small just where needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open DSL ZoomCalc Set

namespace CoreProof

variable [Zoom]

section
variable {x : K} {b η p : ℝ}

theorem price01 (h : x ∈ Icc 0 1) : Price 0 x :=
  Price.one.of_le h.1 h.2

theorem price11 (h : x ∈ Icc (-1) 1) : Price 0 x :=
  Price.one.of_abs_le (by rw [abs_one]; exact abs_le.mpr h)

theorem price_far (hb : 0 < b) (h : Price (-b) x) : -far b < x ∧ x < far b := by
  have h' := (h.high (show -2 * b < -b by linarith)).abs_lt (ExactPrice.mon _).low
  rw [abs_of_pos (mon_pos _)] at h'
  exact abs_lt.mp h'

theorem rich_implies [ArcTheory] {c : Chart K} (h : Chart.Rich b η c)
    {a} (ha : 0 < c.light a)
    (v) (hv : Price (p + η) (difZ c.pos a v)) :
    Price p v := by
  rw [← h.inv_pos ha v]
  refine Price.sum fun j _ => ?_
  have pad : 0 < c.pad (c.pos a) := h.pad_at ha ▸ ha
  have hs := h.share j (c.pos a)
  rcases hs.1.eq_or_lt with e | pos
  · rw [← e, zero_smul]
    exact .zero
  · have hb := Flight.price_dif ((h.back j).holAt _) (fun _ => h.dif_back pad pos) hv
    rw [add_comm, add_neg_cancel_right] at hb
    exact zero_add p ▸ (price01 hs).smul hb

end

/-! ## Coordinate conversion -/

abbrev V := Unit → K
abbrev Joint := V × Coord K

variable {b η c r : ℝ}

section
variable {d : V → Chart K} {w : V → Warp K} {x : K → Joint}

theorem bend (hw : Warp.Vision b c d w) (hr : 0 ≤ r) (hx : Flight (r + b) x) :
    Flight r (fun t => Warp.bendAt w (x t)) :=
  hx.via zero_mem_delta ((hw.bend.mono' (le_add_of_nonneg_left hr)).hol _) (hw.maps_bend hr _)

theorem unbend (hw : Warp.Vision b c d w) (hr : 0 ≤ r) (hx : Flight (r + b) x) :
    Flight r (fun t => Warp.unbendAt w (x t)) :=
  hx.via zero_mem_delta ((hw.unbend.mono' (le_add_of_nonneg_left hr)).hol _) (hw.maps_unbend hr _)

end

def C (f : K → Wing K) (z : V) := (f (z ())).chart
def W (f : K → Wing K) (z : V) := (f (z ())).warp

/-- Bundle the replacement chart geometry. -/
structure Kit (f : K → Wing K) (b η : ℝ) where
  d : V → Chart K
  w : V → Warp K
  c : ℝ
  sharp : Sharp f b η
  D : Chart.Vision b η d
  quality : Chart.Quality b η d
  new : Warp.Vision b b d w
  old : Warp.Vision b c (C f) (W f)
  pos (z a) : (C f z).pos ((W f z).unbend a) = (d z).pos ((w z).unbend a)
  light (z a) : (C f z).light ((W f z).unbend a) = (d z).light ((w z).unbend a)

variable {f : K → Wing K}

theorem hasKit [ChartTheory] (h : Sharp f b η) : Nonempty (Kit f b η) := by
  obtain ⟨c, hc, old⟩ := h.warp
  obtain ⟨d, w, D, new, pos, light⟩ := h.replace
  have hb := h.pos.le
  exact ⟨⟨d, w, c, h, D.chartVision hb h.fee, D, new.warpVision hb hb,
    old.warpVision hb hc, pos, light⟩⟩

def z (p : Pos) : V := fun _ => p.1

namespace Kit
variable (m : Kit f b η)

/-- Convert a probe coordinate into replacement coordinates. -/
def root (p : Pos) : Coord K :=
  (m.w (z p)).unbend ((W f (z p)).bend p.2.2)

/-- Convert back. -/
def back (i : Joint) : Coord K :=
  (W f i.1).unbend ((m.w i.1).bend i.2)

theorem back_root (p : Pos) : m.back (z p, m.root p) = p.2.2 := by
  simp only [back, root, (m.new.rich _).bend_unbend, (m.old.rich _).unbend_bend]

theorem root_pos (p : Pos) :
    (m.d (z p)).pos (m.root p) = center f p := by
  rw [root, ← m.pos, (m.old.rich _).unbend_bend]
  rfl

theorem root_bright (p : Pos) :
    Stave.Bright ((m.d (z p)).light (m.root p)) ↔ On f p := by
  rw [root, ← m.light, (m.old.rich _).unbend_bend]
  rfl

/-- Sibling in replacement joint coordinates. -/
def move (p : Pos) (u : K) : Joint :=
  (z p, p.2.2.1, (m.root p).2 + u)

/-- Sibling in original coordinates. -/
def sib (p : Pos) (u : K) : Pos :=
  (p.1, p.2.1, m.back (m.move p u))

theorem root_sib (p : Pos) (u : K) : m.root (m.sib p u) = (m.move p u).2 := by
  change (m.w (z p)).unbend ((W f (z p)).bend
    ((W f (z p)).unbend ((m.w (z p)).bend _))) = _
  rw [(m.old.rich _).bend_unbend, (m.new.rich _).unbend_bend]

theorem sib_zero (p : Pos) : m.sib p 0 = p := by
  have e : m.move p 0 = (z p, m.root p) := by rw [move, add_zero]; rfl
  rw [sib, e, back_root]

/-! ### Motion estimate -/

variable {R u : ℝ} {γ : K → Pos}

/-- Sharp motion plus light on the whole arc. -/
theorem root_motion [ArcTheory] [ChartTheory]
    (hR : 8 * b ≤ R) (hγ : Probe f (R + 3 * η) u γ)
    (on : ∃ t ∈ delta, On f (γ t)) :
    Flight (R + η) (fun t => (z (γ t), m.root (γ t))) ∧
      ∀ t ∈ delta, On f (γ t) := by
  obtain ⟨s, hs, os⟩ := on
  have hb := m.sharp.pos.le
  have hη := m.sharp.fee
  have hz : Flight (R + 3 * η) (fun t => z (γ t)) :=
    Flight.pi fun _ => hγ.flight_v
  -- Direct conversion: coarse but sufficient for estimating light.
  have broad : Flight b (fun t => (z (γ t), m.root (γ t))) := by
    exact unbend m.new hb (bend m.old (add_nonneg hb hb)
      ((hz.mono (by linarith)).pair (hγ.flight_a.mono (by linarith))))
  have hl := broad.comp_price (p := 0) le_rfl m.quality.light
    (fun i => price01 ((m.quality.legal i.1).light i.2))
  rw [add_sub_cancel_right] at hl
  have bright t (ht : t ∈ delta) :=
    hl.bright ht hs ((m.root_bright _).mpr os)
  have hpos t (ht : t ∈ delta) := (visible_iff.mpr (bright t ht)).pos
  refine ⟨(hz.mono (by linarith)).pair ?_, fun t ht => (m.root_bright _).mp (bright t ht)⟩
  -- Inverse estimate via position.
  refine Flight.implicitMotion (k := fun i : Joint => (m.d i.1).pos i.2) (η := η)
    (hz.mono (by linarith)) broad.snd.arc
    ⟨broad.arc_comp m.quality.pos, ?_⟩ (fun _ _ => m.quality.pos.holAt _)
    (fun t ht _ => m.quality.dif_pos (hpos t ht))
    (fun t ht => rich_implies (m.D.rich _) (hpos t ht))
  intro t ht
  dsimp
  rw [root_pos, root_pos]
  exact (hγ.x ht).mono (by linarith)

theorem move_motion
    (rooted : Flight (R + η) (fun t => (z (γ t), m.root (γ t)))) (s : K) :
    Flight (R + η) (fun t => m.move (γ t) s) :=
  rooted.fst.pair (rooted.snd.fst.pair (rooted.snd.snd.add (.const s)))

/-- Sibling at fixed replacement affine difference, if ever bright,
forms a probe. -/
theorem sib_probe [ChartTheory]
    (hR : 8 * b ≤ R) (hγ : Probe f (R + 3 * η) u γ)
    {s} (hm : Flight (R + η) (fun t => m.move (γ t) s))
    {t} (ht : t ∈ delta) (on : On f (m.sib (γ t) s)) :
    Probe f R u (fun t => m.sib (γ t) s) := by
  have hb := m.sharp.pos.le
  have he := m.sharp.fee
  have h2 : 0 ≤ R / 2 := by linarith
  have ha : Flight (R / 2) (fun t => m.back (m.move (γ t) s)) :=
    (unbend m.old h2 (bend m.new (add_nonneg h2 hb) (hm.mono (by linarith)))).snd
  refine ⟨hγ.flight_v.arc.pair (hγ.flight_lam.arc.pair ha.arc),
    (hγ.flight_v.mono (by linarith)).high, hγ.lam, ha.high, ?_⟩
  have light := visible_iff.mpr ((m.root_bright _).mpr on)
  rw [root_sib] at light
  have motion := hm.via ht ((m.D.embark.mono' (by linarith)).hol _)
    (m.D.maps_embark (by linarith) light)
  intro q hq
  rw [← m.root_pos, ← m.root_pos, root_sib, root_sib]
  exact motion.snd.high hq

/-! ## Tails outside light -/

/-- Vary the last coordinate. -/
def along (p : Pos) (s : K) : Pos :=
  (p.1, p.2.1, p.2.2.1, s)

/-- Gap between two points, measured in replacement affine parameter. -/
def gap (p : Pos) (s : K) : K :=
  (m.root (along p s)).2 - (m.root p).2

/-- Original affine parameter of the sibling. -/
def atGap (p : Pos) (u : K) : K :=
  (m.sib p u).2.2.2

theorem gap_atGap (p : Pos) (s : K) : m.gap p (m.atGap p s) = s := by
  change (m.root (m.sib p s)).2 - _ = _
  rw [root_sib]
  exact add_sub_cancel_left _ _

theorem mono_gap (p : Pos) : Monotone (m.gap p) := by
  intro s t h
  exact sub_le_sub_right
    (((m.new.rich (z p)).strictMono_aff p.2.2.1).monotone
      (((m.old.rich (z p)).strictMono_slope p.2.2.1).monotone h)) _

theorem price_aff (v l) {x y} (hx : Price 0 x) (hy : Price 0 y) :
    Price (-b) ((m.w v).aff (l, x) - (m.w v).aff (l, y)) := by
  by_cases h : x = y
  · rw [h, sub_self]
    exact .zero
  · have ha := ((m.new.rich v).sec_aff l x y).mul (hx.sub hy)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr h), add_zero] at ha

/-- Along a bright ruling base, between the cutoff and
its sibling-coordinate version (as point on the same ruling),
there is no appreciable light. -/
theorem dark {y} (hy : y = -far b ∨ y = far b)
    {p} (hp : On f p) {s} (hs : s ∈ uIcc y (m.atGap p y)) :
    ¬ On f (along p s) := by
  intro on
  obtain ⟨lo, hi⟩ : -far b < s ∧ s < far b :=
    price_far m.sharp.pos (m.sharp.extent on)
  have price : Price (-b) (m.gap p s) :=
    m.price_aff (z p) p.2.2.1 (price11 (m.sharp.slope on)) (price11 (m.sharp.slope hp))
  obtain ⟨lo', hi'⟩ := price_far m.sharp.pos price
  rcases hy with rfl | rfl
  · have h := m.mono_gap p ((le_max_iff.mp hs.2).resolve_left lo.not_ge)
    rw [gap_atGap] at h
    exact lo'.not_ge h
  · have h := m.mono_gap p ((min_le_iff.mp hs.1).resolve_left hi.not_ge)
    rw [gap_atGap] at h
    exact hi'.not_ge h

/-! ## Change of variables -/

def toTime (i : Joint) : K :=
  (m.back i).2

theorem reg : UniformZ (b + b) m.toTime :=
  have hb := m.sharp.pos.le
  (m.old.unbend.comp (m.new.bend.mono' (le_add_of_nonneg_right hb))
    (m.new.maps_bend hb)).snd.snd

def jac (i : Joint) : K :=
  difZ m.toTime i (0, 0, 1)

theorem lifts_move (p) {s} : LiftsOn (m.move p) s :=
  LiftsOn.const (z p) |>.pair ((LiftsOn.const p.2.2.1).pair ((LiftsOn.const _).add .id))

theorem lifts_atGap (p) {s} : LiftsOn (m.atGap p) s :=
  m.reg.lifts.comp (m.lifts_move p) (mapsTo_univ ..)

variable [ArcTheory]

theorem hasDifZ (p s) :
    HasDifZ (m.atGap p) s 1 (m.jac (m.move p s)) := by
  have hl : HolAt (fun d => (m.root p).2 + d) s :=
    (HolAt.const _).add .id
  have hp := (HolAt.const p.2.2.1).pair hl
  have hm := (HolAt.const (z p)).pair hp
  have ht := m.reg.holAt (m.move p s)
  have hd := (ht.comp hm).hasDifZ 1
  rw [ht.difZ_comp hm] at hd
  unfold move at hd
  rw [(HolAt.const _).difZ_pair hp, (HolAt.const _).difZ_pair hl,
    (HolAt.const _).difZ_add .id, difZ_id] at hd
  simp only [difZ_const, zero_add] at hd
  exact hd

variable [TransferTheory] [FilterTheory]

theorem jac_reg : UniformZ (b + b) m.jac :=
  m.reg.difZ_dir _

theorem lifts_jac (p) {s} : LiftsOn (fun d => m.jac (m.move p d)) s :=
  m.jac_reg.lifts.comp (m.lifts_move p) (mapsTo_univ ..)

variable [IntegrationTheory]
variable {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A A'] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable {F : Pos → A}

/-- Integration in the sibling difference instead of the
original affine parameter. -/
theorem subst (hl : Lifts F) (hs : ∀ p, F p ≠ 0 → On f p)
    {y} (hy : y = -far b ∨ y = far b) {p} (hp : On f p) :
    (∫ᶻ s in y..0, m.jac (m.move p s) • F (m.sib p s)) = prim y F p := by
  let g := fun t => F (along p t)
  have hg : Lifts g :=
    hl.comp ((LiftsOn.const p.1).pair ((LiftsOn.const p.2.1).pair
      ((LiftsOn.const p.2.2.1).pair .id))) (mapsTo_univ ..)
  have tail : integralZ (boxZ y (m.atGap p y)) g = 0 := by
    refine (integralZ_congr ?_).trans (integralZ_zero _)
    rw [boxZ_set_k]
    exact fun _ ht => not_ne_iff.mp fun h => m.dark hy hp ht (hs _ h)
  change (∫ᶻ s in y..0, m.jac (m.move p s) • g (m.atGap p s)) =
    integralZ (boxZ y p.2.2.2) g
  rw [boxZ_subst hg (m.lifts_atGap p) (m.lifts_jac p) (fun _ _ => m.hasDifZ _ _)]
  have e : m.atGap p 0 = p.2.2.2 := by rw [atGap, sib_zero]
  rw [e]
  nth_rewrite 1 [← zero_add (integralZ _ g)]
  rw [← tail]
  exact boxZ_add_k (hg.mono (subset_univ _))

/-! ## Conclusion -/

variable [ChartTheory]

include m in
theorem conclude (hR : 8 * b ≤ R) (hF : Woven f R u F) (hs : ∀ p, F p ≠ 0 → On f p)
    {y} (hy : y = -far b ∨ y = far b) :
    BrightWoven f (R + 3 * η) u (prim y F) where
  lifts := by
    refine liftsOn_boxZ (f := fun p t => F (along p t))
      (.const y) LiftsOn.id.snd.snd.snd ?_
    exact hF.lifts.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
      (LiftsOn.id.fst.snd.snd.fst.pair LiftsOn.id.snd))) (mapsTo_univ ..)
  arc γ h := by
    obtain ⟨hγ, hon⟩ := h
    obtain ⟨rooted, bright⟩ := m.root_motion hR hγ hon
    have hb : b + b ≤ R + η := by linarith [m.sharp.pos, m.sharp.fee]
    refine Arc.congr ?_ fun t ht => m.subst hF.lifts hs hy (bright t ht)
    refine arc_integralZ_finite (fun s _ => ?_) (fun t _ => ?_)
    · have hm := m.move_motion rooted s
      refine ((hm.mono hb).arc_comp m.jac_reg).smul ?_
      by_cases h : ∃ t ∈ delta, F (m.sib (γ t) s) ≠ 0
      · obtain ⟨_, ht, ne⟩ := h
        exact hF.arc (m.sib_probe hR hγ hm ht (hs _ ne))
      · push Not at h
        exact (Arc.const 0).congr fun t ht => (h t ht).symm
    · exact (m.lifts_jac _).smul (hF.lifts.comp
        (.pair (.const _) (.pair (.const _) (.pair (.const _) (m.lifts_atGap _)))) (mapsTo_univ ..))

end Kit

end CoreProof

public theorem provideCore [ArcTheory] [IntegrationTheory] [TransferTheory]
    [FilterTheory] [ChartTheory] : CoreTheory where
  bounds h hR hF hs := by
    obtain ⟨m⟩ := CoreProof.hasKit h
    exact ⟨m.conclude hR hF hs (.inl rfl), m.conclude hR hF hs (.inr rfl)⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ribbon.provideCore

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon
