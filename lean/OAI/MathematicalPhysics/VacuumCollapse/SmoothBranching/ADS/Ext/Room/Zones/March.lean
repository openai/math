module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Meridian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Through the integration variable

Proofs for tracing probes through averaged kernels in ADS sweeps.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
noncomputable section

section

open Ultra ZoomCalc

open DSL ChirpPair

variable [Zoom]

namespace March

/-! ## Localized integral

Pass analyticity through an integral when we can arrange
analyticity of the integrand thanks to translating the variable of
integration. We can do this locally (translations valid on intervals
of standard size).
-/

theorem translate [IntegrationTheory] {f : K → KC} (h : IntegrableZ f volumeZ) (y : K) :
    IntegrableZ (fun x => f (x+y)) volumeZ := by
  rw [integrableZ_volumeZ] at h ⊢
  obtain ⟨l, p, b⟩ := h
  obtain ⟨q, pq⟩ := exists_price y
  refine ⟨l.comp (.add .id (.const _)) (Set.mapsTo_univ ..), min p q, ?_⟩
  intro x hx
  rw [← add_sub_cancel_right x y]
  zprice [b (x+y) hx, pq]

theorem mask_const (c : KC) : UniformZ 0 (fun _ : K => c) :=
  { lifts := .const _, hol := fun _ => .const _ }

theorem mask_mul {g k : K → KC} (a : UniformZ 0 g) (b : UniformZ 0 k) :
    UniformZ 0 (fun x => g x * k x) :=
  { lifts := a.lifts.mul b.lifts, hol := fun x => (a.hol x).mul (b.hol x) }

variable {f : K → K → KC}

/-- A cutoff is 1 on this set; masked integrals are analytic. -/
def managed (f : K → K → KC) (S : Set ℝ) : Prop :=
  ∃ a : K → KC, UniformZ 0 a ∧
    (∀ c ∈ S, ∀ x, Shadows x c → a x = 1) ∧
    ∀ g : K → KC, UniformZ 0 g →
      Arc (fun t => ∫ᶻ x, g x * a x * f t x)

theorem managed_empty : managed f ∅ := by
  refine ⟨_, mask_const 0, fun _ h => h.elim, fun _ _ => ?_⟩
  simpa using (Arc.const (0 : KC))

variable {S T : Set ℝ}

theorem managed.mono (h : managed f T) (s : S ⊆ T) : managed f S :=
  let ⟨_, b, c, d⟩ := h
  ⟨_, b, fun _ hr => c _ (s hr), d⟩

theorem managed.union (h : managed f S) (k : managed f T) : managed f (S ∪ T) := by
  obtain ⟨a, ua, oa, ma⟩ := h
  obtain ⟨b, ub, ob, mb⟩ := k
  have neg : UniformZ 0 (fun x => 1 - a x) :=
    { lifts := .sub (.const _) ua.lifts
      hol := fun x => (Hol.const _).sub (ua.hol x) }
  have next := mask_mul neg ub
  refine ⟨fun x => a x + (1 - a x) * b x,
    { lifts := ua.lifts.add next.lifts, hol := fun x => (ua.hol x).add (next.hol x) }, ?_, ?_⟩
  · rintro c (hc|hc) x hx <;> beta_reduce
    · rw [oa _ hc _ hx]; ring
    · rw [ob _ hc _ hx]; ring
  intro g u
  refine ((ma g u).add (mb _ (mask_mul u neg))).congr (fun t _ => ?_)
  beta_reduce
  rw [← integralZ_add]
  exact integralZ_congr' (fun _ _ => by ring)

variable [ElemTheory]

theorem half_bump {m : K} (p : Price 0 m) (c a : K) :
    UniformZ 0 (fun x => (K.smoothTransition (c + (x-a) * m) : KC)) where
  lifts := (LiftsOn.smoothTransition (.add (.const _) (.mul (.sub .id (.const _)) (.const _)))).ofK
  hol x := by
    have h := (hol_smoothTransition (c + (x-a)*m)).comp (U := disc 0 x)
      ((Hol.const c).add ((Hol.id.sub (Hol.const a)).mul (Hol.const m))) (by
        intro y hy
        rw [mem_disc]
        beta_reduce
        rw [add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right]
        zprice [hy, p])
    exact fun _ a b => (h a b).ofK

theorem bump (c : K) {r : K} (p : ExactPrice 0 r) (h : 0 < r) :
    ∃ g : K → KC, UniformZ 0 g ∧
      (∀ x, |x-c| ≤ r/2 → g x = 1) ∧
      (∀ x, r ≤ |x-c| → g x = 0) := by
  let m := 2/r
  have pm : Price 0 m := by unfold m; zprice [p]
  refine ⟨_, mask_mul (half_bump pm 2 c) (half_bump pm.neg 2 c), ?_, ?_⟩
  · intro x hx
    rw [K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le]
    · simp
    all_goals
      obtain ⟨l, u⟩ := abs_le.mp hx
      unfold m
      field_simp
      linarith only [l,u]
  · intro x hx
    rcases le_abs.mp hx with g | g
    · apply mul_eq_zero_of_right
      rw [K.smoothTransition.zero_of_nonpos]
      · simp
      unfold m
      field_simp
      linarith only [g]
    · apply mul_eq_zero_of_left
      rw [K.smoothTransition.zero_of_nonpos]
      · simp
      unfold m
      field_simp
      linarith only [g]

variable [IntegrationTheory]
open Filter Topology

theorem local_managed (i : ∀ t ∈ delta, IntegrableZ (f t) volumeZ)
    {c a : ℝ} {d : K → K} (ha : 0 < a) (ad : Arc d) (hd : ∀ t ∈ delta, High 0 (d t))
    (h : ∀ x, |x - K.real c| < K.real a → Arc (fun t => f t (x + d t))) :
    ∃ S ∈ 𝓝 c, managed f S := by
  have hr := half_pos ha
  obtain ⟨b, ub, one, zero⟩ := bump (K.real c) (ExactPrice.real hr.ne') ((Shadows.real _).pos hr)
  refine ⟨_, Metric.ball_mem_nhds c (half_pos hr), b, ub, ?_, ?_⟩
  · intro v hv x hx
    rw [Metric.mem_ball, Real.dist_eq] at hv
    apply one
    have g := (hx.sub (.real c)).abs.lt (.real _) hv
    rw [map_div₀, map_ofNat] at g
    exact g.le
  intro g ug
  let F t x := g x * b x * f t x
  have uf := mask_mul ug ub
  have ii t (ht : t ∈ delta) : IntegrableZ (F t) volumeZ := (i t ht).mul_left uf.lifts
  refine (arc_integralZ (f := fun t x => F t (x + d t)) ?_ (fun t ht => translate (ii t ht) _)).congr
    (fun t ht => volumeZ_translate (d t) (ii t ht))
  intro x _
  rcases lt_or_ge |x - K.real c| (K.real a) with hx | hx
  · exact (uf.hol x ((Arc.const x).add ad) (fun _ ht => add_mem_disc (hd _ ht))).mul (h x hx)
  · refine (Arc.const 0).congr (fun t ht => ?_)
    have sm := shadows_zero_iff.mp (hd t ht).shadows _ hr
    have triangle : |x - K.real c| ≤ |x + d t - K.real c| + |d t| := by
      rw [show x - K.real c = x + d t - K.real c - d t by ring]
      exact abs_sub ..
    unfold F
    beta_reduce
    rw [zero, mul_zero, zero_mul]
    rw [map_div₀, map_ofNat] at sm ⊢
    linarith only [triangle, hx, sm]

/-- Locally movable contour. -/
public theorem arc_integral (s : IsCompact S)
    (l : ∀ t ∈ delta, Lifts (f t))
    (support : ∀ t ∈ delta, ∀ x, f t x ≠ 0 → ∃ c ∈ S, Shadows x c)
    (follow : ∀ c ∈ S, ∃ (a : ℝ) (d : K → K), 0 < a ∧ Arc d ∧ (∀ t ∈ delta, High 0 (d t)) ∧
      ∀ x, |x - K.real c| < K.real a → Arc (fun t => f t (x + d t))) :
    Arc (fun t => integralZ volumeZ (f t)) := by
  have i t (ht : t ∈ delta) : IntegrableZ (f t) volumeZ := by
    refine integrableZ_volumeZ.mpr ⟨l t ht, 0, ?_⟩
    intro x hx
    obtain ⟨_, _, he⟩ := support t ht x hx
    exact he.price
  have m : managed f S := by
    refine s.induction_on managed_empty (fun _ _ a b => b.mono a) (fun _ _ => managed.union) ?_
    intro c hc
    obtain ⟨_, _, a, b, d, h⟩ := follow c hc
    obtain ⟨_, e, v⟩ := local_managed i a b d h
    exact ⟨_, mem_nhdsWithin_of_mem_nhds e, v⟩
  obtain ⟨b, _, hb, arc⟩ := m
  refine (arc _ (mask_const 1)).congr (fun t ht => integralZ_congr' (fun x _ => ?_))
  by_cases z : f t x = 0
  · rw [z, mul_zero]
  obtain ⟨_, hc, hx⟩ := support t ht x z
  rw [hb _ hc _ hx, one_mul, one_mul]

end March

/-! ## Branches and slope formula -/

@[expose] public section

theorem bright.pos {x : K} (h : bright x) : 0 < x := by
  obtain ⟨n, h⟩ := h
  by_contra! hx
  have b := mul_nonpos_of_nonneg_of_nonpos (show (0 : K) ≤ 2 ^ (n+1) by positivity) hx
  apply h
  rw [flare, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (b.trans zero_le_one))]
  simp

/-- Slope gap vector. -/
def pairGap (r : Ruling) (z y : Coord K) (e : K) : K × K :=
  ((y.2 - z.2) / e, (r.warp.g y - r.warp.g z) / e)

/-- Slope integrand. -/
def density (r : Ruling) (m : Move) (f : K4 → KC) (z y : Coord K) : KC :=
  m.kernel (pairGap r z y m.scale) *
    (r.weight m.side m.child m.guard y * f (pos r y))

/-- Edge in slope coordinates. -/
def edgeAt (r : Ruling) (m : Move) (f : K4 → KC) (z : Coord K) : KC :=
  ∫ᶻ v, density r m f z (z.1, v)

theorem onChart (r : Ruling) (m : Move) (f : K4 → KC) (z : Coord K) :
    m.onChart r f z = edgeAt r m f (r.warp.bend z) := by
  unfold edgeAt Move.onChart Move.slope edge
  refine integralZ_congr' (fun v _ => ?_)
  unfold kernel density
  congr 2
  exact Prod.ext gap_fst gap_snd

section

variable {r : Ruling} {z y : Coord K} {m : Move} {f : K4 → KC}

theorem density_bright (h : density r m f z y ≠ 0) :
    bright (light r y) ∧ bright (r.warp.limit m.side y) :=
  have h' := left_ne_zero_of_mul (right_ne_zero_of_mul h)
  ⟨⟨_, left_ne_zero_of_mul h'⟩, ⟨_, right_ne_zero_of_mul h'⟩⟩

theorem density_band {H : ℝ} (l : m.Legal H) (h : density r m f z y ≠ 0) :
    m.side.sign * (pairGap r z y m.scale).1 ∈ Set.Icc (1/2) 2 := by
  have k := left_ne_zero_of_mul h
  refine ⟨l.kernel.separation k, (le_abs_self _).trans ?_⟩
  rw [abs_mul, Side.abs_sign, one_mul]
  exact l.disk.support k

abbrev Peers (r : Ruling) (z y : Coord K) : Prop :=
  r.chart.Same (r.warp.unbend z) (r.warp.unbend y)

namespace Usable
variable (u : Usable r)
include u

theorem unbend_bend (a : Coord K) : r.warp.unbend (r.warp.bend a) = a :=
  Prod.ext rfl (u.warp.aff_slope a.1 a.2)

theorem bend_unbend (a : Coord K) : r.warp.bend (r.warp.unbend a) = a :=
  Prod.ext rfl (u.warp.slope_aff a.1 a.2)

theorem pad {z : Coord K} (h : 0 < light r z) : r.chart.pad (pos r z) = light r z :=
  u.chart.pad_at h

theorem peers_light (p : Peers r z y) : light r z = light r y := by
  rw [← u.pad p.left, ← u.pad p.right, show pos r z = _ from p.pos]
  rfl

theorem peers_snd (p : Peers r z y) : z.2 = y.2 := by
  rw [← u.bend_unbend z, ← u.bend_unbend y]
  exact u.warp.deck_slope p

theorem peers_g (p : Peers r z y) : r.warp.g z = r.warp.g y := by
  rw [← u.bend_unbend z, ← u.bend_unbend y]
  exact u.warp.deck_g p

theorem peers_limit (p : Peers r z y) (s : Side) :
    r.warp.limit s z = r.warp.limit s y := by
  rw [← u.bend_unbend z, ← u.bend_unbend y]
  cases s
  · exact u.warp.deck_plus p
  · exact u.warp.deck_minus p

theorem peers_child (p : Peers r z y) {v : K} (h : 0 < light r (z.1, v)) :
    Peers r (z.1, v) (y.1, v) := by
  let s := r.warp.aff (z.1, v)
  have eq : r.chart.light (z.1, s) = r.chart.light (y.1, s) :=
    u.chart.deck_light p s
  have c : r.chart.Same (z.1, s) (y.1, s) :=
    ⟨h, eq ▸ h, u.chart.deck_pos p h⟩
  have ey : r.warp.bend (y.1, s) = (y.1, v) :=
    Prod.ext rfl ((u.warp.deck_slope c).symm.trans (u.warp.slope_aff ..))
  unfold Peers
  rw [← ey, u.unbend_bend]
  exact c

theorem peers_density (p : Peers r z y) {a b : Coord K} (c : Peers r a b) :
    density r m f z a = density r m f y b := by
  unfold density Ruling.weight
  rw [← light, ← light]
  simp only [pairGap, u.peers_snd p, u.peers_snd c,
    u.peers_g p, u.peers_g c, u.peers_limit c, u.peers_light c, show pos r a = pos r b from c.pos]

theorem peers_edge (p : Peers r z y) : edgeAt r m f z = edgeAt r m f y := by
  refine integralZ_congr' (fun v _ => ?_)
  by_cases h : density r m f z (z.1, v) ≠ 0
  · exact u.peers_density p (u.peers_child p (density_bright h).1.pos)
  by_cases k : density r m f y (y.1, v) ≠ 0
  · exact (u.peers_density p.symm (u.peers_child p.symm (density_bright k).1.pos)).symm
  rw [not_ne_iff.mp h, not_ne_iff.mp k]

theorem op (h : 0 < light r z) :
    m.op r f (pos r z) = flare m.root (light r z) * edgeAt r m f z := by
  unfold Move.op Chart.push
  rw [u.pad h]
  congr 1
  let x := pos r z
  have hx : 0 < r.chart.pad x := (u.pad h).symm ▸ h
  calc
    _ = ∑ j, (r.chart.share j x : KC) * edgeAt r m f z := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rcases (u.chart.share j x).1.eq_or_lt with hj | hj
      · simp only [← show 0 = r.chart.share j (pos r z) from hj, ← hj, KC.ofK_zero, zero_mul]
      rw [onChart]
      congr 1
      apply u.peers_edge
      unfold Peers
      rw [u.unbend_bend]
      exact ⟨(u.chart.light_back hx hj).symm ▸ hx, h, u.chart.pos_back hx hj⟩
    _ = _ := by rw [← Finset.sum_mul, ← KC.ofK_sum, u.chart.sum_share hx, KC.ofK_one, one_mul]

end Usable

/-! ## Density liftability and analyticity -/

theorem lifts_flare (n : ℕ) : Lifts (flare n) :=
  (LiftsOn.smoothTransition (.sub (.mul (.const _) .id) (.const _))).ofK

variable {H : ℝ}

theorem Usable.lifts_density (u : Usable r) (l : m.Legal H) (hf : Lifts f) :
    Lifts (density r m f z) := by
  have g : Lifts (fun a => pairGap r z a m.scale) := by
    simp only [pairGap, div_eq_mul_inv]
    exact .pair (.mul (.sub LiftsOn.id.snd (.const _)) (.const _))
      (.mul (.sub u.g_lifts (.const _)) (.const _))
  exact .mul (l.disk.uniform.lifts.comp g (Set.mapsTo_univ ..))
    (.mul (.mul ((lifts_flare m.child).comp u.light_lifts (Set.mapsTo_univ ..))
      ((lifts_flare m.guard).comp (u.limit_lifts _) (Set.mapsTo_univ ..)))
      (hf.comp u.pos_lifts (Set.mapsTo_univ ..)))

theorem Usable.integrable [IntegrationTheory] (u : Usable r) (l : m.Legal H) (hf : Lifts f) :
    IntegrableZ (fun v => density r m f z (z.1, v)) volumeZ := by
  obtain ⟨p, hp⟩ := exists_price z.2
  obtain ⟨q, hq⟩ := exists_price m.scale
  refine integrableZ_volumeZ.mpr ⟨(u.lifts_density l hf).comp
    (.pair (.const _) .id) (Set.mapsTo_univ ..), min p q, ?_⟩
  intro v hv
  have b : |(v-z.2)/m.scale| ≤ 2 := l.disk.support (left_ne_zero_of_mul hv)
  rw [← sub_add_cancel v z.2]
  zprice +sign [hp, hq, b, l.scale]

end

section

variable [ElemTheory] {H : ℝ} {r : K → Ruling} {x : K → Loc K} {Q : Set (K → Loc K)}
variable {z y : K → Coord K} {m : Move} {f : K → Loc K → KC}

theorem arc_flare (n : ℕ) {a : K → K} (g : Arc a)
    (h : ∀ t ∈ delta, a t ∈ Set.Icc 0 1) :
    Arc (fun t => flare n (a t)) := by
  have p t (ht : t ∈ delta) := Price.one.of_le (h t ht).1 (h t ht).2
  refine (((Arc.const _).mul g |>.sub (.const _)).smoothTransition ?_).ofK
  intro t ht
  zprice [p t ht, p _ High.zero]

theorem arc_density (u : ∀ t ∈ delta, Usable (r t)) (l : m.Legal H)
    (hf : ∀ a ∈ Q, Arc (fun t => f t (a t)))
    (lt : Arc (fun t => light (r t) (y t)))
    (guard : Arc (fun t => (r t).warp.limit m.side (y t)))
    (position : ∃ a ∈ Q, ∀ t ∈ delta, pos (r t) (y t) = a t)
    (gap : Arc (fun t => pairGap (r t) (z t) (y t) m.scale))
    (high : ∀ t ∈ delta, High H (pairGap (r t) (z t) (y t) m.scale -
      pairGap (r 0) (z 0) (y 0) m.scale)) :
    Arc (fun t => density (r t) m (f t) (z t) (y t)) := by
  obtain ⟨a, ha, ea⟩ := position
  refine (l.disk.uniform.hol _ gap (fun t ht => high t ht)).mul
    (((arc_flare _ lt (fun t ht => (u t ht).chart.light _)).mul
      (arc_flare _ guard ?_)).mul ((hf _ ha).congr (fun t ht => congrArg _ (ea t ht).symm)))
  intro t ht
  cases m.side
  · exact (u t ht).warp.plus _
  · exact (u t ht).warp.minus _

/-- Root factor is analytic. Thus it suffices to show bare edge
analyticity, using any branch. -/
theorem arc_op (u : ∀ t ∈ delta, Usable (r t))
    (roll : (∃ t ∈ delta, bright ((r t).chart.pad (x t))) →
      ∃ z, Root r x z ∧ Arc (fun t => edgeAt (r t) m (f t) (z t))) :
    Arc (fun t => m.op (r t) (f t) (x t)) := by
  by_cases h : ∃ t ∈ delta, bright ((r t).chart.pad (x t))
  · obtain ⟨a, ha, arc⟩ := roll h
    refine ((arc_flare m.root ha.arc (fun t ht => (u t ht).chart.light _)).mul arc).congr
      (fun t ht => ?_)
    rw [← ha.position t ht]
    exact ((u t ht).op (ha.lit t ht).pos).symm
  refine (Arc.const 0).congr (fun t ht => ?_)
  by_contra! k
  exact h ⟨t, ht, _, left_ne_zero_of_mul (Ne.symm k)⟩

end

/-! ## Usability -/

namespace March

variable {ρ : Type} {w η fee : ℝ} {r : (ρ → K) → Ruling}

theorem freeze {B S : Type} [Reps B S] [Arcs B] {f : (ρ → K) × Coord K → B}
    (h : UniformZ w f) (v : ρ → K) :
    UniformZ w (fun z => f (v, z)) where
  lifts := h.lifts.comp (.pair (.const _) .id) (Set.mapsTo_univ ..)
  hol z := (h.hol (v, z)).comp (.pair (.const _) .id) (by
    intro y hy
    rw [disc_prod]
    exact ⟨by simp, hy⟩)

theorem usable (c : Chart.Quality w η (fun v => (r v).chart))
    (a : Warp.Quality w fee (fun v => (r v).chart) (fun v => (r v).warp))
    (v : ρ → K) : Usable (r v) :=
  have unbend : Lifts (r v).warp.unbend := .pair LiftsOn.id.fst (freeze a.aff v).lifts
  { chart := c.legal v
    warp := a.legal v
    light_lifts := (freeze c.light v).lifts.comp unbend (Set.mapsTo_univ ..)
    pos_lifts := (freeze c.pos v).lifts.comp unbend (Set.mapsTo_univ ..)
    g_lifts := (freeze a.g v).lifts
    limit_lifts s := by
      cases s
      · exact (freeze a.plus v).lifts
      · exact (freeze a.minus v).lifts }

end March

end

/-! ## Trace criterion -/

namespace March

public theorem affine_strictMono (x : K) {e : K} (h : 0 < e) : StrictMono (fun v => x + e*v) :=
  fun _ _ lt => add_lt_add_right (mul_lt_mul_of_pos_left lt h) x

public theorem affine_surj (x : K) {e : K} (h : 0 < e) :
    Function.Surjective (fun v => x + e*v) := fun y =>
  ⟨(y-x)/e, by beta_reduce; rw [mul_div_cancel₀ _ h.ne', add_sub_cancel]⟩

public theorem affine_dif (x e v : K) :
    HasDifZ (fun w => x + e*w) v 1 e := by
  simpa using (HasDifZ.const x).add ((HasDifZ.const e).mul (HasDifZ.id (x:=v) (v:=1)))

def span : Side → Set ℝ
  | .plus => Set.Icc (1/2) 2
  | .minus => Set.Icc (-2) (-(1/2))

omit [Zoom] in
theorem compact_span (s : Side) : IsCompact (span s) := by cases s <;> exact isCompact_Icc

theorem span_mem {s : Side} {c : ℝ} (h : c ∈ span s) :
    s.sign * K.real c ∈ Set.Icc (1/2) 2 := by
  cases s
  · obtain ⟨a,b⟩ := h
    simpa [map_ofNat] using And.intro (K.real_strictMono.monotone a) (K.real_strictMono.monotone b)
  · obtain ⟨a,b⟩ := h
    have v : -c ∈ span .plus := ⟨le_neg.mpr b, neg_le.mpr a⟩
    simpa [map_ofNat] using And.intro (K.real_strictMono.monotone v.1) (K.real_strictMono.monotone v.2)

public theorem shadow_Icc {a b : ℝ} {x : K} (h : x ∈ Set.Icc (K.real a) (K.real b)) :
    ∃ c ∈ Set.Icc a b, Shadows x c :=
  have l : Limited x := (Limited.real _).squeeze (.real _) h.1 h.2
  let ⟨_, s⟩ := l
  ⟨_, ⟨(Shadows.real _).le s h.1, s.le (.real _) h.2⟩, s⟩

theorem span_shadows {s : Side} {x : K} (h : s.sign * x ∈ Set.Icc (1/2) 2) :
    ∃ c ∈ span s, Shadows x c := by
  cases s
  · apply shadow_Icc
    simpa [map_ofNat] using h
  · apply shadow_Icc
    simpa [map_ofNat] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)

variable [ElemTheory]
variable {H : ℝ} {r : K → Ruling} {x : K → Loc K} {Q : Set (K → Loc K)}

theorem sound_density {m : Move} {z : K → Coord K} {f : K → Loc K → KC}
    (u : ∀ t ∈ delta, Usable (r t)) (l : m.Legal H)
    (hf : ∀ a ∈ Q, Arc (fun t => f t (a t)))
    {d : K → K} (ad : Arc d) (hd : ∀ t ∈ delta, High H (d t)) {g : K}
    (sound : appears r m.side (child z m.scale g d) →
      Sound H r Q m.side m.scale z (child z m.scale g d)) :
    Arc (fun t => density (r t) m (f t) (z t) (child z m.scale g d t)) := by
  let y := child z m.scale g d
  by_cases h : appears r m.side y
  · have s := sound h
    have eq t : pairGap (r t) (z t) (y t) m.scale =
        (g + d t, tailGap r z y m.scale t) := by
      simp [pairGap, y, child, tailGap, mul_div_cancel_left₀ _ l.scale.ne']
    refine arc_density (y := y) u l hf s.arc_light s.arc_guard s.position ?_ ?_
    · simp only [eq]
      exact .pair (.add (.const _) ad) s.arc_gap
    · intro t ht
      rw [eq, eq, Prod.mk_sub_mk, add_sub_add_left_eq_sub]
      exact .pair ((hd _ ht).sub (hd _ High.zero)) (s.high_gap _ ht)
  · refine (Arc.const 0).congr (fun t ht => ?_)
    by_contra! k
    exact h ⟨t, ht, density_bright k.symm⟩

public theorem transport [IntegrationTheory] (a : Trace H r x Q) (h : 0 ≤ H)
    (u : ∀ t ∈ delta, Usable (r t)) : Transport H r x Q := by
  intro m l f lift hf
  apply arc_op u
  intro b
  obtain ⟨z, root, run⟩ := a b
  let g t v := (z t).2 + m.scale*v
  have lg t : Lifts (g t) := .add (.const _) (.mul (.const _) .id)
  let F t v := m.scale • density (r t) m (f t) (z t) ((z t).1, g t v)
  have eq t (ht : t ∈ delta) :
      integralZ volumeZ (F t) = edgeAt (r t) m (f t) (z t) :=
    volumeZ_subst ((u t ht).integrable l (lift t ht))
      (affine_strictMono _ l.scale) (affine_surj _ l.scale)
      (lg t) (.const _) (affine_dif _ _)
  refine ⟨z, root, (arc_integral (f := F) (compact_span m.side) ?_ ?_ ?_).congr (fun t => eq t)⟩
  · intro t ht
    exact .smul (.const _) (((u t ht).lifts_density l (lift t ht)).comp
      (.pair (.const _) (lg t)) (Set.mapsTo_univ ..))
  · intro t _ v hv
    apply span_shadows
    simpa [pairGap, g, mul_div_cancel_left₀ _ l.scale.ne'] using
      density_band l (right_ne_zero_of_smul hv)
  · intro c hc
    obtain ⟨_, _, ha, ad, hd, s⟩ := run m.side _ l.scale _ (span_mem hc)
    exact ⟨_, _, ha, ad, fun t ht => (hd _ ht).mono h,
      fun _ hv => .smul (.const _) (sound_density u l hf ad hd (s _ hv))⟩

end March

/-! ## Upgrade

Given boosts for each color of a ground grammar, we upgrade it with
weather tests. This will give a cheap alternative test of effective
coefficients without having to recompute global widths around
possibly thin features. -/

namespace March

variable {σ β C : Type}

def badge (p : β → Roger) (f : Ground β Unit) : Prop :=
  ∀ b, On (p b) (fun x => f b (fun _ => x.1, x.2))

theorem badge.mono {p q : β → Roger} {f} (h : badge p f) (a : q ≤ p) :
    badge q f := fun b => (h b).mono (a b)

section
variable {p : β → Roger} [ArcTheory]
open Filter

theorem stable [IntegrationTheory] {P : Ground β Unit → Prop} (s : Hull.Stable P) :
    Hull.Stable (fun f => P f ∧ badge p f) where
  good h := s.good h.1
  zero := ⟨s.zero, fun _ _ _ => Arc.const 0⟩
  add h g := ⟨s.add h.1 g.1, fun b a ha => (h.2 b a ha).add (g.2 b a ha)⟩
  smul z h := ⟨s.smul z h.1, fun b a ha => (Arc.const z).mul (h.2 b a ha)⟩
  limNet {I} {l} _ {F f} conv h := by
    refine ⟨s.limNet conv (fun n => (h n).1), fun b a ha => ?_⟩
    choose i e using fun n : ℕ => (conv b n (-n)).exists
    refine arc_of_convs (fun n => (h (i n)).2 b a ha) ?_
    intro t _ r
    let x : (Unit → K) × K4 := (fun _ => (a t).1, (a t).2)
    obtain ⟨q, hx⟩ := exists_price x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max r (-q)))]
      with n hn
    obtain ⟨rle, qle⟩ := max_le_iff.mp hn
    exact (e n x (hx.mono (neg_le.mpr qle))).mono rle
  integral joint h :=
    ⟨s.integral joint (fun n hn => (h n hn).1), fun b a ha =>
      arc_integralZ_finite (fun i hi => (h i hi).2 b a ha)
        (fun _ _ => (joint b).comp (.pair .id (.const _)) (fun _ hi => ⟨hi, Set.mem_univ _⟩))⟩

theorem badge.dx {f} (h : badge p f) (test : ∀ b, Test (p b))
    (u : ∀ b, ∃ s, UniformZ s (f b)) (i : Fin 4) : badge p (Ground.dx i f) := by
  intro b a ha
  let v : K4 := Pi.single i 1
  let y (t : K) : Unit → K := fun _ => (a t).1
  let F t x := f b (y t, x)
  refine arc_of_hasDifZ (f := F) (x := fun t => (a t).2) (v := fun _ => v) ?_ ?_
  · obtain ⟨s, us⟩ := u b
    intro t _
    have g : HolAt (F t) (a t).2 := by
      refine ⟨s, (us.hol (y t, (a t).2)).comp (.pair (.const _) .id) ?_⟩
      rw [disc_prod]
      exact fun _ hx => ⟨by simp, hx⟩
    exact g.hasDifZ v
  · obtain ⟨r, fat⟩ := (test b).fat a ha
    obtain ⟨q, hv⟩ := exists_price v
    apply mem_nhdsZ.mpr
    refine ⟨r-q, ?_⟩
    intro s hs
    have high : High r (s • v) := by zprice [hs, hv]
    refine (h b _ (fat _ (High.zero.pair high))).congr ?_
    intro t _
    simp [F, y]

end

variable [Finite C] [LinearOrder C] {N : ℕ}
variable {D : Set (MI σ)} {k : C → Palette β Unit} {w : Weather}
variable {G : Ticket C N → GroundGrammar σ β Unit}

theorem upgrade [ArcTheory] [IntegrationTheory]
    (g : GroundTheory D k G) (hw : w.OK) (boost : ∀ c, passes w (k c))
    (u : ∀ t d, d ∈ D → ∀ f, G t d f → ∀ b, ∃ s, UniformZ s (f b)) :
    ∃ H : Ticket C N → GroundGrammar σ β Unit, GroundTheory D k H ∧
      (∀ t d f, G t d f → feeds (w.probes 0) f → H t d f) ∧
      (∀ t d f, H t d f → G t d f ∧ feeds (w.probes (t.mass + 1)) f) := by
  have slot (t : Ticket C N) (b : β) :
      ∃ p : Roger, Test p ∧ w.probes (t.mass + 1) ⊆ p ∧ p ⊆ w.probes t.mass ∧
        ∀ i, t.Active i → Works (k i).band (fun v => (k i).rule b (fun _ => v)) p := by
    by_cases h : ∃ i, t.Active i
    · obtain ⟨i, hi⟩ := h
      obtain ⟨_, a, l, r, c⟩ := boost i b t.mass
      exact ⟨_, a, l, r, fun j hj => hi.unique hj ▸ c⟩
    · exact ⟨_, hw.test _, hw.antitone (Nat.le_succ _), .rfl,
        fun j hj => (h ⟨j, hj⟩).elim⟩
  choose p test lo hi active using slot
  have anti : Antitone p := by
    intro t v h
    rcases h.eq_or_lt with rfl | ne
    · exact le_rfl
    exact fun b => (hi v b).trans ((hw.antitone (Ticket.mass_lt ne)).trans (lo t b))

  refine ⟨fun t d f => G t d f ∧ badge (p t) f, ?_,
    fun t _ _ a h => ⟨a, fun b => (h b).mono ((hi t b).trans (hw.antitone (Nat.zero_le _)))⟩,
    fun t _ _ h => ⟨h.1, fun b => (h.2 b).mono (lo t b)⟩⟩
  exact {
    alg t := {
      down := (g.alg t).down
      stable hd := stable ((g.alg t).stable hd)
      one := ⟨(g.alg t).one, fun _ _ _ => Arc.const 1⟩
      mul hd h j := ⟨(g.alg t).mul hd h.1 j.1, fun b a ha => (h.2 b a ha).mul (j.2 b a ha)⟩
    }
    dx hd h i := ⟨g.dx hd h.1 i, h.2.dx (test _) (u _ _ hd _ h.1) i⟩
    mono le hd h := ⟨g.mono le hd h.1, h.2.mono (anti le)⟩
    edge {t i m d f} en l hd h := by
      refine ⟨g.edge en l hd h.1, fun b a ha =>
        active _ b _ en.active_step a (anti (t.step_le i) b ha) m l
          (fun s x => f b (fun _ => (a s).1, x)) ?_ (fun _ hy => h.2 b _ hy)⟩
      exact fun _ _ => (((g.alg _).stable hd).good h.1 b).comp
        (.pair (.const _) .id) (Set.mapsTo_univ ..)
  }

end March

end

/-!
# Paths near crossings

We use the analytic motion of a transverse zero to tilt all
crossings together, with a shift that's small even compared with
the gap if the latter is very small.

Then we handle affine-coordinate tracing of kernel integrals.

-/

section

open Ultra ZoomCalc

variable [Zoom]

namespace Cross

/-! ## Tilt -/

theorem Shift.still (T : ℝ) (h : K) : Shift T h (fun _ => 0) :=
  ⟨rfl, .const _, fun _ _ => High.zero, fun _ _ => by simp⟩

section
variable [ArcTheory] [IntegrationTheory]
variable {D : K → K → K} {T : ℝ} {c : K}

/-- Moving along with the zero preserves depth, to leading order.
More generally we can read off preservation by comparing displacements. -/
theorem aligned (h : Transverse D T c) {β : K → K}
    (root : ∀ t ∈ delta, β t ∈ disc T c ∧ D t (β t) = 0)
    {t g r u : K} (ht : t ∈ delta) (hg : g ∈ disc T c) (hr : High T r) (hu : 0 < u) :
    High 0 ((D t (g+r) - D 0 g) / (|D 0 g| + u)) ↔
    High 0 ((r - (β t - β 0)) / (|D 0 g| + u)) := by
  obtain ⟨k, pk, vk, ek⟩ := h.secant High.zero (root _ High.zero).1 hg
  obtain ⟨l, pl, vl, el⟩ := h.secant ht (root _ ht).1 (disc_subset hg (add_mem_disc hr))
  have v : High 0 (l-k) := vl.sub_trans vk.sub_symm
  rw [(root _ ht).2, sub_zero] at el
  rw [(root _ High.zero).2, sub_zero] at ek
  rw [el, ek, show l * _ - k * _ =
        (l-k) * (g - β 0) + l * (r - (β t - β 0)) by ring]
  zprice +sign [v, pk, pl, hu]

variable {w : K → K} {h : K} {S : Set K}

theorem Crossing.tilt (p : Crossing D w T h S) :
    ∃ d, Shift T h d ∧ ∀ g ∈ S, ∀ t ∈ delta,
      High 0 ((D t (g + h * d t) - D 0 g) / (|D 0 g| + w g)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact ⟨_, .still .., fun _ hg => hg.elim⟩
  have a : Transverse D T c := ⟨p.hol c hc, p.high c hc, p.transv c hc⟩
  obtain ⟨β, ab, root⟩ := a.solve
  have small t (ht : t ∈ delta) : High T (β t - β 0) := by
    rw [← mem_disc, disc_eq (root _ High.zero).1]; exact (root _ ht).1
  by_cases ok : ∀ t ∈ delta, High 0 ((β t - β 0) / h)
  · let d t := (β t - β 0) / h
    have ad : Arc d := by
      simp only [d, div_eq_mul_inv]; exact (ab.sub (.const _)).mul (.const _)
    have eq t : h * d t = β t - β 0 := mul_div_cancel₀ _ p.nonzero
    refine ⟨d, ⟨by simp [d], ad, ok, fun t ht => (eq t).symm ▸ small t ht⟩, ?_⟩
    intro g hg t ht
    rw [eq, aligned a root ht (p.together c hc hg) (small t ht) (p.width g hg),
      sub_self, zero_div]
    exact High.zero
  push Not at ok
  obtain ⟨s, hs, no⟩ := ok
  -- Tiny gap. Try no shift, using the anchor at zero.
  have tiny : High T h := by zprice [small s hs, no]
  have start : 0 ∈ disc T c := by zprice [tiny, p.nonzero, p.bounded c hc]
  refine ⟨_, .still .., ?_⟩
  intro g hg
  have gd := p.together c hc hg
  obtain ⟨pos, wle, e⟩ := p.anchor g hg tiny
  have move t (ht : t ∈ delta) : High 0 ((0 - (β t - β 0)) / (|D 0 0| + w 0)) :=
    (aligned a root ht start High.zero pos).mp (by rw [add_zero]; exact e t ht)
  have ne : |D 0 0| + w 0 ≠ 0 := by positivity
  have slack : High 0 (h / (|D 0 0| + w 0)) := by zprice [ne, move s hs, no]
  obtain ⟨k, pk, -, ek⟩ := a.secant High.zero start gd
  have hd : High 0 ((D 0 g - D 0 0) / (|D 0 0| + w 0)) := by
    rw [ek, sub_zero]
    zprice [slack, pk, p.nonzero, p.bounded g hg]
  have floor : Price 0 ((|D 0 0| + w 0) / (|D 0 g| + w g)) := by
    zprice +sign [hd, pos, p.width g hg, wle]
  intro t ht
  rw [mul_zero, aligned a root ht gd High.zero (p.width g hg)]
  zprice [ne, floor, move t ht]

end

open DSL ChirpPair March

/-! ## Through affine coordinates

Equation of the integral and support in one run. -/

def speed (r : Ruling) (ρ : K) (y : Coord K) : K :=
  ρ * difZ r.warp.slope y (0,1)

def form (r : Ruling) (m : Move) (f : K4 → KC) (z : Coord K) (ρ : K) (y : Coord K) : KC :=
  speed r ρ y • density r m f (r.warp.bend z) (r.warp.bend y)

section

variable {r : Ruling} {m : Move} {f : K4 → KC} {z : Coord K} {ρ : K}

theorem form_appears (u : Knows r) (l : m.Legal 0)
    {y : Coord K} (h : form r m f z ρ y ≠ 0) :
    appears r m.side m.scale z y := by
  have a := right_ne_zero_of_smul h
  obtain ⟨b, c⟩ := density_bright a
  rw [light, u.toUsable.unbend_bend] at b
  exact ⟨b, c, density_band l a⟩

theorem lifts_follow : Lifts (follow z ρ) :=
  .pair (.const _) (.add (.const _) (.mul (.const _) .id))

variable [TransferTheory] [FilterTheory]

theorem lifts_speed (u : Knows r) : Lifts (speed r ρ) := by
  obtain ⟨w, a⟩ := u.slope
  have b := a.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, a.hol x⟩)
  have i : Lifts (fun y : Coord K => (y, ((0,1) : Coord K))) := .pair .id (.const _)
  have v := b.comp i (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
  exact .mul (.const _) v

theorem lifts_form (u : Knows r) (l : m.Legal 0) (hf : Lifts f) :
    Lifts (form r m f z ρ) := by
  obtain ⟨w, a⟩ := u.slope
  exact (lifts_speed u).smul ((u.toUsable.lifts_density l hf).comp
    (.pair LiftsOn.id.fst a.lifts) (Set.mapsTo_univ ..))

variable [IntegrationTheory] [ArcTheory]

theorem form_integral (u : Knows r) (l : m.Legal 0) (hf : Lifts f) (p : 0 < ρ) :
    (∫ᶻ v, form r m f z ρ (follow z ρ v)) = edgeAt r m f (r.warp.bend z) := by
  obtain ⟨w, a⟩ := u.slope
  have surj : Function.Surjective (fun v => r.warp.slope (z.1,v)) :=
    fun v => ⟨_, u.warp.slope_aff z.1 v⟩
  refine volumeZ_subst (g := fun v => r.warp.slope (follow z ρ v))
    (g' := fun v => speed r ρ (follow z ρ v))
    (u.toUsable.integrable (z := r.warp.bend z) l hf)
    ((u.warp.strictMono_slope _).comp (affine_strictMono _ p)) (surj.comp (affine_surj _ p))
    (a.lifts.comp lifts_follow (Set.mapsTo_univ ..))
    ((lifts_speed u).comp lifts_follow (Set.mapsTo_univ ..)) ?_
  have c t := ((HasDifZ.const z.1).pair (HasDifZ.id (x:=t) (v:=(1 : K)))).comp
    (g := r.warp.slope) ⟨_, a.hol _⟩
  exact fun v => (c _).comp_k (affine_dif z.2 ρ v)

end

/-! ## Trace -/

variable {r : K → Ruling} {Q : Set (K → Loc K)} {x : K → Loc K}
variable {z y : K → Coord K} {ρ : K → K} {m : Move} {f : K → K4 → KC}

theorem Head.root (h : Head r x z) (u : ∀ t ∈ delta, Knows (r t)) :
    Root r x (fun t => (r t).warp.bend (z t)) where
  lit t ht := by
    rw [light, (u t ht).toUsable.unbend_bend]
    exact h.lit t ht
  position t ht := by
    rw [pos, (u t ht).toUsable.unbend_bend]
    exact h.position t ht
  arc := h.arc.congr (fun t ht => by beta_reduce; rw [light, (u t ht).toUsable.unbend_bend])

variable [ElemTheory]

theorem arc_form (u : ∀ t ∈ delta, Knows (r t)) (l : m.Legal 0)
    (hf : ∀ a ∈ Q, Arc (fun t => f t (a t)))
    (h : (∃ t ∈ delta, appears (r t) m.side m.scale (z t) (y t)) →
      Safe r Q m.side m.scale z ρ y) :
    Arc (fun t => form (r t) m (f t) (z t) (ρ t) (y t)) := by
  by_cases b : ∃ t ∈ delta, appears (r t) m.side m.scale (z t) (y t)
  swap
  · refine (Arc.const 0).congr (fun t ht => ?_)
    by_contra! ne
    exact b ⟨_, ht, form_appears (u t ht) l ne.symm⟩
  have s := h b
  refine s.jac.smul (arc_density (fun t ht => (u t ht).toUsable) l hf
    ?_ s.guard ?_ s.arc_gap s.high_gap)
  · refine s.light.congr (fun t ht => ?_)
    beta_reduce
    rw [light, (u t ht).toUsable.unbend_bend]
  · obtain ⟨a, ha, e⟩ := s.position
    refine ⟨a, ha, fun t ht => ?_⟩
    rw [pos, (u t ht).toUsable.unbend_bend, e t ht]

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [ArcTheory]

theorem transport (a : AffineTrace r x Q) (u : ∀ t ∈ delta, Knows (r t)) :
    Transport 0 r x Q := by
  intro m l f lift hf
  apply arc_op (fun t ht => (u t ht).toUsable)
  intro b
  obtain ⟨z, h, c⟩ := a b
  obtain ⟨ρ, run⟩ := c m.side _ l.scale
  let F t v := form (r t) m (f t) (z t) (ρ t) (follow (z t) (ρ t) v)
  obtain ⟨C, g⟩ := run.finite
  refine ⟨_, h.root u,
    (arc_integral (f := F) (S := Set.Icc (-C) C) isCompact_Icc ?_ ?_ ?_).congr
      (fun t ht => form_integral (u t ht) l (lift t ht) (run.positive t ht))⟩
  · exact fun t ht => (lifts_form (u t ht) l (lift t ht)).comp lifts_follow (Set.mapsTo_univ ..)
  · intro t ht v ne
    apply shadow_Icc
    rw [map_neg]
    exact abs_le.mp (g t ht v (form_appears (u t ht) l ne))
  · intro c _
    obtain ⟨_, _, p, q, b, s⟩ := run.cover c
    exact ⟨_, _, p, q, b, fun _ hv => arc_form u l hf (s _ hv)⟩

end Cross

end

/-! ## Assembly -/

public section

section
open ZoomCalc

theorem motionTheory [ElemTheory] [IntegrationTheory] [ArcTheory] : MotionTheory where
  usable := March.usable
  transport := March.transport
  upgrade := March.upgrade

theorem crossTheory [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ArcTheory] :
    CrossTheory where
  transport := Cross.transport
  knows := fun c a v => ⟨March.usable c a v, _, March.freeze a.slope v⟩
  tilt := Cross.Crossing.tilt

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Room.Zones.motionTheory
  SmoothBranching.ADS.Ext.Room.Zones.crossTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
