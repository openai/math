module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea.FifthFarGame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFineAPI

/-! # Unwanted paths (Far.3): scanner and decomposition

After Game.

* `Surf`, `Sail`: paths for which fine (resp. coarse) scanner
  applies, modulo endpoint frequency dilation by a subpower factor.
  Includes trips. Scanner gives redshift thus bounded duration.
* Instantaneous kicks: `Rock.transfer`. Any open residual matches an
  open residual at destination to high *relative* accuracy (down
  to a floor). Thus similar arguments work in both modes.
* `Skim`: kicks that claim surf rights if both frequencies
  central. All other kicks require proximity to a vertex.
  `Rock.launch`: kicks going from low to central frequency must
  launch into a harmonic very accurately.
* `criterion`: reduces both tests to harmonic transport,
  bounded forward travel from such launches, and bounded duration
  of bad central paths (`Parade`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea

set_option autoImplicit false

open scoped Dominance EvRW Price VDom

open Purify FarGeo Far Kit
open scoped Accelerate

/-! ## Normalized clocks

Absolute timestamps: elapsed time (since an arbitrary origin per
galaxy) divided by log K, taking standard part.
-/

section

def Span (t u : ℋ ℝ) := ordinary.Dom (u - t) (Real.log K.val)

variable {t u v : ℋ ℝ} {d : ℝ}

lemma Span.refl (t : ℋ ℝ) : Span t t := by unfold Span; vdom []

lemma Span.symm (h : Span t u) : Span u t := by unfold Span at *; vdom [h]

lemma Span.trans (h : Span t u) (g : Span u v) : Span t v := by unfold Span at *; vdom [h, g]

def galaxy : Setoid (ℋ ℝ) := ⟨Span, Span.refl, Span.symm, Span.trans⟩

def origin (t : ℋ ℝ) : ℋ ℝ := (Quotient.mk galaxy (@t)).out

lemma horizon (t : ℋ ℝ) : Span (origin t) t :=
  Quotient.exact (Quotient.mk galaxy (@t)).out_eq

def stamp (t : ℋ ℝ) : ℝ := (Scale.exists_mag_exp.mpr (horizon t)).choose

lemma reading (t : ℋ ℝ) : K.Mag (stamp t) (Real.exp (t - origin t)) :=
  (Scale.exists_mag_exp.mpr (horizon t)).choose_spec

lemma Span.mag (h : Span t u) : K.Mag (stamp u - stamp t) (Real.exp (u - t)) := by
  have eq : @origin (@t) = @origin (@u) :=
    congrArg (Quotient.out (s := galaxy)) (Quotient.sound h)
  simpa only [eq, sub_sub_sub_cancel_right] using (reading u).exp_sub (reading t)

lemma Span.eq (h : K.Mag d (Real.exp (u - t))) : stamp u - stamp t = d :=
  (Span.mag (Scale.exists_mag_exp.mp ⟨_, h⟩)).unique h

lemma Span.zero (h : ¬ K.Lo 0 (u - t)) : Span t u ∧ stamp t = stamp u := by
  have z := K.mag_exp_zero (t := u - t) (by vdom [h])
  exact ⟨Scale.exists_mag_exp.mp ⟨_, z⟩, (sub_eq_zero.mp (Span.eq z)).symm⟩

lemma Span.le (h : Span t u) (b : Ev (u - t ≤ d * Real.log K.val)) :
    stamp u - stamp t ≤ d := by
  have e : Ev (Real.exp (u - t) ≤ K.val ^ d) := by
    evt [b]; rw [Real.rpow_def_of_pos K.pos, mul_comm _ d]; exact Real.exp_le_exp.mpr b
  vdom [h.mag, e]

lemma Span.mono (h : Span t u) (le : Ev (t ≤ u)) : stamp t ≤ stamp u :=
  sub_nonpos.mp (h.symm.le (by evt [le]; rw [zero_mul]; exact sub_nonpos.mpr le))

lemma Span.bound (h : Span t u) (b : stamp u - stamp t < d) :
    Ev (u - t ≤ d * Real.log K.val) := by
  evt [Scale.mag_exp_iff.mp h.mag _ (sub_pos.mpr b)] with e
  price only [e]

lemma Span.bd (h : Span t u) : K.Bd 0 (u - t) := by
  unfold Span at h
  vdom [h, K.log_mag]

/-- No later in unscaled time except for errors of the indicated exponent. -/
def Before (b : ℝ) (u v : ℋ ℝ) := K.Bd b (max 0 (u - v))

namespace Before
variable {u v w : ℋ ℝ} {b c : ℝ}

lemma mono (h : Before b u v) (l : b ≤ c) : Before c u v := Scale.Bd.mono h l

lemma trans (h : Before b u v) (k : Before b v w) : Before b u w := by
  unfold Before at *
  vdom [h, k]

lemma le (h : Ev (u ≤ v)) : Before b u v := by unfold Before; vdom [h]

lemma sub (h : Before b u v) (k : Before b v u) : K.Bd b (u - v) := by
  unfold Before at *; vdom [h, k]

lemma close (d : K.Bd b (u - v)) : Before b u v := by unfold Before; vdom [d]

end Before

end

/-! ## Scanner rights -/

open Scan

/-- Subpower rescaling of frequency. -/
structure Zoom where
  k : ℋ ℝ
  pos : Ev (0 < k)
  mag : K.Mag 0 k

instance : Inhabited Zoom := ⟨1, Ev.all one_pos, by vdom []⟩

variable [Epoch] [Ladder] [Match]
variable {q p : Q} {x y : Vec}

namespace State

variable (s : State) (c : Zoom)

def N : ℋ Scan.Node := s.node.dil c.k
def T : ℝ := stamp s.time

lemma okN : Ev (s.N c).ok := by
  evt [s.node_ok, c.pos] with h b; exact Scan.Node.ok_dil h b

lemma xN : Ev ((s.N c).pt = s.x) := s.point
lemma dN : Ev ((s.N c).dir = s.dir) := c.pos.mono fun p => Scan.Node.dir_dil _ p
lemma fN : K.Mag s.level (s.N c).freq := by
  have e : Ev ((s.N c).freq = c.k * s.node.freq) := c.pos.mono fun p => Scan.Node.freq_dil _ p
  vdom [e, s.frequency, c.mag]

lemma zone : Ev (s.x ∈ work 55) := enlarge (by norm_num) s.region

end State

variable {r s t : State}

/-- Normalized time gap defined; no going back (up to width error). -/
structure Later (s t : State) : Prop where
  span : Span s.time t.time
  before : Before (-Ep.a) s.time t.time

lemma Later.trans (a : Later r s) (b : Later s t) : Later r t :=
  ⟨a.span.trans b.span, a.before.trans b.before⟩

lemma Later.le (h : Later s t) : s.T ≤ t.T := by
  rcases evsplit (s.time ≤ t.time) with le | gt
  · exact h.span.mono le
  have b := h.before.sub (.le (gt.mono fun g => (not_le.mp g).le))
  exact (Span.zero (t := s.time) (u := t.time) (by vdom [b])).2.le

lemma later_close (h : K.Bd (-a) (t.x - s.x)) : Later s t ∧ s.T = t.T := by
  have b : K.Bd (-a) (t.time - s.time) := h.coord 0
  obtain ⟨p, e⟩ := Span.zero (show ¬ K.Lo 0 (t.time - s.time) by vdom [b])
  exact ⟨⟨p, .close (by vdom [b])⟩, e⟩

lemma Later.refl (s : State) : Later s s := (later_close (by vdom [])).1

/-- Scanner reach, up to subpower rescaling at the end. -/
structure Sail (s t : State) : Prop extends Later s t where
  reach (c : Zoom) : ∃ d : Zoom, PReach Region.interior.scene (s.N c) (t.N d)

/-- More accurate travel: enough for fine scanner. -/
structure Surf (s t : State) : Prop extends Later s t where
  reach (c : Zoom) : ∃ (d : Zoom) (e : ℋ ℝ), K.Bd (-1000 * Ep.p) e ∧
    Ev (Scan.Fine g (work 55) e (s.N c) (t.N d))

lemma Surf.refl (s : State) : Surf s s :=
  ⟨.refl _, fun c => ⟨c, 0, by vdom [], by
    evt [s.xN c, s.zone, s.okN c] with x h ok; exact .refl ok (x.symm ▸ h)⟩⟩

lemma Surf.trans (a : Surf r s) (b : Surf s t) : Surf r t := by
  refine ⟨a.toLater.trans b.toLater, fun c => ?_⟩
  obtain ⟨d, e, h, z⟩ := a.reach c
  obtain ⟨k, f, h', z'⟩ := b.reach d
  exact ⟨k, e + f, by vdom [h, h'], by evt [z, z']; exact z.trans z'⟩

lemma Surf.sail (a : Surf s t) : Sail s t := by
  refine ⟨a.toLater, fun c => ?_⟩
  obtain ⟨d, e, h, z⟩ := a.reach c
  exact ⟨d, Scanner.low z h a.span.bd⟩

lemma Sail.refl (s : State) : Sail s s := (Surf.refl s).sail

lemma Sail.trans (a : Sail r s) (b : Sail s t) : Sail r t := by
  refine ⟨a.toLater.trans b.toLater, fun c => ?_⟩
  obtain ⟨d, h⟩ := a.reach c
  obtain ⟨k, h'⟩ := b.reach d
  exact ⟨k, h.trans h'⟩

lemma ratio (s t : State) (c d : Zoom) :
    K.Mag (t.level - s.level) ((t.N d).freq / (s.N c).freq) := by
  dominance only [s.fN c, t.fN d]

lemma Sail.rates (a : Sail s t) :
    -(κ + 0.03 * κ ^ 2) * (t.T - s.T) ≤ t.level - s.level ∧
    t.level - s.level ≤ -κ * max 0 (t.T - s.T - 2.06 * Ep.b) := by
  obtain ⟨d, h⟩ := a.reach default
  obtain ⟨m, b, i⟩ := Rates.interior h a.span.mag
  rw [b.unique (ratio ..)] at i
  exact i

lemma Sail.red (a : Sail s t) : t.level ≤ s.level :=
  sub_nonpos.mp (a.rates.2.trans <| mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr κ_pos.le) (le_max_left ..))

/-- Uniform bound on normalized sailing time. -/
def budget := 2.06 * Ep.b + ceiling / κ

lemma Sail.bound (a : Sail s t) : t.T - s.T ≤ budget := by
  have step : t.T - s.T - 2.06 * Ep.b ≤ ceiling / κ := by
    refine (le_max_right 0 _).trans ((le_div_iff₀ κ_pos).mpr ?_)
    linarith only [a.rates.2, s.levels.2, t.levels.1]
  unfold budget; price only [step]

/-! ## Passing instantaneous moves -/

/-- Realign absolute frequency across a kick by an allowed zoom. -/
lemma align (eq : s.level = t.level) (c : Zoom) :
    ∃ d : Zoom, Ev ((s.N c).gap (t.N d) =
      max (dist s.x t.x) (dist s.dir t.dir)) := by
  let d : Zoom := ⟨(s.N c).freq / t.node.freq, by
    evt [s.okN c, t.node_ok] with hs ht; exact div_pos hs ht, by
    dominance only [eq, s.fN c, t.frequency]⟩
  have f : Ev ((t.N d).freq = (s.N c).freq) := by
    evt [d.pos, t.node_ok] with p h
    rw [State.N, Scan.Node.freq_dil _ p]
    exact div_mul_cancel₀ _ h.pos.ne'
  refine ⟨d, ?_⟩
  evt [s.dN c, t.dN d, s.xN c, t.xN d, f] with a b u v f
  rw [Scan.Node.gap_max, u, v, a, b, Scan.Node.lf, Scan.Node.lf, f, sub_self, abs_zero,
    max_eq_left dist_nonneg]

lemma sail_jump (eq : s.level = t.level) (pt : K.Bd (-a) (t.x - s.x))
    (ang : ¬ K.Lo 0 (t.dir - s.dir)) : Sail s t := by
  refine ⟨(later_close pt).1, fun c => ?_⟩
  obtain ⟨d, e⟩ := align eq c
  exact ⟨d, (pjump_iff.mpr ⟨s.okN c, t.okN d, by vdom [pt, ang, e]⟩).free.reach⟩

lemma surf_jump (eq : s.level = t.level) (pt : K.Bd (-0.003) (t.x - s.x))
    (ang : K.Bd (-0.003) (t.dir - s.dir)) : Surf s t := by
  refine ⟨(later_close (by vdom [pt])).1, fun c => ?_⟩
  obtain ⟨d, e⟩ := align eq c
  have m : K.Bd (-0.003) ((s.N c).gap (t.N d)) := by vdom [pt, ang, e]
  have h : Ev ((s.N c).gap (t.N d) ≤ 0.01) := by vdom [m]
  refine ⟨d, 100 * (s.N c).gap (t.N d), by vdom [m], ?_⟩
  obtain ⟨u, hu, p, b⟩ := Season.rims.work_margin
    (show 30 ∈ levels by norm_num [levels]) (show 55 ∈ levels by norm_num [levels]) (by norm_num)
  have dx : Ev (dist t.x s.x ≤ u) := by vdom [pt, hu, p]
  evt [s.okN c, t.okN d, s.xN c, t.xN d, s.region, temporal, p, b, h, dx]
    with l r a z s0 temp p b h dx
  apply Scan.Fine.jump l r (fun p _ => temp p) _ h
  rw [a, z]
  intro x hx; apply interior_subset; apply b _ s0
  exact (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self p.le) dx hx

/-! ## Reading trips -/

namespace Trip
variable (L : Trip) {u v : ℋ ℝ}

def scan : ℋ (ℝ → Scan.Node) := fun t => (t, L.future carrier t)

lemma scan_eq (hu : L.In u) : Ev ((L.here hu).node = L.scan u) := by
  evt [L.time hu] with e
  exact Prod.ext e rfl

-- Speed errors for scanner's approximate segments.

def speed_ok [Cur] (Z : ℝ → Scan.Node) (t ε : ℝ) : Prop :=
  (Z t).ok ∧ (Z t).pt ∈ work 55 ∧ ∃ v : Scan.Node,
    HasDerivAt Z v t ∧ |v.t - 1| ≤ ε ∧
    ‖v.x - (Ray.rhs g 0 (Z t).t (Z t).z).1‖ ≤ ε ∧
    ‖v.p - (Ray.rhs g 0 (Z t).t (Z t).z).2‖ ≤ ε * (Z t).freq

lemma speed (hu : L.In u) :
    Ev (speed_ok L.scan u (K.val ^ (-0.005 : ℝ))) := by
  let x : ℋ (ℝ → X 3) := fun t => (L.scan t).x
  let p : ℋ (ℝ → X 3) := fun t => (L.scan t).p
  let v : ℋ (Ray.Phase 3) := Ray.rhs g 0 (L.scan u).t (L.scan u).z
  have c : game.Controls mode u x p v := (L.free.valid u hu).spatial
  have b : K.Bd (-mode.d) (deriv x u - v.1) := c.vel
  have d : K.g.Dom (deriv p u - v.2) (K.val ^ (-mode.d) * ‖p u‖) := c.freq
  have b' : Ev (‖deriv x u - v.1‖ ≤ K.val ^ (-0.005 : ℝ)) := by vdom [b, d_lb]
  have f : Ev (‖p u‖ ≤ (L.scan u).freq) := Ev.all (norm_le_len _)
  have d' : Ev (‖deriv p u - v.2‖ ≤ K.val ^ (-0.005 : ℝ) * (L.scan u).freq) := by
    vdom [d, d_lb, f]
  let s := L.here hu
  evt [s.node_ok, s.point, s.zone, L.scan_eq hu, c.c_x, c.c_ξ, b', d'] with a e z eq dx dp b d
  rw [eq] at a e
  refine ⟨a, by rwa [e], (1, deriv x u, deriv p u), ?_, ?_, b, d⟩
  · exact (hasDerivAt_id' u).prodMk (G := X 3 × X 3)
      ((dx.diff le_rfl).hasDerivAt.prodMk (dp.diff le_rfl).hasDerivAt)
  · change |(1 : ℝ) - 1| ≤ _
    rw [sub_self, abs_zero]; exact Real.rpow_nonneg K.pos.le _

lemma before (hu : L.In u) : Ev (L.a ≤ u) := hu.mono And.left
lemma after (hu : L.In u) : Ev (u ≤ L.b) := hu.mono And.right

lemma span (hu : L.In u) (hv : L.In v) : Span u v := by
  have z : ordinary.Dom (L.b - L.a) (Real.log K.val) := L.free.length
  unfold Span; vdom [z, L.before hu, L.after hu, L.before hv, L.after hv]

lemma segment (hu : L.In u) (hv : L.In v) (le : Ev (u ≤ v)) :
    Surf (L.here hu) (L.here hv) := by
  have a : Span (L.here hu).time (L.here hv).time := by
    unfold Span; evrw [L.time hu, L.time hv]; exact L.span hu hv
  have b : Ev ((L.here hu).time ≤ (L.here hv).time) := by
    evrw [L.time hu, L.time hv]; exact le
  refine ⟨⟨a, .le b⟩, fun c => ?_⟩
  refine ⟨c, (v - u) * (10 * K.val ^ (-0.005 : ℝ)), by vdom [(L.span hu hv).bd], ?_⟩
  have m : Ev (∀ t ∈ Set.Icc u v, speed_ok L.scan t (K.val ^ (-0.005 : ℝ))) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun h => L.speed ?_
    unfold In; evt [hu, hv, h]
    exact ⟨hu.1.trans h.1, h.2.trans hv.2⟩
  unfold State.N
  evrw [L.scan_eq hu, L.scan_eq hv]
  evt [m, temporal, c.pos, le] with m t p le
  apply Scan.Fine.dil _ p
  apply FinePath.fine
  refine finePath_of_approx le (fun s h => (m s h).1) (fun s h => (m s h).2.1) (fun _ _ => t _) ?_
  intro s h
  obtain ⟨w, d, b⟩ := (m s h).2.2
  exact ⟨w, d.hasDerivWithinAt, b⟩

lemma prefix_surf (hu : L.In u) : Surf L.first (L.here hu) :=
  L.segment L.left hu (L.before hu)

/-- Trips surf. -/
lemma surf : Surf L.first L.last := L.prefix_surf L.right

end Trip

/-! ## Relative transfer -/

lemma Open.move (h : Open q x) (d : K.Bd (-mode.d) (y - x)) : Open q y :=
  allowed_ball h (by vdom [d, d_lb])

lemma Open.vary (h : Open q x) (d : K.Bd (-mode.d) (y - x)) :
    K.Bd (1 + eps0 + -mode.d) (carrier.grad q y - carrier.grad q x) :=
  d.wander_lip fun _ m => (active_grad (live (h.move m))).drift

/-- Main kick accuracy before any fine adjustment.
Cost measured at carrier frequency or higher. -/
def Rough (u v : Vec) :=
  K.g.Dom (v - u) (K.val ^ (-mode.d + 0.001) * max K.val ‖u‖)

lemma Rough.symm {u v : Vec} (h : Rough u v) : Rough v u := by
  unfold Rough at *
  vdom [h, d_lb]

lemma Rough.shift {u v a b : Vec} (h : Rough u v)
    (small : K.Bd 1 (a - u))
    (shift : K.Bd (1 - mode.d + 0.001) ((b - v) - (a - u))) :
    Rough a b := by
  unfold Rough at *
  vdom [h, small, shift]

/-- Our symmetric version of a kick. -/
structure Rock (s t : State) : Prop where
  pt : K.Bd (-mode.d) (t.x - s.x)
  anchors : ∃ p p' : Q, Open p s.x ∧ Open p' t.x ∧ Rough (s.r p) (t.r p')
  fine : mode = .fine → K.g.Dom (t.ξ - s.ξ) (K.val ^ (-0.01 : ℝ) * ‖s.ξ‖)

namespace Rock

lemma symm (h : Rock s t) : Rock t s := by
  obtain ⟨_, _, f, g, m⟩ := h.anchors
  exact ⟨by vdom [h.pt], ⟨_, _, g, f, m.symm⟩, fun e => by vdom [h.fine e]⟩

lemma of_kick (k : game.Kick mode s.toNode t.toNode) : Rock s t := by
  have f (e : mode = .fine) :
      K.g.Dom (t.ξ - s.ξ) (K.val ^ (-0.01 : ℝ) * ‖s.ξ‖) := by
    rw [e] at k
    exact k.dξ
  refine ⟨k.dx, ?_, f⟩
  rcases mode_cases with h | h
  · rw [h] at k
    obtain ⟨p, o, b⟩ := k.dξ
    change Open p s.x at o
    change K.g.Dom (t.ξ - s.ξ - carrier.grad p s.x)
      (K.val ^ (-0.2999 : ℝ) * max K.val ‖s.ξ‖) at b
    refine ⟨p.flip, _, FarGeo.flip o, low_open _, ?_⟩
    unfold Rough
    evrw [t.zero, t.full_lf (t.lf h)]
    unfold State.r
    evrw [s.full_lf (s.lf h)]
    simp only [grad_flip, h, Test.d]
    vdom [b, o.grad]
  · refine ⟨_, _, s.openQ, t.openQ, ?_⟩
    unfold Rough
    evrw [s.own, t.own]
    simp only [h, Test.d]
    vdom [f h]

/-- Upgrading to *relative* accuracy (down to a floor), in either test. -/
lemma pay (h : Rock s t) {u v : Vec} {b : ℝ} (m : Rough u v)
    (o : s.Valid u) (n : t.Valid v) (a : K.Bd b u) (lb : mode.target - 0.001 ≤ b) :
    K.Bd (b - 0.009) (v - u) := by
  unfold Rough at m
  rcases mode_cases with e | e
  · simp only [e, Test.d] at m
    simp only [e, Test.target] at lb
    vdom [lb, m, a]
  by_cases lo : 1 ≤ b
  · vdom [m, a, lo, d_lb]
  -- If both tiny, absolute error insufficient; use distinguished-frame kick.
  have r := o e (by vdom [lo, a])
  have w := n e (by vdom [lo, a, d_lb, m])
  vdom [r, w, h.fine e, a]

/-- Translate a rough match (of the anchors) by carrier merger. -/
lemma shift_open (h : Rock s t) (o : Open q s.x) :
    ∃ q' : Q, Open q' t.x ∧ Rough (s.r q) (t.r q') := by
  -- add (new opening − first anchor) to second anchor
  obtain ⟨_, _, u, v, m⟩ := h.anchors
  obtain ⟨_, d, b⟩ := merge (o.move h.pt) (FarGeo.flip (u.move h.pt))
  obtain ⟨_, f, i⟩ := merge d v
  refine ⟨_, f, m.shift ?_ ?_⟩
  · unfold State.r
    vdom [o.grad, u.grad]
  · have r := b.val
    have w := i.val
    simp only [Carrier.defect, grad_flip] at r w
    have le : mode.d ≤ 1 := by cases mode <;> norm_num [Test.d]
    unfold State.r
    vdom [r, w, o.vary h.pt, u.vary h.pt, le]

/-- Relative transfer (either test). -/
lemma transfer (h : Rock s t) {b : ℝ} (o : Open q s.x)
    (a : K.Bd b (s.r q)) (lb : mode.target - 0.001 ≤ b) :
    ∃ q' : Q, Open q' t.x ∧ K.Bd (b - 0.009) (t.r q' - s.r q) := by
  obtain ⟨_, o', m⟩ := h.shift_open o
  exact ⟨_, o', h.pay m (s.valid_r o) (t.valid_r o') a lb⟩

/-- Transferring the unshifted frequency. -/
structure Slip (s t : State) (q : Q) : Prop where
  rough : Rough s.F (t.r q)
  relative : K.Bd (s.level - 0.009) (t.r q - s.F)

lemma find_slip (h : Rock s t) : ∃ q : Q, Open q t.x ∧ Slip s t q := by
  obtain ⟨q, o, m⟩ := h.shift_open (low_open _)
  have b := h.pay m (s.valid_r (low_open _)) (t.valid_r o) (b := s.level)
    (by evrw [s.zero]; exact s.mag.bd) (by vdom [s.mag, s.floor])
  refine ⟨_, o, ?_, ?_⟩
  · unfold Rough; evrw [← s.zero]; exact m
  · evrw [← s.zero]; exact b

lemma Slip.congr (w : Slip s t p) (e : Ev (p = q)) : Slip s t q :=
  ⟨by unfold Rough; evrw [← e]; exact w.rough, by evrw [← e]; exact w.relative⟩

lemma move (h : Rock s t) : K.Bd (-0.01) (t.x - s.x) := by vdom [h.pt, d_lb]

lemma time (h : Rock s t) : Later s t ∧ s.T = t.T := later_close (by vdom [h.move])

lemma metric (h : Rock s t) : K.Bd (-0.009) (g t.x - g s.x) := by
  refine (h.move.wander_lip (a := 0) (d := z) ?_).mono (by price only)
  intro v _
  simpa using (Sea.metric v).drift

/-! ## Crossing levels at kicks -/

lemma Slip.low (h : Rock s t) (u : Slip s t .lf) :
    s.level = t.level ∧ K.Bd (-0.0045) (t.dir - s.dir) := by
  replace u := u.relative
  evrw [t.zero] at u
  have eq : s.level = t.level := by vdom [s.mag, t.mag, u]
  refine ⟨eq, t.along.angle_line (c := 1) s.along ?_ (by vdom [h.metric])⟩
  simp only [one_smul]; vdom [u]

/-- Well above carrier frequency, a kick doesn't spoil sailing. -/
lemma high (h : Rock s t) (n : 1 < s.level) : s.level = t.level ∧ Sail s t := by
  obtain ⟨p, o, b⟩ := h.find_slip
  have d : ¬ K.Lo s.level (t.F - s.F) := by
    replace b := b.relative
    unfold State.r at b
    vdom [b, n, o.grad]
  have eq : s.level = t.level := by vdom [s.mag, t.mag, d]
  exact ⟨eq, sail_jump eq (by vdom [h.move]) (t.along.oriented (c := 1) s.along
    (by simp only [one_smul]; vdom [d]) (by vdom [h.metric]))⟩

lemma Slip.angle {d : ℋ (X 3)} (u : Slip s t q) (h : Rock s t)
    (n : s.level ≤ 1) (f : Along t.x (carrier.grad q t.x) d 1) :
    K.Bd (-0.0045) (d - s.dir) ∧ (t.level = 1 → K.Bd (-0.0045) (d - t.dir)) := by
  obtain ⟨a, b⟩ := f.three s.along t.along.null n (k := -0.0045)
    (by norm_num) (by vdom [h.metric]) (u.relative.mono (by price only))
  exact ⟨a, fun e => f.angle t.along (by vdom [b, n, e]) (by vdom [])⟩

end Rock

/-- Kick permitting backward transfer from low carrier to low carrier or
to a wave. We'll need this to run backwards pointing along
a wire. For now: between central levels such a kick surfs. -/
structure Skim (s t : State) : Prop extends Rock s t where
  witness : Rock.Slip t s .lf ∨
    ∃ q P I n, Rock.Slip t s q ∧ OnWave s.x q P I n

lemma Skim.angle (k : Skim s t) (l : s.level = 1) (m : t.level = 1) :
    K.Bd (-0.0045) (s.dir - t.dir) := by
  rcases k.witness with w | ⟨_, _, _, _, w, h⟩
  · exact (w.low k.toRock.symm).2
  · obtain ⟨a, b⟩ := w.angle k.toRock.symm m.le h.along
    vdom [a, b l]

lemma Skim.surf (k : Skim s t) (l : s.level = 1) (m : t.level = 1) :
    Surf s t :=
  surf_jump (l.trans m.symm) (by vdom [k.toRock.move]) (by vdom [k.angle l m])

/-- Non-skimming kick marks a vertex. -/
lemma Rock.mark (h : Rock s t) :
    Skim s t ∨ ∃ v i, Spot (-a) v i s.x := by
  obtain ⟨q, o, w⟩ := h.symm.find_slip
  rcases o.cases with f | ⟨_, _, _, g⟩ | m
  · exact .inl ⟨h, .inl (w.congr f)⟩
  · exact .inl ⟨h, .inr ⟨_, _, _, _, w, g⟩⟩
  · exact .inr m.2

/-- In the duct, with specified target signed frequency w
and residual size at most R (exponent). -/
structure Follows (P : ℋ Port) (I : ℋ ℤ) (w : ℋ ℝ) (R b : ℝ) (s : State) : Prop where
  foot : Foot b P I s.x
  off : K.Bd R (s.off (duct P I) w)

/-- A lower-frequency offset z from a harmonic multiple
of the carrier frequency makes for a very stable state of
travel (see Current). -/
structure Tow (z : ℋ ℝ) (ℓ : ℝ) : Prop where
  size : K.Mag ℓ z
  low : mode.target - 0.001 ≤ ℓ
  lt : ℓ < 1

def Funnel (P : ℋ Port) (I : ℋ ℤ) (z : ℋ ℝ) (ℓ : ℝ) (s : State) :=
  ∃ n : ℋ ℤ, Small n ∧ Follows P I (freq n + z) (ℓ - 0.002) (-a) s

def Launched (s : State) := ∃ P I z ℓ, Tow z ℓ ∧ Funnel P I z ℓ s

/-- A kick out of low frequency triggers such towing. -/
lemma Rock.launch (h : Rock s t) (l : s.level < 1) :
    (t.level = s.level ∧ Sail s t) ∨ Launched t := by
  obtain ⟨q, o, w⟩ := h.find_slip
  have d := w.relative
  rcases o.nearest (s := t) (by vdom [d, l, s.mag]) with e | ⟨P, I, n, f⟩
  · obtain ⟨a, b⟩ := (w.congr e).low h
    exact .inl ⟨a.symm, sail_jump a (by vdom [h.move]) (by vdom [b])⟩
  right
  have dir := (w.angle h l.le f.along).1
  obtain ⟨z, m, b⟩ := s.along.parallel (course_along f.foot.toStrip) (k := -0.0045)
    (by vdom [dir]) (by vdom [h.metric])
  unfold State.r at d
  have tow : Tow z s.level := ⟨by simpa using m, by vdom [s.floor, s.mag], l⟩
  refine ⟨P, I, z, s.level, tow, n, f.tone.tight, f.foot, ?_⟩
  simp only [State.off, add_smul]
  vdom [d, b, f.grad]

lemma Rock.ceiling (h : Rock s t) (l : s.level ≤ 1) : t.level ≤ 1 := by
  by_contra! g
  exact g.not_ge ((h.symm.high g).1.le.trans l)

/-! ## Bad path decomposition -/

/-- Single path step (leg or kick). Later we take sequences with
no restrictions on step ordering; e.g. consecutive kicks are fine. -/
inductive Hop (R : State → State → Prop) : State → State → Prop
| trip (L : Trip) : Hop R L.first L.last
| move {s t : State} (k : R s t) : Hop R s t

/-- Sequence of trips and moves, maintaining P at each endpoint. -/
inductive Route (P : State → Prop) (R : State → State → Prop)
    (s : State) : State → Prop
| idle (l : P s) : Route P R s s
| tail {t r : State} (p : Route P R s t) (e : Hop R t r) (v : P r) : Route P R s r

namespace Route
variable {P : State → Prop} {R : State → State → Prop}

lemma left (h : Route P R s t) : P s := by induction h <;> assumption

lemma right (h : Route P R s t) : P t := by cases h <;> assumption

lemma trans (h : Route P R s t) (f : Route P R t r) : Route P R s r := by
  induction f with
  | idle => exact h
  | tail _ e v ih => exact ih.tail e v

lemma cons (h : Route P R s t) (e : Hop R r s) (l : P r) : Route P R r t :=
  ((idle l).tail e h.left).trans h

/-- Find a step where an invariant would fail, unless done.
Both route pieces available. -/
lemma pump (h : Route P R s t) (A : State → Prop) (start : A s)
    {B : Prop} (done : A t → B)
    (step : ∀ {u v}, Route P R s u → A u → Hop R u v → Route P R v t → A v ∨ B) :
    B := by
  by_contra ne
  have k {v} (r : Route P R s v) (f : Route P R v t) : A v := by
    induction r with
    | idle => exact start
    | tail q e _ ih =>
      exact (step q (ih (f.cons e q.right)) e f).resolve_right ne
  exact ne (done (k h (.idle h.right)))

end Route

structure Core (s : State) : Prop where
  level : s.level = 1
  sour : ¬ s.Good

/-- Bad at every node of the path. -/
abbrev Path := Route (fun s => ¬ s.Good) Rock
/-- Path with levels central (one). -/
abbrev Parade := Route Core Rock
/-- Parade with skimming kicks only. -/
abbrev Drift := Route Core Skim

lemma Hop.later (h : Hop Rock s t) : Later s t := by
  cases h with
  | trip L => exact L.surf.toLater
  | move k => exact k.time.1

lemma Hop.bound (h : Hop Rock s t) : t.T - s.T ≤ budget := by
  cases h with
  | trip L => exact L.surf.sail.bound
  | move k => rw [← k.time.2]; exact (Sail.refl _).bound

lemma Route.later {P : State → Prop} (h : Route P Rock s t) : Later s t := by
  induction h with
  | idle => exact .refl _
  | tail _ e _ ih => exact ih.trans e.later

lemma Drift.surf (h : Drift s t) : Surf s t := by
  induction h with
  | idle => exact .refl _
  | tail p e v ih =>
    apply ih.trans
    cases e with
    | trip L => exact L.surf
    | move k => exact k.surf p.right.level v.level

def Bound (R : State → State → Prop) :=
  ∃ b : ℝ, ∀ s t, R s t → t.T - s.T ≤ b

def Stops (A : State → Prop) := Bound (fun s t => A s ∧ Path s t)

/-- Chain a bounded initial phase with a previously stopping one. -/
lemma Stops.chain {A : State → Prop} (h : Stops A)
    (B : State → Prop) (I : State → State → Prop) (ib : Bound I)
    (start : ∀ s, ¬ s.Good → B s → A s ∨ I s s)
    (step : ∀ s t r, ¬ r.Good → I s t → Hop Rock t r → A r ∨ I s r) :
    Stops B := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, ib⟩ := ib
  refine ⟨max (max a b) (a + b + budget), ?_⟩
  rintro s t ⟨z, p⟩
  rcases start s p.left z with m | m
  · price only [h s t ⟨m, p⟩]
  refine Route.pump p (I s) m (fun i => by price only [ib s t i]) ?_
  intro r u _ i e q
  rcases step s r u q.left i e with g | g
  · right; price only [ib s r i, e.bound, h u t ⟨g, q⟩]
  · exact .inl g

/-- Bound duration uniformly. From high we sail until
at most central. From central we parade until low. From low
we sail until launched. -/
lemma reduction (trap : Stops Launched) (central : Bound Parade) : Bound Path := by
  have low : Stops (fun s => s.level < 1) := by
    apply trap.chain _ (fun s t => Sail s t ∧ t.level < 1)
      ⟨budget, fun _ _ h => h.1.bound⟩ (fun s _ l => .inr ⟨.refl s, l⟩)
    rintro s t u _ ⟨g, l⟩ e
    cases e with
    | trip L =>
      exact .inr ⟨g.trans L.surf.sail, L.surf.sail.red.trans_lt l⟩
    | move k =>
      rcases k.launch l with ⟨d, f⟩ | w
      · exact .inr ⟨g.trans f, d.trans_lt l⟩
      · exact .inl w
  have mid : Stops (fun s => s.level ≤ 1) := by
    apply low.chain _ _ central
    · intro s b l
      exact l.lt_or_eq.imp_right fun e => .idle ⟨e, b⟩
    intro s t r b p e
    have l := p.right.level.le
    have m : r.level ≤ 1 := by
      cases e with
      | trip L => exact L.surf.sail.red.trans l
      | move k => exact k.ceiling l
    exact m.lt_or_eq.imp_right fun g => p.tail e ⟨g, b⟩
  have all : Stops (fun _ => True) := by
    apply mid.chain _ (fun s t => Sail s t ∧ 1 < t.level)
      ⟨budget, fun _ _ h => h.1.bound⟩
    · exact fun s _ _ => (le_or_gt _ _).imp_right fun l => ⟨.refl s, l⟩
    rintro s t r _ ⟨g, l⟩ e
    have a : Sail t r := by
      cases e with
      | trip L => exact L.surf.sail
      | move k => exact (k.high l).2
    exact (le_or_gt _ _).imp_right fun d => ⟨g.trans a, d⟩
  obtain ⟨b, h⟩ := all
  exact ⟨b, fun s t p => h s t ⟨trivial, p⟩⟩

/-! ## Assembly -/

/-- Preservation of tiny harmonic residuals (at exponents up
to the coarse target plus slack) on trips. -/
def Tracks :=
  ∀ (L : Trip) (q : Q) (P : ℋ Port) (I n : ℋ ℤ) (b : ℝ),
    OnWave L.first.x q P I n →
    mode.target - 0.001 ≤ b → b ≤ 0.921 → K.Bd b (L.first.r q) →
    Open q L.last.x ∧ K.Bd b (L.last.r q) ∧
      (K.Lo b (L.first.r q) → K.Lo b (L.last.r q))

lemma forward (h : Tracks) (L : Trip) (a : L.first.Good) : L.last.Good := by
  obtain ⟨q, o, b⟩ := L.first.good_iff.mp a
  apply L.last.good_iff.mpr
  rcases o.nearest (s := L.first) (by vdom [b, target]) with e | ⟨_, _, _, w⟩
  · evrw [e, L.first.zero] at b
    refine ⟨_, low_open _, ?_⟩
    evrw [L.last.zero]
    vdom [b, L.first.mag, L.last.mag, L.surf.sail.red]
  · obtain ⟨u, v, _⟩ := h _ _ _ _ _ _ w (by price only) (by price only [target]) b
    exact ⟨_, u, v⟩

abbrev slack : ℝ := 0.0000001

lemma short (h : Tracks) (L : Trip) (d : L.last.T - L.first.T ≤ slack) :
    K.g.Dom L.first.ξ (K.val ^ slack * ‖L.last.ξ‖) ∧
    K.g.Dom L.last.ξ (K.val ^ slack * ‖L.first.ξ‖) := by
  have pos : 0 < slack := by unfold slack; norm_num
  rcases evsplit (L.q = .lf) with e | e
  · evrw [← L.first.full_lf e, ← L.last.full_lf e]
    have z : L.first.level ≤ L.last.level + slack := by
      price only [d, L.surf.sail.rates, pos, L.surf.le]
    constructor
    · vdom [L.first.mag, L.last.mag, z]
    · vdom [L.first.mag, L.last.mag, L.surf.sail.red, pos]
  have ne : ¬ Ev (L.first.q = .lf) := Ev.not_iff.mp e
  have f := L.first.fine_of ne
  evrw [← L.first.own, ← L.last.own]
  have bd : K.Bd 0.921 (L.first.r L.first.q) := by evrw [L.first.own]; exact L.first.fine f
  have lo : K.Lo (mode.target - 0.001) (L.first.r L.first.q) := by
    evrw [L.first.own]; exact L.first.ok.lo
  obtain ⟨b, m⟩ := bd.modt.mag lo.not_negl
  obtain ⟨_, _, _, w⟩ := (L.first.openQ.nearest (by vdom [bd])).resolve_left ne
  obtain ⟨_, u, j⟩ := h _ _ _ _ _ b w (by vdom [lo, m]) (by vdom [bd, m]) m.bd
  have z : K.Mag b (L.last.r L.last.q) := ⟨u, j m.lo⟩
  constructor <;> vdom [pos, m, z]

def asTrip {L : Purify.Leg Charge} (h : game.Bad mode L) : Trip := ⟨_, h.toFree⟩

lemma bad_path {L : Purify.Leg Charge} (h : game.Bad mode L) :
    Path (asTrip h).first (asTrip h).last :=
  (Route.idle (h.bad _ (asTrip h).left)).tail (.trip _) (h.bad _ (asTrip h).right)

lemma follow {L R : Purify.Leg Charge} (h : game.Bad mode L)
    (p : Relation.ReflTransGen (game.Edge mode) L R) :
    ∃ g : game.Bad mode R, Path (asTrip h).first (asTrip g).last := by
  induction p with
  | refl => exact ⟨_, bad_path h⟩
  | tail _ e ih =>
    obtain ⟨g, r⟩ := ih
    have a := bad_path e.right
    exact ⟨_, (r.tail (.move (Rock.of_kick (t := (asTrip e.right).first) e.kick)) a.left).trans a⟩

/-- Criterion in either mode, given the remaining three ingredients. -/
theorem criterion (h : Tracks) (trap : Stops Launched) (central : Bound Parade) :
    game.PathCriterion mode where
  forward _ f := forward h ⟨_, f⟩
  short := by
    refine ⟨slack, by unfold slack; norm_num, fun L f e => ?_⟩
    let t : Trip := ⟨_, f⟩
    exact short h t (t.surf.span.le (by
      have b : Ev (t.last.time = L.b) := t.time _
      have a : Ev (t.first.time = L.a) := t.time _
      evrw [b, a]; exact e))
  bounded := by
    obtain ⟨b, B⟩ := reduction trap central
    refine ⟨b + 1, fun L R l p => ?_⟩
    obtain ⟨r, q⟩ := follow l p
    have a : Ev ((asTrip l).first.time = L.a) := (asTrip l).time _
    have c : Ev ((asTrip r).last.time = R.b) := (asTrip r).time _
    evrw [← a, ← c]
    exact q.later.span.bound ((B _ _ q).trans_lt (by price only))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea
