module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Bay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage.Interference
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage.Mirage
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak

/-!
# The exact limit at a source

Continuation of Mirage. Suppose `Excised`: the only relevant wave data
for our would-be obstruction (shade) are under the low barrier near
the source line.

* Transport data by the model. Along such a journey, the pairing
  with the shade — after encoding each frame by the badge — is
  constant to negligible errors. This follows from model agreement
  with actual propagation in short steps (`Booth.same`).
* This works for both strongly converging and bounded weakly null ("ghost")
  inputs. Use the latter to run the lace contraction mechanism with
  masks near the source: masks too preserve the pairing up to negligible
  errors; the badge is invisible to high-frequency transport.
  This forces a nonvanishing exact limiting functional after normalization.
* Transport this functional along the **limit** model; it is then the
  precise limit of (normalized) shade pairings throughout a period.
  Hence it is supported at the source (plus slots), and satisfies a
  seam twist since badges are periodic in the limit.
* But this is precisely the scenario ruled out in Interference via
  twisted jet steering. Thus excision can't hold.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open Aug ER Focus Cyl
open scoped Accelerate FastAdditive

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale} {p : ℋ (Play c)}
  {D : Shade j K p} {s t T : ℝ}
  {x y : ℋ (State c)} {x₀ : State c}

lemma Excised.echo {r} (e : Excised D) (hr : Room j r)
    (hx : Test K (workHi c) x) (hy : Test K (workHi c) y)
    (he : Ev (x.decode.Agree (underLo j r) y.decode)) :
    D.Echo t x t y := by
  refine .sub (e hr (hy.sub hx) ?_ t)
  evt [hx.has, hy.has, he] with hx hy he
  rw [State.decode_sub five_workHi hy hx]
  have := (Snap.Agree.refl _ y.decode).sub he
  simpa only [sub_self] using this

lemma Sharp.test (h : Sharp x x₀) : Test K (workHi c) x :=
  let ⟨r, hr⟩ := h.bounded
  .of_bd (K.const_bd r).modt hr

open Wave.HF

abbrev Ghost (x : ℋ (State c)) := Pale (workHi c) x

lemma Ghost.haze (h : Ghost x) : Haze x 0 :=
  Small.iff_lim.mp (h.small (Nat.cast_lt.mpr (by have := five_workHi (c := c); omega)))

lemma focus_lt : ‖focus‖ < Real.pi :=
  lt_of_lt_of_le (by norm_num [focus, X.norm_cons]) Real.two_le_pi

/-! ## Pairing along the model -/

namespace Screen

variable (m : Screen j p T)

lemma inner : Room j (m.r / 2) := Ev.const_iff.mp (m.booths.mono fun h => h.inner)

include m in
lemma small {P : X 3 → Prop} (hp : ∀ᶠ z in 𝓝 focus, P z) :
    ∃ r, Room j r ∧ ∀ z ∈ underLo j r, P z :=
  let ⟨_, hr, h⟩ := Metric.mem_nhds_iff.mp hp
  ⟨_, m.inner.smaller (lt_min hr m.inner.pos) (min_le_right ..),
    fun _ hz => h (hz.1.trans_le (min_le_left ..))⟩

/-- Trajectory with anchor datum `x` at time `s`, encoded at observation time `t`. -/
def frame (s : ℝ) (x : ℋ (State c)) (t : ℝ) : ℋ (State c) :=
  badge p m.σ t (track p m.A s t x)

lemma here (hx : Ev (Hi x)) : Ev (m.frame t x t = badge p m.σ t x) := by
  evt [m.booths, hx] with h hx
  rw [frame, h.live.init hx]

variable [c.Ready]

/-- Pairing essentially constant along encoded trajectories (given testing bounds). -/
lemma journey (h : D.Valid v) (e : Excised D) {u : ℝ} (hx : Ev (Hi x))
    (htest : ∀ a ∈ Icc s t, Test K (workHi c) (m.frame u x a))
    (hs : 0 ≤ s) (ht : t ≤ T) (hst : s ≤ t) :
    D.Echo s (m.frame u x s) t (m.frame u x t) := by
  rcases hst.eq_or_lt with rfl | hst
  · exact Scale.Negl.zero.congr (Ev.all (sub_self _).symm)
  refine link (R := fun a b => D.Echo a (m.frame u x a) b (m.frame u x b)) hst
    (lt_min m.step h.positive) Shade.Echo.trans ?_
  -- Each short step: actual propagation preserves pairing up to negligible
  -- error; replace back by the encoded trajectory via agreement below.
  intro a b ha hab hb hi
  obtain ⟨hd, hl⟩ := le_min_iff.mp hi.le
  have hx₁ := htest _ ⟨ha, hab.le.trans hb⟩
  have hx₂ := htest _ ⟨ha.trans hab.le, hb⟩
  have hl' := sub_le_iff_le_add'.mp hl
  have hev := Ev.all (And.intro hab.le hl')
  refine (h.step cv_const.dom hx₁ hev).trans
    (e.echo m.inner (h.free workHi_working hx₁ hev) hx₂ ?_)
  evt [m.booths, hx] with g hx
  unfold frame
  rw [← g.live.paste (t := a) hx b]
  exact g.same hab (Icc_subset_Icc (hs.trans ha) (hb.trans ht)) hd hl' (g.live.track_hi hx)

/-! ## Strong convergence and ghosts -/

lemma bump_cv (hx : Haze x x₀) : Sharp (bump p m.σ t x) (bump j.base m.τ t x₀) :=
  m.band.bump_cv (m.booths.mono fun h => h.tag) m.tag m.label_cv hx

lemma badge_cv (hx : Sharp x x₀) : Sharp (badge p m.σ t x) (badge j.base m.τ t x₀) :=
  hx.add (m.bump_cv hx.haze)

lemma frame_cv (hx : Sharp x x₀) :
    Sharp (m.frame s x t) (badge j.base m.τ t (track j.base m.B s t x₀)) :=
  m.badge_cv (m.band.track_cv cv_const cv_const hx)

-- Smoothing: the badge difference tends to zero strongly on ghosts.

lemma bump_small (hx : Ghost x) : Sharp (bump p m.σ t x) 0 := by
  simpa only [m.tag.bump_zero m.band.limit] using m.bump_cv (t := t) hx.haze

lemma ghost_bump (hx : Ghost x) : Ghost (bump p m.σ t x) :=
  (Small.iff_lim.mpr (m.bump_small hx)).weak

lemma wave_badge (hx : Ghost x) (hy : Ev (badge p m.σ t x = y)) :
    Wave.HF.Small (Wave.Y IdS) (workHi c) (y.wave - x.wave) := by
  have hb : Sharp (y - x) 0 := (m.bump_small (t := t) hx).congr' (by
    filter_upwards [hy] with i he; rw [← he, badge, add_sub_cancel_left]) rfl
  exact Small.iff_lim.mpr hb.wave

lemma ghost_lift (hx : Ghost x) :
    ∃ y : ℋ (State c), Ghost y ∧ Ev (badge p m.σ t y = x) := by
  have hb := m.ghost_bump (t := t) hx
  refine ⟨_, hx.sub (hb.sub (m.ghost_bump (t := t) hb)), ?_⟩
  evt [m.booths, hx.has] with h hx
  exact h.tag.lift_eq h.live.toCharts hx

lemma ghost_track (hst : s ≤ t) (hx : Ghost x) : Ghost (track p m.A s t x) := by
  rcases hst.eq_or_lt with rfl | hst
  · apply Wave.HF.Weak.congr hx
    evt [m.booths, hx.has] with h hx
    rw [h.live.init hx]
  refine Pale.make ?_ (m.band.mirror.hf ten_workHi hst hx.wave).right
  simpa only [m.band.master.finite.ticks_zero] using!
    m.band.ticks_cv (cv_const (a := s)) (cv_const (a := t)) hx.haze

lemma ghost_frame (hst : s ≤ t) (hx : Ghost x) : Ghost (m.frame s x t) :=
  let ht := m.ghost_track hst hx
  ht.add (m.ghost_bump ht)

variable (h : D.Valid v) (e : Excised D)
include h e

/-- Given any ghost input, undo the badge and go for the journey.
Endpoint data are related by high-frequency model transport and give
the same pairing up to negligible errors. -/
lemma ghost_echo (hx : Ghost x) (hs : 0 ≤ s) (ht : t ≤ T) (hst : s < t) :
    ∃ y : ℋ (State c), Ghost y ∧ D.Echo s x t y ∧ Wave.HF m.B (workHi c) s t x.wave y.wave := by
  obtain ⟨u, hu, he⟩ := m.ghost_lift (t := s) hx
  refine ⟨_, m.ghost_frame hst.le hu, ?_, ?_⟩
  · apply Scale.Negl.congr (m.journey h e hu.has
      (fun _ ha => (m.ghost_frame ha.1 hu).test) hs ht hst.le)
    evt [m.here (t := s) hu.has, he] with ha he
    rw [ha, he]
  · exact (m.band.mirror.hf ten_workHi hst hu.wave).upgrade (m.wave_badge hu he)
      (m.wave_badge (m.ghost_track hst.le hu) (Ev.all rfl))

def Hop (D : Shade j K p) (δ s t : ℝ) :=
  ∀ x : ℋ (State c), Ghost x → ∃ y : ℋ (State c), Ghost y ∧ D.Echo s x t y ∧
    Laced (fun _ => focus) m.B (workHi c) δ s t x.wave y.wave

/-- Take a long trip with masks between shorter legs. The disposition
of high frequencies is now constrained to rays threading a fine lace. -/
lemma cycle (ht : 0 < T) {δ} (hδ : 0 < δ) : m.Hop D δ 0 T := by
  obtain ⟨f⟩ := scrim (isCompact_singleton (x := focus)) (by simpa using focus_lt)
    (U := closedBall focus δ) (by simpa using closedBall_mem_nhds focus hδ)
  obtain ⟨_, hr, hf⟩ := m.small (f.one focus rfl)
  have hbkg := m.band.mirror.limit
  refine link ht hδ ?_ ?_
  · intro a b b' h₁ h₂ x hx
    obtain ⟨y, hy, e₁, l₁⟩ := h₁ x hx
    obtain ⟨z, hz, e₂, l₂⟩ := h₂ y hy
    exact ⟨_, hz, e₁.trans e₂, l₁.trans l₂ hbkg⟩
  intro a b ha hab hb hd x hx
  have cut := f.pale true hx
  obtain ⟨y, hy, echo, hw⟩ := m.ghost_echo h e cut ha hb hab
  refine ⟨_, hy, (e.echo hr hx.test cut.test ?_).trans echo,
    f.lace true hbkg hab.le hd.le hx hw Subset.rfl⟩
  evt [hx.has] with hx
  refine ⟨rfl, fun u hu => ?_⟩
  rw [f.read true hx, hf _ hu, one_smul]

end Screen

variable [c.Ready]

/-- Excision forces a nonzero limiting functional on the seam, since
otherwise high-frequency packets could both almost saturate the dual
norm and lose energy by propagation (see Lace). -/
lemma loud (h : D.Valid v) (e : Excised D) :
    Nonempty (Signal K (workHi c) (D.ℓ 0)) := by
  have hh := h.taut (γ := fun _ => focus) continuous_const (fun _ => rfl) h.deck.host.stage.ray
  obtain ⟨n, hn, hpos⟩ := (hh.and (eventually_gt_atTop 0)).exists
  obtain ⟨m⟩ := screen h.toWorld (n * j.root.L)
  obtain ⟨δ, hδ, ht⟩ := hn m.band.mirror.limit m.glazed
  exact h.signal ht (m := id) ⟨1, (Aug.level c).op_lower le_rfl⟩ h.witness
    (m.cycle h e (mul_pos (by positivity) h.positive) hδ)

/-! ## The invariant voice -/

namespace Screen

variable (m : Screen j p j.root.L) (S : Signal K (workHi c) (D.ℓ 0))

/-- Transfer of the seam functional via the exact limit model,
defined to make invariance, joint continuity and nontriviality immediate. -/
def call (t : ℝ) (x : State c) :=
  S.note (badge j.base m.τ 0 (track j.base m.B t 0 x))

lemma joint {s : ℋ ℝ} (hx : Sharp x x₀) (hs : Cv s t) :
    Cv (m.call S s x) (m.call S t x₀) :=
  let h := m.band.steady
  let ht := h.track_cv hs (cv_const (a := 0)) hx
  S.stable (ht.add (h.bump_cv (Ev.all m.tag) m.tag
    (fun hc => CvJet.fixed (m.tag.reg _) hc) ht.haze))

variable {x y : State c}

omit [c.Ready] in
lemma call_zero (hx : Hi x) : m.call S 0 x = S.note (badge j.base m.τ 0 x) := by
  rw [call, m.band.master.finite.init hx]

lemma nonzero : ∃ x : State c, Deep x ∧ m.call S 0 x ≠ 0 := by
  apply loud_fast (fun hu => m.joint S hu cv_const)
  obtain ⟨_, hy, hn⟩ := S.loud
  obtain ⟨x, hx, rfl⟩ := m.tag.onto (t := 0) m.band.limit hy
  exact ⟨x, hx, (m.call_zero S hx).symm ▸ hn⟩

lemma invariant (hx : Hi x) (s t) :
    m.call S t (track j.base m.B s t x) = m.call S s x := by
  unfold call
  rw [m.band.master.finite.paste hx]

variable (h : D.Valid v) (e : Excised D)
include h e

/-- At times in a period, identifies the transfer as the limit of
actual pairings (with encoding). Use the journey anchored at that time,
appealing to the known limiting description at zero. -/
lemma detect (hx : Hi x) (ht : t ∈ Icc 0 j.root.L) :
    Cv (S.μ * D.ℓ t (badge p m.σ t x)) (m.call S t x) := by
  have he := m.journey (u := t) h e (Ev.all hx)
    (fun _ _ => (m.frame_cv hx.sharp).test) le_rfl ht.2 ht.1
  refine (he.cv S.modt (S.detect (m.frame_cv hx.sharp))).congr' ?_
  filter_upwards [m.here (t := t) (Ev.all hx)] with i hi
  rw [hi]

lemma sub (hx : Hi x) (hy : Hi y) (t) (ht : t ∈ Icc 0 j.root.L) :
    m.call S t (x - y) = m.call S t x - m.call S t y := by
  refine tendsto_nhds_unique (m.detect S h e (hx.sub hy) ht)
    (((m.detect S h e hx ht).sub (m.detect S h e hy ht)).congr' ?_)
  filter_upwards [m.booths] with i g
  rw [g.tag.badge_sub g.live.toCharts hx hy, map_sub, mul_sub]

lemma smul (hx : Hi x) (t) (ht : t ∈ Icc 0 j.root.L) (z : ℂ) :
    m.call S t (z • x) = z * m.call S t x := by
  refine tendsto_nhds_unique (m.detect S h e (hx.smul z) ht)
    (((m.detect S h e hx ht).const_mul z).congr' ?_)
  filter_upwards [m.booths] with i g
  rw [g.tag.badge_smul g.live.toCharts hx, map_smul, smul_eq_mul, mul_left_comm]

lemma supported (hx : Hi x) (hz : x.slots = 0) (hd : data x =ᶠ[𝓝 focus] 0)
    (t) (ht : t ∈ Icc 0 j.root.L) :
    m.call S t x = 0 := by
  obtain ⟨_, hr, hf⟩ := m.small hd
  have hn := e hr hx.sharp.test (Ev.all ⟨hz, hf⟩) t
  refine tendsto_nhds_unique (m.detect S h e hx ht) ((S.modt.mul_negl hn).cv.congr' ?_)
  filter_upwards [m.booths] with i g
  rw [g.tag.badge_same g.live.toCharts hz hd]

/-- Seam relation by comparing two ways to get the limit of pairings. -/
lemma twist {a} (ha : Cv D.w a) (hx : Hi x) :
    m.call S j.root.L x = a * m.call S 0 x := by
  have hs : badge j.base m.τ j.root.L = badge j.base m.τ 0 := by
    simpa only [zero_add] using! badge_shift (t := 0) h.deck.host m.shift
  rw [m.call_zero S hx, ← hs]
  refine tendsto_nhds_unique (m.detect S h e hx (right_mem_Icc.mpr h.positive.le))
    ((ha.mul (S.detect (m.badge_cv hx.sharp))).congr' ?_)
  filter_upwards [h.twist] with i hw
  specialize hw 0
  rw [zero_add] at hw
  rw [hw, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]

end Screen

/-- A shade cannot be localized to source germs. -/
public theorem no_excision (h : D.Valid v) : ¬ Excised D := by
  intro e
  obtain ⟨S⟩ := loud h e
  obtain ⟨m⟩ := screen h.toWorld j.root.L

  -- Convert the seam relation to the steering convention.
  obtain ⟨a, han, ha⟩ := exists_cv_mem (isCompact_closedBall (0 : ℂ) 1)
    (h.disk.mono fun hw => mem_closedBall_zero_iff.mpr hw.2)
  have hf := m.band.master.finite
  have hne : a ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx, hn⟩ := m.nonzero S
    apply hn
    rw [← m.invariant S hx.hi 0 j.root.L, m.twist S h e ha (hf.track_hi hx.hi), zero_mul]
  have hin : 1 ≤ ‖a⁻¹‖ := by
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr hne)).mpr (mem_closedBall_zero_iff.mp han)
  have hw {x : State c} (hx : Hi x) : a⁻¹ * m.call S j.root.L x = m.call S 0 x := by
    rw [m.twist S h e ha hx, inv_mul_cancel_left₀ hne]

  exact Oracle.refute h.positive (m.calibrated rfl) ⟨m.band.master, a⁻¹, hin, m.call S,
    m.nonzero S, m.sub S h e, m.smul S h e, m.invariant S, m.joint S, hw, m.supported S h e⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage
