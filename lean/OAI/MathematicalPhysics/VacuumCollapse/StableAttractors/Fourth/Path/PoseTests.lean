module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Dispatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Launch.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthRunCut
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RunGlide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSpeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Tube
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WTest.EngineWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Identifying peeled and entry waves

A cleared step body is a single WKB leg. At a spot of incidence, the phase
pose is obtained by a glide, and possibly a gratuitous jump (the test spot
might not be centered in the exact tube). Thus when peeling the wave we
can use the geometry tests at that same spot.

In reverse, if a launch coefficient is paired with a source, the projection
is a negative WKB wave. An entry geometry for that node forces every spot
in that pairing to see an entry wave, by gliding from the spot to the node.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

set_option autoImplicit false
noncomputable section

open Scan Run WTest Filter Topology
open Ep (K)
open scoped Accelerate

section
open scoped Dominance Price
variable [Epoch]

variable {c : Clock} {k : Shape} {a : ℋ (Atom R k)} {x y z : ℋ (X 4)} {m : ℝ}

/-! ## Spot helpers -/

theorem spot_small (h : c.Good R) : Ev (100 * radius ≤ c.d) := by
  unfold radius rate Clock.d
  dominance only [Ep.a_pos, h.sub]

/-- Slightly enlarged spot. -/
abbrev Local (x z : ℋ (X 4)) : Prop :=
  Ev (dist z x ≤ 2 * radius)

theorem local_spot (hz : (spot x).has z) : Local x z :=
  (show Ev (dist z x ≤ radius) from hz).mono fun hz => by price!

theorem Local.self : Local x x := local_spot (spot_self _)

theorem null_local {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} (h : ∀ z : ℋ (X 4), Local x z → Ev (f z = 0)) :
    (spot x).Null f := by
  have he : Ev (∀ z, dist z x ≤ 2 * radius → f z = 0) :=
    Ev.forall_iff.mpr fun z => Ev.imp_iff.mpr (h z)
  refine View.Null.zero.germ fun z hz => ?_
  change Ev (dist z x ≤ radius) at hz
  evt [he, hz]
  have hm : z ∈ Metric.ball x (2 * radius) := by price! only [hz, spotRadius_pos]
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds hm)
    fun y hy => (he y (le_of_lt hy)).symm

theorem spot_cap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {b : ℝ}
    (h : ∀ z : ℋ (X 4), (spot x).has z → K.Tame z R.mesh b f) :
    (spot x).Cap rate f := by
  have hm : (spot x).bare.Band 0 R.mesh b f :=
    (View.band_zero_bare R.mesh_pos.le).mpr fun z hz => (h z hz).sym
  refine ⟨_, hm.widen ?_⟩
  unfold rate Region.mesh
  price only [R.base_le, Ep.a_pos]

omit [Epoch] in
theorem pack_hit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {b r : ℝ} {σ τ : ℋ (Set (X 4))}
    (h : WKB.Pack K σ τ r b f) (hd : Ev (x ∈ σ)) (hx : Ev (f x ≠ 0)) :
    Ev (x ∈ τ) := by
  by_contra hn
  have he := h.localize x hd (Ev.not_iff.mpr hn)
  exact Ev.not_iff.mp hx (he.mono fun h => h.eq_of_nhds)

/-! ## Waves on incidence spots -/

theorem fuzz_floor {s t : ℋ ℝ} (h : Ev (s ≤ t)) :
    Ev (-fuzz ≤ t - s) := by
  evt [h, fuzz.pos] with h p
  exact (neg_nonpos.mpr p.le).trans (sub_nonneg.mpr h)

def tone [Cur] (a : Atom R k) (x : X 4) : ℝ :=
  a.M * a.φ x

/-- Pose setup used in both directions of handoff. `x` is the
spot center; the tube meets the enlarged spot at `y`. The underlying metric
is literally the host on this patch, so the single wave meets even
the full strong `WKB` phase definition here (frequency large). -/
structure Anchor (c : Clock) (a : ℋ (Atom R k)) (m : ℝ) (x y : ℋ (X 4)) : Prop where
  good : c.Good R
  freq : K.Mag m a.M
  high : 1.0558 * Ep.a ≤ m
  safe : Ev (R.safeAt c.δ a.pt)
  meets : Ev (y ∈ (a.lot c.d).tube)
  time : Ev (|y 0 - a.s| ≤ 3*c.d)
  near : Local x y
  metric : Ev (∀ z, dist z a.pt ≤ √c.d → R.actual z = R.host z)

namespace Anchor
open scoped EvRW
variable (h : Anchor c a m x y)
include h

theorem pos : Ev (0 < a.M) := by
  evt [h.freq.lo.ne_zero] with hn
  exact lt_of_le_of_ne' (len_nonneg _) hn

theorem half : Ev (R.safeAt (0.5*c.δ) a.pt) := by
  evt [h.safe, h.good.scope.margin.pos] with hs hp
  exact hs.mono (by price!)

theorem lot : WKB.Good c.S K (a.lot c.d) R.soft :=
  h.good.lot h.half h.pos

theorem range (hz : Local x z) :
    Ev (dist z a.pt ≤ 0.5 * √c.d ∧ |z 0 - a.s| ≤ 4*c.d) := by
  have hd := h.good.tube_dist h.half h.pos h.meets
  have hb : Ev (‖y - a.pt‖ ≤ √c.d / 4) := by unfold Clock.d; dominance only [hd]
  evt [hz, h.near, h.time, hb, spot_small h.good] with hz hy ht hb hs
  rw [← dist_eq_norm] at hb
  have hzy : dist z y ≤ c.d / 4 := by
    rw [dist_comm] at hy
    price! only [dist_triangle z x y, hz, hy, hs]
  price! only [ht, hb, hzy, dist_triangle z y a.pt, dist_le_pi_dist z y 0, d_range c]

theorem core (hz : Local x z) : Seam.Core (a.lot c.d).b z := by
  refine ⟨?_, 0.5, by norm_num, ?_⟩
  · evt [h.range hz] with hr
    change a.s - 10*c.d < z 0 ∧ z 0 < a.s + 10*c.d
    price! only [hr.2, d_range c]
  · evt [h.range hz] with hr
    refine le_trans ?_ hr.1
    rw [dist_eq_norm, dist_eq_norm]
    exact X.norm_tail_le (z - a.pt)

theorem valid (hz : Local x z) :
    Ev (Seam.Valid (ER.tensor R.host) a.s a.p z) :=
  h.lot.valid (h.core hz)

theorem star (hz : Local x z) :
    Ev (ER.unpack (Ep.gStar z) = ER.tensor R.host z) := by
  evt [h.metric, h.range hz] with g hr
  exact congrArg ER.unpack (g z (by price! only [hr.1]))

abbrev slope [Cur] (a : Atom R k) :=
  Seam.cov (ER.tensor R.host) a.s a.p

omit h in
theorem grad_tone [Cur] (a : Atom R k) :
    grad (tone a) = fun z => a.M • slope a z := by
  funext z i
  unfold grad pd
  rw [show tone a = a.M • a.φ from rfl, fderiv_const_smul_field]
  rfl

theorem pose : Ev (Ep.testPose x (tone a) = a.pose x) := by
  evt [h.valid Local.self, h.star Local.self, h.pos] with hv hg hp
  have hf : 0 < (ER.tensor R.host x).inv.mv (a.M • slope a x) 0 := by
    rw [Mat.mv_smul]
    exact mul_pos hp hv.future
  dsimp only [Ep.testPose]
  rw [grad_tone, hg, Real.sign_of_pos hf, one_smul]
  rfl

theorem slope_mag (hz : Local x z) : K.Mag 0 (X.tail (slope a z)) := by
  have hc := h.core hz
  have hm := h.lot.flow_mag
    (z := (((a.lot c.d).coords z).1, a.p))
    h.lot.seam h.lot.r_le_k hc.1 (h.lot.coords_near hc) h.lot.p_mag
  refine hm.congr ?_
  evt [h.valid hz] with hv
  unfold slope
  rw [hv.cov_eq, Ray.cov, X.tail_cons]
  rfl

theorem slope_sym (hz : Local x z) :
    K.g.Sym ⊤ (slope a) z (fun _ => K.val ^ R.soft) (K.val ^ (0:ℝ)) :=
  (h.lot.tame_cov (h.core hz)).sym

theorem grad_mag : K.Mag m (grad (tone a) x) := by
  have hb := (h.slope_sym Local.self).val
  have hlo : Ev (‖X.tail (slope a x)‖ ≤ ‖slope a x‖) := Ev.all (X.norm_tail_le _)
  simp only [grad_tone]
  dominance only [hb, hlo, h.slope_mag Local.self, h.freq]

theorem wkb : WKB x (fun p => ER.unpack (Ep.gStar p)) (tone a) := by
  refine ⟨?_, h.grad_mag.bd.modt, h.grad_mag.lo.mono (by price only [h.high, Ep.a_pos]), ?_, ?_⟩
  · intro z hz n hn
    evt [h.valid (local_spot hz)] with hv
    exact (contDiffAt_const.mul hv.smooth).of_le (WithTop.coe_le_coe.mpr le_top)
  · intro z hz
    have hm := h.grad_mag
    simp only [grad_tone] at hm ⊢
    refine (((Gauge.Sym.const Gauge.Dom.refl).smul
      (h.slope_sym (local_spot hz))).mono ?_).cost ?_
    · dominance only [hm, h.freq]
    · have hh : R.soft ≤ 0.1 * Ep.a := by
        unfold Region.soft Region.mesh
        price only [R.base_le, Ep.a_pos]
      intro
      dominance only [hh]
  · refine null_local fun z hz => ?_
    evt [h.valid hz, h.star hz] with hv hg
    rw [grad_tone, hg, Mat.bil_smul_left, Mat.bil_smul_right, slope, hv.null, smul_zero, smul_zero]

theorem duration :
    K.Mag 0 (Real.exp ((Ep.testPose x (tone a)).t - a.node.t)) := by
  apply K.mag_exp_zero
  refine ⟨4, ?_⟩
  evt [h.range Local.self] with hr
  change |x 0 - a.s| ≤ 4*_
  price! only [hr.2, d_range c]

theorem close : ¬ K.Lo 0 (y - x) := by
  have hd := h.near
  simp only [Local, dist_eq_norm] at hd
  unfold radius rate at hd
  dominance only [hd, Ep.a_pos]

theorem offset : ¬ K.Lo 0 (X.tail (slope a y) - X.tail (slope a x)) := by
  have hg := h.lot.cov_lip (q := (y, a.p)) (q' := (x, a.p)) h.lot.seam h.lot.r_le_k
    ⟨h.core h.near, h.lot.p_mag⟩ ⟨h.core Local.self, h.lot.p_mag⟩
  change K.g.Dom (slope a y - slope a x) _ at hg
  simpa only [X.tail_sub] using
    show ¬ K.Lo 0 (X.tail (slope a y - slope a x)) from by
      simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
        max_eq_left (norm_nonneg _)] at hg
      dominance only [hg.tail, h.close]

theorem jump : PJump (a.pose y) (Ep.testPose x (tone a)) := by
  evrw [h.pose]
  apply PJump.of_mom (m := m)
  · apply Scale.Lo.len
    change K.Lo m (a.M • X.tail (slope a y))
    dominance only [h.freq, h.slope_mag h.near]
  · simpa only [Atom.pose, Node.pt_mk] using h.close
  · change ¬ K.Lo m (a.M • X.tail (slope a y) - a.M • X.tail (slope a x))
    simp only [← smul_sub]
    dominance only [h.offset, h.freq]

omit h in
theorem entry {d : ℝ} (h : Anchor c a m x x) (ht : Ev (x 0 ≤ a.s))
    (he : Ep.EntryRay d a.node) :
    Ep.EntryWave d x (tone a) := by
  have hg : PGlide R.scene (Ep.testPose x (tone a)) a.node := by
    evrw [h.pose]
    exact ⟨_, fuzz.small, h.good.tube_glide_back h.half h.pos h.meets (Ev.all le_rfl)
      (fuzz_floor ht)⟩
  obtain ⟨b, u, hb, hu, hf, hd⟩ := he
  refine ⟨h.wkb, b, u, hb, hu, hg.free.trans hf, ?_⟩
  simpa only [sub_self, sub_sub_sub_cancel_right] using hd.exp_sub h.duration

theorem peel {d : ℝ} (ht : Ev (a.s ≤ y 0)) (he : Ep.PeelRay d a.node) :
    Ep.PeelWave d x (tone a) := by
  have hg : PGlide R.scene a.node (a.pose y) :=
    ⟨_, fuzz.small, h.good.tube_glide h.half h.pos h.meets (Ev.all le_rfl) (fuzz_floor ht)⟩
  obtain ⟨b, u, hb, hu, hf, hd⟩ := he
  -- Short forward glide plus gratuitous jump (> tolerated packet
  -- radius is OK; the spot offset still has negative magnitude).
  refine ⟨h.wkb, b, u, hb, hu, (hf.trans hg.free).trans h.jump.free, ?_⟩
  simpa only [sub_add_sub_cancel, add_zero] using h.duration.exp_add hd

end Anchor

/-! ## Entry pairing -/

open MeasureTheory

variable {q : Ticket} {s : Stage q} {w : Slot}

theorem Mail.anchor (l : Mail s w) {a : ℋ q.A} {v : ℋ q.k.Field}
    (ha : Ev (a ∈ l.D.atoms)) (hm : K.Mag m a.M) (high : 1.0558 * Ep.a ≤ m)
    (hv : WKB.Amp K (a.lot s.h.c.d) R.mesh (100*q.x) v)
    (hx : Ev (l.f x ≠ 0)) (hn : Ev (v x ≠ 0)) :
    Anchor s.h.c a m x x ∧ Ev (x 0 ≤ a.s) := by
  obtain ⟨seed, seam⟩ := l.start ha
  have ht : Ev (x 0 ≤ a.s ∧ |x 0 - a.s| ≤ 3*s.h.c.d) := by
    evt [hx, seam, l.support] with hx hs hh
    price! only [hs, hh x hx, dist_le_pi_dist x l.y 0, d_range s.h.c]
  refine ⟨⟨s.guides.good, hm, high, ?_, pack_hit hv ?_ hn,
    ht.mono And.right, Local.self, ?_⟩, ht.mono And.left⟩
  · exact (s.guides.report seed).valid.safe.mono fun h => h ⟨0, 0, a.node⟩ Input.Reaches.start
  · evt [ht]
    change a.s - 10*s.h.c.d < x 0 ∧ x 0 < a.s + 10*s.h.c.d
    price! only [ht, d_range s.h.c]
  · have hg := Launch.patch_host s.guides.good (s.guides.safe l.center)
      (s.guides.clear l.center)
    evt [hg, l.launched.atoms, ha] with hg hb ha
    intro z hz
    exact hg z (by price! only [hz, (hb a ha).2.2.1, dist_triangle z a.pt l.y])

omit [Epoch] in
theorem left_active {ι : Type} [Fintype ι] {w v : ι → ℂ} (h : w ⬝ᵥ v ≠ 0) : w ≠ 0 :=
  fun he => h (by rw [he, zero_dotProduct])

/-- Test the negative wave against the source. At each spot
where both source and projection amplitude are active, we have
an entry wave; glue spot cancellations to the full pairing. -/
public theorem incidence
    (inside : ∀ {x : ℋ Node} {d : ℝ}, Ep.EntryRay d x →
      ∃ δ : ℋ ℝ, Margin δ ∧ Ev (Metric.closedBall x.pt δ ⊆ Ep.Wpunct 20)) :
    Incidence := by
  intro q s w l a m ha hm tight high he
  obtain ⟨v, hv, proj⟩ := l.launched.projects a ha
  have hw : Cancels (wave (fun y => -tone a y) (fun y => l.f y ⬝ᵥ v y)) := by
    refine Cancels.of_quiet (z := l.y) (K.const_bd 1).modt ?_ fun x hx => ?_
    · evt [l.support] with hs
      exact fun p hp => (hs p (left_active hp)).trans (by price! only [d_range s.h.c])
    have hf := hx.mono left_active
    obtain ⟨ha', ht'⟩ := l.anchor ha hm high hv hf
      (hx.mono fun hx he => hx (by rw [he, dotProduct_zero]))
    have ent := (ha'.entry ht' he).neg
    have hc : Ep.ClearIn x := by
      obtain ⟨δ, b, hi⟩ := inside ent.2
      refine ⟨l.clear x (hf.mono fun hf => subset_tsupport _ hf), δ, b.pos, b.2, ?_⟩
      simpa only [Ep.testPose, Node.pt_mk] using hi
    have amp := spot_cap fun z hz => hv.tame z (ha'.core (local_spot hz)).1
    refine ⟨ent.1.tone, Quiet.sum fun i _ => ?_⟩
    exact (l.test tight i x hc _ ent).mul_amp (amp.eval i)
  refine (proj.add hw).congr ?_
  evt []
  rw [sub_add_eq_add_sub, add_sub_assoc]
  refine add_eq_left.mpr (sub_eq_zero.mpr ?_)
  apply integral_congr_ae
  filter_upwards with p
  simp [wave, WKB.wave, WKB.carrier, dotProduct_smul, tone, mul_assoc]

/-! ## Peel pairing -/

theorem leg_span {d : ℝ} {B : ℋ (Book R k)} {w : ℋ ℂ} {v : ℋ k.Field}
    (he : Ep.PeelWave d x (tone a)) (t : ℋ ℝ) (hv : Ev (v = B.leg a t))
    (ha : (spot x).Cap rate (B.amp a))
    (hw : K.Modt w) (i : Twin.Idx k.Idx) :
    Span x (Ep.PeelWave d x) (fun y => (cash w v y i : ℂ)) := by
  have hc (t : ℋ ℝ) : (spot x).Cap rate (R.cut t) :=
    spot_cap fun y _ => R.tame_cut t y
  have amp := ((ha.eval i).smul_left ((hc a.s).sub (hc t))).const_mul hw
  refine ((Span.of_wave he he.1.tone amp).re (fun _ hp => hp.neg)).congr ?_
  refine View.Null.zero.congr ?_
  evt [hv]
  funext y
  rw [hv]
  symm
  apply sub_eq_zero.mpr
  change (Complex.ofReal (w * B.leg a t y i).re) = _
  apply congrArg (fun z : ℂ => Complex.ofReal z.re)
  simp only [Book.leg, Book.wave, WKB.wave, WKB.carrier, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, wave, tone, Complex.ofReal_mul, mul_assoc]
  rw [mul_left_comm _ (Complex.exp _), mul_left_comm w]

theorem clear_away (c : Clock) {x : ℋ (X 4)}
    (ha : Ev (Away R.rulings (c.d ^ (0.2 : ℝ)) x)) :
    Ev (Away R.rulings (3 * √c.d) x) := by
  have hs : Ev (3 * √c.d ≤ c.d ^ (0.2 : ℝ)) := by
    unfold Clock.d
    dominance only [c.D.val_mag]
  evt [ha, hs]
  exact fun l hl t ht => hs.trans (ha l hl t ht)

variable {cp : Coupon s w} {p : ℋ q.Piece}

/-- At a spot away from all bends: clearance makes a peelable
body piece a pure leg; if incident, identify its peel wave. -/
theorem body_wave (e : Arrival cp p.toTerm)
    (hf : Ev (p.Fits s.h.c.d s.B)) (hm : 1.0558 * Ep.a ≤ e.m)
    (hp : s.h.Peels p.atom.node) (hx : ¬ Ep.NearAny Ep.bendRadius x)
    (hy : Local x y) (hn : Ev (p.u y ≠ 0)) :
    Ep.PeelWave 1.025 x (tone p.atom) ∧ Ev (p.u = s.B.leg p.atom p.t) := by
  have hc := s.guides.good
  have ha := hp.away x (by
    change Ev (dist x p.atom.pt ≤ _)
    evt [hf, hy, hn, spot_small hc] with hf hy hn hr
    rw [dist_comm] at hy
    price! only [(hf.support y hn).2, dist_triangle x y p.atom.pt,
      hy, hr, d_range s.h.c]) hx
  have hl := (hf.and ha).mono fun ⟨h, g⟩ => h.clear rfl g
  have hv : Ev (s.B.amp p.atom y ≠ 0) := by
    evt [hl, hn]
    intro he
    apply hn
    simp [hl, Book.leg, Book.wave, WKB.wave, he]
  have hs : Ev (R.safeAt s.h.c.δ p.atom.pt) := by
    evt [cp.report.valid.safe, e.hit] with h g
    exact h p.toTerm.point g
  have anch : Anchor s.h.c p.atom e.m x y := by
    refine ⟨hc, e.freq, hm, hs, pack_hit e.book.localized (Ev.all trivial) hv, ?_, hy, ?_⟩
    · have hh : Ev (R.h ≤ s.h.c.d) := by
        unfold Region.h Clock.d
        dominance only [hc.sub, R.mesh_pos]
      evt [hh, hf, hn]
      price! only [hh, (hf.support y hn).1, hf.sep.2, d_range s.h.c]
    · evt [Launch.patch_host hc hs (clear_away _ ha)] with g
      exact fun z hz => g z (by price! only [hz])
  exact ⟨anch.peel ((hf.and hn).mono fun ⟨h, h'⟩ => (h.support y h').1.1) hp.pose, hl⟩

/-- Each long contribution is marked and has weak peel labeling.
Where locally active, even a single peel wave (and conjugate)
with amplitude suffices. -/
public theorem canLabel : CanLabel := by
  intro q s w cp p e hf mark hm hp hw
  constructor
  · simp [mark]
  · intro x hx
    refine hp.zone x ?_ (hx.mono fun h => h.2)
    change Ev (x ∈ Metric.closedBall p.atom.pt _)
    evt [hx, hf]
    have ht := tsupport_cash _ _ hx.1
    exact closure_minimal (fun y hy => (hf.support y hy).2) Metric.isClosed_closedBall ht
  intro i x _ hx
  by_cases ha : ∃ y : ℋ (X 4), Local x y ∧ Ev (p.u y ≠ 0)
  · obtain ⟨y, hy, hn⟩ := ha
    obtain ⟨he, hv⟩ := body_wave e hf hm hp hx hy hn
    refine leg_span he p.t hv ?_ hw i
    exact spot_cap fun z _ => e.book.localized.tame z (Ev.all trivial)
  · refine Span.ofReal_null (null_local fun y hy => ?_)
    have he : Ev (p.u y = 0) := by
      by_contra h
      exact ha ⟨y, hy, Ev.not_iff.mpr h⟩
    evt [he]
    simp [cash, he]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
