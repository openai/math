module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Inner
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondECapAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Collar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SecondETailCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCapGeo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.E5Persistence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearBlock.CylValid.FIRPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.QuasiCompactAt

/-!
# Stabilize exterior and smooth (Stow.2–3)
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow

open scoped Accelerate FastAdditive
set_option autoImplicit false

/-!
## Cap stabilization on fixed exterior

The seed already has pointwise damping in the analytic cylinder
(including the auxiliary region), so we needn't reset the
damping for the fictitious continuation. The resulting stress has
clearance. Preserve the solution and damping while adding a cap FIR
and updating the stress; get linear stability as in V E4.
-/

open StableAttractors.Extensions
open scoped EO Price

open Set ER E5

abbrev CapList := List (Channel IdS (Ten ℝ))

def refill (e : Settings) (f : TenF) (cap : CapList) :=
  { e with gauge := [], scale := [], constraint := [], f := f, cap := cap }

variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ} {W D : Set (X 4)}

lemma Base.refill (b : Base p h q M J κ δ) (f : TenF) (cap : CapList) :
    Base { p with e := refill p.e f cap } h q M J κ δ :=
  { b with compatible :=
      ⟨b.compatible.conn, b.compatible.T, b.compatible.b⟩ }

open _root_.Filter Topology

/-- Intermediate stage, still finite regularity but with low-level
stabilization condition. -/
public structure Capped (p : Candidate) (h : Horizon) (q : Orbit) (M J : ℕ) (κ δ : ℝ) : Prop
    extends Base p h q M J κ δ where
  cap : p.e.Cap (start p.L) p.L h
  cycle : E5.Cycle (80 * M : ℕ) .supp 1 (start p.L) p.L p.e (p.g .outer)
  reg : Settings.RegBase { p.e with f := 0 } ⊤ (tube 1)
  damp : HasDamping p.e.base (p.g .outer) p.L
  dies : Wave.Dies ((p.e.repeated (start p.L) p.L).linF (p.g .outer)) 30 .supp (ball 1)
    (start p.L) (start p.L + p.L)

public lemma Seed.to_capped (s : Seed p h q M J κ δ W D) (sz : Size M J κ) :
    ∃ e, Capped { p with e } h q M J κ δ := by
  have b := s.base sz
  have := b.Mbig
  have o := s.pass.outside

  -- Preliminary cap: empty feedback, error-canceling stress.
  obtain ⟨f, cap, zr, sol⟩ := Settings.insert_cap (k := (80 * M : ℕ))
    (start p.L) o.periodic o.f (o.reg.lower le_top) s.geo.null
    ((s.pass.reg _).lower (by enat_omega)) (b.temporal .outer) (b.periodic _) (by
      obtain ⟨a, ha, hd⟩ := s.through
      exact ⟨_, ha, fun x hx hg => o.solved x ⟨hd x hx hg.le, hx⟩⟩)
  let z := refill p.e f []
  have zd : HasDamping z.base (p.g .outer) p.L := damping_congr rfl o.damp
  have hu {j} := (b.refill f []).ext_base_upper cap.periodic
    (zr.lower (by enat_omega)) zd (j := j)

  -- Stabilize and adjust the stress.
  obtain ⟨_, _, hc, hp⟩ := b.geo.radial
  have hh := b.geo.null.of_le (show ((M - 10 : ℕ) : ℕ∞) ≤ _ by enat_omega)
  obtain ⟨e, he, cap, reg, fr, ds⟩ := cap.stabilize rfl
    (k := (80 * M : ℕ)) (by enat_omega) b.pos
    ((b.good.side .outer).of_le (by norm_cast; omega)) (b.periodic _) hh hc
    (by enat_omega) b.horizon hp zr (hu le_rfl (by price)) (hu (by price) (by price))
  change e = refill p.e e.f e.cap at he
  rw [he] at cap reg fr ds
  have base := b.refill e.f e.cap
  have pc := base.capPiece cap reg ((s.pass.reg _).lower (by enat_omega))
  refine ⟨_, base, cap, pc.cycle (fun _ => capOnly cap) ?_,
    { o.reg with f := fun _ _ => contDiffAt_const }, damping_congr rfl zd, ds⟩
  intro x hx
  change ((refill p.e e.f e.cap).repeated (start p.L) p.L).F (p.g .outer) x = 0
  rw [Law.F, fr]
  exact sol x hx

namespace Capped
variable (c : Capped p h q M J κ δ)
include c

lemma stable : ∀ j ∈ Icc 1 (40 * M), StableAt p.e (p.g .outer) j .supp (start p.L) p.L := by
  rintro i ⟨hi, hi'⟩
  have := c.Mbig; have := c.Jbig
  have he := c.cycle.piece.e (l := (60 * M : ℕ)) (by enat_omega)
  have hu {j} := c.cap_upper c.cap c.cycle.piece c.damp (by enat_omega) (j := j)
  exact he.stable (by omega) (hu le_rfl (by price)) (hu (by price) (by price))
    c.dies (by price) (by price) (hu (by price) (by price))

lemma decay : ∀ j ∈ Icc 1 (40 * M), Decay 1 (start p.L) p.L p.e (p.g .outer) j := by
  rintro i ⟨hi, hi'⟩
  have := c.Mbig; have := c.Jbig
  exact c.cap_decay c.cap c.cycle.piece c.damp (by enat_omega) hi (by omega)

end Capped

/-!
## Perturbations with fixed period
-/

abbrev safe (p : Candidate) (h : Horizon) (f : TenF) : Prop :=
  Settings.RegBase { p.e with f := f } ⊤ (tube 1) ∧
  Settings.Cap { p.e with f := f } (start p.L) p.L h

def Clearance (p : Candidate) (h : Horizon) (f : ℋ TenF) : Prop :=
  ∃ ε > (0 : ℝ), Ev (∀ h' : Horizon, (∀ x, |h' x - h x| ≤ ε) → safe p h' f)

lemma Clearance.current {f : ℋ TenF} (a : Clearance p h f) :
    Ev (safe p h f) := by
  obtain ⟨ε, he, hb⟩ := a
  exact hb.mono fun hh => hh h (fun _ => by simpa using he.le)

/-- Mollify capped stress; keeps cap clearance even after
small changes of horizon. -/
lemma Capped.mollify (c : Capped p h q M J κ δ) :
    ∃ f : ℋ TenF,
      SettingsCv (40 * M : ℕ) (tube 1) { p.e with f := f } p.e ∧
      Clearance p h f := by
  have r := c.cycle.base.lower (l := (40 * M : ℕ)) (by enat_omega)
  have cp := c.cap
  obtain ⟨f, cv, d, hd, hf⟩ := cp.f_smooth c.geo.null c.pos c.horizon r.f
  obtain ⟨ε, he, near⟩ := cp.near c.geo.null hd
  have hs : Ev (SameChannels { p.e with f := f } p.e) :=
    Ev.all ⟨rfl, rfl, rfl, rfl⟩
  have hc : Ev (Settings.Cap { p.e with f := f } (start p.L) p.L h) := by
    evt [hf]
    obtain ⟨_, d', ch⟩ := cp.channels
    refine {cp with periodic := { cp.periodic with f := funext hf.1 }
                    supported := ?_
                    channels := ⟨_, d', {ch with}⟩ }
    exact fun x hx => lt_of_le_of_lt (hf.2.2 x hx) (neg_lt_zero.mpr hd)
  refine ⟨f, { SettingsCv.fixed r with same := hs, f := cv.jets }, _, he, ?_⟩
  evt [hf, hc, hs]
  exact fun h' hcl => ⟨{ c.reg with f := fun _ _ => hf.2.1.contDiffAt }, near h' hcl _ hs hc hf.2.2⟩

lemma Capped.ev_damping (c : Capped p h q M J κ δ) {v : ℋ TenF}
    (hv : Wave.JetsCv 2 (tube 1) v (p.g .outer))
    (hp : Ev (Periodic v p.L)) :
    Ev (HasDamping p.e.base v p.L) := by
  obtain ⟨n, pn, hn, hd⟩ := c.damp
  have he := echoes_base c.cap.periodic (c.cycle.base.lower (l := 0) zero_le)
  have gp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {u : X 4 → E} (hu : Periodic u p.L) : Periodic (grad4 u) p.L :=
    fun x => funext fun i => hu.pd i x
  suffices H : Ev (∀ x ∈ tube 1, p.e.base.Damped v n x) by
    exact H.mono fun a => ⟨_, pn, hn, a⟩
  apply ev_tube c.pos
  · evt [hp]
    intro x
    unfold Frozen.Damped Frozen.C
    rw [hp, pn, gp pn, gp hp, he.pa]
  intro x hx y hy hc
  have t := c.temporal .outer y hy
  have g := hv x hx y hy hc
  have a := CvJet.fixed (he.a y hy) hc
  have C := Frozen.C_cvJet (g.lower (by decide)) t a
  have N := hc.post (hn y hy).continuousAt
  have dN := hc.post (grad4_cAt (k := 0) (hn y hy)).continuousAt
  exact (g.val.prodMk_nhds (a.val.prodMk_nhds
    (C.val.prodMk_nhds (N.prodMk_nhds dN)))).eventually (Strict.eventually (hd y hy) t)

/-!
## Smoothing out to the cap-with-clearance (Stow.3)

The exact continuation is, a priori, of finite, though high, regularity
through and beyond a horizon which is characteristic and contracting in
one time direction. We may neither simply assert smoothness across the
horizon nor pass rough limits into full-order spacetime estimates.
Instead we smooth out the stress and produce a new, smoother continuation
exactly agreeing on the interior. We retain vacancy up through the horizon.
-/

def patch (p : Candidate) (f u v : TenF) : Candidate :=
  { p with g := Collar.sides u v, e := { p.e with f := f } }

variable {f u : TenF}

namespace Capped

variable (c : Capped p h q M J κ δ) (hf : safe p h f)
include c hf

lemma sol_old : ∀ x ∈ over, ({ p.e with f := f } : Settings).base.F (p.g .outer) x = 0 := by
  intro x hx
  have hx₀ : p.e.base.F (p.g .outer) x = 0 := by
    rw [← c.cap.F_over c.capRange (fun x hx =>
      (c.cycle.base.ell x hx.2).lower le_add_self) _ hx]
    exact c.cycle.solves _ hx.2
  have he : f x = p.e.f x :=
    (hf.2.f_over c.capRange x hx).trans (c.cap.f_over c.capRange x hx).symm
  rw [← hx₀]
  unfold Frozen.F Settings.base
  dsimp only
  rw [he]

lemma buffer_sol (hu : Up p J u) :
    ∀ x ∈ over, ({ p.e with f := f } : Settings).base.F (Collar.buffer u) x = 0 := by
  have := c.Mbig; have := c.Jbig
  have hg := c.cycle.field.lower (l := 2) (by enat_omega)
  have h₁ : COn 2 (Collar.buffer u) over :=
    Collar.buffer_reg (hu.ready.cycle.field.lower (by enat_omega))
  have h₂ : COn 2 (p.g .outer) over := fun x hx => hg x hx.2
  have e := same over_thick h₁ h₂ (Collar.buffer_eq c.good hu.agree)
  exact fun x hx => (e.f _ hx).trans (c.sol_old hf x hx)

end Capped

/-- Post smoothing, before invoking persistence or stability. -/
structure Warm (p : Candidate) (h : Horizon) (q : Orbit) (M J : ℕ) (κ δ : ℝ) : Prop
    extends Base p h q M J κ δ where
  inner : InReady p.s (p.g .inner) (p.scl .inner) p.L J
  cap : p.e.Cap (start p.L) p.L h
  reg : p.e.RegBase ⊤ (tube 1)
  cycle : E5.Cycle (30 * M - 10 : ℕ) .supp 1 (start p.L) p.L p.e (p.g .outer)
  damp : HasDamping p.e.base (p.g .outer) p.L
  collar : ∃ r < 1, ∀ x : X 4, r ≤ rad x → p.g .outer x = Collar.buffer (p.g .inner) x

lemma Capped.geo_patch (c : Capped p h q M J κ δ)
    {stress : ℋ TenF} (hu : Up p J u)
    (hc : SettingsCv (40 * M : ℕ) (tube 1) { p.e with f := stress } p.e)
    (cl : Clearance p h stress) :
    ∃ (v : ℋ TenF) (h' : ℋ Horizon),
      Wave.JetsCv (30 * M - 10 : ℕ) (tube 1) v (p.g .outer) ∧
      Ev (Warm (patch p stress u v) h' q M J κ δ) := by
  have := c.Mbig; have := c.Jbig
  -- Exterior extension with the new stress.
  have hm : 30 * M ∈ Icc 1 (40 * M) := by constructor <;> omega
  have reg := hu.ready.cycle.field.lower (l := (30 * M + 30 : ℕ)) (by enat_omega)
  obtain ⟨v, cv, hv⟩ := Collar.weave (m := 30 * M) (by omega) (g := p.g) c.good
    (cycle_lower c.cycle (by enat_omega))
    (c.stable _ hm) (c.decay _ hm) (c.decay _ (by constructor <;> omega))
    hu.agree (hc.mono (by enat_omega) Subset.rfl)
    (TubeCv.fixed reg).jets c.capRange
    (cl.current.mono fun hf =>
      ⟨hf.2, hf.1, hu.ready.cycle.periodic_g, reg, fun _ _ => c.buffer_sol hf hu⟩)

  -- Damping persists. New pair good, get a new horizon.
  have cv2 := cv.sub_low (j := 2) (by enat_omega) Subset.rfl
  have damp := c.ev_damping cv2 (hv.mono fun h => h.per)
  have good : Ev (Good (4 * M) (patch p stress u v).metric) :=
    hv.mono fun h => h.good.of_le (by norm_cast; omega)
  have per : Ev (∀ a, Periodic ((patch p stress u v).g a) p.L) :=
    hv.mono fun h => fun | .inner => hu.ready.cycle.periodic_g | .outer => h.per
  obtain ⟨h', geo, cmp⟩ :=
    c.geo.perturb c.Mbig c.kappa.1 c.good c.pos c.metric_periodic c.horizon good
      (per.mono fun hp a => Collar.per_tensor (hp a))
      (Ev.all fun hx => congrArg unpack (hu.agree.symm hx))
      cv2.tubeCv.met
  obtain ⟨ε, he, hcl⟩ := cl
  have near := c.geo.null.ev_close c.pos c.horizon
    (geo.mono fun a => ⟨_, a.1.null⟩) (geo.mono And.right) cmp.cv he

  refine ⟨v, h', cv, ?_⟩
  evt [hv, damp, good, per, geo, near, hcl]
  have b : Base (patch p stress u v) h' q M J κ δ :=
    { c.toBase with geo := geo.1
                    horizon := geo.2
                    good := good
                    periodic := per
                    compatible := ⟨c.compatible.conn, c.compatible.T, c.compatible.b⟩ }
  obtain ⟨safeReg, cap⟩ := hcl _ near
  have pc := b.capPiece cap (safeReg.lower le_top) hv.reg
  exact ⟨b, hu.ready, cap, safeReg, pc.cycle (fun _ => capOnly cap) hv.solves,
    damping_congr rfl damp, hv.collar⟩

lemma stability_cv {m k : ℕ} {L a : ℝ} {s : Settings} {g : TenF}
    (hm : 1 ≤ m) (hk : 200 ≤ k) (hmk : m + 10 ≤ k)
    (h : E5.Cycle (k + 2 : ℕ) .supp 1 a L s g)
    (d : Decay 1 a L s g m) (st : StableAt s g m .supp a L)
    {t : ℋ Settings} {v : ℋ TenF}
    (ht : Ev (E5.Cycle (k + 2 : ℕ) .supp 1 a L t v))
    (cv : SettingsCv (k + 2 : ℕ) (tube 1) t s)
    (cg : Wave.JetsCv (k + 2 : ℕ) (tube 1) v g) :
    Ev (StableAt t v m .supp a L) := by
  have hl : (k : ℕ∞) + 2 ≤ ((k + 2 : ℕ) : ℕ∞) := by enat_omega
  have bcv := h.piece.block.e_cv hl box_compact (ht.mono fun hc => hc.piece.block)
    (cv.mono le_rfl (fun _ hx => hx.2)) (cg.sub_low le_rfl (fun _ hx => hx.2))
  have qa := (h.piece.e hl).valid.quasi_at hk (by exact_mod_cast hm) (by exact_mod_cast hmk)
    d (ht.mono fun hc => (hc.piece.e hl).valid) bcv
  exact qa.eventually_isStable st

lemma Warm.hot (w : Warm p h q M J κ δ)
    (st : StableAt p.e (p.g .outer) (10 * M) .supp (start p.L) p.L) :
    Ready p h q M J κ δ := by
  have := w.Mbig; have := w.Jbig
  have hd {j : ℕ} := w.cap_decay w.cap w.cycle.piece w.damp (by enat_omega) (j := j)
  obtain ⟨r, hr, he⟩ := w.collar
  obtain ⟨r', hr'₁, hr'₂⟩ := exists_between (max_lt hr (by norm_num : (0.5 : ℝ) < 1))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hr'₁
  have col : COn (2 * J + 10 : ℕ) (p.g .outer) {x | rad x ∈ Icc r' 1} := by
    intro x hx
    have hxu : x ∈ over := ⟨h₂.le.trans hx.1, hx.2⟩
    have reg := w.inner.cycle.field.lower (l := (2 * J + 10 : ℕ)) (by enat_omega)
    exact (Collar.buffer_reg reg x hxu).congr_of_eventuallyEq
      (eventually_of_mem (continuous_rad.continuousAt (le_mem_nhds (h₁.trans_le hx.1)))
        (fun y hy => he y hy))
  have hg := persists (cycle_lower w.cycle (by enat_omega)) (2 * J + 10) (by omega)
    (w.reg.lower le_top) (fun _ hi hi' => hd (by omega) hi')
    ⟨by price only [h₂], hr'₂⟩ col
  rw [Nat.add_sub_cancel] at hg
  exact ⟨w.toBase, w.inner, w.cap, w.reg,
    {w.cycle with field := hg, base := w.reg.lower le_top}, st, fun _ hi hi' => hd hi (by omega)⟩

public theorem Capped.ready (c : Capped p h q M J κ δ) (hu : Up p J u) :
    ∃ p' : Candidate, ∃ h',
      p'.L = p.L ∧ p'.c = p.c ∧ p'.scl = p.scl ∧
      EqOn (p'.metric .inner) (p.metric .inner) (tube 1) ∧
      Ready p' h' q M J κ δ := by
  have := c.Mbig
  obtain ⟨f, hc, cl⟩ := c.mollify
  obtain ⟨v, h', cv, w⟩ := c.geo_patch hu hc cl
  have hm : 10 * M ∈ Icc 1 (40 * M) := by constructor <;> omega
  have st := stability_cv (k := 15 * M) hm.1 (by omega) (by omega)
    (cycle_lower c.cycle (by enat_omega)) (c.decay _ hm) (c.stable _ hm)
    (w.mono fun w => cycle_lower w.cycle (by enat_omega))
    (hc.mono (by enat_omega) Subset.rfl)
    (cv.sub_low (by enat_omega) Subset.rfl)
  have sol : Ev (Ready (patch p f u v) h' q M J κ δ) :=
    (w.and st).mono fun hs => hs.1.hot hs.2
  have ⟨_, hs⟩ := sol.exists
  exact ⟨patch p f u v, _, rfl, rfl, rfl, fun _ hx => congrArg unpack (hu.agree.symm hx), hs⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow
