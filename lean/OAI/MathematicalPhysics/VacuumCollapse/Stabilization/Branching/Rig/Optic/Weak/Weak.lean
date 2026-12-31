module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticStrong
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Weak

open scoped Names

open_stabilization_methods

/-!
# Weak placement I: outer and motion comparisons (Mt2.1, Mt3).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar Branching.Billing SmoothBranching.Billing SmoothBranching.Rig.Zoom Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Cyl SmoothBranching.EAlg Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
# Weak — Weak lens estimates: local packets for device use
-/

section

structure Seed where
  d : Kit
  shell : Fabric
  w : Fabric
  G : Fabric
  F : Fabric
  k : ℕ → Fabric
  H : Phases
  p : Fabric

namespace Seed

variable (s : Seed)

abbrev model := met s.d.g
abbrev mock := met s.d.f
abbrev actual := met (s.G + s.p)
abbrev fake := met (s.F + s.p)
abbrev π := met s.p

def K := met s.G - s.model
abbrev day (r L : ℝ) := carton s.d r 0 L s.model s.actual
abbrev night (r L : ℝ) := carton s.d r 1 L s.mock s.fake

end Seed

variable [Zoom] [Depth] [Early] [Slow] [Deep]

-- Fixed throughout.

set_option linter.unusedSectionVars false

structure Garden (s : Hy Seed) : Prop extends WeakSetup s.d s.shell s.w s.G s.F s.k s.H where
  perturb : Perturb s.d s.p

/-- Bridge radius (inner/outer split). -/
def radius : Hy ℝ := r ^ (0.30:ℝ)

variable {s : Hy Seed} {x : Hy (V 4)}

namespace Garden

variable (h : Garden s)
include h

lemma station : Station s.d.cap s.model := h.g.station _
lemma mock : Station s.d.cap s.mock := h.f.station _

lemma shellJet (hx : Solid x) :
    BJet poly (r^(1.495:ℝ)/s.d.rel r x) r (met s.shell) x :=
  ((h.shell.size x hx.nz).boost (mac_subp.trans subp_poly) hx (by tune [])).map mat

lemma wJet (hx : Solid x) :
    BJet poly (r^(1.46:ℝ)) r (met s.w) x :=
  (h.remainder.cost hx (mac_subp.trans subp_poly)).map mat

lemma tiny (hx : Solid x) : BJet mac (r^4) r s.π x :=
  (h.perturb.solid hx).probe_at (by tune [])

lemma waves (hx : Solid x) : Ev (s.K =ᶠ[𝓝 x] met s.shell + met s.w) := by
  refine hx.germ ?_
  filter_upwards [h.actual] with _ m x hx
  simp only [Seed.K,Seed.model,met,Pi.sub_apply,m hx,Pi.add_apply,map_add]
  abel

lemma waveJet (hx : Solid x) :
    BJet poly (r^(1.46:ℝ)/s.d.rel r x) r s.K x := by
  apply BJet.congr_f _ (h.waves hx)
  exact ((h.shellJet hx).mono (by tune [])).add ((h.wJet hx).mono (by tune [rel_tick s.d x]))

lemma dayJet (hx : Solid x) :
    BJet poly (r^(1.46:ℝ)/s.d.rel r x) r (s.actual-s.model) x := by
  have e : Ev (s.actual-s.model =ᶠ[𝓝 x] s.π+s.K) :=
    .of_forall (.of_forall fun _ => by
      simp only [Seed.actual,Seed.K,Seed.π,met,Pi.sub_apply,Pi.add_apply,map_add]
      abel)
  apply BJet.congr_f _ e
  exact ((h.tiny hx).slack (by tune [rel_tick s.d x])).add (h.waveJet hx)

lemma maskJet (hx : Solid x) : AllJetAt mac 1 s.d.mask x :=
  (h.mask x hx.nz).back le_rfl hx

lemma masked (hx : Solid x) :
    Ev (s.fake-s.mock =ᶠ[𝓝 x] s.π + s.d.mask • s.K) := by
  apply hx.germ
  filter_upwards [h.fake] with _ m x hx
  simp only [Seed.fake,Seed.mock,Seed.π,Seed.K,Seed.model,met,Pi.add_apply,Pi.smul_apply',
    Pi.sub_apply,m hx,map_add,map_smul,map_sub]
  abel

lemma kindle (hx : Solid x) :
    Ev (s.d.mask =ᶠ[𝓝 x] 0) ∨ (Ev (s.mock =ᶠ[𝓝 x] s.model) ∧ 1 ≲[mac] s.d.rel r x) := by
  by_cases n : Ev (s.d.mask =ᶠ[𝓝 x] 0)
  · exact .inl n
  have k : Ev (∃ y, ‖y-x‖ < r ∧ s.d.mask y ≠ 0) := by
    filter_upwards [ev_not.mpr n,r_pos] with _ m p
    by_contra! i
    exact m (Metric.eventually_nhds_iff.mpr ⟨r,p,fun z h => i _ (by rwa [← dist_eq_norm])⟩)
  obtain ⟨y,iy⟩ := ev_exists.mp k
  have sy := hx.perturb (y := y) (by tune [iy])
  obtain ⟨B,b,hB⟩ := h.valid
  have m : Ev (s.d.Agree B y ∧ ∀ j, s.d.big j → ¬Around B⁻¹ (s.d.vertex j).x y) :=
    filter_all _ => (¡hB).2 y ¡(sy.nz) (¡iy).2
  right
  constructor
  · have a : Ev (‖x-y‖ < B⁻¹ * rad y) := by
      have e : Ev (‖x-y‖ = ‖y-x‖) := .of_forall (norm_sub_rev ..)
      tune [e,iy,sy.radius,sy.rpos,b,hB.left]
    filter_upwards [m,a] with _ i j
    exact ((continuousAt_id.sub continuousAt_const).norm.eventually
      (gt_mem_nhds j)).mono fun z p => congrArg mat (i.1 z p.le)
  · apply rel_lower le_rfl hx (by ugrow [])
    intro j bj
    have e : Ev (B⁻¹ * rad (s.d.vertex j).x < ‖y - (s.d.vertex j).x‖) :=
      filter_all _ => lt_of_not_ge ((¡m).2 j ¡bj)
    have a : 1 ≲[mac] ‖y - (s.d.vertex j).x‖ := by
      vgrow! [sy.size,rad_norm ((s.d.vertex j).x),b,hB.left,e,
        show Ev (0 ≤ rad (s.d.vertex j).x) from .of_forall (rad_nonneg _)]
    have g : Ev (‖y - (s.d.vertex j).x‖ ≤ ‖y-x‖ + ‖x-(s.d.vertex j).x‖) :=
      .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
    tune [a,g,iy]

lemma blackout (hx : Solid x) (z : Ev (s.d.mask =ᶠ[𝓝 x] 0)) :
    Ev (s.fake-s.mock =ᶠ[𝓝 x] s.π) :=
  filter_all _ => (¡(h.masked hx)).trans ((¡z).mono fun y e => by simp [e])

lemma nightJet (hx : Solid x) :
    BJet poly (r^(1.46:ℝ)) r (s.fake-s.mock) x := by
  have k : BJet poly (r^(1.46:ℝ)) r s.π x := (h.tiny hx).slack (by tune [])
  rcases h.kindle hx with z | ⟨_,a⟩
  · exact k.congr_f (h.blackout hx z)
  apply BJet.congr_f _ (h.masked hx)
  exact k.add (((((h.maskJet hx).mono_budget (mac_subp.trans subp_poly)).probe_at
    (by tune [])).smul (h.waveJet hx)).mono (by tune [a]))

lemma batch : Arena s.d.cap (met s.G) :=
  h.station.arena.perturb (.of_forall (met_symm _)) fun x hx =>
    ⟨show ‖s.K x‖ ≺[mac] 1 by tune [(h.waveJet hx.solid).value,rel_tick s.d x],
      (h.waveJet hx.solid).regular (by tune [])⟩

lemma day : Arena s.d.cap s.actual :=
  h.station.arena.perturb (.of_forall (met_symm _)) fun x hx =>
    ⟨show ‖(s.actual-s.model) x‖ ≺[mac] 1 by tune [(h.dayJet hx.solid).value,rel_tick s.d x],
      (h.dayJet hx.solid).regular (by tune [])⟩

lemma night : Arena s.d.cap s.fake :=
  h.mock.arena.perturb (.of_forall (met_symm _)) fun x hx =>
    ⟨show ‖(s.fake-s.mock) x‖ ≺[mac] 1 by tune [(h.nightJet hx.solid).value],
      (h.nightJet hx.solid).regular (by tune [])⟩

end Garden

/-! ### Packets -/

def fee : Hy ℝ := r^(0.458:ℝ)
def wave : Hy ℝ := r^(0.459:ℝ)
def tint : Hy ℝ := r^(0.558:ℝ)

structure Prices (D ε τ : Hy ℝ) : Prop where
  amplitude : Amplitude fine ε fee τ
  payment : Source.Payment r D wave 1 ε fee τ

variable {D ε τ : Hy ℝ}

lemma dayPrice (k : Sizing D ε) (p : radius ≲[poly] D) : Prices D ε tint := by
  unfold radius at p
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩⟩ <;>
    try unfold Source.amp
  all_goals try unfold fee
  all_goals try unfold wave
  all_goals try unfold tint
  all_goals tune [k.tick,p]

lemma nightPrice (k : Sizing D ε) :
    Prices D ε (Real.sqrt ε) ∧ 1 * wave ≲[mac] fee * Real.sqrt ε ^ 2 / ε := by
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩⟩,?_⟩ <;>
    try unfold Source.amp
  all_goals try unfold fee
  all_goals try unfold wave
  all_goals tune [k.tick]

def waveOf (s : Seed) (C : Carton) := met s.G-C.bg

namespace Garden

variable (h : Garden s) {C : Hy Carton}
include h

lemma common (hx : Stage s.d.cap x) (k : Sizing D ε) (bg : Station s.d.cap C.bg)
    (g : Arena s.d.cap C.g) :
    Source.Common r D C s.π x :=
  ⟨r_pos,k.pos,k.lo,k.hi,bg.arena hx,(bg.jet hx).probe_at (by tune []),
    g hx,h.tiny hx.solid⟩

lemma active (hx : Stage s.d.cap x)
    (d : D ≲[mac] s.d.rel r x) (pos : Ev (0 < D))
    (g : Ev (C.bg =ᶠ[𝓝 x] s.model)) {χ : Hy (V 4 → ℝ)}
    (j : BJet mac 1 D χ x) (k : Ev (C.diff =ᶠ[𝓝 x] s.π + χ • s.K)) :
    Source.Active r D wave 1 C s.π (waveOf s C) χ x := by
  have e : Ev (waveOf s C =ᶠ[𝓝 x] s.K) := g.mono (fun i => EventuallyEq.rfl.sub i)
  refine ⟨j,?_,?_,?_,?_⟩
  · exact ((h.waveJet hx.solid).congr_f e).slack (by unfold Source.amp wave; tune [d,pos])
  · exact filter_all _ => (¡k).trans ((¡e).symm.mono fun y i => by simp [i])
  · simp only [waveOf,add_sub_cancel]
    exact RicFlat.vac h.placed.vacuum hx (h.batch hx)
  · have l : Ev (Coord.ricci C.bg =ᶠ[𝓝 x] 0) := by
      filter_upwards [g,RicFlat.germ h.vacuum hx] with _ i k
      filter_upwards [k,eventually_eventually_nhds.mpr i] with y p q
      exact (Coord.ricci_congr q).trans p
    apply BJet.congr_f _ l
    exact AllJetAt.const (c := 0) (by simp; tune [])

end Garden

abbrev Sun (s : Hy Seed) : Hy Carton := s.day r dial
abbrev Moon (s : Hy Seed) : Hy Carton := s.night r dial

lemma sun (s : Hy Seed) : Tuned s.d 0 (Sun s) :=
  tuned _ (.of_forall ⟨le_rfl,zero_le_one⟩) _ _

lemma moon (s : Hy Seed) : Tuned s.d 1 (Moon s) :=
  tuned _ (.of_forall ⟨zero_le_one,le_rfl⟩) _ _

namespace Garden

variable (h : Garden s)
include h

lemma sunrise (hx : Stage s.d.cap x) (p : radius ≲[poly] s.d.rel r x) :
    CartonReady fine fee tint (Sun s) x := by
  have a := (sun s).boxed hx
  have k := (sun s).size hx.solid
  have c := dayPrice k (by tune [p,(sun s).zero_dist hx.solid])
  refine a.ready c.amplitude h.station h.day ?_
  intro y hy
  have sy := a.stage hy
  refine (h.common (C := Sun s) sy k h.station h.day).packet
    (χ := fun _ => 1) (K := waveOf s (Sun s)) mac_fine c.payment
    (.inr (.of_forall ⟨1,rfl⟩)) (.inr ?_)
  refine h.active sy ((a.jets hy).size.2.trans ((sun s).zero_dist sy.solid).1)
    k.pos (.of_forall .rfl) (AllJetAt.const (c := (1:Hy ℝ)) (by change ‖(1:ℝ)‖ ≲[mac] 1; simp; ugrow [])) ?_
  change Ev (s.actual-s.model =ᶠ[𝓝 y] _)
  simp only [Seed.actual,Seed.K,Seed.π,met_plus]
  exact .of_forall (.of_forall (fun _ => by simp; abel))

lemma moonrise (hx : Stage s.d.cap x) :
    CartonReady fine fee (Real.sqrt ((Moon s).e x)) (Moon s) x := by
  have a := (moon s).boxed hx
  have k := (moon s).size hx.solid
  obtain ⟨c,e⟩ := nightPrice k
  refine a.ready c.amplitude h.mock h.night ?_
  intro y hy
  have sy := a.stage hy
  refine (h.common (C := Moon s) sy k h.mock h.night).packet
    (χ := s.d.mask) (K := waveOf s (Moon s)) mac_fine c.payment (.inl e) ?_
  rcases h.kindle sy.solid with z | ⟨g,d⟩
  · exact .inl (h.blackout sy.solid z)
  · exact .inr (h.active sy (k.hi.trans d) k.pos g ((h.maskJet sy.solid).probe_at k.hi)
      (h.masked sy.solid))

/-! ### Metric comparisons globally -/

lemma actual_echo : Ev (Echo s.d.period s.actual) := by
  filter_upwards [h.placed.echo,h.perturb.echo] with _ i j x
  simp only [Seed.actual,met,Pi.add_apply,i _,j _]

lemma fake_echo : Ev (Echo s.d.period s.fake) := by
  have k : Ev (Echo s.d.period s.F) := by
    filter_upwards [h.fake,h.f.echo,h.echo,h.placed.echo,h.g.echo] with _ m f c p g
    have h : Echo s.d.period (s.d.f+s.d.mask • (s.G-s.d.g)) := by
      intro x
      simp only [Pi.add_apply,Pi.smul_apply',Pi.sub_apply,f _,c _,p _,g _]
    exact h.congr fun _ hx => (m hx).symm
  filter_upwards [k,h.perturb.echo] with _ i j x
  simp only [Seed.fake,met,Pi.add_apply,i _,j _]

lemma metric (hx : Ev (x ∈ X)) : Ev (dist (s.actual x) (s.model x) ≤ b) := by
  obtain ⟨j,hj⟩ := h.representative hx
  have k : Ev (‖(s.actual-s.model) (dy (j*s.d.period) x)‖ ≤ b) := by
    tune [(h.dayJet hj).value,rel_tick s.d (dy (j*s.d.period) x)]
  have e : Ev (Echo s.d.period s.model) := h.g.echo.mono (·.post mat)
  filter_upwards [h.actual_echo,e,k] with _ f g i
  rwa [Pi.sub_apply,f.int_mul,g.int_mul,← dist_eq_norm] at i

lemma fake_metric_local (hx : Solid x) :
    Ev (dist (s.fake x) (s.mock x) ≤ b ∧
      rad x * dist (fderiv ℝ s.fake x) (fderiv ℝ s.mock x) ≤ b) := by
  have p : Ev (‖(s.fake-s.mock) x‖ ≤ b ∧ rad x * ‖fderiv ℝ (s.fake-s.mock) x‖ ≤ b) := by
    tune [(h.nightJet hx).value, ((h.nightJet hx).fder (by tune [])).value,hx.radius]
  have j : AllJetAt mac 1 s.mock x :=
    ((h.f.jet x hx.nz).back le_rfl hx).map mat
  filter_upwards [p,(h.nightJet hx).regular (by tune []) 1,(j 1).cd] with _ p i j
  have k : ContDiffAt ℝ 1 s.fake x := by simpa using i.add j
  rw [dist_eq_norm,dist_eq_norm,← fderiv_sub (k.differentiableAt (by simp))
    (j.differentiableAt (by simp))]
  exact p

omit h in
lemma echo_D {p : ℕ} {g : Met} (h : Echo p g) (j : ℤ) (x : V 4) :
    fderiv ℝ g x = (2^(j*p):ℝ) • fderiv ℝ g (dy (j*p) x) := by
  have e : (fun y => g ((2^(j*p):ℝ) • y)) = g := funext (h.int_mul j)
  nth_rw 1 [← e]
  exact fderiv_comp_smul _

lemma fake_metric (hx : Ev (x ∈ X)) :
    Ev (dist (s.fake x) (s.mock x) ≤ b ∧
      rad x * dist (fderiv ℝ s.fake x) (fderiv ℝ s.mock x) ≤ b) := by
  obtain ⟨j,hj⟩ := h.representative hx
  have e : Ev (Echo s.d.period s.mock) := h.f.echo.mono (·.post mat)
  filter_upwards [h.fake_echo,e,h.fake_metric_local hj] with _ f g i
  rw [f.int_mul,g.int_mul,rad_dy] at i
  rw [echo_D f j,echo_D g j,dist_smul₀,Real.norm_of_nonneg (by positivity),
    ← mul_assoc,mul_comm (rad x)]
  exact i

end Garden

end

/-!
# Drizzle — Weak lens estimates: crude motion
-/

section

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {β : Budget} {A R : Hy ℝ} {x : Hy E}

@[elab_without_expected_type]
lemma boost_pull (L : E →L[ℝ] F) {f : Hy (F → G)}
    (h : BJet β A R f (L x)) :
    BJet β A R (f ∘ L) x := by
  have k : AllOsc β 1 L 0 := ((AllJetAt.id (by simp; ugrow [])).map L).osc
  have i : AllJetAt β A (probe R f (L x)) (L 0) := by simpa
  exact (i.after k).congr (.of_forall (.of_forall fun y => by simp [probe]))

open scoped ContDiff in
@[elab_without_expected_type]
lemma boost_diff [CompleteSpace G] {s : Set F} {f g : Hy (E → F)} (P : F → G)
    (h : Ultra.Halo 2 s (g x)) (hb : mac ≤ β)
    (hp : ∀ a ∈ s, ContDiffAt ℝ ∞ P a)
    (hg : BJet β 1 R g x) (hd : BJet β A R (fun y => f y - g y) x)
    (ha : A ≺[β] 1) :
    BJet β A R (fun y => P (f y)-P (g y)) x := by
  have h' : Ultra.Halo 2 s (probe R g x 0) := by simpa only [probe_zero]
  exact h'.diff_jet (f := probe R f x) hb P hp hg hd ha

lemma boost_pair {f g : Hy (E → F)} {p : Hy (E → G)}
    (h : BJet β A R (fun y => f y-g y) x) :
    BJet β A R (fun y => (f y,p y)-(g y,p y)) x :=
  h.sub_pair .sub_self

end

variable [Zoom] [Depth] [Early] [Slow] [Deep]

-- Fixed throughout.

set_option linter.unusedSectionVars false

variable {s : Hy Seed} {g G : Hy Met} {cap a t u : Hy ℝ} {z : Hy Phase}

lemma mb : mac ≤ poly := mac_subp.trans subp_poly
lemma nz : Ev (r ≠ 0) := r_pos.mono (·.ne')

lemma field_error (h : Mark cap t z) (hg : Station cap g) (hG : Arena cap G)
    {A : Hy ℝ} (j : BJet poly A r (G-g) (tx t z.1))
    (ha : A ≺[poly] 1) :
    ‖field G (t,z)-field g (t,z)‖ ≲[poly] r⁻¹*A := by
  have halo := (hg.arena h.stage).sound.halo.prod h.solid.halo
  have m := (h.selfJet.mono_budget mb).probe_at (s := r) (by tune [])
  have k : BJet poly A r (symbol G-symbol g) (t,z) :=
    boost_diff (f := fun w : State => (G (scene w),w.2.2))
      (g := fun w : State => (g (scene w),w.2.2))
      (fun p => ham p.1 p.2) halo mb (fun _ h => cd_ham h.1 h.2)
      ((boost_pull scene (x := (t,z)) (((hg.jet h.stage).mono_budget mb).probe_at (by tune []))).prodMk m.snd.snd)
      (boost_pair (boost_pull scene (x := (t,z)) j)) ha
  have e : Ev (field G (t,z)-field g (t,z) =
      canonical (fderiv ℝ (symbol G-symbol g) (t,z))) := by
    filter_upwards [h.domain hg.arena,h.domain hG,(hg.symbolJet h 1).cd,k.regular nz 1]
      with _ i l d f
    have c : ContDiffAt ℝ 1 (symbol G) (t,z) := by simpa using f.add d
    rw [(field_symbol l).eq_of_nhds,(field_symbol i).eq_of_nhds,
      fderiv_sub (c.differentiableAt (by simp)) (d.differentiableAt (by simp)),map_sub]
  vgrow [e,(k.fder nz).value]

/-- A fee proportional to inverse relative distance. -/
lemma Garden.pay (h : Garden s) {Z : Hy (ℝ → V 4)} (v : Voyage a t Z)
    {A : Hy ℝ} (ha : Ev (0 ≤ A)) {f : Hy (ℝ → ℝ)}
    (p : ∀ u : Hy ℝ, Stop a t u → f u ≲[poly] A/s.d.rel r (Z u)) :
    Settles poly A a t f :=
  fun w => ((((h.toWeakBase.inv_rel v).mono_budget subp_poly).mul ha).of_bound w p).mono
    (by tune [])

/-- Crude accuracy throughout the raw journey. -/
def mist : Hy ℝ := r^(0.46:ℝ)

structure Rain (s : Hy Seed) (g₀ G : Hy Met) : Prop extends Garden s where
  bg : Station s.d.cap g₀
  raw : Arena s.d.cap G
  diff {x : Hy (V 4)} : Solid x →
    BJet poly (r^(1.46:ℝ)/s.d.rel r x) r (G-g₀) x

lemma Garden.rain (h : Garden s) : Rain s s.model s.actual :=
  ⟨h,h.station,h.day,h.dayJet⟩

lemma Garden.drizzle (h : Garden s) : Rain s s.mock s.fake :=
  ⟨h,h.mock,h.night, fun {x} hx => (h.nightJet hx).mono (by tune [rel_tick s.d x])⟩

lemma Garden.mock_field (h : Garden s) (p : Mark s.d.cap t z) :
    ‖field s.fake (t,z) - field s.mock (t,z)‖ ≲[poly] mist :=
  (field_error p h.mock h.night (h.nightJet p.stage.solid) (by tune [])).trans
    (by unfold mist; tune [])

namespace Rain

variable (h : Rain s g G) {e : Hy Phase}
include h

lemma estimate (m : Trip s.d.cap g a e t) (k : Trip s.d.cap G a e t)
    (p : ∀ u : Hy ℝ, Stop a t u → ‖ray G a e u - ray g a e u‖ ≺[mac] 1)
    (hu : Stop a t u) :
    ‖ray G a e u - ray g a e u‖ ≲[poly] mist := by
  refine Route.unweighted (z := ray G a e) (z₀ := ray g a e) mb m.length
    (k.routes h.raw false).route (m.routes h.bg.arena false).route
    (fun u i => h.bg.bridge (m.mark i) (p u i) false) ?_ ?_ hu
  · simp; ugrow []
  refine h.pay (k.voyage h.raw) (by unfold mist; tune []) ?_
  intro u i
  have n := k.mark i
  refine price_one.mpr ((field_error n h.bg h.raw (h.diff n.stage.solid)
    (by tune [rel_tick s.d (tx u (ray G a e u).1)])).trans ?_)
  unfold mist event
  tune []

lemma journey (m : Trip s.d.cap g a e t) :
    Trip s.d.cap G a e t ∧ ∀ u : Hy ℝ, Stop a t u →
      ‖ray G a e u - ray g a e u‖ ≲[poly] mist := by
  have w : Gauge radius radius := ⟨by unfold radius; tune [],by unfold radius; tune []⟩
  obtain ⟨k,_,p⟩ := tandem h.raw h.bg (.inr m.toTrail) m.initial.solid w
    (fits_of_loose (w.both (p := e) (by simp; unfold radius; tune [])))
    fun _ _ k i p => w.both (by
      have d := h.estimate i k (fun _ j => w.near (p j)) stop_right
      unfold mist at d
      unfold radius
      tune [d])
  exact ⟨k,fun _ i => h.estimate m k (fun _ j => w.near (p j)) i⟩

end Rain

end

/-!
# Flower — Weak lens estimates: comparing inputs through plots
-/

section
open SmoothBranching.Rig.Optic.Extensions

variable [Zoom] [Depth] [Early] [Slow] [Deep]

-- Fixed throughout.

set_option linter.unusedSectionVars false

/-- Gain used in transmission estimates. -/
def drop : Hy ℝ := r^(0.01:ℝ)

def dust : Hy ℝ := r*drop

lemma prices_tick :
    Ev (mist = r^(0.46:ℝ) ∧ drop = r^(0.01:ℝ) ∧ dust = r*drop ∧ radius = r^(0.30:ℝ)) :=
  .of_forall ⟨rfl,rfl,rfl,rfl⟩

scoped macro &"sprout" "[" hs:term,* "]" : tactic =>
  `(tactic| tune [prices_tick,$hs,*])

abbrev Pattern := Phase → Phase
abbrev TrailMap := ℝ → Pattern

variable {p q z : Hy Pattern}

/-- Slow oscillation at plot center. -/
abbrev Petal (p : Hy Pattern) := AllOsc poly r p 0

/-- High-accuracy oscillation comparison. -/
abbrev Similar (p q : Hy Pattern) :=
  AllOsc poly dust (p-q) 0

/-- High-accuracy comparison including values. -/
abbrev Matches (p q : Hy Pattern) :=
  AllJetAt poly dust (p-q) 0

lemma Similar.symm (h : Similar p q) : Similar q p :=
  h.neg.congr (.of_forall (.of_forall fun _ => (neg_sub ..).symm))

lemma Similar.trans (h : Similar p q) (k : Similar q z) : Similar p z :=
  (h.add k).congr (.of_forall (.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma Similar.petal (h : Similar p q) (k : Petal q) : Petal p :=
  ((h.mono (by sprout [])).add k).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma Matches.sim (h : Matches p q) : Similar p q := h.osc

lemma Matches.distance (h : Matches p q) : ‖p 0 - q 0‖ ≲[poly] dust := h.val

lemma Matches.petal (h : Matches p q) (k : Petal q) : Petal p := h.sim.petal k

lemma Matches.symm (h : Matches p q) : Matches q p := h.sim.symm.jet h.distance.vsymm

lemma Matches.trans (h : Matches p q) (k : Matches q z) : Matches p z :=
  (h.sim.trans k.sim).jet (h.distance.vtrans k.distance)

lemma match_of_germ (e : Ev (p =ᶠ[𝓝 0] q)) : Matches p q :=
  AllJetAt.zero.congr (e.mono (fun h => h.mono fun _ i => sub_eq_zero.mpr i))

lemma match_of_eq (e : Ev (p = q)) : Matches p q :=
  match_of_germ (e.mono (fun i => .of_forall (congrFun i)))

abbrev core (Z : TrailMap) := fun t => tx t (Z t 0).1

/-- Journey from plotted input. -/
def unfoldPlot (g : Met) (a : ℝ) (p : Pattern) : TrailMap :=
  fun t y => ray g a (p y) t

lemma unfold_self (g : Hy Met) (a : Hy ℝ) (p : Hy Pattern) :
    Matches (unfoldPlot g a p a) p :=
  match_of_eq (.of_forall (funext fun _ => ray_self ..))

variable {a t u v cap : Hy ℝ} {g G : Hy Met} {D : Hy Drift} {Y Z : Hy TrailMap}

/-- Raw plot of flights. -/
structure Flower (cap : Hy ℝ) (g : Hy Met) (a t : Hy ℝ) (Z : Hy TrailMap) : Prop where
  arena : Arena cap g
  routes : Routes a t (drift false g) Z 0
  mark {u : Hy ℝ} : Stop a t u → Mark cap u (Z u 0)
  voyage : Voyage a t (core Z)

structure Bud (cap : Hy ℝ) (g : Hy Met) (a t : Hy ℝ) (Y : Hy TrailMap) : Prop
    extends Flower cap g a t Y where
  station : Station cap g
  petal {u : Hy ℝ} : Stop a t u → Petal (Y u)

lemma Flower.part (h : Flower cap g a t Z) (hu : Stop a t u) (hv : Stop a t v) :
    Flower cap g u v Z where
  arena := h.arena
  routes := ⟨fun i => h.routes.field (stop_part hu hv i),
    fun i => h.routes.cd (stop_part hu hv i),
    fun i => h.routes.diff (stop_part hu hv i)⟩
  mark i := h.mark (stop_part hu hv i)
  voyage := h.voyage.part hu hv

lemma Bud.part (h : Bud cap g a t Z) (hu : Stop a t u) (hv : Stop a t v) :
    Bud cap g u v Z :=
  ⟨h.toFlower.part hu hv,h.station,fun i => h.petal (stop_part hu hv i)⟩

lemma flower (h : Arena cap g) (k : Trip cap g a (p 0) t) (i : Petal p) :
    Flower cap g a t (unfoldPlot g a p) :=
  ⟨h,(k.routes h false).plot (fun j => (i j).cd) (.of_forall rfl),k.mark,k.voyage h⟩

lemma bud (h : Station cap g) (k : Trip cap g a (p 0) t) (i : Petal p) :
    Bud cap g a t (unfoldPlot g a p) :=
  ⟨flower h.arena k i,h,fun j =>
    (i.chain (((h.runJet (k.sub j) false).mono_budget mb).osc) (by tune [])).mono (by tune [])⟩

structure Compare (cap : Hy ℝ) (g : Hy Met) (D : Hy Drift)
    (a t : Hy ℝ) (Y Z : Hy TrailMap) : Prop where
  bud : Bud cap g a t Y
  routes : Routes a t D Z 0
  close {u : Hy ℝ} : Stop a t u → ‖Z u 0 - Y u 0‖ ≲[poly] drop

abbrev cost (g : Met) (D : Drift) (Z : TrailMap) :=
  fun u => price 1 (D u (Z u 0) - drift false g u (Z u 0))

abbrev tax (g : Met) (D : Drift) (Z : TrailMap) (R : ℝ) (j : ℕ) :=
  tariff j R (fun _ => 1) (D-drift false g) (fun u => Z u 0)

namespace Compare

variable (h : Compare cap g D a t Y Z)
include h

lemma link (hu : Stop a t u) : Bridge (drift false g) u (Z u 0) (Y u 0) :=
  h.bud.station.bridge (h.bud.mark hu) (by sprout [h.close hu]) false

lemma hike {A : Hy ℝ} (m : Settles poly A a t (cost g D Z)) (i : ‖Z a 0 - Y a 0‖ ≲[poly] A)
    (hu : Stop a t u) :
    ‖Z u 0 - Y u 0‖ ≲[poly] A :=
  Route.unweighted mb h.bud.voyage.length h.routes.route h.bud.routes.route
    (fun _ => h.link) i m hu

lemma walk (m : ∀ j, Settles poly dust a t (tax g D Z r j))
    (i : Similar (Z a) (Y a)) (hu : Stop a t u) :
    Similar (Z u) (Y u) :=
  fun j => Routes.unweighted mb h.bud.voyage.length (R := r) (c := drop)
    (by sprout []) (by tune []) (by sprout [])
    h.routes h.bud.routes (fun _ => h.link) (fun _ => h.close)
    (h.bud.petal stop_left j) (i j) (m j) hu

lemma carry (m : Settles poly dust a t (cost g D Z))
    (n : ∀ j, Settles poly dust a t (tax g D Z r j))
    (i : Matches (Z a) (Y a)) (hu : Stop a t u) :
    Matches (Z u) (Y u) :=
  (h.walk n i.sim hu).jet (h.hike m i.distance hu)

end Compare

/-! ### State changes -/

def don (T : Drift) (Z : TrailMap) : TrailMap := fun u y => T u (Z u y)

/-- Local coordinate transport to a new drift field. -/
structure PetalMap (g : Hy Met) (D T : Hy Drift) (u : Hy ℝ) (m : Hy Phase) : Prop where
  map (j : ℕ) : Ev (ContDiffAt ℝ j (Function.uncurry T) (u,m))
  field (j : ℕ) : Ev (ContDiffAt ℝ j (Function.uncurry D) (u,T u m))
  carries : Ev (∀ᶠ p : State in 𝓝 (u,m),
    D p.1 (T p.1 p.2) = fderiv ℝ (Function.uncurry T) p (1,Bichar.field g p))

lemma Flower.don {T : Hy Drift} (h : Flower cap g a t Z)
    (d : ∀ u : Hy ℝ, Stop a t u → PetalMap g D T u (Z u 0)) :
    Routes a t D (don T Z) 0 where
  field i := (d _ i).field
  cd i j := filter_all _ => (contDiffAt_fst.prodMk ¡(h.routes.cd i j)).opticThen ¡((d _ i).map j)
  diff {u} i := by
    filter_upwards [h.routes.diff i,h.routes.cd i 1,(d _ i).carries,(d _ i).map 1]
      with _ e j k m
    filter_upwards [e,(contDiffAt_fst.prodMk j).continuousAt.eventually
      (k.and (around_diff (k := 0) m))] with p e ⟨k,m⟩
    dsimp only [Function.uncurry] at k
    dsimp only [Weak.don]
    rw [k]
    exact m.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk e)

/-- Change of variables at seam costs a dust-jet in either direction. -/
structure Rejoin (p q : Hy Pattern) : Prop where
  forth : Petal p → Matches q p
  back : Petal q → Matches p q

namespace Rejoin

lemma symm (h : Rejoin p q) : Rejoin q p := ⟨h.back,h.forth⟩

lemma sim (h : Rejoin p q) (k : Petal z) (i : Similar p z) : Similar q z :=
  (h.forth (i.petal k)).sim.trans i

lemma link (h : Rejoin p q) (k : Petal z) (i : Matches p z) : Matches q z :=
  (h.forth (i.petal k)).trans i

lemma of_inverse {f : Hy Pattern} (c : Ev (ContinuousAt q 0))
    (e : Ev (f ∘ q =ᶠ[𝓝 0] p))
    (d : BJet poly dust r (fun y => f y-y) (q 0)) :
    Rejoin p q := by
  have one (h : Petal q) : Matches p q :=
    (BJet.plot nz h d).congr (e.mono fun i => i.symm.sub .rfl)
  refine ⟨fun h => (one (h.lift_scaled ?_ nz ?_ c e)).symm, one⟩
  · refine (((d.mono (B := r) (by sprout [])).osc).add
      (AllOsc.affine (q 0) r)).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))
  · have a : UnitOn poly (ContinuousLinearMap.id ℝ Phase) :=
      .of_near ⟨ContinuousLinearEquiv.refl ..,rfl⟩ tendsto_const_nhds
    apply a.perturb
    have i : Ev (fderiv ℝ f (q 0) - ContinuousLinearMap.id ℝ Phase =
        fderiv ℝ (fun y => f y-y) (q 0)) := by
      filter_upwards [d.regular nz 1] with _ j
      have b : DifferentiableAt ℝ f (q 0) := by
        simpa using (j.differentiableAt (by simp)).add differentiableAt_fun_id
      exact (b.hasFDerivAt.sub (hasFDerivAt_id _)).fderiv.symm
    have k := (d.fder nz).value
    have s : Ev (‖fderiv ℝ f (q 0) - ContinuousLinearMap.id ℝ Phase‖ =
        ‖fderiv ℝ (fun y => f y-y) (q 0)‖) := i.mono (congrArg norm)
    sprout [k,s]

end Rejoin

end

/-!
# Greenhouse — Weak lens estimates: passage through outer fields
-/

section

variable [Zoom] [Depth] [Early] [Slow] [Deep] [Geometry.Kernel.API]

-- Fixed throughout.

set_option linter.unusedSectionVars false

/-- Local box priced for outer passage. -/
structure Glass (s : Hy Seed) (C : Hy Carton) (τ t : Hy ℝ) (z : Hy Phase) : Prop where
  arena : Arena s.d.cap C.g
  mark : Mark s.d.cap t z
  size : Sizing (C.D (tx t z.1)) (C.e (tx t z.1))
  outer : radius ≲[poly] C.D (tx t z.1)
  band : s.d.rel r (tx t z.1) ≲[poly] C.D (tx t z.1)
  ready : CartonReady fine fee τ C (tx t z.1)

variable {s : Hy Seed} {C : Hy Carton} {τ a t u : Hy ℝ} {z : Hy Phase}

lemma fine_poly : fine ≤ poly := fine_subp.trans subp_poly

namespace Glass

variable (h : Glass s C τ t z)
include h

lemma light : fee * C.e (tx t z.1) ≲[poly] dust := by
  unfold fee
  sprout [h.size.tick,h.outer]

lemma fit : FitsBox poly r 1 C (tx t z.1) :=
  ⟨light_one, by tune [h.size.tick], by tune [h.size.tick]⟩

lemma slip : Slip poly dust C.c (tx t z.1) :=
  fun _ i => ((h.ready.shift i).mono fine_poly).trans h.light

lemma seat : Seat C.c (tx t z.1) :=
  ⟨h.ready.regular,fun {p} i => by sprout [h.slip i]⟩

lemma shift : ‖C.c.dress t z - z‖ ≲[poly] dust :=
  h.slip.dress h.seat h.mark.solid

lemma new_mark : Mark s.d.cap t (C.c.dress t z) :=
  h.mark.perturb (by sprout [h.shift])

lemma fiber : Ev (∀ᶠ p in 𝓝 (t,z), C.c.Fiber (tx p.1 p.2.1)) :=
  h.seat.reg_one.mono fun i =>
    (scene.continuous.continuousAt.eventually i.eventually).mono fun _ j => j.fiber

lemma don : PetalMap C.g (C.drift false) C.c.dress t z where
  map j := filter_all _ => (¡(h.seat.reg j)).cd_dress ¡(h.mark.solid.nz)
  field j := by
    filter_upwards [h.new_mark.domain h.arena,(h.arena h.mark.stage).cd (j+1),h.seat.reg (j+1)]
      with _ i d k
    exact cd_cField i d k
  carries := h.fiber.mono fun i => i.mono fun _ j => cField_dress j

lemma undress : BJet poly dust r (fun y => C.c.undress t y - y) (C.c.dress t z) := by
  let p : Hy Phase := C.c.dress t z
  let f : Hy (Phase → V 4 × V 3) := fun y =>
    (tx t (p+r • y).1,(p+r • y).2)
  have e : Ev (f 0 = (tx t z.1,p.2)) := .of_forall (by intro; simp [f,p]; rfl)
  have i := AllOsc.affine p r (β := poly) (y := 0)
  have j : AllOsc poly r f 0 :=
    (((AllOsc.const t).prodMk i).map scene).prodMk i.snd
  have m := h.ready.correction_jet h.new_mark.solid fine_poly h.fit.posBoost (by tune [h.size.tick])
  have d := (BJet.plot nz j (m.congr_center (e.mono Eq.symm))).mono h.light
  have b : AllJetAt poly dust (fun _ : Phase => (0 : V 3)) 0 := .zero
  exact (b.prodMk d).congr (.of_forall (.of_forall fun _ => Prod.ext (sub_self _) rfl))

lemma owes (j : ℕ) :
    Owes poly j (dust/s.d.rel r (tx t z.1)) r 1 (C.drift false - drift false C.bg)
      t (C.c.dress t z) := by
  refine (h.ready.owes (z := C.c.dress t z) h.new_mark.solid fine_poly h.fit _ _).mono ?_
  simp only [Corr.dress_fst]
  tune [h.size.tick,h.light,h.band,rel_tick s.d (tx t z.1),show fee ≲[poly] 1 from by unfold fee; tune []]

lemma cost (p : fee*τ ≲[poly] dust) :
    price 1 (C.drift false t (C.c.dress t z) - drift false C.bg t (C.c.dress t z)) ≲[poly]
      dust/s.d.rel r (tx t z.1) := by
  refine ((h.ready.value (z := C.c.dress t z) h.new_mark.solid false light_one).mono fine_poly).trans ?_
  simp only [Corr.dress_fst]
  tune [h.size.tick,p,h.band,rel_tick s.d (tx t z.1)]

end Glass

/-- A crude pairing of raw flights. -/
structure Graft (s : Hy Seed) (g G : Hy Met) (a t : Hy ℝ) (Y Z : Hy TrailMap) : Prop where
  garden : Garden s
  bud : Bud s.d.cap g a t Y
  raw : Flower s.d.cap G a t Z
  close {u : Hy ℝ} : Stop a t u → ‖Z u 0 - Y u 0‖ ≲[poly] mist

structure House (s : Hy Seed) (C : Hy Carton) (a t : Hy ℝ)
    (Y Z : Hy TrailMap) (τ : Hy (ℝ → ℝ)) : Prop extends Graft s C.bg C.g a t Y Z where
  glass {u : Hy ℝ} : Stop a t u → Glass s C (τ u) u (Z u 0)

variable {Y Z : Hy TrailMap}

lemma Graft.part {g G : Hy Met} {v : Hy ℝ}
    (h : Graft s g G a t Y Z) (hu : Stop a t u) (hv : Stop a t v) :
    Graft s g G u v Y Z :=
  ⟨h.garden,h.bud.part hu hv,h.raw.part hu hv,fun i => h.close (stop_part hu hv i)⟩

namespace House

variable {τ : Hy (ℝ → ℝ)} (h : House s C a t Y Z τ)
include h

lemma compare : Compare s.d.cap C.bg (C.drift false) a t Y (don C.c.dress Z) :=
  ⟨h.bud,h.raw.don (fun _ i => (h.glass i).don),
    fun i => ((h.glass i).shift.trans (by sprout [])).vtrans ((h.close i).trans (by sprout []))⟩

lemma rejoin (i : Stop a t u) : Rejoin (Z u) (don C.c.dress Z u) := by
  refine .of_inverse ((h.compare.routes.slice i 0).mono (·.continuousAt)) ?_ (h.glass i).undress
  filter_upwards [h.raw.routes.slice i 0,(h.glass i).fiber] with _ d k
  exact ((contDiffAt_const.prodMk d).continuousAt.eventually k).mono fun _ f => f.undress_dress

lemma paid (j : ℕ) :
    Settles poly dust a t (tax C.bg (C.drift false) (don C.c.dress Z) r j) :=
  h.garden.pay h.raw.voyage (by sprout []) fun _ i => ((h.glass i).owes j).cost

lemma walk (k : Similar (Z a) (Y a)) : Similar (Z t) (Y t) :=
  (h.rejoin stop_right).symm.sim (h.bud.petal stop_right)
    (h.compare.walk h.paid ((h.rejoin stop_left).sim (h.bud.petal stop_left) k) stop_right)

lemma carry (p : ∀ u : Hy ℝ, fee * τ u ≲[poly] dust) (k : Matches (Z a) (Y a)) :
    Matches (Z t) (Y t) :=
  (h.rejoin stop_right).symm.link (h.bud.petal stop_right)
    (h.compare.carry (h.garden.pay h.raw.voyage (by sprout []) fun u i => (h.glass i).cost (p u))
      h.paid ((h.rejoin stop_left).link (h.bud.petal stop_left) k) stop_right)

end House

/-- Placement or reference event far enough for outer comparison. -/
abbrev Outer (s : Hy Seed) (x : Hy (V 4)) := radius ≲[poly] s.d.rel r x

lemma Outer.move {x y : Hy (V 4)} (h : Outer s x) (p : Solid x)
    (d : ‖y-x‖ ≲[poly] mist) : Outer s y :=
  h.trans ((rel_near p (by unfold Outer at h; sprout [d,h])).2.mono mb)

lemma Graft.carry (h : Graft s s.model s.actual a t Y Z)
    (w : ∀ u : Hy ℝ, Stop a t u → Outer s (core Y u))
    (i : Matches (Z a) (Y a)) : Matches (Z t) (Y t) := by
  have k : House s (Sun s) a t Y Z (fun _ => tint) := by
    refine ⟨h,fun {u} hu => ?_⟩
    have n := h.raw.mark hu
    have q := (sun s).zero_dist n.stage.solid
    have v : Outer s (core Z u) := (w u hu).move (h.bud.voyage.solid hu) (by
      unfold core
      simp only [tx_dif]
      exact (h.close hu).vfst)
    exact ⟨h.raw.arena,n,(sun s).size n.stage.solid,v.trans (q.2.mono mb),q.2.mono mb,
      h.garden.sunrise n.stage v⟩
  exact k.carry (fun _ => by unfold fee tint; sprout []) i

lemma Graft.fake (h : Graft s s.mock s.fake a t Y Z) (i : Similar (Z a) (Y a)) :
    Similar (Z t) (Y t) := by
  have k : House s (Moon s) a t Y Z (fun u => Real.sqrt ((Moon s).e (core Z u))) := by
    refine ⟨h,fun {u} hu => ?_⟩
    have n := h.raw.mark hu
    have q := (moon s).one_dist n.stage.solid
    exact ⟨h.raw.arena,n,(moon s).size n.stage.solid,by sprout [q],
      by tune [q,rel_tick s.d (tx u (Z u 0).1)],h.garden.moonrise n.stage⟩
  exact k.walk i

/-! ### Direct applications -/

variable {g G : Hy Met} {e : Hy Phase} {p q : Hy Pattern}

lemma Rain.graft (h : Rain s g G) (k : Trip s.d.cap g a (p 0) t) (i : Petal p) :
    Graft s g G a t (unfoldPlot g a p) (unfoldPlot G a p) :=
  ⟨h.toGarden,bud h.bg k i,flower h.raw (h.journey k).1 i,(h.journey k).2 _⟩

def sprig (r : ℝ) (e : Phase) : Pattern := fun y => e + r • y

lemma sprig_petal (e : Hy Phase) : Petal (sprig r e) := AllOsc.affine _ _

lemma Matches.jet (k : Matches p q) (j : ℕ) :
    Ev (jnorm j (p-q) 0 ≤ r*b) := by sprout [(k j).bound]

namespace Garden

variable (h : Garden s)
include h

lemma motion (m : Trip s.d.cap s.model a e t) :
    Ev (Through s.actual X a e t ∧ dist (ray s.actual a e t) (ray s.model a e t) ≤ b) := by
  obtain ⟨j,k⟩ := h.rain.journey m
  refine j.through.and ?_
  simp only [dist_eq_norm]
  sprout [k t stop_right]

lemma away_metric {x : Hy (V 4)} (hx : Solid x) (o : Outer s x) (j : ℕ) :
    Ev (jnorm j (probe r (s.actual-s.model) x) 0 ≤ r*b) := by
  unfold Outer at o
  sprout [(h.dayJet hx j).bound,o]

lemma away_ray (m : Trip s.d.cap s.model a e t)
    (o : ∀ u : Hy ℝ, Stop a t u → Outer s (event s.model a e u)) (j : ℕ) :
    Ev (jnorm j (probe r (fun y => ray s.actual a y t - ray s.model a y t) e) 0 ≤ r*b) :=
  ((h.rain.graft (by simpa [sprig]) (sprig_petal e)).carry
    (fun u i => by simpa [event,core,unfoldPlot,sprig] using o u i)
    ((unfold_self _ _ _).trans (unfold_self _ _ _).symm)).jet j

lemma fake_ray (m : Trip s.d.cap s.mock a e t) :
    Ev (Through s.fake X a e t ∧ First b (ray s.fake) (ray s.mock) a e t) := by
  obtain ⟨j,k⟩ := h.drizzle.journey m
  replace k := k t stop_right
  have osc := (h.drizzle.graft (by simpa [sprig]) (sprig_petal e)).fake
    (((unfold_self _ _ _).trans (unfold_self _ _ _).symm).sim)
  have link := h.mock.bridge m.terminal (q := ray s.fake a e t) (by sprout [k]) false
  have d : ‖fderiv ℝ (inputs (ray s.fake)) (a,e,t) -
      fderiv ℝ (inputs (ray s.mock)) (a,e,t)‖ ≲[poly] drop :=
    h.mock.all_inputs mb r_pos (by sprout []) m (proj := false) (j.law false)
      ((h.mock_field j.initial).trans (by sprout []))
      (((h.mock_field j.terminal).vtrans ((link.lip.mono mb).trans k)).trans (by sprout []))
      ((j.routes h.night false).slice stop_right 1) (osc 1)
  have l : Ev (dist (ray s.fake a e t) (ray s.mock a e t) ≤ b ∧
      dist (fderiv ℝ (inputs (ray s.fake)) (a,e,t))
        (fderiv ℝ (inputs (ray s.mock)) (a,e,t)) ≤ b) := by
    simp only [dist_eq_norm]
    sprout [k,d]
  exact j.through.and (l.mono (fun i => ⟨i.1,i.2⟩))

end Garden

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Weak
