module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelRelay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Detector.SecondKernelPeeks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Door.SecondKernelRoute
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Face
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Gripping a contact by two ray pencils

Geometry for [V] I4. Internal to Kernel.Contact.

Given a ray crossing, we build `Hub.Join.chart` (a spacetime coordinate
parametrization, depending on receiver angles). Sending rays become pure
t-lines at s=0, with transverse coordinate (sender angle minus a smooth,
nonsingular function of receiver angle); receiving ray becomes the s-axis.
Both line parameters are actual time, up to translation. This simple
form avoids any reparameterization of the integrals in the reading and
its transposed equation. It also puts all detector testing into
ordinary partial derivatives of a weighted crossing kernel.

The angular non-caustic input is `Pencil.fly_rank`, transferred from
Eulerian cone geometry. Along with both legs and their parameters, a
`Hub` records a safe time (following emitter through the horizon)
and chronology hypotheses; its API includes uniqueness and
transversality at the crossing, and ellipticity transverse to both
legs. `Join` then matches up the two pencils near the crossing:
the implicit function problem is nonsingular by these facts.
`Wired` records chart validities.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

open Filter Topology

open scoped Accelerate FastAdditive

section

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E → F} {g : F → H} {x : E} {y : F}

lemma Extensions.ContDiffAt.gcomp {n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g y)
    (hf : ContDiffAt ℝ n f x) (he : f x = y := by rfl) :
    ContDiffAt ℝ n (fun z => g (f z)) x :=
  (he.symm ▸ hg : ContDiffAt ℝ n g (f x)).comp _ hf

lemma Grip.grip {n : WithTop ℕ∞} (hg : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ n g z)
    (hf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ n f z) (he : f x = y) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ n (fun w => g (f w)) z := by
  subst y
  filter_upwards [hf, hf.self_of_nhds.continuousAt.eventually hg] with z a b using b.comp z a

end

open Set Cyl Kernel Veil Ray Weak Door

variable {c : Source.Config} {s : Station c} {R : ℝ}

namespace Door.Route

variable {p : Port} {t : ℝ} (h : Route s p t)

include h

lemma regular (u : ℝ) (hu : u ∈ uIcc p.time t) :
    CAt (⊤ + 1) s.glass (p.hit s.glass u) :=
  (temporal_clear (h.leg.stays u hu)).smooth

lemma tubed : Segment s.glass p.time t (s.aim p) (tube 1) :=
  h.leg.subset clear_subset_tube

variable [c.Ready] (hs : s.Good) (hl : s.Lobby R) (hp : p.1 ∈ tube R)

include hs hl hp

lemma pilot : s.Pilot p.time (s.aim p) :=
  ⟨(good_null.mp h.leg.flows.start).2, by rw [Door.event_aim]; exact hl.inside hs hp⟩

lemma time_le : t ≤ endTime s.G p.time (s.launch p) := by
  rw [← hl.euler_aim hs hp]
  exact ((h.pilot hs hl hp).segment_iff hs).mp h.tubed

lemma eul_ride :
    Sky.ride (s.G .inner) p.1 (ang p.2) t =
      s.euler t (flow s.glass 0 p.time t (s.aim p)) := by
  rw [← hs.euler_flow h.tubed, hl.euler_aim hs hp]
  rfl

lemma later (he : s.Exit p t) : s.reach p < t := by
  have h0 : 0 < s.airGap (s.land p.time (s.aim p) t) := he.2.2.2
  have hp' := h.pilot hs hl hp
  rw [← not_le, le_iff_lt_or_eq, reach, ← hp'.land_lt hs h.tubed,
    ← hp'.land_eq hs h.tubed]
  exact fun ha => h0.not_ge (le_iff_lt_or_eq.mpr ha)

end Door.Route

namespace Grip

lemma passes {p : Port} {t T : ℝ} (he : s.Exit p T) (ht : t ∈ Icc p.time T) :
    Route s p t := ⟨he.1, he.2.2.1.mono (Icc_subset_uIcc ht)⟩

/-! ## Nondegeneracy of the two pencils -/

/-- A pencil with two angular parameters. -/
structure Pencil where
  x : Pt
  a : Detector

abbrev Plane := X 2
abbrev Polar := Plane × ℝ

namespace Pencil
open StableAttractors.Extensions Station.Extensions
open scoped Source.Config

variable (p : Pencil)

def port (u : Plane) : Port := (p.x, p.a.peek u)

def fly (s : Station c) (w : Polar) : Pt := (p.port w.1).hit s.glass w.2

@[fun_prop] lemma port_reg {n : WithTop ℕ∞} : ContDiff ℝ n p.port :=
  contDiff_const.prodMk p.a.peek_reg

lemma fly_time (w : Polar) : p.fly s w 0 = w.2 := by simp [fly, Port.hit, Sky.hit, event]

variable {p} {w : Polar} (hf : Route s (p.port w.1) w.2)
include hf

lemma fly_reg : CAt ⊤ (p.fly s) w :=
  hf.hitQ.1.gcomp ((p.port_reg.contDiffAt.comp w contDiffAt_fst).prodMk contDiffAt_snd)

lemma routes : ∀ᶠ z in 𝓝 w, Route s (p.port z.1) z.2 :=
  (((p.port_reg (n := 0)).continuous.continuousAt.comp continuousAt_fst).prodMk
    continuousAt_snd).eventually hf.near

lemma fly_near : ∀ᶠ z in 𝓝 w, CAt ⊤ (p.fly s) z :=
  (routes hf).mono fun _ => fly_reg

lemma fly_deriv :
    fderiv ℝ (p.fly s) w (0, 1) =
      ((p.port w.1).l s.glass w.2 0)⁻¹ • (p.port w.1).l s.glass w.2 :=
  ((fly_reg hf).diff le_top).along_right.unique hf.deriv_l

lemma fly_ortho (v : Polar) :
    (p.port w.1).q s.glass w.2 ⬝ᵥ fderiv ℝ (p.fly s) w v = 0 := by
  let B := fun z : Pt × X 3 × ℝ => Sky.hit s.glass z.1 z.2.1 z.2.2
  let f := fun x : Polar => (ang (p.port x.1).2, x.2)
  let F := fun x => (p.x, f x)
  have hd : DifferentiableAt ℝ B (F w) :=
    (Sky.hit_reg (k := ⊤) hf.leg.flows hf.regular).differentiableAt (by simp)
  have he : DifferentiableAt ℝ f w := by
    have := (contDiffAt_ang hf.ne).gcomp
      (((p.port_reg (n := 1)).contDiffAt.comp w contDiffAt_fst).snd)
    exact (this.prodMk contDiffAt_snd).differentiableAt one_ne_zero
  have m := ((Moves.const w v p.x).pair (Moves.of_diff he)).trans (Moves.of_diff hd)
  change _ ⬝ᵥ fderiv ℝ (fun z => B (p.x, f z)) _ _ = _
  rw [m.velocity]
  exact (Sky.contact hf.leg.flows (ang_mem hf.ne) _).trans (dotProduct_zero _)

/-- No angular caustic along the pencil: following a clear ray, either
way up to any time distinct from the vertex time, gives a local immersion.
Read off the angle again using the Eulerian cone inverse. -/
lemma fly_rank [c.Ready] (hs : s.Good) (hl : s.Lobby R)
    (hpx : p.x ∈ tube R) (hp : p.a.Good) (hne : w.2 ≠ p.x 0) :
    Function.Injective (fderiv ℝ (p.fly s) w) := by
  obtain ⟨l, hl₁, hl₂, hl₃⟩ : ∃ l : Leg, l.side = .inner ∧
      w.2 ∈ l.times s.G (p.x 0) (s.launch (p.port w.1)) ∧ l.Away (p.x 0) w.2 := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨.past, rfl, h.le, Or.inr hne⟩
    · exact ⟨.future, rfl, ⟨h.le, hf.time_le hs hl hpx⟩, Or.inr hne⟩
  let a := fun _ : ℝ => X.tail p.x
  let A := p.x 0
  have ha : IsLine 1 s.G R a := hl.cone.vertical _ hpx _
  have ex : Cone.vertex a A = p.x := X.cons_tail _

  have ee (u) : Cone.start s.G a A (p.a.peek u) = s.launch (p.port u) := by
    simp [Cone.start, ex, launch, port, ang_of_mem (hp.peek_mem u)]
  have ht : w.2 ∈ Cone.times s.G l a A (p.a.peek w.1) := by
    rwa [Cone.times, ee]
  have e {z : Polar} (hz : Route s (p.port z.1) z.2) :
      s.orbit.phi (p.fly s z) = Cone.hit s.G l a A (p.a.peek z.1) z.2 := by
    rw [fly, hl.phi_hit hs (p := p.port z.1) hpx hz.tubed, Cone.hit, Cone.ride, ee, hl₁]
    rfl
  let F := fun x => ((Cone.decode s.G l a (s.orbit.phi x)).2, x 0)
  have hF : DifferentiableAt ℝ F (p.fly s w) := by
    have hd := hl.cone.reg_decode (k := 9) ha (hp.peek_mem _) ht hl₃ contDiffAt_const hl.cone.good
    rw [← e hf] at hd
    exact (((hd.diff (by decide)).comp _
      ((hs.solves.charts.phi_reg _).diff (by budget c []))).snd.prodMk (by fun_prop))

  have dr := (p.a.peek_reg (n := 1)).differentiable one_ne_zero w.1
  have el : F ∘ p.fly s =ᶠ[𝓝 w] fun z => (p.a.peek z.1, z.2) := by
    have hc : ContinuousAt (fun z : Polar => (A, p.a.peek z.1, z.2)) w :=
      continuousAt_const.prodMk ((dr.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
    filter_upwards [routes hf, hc.eventually
      (hl.cone.decode_hit_local ha (hp.peek_mem _) ht hl₃)] with z hz hd
    exact Prod.ext (by
      change (Cone.decode _ _ _ (s.orbit.phi (p.fly s z))).2 = _
      rw [e hz]
      exact congrArg Prod.snd (hd (hp.peek_mem _))) (fly_time (s := s) p _)

  -- Differentiate the recovery identity in a kernel direction.
  rw [injective_iff_map_eq_zero]
  intro v hv
  have m : Moves (p.fly s) w v (p.fly s w) 0 := ⟨(fly_reg hf).diff le_top, rfl, hv⟩
  have d := Moves.id w v
  have e := ((d.fst.trans (Moves.of_diff dr)).pair d.snd).eq (m.trans (Moves.zero hF)) el.symm
  rw [Prod.mk_eq_zero] at e
  exact Prod.ext (hp.peek_rank _ (e.1.trans (map_zero _).symm)) e.2

end Pencil

/-! ## Actual contact
  p emits (fly forward), q receives (fly backward).
  Extract the meeting from a contact, transfer to Eulerian variables
  in order to get interiority, uniqueness, transversality. -/

/-- A meeting in a clear experiment. The emitter is followed to a
fixed time slightly beyond exit (for nearby parameters too). -/
structure Hub (s : Station c) (R : ℝ) where
  p : Pencil
  q : Pencil
  τ : ℝ
  T : ℝ
  hs : s.Good
  hl : s.Lobby R
  emit : p.a.Good
  recv : q.a.Good
  out : s.Outlet R (p.port 0)
  in_ : s.Inlet R (q.port 0)
  ch : Ch (s.G .inner) p.x q.x
  exit : s.Exit (p.port 0) T
  time : τ ∈ Icc (p.x 0) (q.x 0)
  stop : τ < T
  meet : p.fly s (0, τ) = q.fly s (0, τ)

namespace Hub

variable (h : Hub s R)

abbrev P (u) := h.p.port u
abbrev Q (v) := h.q.port v
abbrev F := h.p.fly s
abbrev G := h.q.fly s
abbrev x := h.F (0, h.τ)

lemma p_tube : h.p.x ∈ tube R := h.out.rad.le
lemma q_tube : h.q.x ∈ tube R := h.in_.rad.le

lemma send : Route s (h.P 0) h.τ :=
  passes h.exit ⟨h.time.1, h.stop.le⟩

lemma temporal : Temporal (s.glass h.x) := (temporal_clear h.send.stop).temporal

variable [c.Ready]

include h in
lemma rel : s.Relay R := h.hs.relay h.hl

lemma hear : Route s (h.Q 0) h.τ :=
  ⟨h.in_.ne, h.rel.past h.in_ _ h.time.2⟩

lemma of_contact (hs : s.Good) (hl : s.Lobby R)
    {p q : Pencil} (hp : p.a.Good) (hq : q.a.Good)
    (ho : s.Outlet R (p.port 0)) (hi : s.Inlet R (q.port 0))
    (hch : Ch (s.G .inner) p.x q.x) (hc : s.Contact (p.port 0) (q.port 0)) :
    ∃ h : Hub s R, h.p = p ∧ h.q = q := by
  obtain ⟨τ, t, l, m⟩ := (hl.contact_iff hs ho.rad.le ho.ne hi.rad.le hi.ne).mp hc
  have e := (hs.relay hl).finish ho
  have b := passes e ⟨e.2.1.le, le_rfl⟩
  have stop := l.trans_lt (b.later hs hl ho.rad.le e)
  exact ⟨⟨p, q, τ, _, hs, hl, hp, hq, ho, hi, hch, e, t, stop, m⟩, rfl, rfl⟩

lemma meet_of_eq {t : ℝ} (ht : t ∈ Icc (h.P 0).time h.T) (hq : t ≤ (h.Q 0).time)
    (he : (h.P 0).hit s.glass t = (h.Q 0).hit s.glass t) :
    Cone.Meet s.G h.p.x h.q.x (ang (h.P 0).2) (ang (h.Q 0).2) t := by
  have f := passes h.exit ht
  have g := h.rel.past h.in_ _ hq
  refine ⟨ang_mem h.out.ne, ang_mem h.in_.ne,
    ⟨ht.1, f.time_le h.hs h.hl h.p_tube⟩, hq, ?_⟩
  have e := h.hl.phi_hit h.hs (p := h.P 0) h.p_tube f.tubed
  have e' := h.hl.phi_hit h.hs (p := h.Q 0) h.q_tube (g.subset clear_subset_tube)
  exact e.symm.trans ((congrArg _ he).trans e')

lemma met :
    Cone.Meet s.G h.p.x h.q.x (ang (h.P 0).2) (ang (h.Q 0).2) h.τ :=
  h.meet_of_eq ⟨h.time.1, h.stop.le⟩ h.time.2 h.meet

lemma interior : h.τ ∈ Ioo (h.p.x 0) (h.q.x 0) :=
  (h.hl.cone.meet_interior h.p_tube h.q_tube h.ch h.met).1

lemma meet_unique {t : ℝ} (ht : t ∈ Icc (h.P 0).time h.T) (hq : t ≤ (h.Q 0).time)
    (he : (h.P 0).hit s.glass t = (h.Q 0).hit s.glass t) : t = h.τ := by
  have m := h.meet_of_eq ht hq he
  have n := h.met
  rw [h.hl.cone.meet_iff h.p_tube h.q_tube h.ch h.met.1] at m n
  exact (Prod.mk.inj (m.symm.trans n)).1

lemma not_contact {u : Plane} (hu : u ≠ 0) : ¬ s.Contact (h.P u) (h.Q 0) := by
  rintro ⟨_, m⟩
  have e {d t} (n : Cone.Meet s.G h.p.x h.q.x d (ang (h.Q 0).2) t) :
      Cone.contact s.G h.p.x h.q.x d = ang (h.Q 0).2 :=
    congrArg Prod.snd ((h.hl.cone.meet_iff h.p_tube h.q_tube h.ch n.1).mp n)
  have a := h.emit.peek_mem u
  have b := h.emit.peek_mem 0
  apply hu
  apply h.emit.peek_inj
  apply (h.hl.cone.bijOn_contact h.p_tube h.q_tube h.ch).injOn a b
  rw [← ang_of_mem a, ← ang_of_mem b]
  exact (e m).trans (e h.met).symm

abbrev qp := (h.P 0).q s.glass h.τ
abbrev qq := (h.Q 0).q s.glass h.τ
abbrev lp := (h.P 0).l s.glass h.τ
abbrev lq := (h.Q 0).l s.glass h.τ

omit [c.Ready] in
lemma lq_def : h.lq = -(s.glass h.x).inv.mv h.qq := by
  unfold x F
  rw [h.meet]
  rfl

/-- The two directions are transverse. Otherwise proportionality
propagates to Eulerian variables and contradicts chronology. -/
lemma qp_dot : h.qq ⬝ᵥ h.lp ≠ 0 := by
  intro he
  obtain ⟨a, hp, eq⟩ := Face.axis_prop h.send.ok h.hear.ok h.meet.symm <| by
    rw [h.send.ok.base, dotProduct_smul, ← Door.Route.vel]
    have : Ray.momentum s.glass 0 h.τ (wing s (h.Q 0) h.τ) = -h.qq := (neg_neg _).symm
    rw [this, neg_dotProduct, he, neg_zero, smul_zero]
  unfold wing at eq
  apply h.hl.cone.meet_transverse h.p_tube h.q_tube h.ch h.met
  change ang (Sky.ride _ (h.P 0).1 _ _).2 = ang (Sky.ride _ (h.Q 0).1 _ _).2
  rw [h.send.eul_ride h.hs h.hl h.p_tube, h.hear.eul_ride h.hs h.hl h.q_tube, eq, h.hs.euler_dil]
  exact (ang_smul hp _).symm

lemma pq_dot : h.qp ⬝ᵥ h.lq ≠ 0 := by
  suffices h.qp ⬝ᵥ h.lq = h.qq ⬝ᵥ h.lp from this.trans_ne h.qp_dot
  rw [h.lq_def, show h.lp = -(s.glass h.x).inv.mv h.qp from rfl,
    dotProduct_neg, dotProduct_neg, ← Mat.bil_eq_dot, ← Mat.bil_eq_dot,
    h.temporal.lorentz.inv.symm.bil]

lemma nonchar {ξ : Pt} (hn : ξ ≠ 0) (hp : ξ ⬝ᵥ h.lp = 0) (hq : ξ ⬝ᵥ h.lq = 0) :
    (s.glass h.x).inv.bil ξ ξ ≠ 0 := by
  intro he
  change ξ ⬝ᵥ (-(s.glass h.x).inv.mv h.qp) = 0 at hp
  rw [dotProduct_neg, neg_eq_zero, ← Mat.bil_eq_dot] at hp
  obtain ⟨a, ha⟩ := h.temporal.lorentz.inv.ortho_causal he.le
    (Sky.q_null h.send.leg.flows).le hn hp
  change h.qp = _ at ha
  exact h.pq_dot (by rw [ha, smul_dotProduct, hq, smul_zero])

lemma out_near : ∀ᶠ u in 𝓝 0, s.Outlet R (h.P u) ∧ s.Exit (h.P u) h.T :=
  (h.p.port_reg (n := 0)).continuous.continuousAt.eventually
    ((h.hl.outlet_near h.hs h.out).and (h.rel.exit_near h.exit))

lemma in_near : ∀ᶠ v in 𝓝 0, s.Inlet R (h.Q v) :=
  (h.q.port_reg (n := 0)).continuous.continuousAt.eventually (h.hl.inlet_near h.hs h.in_)

abbrev w : Polar := (0, h.τ)

lemma span : Icc (h.p.x 0) h.T ∈ 𝓝 h.τ := Icc_mem_nhds h.interior.1 h.stop

/-! ## Infinitesimal intersection

If a variation on each side keeps the endpoints together, and the
angle on *one* side is fixed, both variations are trivial. Indeed
the motion of the endpoint on the varying-angle side pairs to zero
with the normal (`fly_ortho`); the fixed-angle side gives a nonzero
pairing for nonzero motion in time (`pq_dot` and `qp_dot`). Then
use nondegeneracy there on the varying-angle side (`fly_rank`). -/

omit [c.Ready] in
lemma F_near : ∀ᶠ z in 𝓝 h.w, CAt ⊤ h.F z := Pencil.fly_near h.send

lemma G_near : ∀ᶠ z in 𝓝 h.w, CAt ⊤ h.G z := Pencil.fly_near h.hear

abbrev dF := fderiv ℝ h.F h.w
abbrev dG := fderiv ℝ h.G h.w

omit [c.Ready] in
lemma dF_time : h.dF (0, 1) = (h.lp 0)⁻¹ • h.lp :=
  Pencil.fly_deriv h.send

lemma dG_time : h.dG (0, 1) = (h.lq 0)⁻¹ • h.lq :=
  Pencil.fly_deriv h.hear

omit [c.Ready] in
private lemma jets_separate {F G : Polar →L[ℝ] Pt} {q l : Pt}
    {a b : Polar}
    (he : F a = G b) (hb : b.1 = 0)
    (ho : q ⬝ᵥ F a = 0) (hl : G (0, 1) = (l 0)⁻¹ • l)
    (hlt : 0 < l 0) (hn : q ⬝ᵥ l ≠ 0) (hi : Function.Injective F) :
    a = 0 ∧ b = 0 := by
  have be : b = b.2 • ((0, 1) : Polar) := Prod.ext (by simp [hb]) (by simp)
  rw [he, be, map_smul, hl, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at ho
  have bz : b = 0 := Prod.ext hb
    ((mul_eq_zero.mp ho).resolve_right (mul_ne_zero (inv_pos.mpr hlt).ne' hn))
  exact ⟨hi (by rw [he, bz, map_zero, map_zero]), bz⟩

lemma dF_eq {a b : Polar} (he : h.dF a = h.dG b) (hb : b.1 = 0) :
    a = 0 ∧ b = 0 :=
  jets_separate (q := h.qp) (l := h.lq) he hb
    (Pencil.fly_ortho (w := h.w) h.send a) h.dG_time h.hear.l_pos h.pq_dot
    (Pencil.fly_rank h.send h.hs h.hl h.p_tube h.emit h.interior.1.ne')

lemma dG_eq {a b : Polar} (he : h.dG a = h.dF b) (hb : b.1 = 0) :
    a = 0 ∧ b = 0 :=
  jets_separate (q := h.qq) (l := h.lp) he hb
    (Pencil.fly_ortho (w := h.w) h.hear a) h.dF_time h.send.l_pos h.qp_dot
    (Pencil.fly_rank h.hear h.hs h.hl h.q_tube h.recv h.interior.2.ne)

omit [c.Ready] in
lemma diffF : DifferentiableAt ℝ h.F h.w := h.F_near.self_of_nhds.diff le_top

lemma diffG : DifferentiableAt ℝ h.G h.w := h.G_near.self_of_nhds.diff le_top

/-! ## Local coordinates

Chart coordinates (s,t,miss) controlling receiver time, emitter time,
and transverse displacement respectively. At fixed receiver angle v,
(s,t,miss) = (0,0,0) gives the crossing of the receiver with the
emitting pencil; s-axis gives the receiver, and s=0 gives the pencil.

Two inverse function arguments with parameter (receiver angle): one
to find the crossing, one to invert the chart. Arranged to share
the same invertible linearization (`stitch`). -/

open ContinuousLinearMap
open Weak.Crossing (place ray)

def swept : Pt →L[ℝ] Polar :=
  ((X.tailL 2).comp (X.tailL 3)).prod (proj 1)

def swept' : Pt →L[ℝ] Polar := (0 : Pt →L[ℝ] Plane).prod (proj 0)

lemma swept_place (s t : ℝ) (z : Plane) : swept (place s t z) = (z, t) := by
  change (X.tail (X.tail (X.cons s (X.cons t z))),
    X.cons s (X.cons t z) ((0 : Fin 3).succ)) = _
  rw [X.tail_cons, X.tail_cons, X.cons_succ, X.cons_zero]

lemma swept'_place (s t : ℝ) (z : Plane) : swept' (place s t z) = (0, s) :=
  Prod.ext rfl (X.cons_zero s (X.cons t z))

lemma place_zero : place 0 0 0 = 0 := by simp [place]

lemma ray_zero : ray 0 = 0 := place_zero

@[simp] lemma ray_proj (s) : ray s 0 = s := by simp [ray, place]

lemma place_self (x : Pt) : place (x 0) (x 1) (X.tail (X.tail x)) = x := by
  change X.cons _ (X.cons (X.tail x 0) _) = _
  rw [X.cons_tail, X.cons_tail]

/-- Add the two infinitesimal sweeps (pencil in (miss,t), receiver in s). -/
def stitch (x : Pt) := h.dF (swept x) + h.dG (swept' x)

lemma stitch_zero {x : Pt} (hx : h.stitch x = 0) : x = 0 := by
  rw [stitch, ← place_self x, swept_place, swept'_place, add_eq_zero_iff_eq_neg,
    ← map_neg] at hx
  obtain ⟨a, b⟩ := h.dF_eq hx (by simp)
  rw [Prod.mk_eq_zero] at a
  rw [neg_eq_zero, Prod.mk_eq_zero] at b
  rw [← place_self x, a.1, a.2, b.2, place_zero]

/-- Matching receiver angle to emitter angle and common time of flight. -/
structure Join (h : Hub s R) where
  μ : Plane → Plane
  time : Plane → ℝ
  μz : μ 0 = 0
  time_zero : time 0 = h.τ
  μ_near : ∀ᶠ v in 𝓝 0, CAt ⊤ μ v
  time_near : ∀ᶠ v in 𝓝 0, CAt ⊤ time v
  hit : ∀ᶠ v in 𝓝 0, h.F (μ v, time v) = h.G (v, time v)

/-- Closing the seam (i.e. `seam(v,x)=0`) gives a crossing for v.
Use a minus sign also on the receiver time displacement to produce a
plus sign in the derivative. -/
private def seam (z : Plane × Pt) :=
  h.F (h.w + swept z.2) - h.G ((z.1, h.τ) - swept' z.2)

private lemma stitch_inj {g : Pt → Pt}
    (eq : ∀ x, fderiv ℝ g 0 x = h.stitch x) :
    Function.Injective (fderiv ℝ g 0) :=
  (injective_iff_map_eq_zero _).mpr fun x e => h.stitch_zero ((eq x).symm.trans e)

omit [c.Ready] in
private lemma moveF (x : Pt) :
    Moves (fun y => h.F (h.w + swept y)) 0 x h.x (h.dF (swept x)) :=
  ((Moves.of_has (swept.hasFDerivAt.const_add h.w)).change (by simp) rfl).trans
    (Moves.of_diff h.diffF)

private lemma seam_d (x : Pt) :
    fderiv ℝ (fun y => h.seam (0, y)) 0 x = h.stitch x := by
  have m : Moves (fun y => h.w - swept' y) 0 x h.w (-swept' x) :=
    (Moves.of_has (swept'.hasFDerivAt.const_sub h.w)).change (by simp) rfl
  have e := ((h.moveF x).sub (m.trans (Moves.of_diff h.diffG))).velocity
  rw [map_neg, sub_neg_eq_add] at e
  exact e

lemma join : Nonempty h.Join := by
  have hz : h.seam (0, 0) = 0 := by
    simp only [seam, map_zero, add_zero, sub_zero]
    exact sub_eq_zero.mpr h.meet
  have hr : ∀ᶠ z in 𝓝 (0, 0), CAt ⊤ h.seam z := by
    filter_upwards [
      grip h.F_near (f := fun z => h.w + swept z.2) (.of_forall fun _ => by fun_prop) (by simp),
      grip h.G_near (f := fun z => (z.1, h.τ) - swept' z.2) (.of_forall fun _ => by fun_prop)
        (by simp)
    ] with _ a b using a.sub b
  have hspec := paramInv_spec hr le_top (h.stitch_inj h.seam_d)
  let x (v : Plane) := paramInv h.seam 0 (v, 0)
  have xz : x 0 = 0 := by simpa only [hz] using hspec.1.self_of_nhds
  have k := hspec.2
  rw [hz] at k
  have l := (continuousAt_id.prodMk continuousAt_const).eventually k
  let A v := h.w + swept (x v)
  have az : A 0 = h.w := by simp [A, xz]
  have ra : ∀ᶠ v in 𝓝 0, CAt ⊤ A v := by
    filter_upwards [l] with v r
    exact contDiffAt_const.add
      (swept.contDiff.contDiffAt.comp v r.1.left)
  refine ⟨⟨fun v => (A v).1, fun v => (A v).2,
    congrArg Prod.fst az, congrArg Prod.snd az,
    ra.mono fun _ r => r.fst, ra.mono fun _ r => r.snd, ?_⟩⟩
  filter_upwards [l] with v r
  let B := (v, h.τ) - swept' (x v)
  have e : h.F (A v) = h.G B := sub_eq_zero.mp r.2
  suffices (v, (A v).2) = B by rw [this]; exact e
  refine Prod.ext (sub_zero v).symm ?_
  exact (h.p.fly_time (s := s) (A v)).symm.trans ((congrFun e 0).trans (h.q.fly_time B))

namespace Join

variable {h} (j : h.Join)

/-- The other half of transversality gives the angular diffeomorphism. -/
lemma rank : Function.Bijective (fderiv ℝ j.μ 0) := by
  suffices hi : Function.Injective (fderiv ℝ j.μ 0) from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have a : Moves j.μ 0 v 0 0 := ⟨j.μ_near.self_of_nhds.diff le_top, j.μz, hv⟩
  have b : Moves j.time 0 v h.τ _ :=
    (Moves.of_diff (j.time_near.self_of_nhds.diff le_top)).change j.time_zero rfl
  have e := ((a.pair b).trans (Moves.of_diff h.diffF)).eq
    (((Moves.id _ _).pair b).trans (Moves.of_diff h.diffG)) j.hit
  exact congrArg Prod.fst (h.dG_eq e.symm rfl).1

/-- Sending label (emitter angle, emitter time); exact on the sending hypersurface. -/
def label (z : Plane × Pt) := (j.μ z.1, j.time z.1) + swept z.2

/-- Spacetime chart parametrized by receiver angle; see `line_out` and `line_in`. -/
def chart (v : Plane) (x : Pt) :=
  h.F (j.label (v, x)) +
    (h.G ((v, j.time v) + swept' x) - h.G (v, j.time v))

section
omit [c.Ready]

lemma label_zero : j.label (0, 0) = (0, h.τ) := by simp [label, j.μz, j.time_zero]

lemma label_out (v u : Plane) (t : ℝ) :
    j.label (v, place 0 t (u - j.μ v)) = (u, j.time v + t) := by
  simp [label, swept_place, Prod.mk_add_mk]

lemma label_near : ∀ᶠ z in 𝓝 (0, 0), CAt ⊤ j.label z := by
  filter_upwards [continuousAt_fst.eventually (j.μ_near.and j.time_near)] with z r
  exact ((r.1.prodMk r.2).comp z contDiffAt_fst).add
    (swept.contDiff.contDiffAt.comp z contDiffAt_snd)

lemma center : j.chart 0 0 = h.x := by
  rw [chart, j.label_zero, map_zero, add_zero, sub_self, add_zero]

lemma line_out (v u : Plane) (t : ℝ) :
    j.chart v (place 0 t (u - j.μ v)) = (h.P u).hit s.glass (j.time v + t) := by
  rw [chart, j.label_out, swept'_place, Prod.mk_zero_zero, add_zero, sub_self, add_zero]
  rfl

lemma line_in :
    ∀ᶠ v in 𝓝 0, ∀ r, j.chart v (ray r) = (h.Q v).hit s.glass (j.time v + r) := by
  filter_upwards [j.hit] with v hv r
  rw [chart, label, ray, swept_place, swept'_place, Prod.mk_zero_zero, add_zero, hv, add_sub_cancel,
    Prod.mk_add_mk, add_zero]
  rfl

end

lemma chart_near : ∀ᶠ z in 𝓝 (0, 0), CAt ⊤ (Function.uncurry j.chart) z := by
  let B := fun z : Plane × Pt => (z.1, j.time z.1)
  have r := continuousAt_fst (p := ((0, 0) : Plane × Pt))
  have b : ∀ᶠ z in 𝓝 (0, 0), CAt ⊤ B z :=
    (r.eventually j.time_near).mono fun z v => contDiffAt_fst.prodMk (v.comp z contDiffAt_fst)
  filter_upwards [
    grip h.F_near j.label_near j.label_zero,
    grip h.G_near (b.mono fun z r => r.add (swept'.contDiff.contDiffAt.comp z contDiffAt_snd))
      (by simp [B, j.time_zero]),
    grip h.G_near b (by simp [B, j.time_zero])
  ] with z f g k using f.add (g.sub k)

lemma chart_deriv (x : Pt) : fderiv ℝ (j.chart 0) 0 x = h.stitch x := by
  have m : Moves (fun y => h.w + swept' y) 0 x h.w (swept' x) :=
    (Moves.of_has (swept'.hasFDerivAt.const_add h.w)).change (by simp) rfl
  have e := ((h.moveF x).add
    ((m.trans (Moves.of_diff h.diffG)).sub (Moves.const _ _ (h.G h.w)))).velocity
  rw [sub_zero] at e
  unfold chart
  simp only [label]
  rw [j.μz, j.time_zero]
  exact e

lemma axis0 : axis Pt 0 = ray 1 := by
  rw [X.axis_zero, ray, place, X.cons_zero_zero]

lemma axis1 : axis Pt 1 = place 0 1 0 := by
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, X.axis_succ, X.axis_zero, place]

lemma col0 : fderiv ℝ (j.chart 0) 0 (axis Pt 0) = (h.lq 0)⁻¹ • h.lq := by
  rw [chart_deriv, stitch, axis0, ray, swept_place, swept'_place, Prod.mk_zero_zero, map_zero, zero_add]
  exact h.dG_time

lemma col1 : fderiv ℝ (j.chart 0) 0 (axis Pt 1) = (h.lp 0)⁻¹ • h.lp := by
  rw [chart_deriv, stitch, axis1, swept_place, swept'_place, Prod.mk_zero_zero, map_zero, add_zero]
  exact h.dF_time

end Join
end Hub

/-! ## Chart validity in a neighborhood -/

/-- A chart and an inverse on germs (possibly parameter dependent). -/
structure Wired (f g : Plane → Pt → Pt) (z : Plane × Pt) : Prop where
  front : CAt ⊤ (Function.uncurry f) z
  back : CAt ⊤ (Function.uncurry g) (z.1, f z.1 z.2)
  left : ∀ᶠ x in 𝓝 z.2, g z.1 (f z.1 x) = x

namespace Wired

variable {f g : Plane → Pt → Pt} {z : Plane × Pt} (w : Wired f g z)
include w

lemma fr : CAt ⊤ (f z.1) z.2 := w.front.right

lemma bk : CAt ⊤ (g z.1) (f z.1 z.2) := w.back.right

lemma eqn : g z.1 (f z.1 z.2) = z.2 := w.left.self_of_nhds

lemma left_d (v : Pt) :
    fderiv ℝ (g z.1) (f z.1 z.2) (fderiv ℝ (f z.1) z.2 v) = v :=
  ((Moves.of_diff (w.fr.diff le_top)).trans (Moves.of_diff (w.bk.diff le_top))).eq
    (Moves.id _ _) w.left

lemma bij : Function.Bijective (fderiv ℝ (f z.1) z.2) := by
  have h : Function.Injective (fderiv ℝ (f z.1) z.2) :=
    fun x y e => by rw [← w.left_d x, ← w.left_d y, e]
  exact ⟨h, LinearMap.injective_iff_surjective.mp h⟩

lemma image_mem {U : Set Pt} (hu : U ∈ 𝓝 z.2) : f z.1 '' U ∈ 𝓝 (f z.1 z.2) := by
  rw [← (w.fr.inverse_facts le_top w.bij.1).1]
  exact image_mem_map hu

end Wired

variable [c.Ready]

namespace Hub.Join

open Weak.Crossing (ray place)

variable {h : Hub s R} (j : h.Join)

def unchart (v : Plane) (x : Pt) := paramInv (Function.uncurry j.chart) 0 (v, x)

lemma wire : ∀ᶠ z in 𝓝 (0, 0), Wired j.chart j.unchart z := by
  obtain ⟨l, r⟩ := paramInv_spec j.chart_near le_top (h.stitch_inj j.chart_deriv)
  have f := j.chart_near.self_of_nhds.continuousAt
  filter_upwards [j.chart_near, (continuousAt_fst.prodMk f).eventually r, l.eventually_nhds]
    with z a b c
  exact ⟨a, b.1, (continuousAt_const.prodMk continuousAt_id).eventually c⟩

lemma center_wire : Wired j.chart j.unchart (0, 0) := j.wire.self_of_nhds

/-- Local chart configuration at a point in the crossing neighborhood. -/
structure Scope (v : Plane) (x : Pt) : Prop extends Wired j.chart j.unchart (v, x) where
  in_ : s.Inlet R (h.Q v)
  clear : j.chart v x ∈ s.clear
  early : j.chart v x 0 < (h.Q v).time
  mu : CAt ⊤ j.μ v
  line (r) : j.chart v (ray r) = (h.Q v).hit s.glass (j.time v + r)
  catches (r) : (h.Q v).hit s.glass (j.time v + r) = j.chart v x → x = ray r

lemma focus : Tendsto (Function.uncurry j.chart) (𝓝 (0, 0)) (𝓝 h.x) :=
  j.center ▸ j.center_wire.front.continuousAt

lemma ray_eq (r) : ray r = r • axis Pt 0 := by
  rw [axis0, ray, ray, place, place, X.cons_zero_zero, ← X.cons_smul]
  simp

@[fun_prop] lemma ray_cont : Continuous ray := by
  simp_rw [funext ray_eq]; fun_prop

lemma scope : ∀ᶠ z in 𝓝 (0, 0), j.Scope z.1 z.2 := by
  have ht : Tendsto (fun z : Plane × Pt => j.chart z.1 z.2 0) (𝓝 (0, 0)) (𝓝 h.τ) := by
    have e : h.x 0 = h.τ := h.p.fly_time _
    exact e ▸ (continuous_apply _).continuousAt.tendsto.comp j.focus
  have hr : Tendsto (fun z : Plane × Pt =>
      (z.1, ray (j.chart z.1 z.2 0 - j.time z.1))) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    apply continuousAt_fst.tendsto.prodMk_nhds
    have he := ht.sub (j.time_near.self_of_nhds.continuousAt.tendsto.comp continuousAt_fst)
    rw [j.time_zero, sub_self] at he
    simpa only [ray_zero] using! ray_cont.continuousAt.tendsto.comp he
  filter_upwards [j.wire, continuousAt_fst.eventually h.in_near,
    j.focus (isOpen_clear.mem_nhds h.send.stop), ht (Iio_mem_nhds h.interior.2),
    continuousAt_fst.eventually j.μ_near,
    continuousAt_fst.eventually j.line_in, hr.eventually j.wire]
    with z hw hi hc he hm hl hr
  refine ⟨hw, hi, hc, he, hm, hl, ?_⟩
  intro r er
  -- Even allowing hitting times outside our patch: the time
  -- coordinate forces the parameter r to be nearby!
  have e : j.chart z.1 z.2 0 - j.time z.1 = r := by
    rw [← er]
    simp [Port.hit, Sky.hit, event]
  rw [e] at hr
  rw [← hl] at er
  exact hw.eqn.symm.trans ((congrArg _ er.symm).trans hr.eqn)

variable {j} {v : Plane} {x : Pt}

lemma Scope.pass (k : j.Scope v x) :
    Route s (h.Q v) (j.chart v x 0) := ⟨k.in_.ne, h.rel.past k.in_ _ k.early.le⟩

lemma Scope.col (k : j.Scope v x)
    (he : (h.Q v).hit s.glass (j.chart v x 0) = j.chart v x) :
    x = ray (x 0) ∧
      fderiv ℝ (j.chart v) x (axis Pt 0) =
        ((h.Q v).l s.glass (j.chart v x 0) 0)⁻¹ • (h.Q v).l s.glass (j.chart v x 0) := by
  let r := j.chart v x 0 - j.time v
  have ea : j.time v + r = j.chart v x 0 := add_sub_cancel ..
  have er := k.catches r (by rw [ea]; exact he)
  refine ⟨by rw [er, ray_proj], ?_⟩
  have dr : HasDerivAt ray (axis Pt 0) r := by
    rw [funext ray_eq]
    simpa using (hasDerivAt_id' r).smul_const (axis Pt 0)
  have dc := (k.toWired.fr.differentiableAt (by simp)).hasFDerivAt
  have d₁ := dc.comp_hasDerivAt_of_eq r dr er
  have d₂ := k.pass.deriv_l.scomp_of_eq r ((hasDerivAt_id' r).const_add (j.time v)) ea.symm
  rw [one_smul] at d₂
  exact d₁.unique (d₂.congr_of_eventuallyEq (Eventually.of_forall k.line))

end Hub.Join
end Grip

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
