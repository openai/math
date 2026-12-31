module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Station
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.IncidentVelocity
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Making a tour (VV)

Paper III §§RX/RV. Driving both tours from solutions on the disk;
then for tour two, travel through the pieces with Euler receipts;
also patching the trajectory up to node F in split coordinates.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.VV
open Hyperfinite hiding Ang
open Set Cadence BufferedCylinder LaunchDepth WindingPlacement LaunchLabels LaunchLabels.Address
open Analysis.AsymptoticField.MovingDomain hiding disk
open SupplementaryPaths hiding Tour LaunchedMotion
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-! ## Static relabeling -/

section
variable [Scale] {Ω K : Set AsymptoticVector3} {P : AsymptoticVector3 → 𝓡}

section
variable [Params] [Day] [Act] [Address] [ArcOK]

theorem relabels {s d H z} (g : Bearing s d H z)
    (o : OpenRep Ω) (b : Range Ω) (k : K ⊆ active) :
    Relabel Ω K z.send where
  place := g.place.mono o b.sub
  onto := g.stays b
  fixed hx p := g.local_id (b.sub hx) (k p)

end

variable {r : AsymptoticVector3 → AsymptoticVector3}

/-- Volume preserving label change. To keep the same launch
momentum, it's enough to be the identity near the spin. -/
theorem Relabel.relaunch (h : Relabel Ω K r) {Y v}
    (f : MovingDomain.Launch Ω Y v (dz P)) (core : MovingDomain.Inside Ω K (WaveMatch.spin P)) :
    MovingDomain.Launch Ω (Y ∘ r) (v ∘ r) (dz P) := by
  apply (f.comp h.place h.onto.mapsTo).datum f.reg_m
  intro x hx
  have hr := h.onto.mapsTo hx
  rw [ccurl_pull (h.place.regAt hx) (f.reg_m.regAt (h.place.nhds hr))]
  change WaveMatch.spin P x = _ *ᵥ WaveMatch.spin P (r x)
  by_cases k : x ∈ K
  · have he := h.fixed hx k
    rw [jacobianWithin_congr he, jacobianWithin_id, he.eq_of_nhds,
      id_eq, Matrix.adjugate_one, Matrix.one_mulVec]
  · have j : r x ∉ K := fun c =>
      k ((h.onto.injOn hr hx (h.fixed hr c).eq_of_nhds) ▸ c)
    rw [core.eq_zero hx k, core.eq_zero hr j, Matrix.mulVec_zero]

theorem run {I s g Y v f} (m : SupplementaryPaths.LaunchedMotion I Ω K s g P Y v f)
    (h : Relabel Ω K r) :
    SupplementaryPaths.LaunchedMotion I Ω K s (g ∘ r) P (relabel r Y) v (relabel r f) ∧
      EqOn (aura Ω (relabel r Y)) (aura Ω Y) I := by
  let R : SupplementaryPaths.Motion := fun p => r p.2
  have G : MovingDomain.Move (I ×ˢ Ω) R := by
    refine Move.build (m.time.prod m.op)
      (h.place.reg.comp RegularOn.id.snd (fun _ hp => hp.2))
      (fun _ _ hx _ hy => h.place.inj hx.2 hy.2) (fun _ hp => h.place.vol _ hp.2)
  have a : MapsTo (MovingDomain.along R) (I ×ˢ Ω) (I ×ˢ Ω) :=
    fun _ hp => ⟨hp.1, h.onto.mapsTo hp.2⟩
  have d (p) (hp : p ∈ I ×ˢ Ω) : MovingDomain.dot R p = 0 := by
    have hr := h.place.regAt hp.2
    exact ((hr.cdat _).comp (HasRegularDerivAlongAt.id (x := p) (v := (1, 0))).snd).eqn.trans
      (dirDerivWithin_zero_dir ..)
  have dy := MovingDomain.dot_relabel G a d m.euler.move.isOpen m.euler.move.reg
  constructor
  · refine ⟨m.time, m.start, m.op, m.inset, ?_, fun _ hp => m.size _ (a hp),
      fun _ hx => m.anchor (h.onto.mapsTo hx), ?_⟩
    · apply Euler.comp G a d m.euler.inset _ m.euler
      intro t _ x hx
      exact ⟨x, hx, (h.fixed (m.inset.sub hx.2) hx.2).eq_of_nhds⟩
    · exact (h.relaunch m.launch m.spin_inside).congr (fun _ _ => rfl)
        (fun _ hx => dy ⟨m.start, hx⟩) (fun _ _ => rfl)
  · intro t ht
    have vv := m.euler.velocity_prod ht
    have g := vv.place.glow_comp h.place h.onto.mapsTo vv.reg
      (fun _ hx _ => h.onto.surjOn hx)
    exact Eq.trans ((vv.place.comp h.place h.onto.mapsTo).glow_congr
      (fun _ _ => rfl) (fun _ hx => dy ⟨ht, hx⟩)) g

end

/-! ## Tire prices from an estate -/

section
open LayerMatching
variable [Scale]

/-- The solution estimates displacement in stretched coordinates
(last component multiplied by depth cubed). Here we undo it. -/
theorem unscale {E : Estate} {P M : ℝ} {q} (j : E.Jet (E.offset q) (M / E.d))
    {t x} (h : (t, x) ∈ E.dom) (m : M ≤ P) (d : 0 < E.d) (pos : 0 < P)
    {W : Set AsymptoticVector3} (s : MapsTo (fun v => (0, v)) W E.dirs) :
    JetBound W (fun x => hor (MovingDomain.freeze q t x - x)) x (P / E.d) ∧
    JetBound W (fun x => MovingDomain.freeze q t x 2 - x 2) x (P / E.d ^ 4) := by
  have j := ((j _ h).right s).mono (div_le_div_of_nonneg_right m d.le)
  constructor
  · have eq (x) : hor (E.offset q (t, x)) = hor (MovingDomain.freeze q t x - x) := by
      ext k
      fin_cases k <;> simp [Estate.offset, Estate.stretch,
        Matrix.mulVec_diagonal, MovingDomain.freeze]
    simpa only [eq] using CJet.hor j
  · have eq (x) :
        (Geo.rod E.d ^ 3)⁻¹ * E.offset q (t, x) 2 = MovingDomain.freeze q t x 2 - x 2 := by
      rw [Estate.offset, Estate.stretch, Matrix.mulVec_diagonal]
      exact inv_mul_cancel_left₀ (pow_ne_zero _ (Geo.rod_ne _)) _
    rw [← funext eq]
    refine ((JetBound.const _).mul (j.apply 2)).mono ?_
    trop [d, pos, Geo.norm_rod d]

/-- Push the pre-velocity using pure coordinates. -/
theorem push {E : Estate} (s : E.OK) {P : ℝ} (pos : 0 < P)
    {π h M} (k : E.Kept π h) (tr : E.Trim h M) (m : M ≤ P)
    {t} (ht : t ∈ E.U) :
    let w := MovingDomain.freeze (MovingDomain.put2 E.dom E.S h.w) t
    Regular w ∧
      (∀ x, ‖w x‖ ≤ P / E.d ^ 2) ∧
      Function.support w ⊆ MovingDomain.freeze E.S t '' E.K := by
  have f := (s.move.place t).toIsChange
  have o : MovingDomain.fibre E.dom t = E.Ω := MovingDomain.fibre_prod_of_mem ht _
  have r := k.reg.freeze t
  rw [show MovingDomain.freeze (MovingDomain.put2 E.dom E.S h.w) t =
    MovingDomain.put (MovingDomain.fibre E.dom t)
      (MovingDomain.freeze E.S t) (MovingDomain.freeze h.w t) from rfl]
  rw [o] at f r ⊢
  have i : MovingDomain.Inside E.Ω E.K (MovingDomain.freeze h.w t) :=
    fun _ hx nz => (k.inside ⟨ht, hx⟩ nz).2
  refine ⟨f.regular_put s.inset r i, MovingDomain.put_norm_le
    (by positivity) ?_, (f.inside_put i).support⟩
  exact fun _ hy => (tr.w _ ⟨ht, hy⟩).norm.trans (div_le_div_of_nonneg_right m (sq_nonneg _))

variable [a : Params] [Day] [Hall] [Act] [Address] [Encore] [LaunchDepth.Cabinet] [Separated a]
variable {K : Set AsymptoticVector3} {H p : ℝ} {i : ℕ} {I : Set 𝓡}

theorem rolls {B} {Y : Pose B} (r : Run) :
    let E := Studio.two.make K H p i I
    ∀ {π h}, E.Blue t2 i gate₂ H (Studio.two.j i) →
      K ⊆ active → E.Kept π h → (∀ x ∈ disk, ‖π x‖ ≤ r.fare) →
      (∀ β, ∃ φ, E.Pose φ h (Y β)) → Rolls r.P H I i Y := by
  intro E π h b c k f pose
  have tr := k.trim (by cases r <;> exact Real.one_le_exp_iff.mpr (a.B_pos _).le) f
  have m : r.fare * Real.exp (20 * E.g) ≤ r.P := by
    rw [b.g]
    cases r <;> simp only [Run.fare, Run.P, ← Real.exp_add] <;>
      apply Real.exp_le_exp.mpr <;> separate
  have hp : Real.exp (a.B 302) ≤ r.P := by
    cases r <;> apply Real.exp_le_exp.mpr <;> separate
  have pos := (Real.exp_pos _).trans_le hp
  have d : 0 < E.d := (Real.exp_pos _).trans b.ok.depth
  have dirs : MapsTo (fun v => (0, v)) (window H⁻¹ (r.P * E.d ^ 2)⁻¹) E.dirs := by
    rw [b.dirs]
    intro v hv
    refine ⟨norm_zero.trans_le (Real.exp_pos _).le, window_mono le_rfl ?_ hv⟩
    exact inv_anti₀ ((sq_pos_of_pos d).trans_le b.lower) (by trop [d, pos, hp, b.upper])
  have w {t} := VV.push b.ok pos k tr m (t := t)
  have core : E.K ⊆ disk ∩ active := subset_inter b.ok.inset.sub c
  constructor
  · intro β t ht
    obtain ⟨_, ps⟩ := pose β
    exact (ps.euler.velocity_prod ht).place
  refine ⟨h.Q, h.rev, MovingDomain.put2 E.dom E.S h.w, {
    passive := ?_
    q_reg := k.move.reg
    q_map {t} ht x hp := (k.q (show (t, x) ∈ E.dom from ⟨ht, hp⟩)).2
    inv_map {t} ht x hp := (k.back (show (t, x) ∈ E.dom from ⟨ht, hp⟩)).2
    inverse := k.inv
    slides ht _ hp := unscale tr.q ⟨ht, hp⟩ m d pos dirs
    inv_slides ht _ hp := unscale tr.rev ⟨ht, hp⟩ m d pos dirs
    launch hp := k.start _ hp
    ode ht hp := k.ode ⟨ht, hp⟩
    w_regular ht := (w ht).1
    w_cost ht := (w ht).2.1
    support ht ne := image_mono core ((w ht).2.2 ne)
  }⟩
  intro β _ _ ht hp off
  obtain ⟨_, ps⟩ := pose β
  exact ps.passive ⟨⟨ht, hp⟩, fun h => off (c h.2)⟩

end

/-! ## Matching on the overlap and in replay -/

section
open WaveMatch hiding Address
variable [Scale] [Params] [Day] [Hall] [Act] [Encore]

variable [Address] [LaunchDepth.Cabinet]

theorem matched [Ready₂] {i}
    (e : Tested t2 R₂ gate₂ (disk ∩ active)) (hi : i < t2.m)
    {B} {Y Y' : Pose B}
    (fits : ∀ β, ∃ π K K',
      Pattern (disk ∩ active) (R₂ (i + 1)) π ∧
      Hop t2 i (Track.pairBand t2 i) disk K gate₂ π (Y β) ∧
      Hop t2 (i + 1) (Track.shortBand t2 (i + 1)) disk K' gate₂ π (Y' β)) :
    Matched i Y Y' := by
  have g : t2.gate (i + 1) ∈ gateOverlap i := Cadence.collar_self
  constructor
  · intro β x x' hx hx' h t ht
    obtain ⟨_, _, _, q, a, b⟩ := fits β
    have p := q.holds.mono inter_subset_left
    have m := (a.neighbor b e hi q p p ht).1
    -- Pair band is a thickened interval, nonempty; gate is its right end before thickening.
    obtain ⟨_, ⟨l, r⟩, _⟩ := a.start
    have gate : t2.gate (i + 1) ∈ (Track.pairBand t2) i :=
      ⟨_, right_mem_Icc.mpr (l.trans r), g⟩
    exact m.drift (a.traj hx) (b.traj hx') h (a.size _ ⟨gate, hx⟩)
  · intro β x hx hr
    obtain ⟨_, _, _, q, a, b⟩ := fits β
    have p := q.holds.mono inter_subset_left
    have m := (a.neighbor b e hi q p p g).1
    have pos : 0 < R₂ (i + 1) := (Real.exp_pos _).trans_le q.deep
    obtain ⟨k, _, strip, j⟩ := hr hx (by rw [sub_self, norm_zero]; positivity)
    refine m.trajectory k strip (a.traj hx) (b.traj hx) ((a.anchor hx).trans ?_)
      ((b.anchor hx).trans j.symm)
    rw [via, j]
    exact (Ready₂.route.step hi hx).symm

theorem replay {i} (e : Tested t2 R₂ gate₂ (disk ∩ active)) (hi : i ≤ t2.m)
    {P Y Z Ω K K' r}
    (q : Pattern (disk ∩ active) (R₂ i) P) (p : Holds Ω P)
    (a : Hop t2 i (Track.shortBand t2 i) disk K gate₂ P Y)
    (b : Hop t2 i (Track.shortBand t2 i) Ω K' (fun j => gate₂ j ∘ r) P Z)
    (h : MapsTo r Ω disk) (f : EqOn r id (Ω ∩ active)) :
    EqOn Z (relabel r Y) (Track.shortBand t2 i ×ˢ Ω) := by
  have meet : EqOn (gate₂ i) (gate₂ i ∘ r) (Function.support (spin P)) :=
    fun _ x => congrArg (gate₂ i) (f ⟨p x, (q.holds x).2⟩).symm
  obtain ⟨_, g⟩ := a.replay_anchor e (.inl ⟨hi, Subset.rfl⟩)
    (Track.ord_shortBand t2 _) b q (q.holds.mono inter_subset_left) p meet
  exact fun _ x => (g _ x.1 _ (h x.2) _ x.2 rfl).symm

end

public section
theorem harness :
    WStep (Ready₂ ArcOK) (: Harness) := by
  filter_upwards [eventually_isSeparated] with a ha
  intros
  exact ⟨relabels, run, fun r => rolls r, matched, replay⟩
end

/-! ## Joining up the launch -/

open VR

section
variable [Scale] [Params] [Act]

variable [Day] [Hall] [Encore]

public section
variable [GridOK] [Routes] [Cadence.Calendar]

theorem route_ok : route.OK encoreW 1 :=
  Roll.ok₂ GridOK.v.lt.le

theorem station_patch :
    Ports.hours ∩ (Track.suffixBand t2) nodeV ⊆ route.patch 0 nodeV := by
  intro x hx
  refine Roll.mem_patch (r := route) (j := route.k) ?_ hx.2
  rw [Roll.station]
  exact ⟨hx.1, route_ok.enter le_rfl le_rfl hx.2⟩
end

variable [Address]

public theorem Rides.rotor {B H} {Y : ℕ → Pose B} {T t}
    (r : Rides .second H Y T t) {i} (hi : i ≤ nodeV) :
    Bearing .second (R₂ i) H (t.rotor i) := by
  rcases hi.eq_or_lt with rfl | h
  · rw [Tour.rotor_tail]; exact r.tail
  · rw [Tour.rotor_leg _ h]; exact r.bearing ⟨Nat.zero_le _, h.le⟩

namespace Carriage
variable [LaunchDepth.Cabinet] {c : Carriage} {t : Tour}

abbrev view (c : Carriage) (t : Tour) (β : Ang) (i : ℕ) :=
  relabel (t.rotor i).send (seat (c.piece i) β)

variable {H} (f : c.Fit H) (r : Rides .second H (seat ∘ c.localY) c.bias t)
include f r

theorem at_station (β) :
    EqOn (c.view t β nodeV) (relabel (t.leg nodeV).send (seat (c.localY nodeV) β))
      (Track.shortBand t2 nodeV ×ˢ c.Ω) := by
  rintro ⟨s, p⟩ ⟨hs, hp⟩
  unfold view
  rw [piece_station, Tour.rotor_tail]
  have hx := (r.tail.stays f.range).mapsTo hp
  refine (f.meet β (show (s, t.tail.send p) ∈ _ from ⟨hs, hx⟩)).trans ?_
  exact congrArg (fun x => seat (c.localY nodeV) β (s, x)) (r.tail_shift (f.range.sub hp))

theorem at_short (β) {i} (hi : i ≤ nodeV) :
    EqOn (c.view t β i) (relabel (t.leg i).send (seat (c.localY i) β))
      (Track.shortBand t2 i ×ˢ c.Ω) := by
  rcases hi.eq_or_lt with rfl | h
  · exact at_station f r β
  unfold view
  rw [piece_leg _ h, Tour.rotor_leg _ h]
  exact fun _ _ => rfl

theorem depart {i} (hi : i ≤ nodeV) :
    EqOn (c.anchor i ∘ (t.rotor i).send) (t.depart i) c.Ω := by
  rcases hi.eq_or_lt with rfl | h
  · rw [anchor_station, Tour.rotor_tail]
    exact fun _ hp => congrArg (gate₂ nodeV) (r.tail_shift (f.range.sub hp))
  rw [anchor_leg _ h, Tour.rotor_leg _ h]
  exact fun _ _ => rfl

variable [GridOK] [Routes] [Cadence.Calendar]

theorem matched (β) : route.MatchFrom c.Ω (c.view t β) 0 := by
  intro i a h s hs p hp
  have hj : s ∈ (Track.shortBand t2) (i + 1) := route_ok.collar_short h hs
  rw [at_short f r β h ⟨hj, hp⟩, view, piece_leg _ h, Tour.rotor_leg _ h]
  exact r.seam a h s hs β (f.range.sub hp)

theorem rollsOut : c.RollsOut t where
  tour := ⟨_, f, r⟩
  stays hi := (r.rotor hi).stays f.range
  here hi _ hx := (r.rotor hi).holds ⟨f.range.sub hx.1, hx.2⟩
  patch {i j} a b := by
    rintro ⟨s, p, β⟩ ⟨hs, hp, -⟩
    exact route_ok.join_patch ((matched f r β).mono (Nat.zero_le i)) a b
      (show (s, p) ∈ _ from ⟨hs, hp⟩)
  look_through {s} h p hp β := by
    have e := route_ok.join_patch (matched f r β) (Nat.zero_le nodeV) le_rfl
      (show (s, p) ∈ _ from ⟨station_patch h, hp⟩)
    refine e.trans ?_
    rw [view, piece_station, Tour.rotor_tail]
    rfl

variable [Repinning.Base] [Harness]

theorem travel {K P x β} (a : c.Plays K P x β) : c.Travel K P x β t := by
  have leg {i} (hi : i ≤ nodeV) :=
    Harness.run (a.cast.piece route_ok hi)
      (Harness.relabels (r.rotor hi) f.op f.range a.core)
  have m := matched f r β
  refine ⟨⟨a.cast.holds, a.cast.wake, a.cast.late,
    fun hi => route_ok.tour hi a.cast.wake ?_ (m.mono (Nat.zero_le _)),
    route_ok.sync m⟩, ⟨_, _, route_ok⟩, ?_⟩
  · intro _ _ hj
    have b := (leg hj).1
    exact { b with anchor := b.anchor.trans (depart f r hj) }
  · intro i j h k
    refine EqOn.trans ?_ ((leg k).2.mono Roll.patch_piece)
    exact (leg k).1.aura_eqOn Roll.patch_piece (route.open_patch _ _).isOpen
      (route_ok.join_patch (m.mono (Nat.zero_le _)) h k)

end Carriage
end

public theorem bridge :
    WStep (GridOK Routes Cadence.Calendar Guide Harness Repinning.Base) (: VV.Bridge) := by
  filter_upwards
  intros
  constructor
  · intro c H f
    obtain ⟨t, r⟩ := Guide.make f.drive f.bias
    exact ⟨t, Carriage.rollsOut f r⟩
  · intro c t K P x β go
    obtain ⟨_, f, r⟩ := go.tour
    exact Carriage.travel f r

/-! ## Spreading the spot to the true trajectory -/

open Carriage LayerGeneration View
variable [Scale] [k : Params] [Day] [Hall] [Act] [Encore] [GridOK] [Routes] [Cadence.Calendar]

abbrev front := Track.screen t2 0 ∩ (Track.toGate t2) nodeF

omit [GridOK] [Routes] [Cadence.Calendar] in
theorem front_open : IsOpen front :=
  ((Track.open_screen t2 _).inter (Track.open_toGate t2 _)).isOpen

theorem front_start : t2.launch ∈ front ∩ route.patch 0 0 := by
  rw [← GridOK.timed₂.laws.start_zero, Roll.self]
  have a := route_ok.start_short (Nat.zero_le _)
  have b := route_ok.start_piece (Nat.zero_le _)
  rw [route_ok.route.short (Nat.zero_le _)] at a
  exact ⟨⟨route_ok.piece_screen b,
    route_ok.route.to_mono (Nat.zero_le _) GridOK.f.lt.le a.2⟩, b⟩

theorem front_gate : t2.gate nodeF ∈ front ∩ route.patch 0 nodeF := by
  have i := GridOK.fv.le
  have p := route_ok.collar_patch (j := 0) i Cadence.collar_self
  exact ⟨⟨route_ok.patch_screen (Nat.zero_le _) i p, ⟨_, le_refl _, Cadence.collar_self⟩⟩, p⟩

theorem front_cover : front ⊆ ⋃ i : Iic nodeF, route.patch 0 i := by
  intro u h
  obtain ⟨i, _, iv, hu⟩ := route_ok.cover (Nat.zero_le _) h.1
  suffices i ≤ nodeF from mem_iUnion.mpr ⟨⟨_, this⟩, hu⟩
  by_contra! bad
  exact (Routes.routes₂.disjoint bad (route_ok.le_m iv)).notMem_of_mem_left h.2
    (Roll.patch_suffix (r := route) (GridOK.f.pos.trans bad) hu)

variable [Address] [LaunchDepth.Cabinet] [Ready₂]
open Ticket

variable [LayerGeneration.Ticket] {c : Carriage} {t : Tour} {s q}
  (a : c.RollsOut t) (b : c.Spotted s q) {p} (hp : p ∈ c.Ω)

/-- Recover disk coordinates. -/
def spots (c : Carriage) (t : Tour) (p : AsymptoticVector3) (u : 𝓡) : AsymptoticVector3 :=
  Function.invFunOn (S₂ 0 u) disk ((c.movie t).Y (u, p, 0))

include a b hp

theorem through {i u} (hi : i ≤ nodeF) (hu : u ∈ route.patch 0 i) :
    spots c t p u = q i 0 (u, (t.rotor i).send p) ∧ spots c t p u ∈ disk ∧
      S₂ 0 u (spots c t p u) = (c.movie t).Y (u, p, 0) := by
  have v := hi.trans_lt GridOK.fv
  have time := (Roll.leg (r := route) v).subset (Roll.patch_piece hu)
  have sync : S₂ 0 u = S₂ i u :=
    funext fun _ => congrFun (route_ok.play_patch (Nat.zero_le _) v.le hu).1 _
  obtain ⟨d, e⟩ := (b.spot hi 0).at' time ((a.stays v.le).mapsTo hp)
  have pos : (c.movie t).Y (u, p, 0) = S₂ i u (q i 0 (u, (t.rotor i).send p)) := by
    rw [movie, a.patch (Nat.zero_le i) v.le ⟨hu, hp, trivial⟩, piece_leg _ v]
    exact e
  have chart := (Ready₂.route.pairPane (hi.trans_lt GridOK.f.lt)).at' time
  rw [spots, sync, pos, chart.inj.leftInvOn_invFunOn d]
  exact ⟨rfl, d, rfl⟩

theorem found {u} (hu : u ∈ front) :
    spots c t p u ∈ disk ∧ S₂ 0 u (spots c t p u) = (c.movie t).Y (u, p, 0) := by
  obtain ⟨i, ui⟩ := mem_iUnion.mp (front_cover hu)
  exact (through a b hp i.2 ui).2

theorem found_reg : RegularOn (spots c t p) front := by
  refine (regularOn_iUnion (fun i : Iic nodeF => route.open_patch 0 i) ?_).mono front_cover
  intro i
  have hi := (mem_Iic.mp i.2).trans_lt GridOK.fv
  exact ((b.spot i.2 0).reg.comp (.prod .id (.const _))
    (fun _ h => ⟨(Roll.leg (r := route) hi).subset (Roll.patch_piece h),
      (a.stays hi.le).mapsTo hp⟩)).congr (fun _ h => (through a b hp i.2 h).1)

open ChamberPackets.Entry
variable [Premiere] [Seat] [View] [View.Scene]

def splitTraj (c : Carriage) (t : Tour) (p : AsymptoticVector3) : 𝓡 → AsymptoticVector3 :=
  Ticket.hat ∘ spots c t p

omit [View] [View.Scene] in
theorem split_reg : RegularOn (splitTraj c t p) front :=
  Seat.reg.comp (found_reg a b hp) (fun _ h => (found a b hp h).1)

theorem split_found {u} (hu : u ∈ front) :
    splitTraj c t p u ∈ S.A ∧ S.T u (splitTraj c t p u) = (c.movie t).Y (u, p, 0) := by
  obtain ⟨d, e⟩ := found a b hp hu
  exact ⟨View.Scene.hat_mem d, (View.Scene.pose u d).trans e⟩

omit a b hp [Ready₂] [Premiere] [Seat] in
theorem front_contains : S.I ⊆ front :=
  ((Track.ord_screen t2 _).inter (Track.ord_toGate t2 _)).out
    (View.Scene.s.symm ▸ front_start.1) (View.Scene.f.symm ▸ front_gate.1)

theorem split_collar : S.Collar (RegularOn (splitTraj c t p)) := by
  obtain ⟨_, _, l, r, i⟩ := widen_Icc front_open View.Scene.stove.lt.le front_contains
  exact ⟨_, _, Icc_subset_Ioo l r, (split_reg a b hp).mono i⟩

/-- The chart derivative reads just the self-vorticity contribution;
cancel the pure velocity using the chart ODE. -/
theorem split_ode (F : Fire) {u} (hu : u ∈ S.I)
    (dy : HasDerivAt (fun v => (c.movie t).Y (v, p, 0))
      (S.v F u ((c.movie t).Y (u, p, 0))) u) :
    let x := splitTraj c t p u
    jacobianWithin univ (S.T u) x *ᵥ dirDerivWithin univ 1 (splitTraj c t p) u =
      NearlyInternal.cBs (F.w u) (S.T u x) := by
  intro x
  have nh := front_open.mem_nhds (front_contains hu)
  obtain ⟨hx, pos⟩ := split_found a b hp (front_contains hu)
  have xd : x ∈ S.D := View.Scene.stove.sub hx
  have r := (split_reg a b hp).regAt nh
  have g : RegularAt (Function.uncurry S.T) (u, x) :=
    View.Scene.reg.regAt ((isOpen_univ.prod View.Scene.stove.isOpen).mem_nhds ⟨trivial, xd⟩)
  have one := (hasDerivAt_dirDerivWithin_left g.diff).unique (View.Scene.ode u xd)
  rw [← pos] at dy
  have chain := hasDerivAt_dirDerivWithin_comp (f := fun v => (v, splitTraj c t p v)) g.diff
    ((hasDerivAt_id' u).prodMk (hasDerivAt_dirDerivWithin r.diff))
  have both := chain.unique (dy.congr_of_eventuallyEq
    (Filter.eventually_of_mem nh (fun _ h => (split_found a b hp h).2)))
  rw [MovingDomain.dirDerivWithin_split g, one] at both
  exact add_left_cancel both

variable (stream : AsymptoticVector3 × Ang → 𝓡)

omit [Premiere] [Seat] in
/-- At F: actual horizontal coordinates of the path. Initial:
longitude coordinate of the original label — here it's
crucial we start the tour with just a horizontal shift. -/
theorem reads :
    (stage q t stream).sample p =
      ![splitTraj c t p S.f 0, splitTraj c t p S.f 1, splitTraj c t p S.s 2] := by
  rw [View.Scene.s, View.Scene.f]
  unfold splitTraj
  simp only [Function.comp_apply]
  rw [(through a b hp le_rfl front_gate.2).1, Tour.rotor_leg _ GridOK.fv,
    (through a b hp (Nat.zero_le _) front_start.2).1]
  have launch := b.start 0 ((a.stays (Nat.zero_le _)).mapsTo hp)
  change q 0 0 _ = _ at launch
  have push : (t.rotor 0).send p 2 = p 2 := by
    obtain ⟨_, _, r⟩ := a.tour
    rw [Tour.rotor_leg _ GridOK.v.pos, show (0:ℕ) = Run.second.start from rfl, r.start]
    exact add_zero _
  rw [launch, axial_hat, id_eq, push]
  let r := (t.leg nodeF).send p
  let z := hat (findSpot q (r, 0))
  let L := stage q t stream
  have lon : L.origin p + L.residual (p, 0) = hor z := by
    change (Ticket.L _ *ᵥ _ + (_ + _)) + (hor z - hor (hat p) - _) = _
    rw [hor_hat p, ← add_assoc, sub_sub, add_sub_cancel]
  change mk3 (L.origin p + L.residual (p, 0)) _ = _
  rw [lon]
  rfl

omit b [Ready₂] [GridOK] [Routes] [Cadence.Calendar] in
theorem sample_warm
    (focus : (stage q t stream).Focus s c.Ω)
    (g : ‖(stage q t stream).origin p - hor (hat p)‖ < ‖w‖) :
    (stage q t stream).sample p ∈ S.A := by
  obtain ⟨_, f, _⟩ := a.tour
  let l := stage q t stream
  have small : ‖l.residual (p, 0)‖ ≤ 1 :=
    (focus.bound _ hp).trans (inv_le_one_of_one_le₀ (Real.one_le_exp (k.B_pos _).le))
  rw [← add_sub_cancel (hat p) (l.sample p)]
  apply View.Scene.warm (f.range.sub hp)
  · rw [map_sub, VR.Stage.sample, hor_mk3, add_sub_right_comm]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt g (small.trans_lt
      (by rw [Seat.w_norm, Real.one_lt_exp_iff]; exact half_pos (k.B_pos _))))
  · change ‖(p 2 + off) - (p 2 + off)‖ < _
    rw [sub_self, norm_zero, Seat.per_norm]
    positivity

omit hp in
public theorem sees_of_focus
    (focus : (stage q t stream).Focus s c.Ω)
    (origin : ∀ p ∈ c.Ω, ‖(stage q t stream).origin p - hor (hat p)‖ < ‖w‖) :
    c.Sees s t (stage q t stream) where
  focus := focus
  origin := origin _
  position hu hp := ⟨_, split_found a b hp (front_contains hu)⟩
  path hp F := by
    intro y dy
    exact ⟨sample_warm a hp stream focus (origin _ hp),
      _, split_collar a b hp,
      fun _ hu => (split_found a b hp (front_contains hu)).1,
      fun _ hu => split_ode a b hp F hu (dy _ hu),
      (split_found a b hp (front_contains (right_mem_Icc.mpr View.Scene.stove.lt.le))).2.symm,
      reads a b hp stream⟩

end PressureFeedback.VV

end

end OAI.MathematicalPhysics.NavierStokes
