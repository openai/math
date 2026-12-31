module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED.Blue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Fitting the engines to the momentum table

For pure lanes the square is zero or cheap enough to use null
polarizations and charge the difference. For mixed lanes square
controls the offshell inversion. Control must hold *through
probes*. We get pure-lane key prices uniform per label. Mixed-lane
key prices need only be uniform on the probe hood.

Also handles parameter probes of mixed inversion. Here key prices
must also be uniform across these probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {c : Chance} {q : Place}

/-! ## Complexifying the table -/

namespace Motor

variable (m : Motor c)

theorem B_eq : m.B q = c.gain m.side m.p q := by
  exact (Pit.map_gain (algebraMap K KC) (Geo.frame (c.gp q) m.side) (m.p q)).symm

theorem boost_eq (i) : ((m.G q).u *ᵥ m.P q) i =
    (((c.gp q)⁻¹ *ᵥ m.p q) i : KC) :=
  ((algebraMap K KC).map_mulVec _ _ _).symm

theorem sq_eq : SW.sq (m.G q).u (m.P q) = (c.square m.p q : KC) := by
  simp_rw [Chance.square, SW.sq, dotProduct, m.boost_eq]
  simp [Motor.P, KC.ofK_sum]

theorem size {p} (h : Price p (m.p q)) : Price p (m.P q) :=
  fun i => (h i).ofK

theorem key_exact {p} (t : c.RigBase m.side m.p p q) :
    ExactPrice p (m.B q) := m.B_eq ▸ t.gain.ofK

theorem direction {p} (t : c.RigBase m.side m.p p q) :
    Price 0 (m.normed q) :=
  ((m.key_exact t).low.inv.smul (m.size t.price)).mono (neg_add_cancel p).ge

theorem offset_eq (mood : m.resonates = true) (bk : m.B q ≠ 0) :
    m.P q - m.Q q =
      (EE.half * (m.B q)⁻¹ * (c.square m.p q : KC)) •
        ((m.G q).g *ᵥ Pit.back (m.G q).E) := by
  have s : m.B q ^ 2 * SW.sq (m.G q).u (m.normed q) = (c.square m.p q : KC) := by
    rw [← m.sq_eq]
    simpa only [one_mul] using! Pit.square_normalized bk (m.G q).u 1
  have k : m.B q • Pit.normalized (m.G q).E (m.P q) = m.P q :=
    smul_inv_smul₀ bk _
  rw [Q, ite_eq_left mood, Pit.nullify, smul_sub, k, sub_sub_cancel, smul_smul, ← s]
  congr 1
  change m.B q * (EE.half * SW.sq _ (m.normed q)) = _
  field_simp

end Motor

/-! ## Engine over the rock -/

private theorem map_stratum {g : Place → Matrix (Fin 4) (Fin 4) K} (h : c.Stratum g) :
    c.Stratum (fun x => (g x).map KC.ofK) where
  price hz i j := (h.price hz i j).ofK
  wide hz _ a v := by
    apply arc_pi_iff.mpr
    intro i
    apply arc_pi_iff.mpr
    intro j
    exact (arc_pi_iff.mp (arc_pi_iff.mp (h.wide hz a v) i) j).ofK
  lifts := .pi (fun i => .pi (fun j => ((h.lifts.apply i).apply j).ofK))
  deck hz d := congrArg (·.map KC.ofK) (h.deck hz d)

private theorem stratum_glide [ArcTheory] {g : Place → KM} (h : c.Stratum g) (r : q ∈ c.rock)
    (i) : Pit.Glide q (c.velocity i) (-0.032 * c.ω) g := by
  have w : HolAt g q := ⟨_, (h.wide r).mono (Chance.Rock.disc_floorBox c q)⟩
  exact ⟨h.price r, w.hasDifZ _,
    (price_difZ (h.wide r) (fun _ hx => h.price (c.floorBox_rock r hx))
      (c.floorBox_line (c.mem_floorBox q) i)).mono (by eprice [c.y.pos])⟩

private theorem stratum_ground [ArcTheory] (h : c.Rock) (r : q ∈ c.rock)
    {Λp} (a : Price 0 Λp) :
    Bare.Ground 0 (0.00001 * c.ω) Λp (c.volume q) (c.spot q) := by
  have g := h.ground r (a.mono (by eprice [c.y.pos]))
  exact ⟨g.nonneg, g.metric, a.mono (by eprice [c.y.pos]), g.vol,
    ⟨g.jet.zero, g.jet.one.mono (by eprice [c.y.pos]), g.jet.two.mono (by eprice [c.y.pos])⟩,
    g.inv⟩

namespace Motor

/-- Cheap enough square for pure; or key square for mixed. -/
structure Rank (m : Motor c) (q : Place) (p : ℝ) : Prop extends c.RigBase m.side m.p p q where
  lo : -m.ν - 0.0001 * c.ω ≤ p

structure Solo (m : Motor c) (q : Place) (p r : ℝ) : Prop extends m.Rank q p where
  square : Price (p - 0.002 * c.ω) (c.square m.p q)
  hi : p ≤ -m.ν + 0.0001 * c.ω
  clock : ExactPrice r (m.τ q)
  tlo : -m.ν - 0.0001 * c.ω ≤ r
  thi : r ≤ -m.ν + 0.0001 * c.ω
  fine (i) : Price (p - 0.03 * c.ω) (c.dp i m.p q)

structure Cross (m : Motor c) (q : Place) (p s : ℝ) : Prop extends m.Rank q p where
  square : ExactPrice s (c.square m.p q)
  virtual : s ≤ -m.ν - 0.98 * c.ω

structure Floor (m : Motor c) (q : Place) : Prop where
  rock : c.Rock
  here : q ∈ c.rock
  hol : HolAt m.p q
  Λ : Price 0 m.Λ

variable [ArcTheory] [Geo.MeridianTheory] {m : Motor c} {p s : ℝ}

theorem Rank.base (t : m.Rank q p) (h : m.Floor q)
    (sq : m.resonates = true → Price (p - 0.002 * c.ω) (c.square m.p q))
    (dp : m.resonates = true → ∀ i, Price (p - 0.03 * c.ω) (c.dp i m.p q)) :
    m.BaseAt q := by
  have e := h.rock
  have z := h.here
  have g := m.key_exact t.toRigBase
  have frame := (map_stratum (e.frame m.side)).price z
  exact {
    gram := Pit.gram_frame (e.close z) _
    vol := fun ne => ((e.metric z).isUnit_det.ne_zero) <| by
      rw [← neg_eq_zero, ← e.volume_sq z]
      change c.volume q = 0 at ne
      simp [ne]
    back := g.low.ne_zero
    pos := pos c
    high := by unfold ν; split; · linarith only [big c, pos c]
               · exact le_rfl
    hol := h.hol
    ground := stratum_ground e z h.Λ
    ivol := e.vol_inv.price z
    frame := frame
    size := (m.size t.price).mono t.lo
    direction := m.direction t.toRigBase
    offset := by
      by_cases k : m.resonates = true
      · rw [offset_eq m k g.low.ne_zero]
        exact (((Pit.price_half.mul g.low.inv).mul (sq k).ofK).smul
          ((e.met.price z).mulVec (Pit.price_back frame))).mono (by linarith)
      · rw [Q, ite_eq_right k, sub_self]
        exact .zero
    force i := by
      unfold bend
      split
      · rename_i k
        exact (dp k i).mono (by linarith only [t.lo, pos c])
      · exact (t.dp i).mono (by split <;> linarith only [t.lo, pos c]) }

theorem Cross.mixed (t : m.Cross q p s) (h : m.Floor q)
    (mood : m.resonates = false) : m.MixedAt q where
  toBaseAt := t.base h (by simp [mood]) (by simp [mood])
  mode := mood
  transverse := m.sq_eq ▸ t.square.low.ofK.mono t.virtual

theorem Solo.solo (t : m.Solo q p s) (h : m.Floor q)
    (mood : m.resonates = true) : m.PureAt q where
  toBaseAt := t.base h (fun _ => t.square) (fun _ => t.fine)
  mode := mood
  momentum := (m.key_exact t.toRigBase).low.mono t.hi
  time := t.clock.price.mono t.tlo
  fast := t.clock.low.mono t.thi
  g := stratum_glide h.rock.met h.here
  E := stratum_glide (map_stratum (h.rock.frame _)) h.here

end Motor

variable {f : Gateway} {T : Type} {ℓ : f.register.Label} {Λp : KC}

theorem stage (b : f.c.Bed q.2.1) (a : Cell f.road ℓ q) : f.RigStage ℓ q :=
  ⟨by rw [mul_comm]; exact b.price, a⟩

theorem radial_rock (h : Price (0.270 * c.ω) q.2.1) : q ∈ c.rock :=
  h.mono (by eprice [c.y.pos])

namespace Venue

variable {R : Type} {s : Venue f T} {m : T → Motor f.c} {t : T}

theorem Live.stage (h : s.Live t q) : f.RigStage (s.label t) q :=
  ED.stage h.bed h.cell

theorem Live.rock (h : s.Live t q) : q ∈ f.c.rock := radial_rock h.stage.radial

variable [Reps T R]

theorem rock_vis {V B : Type} [Reps V B] [Arcs V] [Prices V]
    {g : Place → V} (h : f.c.Stratum g)
    (k : ∀ a b z, g (a, z) = g (b, z)) : s.mesh.Vis (fun _ => g) :=
  vis (fun _ _ a => (h.wide a.rock).mono fun _ hz =>
      ⟨trivial, Road.cell_flag s.valid.room (Road.hood_cell hz)⟩)
    (fun _ _ _ _ => .const _)
    (h.lifts.comp (.snd .id) (fun _ hx => Live.rock hx.2))
    (fun _ _ _ _ a d => (k _ _ _).trans (h.deck a.rock d))

theorem road_vis (r : f.Rig)
    (l : LiftsOn s.label s.scope)
    (e : ∀ p, s.sound p → ∀ x ∈ delta, s.label (p x) = s.label (p 0)) :
    s.mesh.Vis (fun t => f.road.momentum (s.label t)) := by
  refine vis (fun _ _ a => (r.here a.stage).hol) ?_ ?_ ?_
  · intro p q a _
    exact (Arc.const (f.road.momentum (s.label (p 0)) q)).congr
      (fun x hx => by rw [e p a x hx])
  · have e₁ := l.comp (LiftsOn.id.fst (U := s.mesh.patch)) (fun _ h => h.1)
    have e₂ := r.lift.comp (e₁.pair (.snd .id)) (fun _ h => Live.stage h.2)
    exact e₂
  · intro _ _ _ _ a d
    exact (r.here a.stage).deck d

/-- Input to general visibility checks. -/
structure Orchestra (s : Venue f T) (m : T → Motor f.c) : Prop where
  rock : f.c.Rock
  Λ : ∃ k, Price 0 k ∧ ∀ t, (m t).Λ = k
  side : ∃ d, ∀ t, (m t).side = d
  pvis : s.mesh.Vis (fun t => (m t).p)

namespace Orchestra

variable (h : Orchestra s m)
include h

theorem floor (a : s.Live t q) : (m t).Floor q := by
  obtain ⟨_, p, e⟩ := h.Λ
  exact ⟨h.rock, a.rock, ⟨_, h.pvis.hol a⟩, e t ▸ p⟩

theorem engine (consistent : ∃ d, ∀ t, (m t).resonates = d)
    (here : ∀ ⦃t q⦄, s.Live t q → (m t).BaseAt q)
    (back : Clear s.mesh (fun t => (m t).B)) : Engine s.mesh m where
  pos := pos _
  side := h.side
  consistent := consistent
  here a := here a
  back := back
  met := rock_vis h.rock.met (fun _ _ _ => rfl)
  inv := rock_vis (map_stratum h.rock.gp_inv) (fun _ _ _ => rfl)
  E := by
    obtain ⟨d, e⟩ := h.side
    simp_rw [Motor.G, e]
    exact rock_vis (map_stratum (h.rock.frame d)) (fun _ _ _ => rfl)
  vol := rock_vis h.rock.vol (fun _ _ _ => rfl)
  Λ := by obtain ⟨k, -, e⟩ := h.Λ; simp_rw [e]; exact .const _
  Pvis := by
    apply Mesh.Vis.pi
    intro i
    have g := h.pvis.apply i
    exact ⟨fun c => (g.arc c).ofK, g.lifts.ofK, fun e => congrArg KC.ofK (g.match_eq e)⟩

variable [Geo.MeridianTheory] [ArcTheory]

theorem mixed
    (sib : T → T → Prop)
    (self : ∀ t, sib t t)
    (extra : ∀ p, s.sound p → ∀ i ∈ delta, sib (p 0) (p i))
    (mood : ∀ t, (m t).resonates = false)
    (cross : ∀ ⦃t q⦄, s.Live t q →
      ∃ p r, ∀ u, sib t u → ∀ z ∈ f.road.hood .glow q, (m u).Cross z p r) :
    Mixed s.mesh m := by
  have a {t q} (b : s.Live t q) : (m t).MixedAt q := by
    obtain ⟨_, _, c⟩ := cross b
    exact (c t (self t) q Road.hood_self).mixed (h.floor b) (mood t)
  have join {p y} (c : s.Curve p y) :
      ∃ k r, ∀ i ∈ delta, (m (p i)).Cross (y i) k r := by
    cases c with
    | @probe t _ w _ b _ _ e =>
      obtain ⟨_, _, c⟩ := cross b
      refine ⟨_, _, fun i hi => c t (self t) _ ?_⟩
      cases w
      · exact Road.hood_anti (e hi)
      · exact e hi
    | extra k b =>
      obtain ⟨_, _, c⟩ := cross (b 0 zero_mem_delta)
      exact ⟨_, _, fun i hi => c _ (extra _ k i hi) _ Road.hood_self⟩
  refine ⟨h.engine ⟨_, mood⟩ (fun _ _ b => (a b).toBaseAt) ?_, a, ?_⟩
  · intro p y c
    obtain ⟨_, _, d⟩ := join c
    exact ⟨_, fun i hi => Motor.key_exact _ (d i hi).toRigBase⟩
  · intro p y c
    obtain ⟨_, _, d⟩ := join c
    simp_rw [Motor.sq_eq]
    exact ⟨_, fun i hi => (d i hi).square.ofK⟩

theorem pure_run
    (extra : ∀ p, ¬ s.sound p)
    (mood : ∀ t, (m t).resonates = true)
    (vis : Engine s.mesh m → s.mesh.Vis (fun t => (m t).τ))
    (solo : ∀ t, ∃ p r, ∀ q, s.Live t q → (m t).Solo q p r) :
    PureEngine s.mesh m := by
  have a {t q} (b : s.Live t q) : (m t).PureAt q := by
    obtain ⟨_, _, c⟩ := solo t
    exact (c q b).solo (h.floor b) (mood t)
  have join {p y} (c : s.Curve p y) :
      ∃ k r, ∀ i ∈ delta, (m (p i)).Solo (y i) k r := by
    cases c with
    | @probe t _ _ _ b _ _ e =>
      obtain ⟨_, _, d⟩ := solo t
      exact ⟨_, _, fun _ hi => d _ (b.move (e hi))⟩
    | extra k => exact (extra _ k).elim
  have e := h.engine ⟨_, mood⟩ (fun _ _ b => (a b).toBaseAt) (by
    intro p y c
    obtain ⟨_, _, d⟩ := join c
    exact ⟨_, fun i hi => Motor.key_exact _ (d i hi).toRigBase⟩)
  refine ⟨e, a, ?_, vis e⟩
  intro p y c
  obtain ⟨_, _, d⟩ := join c
  exact ⟨_, fun i hi => (d i hi).clock⟩

end Orchestra
end Venue

/-! ## Mixed -/

theorem oneLeaf_single (d : ℓ.D ≠ 0) (h : ℓ.OneLeaf) : ℓ.Single := by
  obtain ⟨_, _, e⟩ := h
  exact ⟨_, _, by simpa [e] using d, e⟩

theorem cross_d {C mixed} (k : f.RigD ℓ q C mixed) (mix : ℓ.OneLeaf → mixed) (Λp : KC) :
    ∃ p r, ∀ P ∈ C, ∀ z ∈ f.road.hood .glow q, (grey f.c Λp true P).Cross z p r := by
  obtain ⟨p, hp, -, b⟩ := k.base
  have gap : ∃ r ≤ -f.c.Hfreq - 0.98 * f.c.ω,
      ∀ P ∈ C, ∀ z ∈ f.road.hood .glow q, ExactPrice r (f.c.square P z) := by
    by_cases o : ℓ.OneLeaf
    · obtain ⟨r, h, g⟩ := k.gap (mix o)
      exact ⟨_, h.trans (by linarith only [pos f.c]), g⟩
    · obtain ⟨r, h, g⟩ := k.virtual o
      have big : 1000 * f.c.ω ≤ f.c.Hfreq := big _
      exact ⟨_, h.trans (by linarith only [big, pos f.c]), g⟩
  obtain ⟨_, hr, g⟩ := gap
  refine ⟨_, _, fun P u z hz => ⟨⟨b P u z hz, ?_⟩, g P u z hz, hr⟩⟩
  change -f.c.Hfreq - 0.0001 * f.c.ω ≤ p
  linarith only [hp.1, pos f.c]

structure Kit (f : Gateway) (Λp : KC) : Prop extends f.Usable where
  Λ : Price 0 Λp

namespace Kit

variable (u : Kit f Λp)
include u

theorem mixed_d (a : f.RigStage ℓ q) (d : ℓ.D ≠ 0) (mix : ¬ ℓ.PureD) :
    ∃ p r, ∀ z ∈ f.road.hood .glow q, (dark f.road Λp ℓ).Cross z p r := by
  have k := (u.rig.here a).d d
  obtain ⟨_, _, h⟩ := cross_d k (fun o => by
    by_contra! p
    exact mix (Register.Label.pureD_iff.mpr ⟨oneLeaf_single d o, p⟩)) Λp
  exact ⟨_, _, h _ rfl⟩

theorem e_side (a : Cell f.road ℓ q) (d : ℓ.D = 0) (e : ℓ.E ≠ 0) (g : ℓ.G = 0) :
    ℓ.PureE := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp e
  refine ⟨i, _, hi, Register.Label.ext d ?_ g⟩
  change ℓ.E = Finsupp.single i (ℓ.E i)
  ext j
  rcases eq_or_ne i j with rfl | hij
  · simp
  rw [Finsupp.single_eq_of_ne hij.symm]
  by_contra hj
  exact hij (u.won.orchestra.solo (a.outer hi) (a.outer hj))

omit u in
theorem db : 0 < c.db ∧ c.db ≤ 0.0001 * c.ω := by
  constructor <;> eprice [c.y.pos]

omit u in
theorem keyLo {p} (hp : p ∈ c.eKeys) : -c.ω - 0.0001 * c.ω ≤ p :=
  le_trans (by linarith only [(db (c := c)).2, pos c]) hp.1

theorem mixed_label (a : f.RigStage ℓ q) (h : ℓ.Hard) (nd : ¬ ℓ.PureD) (ne : ¬ ℓ.PureE) :
    ∃ p r, ∀ z ∈ f.road.hood .glow q, (greyOn f.road Λp ℓ).Cross z p r := by
  by_cases d : ℓ.D = 0
  · have e : ℓ.E ≠ 0 := h.resolve_left (· d)
    have g : ℓ.G ≠ 0 := mt (u.e_side a.live d e) ne
    have k := u.rig.here a
    obtain ⟨_, hp, b⟩ := k.e d e
    obtain ⟨_, hr, v⟩ := k.eg d e g
    unfold greyOn
    rw [show ℓ.side = false by simp [Register.Label.side, d]]
    refine ⟨_, _, fun z hz => ⟨⟨b z hz, keyLo hp⟩, v z hz, hr.trans ?_⟩⟩
    change _ ≤ -f.c.ω - _
    linarith only [pos f.c]
  · unfold greyOn
    rw [show ℓ.side = true by simp [Register.Label.side, d]]
    exact u.mixed_d a d nd

theorem note_zone {i} (a : f.RigStage ℓ q) (e : ℓ.E i ≠ 0) : f.NoteStage i q :=
  (u.won.orchestra.valid i).footprint (a.live.outer e) (radial_rock a.radial)

theorem solo_red (n : ℓ.PureE) :
    ∃ p s, ∀ q, f.RigStage ℓ q → (red f.road Λp ℓ).Solo q p s := by
  obtain ⟨i, k, hk, rfl⟩ := n
  obtain ⟨p, hp, h⟩ := u.rig.solo.note i
  let m := red f.road Λp (.note i k)
  have b : p ≤ -f.c.ω :=
    hp.2.trans (by linarith only [(db (c := f.c)).1])
  have lo := keyLo hp
  refine ⟨p, p + f.c.db, fun q a => ?_⟩
  have r := (h q (u.note_zone a (by simpa using hk))).note hk
  have clock : ExactPrice (p + f.c.db) (m.τ q) := by
    change ExactPrice _ (((m.G q).u *ᵥ m.P q) 2)
    rw [m.boost_eq]
    exact r.radial.ofK
  have hi : p + f.c.db ≤ -f.c.ω + 0.0001 * f.c.ω :=
    add_le_add b db.2
  have add : p ≤ p + f.c.db := le_add_of_nonneg_right db.1.le
  exact ⟨⟨r.toRigBase, lo⟩, r.defect.mono (by linarith only [b, pos f.c]),
    add.trans hi, clock, lo.trans add, hi, r.dp⟩

omit u in
theorem beam_zone {l} (a : f.RigStage ℓ q) (e : ℓ.D l ≠ 0) : f.BeamStage l q :=
  a.live.tube e

omit u in
theorem blue_time : (blue f.road Λp ℓ).τ q = f.road.tempo ℓ := by
  rw [← Road.chirp_tempo]
  rfl

theorem tempo {l : f.Leaf} {k : ℤ} (hk : k ≠ 0) :
    ExactPrice (-f.c.Hfreq) (f.road.tempo (.beam l k)) := by
  have a := (u.won.rays l).tempo
  have b : ExactPrice (-f.c.Hfreq) f.c.brass := .mon _
  rw [Road.tempo_beam]
  have c := a.mul b
  rw [div_mul_cancel₀ _ b.low.ne_zero, zero_add] at c
  simpa only [map_intCast, zero_add] using! (ExactPrice.real (Int.cast_ne_zero.mpr hk)).mul c

theorem solo_blue (n : ℓ.PureD) (a : f.RigStage ℓ q) :
    (blue f.road Λp ℓ).Solo q (-f.c.Hfreq) (-f.c.Hfreq) := by
  obtain ⟨l, k, hk, rfl⟩ := n
  have r := (u.rig.solo.beam (beam_zone (l := l) a (by simpa))).beam hk
  have h : 0 ≤ 0.0001 * f.c.ω := by linarith only [pos f.c]
  refine ⟨⟨r.toRigBase, sub_le_self _ h⟩, ?_, le_add_of_nonneg_right h, ?_,
    sub_le_self _ h, le_add_of_nonneg_right h, r.fine⟩
  · change Price _ (f.c.square (f.road.momentum (.beam l k)) q)
    rw [r.null]; exact .zero
  · rw [blue_time]
    exact (u.tempo hk).ofK

variable {l : f.Leaf} {k : ℤ}

theorem mark_eq (h : f.BeamStage l q) :
    mom f.road (.beam l k) q = mark f.road l k q := by
  funext i
  simp [mom, mark, (u.rig.solo.beam h).bridge _ (u := mid q) rfl]

theorem pilot (a : f.RigStage ℓ q) (hk : k ≠ 0) (e : ℓ = .beam l k) :
    Flight.Pilot (blue f.road Λp ℓ) l q ∧ mom f.road ℓ q = mark f.road l k q := by
  subst ℓ
  have h := beam_zone (l := l) a (by simpa)
  refine ⟨⟨Eq.refl true, fun i => ?_⟩, u.mark_eq h⟩
  rw [Motor.speed, Motor.boost_eq, blue_time, ← KC.ofK_div]
  congr 1
  have m := u.rig.rock.pocket (radial_rock a.radial) (u := mid q) rfl
  rw [Arrow.v, m]
  change (_ *ᵥ f.road.momentum (.beam l k) q) i / _ = _
  rw [(u.rig.solo.beam h).ray _ (u := mid q) rfl, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, mul_div_cancel_left₀ _ (u.tempo hk).low.ne_zero]

/-! ## Engines -/

section
variable [ArcTheory] [Geo.MeridianTheory] {R : Type} [Reps T R] (g : Gig f T)
    (labels : Lifts g.label)
include labels

theorem mixed
    (side : ∃ d, ∀ t, (g.label t).side = d)
    (h : ∀ t, (g.label t).Hard)
    (nd : ∀ t, ¬ (g.label t).PureD)
    (ne : ∀ t, ¬ (g.label t).PureE) :
    Mixed g.M (fun t => greyOn f.road Λp (g.label t)) :=
  Venue.Orchestra.mixed (s := g.hall)
    ⟨u.rig.rock, ⟨_, u.Λ, fun _ => rfl⟩, side, Venue.road_vis u.rig labels (fun _ b => b.elim)⟩
    Eq (fun _ => rfl) (fun _ b => b.elim) (fun _ => Eq.refl false)
    (fun t _ a => by
      obtain ⟨p, r, c⟩ := u.mixed_label a.stage (h t) (nd t) (ne t)
      exact ⟨p, r, fun _ e => e ▸ c⟩)

omit labels in
theorem red_from (s : Venue f T) (labels' : LiftsOn s.label s.scope) (simple : ∀ p, ¬ s.sound p)
    (n : ∀ t, (s.label t).PureE) :
    PureEngine s.mesh (fun t => red f.road Λp (s.label t)) :=
  Venue.Orchestra.pure_run (s := s)
    ⟨u.rig.rock, ⟨_, u.Λ, fun _ => rfl⟩, ⟨false, fun _ => Eq.refl false⟩,
      Venue.road_vis u.rig labels' (fun _ b => (simple _ b).elim)⟩
    simple (fun _ => Eq.refl true)
    (fun e => Mesh.Vis.sum (s := Finset.univ) (fun i => (e.inv.entry 2 i).mul (e.Pvis.apply i)))
    (fun t => by
      obtain ⟨p, r, c⟩ := u.solo_red (n t)
      exact ⟨p, r, fun _ a => c _ a.stage⟩)

theorem red_engine (n : ∀ t, (g.label t).PureE) :
    PureEngine g.M (fun t => red f.road Λp (g.label t)) :=
  u.red_from g.hall labels (fun _ b => b) n

theorem blue_engine (n : ∀ t, (g.label t).PureD) :
    PureEngine g.M (fun t => blue f.road Λp (g.label t)) :=
  Venue.Orchestra.pure_run (s := g.hall)
    ⟨u.rig.rock, ⟨_, u.Λ, fun _ => rfl⟩, ⟨true, fun _ => Eq.refl true⟩,
      Venue.road_vis u.rig labels (fun _ b => b.elim)⟩
    (fun _ b => b) (fun _ => Eq.refl true) (fun e => e.Pvis.apply 0)
    (fun t => ⟨_, _, fun _ a => u.solo_blue (n t) a.stage⟩)

end

/-! ## Sharp -/

omit u in
theorem active (a : Here f.road ℓ q) : f.RigStage ℓ q :=
  stage a.1.1 a.2

theorem side (a : f.RigStage ℓ q) (hk : k ≠ 0) (e : ℓ.D = Finsupp.single l k) :
    Low (-brassFee f.c + 0.1 * f.c.ω) ((dark f.road Λp ℓ).B q) ∧
    Price (-1.1 * f.c.ω) (mom f.road ℓ q - mark f.road l k q) ∧
    SW.sq (gauge f.c true q).u (mark f.road l k q) = 0 := by
  have h := beam_zone (l := l) a (by rw [e]; simpa)
  rw [← u.mark_eq h]
  have d := (u.rig.here a).d (by rw [e]; simpa)
  obtain ⟨p, hp, -, b⟩ := d.base
  refine ⟨((dark f.road Λp ℓ).key_exact (b _ rfl q Road.hood_self)).low.mono
    (hp.2.trans (by change _ ≤ -f.c.Hfreq + _; linarith only [pos f.c])), ?_, ?_⟩
  · have d' := (d.diff e _ rfl q Road.hood_self).mono
      (show -1.1 * f.c.ω ≤ _ by linarith only [pos f.c])
    intro i
    simpa [mom] using (d' i).ofK
  · refine (dark f.road Λp (.beam l k)).sq_eq.trans ?_
    change (f.c.square (f.road.momentum (.beam l k)) q : KC) = 0
    rw [((u.rig.solo.beam h).beam hk).null, KC.ofK_zero]

theorem many (a : f.RigStage ℓ q) (d : ℓ.D ≠ 0) (n : ¬ ℓ.Single) :
    Low (-(1.999 * brassFee f.c)) (SW.sq (gauge f.c true q).u (mom f.road ℓ q)) := by
  obtain ⟨r, hr, v⟩ := ((u.rig.here a).d d).virtual (mt (oneLeaf_single d) n)
  have e := (dark f.road Λp ℓ).sq_eq (q := q)
  have t : r ≤ -(1.999 * brassFee f.c) := by
    change _ ≤ -2 * brassFee f.c + _ at hr
    linarith only [hr, big f.c, pos f.c]
  exact e ▸ ((v _ rfl q Road.hood_self).low.ofK.mono t)

variable [ArcTheory] [Geo.MeridianTheory]

theorem ruler : Ruler f Λp where
  valid := u.valid
  won := u.won
  lift := (map_stratum (u.rig.rock.frame true)).lifts.mono
    (fun _ h => radial_rock (by rw [mul_comm]; exact h.1.price))
  many a := u.many (active a)
  side a hk e _ := u.side (active a) hk e
  ray a := u.pilot (active a)
  mixed {ℓ q} a d nd := by
    have z := active a
    obtain ⟨p, r, c⟩ := u.mixed_d z d nd
    have hol : HolAt (f.road.momentum ℓ) q :=
      ⟨_, (u.rig.here z).hol.mono (Timing.disc_sub u.valid a.1.1)⟩
    exact (c q Road.hood_self).mixed ⟨u.rig.rock, radial_rock z.radial, hol, u.Λ⟩ (Eq.refl false)
  box {ℓ q} a n := by
    let g : Gig f K := Program.bare ⟨_, fun _ => ℓ, le_rfl, u.valid, u.won⟩
    have e := u.blue_engine g (.const _) (fun _ => n)
    exact e.box (t := 0) (q := q) ⟨a.1.1, a.2, trivial⟩

end Kit

/-! ## Mixer variant -/

open Set

structure Track (f : Gateway) (T : Type) {R : Type} [Reps T R] extends Program f T where
  index : T → f.Stop
  A : T → Pair → K4
  b : T → Lane
  fee : ℝ
  input (t) : MiraInput f (index t) (A t) n (label t) fee (b t)
  scope : Set T
  labels : LiftsOn label scope
  lifts_A : LiftsOn (Function.uncurry A) (scope ×ˢ univ)
  lifts_b : LiftsOn (Function.uncurry b) (scope ×ˢ univ)

def mixing (c : Chance) (Λp : KC) : Mixer :=
  ⟨fun P => (grey c Λp true P).lin_skip.mk'⟩

namespace Track
variable {R : Type} [Reps T R] (d : Track f T)

def Related (t u : T) : Prop :=
  d.index u = d.index t ∧ d.label u = d.label t

structure Sound (p : K → T) : Prop where
  sib : ∀ x ∈ delta, d.Related (p 0) (p x)
  A (z) : Arc (fun x => d.A (p x) z)
  b (q : Place) : Arc (fun x => d.b (p x) q)

def hall : Venue f T where
  toProgram := d.toProgram
  watch t x := Price f.c.glowWidth (x - f.xSlot (d.index t))
  stable _ := Zone.spot d.valid (d.won.good.middle _)
  flare _ _ := True
  still t _ := Steady (d.b t)
  calm _ := Zone.const _
  scope := d.scope
  sound := d.Sound

theorem live_iff {t u} (h : d.Related t u) :
    d.hall.Live t q ↔ d.hall.Live u q := by
  constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨a, ?_, ?_⟩
  · exact h.2 ▸ b
  · simpa only [hall, h.1] using c
  · exact h.2 ▸ b
  · simpa only [hall, h.1] using c

theorem lit : d.hall.mesh.Lit d.b := by
  refine Venue.lit ?_ (fun _ _ (s : d.Sound _) _ => s.b _) d.lifts_b ?_ ?_
  · intro t _ k w _
    cases w
    · exact ((d.input t).lane.hol k.bed).mono Road.hood_anti
    · exact (d.input t).lane.hol k.bed
  · rintro t ⟨a, x, z⟩ u y _ (⟨b, c⟩ | ⟨e, rfl⟩)
    · exact (d.input t).lane.period b c _
    · simpa using e (a + u) a (x, z)
  · exact fun t _ b => ⟨(d.input t).lane.bed b, (d.input t).lane.live b, (d.input t).spot b⟩

theorem vis : d.hall.mesh.Vis (fun t q => d.A t q.2) := by
  refine Venue.vis ?_ (fun _ _ (s : d.Sound _) _ => s.A _) ?_ ?_
  · intro t q k _ a m
    refine (d.input t).mira.wide _ (k.stage.radial.mono (by linarith only [pos f.c]))
      a.snd ?_
    intro x hx
    have b := Road.hood_cell (m hx)
    have r := d.valid.room
    exact (mem_disc.mp (disc_anti (le_trans (by eprice [f.c.y.pos, r.1]) (r.normal_ge ..))
        b.1)).pair
      (mem_disc.mp (disc_anti (by eprice [f.c.y.pos, r.1]) (Road.cell_yCore b)))
  · exact d.lifts_A.comp (LiftsOn.id.fst.pair (.snd (.snd .id)))
      (fun _ h => ⟨h.1, trivial⟩)
  · exact fun t _ _ _ _ h => (d.input t).mira.deck h _

def player (Λp : KC) (t : T) : Motor f.c :=
  grey f.c Λp true (merged f (d.A t) (d.label t))

variable [ArcTheory] [Geo.MeridianTheory] (v : Kit f Λp)
include v

theorem mixed : Mixed d.hall.mesh (d.player Λp) := by
  refine Venue.Orchestra.mixed ?_ d.Related (fun _ => ⟨rfl, rfl⟩)
    (fun _ (s : d.Sound _) => s.sib) (fun _ => Eq.refl false) ?_
  · exact ⟨v.rig.rock, ⟨_, v.Λ, fun _ => rfl⟩, ⟨_, fun _ => Eq.refl true⟩,
      (Venue.road_vis v.rig d.labels (fun _ (s : d.Sound _) x hx => (s.sib x hx).2)).add d.vis⟩
  · intro t q (a : d.hall.Live _ _)
    have i := d.input t
    have gap : f.c.Gap (f.xSlot (d.index t)) q.2.1 :=
      Price.mono a.watch d.valid.room.gap_glow.le
    have k := (v.rig.here a.stage).mira i.d i.e i.g _ (d.valid.room.gap_halo gap)
    obtain ⟨_, _, c⟩ := cross_d k (fun _ => trivial) Λp
    refine ⟨_, _, fun u h => c _ ⟨d.A u, h.1 ▸ (d.input u).mira, ?_⟩⟩
    exact congrArg (fun l => merged f (d.A u) l) h.2

def output (Λp : KC) (t : T) : Lane :=
  (mixing f.c Λp).h f (d.A t) (d.label t) (d.b t)

variable [TransferTheory] [FilterTheory] [Bare.Theory] [SW.Theory]

theorem skipped : Skipped d.hall.mesh (d.player Λp) d.b :=
  (d.mixed v).solve d.hall.space d.lit (fun t => (d.input t).earn)

theorem clean : d.hall.mesh.Lit (d.output Λp) :=
  (d.skipped v).clean

theorem shone (t) :
    Shone f (d.index t) (d.A t) d.n (d.label t) Λp d.fee (d.b t) (d.output Λp t) := by
  have i := d.input t
  have a := d.clean v
  have k := d.skipped v
  exact {
    shape := ⟨i.mira, i.cap, i.allowed, i.d, i.e, i.g,
      a.lane (fun _ => trivial), fun b => (a.awake b).watch, k.price i.earn⟩
    slice := k.slice t
    test := k.test t
    steady h u b z := a.still h u b z.2 }

theorem arc {p} (s : d.Sound p) (q : Place) : Arc (fun t => d.output Λp (p t) q) := by
  have a := d.clean v
  by_cases b : d.hall.Live (p 0) q
  · exact a.arc (Venue.Curve.extra s (fun t ht => (d.live_iff (s.sib t ht)).mp b))
  · exact (Arc.const 0).congr (fun t ht =>
      (a.blank (mt (d.live_iff (s.sib t ht)).mpr b)).symm)

end Track

variable [ArcTheory] [Geo.MeridianTheory] [TransferTheory] [FilterTheory] [Bare.Theory] [SW.Theory]

theorem Kit.mixer (v : Kit f Λp) :
    (mixing f.c Λp).Ready f Λp where
  shone {i A n ℓ p b} h := by
    let d : Track f K := ⟨⟨n, fun _ => ℓ, h.cap, v.valid, v.won⟩,
      fun _ => i, fun _ => A, fun _ => b, p, fun _ => h, ∅, .const _,
      .vac (fun _ h => h.1), .vac (fun _ h => h.1)⟩
    exact d.shone v 0
  arc {i A n ℓ p b} h aa ab q := by
    classical
    let w : K → K := fun t => if t ∈ delta then t else 0
    have hw (t) : w t ∈ delta := by unfold w; split; assumption; exact zero_mem_delta
    let d : Track f K :=
      ⟨⟨n, fun _ => ℓ, (h 0 zero_mem_delta).cap, v.valid, v.won⟩,
        fun _ => i, A ∘ w, b ∘ w, p, fun t => h _ (hw t), ∅, .const _,
        .vac (fun _ h => h.1), .vac (fun _ h => h.1)⟩
    have s : d.Sound id := {
      sib := fun _ _ => ⟨rfl, rfl⟩
      A z := (aa z).congr fun t ht => congrArg (A · z) (ite_eq_left ht).symm
      b r := (ab r).congr fun t ht => congrArg (b · r) (ite_eq_left ht).symm }
    exact (d.arc v s q).congr (fun t ht =>
      congrArg (fun x => (mixing f.c Λp).h f (A x) ℓ (b x) q) (ite_eq_left ht))
  family {T R} _ {U i A n ℓ p b} h a l k := by
    rcases U.eq_empty_or_nonempty with rfl | nU
    · exact .vac (fun _ h => h.1)
    let := Reps.subtype (· ∈ U)
    let d : Track f U := ⟨⟨n, fun t => ℓ t, (h _ nU.some_mem).cap, v.valid, v.won⟩,
      fun t => i t, fun t => A t, fun t => b t, p, fun t => h _ t.property, univ,
      lifts_part.mpr l,
      (lifts_part_pair.mpr a).mono (subset_univ _), (lifts_part_pair.mpr k).mono (subset_univ _)⟩
    exact lifts_part_pair.mp ((d.clean v).lifts.mono (fun _ _ => ⟨trivial, trivial⟩))

end

/-! ## Splicing solvers -/

open ZoomCalc T.Glide Spool
open scoped ComplexConjugate
variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {Λp : KC} {ℓ : f.register.Label}

namespace Slate

def Real (s : Slate f.road) : Prop :=
  ∀ ℓ b a, s.solve (-ℓ) (barLane b, star a) = (barLane (s.h ℓ b a), star (s.z ℓ b a))

structure Fits (s : Slate f.road) (Λp : KC) (P : f.register.Label → Prop) : Prop where
  real : s.Real
  tuned : s.Tuned Λp P

variable {P Q : f.register.Label → Prop} {s s₁ s₂ : Slate f.road}

theorem Tuned.congr (a : s₁.Tuned Λp P) (e : ∀ ℓ, Q ℓ → P ℓ ∧ s₂.solve ℓ = s₁.solve ℓ) :
    s₂.Tuned Λp Q := by
  intro _ _ _ _ d h
  simp_rw [Slate.h, z, fun t => (e _ (h t)).2]
  exact a d (fun t => (e _ (h t)).1)

theorem Fits.mono (a : s.Fits Λp P) (imp : ∀ ℓ, Q ℓ → P ℓ) :
    s.Fits Λp Q :=
  ⟨a.real, a.tuned.congr (fun _ h => ⟨imp _ h, rfl⟩)⟩

theorem splice (q : Splits Q) (neg : ∀ ℓ, Q (-ℓ) ↔ Q ℓ)
    (a : s₁.Fits Λp (fun ℓ => P ℓ ∧ Q ℓ))
    (b : s₂.Fits Λp (fun ℓ => P ℓ ∧ ¬ Q ℓ)) :
    ∃ s : Slate f.road, s.Fits Λp P := by
  classical
  refine ⟨⟨fun t => if Q t then s₁.solve t else s₂.solve t⟩, ?_, split q
    (a.tuned.congr (fun _ h => ⟨h, ite_eq_left h.2⟩))
    (b.tuned.congr (fun _ h => ⟨h, ite_eq_right h.2⟩))⟩
  intro t x y
  simp only [h, z, neg]
  split
  · exact a.real t x y
  · exact b.real t x y

end Slate

open Classical in
def pipe (f : Gateway) (ℓ : f.register.Label) : Valve :=
  if n : ℓ.PureD then sky n.choose else 0

theorem pipe_beam {l : f.Leaf} {k : ℤ} (h : k ≠ 0) :
    pipe f (.beam l k) = sky l := by
  have n : (Register.Label.beam l k).PureD := ⟨_, _, h, rfl⟩
  rw [pipe, dite_eq_left n]
  obtain ⟨_, _, e⟩ := n.choose_spec
  exact congrArg sky (Register.Label.beam_inj h e).1.symm

theorem pipe_neg : pipe f (-ℓ) = pipe f ℓ := by
  by_cases n : ℓ.PureD
  · obtain ⟨l, k, h, rfl⟩ := n
    rw [Register.Label.neg_beam, pipe_beam (neg_ne_zero.mpr h), pipe_beam h]
  · simp [pipe, n]

theorem bar_pipe (g a) :
    star (pipe f ℓ (g, a)) = pipe f ℓ (star g, star a) := by
  unfold pipe
  split
  · exact Flight.bar ..
  · simp

def azure (f : Gateway) (Λp : KC) : Slate f.road where
  solve ℓ := Lin.pair ((blue f.road Λp ℓ).lin_run (pipe f ℓ)) Lin.zero |>.mk'

def silver (f : Gateway) (Λp : KC) : Slate f.road where
  solve ℓ := Lin.pair ((greyOn f.road Λp ℓ).lin_skip.comp Lin.fst) Lin.zero |>.mk'

section
variable (b : conj Λp = Λp)
include b

theorem azure_real : (azure f Λp).Real := by
  intro ℓ x y
  refine Prod.ext ?_ (star_zero _).symm
  change (blue _ _ _).run (pipe _ _) _ = _
  rw [pipe_neg]
  exact ((blue_bars b ℓ).run _ bar_pipe x y).symm

theorem silver_real : (silver f Λp).Real := by
  intro ℓ x y
  refine Prod.ext ?_ (star_zero _).symm
  exact ((grey_bars b ℓ).skip x).symm

variable [ArcTheory] [Geo.MeridianTheory] [Bare.Theory] [SW.Theory]
    [TransferTheory] [FilterTheory] (v : Kit f Λp)
include v

theorem silver_fits : (silver f Λp).Fits Λp (fun t => ¬ t.PureD ∧ ¬ t.PureE) := by
  refine ⟨silver_real b, Slate.split splitSide ?_ ?_⟩
  · intro _ _ _ _ d h
    have side (t) : (d.label t).side = true := by simp [Register.Label.side, (h t).2]
    have nd := fun t => (h t).1.1
    have ne := fun t => (h t).1.2
    have k := v.mixed d.gig d.labels ⟨_, side⟩ (fun t => (d.input t).hard) nd ne
    have p := d.mixed nd ne k
    exact p
  · intro _ _ _ _ d h
    have side (t) : (d.label t).side = false := by
      simp [Register.Label.side, not_ne_iff.mp (h t).2]
    have nd := fun t => (h t).1.1
    have ne := fun t => (h t).1.2
    have k := v.mixed d.gig d.labels ⟨_, side⟩ (fun t => (d.input t).hard) nd ne
    have p := d.mixed nd ne k
    exact p

variable [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory] [GenericAPI.FubiniTheory]

theorem azure_fits : (azure f Λp).Fits Λp (·.PureD) := by
  refine ⟨azure_real b, ?_⟩
  intro _ _ _ _ d h
  obtain ⟨i, p⟩ := exists_plan d h
  have e (t) : pipe f (d.label t) = sky (i t) := by
    obtain ⟨_, nz, k⟩ := p.labels t
    rw [k]; exact pipe_beam nz
  change d.Plays Λp (fun t => (d.fly Λp t).run (pipe f (d.label t)) (d.b t, d.a t)) (fun _ => 0)
  simp_rw [e]
  apply Airborne.plays p (p.fly (v.blue_engine d.gig d.labels h))
  intro t q a
  obtain ⟨_, nz, k⟩ := p.labels t
  exact (v.pilot a.stage nz k).1

theorem all_ready (s : Slate f.road) (e : s.Fits Λp (·.PureE)) :
    ∃ t : Slate f.road, t.Ready Λp := by
  obtain ⟨_, m⟩ := Slate.splice (P := fun ℓ => ¬ ℓ.PureD) splitE
    (fun _ => Register.Label.pureE_neg)
    (e.mono (fun _ h => h.2)) (silver_fits b v)
  obtain ⟨_, a⟩ := Slate.splice (P := fun _ => True) splitD
    (fun _ => Register.Label.pureD_neg)
    ((azure_fits b v).mono (fun _ h => h.2))
    (m.mono (fun _ h => h.2))
  exact ⟨_, Slate.ready v.valid v.won a.tuned a.real⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED
