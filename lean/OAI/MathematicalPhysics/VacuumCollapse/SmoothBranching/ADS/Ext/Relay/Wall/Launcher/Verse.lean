module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher.Groom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSparkCriteria

/-!
# The same pencils in two years

Pairing criteria for the same color, using close trajectories
in the parameters. Always a weak pairing here.
Announcements about year order aren't necessary: call the two
pencils the singer and the partner. We view the singer through
eligibility or visibility of the partner. In particular it is
the **singer's** wavelength that governs the clearance test;
we'll use the pose analysis for transfer from the partner's
labels to the singer's through this resolution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Geod DSL Ops Stave Spark Drizzle Heel
open scoped Matrix
open scoped Grease
variable [Zoom]

/-! ## Stamps at the singing pencil -/

def Hem (p : Palette) (a : Coord K) := p.r.parse a ∈ Course.sheet p.r.p

namespace Grand

variable [ArcTheory] [ElemTheory] [ShootAPI] [LensTheory] [Drizzle.Theory]
  {p : Palette} {σ w : ℝ} (g : Grand p σ w) {v : K} {k : Wick K} {a : Coord K}
include g

theorem visible {s} (h : Bright ((p.half k v).haze s a)) : Hem p a :=
  let c := g.cinch k v
  c.sheet (by rw [c.ink_haze (glow_pos h)]; exact one_pos)

theorem marked {s} (h : Bright ((p.half k v).mark s a)) : Hem p a :=
  let c := g.cinch k v
  let i : 0 < (p.half k v).haze s a := by rw [c.haze_mark (glow_pos h)]; exact one_pos
  c.sheet (by rw [c.ink_haze i]; exact one_pos)

theorem lit (h : Bright ((p.half k v).light a)) : Hem p a :=
  let c := g.cinch k v
  c.sheet (by rw [c.ink_light (glow_pos h)]; exact one_pos)

variable (k v) (h : Hem p a)
include h

omit [ShootAPI] in
theorem face : (p.half k v).shot.head 0 a = (p.guides v).heading a := by
  rw [←g.encode_parse a]
  exact (g.frame v le_rfl).head h k

theorem spot : (p.half k v).win.pos a = (p.guides v).Z a := by
  rw [←g.encode_parse a]
  exact ((g.cinch k _).pos h).trans ((g.cinch k _).guide h).symm

omit [ShootAPI] in
theorem gradient : (p.half k v).shot.gradient a = (p.half k v).grad a := by
  have e : (p.half k v).shot.core a = (p.guides v).jac a := by
    rw [←g.encode_parse a]
    exact ((g.frame v le_rfl).token h k).facts.core
  rw [Lens.Shot.gradient,e]; rfl

theorem hem_norm : ExactPrice (2 * -σ) ((p.half k v).shot.norm a) := by
  rw [Lens.Shot.norm,g.gradient _ _ h]
  rw [show (p.half k v).shot.chart.pos a = _ from g.spot v k h]
  change ExactPrice _ ((p.half k v).square a)
  rw [←g.encode_parse a]
  exact (g.square _ h k).2

variable [GenericTheory]

omit [LensTheory] in
theorem date : ExactPrice 0 ((p.guides v).heading a 0) := by
  obtain ⟨_,_,e,i⟩ := g.plot v
  rw [←g.encode_parse a]
  exact (g.frame v le_rfl).time i e (sheet_band g.p_pos h)

theorem time : ExactPrice 0 ((p.half k v).shot.time a) := by
  rw [Lens.Shot.time,g.face v k h]
  exact g.date v h

omit h in
theorem cut (s) (pull : K → K) (a : Label) :
    Cut 0 s (fun t => p.half k (pull t)) a where
  norm m := ⟨_,fun _ i => g.hem_norm _ _ (g.marked (m _ i)),fun i => (lt_irrefl _ i).elim⟩
  time m := ⟨_,fun _ i => g.time _ _ (g.lit (m _ i)),fun i => (lt_irrefl _ i).elim⟩
  rate i := (lt_irrefl _ i).elim
  tilt i := (lt_irrefl _ i).elim
  gain i := (lt_irrefl _ i).elim

theorem sep [ShaftAPI] [IntegrationTheory] :
    ExactPrice 0 ((p.half k v).shot.separation a) :=
  (g.poses k (a:=(v,a)) h).separation

omit [GenericTheory]
variable {k v}

theorem side {q σ' w'} (g' : Grand q σ' w') {j u b} (d : Hem q b)
    (e : (p.half k v).win.pos a = (q.half j u).win.pos b) :
    p.r.south = q.r.south := by
  rw [(g.cinch k v).pos_parse h,(g'.cinch j u).pos_parse d] at e
  exact (g.printed le_rfl v).side (g'.printed le_rfl u) (g.inset h) (g'.inset d) e

variable {b} (d : Hem p b) (e : (p.half k v).win.pos a = (p.half k v).win.pos b)
include d e

theorem decked : decked (p.r.parse a) (p.r.parse b) := by
  rw [(g.cinch k v).pos_parse h,(g.cinch k v).pos_parse d] at e
  exact (g.solid v).inj _ h d e.symm

theorem deck : ∃ n, IntK n ∧ b = a + (p.r.step (n * (2*K.pi)) 0,0) := by
  obtain ⟨n,i,j⟩ := g.decked h d e
  exact ⟨n,i,by rw [←g.encode_parse b,j,←Rig.move_shift,Rig.encode_move,g.encode_parse]⟩

theorem repeat_mark : (p.half k v).Echo a b := by
  obtain ⟨_,_,rfl⟩ := g.deck h d e
  exact (g.cinch k v).echo (add_zero _).symm (add_zero _).symm

theorem repeat_head [MatchAPI] :
    (p.half k v).shot.head 0 a = (p.half k v).shot.head 0 b := by
  rw [g.face _ _ h,g.face _ _ d,←g.encode_parse a,←g.encode_parse b]
  exact ((g.printed le_rfl v).aligned (g.inset h) (g.decked h d e)).symm

end Grand

/-! ## Rolls

The stencil changes but the coordinates for a pair of years are
identical. In particular the singer's tile roll in the partner's
labels is set by the singer alone, and notices full turns only
through integer shifts.
-/

def rigRoll (r : Rig K) (τ : K) (l) := (Wing.sign r.south : K) * (r.tile l / τ)

theorem sing_note (p : Palette) (k : Wick K) (v l) :
    rigRoll p.r k.tau l = Wing.sign p.r.south * (p.half k v).shot.theta l := rfl

private theorem hol_roll {X} [Arcs X] {l : X → Launch K} {U} (h : Hol l U)
    (r : Rig K) (τ : K) : Hol (fun x => rigRoll r τ (l x)) U := by
  simp only [rigRoll,Rig.tile,div_eq_mul_inv]
  exact (Hol.const _).mul (((Hol.const _).mul ((h.apply 2).mul (.const _))).mul (.const _))

theorem uniform_roll (r : Rig K) (τ : K) (h : ℝ) :
    UniformZ h (fun x : K × Launch K => rigRoll r τ x.2) := by
  refine ⟨?_,fun _ => hol_roll Hol.id.snd _ _⟩
  simp only [rigRoll,Rig.tile,div_eq_mul_inv]
  exact (LiftsOn.const _).mul
    (((LiftsOn.const _).mul ((LiftsOn.id.snd.apply 2).mul (.const _))).mul (.const _))

theorem Grand.sync [ArcTheory] [ElemTheory] [ShootAPI] [LensTheory] [Drizzle.Theory]
    [GenericTheory] [IntegrationTheory] [ShaftAPI]
    {p σ w} (g : Grand p σ w) (k) (pull : K → K)
    {a b : Label} (ha : Arc a) (hb : Arc b)
    (r τ s f i) :
    Sync 0 ⟨true,fun _ => rigRoll r τ⟩ s i (fun t => p.half k (pull t)) f a b where
  ring h := by cases h
  chime h := by cases h
  sep _ h _ :=
    ⟨0,fun _ t => g.sep _ _ (g.lit (h _ t)),fun j => (lt_irrefl _ j).elim⟩
  phase _ _ := by
    change Arc (fun t => Wing.sign i * (p.r.tile ((a t).1)/k.tau) - rigRoll r τ ((b t).1))
    simp only [Rig.tile,div_eq_mul_inv]
    exact ((Arc.const _).mul (((Arc.const _).mul ((ha.fst.apply 2).mul (.const _))).mul
      (.const _))).sub ((hol_roll (U:=Set.univ) Hol.id r τ).arc hb.fst fun _ _ => trivial)

theorem roll_add (r : Rig K) (τ : K) (l l') :
    rigRoll r τ (l+l') = rigRoll r τ l + rigRoll r τ l' := by
  simp only [rigRoll,Rig.tile,Pi.add_apply,add_div,mul_add]

theorem wing_turn (i : Bool) : IntK (Wing.sign i : K) := by
  cases i
  · exact IntK.one
  exact IntK.one.neg

def Turns (r : Rig K) (τ : K) : Prop :=
  ∀ n, IntK n → IntK (rigRoll r τ (r.step (n*(2*K.pi)) 0))

theorem Snapped.turns {f k r m} (h : Snapped f k r m) : Turns f.r k.tau :=
  fun _ n => (wing_turn _).mul (h.theta (by simp)
    (by rwa [mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) K.pi_pos.ne')]))

theorem Grand.repeat_roll [ArcTheory] [ElemTheory] [ShootAPI] [LensTheory] [Drizzle.Theory]
    {p σ w} (g : Grand p σ w) {a b : Coord K} (ha : Hem p a) (hb : Hem p b)
    {k v} (e : (p.half k v).win.pos a = (p.half k v).win.pos b)
    {r : Rig K} (step : r.step = p.r.step) {τ} (t : Turns r τ) :
    IntK (rigRoll r τ a.1 - rigRoll r τ b.1) := by
  obtain ⟨_,n,rfl⟩ := g.deck hb ha e.symm
  rw [Prod.fst_add,roll_add,add_sub_cancel_left,←step]
  exact t _ n

/-! ## Lining up the two pencils -/

/-- Closeness hypothesis and coordinate agreement. Only asking for
state comparison: no derivative estimates. Resolve labels through
`6*μ` for the pairing (partner data to be read against the singer). -/
structure Verse (p q : Palette) (μ : ℝ) : Prop where
  both : p.r.p = q.r.p
  copy : p.r.copy = q.r.copy
  side : p.r.south = q.r.south
  scale : p.r.s = q.r.s
  pitch : p.r.ℓ = q.r.ℓ
  close (v) {z} : z ∈ Course.sheet p.r.p →
    High (6*μ) ((q.mix v).course z - (p.mix v).course z)

structure EnsemblePair (p q : Palette) (σ w u μ : ℝ) : Prop extends Verse p q μ where
  singer : Grand p σ w
  partner : Grand q σ u
  chord : w ≤ μ
  drum : u ≤ μ

namespace Verse
variable {p q : Palette} {μ : ℝ} (j : Verse p q μ)
include j

theorem parse : p.r.parse = q.r.parse := by
  funext _
  simp only [Rig.parse,Rig.unpack,Rig.time,Rig.start,Rig.pace,j.both,j.scale,j.copy,j.pitch]

theorem step : p.r.step = q.r.step := by
  funext _ _
  simp only [Rig.step,Rig.pack,Rig.form,j.copy,j.scale,j.pitch]

theorem hem {a} : Hem p a ↔ Hem q a := by rw [Hem,Hem,j.parse,j.both]

end Verse

namespace Grand
variable [ArcTheory] [ElemTheory] [IntegrationTheory]
  [Drizzle.Theory] [ShootAPI] [TransferTheory] [FilterTheory]
  {p σ w} (g : Grand p σ w)
include g

/-- Motion through any sheet point (the rest of the box needn't
be in the sheet). -/
theorem trust_at {t} (ht : w ≤ t) (v) {a} (h : Hem p a) :
    (calm p.r t).Trust g.ruler (pose p.guides) (v,a) := by
  rw [← g.encode_parse a]
  exact g.trust g.solid (g.price.trans ht) h fun _ _ =>
    (g.air _).mono (disc_anti ht)

end Grand

namespace EnsemblePair

variable {p q : Palette} {σ w u μ} (j : EnsemblePair p q σ w u μ)
include j

theorem mu : 0 ≤ μ := j.singer.price.trans j.chord
theorem depth : μ ≤ 6*μ := by linarith only [j.mu]

theorem run {t} {e a} : j.singer.run t e a ↔ j.partner.run t e a := by
  rw [j.singer.run_iff,j.partner.run_iff,j.scale]

private theorem pace (v : K) {z} (h : z ∈ Course.sheet p.r.p) :
    (calm p.r (6*μ)).grid.near (p.pin v z) (q.pin v z) := by
  have l := j.singer.burn v (j.singer.inset h)
  have r := j.partner.burn v (j.partner.inset (j.both ▸ h))
  have k := j.close v h
  refine ⟨high_prod_iff.mpr ⟨by simp [Palette.pin],?_⟩,?_⟩
  · have m := l.vicinity j.singer.cheap (j.mu.trans j.depth) k
    change High _ (flip p.r.south (cart p.r.s _) - _) at m
    rw [j.scale,j.side] at m
    exact m
  · change High (6*μ) ((AxK.srad ((q.mix v).place z) - AxK.srad ((p.mix v).place z))/p.r.s)
    rw [l.span,r.span,add_sub_add_left_eq_sub]
    change High (6*μ) ((q.r.s * _ - p.r.s * _) / _)
    rw [←j.scale,←mul_sub,mul_div_cancel_left₀ _ j.singer.s_pos.ne']
    exact k.snd.snd

variable [ArcTheory] [ElemTheory] [Drizzle.Theory]

omit j in
private theorem stamp (g : Grand p σ w) (v) {a} (h : Hem p a) :
    post (pose p.guides) (v,a) = p.pin v (p.r.parse a) :=
  Prod.ext rfl (by
    have e := (g.printed le_rfl v).match_place (g.inset h)
    change (p.guides v).Z (p.r.encode (p.r.parse a)) = _ at e
    rw [g.encode_parse] at e
    exact e)

theorem near (v : K) {b} (h : Hem q b) :
    (calm p.r (6*μ)).grid.near (post (pose p.guides) (v,b)) (post (pose q.guides) (v,b)) := by
  rw [stamp j.singer v (j.hem.mpr h),stamp j.partner v h,←j.parse]
  exact j.pace v (j.hem.mpr h)

variable [IntegrationTheory] [ShootAPI] [TransferTheory] [FilterTheory]

theorem lifting (v : K) {b} (h : Hem q b) :
    ∃ a, j.singer.run (6*μ) (v,b) (v,a) ∧ (p.guides v).Z a = (q.guides v).Z b := by
  have t := j.singer.trust_at (j.chord.trans j.depth) v (j.hem.mpr h)
  obtain ⟨⟨y,a⟩,i,e⟩ := t.bij.surjOn (j.near v h)
  obtain rfl : y = v := congrArg Prod.fst e
  exact ⟨a,i, congrArg Prod.snd e⟩

def later (a : Coord K) (s : K) : Coord K := (a.1,a.2+s)

def route (p : Palette) (v : K) (a : Coord K) (s : K) : Pt K :=
  (p.guides v).Z (later a s)

structure Cast (t : ℝ) (f : K → Pt K) (u : Pt K) : Prop where
  hol : Hol f (disc t 0)
  dif : HasDifZ f 0 1 u
  price : Price 0 u

omit j [ArcTheory] [ElemTheory] [Drizzle.Theory] [IntegrationTheory] [ShootAPI]
  [TransferTheory] [FilterTheory] in
private theorem passive (g : Grand p σ w) {t} (v a) {s} (i : s ∈ disc t (0:K)) :
    g.run t (v,a) (v,later a s) := by
  rw [g.run_iff]
  simpa [high_prod_iff,later] using (mem_disc.mp i)

omit j in
private theorem cast (g : Grand p σ w) {t} (ht : w ≤ t) (v) {a} (h : Hem p a) :
    Cast t (route p v a) ((p.guides v).heading a) := by
  have r := g.trust_at ht v h
  have i := g.printed le_rfl v
  have k : HolAt ((p.guides v).Z) a := by
    rw [←g.encode_parse a]
    exact i.holZ (g.inset h)
  have z : later a 0 = a := Prod.ext rfl (add_zero _)
  have d : HasDifZ (route p v a) 0 1 ((p.guides v).heading a) := by
    have f : HasDifZ (later a) 0 1 (0,1) :=
      (HasDifZ.const _).pair ((HasDifZ.const _).add .id |>.congr_value (zero_add _))
    exact (f.comp (z.symm ▸ k)).congr_value (by rw [z];rfl)
  have m : Hol (route p v a) (disc t 0) :=
    r.hol.comp (f:=fun s => (v,later a s))
      ((Hol.const _).pair ((Hol.const _).pair ((Hol.const _).add .id)))
      (fun _ hs => passive g v a hs)
  refine ⟨m,d,?_⟩
  have y := (m.sub (.const ((p.guides v).Z a))).price_difZ_disc (p:=t)
    (fun _ hs => (r.near (passive g v a hs)).1.snd.price) mem_disc_self Price.one
  rw [(d.sub (.const _)).difZ] at y
  simpa using y

abbrev Singing (p : Palette) (a : Coord K) := p.r.Zone 44 1.149 (p.r.parse a)

variable {v : K} {a b : Coord K} (song : Singing q b)

section
omit [IntegrationTheory] [ShootAPI] [TransferTheory] [FilterTheory] [Drizzle.Theory]
include song

omit [ArcTheory] [ElemTheory] in
theorem hem_song : Hem q b :=
  j.partner.sheet song (by norm_num) (by norm_num)

theorem follows (k : j.singer.run (6*μ) (v,b) (v,a)) : Hem p a :=
  j.hem.mpr (j.partner.edge (j.mu.trans j.depth) song (j.run.mp k)).2

end

include song

private theorem alignment (k : j.singer.run (6*μ) (v,b) (v,a)) :
    Price (4*μ) ((p.guides v).heading a - (q.guides v).heading b) := by
  have m := cast j.singer j.chord v (j.follows song k)
  have n := cast j.partner j.drum v (j.hem_song song)
  have d (s : K) (i : s ∈ disc μ 0) :
      Price (6*μ) (route p v a s - route q v b s) := by
    have h := (j.partner.edge j.mu song (passive j.partner v b i)).2
    have t := j.singer.trust_at (j.chord.trans j.depth) v (j.hem.mpr h)
    have l : j.singer.run (6*μ) (v,later b s) (v,later a s) :=
      ⟨k.1,by
        change High _ (a.2 + s - (b.2 + s))
        rw [add_sub_add_right_eq_sub]
        exact k.2⟩
    exact ((t.near l).1.snd.sub_trans (j.near v h).1.snd.sub_symm).price
  have y := (m.hol.sub n.hol).price_difZ_disc d mem_disc_self Price.one
  rw [(m.dif.sub n.dif).difZ] at y
  exact y.mono (by linarith only [j.mu])

omit j song [ArcTheory] [ElemTheory] [Drizzle.Theory] [IntegrationTheory]
  [ShootAPI] [TransferTheory] [FilterTheory] in
private theorem normalize {x y : Pt K} {t} (d : Price t (x-y))
    (i : ExactPrice 0 (x 0)) (k : ExactPrice 0 (y 0)) (m : Price 0 y) :
    Price t ((x 0)⁻¹ • x - (y 0)⁻¹ • y) := by
  rw [show (x 0)⁻¹ • x - (y 0)⁻¹ • y =
      (x 0)⁻¹ • (x-y) + ((x 0)⁻¹ - (y 0)⁻¹) • y from by rw [sub_smul,smul_sub]; abel]
  rw [inv_sub_inv i.ne_zero k.ne_zero]
  have dy : Price t (x 0 - y 0) := d.apply 0
  rw [← neg_sub (x 0)]
  zprice [i,k,d,m,dy]

variable [LensTheory]

theorem lift (k l) (v : K) :
    ∃ a, j.singer.run (6*μ) (v,b) (v,a) ∧
      (p.half k v).win.pos a = (q.half l v).win.pos b := by
  obtain ⟨a,i,e⟩ := j.lifting v (j.hem_song song)
  refine ⟨a,i,?_⟩
  rw [j.singer.spot v k (j.follows song i),j.partner.spot v l (j.hem_song song),e]

theorem duet_direction [MatchAPI] [GenericTheory]
    (h : Hem p a) {k l}
    (e : (p.half k v).win.pos a = (q.half l v).win.pos b) :
    Price (4*μ) ((p.half k v).shot.dir a - (q.half l v).shot.dir b) := by
  obtain ⟨a',i,t⟩ := j.lift song k l v
  have r := j.follows song i
  have s := j.hem_song song
  unfold Lens.Shot.dir Lens.Shot.time
  rw [j.singer.repeat_head h r (e.trans t.symm),
    j.singer.face v k r,j.partner.face v l s]
  exact normalize (j.alignment song i) (j.singer.date v r)
    (j.partner.date v s) (cast j.partner j.drum v s).price

theorem duet_roll {k l} (turn : Turns p.r k.tau) (τ : Low μ k.tau)
    (h : Hem p a) (e : (p.half k v).win.pos a = (q.half l v).win.pos b) :
    ∃ n, IntK n ∧ High (5*μ)
      (rigRoll p.r k.tau a.1 - rigRoll p.r k.tau b.1 - n) := by
  obtain ⟨a',i,t⟩ := j.lift song k l v
  refine ⟨_,j.singer.repeat_roll h (j.follows song i) (e.trans t.symm) rfl turn,?_⟩
  rw [sub_sub_sub_cancel_left]
  rw [rigRoll,rigRoll,Rig.tile,Rig.tile,← mul_sub,← sub_div,← mul_sub]
  have d : High (6*μ) (a'.1 2 / p.r.s - b.1 2 / p.r.s) := (j.singer.run_iff.mp i).2
  have c : Price 0 (Wing.sign p.r.south : K) := by cases p.r.south;exact Price.one;exact Price.one.neg
  zprice [c,j.singer.laser,d,τ]

variable {s : Bool} (wide : Low μ p.r.w) (ν : Low μ p.r.ν)

omit j song [LensTheory] [ArcTheory] [ElemTheory] [Drizzle.Theory] [IntegrationTheory]
  [ShootAPI] [TransferTheory] [FilterTheory] in
theorem stay {x y} (h : NearOne x) (d : High 0 (y-x)) : NearOne y := by
  intro r hr
  obtain ⟨t,i,k⟩ := exists_between hr
  have e := sub_pos.mpr i
  have z := d.abs_lt (show Low 0 (K.real (t-r)) by zprice [e])
  rw [abs_of_pos (by simpa using K.real_strictMono e : 0 < K.real (t-r)),map_sub] at z
  linarith only [(abs_lt.mp z).1,h t k]

omit song [Drizzle.Theory] [IntegrationTheory] [ShootAPI] [TransferTheory]
    [FilterTheory] [LensTheory] in
theorem stroke (wide : Low μ p.r.w) (ν : Low μ p.r.ν) (k s)
    (i : j.singer.run (6*μ) (v,b) (v,a)) :
    High 0 ((p.half k v).mark s a - (p.half k v).mark s b) :=
  let m := Tint.ordinary (j.singer.holds j.mu (v,b)).snd wide ν
  (m.mark j.singer.toTaut).cost (y:=(v,a)) (j.singer.down j.depth _ i)

include wide ν

theorem hum {k l} (h : Hem p a)
    (e : (p.half k v).win.pos a = (q.half l v).win.pos b)
    (m : NearOne ((p.half k v).mark s a)) :
    NearOne ((p.half k v).mark s b) := by
  obtain ⟨a',i,t⟩ := j.lift song k l v
  rw [(j.singer.repeat_mark h (j.follows song i) (e.trans t.symm)).mark s] at m
  exact stay m (j.stroke wide ν k s i).sub_symm

theorem sustain (v k l) (m : NearOne ((p.half k v).mark s b)) :
    ∃ a, (p.half k v).win.pos a = (q.half l v).win.pos b ∧
      NearOne ((p.half k v).mark s a) :=
  let ⟨a,i,t⟩ := j.lift song k l v
  ⟨a,t,stay m (j.stroke wide ν k s i)⟩

omit song wide ν [IntegrationTheory] [TransferTheory] [FilterTheory] in
theorem same_label (k s) {l b'}
    (h : Bright ((q.half l v).light b)) (h' : Bright ((q.half l v).light b'))
    (e : b.1 = b'.1) :
    (p.half k v).mark s b = (p.half k v).mark s b' := by
  have m {c} (h : Bright ((q.half l v).light c)) : |(p.r.parse c).2| ≤ 1.142 := by
    rw [j.parse]
    exact ((j.partner.cinch l v).light_clear (glow_pos h)).time.trans (by norm_num)
  change p.r.mark b = p.r.mark b'
  simp only [Rig.mark,Rig.stencil,e,Rig.clock_eq (m h),Rig.clock_eq (m h')]

end EnsemblePair

/-! ## Both wings -/

structure Chorus (p q : Bool → Palette) (σ w u μ : ℝ) (k : Wick K) : Prop where
  pair (i) : EnsemblePair (p i) (q i) σ w u μ
  side (i) : (p i).r.south = i
  wide (i) : Low μ (p i).r.w
  ν (i) : Low μ (p i).r.ν
  turn (i) : Turns (p i).r k.tau
  τ : Low μ k.tau

namespace Chorus

variable [ArcTheory] [ElemTheory] [ShootAPI] [Drizzle.Theory] [LensTheory]
  {p q : Bool → Palette} {σ w u μ : ℝ} {k : Wick K} (c : Chorus p q σ w u μ k)
include c

theorem exchange {i j v a b} (h : Hem (p i) a) (d : Hem (q j) b) {l}
    (e : ((p i).half k v).win.pos a = ((q j).half l v).win.pos b) :
    i = j := by
  have s := (c.pair i).singer.side h (c.pair j).partner d e
  rwa [← (c.pair j).side,c.side,c.side] at s

private theorem active {l v i b} (h : Bright (((q i).half l v).light b)) :
    EnsemblePair.Singing (q i) b := by
  have d := (c.pair i).partner.cinch l v
  exact d.haze_clear (i:=false) (by rw [d.haze_light _ (glow_pos h)]; exact one_pos)

variable [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem weak [MatchAPI] [GenericTheory] [ShaftAPI]
    {f} (hf : 0 ≤ f) (l i j v) :
    Weak f μ ((p i).half k v) ((q j).half l v) where
  sep h _ _ :=
    let g := (c.pair i).singer
    (g.sep _ _ (g.lit h)).low.mono hf
  dir h d e := by
    have ha := (c.pair i).singer.lit h
    obtain rfl := c.exchange ha ((c.pair j).partner.lit d) e
    exact (c.pair i).duet_direction (c.active d) ha e

theorem rolled {cap} (hc : cap ≤ 5*μ) (l s t i j v) :
    Rolled cap s t i ((p i).half k v) ((q j).half l v) (rigRoll (p j).r k.tau) where
  phase {a b} h d e := by
    have ha := (c.pair i).singer.marked h
    obtain rfl := c.exchange ha ((c.pair j).partner.visible d) e
    obtain ⟨n,z,r⟩ := (c.pair i).duet_roll
      (((c.pair i).partner.cinch l v).haze_clear (glow_pos d)) (c.turn i) c.τ ha e
    rw [sing_note (p i) k v a.1,c.side] at r
    exact ⟨n,z,r.mono hc⟩
  agree _ d _ d' e :=
    let g := (c.pair j).partner
    g.repeat_roll (g.visible d) (g.visible d') e.symm (c.pair j).step (c.turn j)

theorem holds (l s j v) :
    Holds s (fun i => (p i).half k v) ((q j).half l v) := by
  rintro b b' bb d d' ⟨i,a,e,m⟩
  have th := m (1 / 2) (by norm_num)
  have ha := (c.pair i).singer.marked ⟨_,by norm_num,th⟩
  obtain rfl := c.exchange ha ((c.pair j).partner.lit d) e
  have h := (c.pair i).hum (c.active d) (c.wide i) (c.ν i) ha e m
  rw [(c.pair i).same_label k s d d' bb] at h
  exact ⟨_, (c.pair i).sustain (c.active d') (c.wide i) (c.ν i) v k l h⟩

omit [IntegrationTheory] [TransferTheory] [FilterTheory] in
theorem concord {i j v l a b s t}
    (h : Bright (((p i).half k v).mark s a)) (d : Bright (((q j).half l v).haze t b))
    (e : ((p i).half k v).win.pos a = ((q j).half l v).win.pos b) (w) (Δ : Bool → Launch K) :
    (Wing.sign i : K) *
      (((p i).half k w).shot.theta (a.1 + Δ i) - ((p i).half k v).shot.theta a.1) =
    rigRoll (p j).r k.tau (b.1 + Δ j) - rigRoll (p j).r k.tau b.1 := by
  obtain rfl := c.exchange ((c.pair i).singer.marked h) ((c.pair j).partner.visible d) e
  have f (v l) := sing_note (p i) k v l
  simp only [c.side] at f
  rw [mul_sub,←f,←f,roll_add,roll_add,add_sub_cancel_left,add_sub_cancel_left]

end Chorus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher
