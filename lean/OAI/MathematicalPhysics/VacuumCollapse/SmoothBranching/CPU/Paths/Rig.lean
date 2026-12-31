module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Line
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.CartoonClose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.WireAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Rigging crossings for shots

Applying the kernel theorem, with the clearances for viable traces.
Passage by passage here; we have two applications:

* arbitrary treks, with a fork between pinning and cheap contributions
  at some junctions;
* wires, with a common grid and spectrum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow

section
open scoped Ultra.LocalTools Ultra.UPar

open Ultra Param Pass Ch Geo Cal Stab Code

local notation "ly" => Budget.level YY

/-- Parameters common to all passages. -/
structure Rig where
  l : ℝ
  r : ℝ
  n : Fld
  F : Sym
  G : Ch.Grid
  M : Masks
  o : ℝ
  τ : Trial
  h : ℝ
  k : ℝ

abbrev Rig.C [Gait] [UIdx] (d : Rig) := stage d.l d.r

def Rig.shot (d : Rig) (b b' : Beam) (u u' σ σ' : ℝ) (Y X : CFld) : Shot where
  l := d.l
  r := d.r
  F := d.F
  G := d.G
  b := b
  b' := b'
  u := u
  u' := u'
  σ := σ
  σ' := σ'
  Y := Y
  X := X

namespace Rig

def impulse (d : Rig) (i : ℕ) : Bool := i == d.G.lo

def plan (d : Rig) (p : Passlet) : PassPlan :=
  ⟨d.o,d.l,d.r,d.τ,d.n,p.node,d.h,d.k,p.bow⟩

variable [Gait] [Built] [UIdx]

def scan (d : Rig) (p : Passlet) (i j : ℕ) (K : ℝ) : Scan :=
  ⟨d.C,d.F,d.G.sub i j,d.impulse i,d.M,p.left,p.right,p.δ,K,
    price (d.impulse i) d.h K p.node⟩

def via (d : Rig) (p : Passlet) (i j : ℕ) (K : ℝ) (I : Image × ℝ) : Crossing :=
  ⟨d.scan p i j K,I.1,I.2⟩

end Rig

variable [Scale]

/-- Positive wavelength. -/
structure Wave (h : Hy ℝ) : Prop where
  pos : Ev (0 < h)
  same : h ≐[ly] hh

structure Rigged [Device] [Annual] [Gait] [Graphite] (d : Hy Rig) : Prop where
  sketch : ∃ a b, Sketch d.n d.l d.r a b d.F
  origin : NearTime d.o d.l
  ticket : Ev (d.τ = actual (cal.label (cal.cycle d.o)))
  mesh : Mesh d.G d.C
  masks : AllowsAt 0 d.C d.M d.G
  wave : Wave d.h

/-- Parameters for a passage, in addition to rig. -/
structure Runway [Built] [Bench] [Stock] [Scope]
    (d : Hy Rig) (p : Hy Passlet) (i j : Hy ℕ) (K : Hy ℝ) : Prop where
  seat : Ev (d.G.Piece i j ∧ p.l = d.G.time i ∧ p.r = d.G.time j)
  pitch : Pitch d.k K
  bright : Bright p.node (metric (clean d.τ)) p.δ p.bow
  left : SoftFace p.left
  right : SoftFace p.right
  src : NearFace p.left p.bow.src (3*A)
  dst : NearFace p.right p.bow.dst (3*A)

variable {d : Hy Rig} {p : Hy Passlet} {i j : Hy ℕ} {K k : Hy ℝ}

theorem Pitch.band [Gait] {l r : Hy ℝ} (h : Pitch k K) (ok : Scale.Ok) :
    Studio.Range (stage l r) K k where
  lo := by upar [h.floor]
  hi := h.ceiling.mono fun a => a.trans (by change (1:ℝ) ≤ 1.6; norm_num)
  pos := h.pos
  freq := by
    let : Fact Scale.Ok := ⟨ok⟩
    refine ⟨h.std,?_⟩
    simp only [Real.norm_eq_abs]
    ugrow [h.high,h.pos,h.rate]

theorem Runway.placed [Built] [Bench] [Stock] [Scope] [Gait] [Device] [Drum]
    (b : Runway d p i j K)
    {x y : Hy Beam} {u v s t : Hy ℝ} {Y X : Hy CFld}
    {I : Hy (Image × ℝ)} {R ζ : Hy ℝ}
    (cl : Clearance (d.via p i j K I) R ζ) :
    Placed (d.shot x y u v s t Y X) d.M (d.via p i j K I) i j where
  slot := b.seat.mono fun a => ⟨a.1,rfl,rfl,rfl,a.2.1,a.2.2⟩
  ready := cl.ready
  studio := .of_forall rfl
  premasks := .of_forall rfl

namespace Rigged

variable [Device] [Annual] [Gait] [Graphite] [Master] [Drum] [SketchAPI]
    (dsk : Rigged d)
include dsk

theorem showing : Showing d.n d.l d.r :=
  let ⟨_,_,s⟩ := dsk.sketch; s.showing

theorem ok : Scale.Ok := dsk.showing.left.ok

theorem near (h : Ev (i ∈ Set.Icc d.G.lo d.G.hi)) :
    NearTime d.o (d.G.time i) := by
  obtain ⟨_,_,m⟩ := dsk.mesh
  refine dsk.origin.trans (dsk.showing.near (.of_mem ?_))
  filter_upwards [h,m] with _ h m
  have e := m.2.inner m.1 i h.1 h.2
  exact ⟨(le_add_of_nonneg_right m.1.le).trans e.1,e.2.trans (sub_le_self _ m.1.le)⟩

variable [DeviceOK]

theorem airing : Airing d.τ d.o :=
  ⟨dsk.origin.symm.alive dsk.showing.left,dsk.ticket⟩

variable [Bench] [Stock] [Scope] [Built] [Cal.Program]
    (b : Runway d p i j K)
include b

omit [Cal.Program] in
theorem exposed : Exposed (d.plan p) (d.scan p i j K) where
  alive := dsk.airing.alive
  near := dsk.origin
  ticket := dsk.ticket
  stage := .of_forall rfl
  kernel := dsk.sketch
  pos := dsk.wave.pos
  h := dsk.wave.same
  band := b.pitch.band dsk.ok
  hi := b.pitch.ceiling
  price := .of_forall rfl
  bright := b.bright
  src := b.left
  dst := b.right
  near_src := b.src
  near_dst := b.dst
  allows := dsk.masks.sub b.seat.left
  cuts {s t} hs ht := by
    have m : Mesh ((d.scan p i j K).grid s t) d.C := dsk.mesh.span b.seat.left
      (show Snug (p.l+s) _ from by
        unfold Snug; uswap hs
        exact b.seat.mono fun a => by dsimp only; rw [a.2.1, add_sub_cancel_left])
      (show Snug (p.r+t) _ from by
        unfold Snug; uswap ht
        exact b.seat.mono fun a => by dsimp only; rw [a.2.2, add_sub_cancel_left])
    exact ⟨m.good,m.strict⟩

variable [CartoonAPI] [CartoonCloseAPI] [Soundstage]

theorem choose_image {extra : Hy Image → Prop} (h : Imprints (d.scan p i j K) extra)
    {R ζ : Hy ℝ} (rr : Radius R) (rz : Radius ζ) :
    ∃ I : Hy (Image × ℝ), Clearance (d.via p i j K I) R ζ ∧ extra I.1 := by
  have l : NearTime d.o p.l := by
    uswap dsk.near (b.seat.mono fun a => ⟨a.1.1,a.1.2.1.le.trans a.1.2.2⟩)
    exact b.seat.mono fun a => a.2.1.symm
  have r : NearTime d.o p.r := by
    uswap dsk.near (b.seat.mono fun a => ⟨a.1.1.trans a.1.2.1.le,a.1.2.2⟩)
    exact b.seat.mono fun a => a.2.2.symm
  have med := (art_lc dsk.airing.alive).medium
  have cleanMed := (dsk.airing.story.art d.o).medium
  have tiny : hh ^ (3 * (A : ℝ)) ≺[sub] 1 := dsk.ok.strict_rpow (by upar) (by upar)
  have meet := Meet.of_mediumNear (d := .fine) med dsk.airing.art_near.medium (by
    intro x h; change x ≺[ly] 1; ugrow [tiny,h,level_le_sub])
  exact Clearance.obtain_image h b.left med l r
    ((LitFace.of_optic cleanMed l b.bright.opt_src b.bright.src b.left.sharp
      b.src tiny).switch meet.symm l)
    ((LitFace.of_optic cleanMed r b.bright.opt_dst b.bright.dst b.right.sharp
      b.dst tiny).switch meet.symm r)
    rr rz

end Rigged

/-! ## Voltage prices

Writing g for gain (voltage drop) at the next node, an unexceptional
marked lens can neutralise g. At worst we pay g, and on wire trains we
can also earn a bonus.
-/

section
omit [Scale]
variable [Built]

abbrev drop [UIdx] (n : Node) := layout.gain volts n

variable [BuiltOK] {n : Hy Node}

theorem node_std (h : Ev (n ∈ circuit.nodes)) : Std YY n :=
  (BuiltOK.std_layout.map (fun l => (l.nodes : Set Node))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) h

theorem voltage_std : Std YY ((layout.after volts),(layout.before volts),(layout.gain volts)) :=
  BuiltOK.std_layout.map₂ (show Std YY volts from by upar)
    fun l v => (l.after v,l.before v,l.gain v)

theorem drop_std (h : Ev (n ∈ circuit.nodes)) : Std YY (drop n) :=
  voltage_std.map₂ (node_std h) (fun t => t.2.2)

end

/-- Upper bound on passage price. -/
structure Tariff (k g : Hy ℝ) (c : Hy Crossing) : Prop extends Pitch k c.K where
  drop : Ev (g ≤ t/2)
  cost : c.D ≲[sub] c.K * hh ^ (1-2*ι-g)

variable [Fact Scale.Ok]

omit [Fact Scale.Ok] in
theorem Wave.rpow {h a : Hy ℝ} (w : Wave h) (s : Std YY a) (ok : Scale.Ok) :
    h ^ a ≐[sub] hh ^ a :=
  by ugrow [w.same.rpow (Budget.level_powers _) s w.pos ok.pos,level_le_sub]

theorem Runway.tariff [Gait] [Built] [Bench] [Stock] [Scope] [BuiltOK]
    (h : Runway d p i j K) (w : Wave d.h) (I : Hy (Image × ℝ)) :
    Tariff d.k (drop p.node) (d.via p i j K I) where
  toPitch := h.pitch
  drop := gain_bounds.mono fun h => (h _).2
  cost := by
    let b : Hy Bool := d.impulse i
    change price b d.h K p.node ≲[sub] K * hh ^ _
    unfold price
    have est : (if b then K⁻¹ else 1) ≲[sub] (1:Hy ℝ) := by
      rcases ev_or.mp (show Ev (b = true ∨ b = false) from .of_forall (Bool.eq_false_or_eq_true _))
        with g|g
      · have : Ev ((if b then K⁻¹ else 1) = K⁻¹) := g.mono fun g => ite_eq_left g
        ugrow [this,h.pitch.high]
      · exact .of_ev_eq (g.mono fun g => by simp [g])
    have de := w.rpow (a := -(layout.gain volts p.node + 2*ι))
      ((drop_std h.bright.mem).map₂ (show Std YY ι from by upar) (fun g i => -(g+2*i))) scaleOk
    ugrow [de,w.same,est,scaleOk.pos,level_le_sub]

namespace Tariff

variable {c : Hy Crossing} {P : Hy Screen} {g v Y : Hy ℝ}
    (t : Tariff k g c)
include t

theorem entry : c.D * c.K ≲[sub] hh ^ (-2 : ℝ) := by
  have h := scaleOk.rpow_le (a := -k+(1-2*ι-g)-k) (b := -2) (by upar [t.ceiling,t.drop])
  ugrow [t.cost,h,t.rate,scaleOk.pos]

theorem rank (e : LensGain k c.K 1 Y P.χ P.Ψ (v+c.δ) (√c.K)⁻¹) :
    Paid c P k Y v 1 := by
  have h := scaleOk.rpow_le (a := -k+(1-2*ι-g)+k/2) (b := 0) (by upar [t.ceiling,t.drop])
  exact ⟨_,_,e, by ugrow [t.cost,h,t.rate,scaleOk.pos,t.pos]⟩

theorem pay {r m x : Hy ℝ}
    (e : LensGain k c.K r Y P.χ P.Ψ (v+c.δ) m)
    (gain : m ≲[sub] (c.K * hh^x)⁻¹) :
    Paid c P k Y v (hh^(-g + (1-2*ι-x))) :=
  ⟨_,_,e, by ugrow [t.cost,gain,t.pos,scaleOk.pos]⟩

end Tariff

section
variable {c c' : Hy Crossing} {P : Hy Screen} {Y v q : Hy ℝ}

omit [Fact Scale.Ok] in
theorem Paid.mono {q' : Hy ℝ} (h : Paid c P k Y v q) (e : q ≲[sub] q') :
    Paid c P k Y v q' :=
  let ⟨_,_,l,b⟩ := h; ⟨_,_,l,b.trans e⟩

/-- Setup for junction pricing. -/
structure Booth (c c' : Hy Crossing) (ext : Hy (V 3 → V 3))
    (k g r U Y : Hy ℝ) (χ : Hy Clip) : Prop where
  patch : JointPatch c.dst c'.src c.η r
  stop : Stop r U Y χ
  port : Port c'.src c'.η ext
  tariff : Tariff k g c'

abbrev Booth.screen (c c' : Crossing) := glass c.dst c'.src

namespace Booth
variable {ext : Hy (V 3 → V 3)} {g r U : Hy ℝ} {χ : Hy Clip}
    (b : Booth c c' ext k g r U Y χ)
include b

theorem sf : Surface c'.K Y χ (c'.src.diff c.dst) :=
  b.patch.surface b.stop b.tariff.toPitch

theorem clip : ClipOK (screen c c' ext χ).clip :=
  b.port.clip b.stop.toStencil

theorem link {A B : Hy ℝ}
    (pay : ∀ v : Hy ℝ, Paid c' (screen c c' ext χ) k Y v q) (cost : A*q ≲[sub] B) :
    LinkOK c c' (screen c c' ext χ) A B :=
  ⟨b.patch.joins b.stop b.port,_,_,_,b.tariff.toPitch,b.sf,cost,pay⟩

omit b in
theorem ranked (b : Booth c c' ext k g r 1 1 χ)
    (rank : RankRadius (c'.src.diff c.dst) r) (v : Hy ℝ) :
    Paid c' (screen c c' ext χ) k 1 v 1 :=
  b.tariff.rank (b.patch.ranked b.tariff.toPitch rank b.stop _)

variable {F : Hy Focus} (mk : MarkRadius F (c'.src.diff c.dst) r)
include mk

private theorem dust_price (v : Hy ℝ) :
    Paid c' (screen c c' ext χ) k Y v (hh^(-g + (1-2*ι-k*(1-2*ι)))) :=
  b.tariff.pay (b.patch.base b.tariff.toPitch mk b.stop _) .rfl

theorem voltage (v : Hy ℝ) : Paid c' (screen c c' ext χ) k Y v (hh^(-g)) :=
  (b.dust_price mk v).mono (scaleOk.rpow_le (by upar [b.tariff.ceiling]))

theorem low (cheap : Ev (k ≤ 1-19/Λ)) (v : Hy ℝ) :
    Paid c' (screen c c' ext χ) k Y v 1 :=
  (b.dust_price mk v).mono (by
    simpa only [Real.rpow_zero] using scaleOk.rpow_le (b := 0) (a := -g+(1-2*ι-k*(1-2*ι)))
      (by upar [cheap,b.tariff.drop]))

theorem bonus {x : Hy ℝ} (xp : Ev (0 ≤ x))
    (sharp : ∀ z : Hy (V 3), Ev (z ∈ tsupport χ) → CloseLabel k (v+c'.δ) (z 0) →
      hh^x ≲[sub] F.hard z ∧ hh^x ≲[sub] U) :
    Paid c' (screen c c' ext χ) k Y v (hh^(-g+(1-2*ι-x))) := by
  obtain ⟨_,_,l,e⟩ := b.patch.bonus b.tariff.toPitch mk b.stop (scaleOk.rpow_pos x)
    (by simpa only [Real.rpow_zero] using scaleOk.rpow_le xp) sharp
  exact b.tariff.pay l e

theorem hard (sharp : ∀ z : Hy (V 3), Ev (z ∈ tsupport χ) →
      hh^(0.5:ℝ) ≲[sub] F.hard z) (v : Hy ℝ) :
    Paid c' (screen c c' ext χ) k Y v 1 :=
  (b.bonus mk (x := 0.5) (by upar) (fun z hz _ =>
    ⟨sharp z hz, .trans (scaleOk.rpow_le (by upar)) b.stop.widthU.low⟩)).mono (by
      simpa only [Real.rpow_zero] using scaleOk.rpow_le (b := 0) (a := -g+(1-2*ι-0.5))
        (by upar [b.tariff.drop]))

end Booth
end

/-! ## Marked junctions -/

omit [Fact Scale.Ok]

section
variable [Device] [DeviceOK]

theorem echo_near (o : Hy ℝ) (ok : Scale.Ok) : NearTime o (cal.time (cal.cycle o)) :=
  (NearTime.of_lim ok (cycle_delay o)).symm

theorem airing_here [Annual] {τ : Hy Trial} {o s : Hy ℝ} (a : Airing τ o) (n : NearTime s o) :
    Here s τ :=
  ⟨_,n.trans (echo_near o a.alive.ok),a.ticket⟩

end

variable [Built] [Ribbons] [Device] [Annual]

structure Site (s : Hy Spark) : Prop where
  valid : Ev s.Valid
  alive : Alive s.time

def issue [UIdx] (s : Spark) := actual (cal.label s.echo)

def shape [UIdx] (s : Spark) := (issue s).focus s.link

namespace Site

variable [Bench] [Stock] [Colors] [Cal.Program] [RibbonsOK]
    {s : Hy Spark} (h : Site s)
include h

theorem echo : Ev (cal.cycle s.time = s.echo) := by
  filter_upwards [RibbonsOK.timing.time_face,h.valid] with _ t v
  have e := t (.link s.link .stable) (circuit.link_mem_sockets.mpr v) s.echo
  exact cal.cycle_eq_iff.mpr ⟨e.1.le,e.2⟩

variable [DeviceOK]

theorem cycle : AliveCycle s.echo :=
  AliveCycle.congr_cycle h.alive.year h.echo

theorem against : Against (farFace s) s.face :=
  let q := RibbonsOK.sharp h.cycle
  ⟨q.sharp (h.valid.mono fun v => circuit.link_mem_sockets.mpr v),
   q.sharp (h.valid.mono fun v => circuit.link_mem_sockets.mpr v),
   filter_all _ => ⟨(¡RibbonsOK.timing.center_link) _ ¡h.valid _,
     (¡q.side_link) _ ¡h.valid⟩⟩

theorem lens : LensLike (shape s) (s.face.diff (farFace s)) :=
  (RibbonsOK.focused h.cycle).lens h.valid

theorem phase : Ev (s.face.phase s.face.center = 0) :=
  filter_all _ => (¡(RibbonsOK.sharp h.cycle).phase_stable) _ ¡h.valid

theorem here : Here s.time (issue s) :=
  ⟨cal.cycle s.time,echo_near s.time h.alive.ok,h.echo.mono fun e => by dsimp only; rw [e]; rfl⟩

variable [AnnualOK]

theorem live : Trial.Live (issue s) := h.cycle.live

theorem local_lens : Ev ((issue s).Lens s.link) :=
  h.live.lens h.valid

theorem patch {f g : Hy Face} {η : Hy ℝ}
    (l : Ev (farFace s = f)) (r : Ev (s.face = g)) (rad : Radius η) :
    ∃ ρ : Hy ℝ, JointPatch f g η ρ ∧ MarkRadius (shape s) (g.diff f) ρ := by
  let : Fact Scale.Ok := ⟨h.alive.ok⟩
  obtain ⟨ρ,p,m⟩ := h.against.marked h.lens (h.live.shapeOK h.valid) rad
  refine ⟨ρ,?_,?_⟩
  · uswap p; exact filter_all _ => Prod.ext ¡l ¡r
  · uswap m
    exact filter_all _ => by rw [¡l,¡r]

theorem close {o : Hy ℝ} {τ : Hy Trial} (a : Airing τ o) (n : NearTime s.time o) :
    Trial.Close (issue s) τ := by
  have adj := h.alive.year.adj_time (u := o) ((n.mono level_le_powb).trans
    (h.alive.ok.L_sub.1.mono sub_le_powb))
  exact ((AliveCycle.plate h.alive.year).close (AliveCycle.plate a.alive.year) adj).congr
    (h.echo.mono fun e => by rw [e]; rfl) (a.ticket.mono Eq.symm)

end Site

end

section

open Ultra Param Pass Ch Geo Bichar Set
local notation "ly" => Budget.level YY

/-! ## Sampling at junctions -/

variable [Scale] [Clock] [Drum] [Gait]

/-- Clip coordinates at a trace cut and at the corresponding beam. -/
structure Reading (f : Hy Face) (x : Hy (V 4)) (z : Hy (V 3)) (d : Hy ℝ) : Prop where
  small : ‖z‖ ≺[ly] 1
  gap : ‖z - f.uv x‖ ≲[sub] d

section
omit [Clock] [Drum] [Gait]

namespace Reading

variable {f : Hy Face} {x : Hy (V 4)} {z : Hy (V 3)} {d : Hy ℝ}
    (r : Reading f x z d)
include r

theorem phase : z 0 - f.phase x ≲[sub] d :=
  .trans (.of_abs_le (.of_forall fun {_} => by
    rw [abs_norm]
    exact norm_le_pi_norm (z - f.uv x) 0)) r.gap

theorem side : ‖sp z - f.side (sp x)‖ ≲[sub] d :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall fun {_} => by
    rw [← Face.sp_uv]
    exact norm_sp_le (z - f.uv x))) r.gap

end Reading
end

variable {T : Hy Trace} {D : Hy Shot}

theorem Sample.read [Built] [TravelAPI] [ClockOK] {t : Hy ℝ} {p : Hy Phase}
    (h : Sample T t p) (v : Viable D T) {f : Hy Face} (s : SharpFace f)
    {η : Hy ℝ} {ext : Hy (V 3 → V 3)} (a : Port f η ext)
    (gl : (T.f.beam g₀ t).gap f.stamp ≺[ly] 1) (e : Ev (t = f.center 0)) :
    Reading f (T.f.x t) (ext p.1) (hh^(0.45*D.u')) := by
  let y : Hy (V 4) := tx t p.1
  have eq : Ev (‖y - T.f.x t‖ = ‖p.1 - (T.f t).1‖) := .of_forall fun {_} => by
    change ‖tx t p.1 - tx t (T.f t).1‖ = _
    rw [← tx_sub,norm_tx,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
  have hx : Close .fine (T.f.x t) f.center := (show Glint .fine (T.f.beam g₀ t) f.stamp from gl).pos
  have hy : Close .fine y f.center :=
    ((Close.tx (.refl t) (show Close .fine p.1 (T.f t).1 from h.position v))).trans hx
  have yu := a.identify s hy (show Ev (y 0 = _) from e)
  have eq' : Ev (ext p.1 = sp (f.chart y)) := yu.mono fun q => by
    rw [Face.sp_chart,← q]
    dsimp only [y]
    rw [sp_tx]
  constructor
  · have e : Ev (‖ext p.1‖ ≤ ‖f.chart y‖) :=
      eq'.mono fun e => by rw [e]; exact norm_sp_le _
    ugrow [e,s.chart_small hy]
  · refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      (((s.chart_lip hy hx).mono level_le_sub).trans ?_)
    · exact eq'.mono fun e => by
        rw [e,← Face.sp_chart]
        exact norm_sp_le (f.chart y - f.chart (T.f.x t))
    · have g := h.gap.trans (v.kick h.at_time)
      unfold phaseErr at g
      ugrow [eq,g,v.travels.follows.pos h.at_time]

end

/-! ## Grid constructions

* For arbitrary through tracks, we have a finite menu of passage
  times modulo a period. Use a grid including these.
* On wires we use a common ruler; the endpoints need only be near ticks.
-/

open scoped RealArith
open Ultra Param Pass Ch Geo Set

/-- Robust interior lookup property of a grid. -/
def Lists (G : Grid) (F : Finset ℝ) (P : ℝ) : Prop :=
  ∀ x, OnMenu F P x → x ∈ Icc (G.start + 1) (G.stop - 1) →
    ∃ i ∈ Ioo G.lo G.hi, x = G.time i

namespace Snap

private def Apart (F : Finset ℝ) (P w : ℝ) : Prop :=
  ∀ x y, OnMenu F P x → OnMenu F P y → |x-y| ≤ 2*w → x = y

variable {F : Finset ℝ} {P u : ℝ}

private theorem apart (hp : 0 < P) (h : ∀ x ∈ F, 0 < x ∧ x < P) (u : ℝ) (hu : 0 < u) :
    ∃ w, 0 < w ∧ 4*w ≤ min 1 u ∧ Apart F P w := by
  let S := insert (0:ℝ) F
  let d (p : ℝ × ℝ) := if p.1=p.2 then (1:ℝ) else |p.1-p.2|
  have sn : (S ×ˢ S).Nonempty := ⟨(0,0),by simp [S]⟩
  obtain ⟨p,_,m⟩ := Finset.exists_min_image _ d sn
  have dp : 0 < d p := by
    unfold d; split
    · exact one_pos
    · exact abs_pos.mpr (sub_ne_zero.mpr ‹_›)
  let w := min (d p) (min 1 u) / 4
  have sep {x y} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : 2*w < |x-y| := by
    have g := m (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
    rw [show d (x,y) = _ from ite_eq_right ne] at g
    unfold w; rarith [g,dp,min_le_left (d p) (min 1 u)]
  have gap {x y : ℝ} (hx : x ∈ F) (hy : y ∈ F) {i j : ℤ} (lt : i < j) :
      x + i*P + 2*w < y + j*P := by
    have yp := (h y hy).1
    have a := sep (Finset.mem_insert_of_mem hy) (Finset.mem_insert_self ..) yp.ne'
    rw [sub_zero,abs_of_pos yp] at a
    have b : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt
    rarith [a, (h x hx).2,mul_le_mul_of_nonneg_right b hp.le]
  refine ⟨w,by unfold w; positivity,by
    unfold w; rarith [min_le_right (d p) (min 1 u)], ?_⟩
  rintro _ _ ⟨x,hx,i,rfl⟩ ⟨y,hy,j,rfl⟩ e
  rcases lt_trichotomy i j with lt|rfl|lt
  · rarith [gap hx hy lt,(abs_le.mp e).1]
  · rw [add_sub_add_right_eq_sub] at e
    by_cases ne : x = y
    · rw [ne]
    · exact ((sep (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) ne).not_ge e).elim
  · rarith [gap hy hx lt,(abs_le.mp e).2]

private structure Mark (F : Finset ℝ) (P w c x : ℝ) : Prop where
  lo : c-w/2 ≤ x
  hi : x < c+w/2
  menu : x ≠ c → OnMenu F P x
  pick (y) : OnMenu F P y → c-w/2 ≤ y → y < c+w/2 → y = x

variable {w : ℝ}

private theorem Apart.mark (h : Apart F P w) (hw : 0 < w) (c : ℝ) :
    ∃ x, Mark F P w c x := by
  by_cases e : ∃ x, OnMenu F P x ∧ c-w/2 ≤ x ∧ x < c+w/2
  · obtain ⟨x,hx,a,b⟩ := e
    refine ⟨x,a,b, fun _ => hx,fun y hy l r => h y x hy hx ?_⟩
    exact abs_le.mpr ⟨by rarith [l,b,hw], by rarith [a,r,hw]⟩
  · exact ⟨c,by rarith [hw],by rarith [hw],fun ne => (ne rfl).elim,
      fun y hy a b => (e ⟨y,hy,a,b⟩).elim⟩

private theorem Apart.lower (h : Apart F P w) (hw : 0 < w) {c d x y : ℝ} (d0 : d ≥ c+w)
    (r : x < c+w/2) (l : d-w/2 ≤ y)
    (mx : c < x → OnMenu F P x) (my : y < d → OnMenu F P y) :
    (d-c)/2 ≤ y-x := by
  by_contra! e
  exact (show x < y by rarith [r,l,d0]).ne
    (h x y (mx (by rarith [l,d0,e])) (my (by rarith [r,d0,e]))
    (abs_le.mpr ⟨by rarith [r,l,e,d0], by rarith [r,l,d0,hw]⟩))

private theorem index (hw : 0 < w) (sm : 4*w ≤ 1) (s t : ℝ) (n : ℕ) (hi : t < s+n*w+w)
    (y : ℝ) (a : s+1 ≤ y) (b : y ≤ t-1) :
    ∃ i ∈ Ioo 0 n, s+i*w-w/2 ≤ y ∧ y < s+i*w+w/2 := by
  obtain ⟨k,rfl'⟩ : ∃ k : ℤ, round ((y-s)/w) = k := ⟨_,rfl⟩
  obtain ⟨l,r⟩ := round_eq_iff.mp rfl'
  rw [le_div_iff₀ hw] at l
  rw [div_lt_iff₀ hw] at r
  have kp : (0:ℝ) < k := (mul_lt_mul_iff_of_pos_right hw).mp (by rarith [a,r,sm])
  have kn : (k:ℝ) < n := (mul_lt_mul_iff_of_pos_right hw).mp (by rarith [b,l,hi,sm])
  have kp' : 0 < k := by exact_mod_cast kp
  have kn' : k < n := by exact_mod_cast kn
  refine ⟨k.toNat,⟨by omega,by omega⟩,?_⟩
  rw [show (k.toNat:ℝ) = k by exact_mod_cast Int.toNat_of_nonneg kp'.le]
  exact ⟨by rarith [l],by rarith [r]⟩

private theorem spacing (h : Apart F P w) (hw : 0 < w) (wu : 4*w ≤ u)
    (s : ℝ) (n : ℕ) (T : ℕ → ℝ) (l : T 0 = s) (r : s+n*w ≤ T n ∧ T n < s+n*w+w)
    (m : ∀ i ∈ Ioo 0 n, Mark F P w (s+i*w) (T i))
    (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) :
    T j - T i ∈ Icc (w/2 * (j-(i:ℝ))) ((u-w/2) * (j-(i:ℝ))) := by
  obtain rfl | ij := ij.eq_or_lt
  · simp
  have left : s+i*w-w/2 ≤ T i ∧ T i < s+i*w+w/2 ∧ (s+i*w < T i → OnMenu F P (T i)) := by
    rcases (Nat.zero_le i).eq_or_lt with e|pos
    · rw [← e,l,Nat.cast_zero,zero_mul,add_zero]
      exact ⟨by rarith [hw],by rarith [hw],fun h => (lt_irrefl _ h).elim⟩
    have g := m i ⟨pos,ij.trans_le jn⟩
    exact ⟨g.lo,g.hi,fun q => g.menu q.ne'⟩
  have right : s+j*w-w/2 ≤ T j ∧ T j < s+j*w+w ∧ (T j < s+j*w → OnMenu F P (T j)) := by
    rcases jn.eq_or_lt with e|lt
    · rw [e]
      exact ⟨le_trans (by rarith [hw]) r.1,r.2, fun h => (h.not_ge r.1).elim⟩
    have g := m j ⟨Nat.zero_le i |>.trans_lt ij,lt⟩
    exact ⟨g.lo,lt_trans g.hi (by rarith [hw]),fun q => g.menu q.ne⟩
  have d : 1 ≤ j-(i:ℝ) := by rw [le_sub_iff_add_le']; exact_mod_cast ij
  have bound := le_mul_of_one_le_left hw.le d
  constructor
  · rarith [h.lower hw (by rarith [bound]) left.2.1 right.1 left.2.2 right.2.2]
  · rarith [bound, hw,left.1,right.2.1,
      mul_le_mul_of_nonneg_right wu (zero_le_one.trans d)]

private theorem grid (C : Studio) (h : Apart F P w) (hw : 0 < w) (wu : 4*w ≤ min 1 C.step)
    (s t : ℝ) (l : C.lo+1 ≤ s) (r : t ≤ C.hi-1) (gap : 1 ≤ t-s) :
    ∃ G : Grid, Fenced G C (w/2) ∧ G.start = s ∧ G.stop = t ∧ Lists G F P := by
  obtain ⟨one,step⟩ := le_min_iff.mp wu
  let n := ⌊(t-s)/w⌋₊
  have lo := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (zero_le_one.trans gap) hw.le))
  have hi := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one ((t-s)/w))
  change (n:ℝ)*w ≤ _ at lo
  change _ < ((n:ℝ)+1)*w at hi
  have nz : 0 < n := by
    by_contra! q
    rw [Nat.eq_zero_of_le_zero q,Nat.cast_zero] at hi
    rarith [hi,gap,one]
  choose y m using h.mark hw
  let T (i : ℕ) := if i=0 then s else if i=n then t else y (s+i*w)
  have L : T 0 = s := ite_eq_left rfl
  have R : T n = t := by simp [T,nz.ne']
  have M : ∀ i ∈ Ioo 0 n, Mark F P w (s+i*w) (T i) := by
    intro i g
    simpa only [T,ite_eq_right g.1.ne',ite_eq_right g.2.ne] using m (s+i*w)
  let G : Grid := {time := T, lo := 0, hi := n}
  change G.start = _ at L
  change G.stop = _ at R
  refine ⟨G,⟨nz,by rw [L]; rarith [l,one],by rw [R]; rarith [r,one],?_⟩,L,R,?_⟩
  · intro i j _ ij jn
    exact spacing h hw step s n T L (by rw [show T n = t from R]; constructor <;> rarith [lo,hi])
      M i j ij jn
  · intro x hx hx'
    rw [L,R] at hx'
    obtain ⟨i,mi,a,b⟩ := index hw one s t n (by rarith [hi]) x hx'.1 hx'.2
    exact ⟨i,mi,(M i mi).pick _ hx a b⟩

end Snap

theorem grid_listing [Gait] [Tempo] {F : Hy (Finset ℝ)} {P l r s t : Hy ℝ}
    (sp : Std YY P) (pos : Ev (0 < P))
    (sf : Std YY F) (h : Ev (∀ x ∈ F, 0 < x ∧ x < P))
    (room : Ev (l+1 ≤ s ∧ t ≤ r-1 ∧ 1 ≤ t-s)) :
    ∃ G : Hy Grid, Mesh G (stage l r) ∧ Ev (G.start = s ∧ G.stop = t ∧ Lists G F P) := by
  have std : Std YY (fun w => 0 < w ∧ 4*w ≤ min 1 Gait.step ∧ Snap.Apart F P w) := by
    ustd [sp,sf,Tempo.step_std]
  obtain ⟨w,sw,good⟩ := std.ev_exists.mp (filter_all _ =>
    Snap.apart ¡pos ¡h _ ¡Tempo.step_pos)
  obtain ⟨G,g⟩ := ev_exists.mp (filter_all _ =>
    Snap.grid (stage l r) (¡good).2.2 (¡good).1 (¡good).2.1 s t
      (¡room).1 (¡room).2.1 (¡room).2.2)
  exact ⟨G,⟨_,sw.map (·/2),filter_all _ => ⟨half_pos (¡good).1,(¡g).1⟩⟩,g.right⟩

/-- Choose an interior cut when possible. -/
def cutAt (G : Grid) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ i ∈ Ioo G.lo G.hi, t = G.time i then h.choose else G.lo

theorem Lists.cut {G : Grid} {F : Finset ℝ} {P : ℝ} (h : Lists G F P)
    (x : ℝ) (m : OnMenu F P x) (deep : x ∈ Icc (G.start + 1) (G.stop - 1)) :
    cutAt G x ∈ Ioo G.lo G.hi ∧ x = G.time (cutAt G x) := by
  rw [cutAt,dite_eq_left (h x m deep)]
  exact (h x m deep).choose_spec

/-! ### Using the ruler -/

variable [Ruler]

structure Frame [UIdx] (G : Grid) (i j : ℤ) : Prop extends Ruler.Fits G i j where
  zero : G.lo = 0

theorem frame_grid [Cal.Device] [Gait] [Tempo] [RulerOK]
    {i j : Hy ℤ} {s t l r : Hy ℝ} (h : Ev (i < j))
    (room : Ev (l+0.5 ≤ s ∧ t ≤ r-0.5))
    (left : Ev (|s - Ruler.tick i| ≤ Ruler.size/10))
    (right : Ev (|t - Ruler.tick j| ≤ Ruler.size/10)) :
    ∃ G : Hy Grid, Mesh G (stage l r) ∧ Ev (Frame G i j ∧ G.start = s ∧ G.stop = t) := by
  let G : Hy Grid := (Ruler.grid i j).ends s t
  have g : Ev (Frame G i j ∧ G.start = s ∧ G.stop = t) := by
    filter_upwards [h] with _ h
    have f := Ruler.fits_grid h.le
    exact ⟨⟨f.ends s t,rfl⟩,Grid.ends_start ..,Grid.ends_stop _ _ _ (f.nonempty h)⟩
  refine ⟨G,⟨_,RulerOK.std_size.map (·/2),?_⟩,g⟩
  filter_upwards [g,h,room,left,right,RulerOK.law,Tempo.step_le_one]
    with _ g h room lft rgt law step
  have ps := law.pos
  have d := law.small
  have half : (0.5:ℝ) = 1/2 := by norm_num
  have f := g.1.toFits
  refine ⟨half_pos law.pos,f.nonempty h,?_,?_,fun a b ha ab hb => ?_⟩
  · change l+_ ≤ _
    rw [g.2.1]
    rarith [room.1,d,step, half]
  · change _ ≤ r-_
    rw [g.2.2]
    rarith [room.2,d,step, half]
  · obtain ⟨a',b'⟩ := f.spacing law (by rwa [g.2.1]) (by rwa [g.2.2]) ha ab hb
    exact ⟨a',b'.trans (mul_le_mul_of_nonneg_right (by change _ ≤ Gait.step - _; rarith [d,ps])
      (sub_nonneg.mpr (by exact_mod_cast ab)))⟩

namespace Frame

variable [UIdx] {G : Grid} {i j a b : ℤ} (f : Frame G i j)
include f

theorem piece (ia : i ≤ a) (ab : a < b) (bj : b ≤ j) :
    G.Piece (a-i).toNat (b-i).toNat := by
  have := f.count
  have := f.zero
  unfold Grid.Piece
  omega

theorem sub (ia : i ≤ a) (ab : a < b) (bj : b ≤ j) :
    Ruler.Fits (G.sub (a-i).toNat (b-i).toNat) a b := by
  have p := f.piece ia ab bj
  have := f.zero
  exact f.toFits.sub p.1 p.2.2 (by omega) (by omega)

theorem first : (i-i).toNat = G.lo := by rw [f.zero,sub_self]; rfl
theorem last : (j-i).toNat = G.hi := by
  rw [← f.count, f.zero]
  simp

theorem inner (ia : i < a) (aj : a < j) :
    (a-i).toNat ∈ Ioo G.lo G.hi ∧ G.time (a-i).toNat = Ruler.tick a := by
  have := f.zero
  have := f.count
  exact ⟨⟨by omega,by omega⟩,f.toFits.tick_eq (by omega) (by omega) (by omega)⟩

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
