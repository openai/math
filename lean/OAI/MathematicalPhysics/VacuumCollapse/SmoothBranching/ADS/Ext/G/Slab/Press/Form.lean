module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Quarto

/-!
# Setting the forms

For a press request, set up a single (really indexed) batch, valid
on **all** the stamped pages at once.

The output at a translated copy needn't run the machine again on
different real data. To reuse the old page, only a *symbolic*
relocation is required (e.g. a common period of the metric and the
force), not exact periodicity of input lifts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Bill Ax Cal Ultra Filter Topology MeasureTheory ZoomCalc
open scoped ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Shutter
open SlabFG (stamp Paper tube plate)

variable [Zoom]

def Hush (δ t : ℝ) : Set X4 :=
  {x | x 0 - t ∈ Set.Icc (-100) (-90) ∨ depth x ≤ δ}

def center (t : ℝ) (G : Field4) : Field4 := fun x => G (x + hop t)

/-- All parameters and the raw inputs. -/
structure Job where
  d : Day
  r : ℝ
  p : ℝ
  e : K
  e' : K
  C : ℝ
  m : Machine C
  f : FK
  gIn : Hy Field4
  fIn : Hy Field4
  paper : Paper d e r p f
  ready : Ready d e e' r C m
  g_in : ModelsOn d.g gIn Set.univ
  f_in : ModelsOn f fIn Set.univ

namespace Job

variable (w : Job)

def q : ℝ := w.p + 0.57 * w.d.k

def base : Hy Field4 :=
  engrave (stepR (w.r+1)) ∅ w.gIn

def F : Hy (ℝ → Field4) :=
  fun t => engrave (stepR (w.r+1)) (Hush (stepR w.r) t) w.fIn

def page : Hy (ℝ → Page) :=
  fun t => ⟨gate w.d w.e w.e', stepR w.r, center t w.base, center t (w.F t)⟩

def roll : Hy (ℝ → Field4) :=
  fun t => w.m.printOn w.r w.p w.q (w.page t)

structure Cursor (j : K) (t : Hy ℝ) : Prop where
  num : IntK j
  stamp : Reads (SlabFG.stamp w.d j) t

variable {j : K} {t : Hy ℝ} {X : XK} {x : Hy X4}

theorem foundation : Foundation (w.page t).cell w.r :=
  w.ready.foundation _ _

theorem symm :
    Ev (∀ x, ((w.page t).g x).IsSymm ∧ ((w.page t).f x).IsSymm) :=
  .of_forall fun _ => ⟨duplex_sym _,duplex_sym _⟩

theorem discount : Discount w.r w.p (w.d.k-w.r) w.q := by
  refine ⟨w.ready.positive.le, ?_⟩
  unfold q
  linarith only [w.ready.high, w.ready.rate.2]

theorem divergence_margin : w.q + 3*w.r ≤ w.p + 0.58*w.d.k := by
  unfold q
  linarith only [w.ready.high, w.ready.rate.2]

theorem residual_margin : w.p + 0.56*w.d.k ≤ w.q - 5*w.r - 5 := by
  unfold q
  linarith only [w.ready.high, w.ready.rate.2]

theorem clean (c : w.Cursor j t) (h : Reads X x) (he : Ev (x ∈ Hush (stepR w.r) t)) :
    w.f X = 0 := by
  rcases ev_or.mp he with a|b
  · have r := (h 0).sub c.stamp
    refine w.paper.early X ⟨j,c.num,0,.zero,?_⟩
    rw [sub_zero, add_zero]
    exact ⟨(Reads.ofNat 100).neg.le r (a.mono fun u => u.1),
      r.le (.neg (.ofNat 90)) (a.mono fun u => u.2)⟩
  exact w.paper.hole X ((read_depth h).le (.mon _) b)

/-! ## Blank regions and seated times -/

omit [Zoom] in
theorem hush_ball {x : X4} {t η δ : ℝ} (hη : η ≤ 1/100) (hδ : 8*η ≤ δ)
    (h : depth x ≤ δ/2 ∨ x 0 ∈ Set.Icc (-99.95) (-91)) :
    Metric.closedBall (x + hop t) (2*η) ⊆ Hush δ t := by
  intro y hy
  have d : ‖y - (x + hop t)‖ ≤ 2*η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  rcases h with h|⟨lo,hi⟩
  · right
    have a := depth_lip y (x + hop t)
    rw [show depth (x+hop t) = depth x by simp [depth]] at a
    linarith only [h,d,hδ,(abs_le.mp a).2]
  left
  have g := (norm_le_pi_norm (y - (x+hop t)) 0).trans d
  simp at g
  constructor <;> linarith only [abs_le.mp g, lo, hi, hη]

theorem hush [FilterTheory] (h : Ev (depth x ≤ stepR w.r / 2 ∨
    x 0 ∈ Set.Icc (-99.95) (-91))) : Ev ((w.page t).f =ᶠ[𝓝 x] 0) := by
  have a : Ev (stepR (w.r+1) ≤ 1/100) := by eprice [w.ready.positive]
  have b : Ev (8*stepR (w.r+1) ≤ stepR w.r) := by eprice []
  filter_upwards [h,a,b] with _ g e d
  exact (continuousAt_id.add continuousAt_const).eventually
    (engrave_zero (stepR_pos _) (hush_ball (t := t) e d g) w.fIn)

variable {y v : Hy X4}

theorem timing (hy : Ev ((w.page t).cell.Within y)) (hv : ‖v‖ ≺[thin] 1) :
    Ev (|((w.page t).a.seat v y) 0| ≤ 99.95 ∧
        ((w.page t).a.m * y 0 < -92 → ((w.page t).a.seat v y) 0 ≤ -91)) := by
  have hv' : Ev (‖v‖ ≤ 1/20) := by eprice [hv]
  filter_upwards [hy,hv'] with _ d e
  have h : |(w.page t).a.m * y 0| ≤ 99.9 := d.2
  have b : |v 0| ≤ 1/20 := (norm_le_pi_norm v 0).trans e
  rw [Rim.seat_time]
  exact ⟨(abs_sub ..).trans (by linarith only [b,h]),
    fun a => by linarith only [a,(abs_le.mp b).1]⟩

/-! ## Quality of the forms -/

variable [TransferTheory] [FilterTheory]

theorem stock : Stock 0 w.r w.d.g w.base :=
  engrave_stock w.ready.ground.stored ((by norm_num : σG/100 ≤ σG).trans w.ready.rate.1)
    w.ready.positive.le w.ready.ground.symm w.g_in (fun _ h => h.exists.elim (fun _ => False.elim))

theorem force_stock (c : w.Cursor j t) : Stock w.p w.r w.f (w.F t) :=
  engrave_stock w.paper.stored le_rfl w.ready.positive.le w.paper.symm w.f_in (w.clean c)

theorem agreement (c : w.Cursor j t) :
    Agreement (w.page t).cell w.C w.m.η (advance t w.d.raw) (opening w.e w.e') where
  nominal := w.ready.nominal.mono fun g => g.advance _
  radial := .of_forall rfl
  matchAt y hy := by
    obtain ⟨_,hx⟩ := read_vector ((w.foundation.reader hy).safe.size)
    exact ⟨_, by eprice [w.ready.high],
      Lens.translate (t := hop t) ((w.ready.gap w.stock (hx.add (read_hop c.stamp))).low
        (by decide))⟩

end Job

/-! ## Relocation -/

/-- A paging offset preserving both the metric and the force. -/
structure Move (d : Day) (f : FK) (T U : K) : Prop where
  metric (x : XK) : d.g (x + hop (T-U)) = d.g x
  force (x : XK) : f (x + hop (T-U)) = f x

theorem hop_zero : hop (0:K) = 0 := by simpa using hop_sub (0:K) 0

theorem Move.refl {d : Day} {f : FK} {T : K} : Move d f T T where
  metric _ := by simp [hop_zero]
  force _ := by simp [hop_zero]

theorem Stock.center {p r : ℝ} {g : FK} {G : Hy Field4} {T U : K} {t u : Hy ℝ}
    (s : Stock p r g G) (ht : Reads T t) (hu : Reads U u)
    (m : ∀ x, g (x + hop (T-U)) = g x) {X : XK} :
    Marks X (hop u) g (center t G) := by
  apply Stock.marks (p := p) (r := r)
  simpa only [Press.center,hop_sub,sub_add_eq_add_sub,add_sub_assoc] using s.shift (read_hop (ht.sub hu)) m

namespace Job.Cursor

variable [TransferTheory] [FilterTheory] [PorchTheory]
variable {w : Job} {j : K} {t : Hy ℝ} (c : w.Cursor j t) {X : XK} {x : Hy X4}
include c

local notation "T" => SlabFG.stamp w.d j
local notation "p" => w.page t

/-! ## Sampling and obtaining the sheet -/

theorem sample (a : Address T t X x) (b : Border w.d w.e w.r X) :
    Session.Sample w.d (p).g w.r X (hop t) x where
  hx := a.reads
  z := marks_factor (b.room w.ready.toRun).lt
  g := w.stock.center c.stamp c.stamp (Move.refl (f := w.f)).metric
  det := b.det w.ready.toRun
  rapid := (w.stock.rapid a.reads).translate.mono (by eprice [])
  factor := b.factor w.ready.toRun a
  price := b.defect w.ready.toRun

theorem glimpse (a : Address T t X x) (b : Border w.d w.e w.r X)
    (hx : X ∈ tube w.d w.e (-100) 100) :
    Glance p w.p (w.d.k-w.r) (w.q+3*w.r) x := by
  have m := c.sample a b
  have f := w.force_stock c
  refine
    { metric := (w.ready.metric w.stock a.reads).translate
      low := m.low, fast := m.rapid
      source := (f.rapid a.reads).translate
      error := ?_
      either := ?_ }
  · apply w.ready.error (t := hop t)
    intro v hv
    obtain ⟨Y,s,h⟩ := a.nudge b w.ready.positive.le v hv
    exact ⟨Y,c.sample s h⟩
  · rcases ev_or.mp (.of_forall (le_total (depth x) (stepR w.r / 2))) with l|r
    · exact .inl (w.hush (l.mono Or.inl))
    refine .inr ⟨show stepR w.r ≲[thin] depth x by eprice [r],?_⟩
    have k : Marks X (hop t) w.f (p).f :=
      f.center c.stamp c.stamp (Move.refl (d := w.d)).force
    exact (m.report.drain k).price_norm_iff.mp ((w.paper.small X hx).mono w.divergence_margin)

theorem sheet : Sheet p w.r w.p (w.d.k-w.r) w.q where
  toFoundation := w.foundation
  sym := w.symm
  contents hy hv := by
    obtain ⟨Y,a,b,z⟩ := w.ready.outlet (w.foundation.seated hy hv) c.stamp
    refine c.glimpse a b ⟨b.ice z,j,c.num,0,.zero,?_⟩
    rw [sub_zero,add_zero]
    have h := w.timing hy hv
    exact ⟨((Reads.ofNat 100).neg).le a.time (h.mono fun u =>
      le_trans (by norm_num) (abs_le.mp u.1).1),
      a.time.le (.ofNat 100) (h.mono fun u => (abs_le.mp u.1).2.trans (by norm_num))⟩
  blank hy hv ht := by
    have h := w.timing hy hv
    exact (w.hush ((h.and ht).mono fun u =>
      Or.inr ⟨(abs_le.mp u.1.1).1,u.1.2 u.2⟩)).mono (fun h => h.self_of_nhds)

end Job.Cursor

/-! ## Batch guarantee -/

def hoodBox (r : ℝ) (x : Hy X4) : Hy Shutter.Box := ⟨x,stepR r⟩

def relative (H : Field4) : Field4 := fun x => (depth x)⁻¹ • H x

structure Success (d : Day) (f : FK) (p r : ℝ) (X : XK) (u : Hy ℝ)
    (x : Hy X4) (H : Hy Field4) : Prop where
  screen : Screen (hoodBox r x)
  symm : Ev ((H x).IsSymm)
  early : Ev (x 0 ≤ -94) → Ev (H x = 0)
  span : Span (p-d.tickCost) (fun v => relative H ((hoodBox r x).U v))
  solved {h : FK} (s : Marks X (hop u) h H) :
    Price (p + 0.56*d.k) (f X + SlabFG.vary d h X)

structure Batch (d : Day) (e' : K) (f : FK) (p r : ℝ)
    (roll : Hy (ℝ → Field4)) : Prop where
  pos : 0 < r
  serve {X : XK} {j U : K} {t u : Hy ℝ} {x : Hy X4}
    (hj : IntK j) (base : Reads (SlabFG.stamp d j) t)
    (reloc : Move d f (SlabFG.stamp d j) U) (a : Address U u X x)
    (ice : X ∈ d.booth.Ice e') (wall : 0 < G.z X)
    (time : Ev (|x 0| ≤ 99.1)) : Success d f p r X u x (roll t)

variable [TransferTheory] [FilterTheory] [PorchTheory] [EE.Theory] [WAction.Theory]

theorem Job.batch (w : Job) : Batch w.d w.e' w.f w.p w.r w.roll where
  pos := w.ready.positive
  serve {X j U t u x} hj base move a ice wall time := by
    have win : Window (w.page t).cell w.r x := w.ready.window _ _ a ice wall time
    have c : w.Cursor j t := ⟨hj,base⟩
    have s := w.m.edition c.sheet w.discount (w.agreement c) win
    refine ⟨win.screen,s.sym,s.early,?_,?_⟩
    · intro v hv
      have margin : 7*w.r ≤ w.d.tickCost := by
        unfold Day.tickCost
        linarith only [w.ready.rate.2, w.ready.high]
      exact (s.relative v hv).mono (by eprice [margin])
    intro h m
    have b := w.ready.later_border ice wall
    have g : Report X (hop u) x w.d.g (w.page t).g :=
      ⟨a.reads,marks_factor (b.room w.ready.toRun).lt,
        w.stock.center base a.base move.metric, (b.det w.ready.toRun).ne_zero⟩
    have f : Marks X (hop u) w.f (w.page t).f :=
      (w.force_stock c).center base a.base move.force
    exact (((f.reads a.reads).add (g.vary m)).price_norm_iff.mpr s.residual).mono w.residual_margin

theorem Ready.make {d : Day} {e e' : K} {p r C : ℝ} {m : Machine C} {f : FK}
    (s : Ready d e e' r C m) (h : Paper d e r p f) :
    ∃ roll, Batch d e' f p r roll := by
  obtain ⟨g,a⟩ := s.ground.stored.lift
  obtain ⟨l,b⟩ := h.stored.lift
  exact ⟨_,(Job.mk d r p e e' C m f g l h s a b).batch⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
