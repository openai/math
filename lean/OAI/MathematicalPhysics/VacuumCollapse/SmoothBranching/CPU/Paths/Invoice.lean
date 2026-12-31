module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Anchor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Charging pins

Junction apertures for arbitrary tracks. Price by charging voltage drops
at pinned encounters. If charges accumulate, identify two interior pins;
the total charge (up to bounded loss) is paid by the voltage difference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll RealArith Ultra.Grow Ultra.LocalTactic Ultra.LocalTools Ultra.UPar

section

open Ultra Param Pass Geo Code Cal Stab

local notation "ly" => Budget.level YY

variable [Scale] [Fact Scale.Ok]

/-- Pin radius in the stable label. -/
def pin : Hy ℝ := hh ^ σpin

namespace pin

theorem pos : Ev (0 < pin) := scaleOk.rpow_pos _
theorem width : Width pin := ⟨pos,scaleOk.rpow_le (by upar)⟩
theorem tiny : pin ≺[sub] 1 := scaleOk.strict_rpow (by upar) (by upar)

theorem tail (z : Hy (V 3)) (hz : Ev (z ∈ tsupport (1-sticker pin))) :
    Ev (pin ≤ |z 0|) := by
  filter_upwards [hz,pos] with _ hz hp
  have : tsupport (1-sticker pin) ⊆ {z | pin ≤ |z 0|} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const (by fun_prop))
    change pin ≤ _
    by_contra! e
    exact hy (sub_eq_zero.mpr (shutter_one hp e.le).symm)
  exact this hz

end pin

/-- The patch and chart choices. -/
structure Post where
  radius : ℝ
  ext : V 3 → V 3
  deriving Inhabited

namespace Post

variable (p : Post)

def wide : Clip := aperture (p.radius/2) (p.radius/2)

def fold [UIdx] (mark b : Bool) : Clip :=
  if mark then p.wide * (if b then sticker pin else 1-sticker pin)
  else p.wide

abbrev up (c c' : Crossing) := Booth.screen c c' p.ext p.wide

abbrev pick [UIdx] (c c' : Crossing) (mark b : Bool) :=
  Booth.screen c c' p.ext (p.fold mark b)

omit [Fact Scale.Ok] in
theorem split [UIdx] (c c' : Crossing) (mark : Bool) :
    Split (p.up c c') (p.pick c c' mark false) (p.pick c c' mark true) := by
  cases mark
  · exact .inr rfl
  · left
    funext x
    let y := p.ext x
    change p.wide y = p.wide y * (1-sticker pin y) + p.wide y * sticker pin y
    rw [← mul_add,sub_add_cancel,mul_one]

end Post

variable {p : Hy Post} {mark b : Hy Bool}

theorem post_stop (h : Radius p.radius) : Stop p.radius 1 1 p.wide :=
  Stop.standard h (h.div zero_lt_two) (.of_forall (by intro; rarith))

omit [Scale] [Fact Scale.Ok] in
theorem post_plateau (h : Radius p.radius)
    {z : Hy (V 3)} (hz : ‖z‖ ≺[ly] 1) : Ev (p.wide z = 1) := by
  filter_upwards [h.pos,(h.div zero_lt_two).fits hz] with _ hr hz
  rw [split_norm,max_le_iff] at hz
  exact aperture_one (half_pos hr) (half_pos hr) hz.1 hz.2

section
omit [Scale] [Fact Scale.Ok]

@[local_rule] theorem local_stencil :
    Local YY (fun x : Hy (ℝ × ℝ × ℝ × Clip) =>
      @Stencil ⟨x.1⟩ x.2.1 x.2.2.1 x.2.2.2) := by
  local_fields
  show_local

@[local_rule] theorem local_width :
    Local YY (fun x : Hy (ℝ × ℝ) => @Width ⟨x.1⟩ x.2) := by
  local_fields
  show_local

end

omit [Fact Scale.Ok] in
@[local_rule] theorem local_stop :
    Local YY (fun x : Hy (ℝ × ℝ × ℝ × Clip) => Stop x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  local_fields
  show_local

theorem fold_unmarked (hm : ¬ Ev mark) (h : Radius p.radius) :
    Stop p.radius 1 1 (p.fold mark b) := by
  uswap post_stop h
  exact (ev_not.mpr hm).mono fun m => (ite_eq_right m).symm

theorem fold_marked (hm : Ev mark) (h : Radius p.radius) :
    Stop p.radius pin 1 (p.fold mark b) := by
  have w := stencil_sticker pin.width 1
  by_cases g : Ev b
  · uswap (post_stop h).trim pin.width (by ugrow [pin.tiny]) w
    exact filter_all _ => by rw [Post.fold,ite_eq_left ¡hm,ite_eq_left ¡g]
  · uswap (post_stop h).trim pin.width (by ugrow [pin.tiny]) w.complement
    exact filter_all _ => by rw [Post.fold,ite_eq_left ¡hm,ite_eq_right ¡(ev_not.mpr g)]

theorem folded_in (m : Ev mark) (g : Ev b)
    {z : Hy (V 3)} (hz : Ev (p.fold mark b z ≠ 0)) :
    z 0 ≲[sub] pin := by
  have : Ev (|z 0| < 2*pin) := by
    filter_upwards [m,g,hz,pin.pos] with _ m g hz pos
    rw [Post.fold,ite_eq_left m,ite_eq_left g,Pi.mul_apply] at hz
    exact shutter_lt pos (mul_ne_zero_iff.mp hz).2
  ugrow [this]

theorem folded_out (m : Ev mark) (g : ¬ Ev b)
    {z : Hy (V 3)} (hz : Ev (z ∈ tsupport (p.fold mark b))) :
    Ev (pin ≤ |z 0|) := by
  apply pin.tail
  filter_upwards [m,ev_not.mpr g,hz] with _ m g hz
  rw [Post.fold,ite_eq_left m,ite_eq_right g] at hz
  exact tsupport_mul_subset_right hz

/-! ## Patches and bills -/

variable [Device] [Annual] [Built] [Ribbons]

structure Backdrop (c c' : Hy Crossing) (mark : Hy Bool) (e : Hy Spark)
    (k g : Hy ℝ) : Prop where
  tariff : Tariff k g c'
  rad : Radius c.η
  port : ∃ ext : Hy (V 3 → V 3), Port c'.src c'.η ext
  unmarked : ¬ Ev mark → Against c.dst c'.src ∧ Ranks c.dst c'.src
  marked : Ev mark → Site e ∧ Ev (farFace e = c.dst) ∧ Ev (e.face = c'.src)

structure Posted (c c' : Hy Crossing) (mark : Hy Bool) (e : Hy Spark) (p : Hy Post) :
    Prop where
  patch : JointPatch c.dst c'.src c.η p.radius
  port : Port c'.src c'.η p.ext
  rank : ¬ Ev mark → RankRadius (c'.src.diff c.dst) p.radius
  focus : Ev mark → MarkRadius (shape e) (c'.src.diff c.dst) p.radius

omit [Built] [Ribbons] [Fact Scale.Ok] in
@[local_rule] theorem local_posted :
    Local YY (fun x : Hy (Crossing × Crossing × Bool × Spark × Post) =>
      Posted x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  local_fields
  show_local

variable {c c' : Hy Crossing} {e : Hy Spark} {k g : Hy ℝ}

omit [Built] [Ribbons] in
theorem Posted.clip (post : Posted c c' mark e p) :
    ClipOK (p.up c c').clip :=
  post.port.clip (post_stop post.patch.toRadius).toStencil

variable [Bench] [Stock] [Colors] [Program] [RibbonsOK] [DeviceOK] [AnnualOK]

omit [Fact Scale.Ok] in
theorem Backdrop.choose (bg : Backdrop c c' mark e k g) :
    ∃ p, Posted c c' mark e p := by
  obtain ⟨_,port⟩ := bg.port
  by_cases m : Ev mark
  · obtain ⟨site,l,r⟩ := bg.marked m
    obtain ⟨_,j,mk⟩ := site.patch l r bg.rad
    exact ⟨⟨_,_⟩,j,port,fun h => (h m).elim,fun _ => mk⟩
  · obtain ⟨a,r⟩ := bg.unmarked m
    obtain ⟨_,j,rk⟩ := a.ranked r.2 bg.rad
    exact ⟨⟨_,_⟩,j,port,fun _ => rk,fun h => (m h).elim⟩

namespace Site

theorem tail_hard (site : Site e) (sh : ShapeOK (shape e))
    {z : Hy (V 3)} (t : Ev (pin ≤ |z 0|)) :
    hh ^ (0.5:ℝ) ≲[sub] (shape e).hard z := by
  have exp : Ev (∀ a, σpin * ↑(2 * apM a) ≤ (0.5:ℝ)) :=
    Filter.eventually_all.mpr fun a => by
      change Ev (σpin * ↑(2 * apM a) ≤ (0.5:ℝ)); cases a <;> upar
  refine .of_le ((scaleOk.rpow_pos 0.5).mono le_of_lt) ?_
  filter_upwards [exp,t,pin.pos,site.local_lens,scaleOk.pos,scaleOk.lt_one,
    sh.defocus_nonneg] with _ exp t pp l hp ho nn
  have x : σpin * ↑(2 * (shape e).m) ≤ (0.5:ℝ) := by rw [shape,l.m]; exact exp _
  refine le_trans (Real.rpow_le_rpow_of_exponent_ge hp ho.le x) ?_
  rw [Real.rpow_mul hp.le,Real.rpow_natCast]
  exact (pow_le_pow_left₀ pp.le t _).trans ((le_add_of_nonneg_left
    (pow_nonneg (norm_nonneg _) _)).trans (le_add_of_nonneg_right nn))

end Site

variable [Badges]

def Charge [UIdx] (mark b : Bool) (e : Spark) (k : ℝ) : Prop :=
  mark ∧ b ∧ e.Eligible ∧ 1-19/Λ ≤ k

variable [Drum] [Geo.WireAPI]

theorem Site.closed_hard (site : Site e) (sh : ShapeOK (shape e)) (cl : ¬ Ev e.Eligible)
    (z : Hy (V 3)) :
    hh ^ (0.5:ℝ) ≲[sub] (shape e).hard z := by
  have same : (shape e).defocus ≐[sub] 1 := by
    uswap (Geo.WireAPI.badge site.valid site.alive site.here).2 cl
    exact site.local_lens.mono fun l => l.defocus.symm
  have : hh ^ (0.5:ℝ) ≺[sub] 1 := scaleOk.strict_rpow (.const _) (by upar)
  refine this.bound.trans (same.2.trans (.of_le sh.defocus_nonneg ?_))
  exact .of_forall (le_add_of_nonneg_left (add_nonneg (pow_nonneg (norm_nonneg _) _)
    (pow_nonneg (abs_nonneg _) _)))

open scoped Classical in
def toll [UIdx] (mark b : Bool) (e : Spark) (k g : ℝ) :=
  if Charge mark b e k then g else 0

theorem Backdrop.link (bg : Backdrop c c' mark e k g) (post : Posted c c' mark e p)
    {x y : Hy ℝ} (cost : x * hh ^ (-toll mark b e k g) ≲[sub] y) :
    ClipOK (p.pick c c' mark b).clip ∧ LinkOK c c' (p.pick c c' mark b) x y := by
  have cheap (h : ¬ Ev (Charge mark b e k)) : x * 1 ≲[sub] y := by
    uswap cost
    exact (ev_not.mpr h).mono fun g => by rw [toll,ite_eq_right g,neg_zero,Real.rpow_zero]
  have booth (u : Hy ℝ) (s : Stop p.radius u 1 (p.fold mark b)) :
      Booth c c' p.ext k g p.radius u 1 (p.fold mark b) := ⟨post.patch,s,post.port,bg.tariff⟩
  by_cases m : Ev mark; swap
  · have h := booth 1 (fold_unmarked m post.patch.toRadius)
    exact ⟨h.clip,h.link (h.ranked (post.rank m)) (cheap (fun c => m c.left))⟩
  have h := booth pin (fold_marked m post.patch.toRadius)
  have mk := post.focus m
  refine ⟨h.clip,?_⟩
  by_cases ch : Ev (Charge mark b e k)
  · exact h.link (h.voltage mk) (by
      uswap cost
      exact ch.mono fun c => by rw [toll,ite_eq_left c])
  have site := (bg.marked m).1
  refine h.link ?_ (cheap ch)
  by_cases el : Ev e.Eligible
  · by_cases bit : Ev b
    · exact h.low mk (filter_all _ => le_of_not_ge fun ge =>
        (¡(ev_not.mpr ch)) ⟨¡m,¡bit,¡el,ge⟩)
    · exact h.hard mk fun _ z => site.tail_hard mk.shape (folded_out m bit z)
  · exact h.hard mk fun z _ => site.closed_hard mk.shape el z

end

section
open Ultra Param Pass Ch Geo Code Cal Stab Set

local notation "ly" => Budget.level YY

/-! ## Billing context -/

abbrev Stairs := ℕ → Post

def entrance (l : Line) (p : Stairs) : Drapes :=
  fun i => (p i).up (l.via i) (l.via (i+1))

variable [Scale]

def sheet [UIdx] (l : Line) (w : Trek) (p : Stairs) (b : ℕ → Bool) : Drapes :=
  fun i => (p i).pick (l.via i) (l.via (i+1)) (w.marked i) (b i)

section
variable [UIdx] [Built] [Badges]

abbrev voltsDrop (w : Trek) (i : ℕ) := drop (w.via i).node

/-- Charges incurred through passage i (not counting entry). -/
def charges (w : Trek) (b : ℕ → Bool) (k : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => charges w b k i +
    toll (w.marked i) (b i) (w.spark i) k (voltsDrop w (i+1))

def bill (w : Trek) (b : ℕ → Bool) (k : ℝ) (i : ℕ) : ℝ :=
  hh ^ (-2 - charges w b k i)

end

variable [Device] [Annual]

def PostedAll (l : Hy Line) (w : Hy Trek) (p : Hy Stairs) : Prop :=
  ∀ {i : Hy ℕ}, Ev (i < l.last) →
    Posted (l.via i) (l.via (i+1)) (w.marked i) (w.spark i) (p i)

variable [Built] [Ribbons] [Drum] [Gait]

/-- Each passage is visited by any live trace. -/
structure Stopover (D : Hy Shot) (M : Hy Masks) (c : Hy Crossing) (i j : Hy ℕ) (g : Hy ℝ) :
    Prop where
  tariff : Tariff D.u' g c
  place : Placed D M c i j
  soft : SharpFace c.src
  rad : Radius c.η
  port : ∃ ext : Hy (V 3 → V 3), Port c.src c.η ext
  visit {T : Hy Trace} : Live D M T →
    (T.f.beam g₀ (T.g.time i)).gap c.src.stamp ≺[ly] 1 ∧
    Ev (Separated (T.g.time i) (T.g.time j) ∧ T.g.time i = c.src.center 0) ∧ Ev (T.cleared c)

/-- An arbitrary interior line, ready to charge. -/
structure Scene (D : Hy Shot) (M : Hy Masks) (l : Hy Line) (w : Hy Trek) : Prop where
  stitch : Stitch D M
  std : Std YY l.last
  left : Cut D (l.cut 0)
  right : Piece D (l.cut (l.last+1)) D.G.hi
  stop {i : Hy ℕ} : Ev (i ≤ l.last) →
    Stopover D M (l.via i) (l.cut i) (l.cut (i+1)) (voltsDrop w i)
  bg {i : Hy ℕ} : Ev (i < l.last) →
    Backdrop (l.via i) (l.via (i+1)) (w.marked i) (w.spark i) D.u' (voltsDrop w (i+1))
  edge {i : Hy ℕ} : Ev (i < l.last) →
    Trek.Joint (w.via i) (w.via (i+1)) (w.spark i) (w.marked i)

namespace Scene

variable {D : Hy Shot} {M : Hy Masks} {l : Hy Line} {w : Hy Trek} (s : Scene D M l w)
    {p : Hy Stairs} {T : Hy Trace} {i j : Hy ℕ}
include s

omit [Annual] in
theorem inLine : InLine D M l :=
  ⟨s.std,fun hi => (s.stop hi).place⟩

theorem posts [Bench] [Stock] [Colors] [Program] [RibbonsOK] [DeviceOK] [AnnualOK] :
    ∃ p, PostedAll l w p := by
  obtain ⟨p,h⟩ := Local.choose (k := YY)
    (fun i => Posted (l.via i) (l.via (i+1)) (w.marked i) (w.spark i)) (by show_local)
  exact ⟨p,fun hi => h _ (s.std.of_le (hi.mono le_of_lt)) (s.bg hi).choose⟩

theorem drape (post : PostedAll l w p) : Draped l (entrance l p) :=
  letI : Fact Scale.Ok := ⟨s.stitch.ok⟩
  fun hi => (post hi).clip

variable [DeviceOK] [TravelAPI]

theorem sample (post : PostedAll l w p) (v : Live D M T) (hi : Ev (i < l.last)) :
    Reading (l.via (i+1)).src (T.f.x (T.g.time (l.cut (i+1))))
      ((p i).ext (T.hit (l.via i))) (hh^(0.45*D.u')) :=
  let h := s.stop hi
  (v.1.depart (s.stop (hi.mono le_of_lt)).place.slot).read v.1 h.soft (post hi).port
    (h.visit v).1 (h.visit v).2.1.right

theorem plateau (post : PostedAll l w p) (v : Live D M T) :
    Ev (T.plateau (l.mask (entrance l p))) :=
  s.inLine.plateau (fun _ hi => ((s.stop hi).visit v).2.2)
    (fun _ hi => post_plateau (post hi).patch.toRadius (s.sample post v hi).small)

variable [Badges] {b : Hy (ℕ → Bool)}

theorem gold (post : PostedAll l w p) (v : Live D (M * l.mask (sheet l w p b)) T)
    (hi : Ev (i < l.last))
    (ch : Ev (Charge (w.marked i) (b i) (w.spark i) D.u')) :
    Gold T.f (w.spark i) := by
  have : Fact Scale.Ok := ⟨s.stitch.ok⟩
  obtain ⟨site,_,e⟩ := (s.bg hi).marked ch.left
  have vi := (s.stop hi).visit v.leftFactor
  have t : Ev ((w.spark i).time = T.g.time (l.cut (i+1))) :=
    filter_all _ => by rw [Spark.time,¡e,¡vi.2.1.right]
  refine ⟨⟨site.valid,?_⟩,ch.right.right.left,?_⟩
  · unfold Spark.gap
    uswap vi.1
    exact filter_all _ => by rw [¡e,¡t]
  · let z : Hy (V 3) := (p i).ext (T.hit (l.via i))
    have m : z 0 ≲[sub] pin := folded_in ch.left ch.right.left
      (s.inLine.hit v.1 v.rightFactor.2 hi)
    have g : ((w.spark i).read T.f) ≲[sub] pin := by
      have h := (s.sample post v.leftFactor hi).phase.trans
        (scaleOk.rpow_le (b := σpin) (by upar [ch.right.right.right]))
      have eq : Ev ((w.spark i).read T.f =
          z 0 - (z 0 - (l.via (i+1)).src.phase (T.f.x (T.g.time (l.cut (i+1)))))) :=
        filter_all _ => by rw [Spark.read,¡e,¡t,sub_sub_cancel]
      unfold pin at *
      ugrow [eq,m,h]
    exact g.trans (scaleOk.rpow_le (by upar))

end Scene

end

section
open Ultra Param Pass Ch Geo Code Cal Stab Set

/-! ## Cost bookkeeping -/

section
variable [UIdx] [Built] [Badges]

def voltage (w : Trek) (i : ℕ) := layout.after volts (w.via i).node

structure Ledger (w : Trek) (n : ℕ) : Prop where
  gain (i : ℕ) : voltsDrop w i ∈ Icc 0 1
  flow {i : ℕ} (hi : i < n) : voltage w i - voltage w (i+1) = voltsDrop w (i+1)
  value {i : ℕ} (hi : i < n) : voltage w i = (w.spark i).voltsHere

namespace Ledger

variable {w : Trek} {n : ℕ} (h : Ledger w n) {b : ℕ → Bool} {k : ℝ}
include h

theorem step (i : ℕ) :
    charges w b k (i+1) - charges w b k i ∈ Icc 0 (voltsDrop w (i+1)) := by
  rw [charges,add_sub_cancel_left,toll]
  split
  · exact ⟨(h.gain _).1,le_rfl⟩
  · exact ⟨le_rfl,(h.gain _).1⟩

theorem small (i : ℕ) :
    charges w b k (i+1) - charges w b k i ≤ 1 :=
  (h.step i).2.trans (h.gain _).2

theorem bounds (i : ℕ) : charges w b k i ∈ Icc 0 (i:ℝ) := by
  induction i with
  | zero => simp [charges]
  | succ i ih =>
    refine ⟨ih.1.trans (sub_nonneg.mp (h.step i).1),?_⟩
    rw [Nat.cast_succ]
    rarith [h.small (b := b) (k := k) i,ih.2]

theorem pay {i j : ℕ} (ij : i ≤ j) (hj : j < n) :
    charges w b k j - charges w b k i ≤
      (w.spark i).voltsHere - (w.spark j).voltsHere := by
  have mono : MonotoneOn (fun i => -voltage w i - charges w b k i) (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic fun i _ _ hi => by
      change _ ≤ -voltage w (i+1) - charges w b k (i+1)
      rarith [h.flow hi,(h.step (b := b) (k := k) i).2]
  rw [← h.value (ij.trans_lt hj),← h.value hj]
  rarith [mono (ij.trans hj.le) hj.le ij]

end Ledger

/-- A billed junction at a specified level of the cumulative charge. -/
structure At (w : Trek) (n : ℕ) (b : ℕ → Bool) (k : ℝ) (x : ℝ) (i : ℕ) : Prop where
  lt : i < n
  bill : Charge (w.marked i) (b i) (w.spark i) k
  low : x-1 ≤ charges w b k i
  high : charges w b k i < x

namespace Ledger

variable {w : Trek} {n : ℕ} (h : Ledger w n) {b : ℕ → Bool} {k x : ℝ}
include h

theorem threshold (pos : 0 < x) (final : x ≤ charges w b k n) :
    ∃ i, At w n b k x i := by
  have c : ∃ j, x ≤ charges w b k j := ⟨n,final⟩
  obtain ⟨i,e⟩ : ∃ i, Nat.find c = i+1 := by
    cases e : Nat.find c with
    | zero => exact (pos.not_ge (by simpa [e,charges] using Nat.find_spec c)).elim
    | succ i => exact ⟨i,rfl⟩
  have lo := lt_of_not_ge (Nat.find_min c (m := i) (by omega))
  have hi : x ≤ charges w b k (i+1) := by rw [← e]; exact Nat.find_spec c
  refine ⟨i, e.ge.trans (Nat.find_min' c final),?_, by rarith [h.small (b := b) (k := k) i,hi], lo⟩
  by_contra no
  apply lo.not_ge
  rwa [charges,toll,ite_eq_right no,add_zero] at hi

theorem earlier {i j : ℕ} {y : ℝ} (a : At w n b k x i) (b' : At w n b k y j)
    (gap : x+1 ≤ y) : i < j :=
  (monotone_nat_of_le_succ (f := charges w b k) (fun i => sub_nonneg.mp (h.step i).1))
    |>.reflect_lt (a.high.trans_le ((le_sub_iff_add_le.mpr gap).trans b'.low))

end Ledger
end

variable [Scale] [Device] [Built] [Badges] [Ribbons] [Drum] [Gait]

namespace Scene

variable {D : Hy Shot} {M : Hy Masks} {l : Hy Line} {w : Hy Trek} (s : Scene D M l w)
    {p : Hy Stairs} {b : Hy (ℕ → Bool)} {i j : Hy ℕ} {T : Hy Trace}
include s

variable [BuiltOK]

omit [Badges] in
theorem ledger : Ev (Ledger w l.last) := by
  have info : Ev (∀ i, i < l.last →
      (w.spark i).Valid ∧ (w.spark i).link.src = (w.via i).node ∧
      (w.spark i).link.dst = (w.via (i+1)).node) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => (s.edge hi).edge
  filter_upwards [info,gain_bounds,(by upar : Ev (t/2 ≤ 1))] with _ h bd t
  constructor
  · intro i; exact ⟨(bd _).1, (bd _).2.trans t⟩
  · intro i hi
    obtain ⟨m,l,r⟩ := h i hi
    rw [voltage,voltage,voltsDrop,← l,← r,layout.voltage_link volts m]
    rfl
  · intro i hi
    rw [voltage,← (h i hi).2.1]
    rfl

theorem moderate (b : Hy (ℕ → Bool)) (hi : Ev (i ≤ l.last)) :
    bill w b D.u' i ≐[powb] 1 := by
  have lo : Ev (-2 - (i:ℝ) ≤ -2 - charges w b D.u' i) :=
    filter_all _ => sub_le_sub_left ((¡s.ledger).bounds i).2 _
  have up : Ev (-2 - charges w b D.u' i ≤ -2) :=
    filter_all _ => sub_le_self _ ((¡s.ledger).bounds i).1
  have ok := s.stitch.ok
  unfold bill
  ugrow [ok.rpow_le lo,ok.rpow_le up,sub_le_powb,
    ok.powb_rpow ((s.std.of_le hi).map (fun i => -2-(i:ℝ))),ok.powb_rpow (.const (-2))]

section
omit [BuiltOK] [Badges]

theorem when (v : Live D M T) (hi : Ev (i < l.last)) (m : Ev (w.marked i)) :
    Ev ((w.spark i).time = T.g.time (l.cut (i+1))) := by
  have e := ((s.bg hi).marked m).2.2
  exact filter_all _ => by rw [Spark.time,¡e,¡((s.stop hi).visit v).2.1.right]

theorem padding (v : Live D M T) (hi : Ev (i < l.last)) (m : Ev (w.marked i)) :
    Ev (Separated T.s (w.spark i).time ∧ Separated (w.spark i).time T.t) := by
  have a := s.stop (hi.mono le_of_lt)
  have d := s.stop hi
  have le := v.1.at_index (a.place.piece.mono fun g => ⟨g.1,g.2.1.le.trans g.2.2⟩)
  have ge := v.1.at_index (d.place.piece.mono fun g => ⟨g.1.trans g.2.1.le,g.2.2⟩)
  filter_upwards [s.when v hi m,le,ge,(a.visit v).2.1,(d.visit v).2.1] with _ t l r a d
  rw [t]
  exact ⟨le_trans a.1 (by gcongr; exact l.1),le_trans d.1 (by gcongr; exact r.2)⟩

theorem sep (v : Live D M T) (ij : Ev (i < j)) (hj : Ev (j < l.last))
    (m : Ev (w.marked i)) (m' : Ev (w.marked j)) :
    Ev (Separated (w.spark i).time (w.spark j).time) := by
  have hi := filter_all _ => (¡ij).trans ¡hj
  filter_upwards [s.when v hi m,s.when v hj m',s.inLine.seq,hj,ij,v.1.lo,v.1.hi,
    v.1.good.fits,((s.stop (hj.mono le_of_lt)).visit v).2.1]
    with _ a d seq hj ij lo hi fit g
  rw [a,d]
  refine le_trans g.1 (sub_le_sub_left (fit.mono ?_ (seq.cut_le ij (by omega)) ?_) _)
  · rw [lo]
    exact (seq.slot _ (show i+1 ≤ _ by omega)).piece.1
  · rw [hi]
    obtain ⟨_,lt,le⟩ := (seq.slot _ hj.le).piece
    exact lt.le.trans le

end

/-! Interior licenses -/

variable [Annual] [DeviceOK] [TravelAPI]

theorem five (post : PostedAll l w p) (v : Live D (M * l.mask (sheet l w p b)) T)
    {x : Hy ℝ} (left : Ev (2 < x)) (right : Ev (x+2 ≤ charges w b D.u' l.last))
    (a : Ev (At w l.last b D.u' x i)) :
    Five T.s T.t T.f (w.spark i) := by
  let okAt (y : Hy ℝ) (j : Hy ℕ) := Ev (At w l.last b D.u' y j)
  have get (y : Hy ℝ) (hy : Ev (x-2 ≤ y ∧ y ≤ x+2)) : ∃ j, okAt y j := by
    apply ev_exists.mp
    filter_upwards [hy,left,right,s.ledger] with _ h l r led
    exact led.threshold (lt_of_lt_of_le (sub_pos.mpr l) h.1) (h.2.trans r)
  have good {y : Hy ℝ} {j : Hy ℕ} (h : okAt y j) := s.gold post v (h.mono At.lt) (h.mono At.bill)
  have pad {y : Hy ℝ} {j : Hy ℕ} (h : okAt y j) :=
    s.padding v.leftFactor (h.mono At.lt) (h.mono At.bill).left
  have sep {y z : Hy ℝ} {j k : Hy ℕ} (h : okAt y j) (g : okAt z k) (e : Ev (y+1 ≤ z)) :=
    s.sep v.leftFactor (filter_all _ => (¡s.ledger).earlier ¡h ¡g ¡e) (g.mono At.lt)
      (h.mono At.bill).left (g.mono At.bill).left
  obtain ⟨_,a₁⟩ := get (x-2) (.of_forall ⟨le_rfl,by rarith⟩)
  obtain ⟨_,a₂⟩ := get (x-1) (.of_forall ⟨by rarith,by rarith⟩)
  obtain ⟨_,a₃⟩ := get (x+1) (.of_forall ⟨by rarith,by rarith⟩)
  obtain ⟨_,a₄⟩ := get (x+2) (.of_forall ⟨by rarith,le_rfl⟩)
  change okAt x i at a
  refine ⟨_,_,_,_,good a₁,good a₂,good a,good a₃,good a₄,(pad a₁).left.and ?_⟩
  refine (sep a₁ a₂ ?_).and ((sep a₂ a ?_).and
    ((sep a a₃ ?_).and ((sep a₃ a₄ ?_).and (pad a₄).right)))
  all_goals exact .of_forall (by intro; rarith)

/-- Bound a large bill by two interior licenses. -/
theorem licenses (post : PostedAll l w p) (v : Live D (M * l.mask (sheet l w p b)) T)
    (big : Ev (7 < charges w b D.u' l.last)) :
    Ev (1-19/Λ ≤ D.u') ∧ ∃ e f : Hy Spark,
      Five T.s T.t T.f e ∧ Five T.s T.t T.f f ∧
      Ev (charges w b D.u' l.last ≤ 7 + (e.voltsHere - f.voltsHere)) := by
  let y : Hy ℝ := charges w b D.u' l.last - 3
  obtain ⟨i,a⟩ := ev_exists.mp (filter_all _ => (¡s.ledger).threshold (x := 3)
    (by rarith) (le_trans (by rarith) (¡big).le))
  obtain ⟨j,a'⟩ := ev_exists.mp (filter_all _ => (¡s.ledger).threshold (x := y)
    (sub_pos.mpr (lt_trans (by rarith) ¡big)) (sub_le_self _ (by rarith)))
  refine ⟨(a.mono At.bill).right.right.right, _, _,
    s.five post v (.of_forall (by intro; rarith)) (big.mono fun h => by rarith [h]) a,
    s.five post v (big.mono fun h => by dsimp [y]; rarith [h])
      (.of_forall (by intro; dsimp [y]; rarith)) a', ?_⟩
  filter_upwards [a,a',s.ledger,big] with _ a a' led h
  have ij := led.earlier a a' (by dsimp [y]; rarith [h])
  have lo := a'.low
  dsimp only [y] at lo
  rarith [lo,a.high,led.pay (b := b) (k := D.u') ij.le a'.lt]

variable [EngineTheory]

omit [Badges] [BuiltOK] in
theorem extract (post : PostedAll l w p) (large : 1 ≲[powb] ‖D.read M‖) :
    ∃ b : Hy (ℕ → Bool),
      ‖D.read M‖ ≲[sub] ‖D.read (M * l.mask (sheet l w p b))‖ := by
  obtain ⟨b,h⟩ := s.inLine.extract (P := entrance l p)
    (fun i => (p i).pick (l.via i) (l.via (i+1)) (w.marked i))
    (fun _ _ => .of_forall (Post.split ..))
  refine ⟨b,.trans ?_ h⟩
  have e := s.stitch.insert s.stitch.allows
    (s.inLine.allows (s.drape post) s.stitch.ok) (fun _ v m => s.plateau post ⟨v,m⟩)
  have e' : ‖D.read (M*l.mask (entrance l p))-D.read M‖ ≺[powb] 1 := by
    uswap e
    exact .of_forall (norm_sub_rev ..)
  refine (same_norm_of_small ?_).2
  ugrow [e',large,sub_le_powb]

variable [Bench] [Stock] [Colors] [Program] [RibbonsOK] [AnnualOK] [Geo.WireAPI]

omit [EngineTheory] [TravelAPI] in
theorem calcFare (post : PostedAll l w p) (b : Hy (ℕ → Bool)) :
    Draped l (sheet l w p b) ∧ Fare l (sheet l w p b) (bill w b D.u') := by
  have : Fact Scale.Ok := ⟨s.stitch.ok⟩
  have aux (i : Hy ℕ) (hi : Ev (i < l.last)) :=
    (s.bg hi).link (post hi) (b := b i)
      (x := bill w b D.u' i) (y := bill w b D.u' (i+1)) (by
        refine .of_ev_eq (s.stitch.ok.pos.mono fun hp => ?_)
        rw [bill,bill,charges,← Real.rpow_add hp,sub_add_eq_sub_sub,sub_eq_add_neg
          (_ - _)])
  exact ⟨fun hi => (aux _ hi).1,fun hi => s.moderate b hi,fun hi => (aux _ hi).2⟩

variable [TestAPI]

/-- Output of the lens pricing argument. The bill W need not
be standard. Beyond bounded loss it's covered by two receipts. -/
theorem across (large : 1 ≲[powb] ‖D.read M‖) :
    ∃ W : Hy ℝ,
      ‖D.read M‖ ≲[sub]
        D.rent (l.cut (l.last+1)) D.G.hi * (D.rent D.G.lo (l.cut 0) * hh^(-2-(W:ℝ))) ∧
      (Ev (7 < (W:ℝ)) → Ev (1-19/Λ ≤ D.u') ∧
        ∃ (T : Hy Trace) (e f : Hy Spark), Viable D T ∧
          Five T.s T.t T.f e ∧ Five T.s T.t T.f f ∧
          Ev ((W:ℝ) ≤ 7 + (e.voltsHere - f.voltsHere))) := by
  have : Fact Scale.Ok := ⟨s.stitch.ok⟩
  obtain ⟨p,post⟩ := s.posts
  obtain ⟨b,h⟩ := s.extract post large
  obtain ⟨d,fare⟩ := s.calcFare post b
  have a := s.stop (i := 0) (.of_forall (Nat.zero_le _))
  obtain ⟨_,port⟩ := a.port
  refine ⟨charges w b D.u' l.last,h.trans (s.inLine.across d fare s.stitch s.left s.right
    (by simpa only [bill,charges,sub_zero] using a.tariff.entry) port), fun big => ?_⟩
  obtain ⟨T,v⟩ := s.stitch.viable (s.inLine.stitch d s.stitch).allows
    (large.trans (h.mono sub_le_powb))
  obtain ⟨hi,e,f,g⟩ := s.licenses post v big
  exact ⟨hi,T,e,f,v.1,g⟩

end Scene
end

section
open Ultra Param Pass Ch Geo Code Cal Stab Set

/-! ## Paying exterior rents

Exterior duration ≤ (d Splan + 5) L (with viable endpoints).
Shift to grid endpoints costs ≤ extra L.
-/

variable [Scale]

/-- Exponent loss including an extra bill W. -/
def loss [UIdx] (D : Shot) (W : ℝ) :=
  (D.u-D.u') * S + 64 + W

def FitsDuration (D : Hy Shot) (gap : Hy ℝ) : Prop :=
  Ev (D.u-D.u' ≤ 1 ∧ D.G.stop - D.G.start - gap ≤ ((D.u-D.u')*Splan+6)*L)

variable {D : Hy Shot} {g : Hy ℝ}

namespace FitsDuration

variable (h : FitsDuration D g) (ok : Scale.Ok)
include h ok

private theorem exp :
    Real.exp ((1 + 1/Splan)*(D.G.stop - D.G.start - g)) ≲[sub]
      hh ^ (-((D.u-D.u') * S + 16)) := by
  have p : Ev ((1 + 1/Splan)*((D.u-D.u')*Splan+6) ≤ (D.u-D.u')*S + 16) := by
    upar [h.left]
  refine .of_le (.of_forall (Real.exp_pos _).le) ?_
  have pos : Ev (0 < 1 + 1/Splan) := by upar
  filter_upwards [h,p,pos,ok.L_pos,ok.pos] with _ h p pos lp hp
  rw [Real.rpow_def_of_pos hp,mul_neg,← neg_mul,← Real.log_inv]
  apply Real.exp_le_exp.mpr
  refine le_trans (mul_le_mul_of_nonneg_left h.2 pos.le) ?_
  rw [← mul_assoc,mul_comm _ L]
  exact mul_le_mul_of_nonneg_left p lp.le

omit h in
theorem empty (h : FitsDuration D 0) :
    D.rent D.G.lo D.G.hi ≲[sub] hh ^ (-loss D 0) := by
  have e := h.exp ok
  simp only [sub_zero] at e
  change Real.exp ((1 + 1/Splan)*(D.G.stop - D.G.start)) * hh ^ (-16:ℝ) ≲[sub] _
  unfold loss
  ugrow [e,ok.rpow_le (a := -32) (b := -64) (by upar),ok.pos]

omit h in
theorem rent {i j : Hy ℕ} (h : FitsDuration D (D.G.time j - D.G.time i)) (W : Hy ℝ) :
    D.rent j D.G.hi * (D.rent D.G.lo i * hh ^ (-2-(W:ℝ))) ≲[sub] hh ^ (-loss D W) := by
  have eq (a b c : ℝ) : Real.exp a * c * (Real.exp b * c) = Real.exp (a+b) * c * c := by
    rw [Real.exp_add]
    rarith
  simp only [← mul_assoc,Shot.rent,Paths.rent]
  -- Group two rents
  simp only [mul_assoc (Real.exp _ * _) (Real.exp _) _,eq]
  have e : Ev ((1+1/Splan)*(D.G.time D.G.hi-D.G.time j) +
      (1+1/Splan)*(D.G.time i-D.G.time D.G.lo) =
        (1+1/Splan)*(D.G.stop-D.G.start-(D.G.time j-D.G.time i))) :=
    .of_forall (by intro; unfold Grid.stop Grid.start; rarith)
  have ex := (show Ev (Real.exp _ = Real.exp _) from e.mono (congrArg _))
  unfold loss
  ugrow [ex,h.exp ok,ok.rpow_le (a := -50) (b := -64) (by upar),ok.pos]

end FitsDuration

variable [Clock] [Drum] [Built] [Badges] [Ribbons] [Gait]

/-- Estimate plus receipt material. -/
def Invoiced (D : Hy Shot) (z : Hy ℝ) : Prop :=
  ∃ W : Hy ℝ, z ≲[sub] hh ^ (-loss D W) ∧
    (Ev (7 < (W:ℝ)) → Ev (1-19/Λ ≤ D.u') ∧
      ∃ (T : Hy Trace) (e f : Hy Spark), Viable D T ∧
        Five T.s T.t T.f e ∧ Five T.s T.t T.f f ∧
        Ev ((W:ℝ) ≤ 7 + (e.voltsHere - f.voltsHere)))

variable {M : Hy Masks}

theorem Invoiced.mono {z z' : Hy ℝ} (h : Invoiced D z) (g : z' ≲[sub] z) :
    Invoiced D z' :=
  let ⟨w0,h,f⟩ := h; ⟨w0,g.trans h,f⟩

theorem Stitch.empty [EngineTheory] [TestAPI] (a : Stitch D M) (h : FitsDuration D 0) :
    Invoiced D ‖D.read M‖ :=
  ⟨0,(a.finish (fun _ mic => a.out_cost a.full ((snug_time mic).trans a.dstTime))).trans
      (h.empty a.ok),
    fun b => by obtain ⟨_,b⟩ := b.exists; exfalso; rarith [b]⟩

end

open Ultra Param Pass Ch Geo Code Cal Stab

theorem Scene.invoice [Scale] [Device] [Built] [Badges] [Ribbons] [Drum] [Gait]
    [BuiltOK] [Annual] [DeviceOK] [TravelAPI] [EngineTheory]
    [Bench] [Stock] [Colors] [Program] [RibbonsOK] [AnnualOK] [Geo.WireAPI] [TestAPI]
    {D : Hy Shot} {M : Hy Masks} {l : Hy Line} {w : Hy Trek} (s : Scene D M l w)
    (large : 1 ≲[powb] ‖D.read M‖)
    (dur : FitsDuration D (D.G.time (l.cut (l.last+1)) - D.G.time (l.cut 0))) :
    Invoiced D ‖D.read M‖ :=
  let ⟨_,h,f⟩ := s.across large
  ⟨_,h.trans (dur.rent s.stitch.ok _),f⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
