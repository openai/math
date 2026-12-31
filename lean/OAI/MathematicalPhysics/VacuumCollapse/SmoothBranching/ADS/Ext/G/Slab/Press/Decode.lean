module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press.Form
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.GeoArch

/-!
# Decoding suspended solutions

A batch has estimates on wall-adapted boxes. We read it back at
working scale. The boxes have a consultation map (`Shutter.Box.read`)
taking body points back into disc coordinates. We use it for the
arc test; the relative depth condition on pairs of points is essential
to keep the disc coordinates in range.

The indexing and exact tiling of the real copies is initially abstract
(`Binding`). We fulfill this using the raw ticks (`Spine`), and
finish with the assembly theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Ultra.Auction

open Bill Ax Cal Ultra Filter Topology MeasureTheory ZoomCalc
open scoped ContDiff Matrix.Norms.Elementwise Matrix
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Shutter
open SlabFG (surface bookPer Draft)
variable [Zoom]

structure Binding (d : Day) (f : FK) (roll : Hy (ℝ → Field4)) (L : Hy Field4) : Prop where
  site {i : K} (hi : IntK i) :
    ∃ (j : K) (t u : Hy ℝ),
      IntK j ∧ Reads (SlabFG.stamp d j) t ∧ Reads (SlabFG.stamp d i) u ∧
      Move d f (SlabFG.stamp d j) (SlabFG.stamp d i) ∧
      Ev (∀ x, |x 0| ≤ 100 → L (x + hop u) = roll t x)
  tiles {V : XK} (hV : Slides (bookPer d) V) :
    ∃ v : Hy X4, Reads V v ∧ Ev (∀ y, L (y+v) = L y)

/-! ## Consultation in an infinitesimal box -/

variable {x y : Hy X4}

structure Soft (x : Hy X4) : Prop where
  size : ‖x‖ ≲[thin] 1
  radius : 1 ≲[thin] srad x

namespace Soft

variable (s : Soft x)
include s

theorem input : Lens ⊤ 1 (fun y => y) x := .id s.size

theorem wall : Lens ⊤ 1 depth x :=
  (Lens.fixed _).sub (s.input.space.radial s.radius)

theorem axis : Lens ⊤ 1 normal x := s.input.space.axis s.radius

theorem encode : Lens ⊤ 1 code x := s.input.time.tx (s.wall.smul₁ s.axis)

theorem pos : Ev (0 < srad x) := by
  have h : Ev (0 ≤ srad x) := .of_forall (rad_nonneg _)
  aprice [h,s.radius]

theorem along (h : ‖y-x‖ ≺[thin] 1) : Soft y := by
  have h₁ : Ev (‖y‖ ≤ ‖y-x‖ + ‖x‖) := .of_forall (norm_le_norm_sub_add ..)
  exact ⟨by aprice [h₁,s.size,h], by aprice [radius_change h,s.radius]⟩

theorem diff {l : Hy ℝ} (h : ‖y-x‖ ≺[thin] l) (w : Soft y) :
    ‖normal y - normal x‖ ≺[thin] l := by
  have g : Ev (|srad y| * ‖normal y - normal x‖ ≤
      ‖y-x‖ + |srad y - srad x| * ‖normal x‖) := by
    refine .of_forall ?_
    intro
    rw [← Real.norm_eq_abs,← norm_smul]
    have e : srad y • (normal y - normal x) =
        sp (y-x) - (srad y - srad x) • normal x := by
      rw [smul_sub,sub_smul]
      simp only [srad, normal, rad_smul_dir]
      change _ = sp y - sp x - _
      abel
    rw [e,← Real.norm_eq_abs,← norm_smul]
    exact (norm_sub_le ..).trans (add_le_add (norm_sp_le _) le_rfl)
  aprice [g,w.radius,h,radius_change h,s.axis.val]

end Soft

namespace Shutter.Screen

variable {b : Hy Shutter.Box} (s : Screen b)
include s

theorem soft : Soft b.x := ⟨s.safe.size,s.safe.lower⟩

theorem read_soft (w : Soft y) :
    Lens ⊤ (b.δ⁻¹ * (depth b.x)⁻¹) b.read y := by
  have f := w.encode.sub (.const s.safe.encoding.val)
  exact (Lens.constR (.refl _)).smul
    ((f.time.mono s.size_inv).tx ((Lens.constR (.refl _)).smul₂ f.space))

theorem small (h : ‖y-b.x‖ ≺[thin] b.δ)
    (v : (depth y - depth b.x) / depth b.x ≺[thin] b.δ) :
    ‖b.read y‖ ≺[thin] 1 := by
  have w := s.soft.along (by aprice [h,s.tiny] : ‖y-b.x‖ ≺[thin] 1)
  have g : Ev (‖b.read y‖ ≤ |b.δ⁻¹| * max ‖y-b.x‖
      (abs ((depth y - depth b.x) / depth b.x) * ‖normal y‖ + ‖normal y - normal b.x‖)) := by
    filter_upwards [s.depth_ne] with _ hp
    rw [Box.read,norm_smul,Real.norm_eq_abs,scale_eq,norm_tx]
    refine mul_le_mul_of_nonneg_left (max_le_max (norm_le_pi_norm (y-b.x) 0) ?_)
      (abs_nonneg _)
    change ‖(depth b.x)⁻¹ • (depth y • normal y - depth b.x • normal b.x)‖ ≤ _
    rw [smul_sub,← smul_assoc,inv_smul_smul₀ hp,smul_eq_mul, ← div_eq_inv_mul,
      sub_div, div_self hp,← Real.norm_eq_abs,← norm_smul,sub_smul,one_smul]
    exact norm_sub_le_norm_sub_add_norm_sub ..
  aprice [g,h,v,w.axis.val,s.soft.diff h w,s.ne]

end Shutter.Screen

/-! ## Local decoder -/

/-- One copy, anchored at X and agreeing locally with the lift L. -/
structure Leaf (d : Day) (f : FK) (p r : ℝ) (L : Hy Field4) (X : XK) where
  T : K
  t : Hy ℝ
  x : Hy X4
  H : Hy Field4
  pos : 0 < r
  where_ : Address T t X x
  wall : 0 < G.z X
  time : Ev (|x 0| ≤ 99.1)
  copy : Ev (∀ y, |y 0| ≤ 100 → L (y + hop t) = H y)
  success : Success d f p r X t x H

structure Kin (r : ℝ) (X Y : XK) : Prop where
  diff : High r (Y-X)
  rel : High r ((G.z Y - G.z X) / G.z X)
  wall : 0 < G.z Y

def issue (L : Hy Field4) : FK := shadowZ XK MK L

variable {d : Day} {f : FK} {p r : ℝ} {L : Hy Field4} {X Y : XK}

namespace Leaf

variable (w : Leaf d f p r L X)

abbrev b : Hy Shutter.Box := hoodBox r w.x

/-- Consultation lift. Sets up a decoder in terms of the output at one
copy, by taking arbitrary points back to the disc coordinates at x. -/
def send : Hy (X4 → X4) := fun y => w.b.read (y - hop w.t)

def slot : Hy Field4 := fun v => relative w.H (w.b.U v)

def consult : XK → XK := shadowZ XK XK w.send

def answer : FK := shadowZ XK MK w.slot

abbrev hood (Y : XK) := ZoomCalc.disc 0 Y

private theorem near (h : Y ∈ hood X) : NearZ Y (hood X) :=
  by unfold hood; rw [← disc_eq h]; exact .disc _ _

theorem slot_rate : RateZ w.slot (hood 0) (p-d.tickCost) 0 := by
  apply rate
  intro V h v hv
  have hz : High 0 V := by simpa using (show High 0 (V-0) from h)
  exact (w.success.span v (by simpa using hv.high_norm_iff.mp hz)).magnify (by eprice [])

include w
theorem reaches (k : Kin r X Y) : Y ∈ hood X := k.diff.mono w.pos.le

theorem centered {q : ℝ} (k : High q (Y-X)) (hy : Reads Y y) :
    ‖y - hop w.t - w.x‖ ≺[thin] stepR q := by
  simpa only [sub_add_eq_sub_sub_swap] using (hy.sub w.where_.reads).high_norm_iff.mp k

theorem close (k : Y ∈ hood X) (hy : Reads Y y) : ‖y-hop w.t-w.x‖ ≺[thin] 1 := by
  simpa using w.centered k hy

theorem soft (k : Y ∈ hood X) (hy : Reads Y y) : Soft (y-hop w.t) :=
  w.success.screen.soft.along (w.close k hy)

theorem send_rate : ∃ q, RateZ w.send (hood X) q 0 := by
  obtain ⟨q,hq⟩ := exists_low w.wall.ne'
  have s := w.success.screen
  have l := w.where_.wall.low_iff.mp hq
  refine ⟨-(r+q),rate ?_⟩
  intro Y k y hy
  have a : Lens ⊤ (stepR (-(r+q))) w.b.read (y-hop w.t) :=
    (s.read_soft (w.soft k hy)).mono
      (show (stepR r)⁻¹ * (depth w.x)⁻¹ ≲[thin] stepR (-(r+q)) by eprice [l])
  simp only [sub_eq_add_neg] at a
  unfold send; simp only [sub_eq_add_neg]
  exact a.translate.magnify (by eprice [])

variable (k : Kin r X Y)

theorem local_at (hy : Reads Y y) : Address w.T w.t Y (y-hop w.t) :=
  ⟨w.where_.base,by simpa⟩

include k

theorem radius : 0 < AxK.srad Y := by
  obtain ⟨y,hy⟩ := exists_reads Y
  have a := w.soft (w.reaches k) hy
  have b := (w.local_at hy).radius
  have c : Low 0 (AxK.srad Y) := b.low_iff.mpr (by simpa using a.radius)
  exact lt_of_le_of_ne (b.nonneg (a.pos.mono le_of_lt)) c.ne_zero.symm

theorem small (hy : Reads Y y) : ‖w.send y‖ ≺[thin] 1 :=
  w.success.screen.small (w.centered k.diff hy) <|
    (((w.local_at hy).wall.sub w.where_.wall).div w.where_.wall w.wall.ne').high_iff.mp k.rel

theorem return_y (hy : Reads Y y) :
    Ev (depth (y-hop w.t) • w.slot (w.send y) = w.H (y-hop w.t)) := by
  have a := (w.local_at hy).wall.ev_pos k.wall
  have b := (w.soft (w.reaches k) hy).pos
  have c : Ev (w.b.Open (w.send y)) :=
    w.success.screen.opens (w.small k hy).bound
  filter_upwards [a,b,c] with _ ha hb hc
  have e : w.b.U (w.send y) = y-hop w.t := Shutter.Box.Open.right hc ⟨hb,ha⟩
  rw [slot,e,relative,smul_inv_smul₀ ha.ne']

theorem agree (hy : Reads Y y) : Ev (L y = w.H (y-hop w.t)) := by
  have a : Ev (‖y-hop w.t-w.x‖ ≤ 1/2) := by eprice [w.close (w.reaches k) hy]
  filter_upwards [a,w.time,w.copy] with _ ha ht hc
  set v := y-hop w.t
  have g : |v 0 - w.x 0| ≤ 1/2 := (norm_le_pi_norm (v-w.x) 0).trans ha
  exact (congrArg L (sub_add_cancel y (hop w.t)).symm).trans
    (hc v (by rw [abs_le]; constructor <;> linarith only [abs_le.mp g, abs_le.mp ht]))

variable [TransferTheory]

theorem send_draws : DrawsAt w.consult w.send Y :=
  let ⟨_,h⟩ := w.send_rate
  h.tame.models_shadowZ.drawsAt h.tame (near (w.reaches k))

theorem fits : w.consult Y ∈ hood 0 := by
  change High 0 (w.consult Y - 0)
  rw [sub_zero]
  obtain ⟨y,h⟩ := exists_reads Y
  exact ((w.send_draws k).reads h).high_norm_iff.mpr (by simpa using w.small k h)

theorem chart :
    Marks Y (hop w.t) (fun Z => G.z Z • w.answer (w.consult Z)) w.H := by
  have a : Marks Y (hop w.t) G.z depth := DrawsAt.sub
    (.const (.div .pi_const (.ofNat 2) (by norm_num))) (marks_radius (w.radius k))
  have b : DrawsAt w.answer w.slot (w.consult Y) :=
    w.slot_rate.tame.models_shadowZ.drawsAt w.slot_rate.tame (near (w.fits k))
  exact (DrawsAt.smul a (b.comp (w.send_draws k))).congr_raw fun _ hy =>
    (w.return_y k hy).mono Eq.symm

theorem decode :
    issue L =ᶠ[nhdsZ Y] fun Z => G.z Z • w.answer (w.consult Z) := by
  have h : DrawsAt (fun Z => G.z Z • w.answer (w.consult Z)) L Y :=
    DrawsAt.congr_raw (w.chart k) (fun _ => w.agree k)
  exact h.eventually.mono fun _ g => (g.reads (.rep _)).ofZ_eq

theorem decoded : (G.z Y)⁻¹ • issue L Y = w.answer (w.consult Y) := by
  have e : issue L Y = G.z Y • w.answer (w.consult Y) := by
    have g := mem_of_mem_nhdsZ (w.decode k); exact g
  rw [e, inv_smul_smul₀ k.wall.ne']

omit k
omit [TransferTheory] in
theorem here : Kin r X X :=
  ⟨by rw [sub_self]; exact .zero, by rw [sub_self, zero_div]; exact .zero,w.wall⟩

theorem marks : Marks X (hop w.t) (issue L) w.H :=
  DrawsAt.congr (w.chart w.here) (w.decode w.here)

theorem solved : Price (p + 0.56*d.k) (f X + SlabFG.vary d (issue L) X) :=
  w.success.solved w.marks

theorem lift : DrawsAt (issue L) L X :=
  DrawsAt.congr_raw w.marks (fun _ => w.agree w.here)

theorem price : Price (p-d.tickCost) ((G.z X)⁻¹ • issue L X) := by
  rw [w.decoded w.here]
  exact w.slot_rate.price_shadowZ (w.fits w.here)

theorem arc {g : K → XK} (h : Arc g) (a : ∀ t ∈ delta, Kin r X (g t)) :
    Arc (fun t => (G.z (g t))⁻¹ • issue L (g t)) := by
  obtain ⟨_,v⟩ := w.send_rate
  have a₁ : Arc (fun t => w.consult (g t)) :=
    v.hol_shadowZ h (fun _ ht => w.reaches (a _ ht))
  have a₂ : Arc (fun t => w.answer (w.consult (g t))) :=
    w.slot_rate.hol_shadowZ a₁ (fun _ ht => w.fits (a _ ht))
  exact a₂.congr fun _ ht => (w.decoded (a _ ht)).symm

theorem value : Reads (issue L X) (w.H w.x) :=
  w.marks.reads w.where_.reads

theorem symm : (issue L X).IsSymm :=
  Matrix.ext fun i j =>
    (w.value j i).eq (w.value i j) (w.success.symm.mono fun s => s.apply _ _)

theorem early (ht : Ev (w.x 0 ≤ -94)) : issue L X = 0 :=
  w.value.eq .zero (w.success.early ht)

theorem tile {V : XK} {v : Hy X4} (hv : Reads V v) (hp : Ev (∀ y, L (y+v) = L y)) :
    issue L (X+V) = issue L X := by
  let y : Hy X4 := rep (X+V)
  have hy : Reads X (y-v) := by simpa using (Reads.rep (X+V)).sub hv
  have r : Reads (issue L X) (L y) := (w.lift.reads hy).congr
    (hp.mono fun h => by simpa using (h (y-v)).symm)
  exact r.ofZ_eq

end Leaf

/-! ## Decode a bound batch -/

namespace Binding

private theorem small {δ : K} (h : High 0 δ) : δ < 1/10 := by
  obtain ⟨v,hv⟩ := exists_reads δ
  have q : δ ≤ 1/20 :=
    hv.le (.div .one (.ofNat 20) (by norm_num)) (show Ev (v ≤ 1/20) by eprice [hv.high_iff.mp h])
  exact q.trans_lt (by norm_num)

private theorem lower {i hi : K} {l : Hy ℝ} (ht : X 0 ∈ SlabFG.window d i (-99) hi)
    (h : Reads (X 0 - SlabFG.stamp d i) l) : Ev (-99.1 ≤ l) := by
  obtain ⟨δ,s,a,_⟩ := ht
  have r : Reads (-99 - 1/10 : K) (-99 - 1/10) :=
    .sub (.neg (.ofNat 99)) (.div .one (.ofNat 10) (by norm_num))
  exact (r.ev_lt h (by linarith only [small s,a])).mono fun u => by linarith only [u]

private theorem upper {i : K} {l : Hy ℝ} (ht : X 0 ∈ SlabFG.window d i (-99) 99)
    (h : Reads (X 0 - SlabFG.stamp d i) l) : Ev (l ≤ 99.1) := by
  obtain ⟨δ,s,_,b⟩ := ht
  have r : Reads (99 + 1/10 : K) (99 + 1/10) :=
    .add (.ofNat 99) (.div .one (.ofNat 10) (by norm_num))
  exact (h.ev_lt r (by linarith only [small s,b])).mono fun u => by linarith only [u]

variable {e' : K} {roll : Hy (ℝ → Field4)}
variable (b : Binding d f roll L) (s : Batch d e' f p r roll)
include b s

theorem on_page (hx : X ∈ surface d e') {i : K} (hi : IntK i)
    (ht : X 0 ∈ SlabFG.window d i (-99) 99) :
    ∃ w : Leaf d f p r L X, w.T = SlabFG.stamp d i := by
  obtain ⟨j,t,u,hj,at_j,at_i,reloc,c⟩ := b.site hi
  obtain ⟨x,hx'⟩ := exists_reads (X-hop (SlabFG.stamp d i))
  have a : Address (SlabFG.stamp d i) u X x := ⟨at_i, by simpa using hx'.add (read_hop at_i)⟩
  have time := ((lower ht a.time).and (upper ht a.time)).mono fun z => abs_le.mpr z
  exact ⟨⟨_,_,_,_,s.pos,a,hx.2,time,c,
    s.serve hj at_j reloc a hx.1.1 hx.2 time⟩, rfl⟩

theorem page (hx : X ∈ surface d e') : Nonempty (Leaf d f p r L X) :=
  let ⟨_,hi,ht⟩ := hx.1.2
  let ⟨w,_⟩ := b.on_page s hx hi ht
  ⟨w⟩

variable [TransferTheory]

theorem draft : Draft d e' r p f (issue L) where
  tiles _ hv _ hx :=
    let ⟨_,h,g⟩ := b.tiles hv
    let ⟨w⟩ := b.page s hx
    w.tile h g
  symm _ hx := let ⟨w⟩ := b.page s hx; w.symm
  solved _ hx := let ⟨w⟩ := b.page s hx; w.solved
  early X hx he := by
    obtain ⟨i,hi,δ,q,l,h⟩ := he
    obtain ⟨w,hw⟩ := b.on_page s hx hi ⟨δ,q,l,h.trans (by linarith)⟩
    have a : X 0 - w.T < -94 := by rw [hw]; linarith only [h,small q]
    exact w.early ((w.where_.time.ev_lt (.neg (.ofNat 94)) a).mono le_of_lt)
  fringe := {
    lift := by
      refine ⟨relative L, fun _ hx _ hy => ?_⟩
      obtain ⟨w⟩ := b.page s hx
      exact ((read_depth hy).inv w.wall.ne').smul (w.lift.reads hy)
    price := fun hx => let ⟨w⟩ := b.page s hx; w.price
    arc := by
      intro g path
      obtain ⟨w⟩ := b.page s (path.maps zero_mem_delta)
      exact w.arc path.plot.1 (fun _ ht => ⟨(path.plot.2 ht).1,(path.plot.2 ht).2,(path.maps ht).2⟩)
  }

end Binding

/-! ## Binding with real indices

Stamped copies can be selected on the **real** side by rounding.
We do this in order to get a single global lift for the issue,
including exact tiling. There is no choice of representatives in the
algorithm.
-/

namespace Spine

section

omit [Zoom]

variable {A : Type} [Field A] (b : Ticks A)

def stride := b.step + 100 * b.period

def mark (i : A) := b.center i + i * 100 * b.period

def space := (1 + 100 * b.beats) * b.period

theorem formula (i : A) : mark b i = b.start + i * stride b := by
  unfold mark stride Ticks.center; ring

theorem spacing (h : b.beats ≠ 0) : space b = b.beats * stride b := by
  rw [space,stride,Ticks.step,mul_add,mul_div_cancel₀ _ h]
  ring

theorem skip (h : b.beats ≠ 0) (i v : A) :
    mark b (i + v*b.beats) = mark b i + v * space b := by
  rw [formula,formula,spacing b h]
  ring

end

section

omit [Zoom]

variable (b : Ticks ℝ)

def find (t : ℝ) : ℝ := round ((t - b.start)/stride b)

def idx (i : ℝ) : ℝ := i - (round (i / b.beats) : ℝ)*b.beats

def bind (roll : ℝ → Field4) (x : X4) :=
  let i := find b (x 0)
  roll (mark b (idx b i)) (x-hop (mark b i))

variable {b} (s : b.GoodR)
include s

theorem beats : 0 < b.beats := lt_of_lt_of_le (by norm_num) s.beats_ge

theorem stride_gt : 200 < stride b := by
  have hp : 2 < b.period := by
    rw [s.period_eq]
    apply lt_of_lt_of_le _ (mul_le_mul s.lam_mem.1 (mul_le_mul s.beats_ge Real.two_le_pi
      (by norm_num) (beats s).le) (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.999).trans s.lam_mem.1))
    norm_num
  have d : 0 < b.step := div_pos ((by norm_num : (0:ℝ)<2).trans hp) (beats s)
  unfold stride
  linarith only [hp,d]

theorem step_pos : 0 < stride b := lt_trans (by norm_num) (stride_gt s)

theorem read_eq (roll : ℝ → Field4) (x : X4) (hx : |x 0| ≤ 100) (i : ℤ) :
    bind b roll (x + hop (mark b i)) = roll (mark b (idx b i)) x := by
  have q : round (((x 0 + mark b i) - b.start)/stride b) = i := by
    rw [round_eq_iff, formula]
    constructor
    · rw [le_div_iff₀ (step_pos s)]
      linarith only [stride_gt s,(abs_le.mp hx).1]
    · rw [div_lt_iff₀ (step_pos s)]
      linarith only [stride_gt s,(abs_le.mp hx).2]
  simp [bind,find,q]

theorem find_slide (v : ℤ) (t : ℝ) :
    find b (t + v * space b) = find b t + v*b.beats := by
  obtain ⟨m,e⟩ := s.beats_int
  have hi : (v : ℝ)*b.beats = ((v*(m*2) : ℤ) : ℝ) := by
    push_cast
    rw [← e]; ring
  rw [find, add_sub_right_comm, add_div, spacing b (beats s).ne', ← mul_assoc,
    mul_div_cancel_right₀ _ (step_pos s).ne', hi, round_add_intCast, Int.cast_add]
  rfl

theorem idx_slide (v : ℤ) (i : ℝ) : idx b (i+v*b.beats) = idx b i := by
  rw [idx,add_div,mul_div_cancel_right₀ _ (beats s).ne',round_add_intCast,
    Int.cast_add,add_mul,add_sub_add_right_eq_sub]
  rfl

theorem bind_slide (roll : ℝ → Field4) (v : ℤ) (x : X4) :
    bind b roll (x + hop (v*space b)) = bind b roll x := by
  simp [bind,find_slide s,idx_slide s,skip _ (beats s).ne',hop_add]

end

variable (s : d.Sound)
include s

theorem beat_ne : d.booth.beats ≠ 0 :=
  (lt_of_lt_of_le (by norm_num : (0:K) < 2) s.good.ticks.beats_ge).ne'

theorem integral : IntK d.booth.beats := by
  simpa only [← two_mul, mul_div_cancel₀ _ (two_ne_zero (α := K))] using!
    s.good.ticks.beats_int.add s.good.ticks.beats_int

theorem good : Ev d.raw.GoodR := s.good.traces.filed.mono fun b => b.ticks

theorem read_beat : Reads d.booth.beats d.raw.beats := s.good.traces.ticks 8
theorem read_period : Reads d.booth.period d.raw.period := s.good.traces.ticks 2

local notation "R" => d.raw.toTicks

theorem read_mark {i : K} {v : Hy ℝ} (h : Reads i v) :
    Reads (SlabFG.stamp d i) (mark R v) := by
  have a : Reads d.booth.start d.raw.start := s.good.traces.ticks 12
  exact .add (a.add (h.mul ((read_period s).div (read_beat s) (beat_ne s))))
    ((h.mul (.ofNat 100)).mul (read_period s))

theorem read_space : Reads (SlabFG.book d) (space R) :=
  .mul (.add .one (.mul (.ofNat 100) (read_beat s))) (read_period s)

omit s in
private theorem round_moderate {v : Hy ℝ} (h : Moderate v) :
    Moderate (Int.cast (round v)) := by
  let t : Hy ℝ := Int.cast (round v)
  have g : Moderate (v-t) := (Moderate.const _).of_bound
    (.of_abs_le (.of_forall ((abs_sub_round _).trans (le_abs_self _))))
  simpa [t] using h.sub g

theorem reads_index {i : K} {v : Hy ℝ} (h : Reads i v) (hi : IntK i) :
    ∃ j k, IntK j ∧ IntK k ∧ j = i + k*d.booth.beats ∧ Reads j (idx R v) := by
  obtain ⟨z,hz⟩ := (round_moderate (h.div (read_beat s) (beat_ne s)).moderate).exists_value
  have int : IntK z := ⟨round (v/d.raw.beats),hz⟩
  exact ⟨_,_,hi.sub (int.mul (integral s)),int.neg,by rw [neg_mul,sub_eq_add_neg],
    h.sub (hz.mul (read_beat s))⟩

omit s in
private theorem slide {v : XK} {k : K} (h : IntK k) : Slides v (hop (k * v 0)) := by
  intro i
  cases i using Fin.cases
  · exact ⟨_,h,rfl⟩
  rw [hop_after]
  exact .zero

variable {e : K} (paper : SlabFG.Paper d e r p f)
include paper

theorem relocate {i k : K} (hk : IntK k) :
    Move d f (SlabFG.stamp d (i + k*d.booth.beats)) (SlabFG.stamp d i) := by
  change Move d f (mark _ _) (mark _ _)
  rw [skip _ (beat_ne s)]
  constructor
  · intro x
    rw [add_sub_cancel_left,space,← mul_assoc]
    have c : IntK 100 := by simpa using IntK.natCast 100
    exact s.ground.stored.tile (slide (hk.mul (.add .one (c.mul (integral s))))) x
  · intro x
    rw [add_sub_cancel_left]
    exact paper.stored.tile (slide hk) x

omit s paper in
private theorem slides_book {V : XK} (h : Slides (bookPer d) V) :
    ∃ k, IntK k ∧ V = hop (k * SlabFG.book d) := by
  obtain ⟨k,hk,a⟩ := h 0
  refine ⟨_,hk,funext fun i => ?_⟩
  cases i using Fin.cases
  · exact a
  rename_i j
  obtain ⟨_,_,b⟩ := h j.succ
  rw [hop_after,b,show bookPer d j.succ = 0 from hop_after _ j, mul_zero]

theorem binding (roll : Hy (ℝ → Field4)) : Binding d f roll (bind R roll) where
  site {i} hi := by
    obtain ⟨v,hv⟩ := hi
    obtain ⟨_,k,hj,hk,rfl,h⟩ := reads_index s hv ⟨_,hv⟩
    exact ⟨_,_,_,hj,read_mark s h,read_mark s hv,relocate s paper hk,
      (good s).mono fun g x hx => read_eq g _ _ hx _⟩
  tiles hv := by
    obtain ⟨_,⟨m,h⟩,rfl⟩ := slides_book hv
    exact ⟨_,read_hop (h.mul (read_space s)), (good s).mono fun g => bind_slide g _ _⟩

end Spine

theorem passage [TransferTheory] [FilterTheory] [PorchTheory] [EE.Theory] [WAction.Theory]
    {C : ℝ} {m : Machine C} {e e' : K}
    (s : Ready d e e' r C m) (h : SlabFG.Paper d e r p f) :
    ∃ g, Draft d e' r p f g :=
  let ⟨_,b⟩ := s.make h
  ⟨_, (Spine.binding s.toSound h _).draft b⟩

end

section

/-! ## The press is available -/

open ZoomCalc Ultra

theorem provide [Request] [Design] [Block] [Foundry] [Foundry.ArchSea]
    [EE.Theory] [WAction.Theory] [TransferTheory] [FilterTheory] [PorchTheory]
    [Seal] [Bill.Theory] :
    Foundry.Press := by
  obtain ⟨C,_,h⟩ := Foundry.ArchSea.air
  obtain ⟨m⟩ := exists_machine C
  constructor
  refine ((DayEstablished.high 10000).and
    (DayEstablished.of_stage (Established.entry (h m.η m.hη)))).mp ?_
  rintro _ d sd ⟨hi,air⟩
  constructor
  intro e e' r p f he gap last size range paper
  have s : Ready d e e' r C m :=
    ⟨⟨⟨sd,hi,range⟩, he,.mk gap size,last⟩,air⟩
  exact passage s paper

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Slab.Press.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Press
