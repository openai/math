module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Oar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Net
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageLamp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Routing between chamber and EF coordinates (PRS I.D)

For a pair of paced solutions (a `Tape`) we assign maps on Cartesian
domains:
* EF map `loc` for each radial chamber patch;
* Minkowski map `ice` for axis patches.

We can do this using an auxiliary family of *static* placement charts (a
`Voyage`, with fixed placement geometry at each phase) as a guide.
Away from the seam we just use that formula at the local phase.
On radial patches near the seam:

1. assign static EF coordinates for both chambers, at the local phase;
2. take the two raw times this predicts;
3. use that pair as DN coordinates in the actual solution.

This modification ensures exact compatibility; it interpolates smoothly
into the simple formula away from the seam. A `Plan` fixes this construction
(including choices of small widths) given the voyage and the strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set Filter Sphere Ultra
open Real (exp)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped Stage.Notation FastInstances FastInstances.Elementwise
sb_fix_matrix

open Mirror

/-! ## Chamber geometry -/

/-- Chamber radius. -/
def rod (i : Bool) (x : V 4) := rad (sp (outof i x))

/-- Chamber clock. -/
def stern (i : Bool) (x : V 4) := outof i x 0

variable {i : Bool} {x : V 4} {r θ : ℝ}

lemma cd_stern (m : x ∈ port i) : ContDiffAt ℝ ∞ (stern i) x :=
  contDiffAt_pi.mp (contDiffAt_outof m) _

lemma c_rod (m : x ∈ port i) : ContinuousAt (rod i) x :=
  continuous_rad.continuousAt.comp (continuous_sp.continuousAt.comp
    (contDiffAt_outof m).continuousAt)

lemma scale_rod (m : x ∈ port i) (k : ℝ) :
    rod i (exp k • x) = rod i x := by simp [rod, outof_exp_smul m, sp_sub]

lemma scale_stern (m : x ∈ port i) (k : ℝ) :
    stern i (exp k • x) = stern i x - k := by simp [stern, outof_exp_smul m]

/-- Full radial chamber patch. -/
structure On (i : Bool) (x : V 4) : Prop where
  mem : x ∈ port i
  row : rod i x ∈ Oar.row

namespace On
variable (h : On i x)
include h

lemma ne : x ≠ 0 := port_subset _ h.mem

lemma space : sp (outof i x) ≠ 0 := rad_pos_iff.mp h.row.1

lemma off : sp x ≠ 0 := by rw [← into_outof h.mem]; exact Box.sp_into_zero.not.mpr h.space

lemma cd : ContDiffAt ℝ ∞ (rod i) x :=
  link (link (contDiffAt_outof h.mem) contDiff_sp.contDiffAt) (contDiffAt_rad h.space)

lemma around : ∀ᶠ y in 𝓝 x, On i y := by
  filter_upwards [(isOpen_port i).mem_nhds h.mem, (c_rod h.mem).eventually
    (isOpen_Ioo.mem_nhds h.row)]
  exact fun _ m r => ⟨m, r⟩

lemma turn : outof (!i) x = PRS.across (outof i x) := by
  simpa [into_outof h.mem] using outof_into_other i h.space

lemma rod_turn : rod (!i) x = dual (rod i x) := by rw [rod, h.turn]; exact rad_across h.space

lemma stern_turn : stern (!i) x = stern i x - shift (clock (rod i x)) := by
  rw [stern, h.turn, PRS.across, tx_zero]; rfl

end On

/-! ## Static EF maps -/

namespace Oar

variable (o : Oar)

/-- Static central EF map. -/
def mark (i : Bool) (x : V 4) :=
  (stern i x - o.L i (rod i x), o.y i (rod i x))

/-- Static predicted raw EF time. -/
def whenAt (i : Bool) (x : V 4) :=
  (o.mark i x).1 + o.L i 0.125

def nulls (i : Bool) (x : V 4) := (o.whenAt i x, o.whenAt (!i) x)

/-- Static predicted raw radial coordinate. -/
def depth (i : Bool) (r : ℝ) := o.y i r - o.y i 0.125

def delta (i : Bool) (r : ℝ) := shift (clock r) - (o.L i r - o.L i 0.125) +
  (o.L (!i) (dual r) - o.L (!i) 0.125)

/-- Minkowski coordinates near axis (time sign convention as for
`garden`, i.e. reversed from the T convention in module `Oar`). -/
def snow (i : Bool) (x : V 4) :=
  tx (-Box.sign i * o.A i * x 0) (o.B i • sp x)

lemma scale_snow (i x) (k : ℝ) : o.snow i (k • x) = k • o.snow i x := by
  rw [snow, snow, ← tx_smul, sp_smul, smul_comm]
  simp; congr 1; ring

lemma scale_mark (m : x ∈ port i) (k) :
    o.mark i (exp (-k) • x) = Tape.tr k (o.mark i x) := by
  simp [mark, scale_rod m, scale_stern m, Tape.tr]
  ring

lemma scale_when (m : x ∈ port i) (k) :
    o.whenAt i (exp (-k) • x) = o.whenAt i x + k := by
  simp [whenAt, o.scale_mark m, Tape.tr]
  ring

lemma diff (m : On i x) :
    o.whenAt i x - o.whenAt (!i) x = o.delta i (rod i x) := by
  simp only [whenAt, mark, delta, m.stern_turn, m.rod_turn]
  rarith

lemma zero_delta (i) : o.delta i 0.125 = 0 := by
  simp [delta, dual_rim, Taper.clock_mid, shift_right (show (-14 : ℝ) ≤ 0 by norm_num)]

variable {o} {p : Pair}

namespace Valid
variable (v : o.Valid p 0.141)
include v

lemma depth (i r) : o.depth i r = o.y i r - p.m i := by rw [Oar.depth, v.rim]

lemma shift (m : On i x) (l : dual (rod i x) < 0.141) :
    Tape.shift p i ((o.mark i x).2 - p.m i) = o.whenAt i x - o.whenAt (!i) x := by
  rw [o.diff m]
  have a := v.cross_L i _ m.row l
  have b := v.cross_L i _ rim_mem (by rw [dual_rim]; norm_num)
  rw [v.rim, dual_rim, Taper.clock_mid, shift_right (by norm_num)] at b
  simp only [Tape.shift, mark, sub_add_cancel, delta]
  rarith [a, b]

lemma strict (i) : StrictMonoOn (o.y i) row :=
  strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ m => (v.y i _ m).continuousAt.continuousWithinAt)
    fun _ m => v.dy i _ (interior_subset m)

lemma cd_mark (m : On i x) : ContDiffAt ℝ ∞ (o.mark i) x :=
  ((cd_stern m.mem).sub (link m.cd (v.L i _ m.row))).prodMk (link m.cd (v.y i _ m.row))

end Valid

namespace Stroke
open SmoothBranching.Extensions
variable {P : ℝ → Pair} {F : ℝ → Oar} (v : Stroke P F)
include v

lemma cd_mark (θ) (m : On i x) :
    ContDiffAt ℝ ∞ (fun z => (F z.1).mark i z.2) (θ, x) :=
  let r := contDiffAt_fst.prodMk (link (contDiffAt_snd (p := (θ, x))) m.cd)
  ((link contDiffAt_snd (cd_stern m.mem)).sub (link r (v.L i θ _ m.row))).prodMk
    (link r (v.y i θ _ m.row))

lemma cd_when (θ) (m : On i x) :
    ContDiffAt ℝ ∞ (fun z => (F z.1).whenAt i z.2) (θ, x) :=
  (v.cd_mark θ m).fst.add
    (link ((contDiffAt_fst (p := (θ, x))).prodMk contDiffAt_const) (v.L i θ _ rim_mem))

lemma cd_nulls (θ) (m : On i x) (n : On (!i) x) :
    ContDiffAt ℝ ∞ (fun z => (F z.1).nulls i z.2) (θ, x) :=
  (v.cd_when θ m).prodMk (v.cd_when θ n)

lemma snow_cd (i) :
    ContDiff ℝ ∞ (fun z : ℝ × V 4 => (F z.1).snow i z.2) :=
  ((contDiff_const.mul ((v.A i).comp contDiff_fst)).mul
    (contDiff_pi.mp contDiff_snd 0)).tx
    (((v.B i).comp contDiff_fst).smul (contDiff_sp.comp contDiff_snd))

private lemma ends :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1, (F θ).Tip i r ∧ (F θ).y i r < -4 := by
  rw [eventually_all]
  intro i
  have e : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, (F θ).B i * r * 3 < (F θ).A i := by
    refine around_compact isCompact_Icc fun θ _ => ?_
    refine (((((v.B i).continuous.comp continuous_snd).mul continuous_fst).mul
      continuous_const).continuousAt).eventually_lt
      (((v.A i).continuous.comp continuous_snd).continuousAt) ?_
    simpa using (v.valid θ).A i
  filter_upwards [v.tip, e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r t a b θ z
  refine ⟨t θ i, lt_of_mul_lt_mul_right ?_ (mul_pos ((v.valid θ).B i) b).le⟩
  rw [(t θ i).1]
  rarith [a θ z]

omit v in
@[elab_without_expected_type]
private lemma step {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} {x} (c : ContinuousAt f x) (d : ContinuousAt g (f x)) :
    ContinuousAt (fun z => g (f z)) x := d.comp c

private lemma patch {S : Strip} (s : S.Valid) :
    ∀ᶠ r in 𝓝 (0.125 : ℝ), dual r ∈ row ∧ ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
      (F θ).depth i r ∈ S.collar ∧ |(F θ).delta i r| < S.η / 100 := by
  have d := (cd_dual rim_mem.1).continuousAt
  have m : dual 0.125 ∈ row := dual_rim.symm ▸ rim_mem
  refine (d.eventually (isOpen_Ioo.mem_nhds m)).and (eventually_all.mpr fun i =>
    around_compact isCompact_Icc fun θ _ => ?_)
  have c := (Taper.cd_clock rim_mem.1).continuousAt
  have a : ContinuousAt (fun r => shift (clock r)) 0.125 := by
    refine c.congr ?_
    filter_upwards [c.eventually (lt_mem_nhds (show -14 < clock 0.125 by
      rw [Taper.clock_mid]; norm_num))] with r l
    exact (shift_right l.le).symm
  have f : ContinuousAt Prod.fst ((0.125 : ℝ), θ) := continuousAt_fst
  have g : ContinuousAt Prod.snd ((0.125 : ℝ), θ) := continuousAt_snd
  have dep : ContinuousAt (fun z => (F z.2).depth i z.1) (0.125, θ) :=
    (step (g.prodMk f) (v.y i _ _ rim_mem).continuousAt).sub
      (step (g.prodMk continuousAt_const) (v.y i _ _ rim_mem).continuousAt)
  have de : ContinuousAt (fun z => (F z.2).delta i z.1) (0.125, θ) :=
    ((step f a).sub
      ((step (g.prodMk f) (v.L i _ _ rim_mem).continuousAt).sub
        (step (g.prodMk continuousAt_const) (v.L i _ _ rim_mem).continuousAt))).add
      ((step (g.prodMk (step f d)) (v.L (!i) _ _ m).continuousAt).sub
        (step (g.prodMk continuousAt_const) (v.L (!i) _ _ rim_mem).continuousAt))
  refine (dep.eventually (isOpen_Ioo.mem_nhds ?_)).and (de.abs.eventually (gt_mem_nhds ?_))
  · simpa [depth] using s.pos
  · simpa [zero_delta] using s.pos

end Stroke
end Oar

/-! ## Choice and patch domains -/

/-- Plan with radial ranges:

* `(a,e)` radial patch; `(0,u)` with margin
* `[0,b)` axis patch
* `(l,u)` DN modification available; ramp in from `start` to `stop`.

Here "with margin" indicates the larger working domain. -/
structure Plan where
  S : Strip
  B : Pair → Box
  P : ℝ → Pair
  F : ℝ → Oar
  strip : S.Valid
  trip : Voyage B P F
  a : ℝ
  b : ℝ
  l : ℝ
  start : ℝ
  stop : ℝ
  e : ℝ
  u : ℝ
  a_pos : 0 < a
  ab : a < b
  small : b < 0.1
  tiny : b < Box.speed / 4
  tip : ∀ r ∈ Ioo 0 b, ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1, (F θ).Tip i r ∧ (F θ).y i r < -4
  -- l < start < stop < 0.125 < e < u
  low : 0.11 < l
  begin_lt : l < start
  gap : start < stop
  stop_lt : stop < 0.125
  edge : 0.125 < e
  wide : e < u
  top : u < 0.14
  mirror : dual stop > e
  patch : ∀ r ∈ Ioo l u, dual r ∈ Oar.row ∧ ∀ i, ∀ θ ∈ Icc (0 : ℝ) 1,
    (F θ).depth i r ∈ S.collar ∧ |(F θ).delta i r| < S.η / 100

lemma plan {S B P F} (s : Strip.Valid S) (v : Voyage B P F) :
    ∃ j : Plan, j.S = S ∧ j.B = B ∧ j.P = P ∧ j.F = F := by
  obtain ⟨r, r0, t⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp v.stroke.ends
  obtain ⟨b, b0, bu⟩ := exists_between (lt_min r0
    (lt_min (show (0 : ℝ) < 0.1 by norm_num) (div_pos Box.speed_pos (show (0 : ℝ) < 4 by norm_num))))
  obtain ⟨a, a0, ab⟩ := exists_between b0
  obtain ⟨x, y, ⟨x0, y0⟩, patch⟩ := mem_nhds_iff_exists_Ioo_subset.mp (v.stroke.patch s)
  obtain ⟨l, ll, lr⟩ := exists_between (max_lt x0 (show (0.11 : ℝ) < 0.125 by norm_num))
  obtain ⟨start, ls, sm⟩ := exists_between lr
  obtain ⟨stop, gap, end_⟩ := exists_between sm
  rw [max_lt_iff] at ll
  have m : 0.125 < dual stop := dual_rim.symm.trans_lt
    (dual_anti (show 0 < stop by linarith only [ll.2, ls, gap]) Oar.rim_mem.1 end_)
  obtain ⟨u, ul, uh⟩ := exists_between (lt_min y0 (show (0.125 : ℝ) < 0.14 by norm_num))
  obtain ⟨e, edge, eh⟩ := exists_between (lt_min ul m)
  simp only [lt_min_iff] at bu uh eh
  refine ⟨⟨_, _, _, _, s, v, a, b, l, start, stop, e, u, a0, ab, bu.2.1, bu.2.2, ?_, ll.2, ls, gap,
    end_, edge, eh.1, uh.2, eh.2, ?_⟩, rfl, rfl, rfl, rfl⟩
  · exact fun _ h => t ⟨h.1, h.2.trans bu.1⟩
  · exact fun _ h => patch ⟨ll.1.trans h.1, h.2.trans uh.1⟩

namespace Plan

variable (j : Plan)

/-- Relaxed patch for locating by EF coordinates. -/
structure Field (i : Bool) (x : V 4) : Prop extends On i x where
  lt : rod i x < j.u

/-- Seam neighborhood. -/
structure Cut (i : Bool) (x : V 4) : Prop extends j.Field i x where
  above : j.l < rod i x

/-- Radial patch for unrolling to Cartesian. -/
structure Clear (i : Bool) (x : V 4) : Prop where
  mem : x ∈ port i
  span : rod i x ∈ Ioo j.a j.e

/-- Minkowski patch for unrolling to Cartesian. -/
structure White (i : Bool) (x : V 4) : Prop where
  mem : x ∈ port i
  lt : rod i x < j.b

lemma valid (θ) : (j.F θ).Valid (j.P θ) 0.141 := j.trip.stroke.valid θ

lemma pair (θ) : (j.P θ).Valid := (j.valid θ).pair

lemma bl : j.b < j.l := j.small.trans (lt_trans (by norm_num) j.low)

lemma l_stop : j.l < j.stop := j.begin_lt.trans j.gap

lemma l_rim : j.l < 0.125 := j.l_stop.trans j.stop_lt

lemma cover (m : x ≠ 0) : ∃ i, j.Clear i x ∨ j.White i x := by
  obtain ⟨i, h, s⟩ := own_exists m
  refine ⟨i, ?_⟩
  rcases lt_or_ge (rod i x) j.b with l|l
  · exact .inr ⟨h, l⟩
  · exact .inl ⟨h, j.ab.trans_le l, s.trans_lt j.edge⟩

lemma field (m : x ∈ port i) (p : 0 < rod i x) (u : rod i x < j.u) :
    j.Field i x :=
  ⟨⟨m, p, (u.trans j.top).trans (by norm_num)⟩, u⟩

variable {j}

lemma Field.around (m : j.Field i x) : ∀ᶠ y in 𝓝 x, j.Field i y := by
  filter_upwards [m.toOn.around, (c_rod m.mem).eventually (gt_mem_nhds m.lt)]
  exact fun _ a b => ⟨a, b⟩

lemma Cut.around (m : j.Cut i x) : ∀ᶠ y in 𝓝 x, j.Cut i y := by
  filter_upwards [m.toField.around, (c_rod m.mem).eventually (lt_mem_nhds m.above)]
  exact fun _ a b => ⟨a, b⟩

lemma Clear.around (m : j.Clear i x) : ∀ᶠ y in 𝓝 x, j.Clear i y := by
  filter_upwards [(isOpen_port i).mem_nhds m.mem, (c_rod m.mem).eventually
    (isOpen_Ioo.mem_nhds m.span)]
  exact fun _ a b => ⟨a, b⟩

lemma White.around (m : j.White i x) : ∀ᶠ y in 𝓝 x, j.White i y := by
  filter_upwards [(isOpen_port i).mem_nhds m.mem, (c_rod m.mem).eventually (gt_mem_nhds m.lt)]
  exact fun _ a b => ⟨a, b⟩

lemma Clear.scale (m : j.Clear i x) (k) : j.Clear i (exp k • x) :=
  ⟨(smul_mem_port _ (Real.exp_pos k) _).mpr m.mem, by rw [scale_rod m.mem]; exact m.span⟩

lemma White.scale (m : j.White i x) (k) : j.White i (exp k • x) :=
  ⟨(smul_mem_port _ (Real.exp_pos k) _).mpr m.mem, by rw [scale_rod m.mem]; exact m.lt⟩

lemma Clear.ne (m : j.Clear i x) : x ≠ 0 := port_subset _ m.mem

lemma White.ne (m : j.White i x) : x ≠ 0 := port_subset _ m.mem

lemma Clear.field (m : j.Clear i x) : j.Field i x :=
  j.field m.mem (j.a_pos.trans m.span.1) (m.span.2.trans j.wide)

private lemma gt_stop (m : x ∈ port i) (n : x ∈ port (!i)) (l : rod (!i) x < j.e) :
    j.stop < rod i x := by
  have p := ((j.a_pos.trans j.ab).trans j.bl).trans j.l_stop
  have e := other_lt_dual (dual_pos j.stop) i (outof i x)
  rw [into_outof m, dual_dual p] at e
  exact e.mp ⟨n, l.trans j.mirror⟩

lemma Clear.overlap (m : j.Clear i x) (n : j.Clear (!i) x) :
    j.stop < rod i x := gt_stop m.mem n.mem n.span.2

lemma Clear.cut (m : j.Clear i x) (n : j.Clear (!i) x) : j.Cut i x :=
  ⟨m.field, j.l_stop.trans (m.overlap n)⟩

lemma White.either (m : j.White i x) {c} (n : j.Clear c x ∨ j.White c x) : c = i := by
  by_contra h
  obtain rfl : c = !i := by cases c <;> cases i <;> first | rfl | exact (h rfl).elim
  have e := ((m.lt.trans j.bl).trans j.l_stop).not_gt
  rcases n with n|n
  · exact e (gt_stop m.mem n.mem n.span.2)
  · exact e (gt_stop m.mem n.mem (((n.lt.trans j.bl).trans j.l_rim).trans j.edge))

namespace Cut
variable (m : j.Cut i x)
include m

lemma dual_row : dual (rod i x) ∈ Oar.row := (j.patch _ ⟨m.above, m.lt⟩).1

lemma other : On (!i) x :=
  ⟨Box.mem_port _ m.off, by rw [m.rod_turn]; exact m.dual_row⟩

lemma shift (θ) : Tape.shift (j.P θ) i (((j.F θ).mark i x).2 - (j.P θ).m i) =
    ((j.F θ).nulls i x).1 - ((j.F θ).nulls i x).2 :=
  (j.valid θ).shift m.toOn m.dual_row.2

variable (z : θ ∈ Icc (0 : ℝ) 1)
include z

lemma collar : ((j.F θ).mark i x).2 - (j.P θ).m i ∈ j.S.collar := by
  have c := ((j.patch _ ⟨m.above, m.lt⟩).2 i _ z).1
  rw [(j.valid θ).depth] at c
  exact c

lemma band : j.S.band ((j.F θ).nulls i x) := by
  simp only [Strip.band, Oar.nulls, (j.F θ).diff m.toOn]
  exact ((j.patch _ ⟨m.above, m.lt⟩).2 i _ z).2

end Cut

lemma Field.split (m : j.Field i x) : rod i x < j.start ∨ j.Cut i x :=
  (lt_or_ge _ _).imp_right fun h => ⟨m, j.begin_lt.trans_le h⟩

lemma Field.shallow (m : j.Field i x) (z : θ ∈ Icc (0 : ℝ) 1) :
    ((j.F θ).mark i x).2 - (j.P θ).m i < j.S.η := by
  rcases m.split with l|c
  · refine lt_trans (sub_neg.mpr ?_) j.strip.pos
    rw [← (j.valid θ).rim]
    exact (j.valid θ).strict i m.row Oar.rim_mem ((l.trans j.gap).trans j.stop_lt)
  · exact (c.collar z).2

/-! ## Garden match -/

namespace White
variable (m : j.White i x)
include m

lemma low : rod i x < j.start := (m.lt.trans j.bl).trans j.begin_lt

lemma iceberg (z : θ ∈ Icc (0 : ℝ) 1) (p : 0 < rod i x) :
    ((j.F θ).mark i x).2 < -4 := (j.tip _ ⟨p, m.lt⟩ i _ z).2

lemma coords :
    x = tx (-Box.sign i * exp (-stern i x)) (exp (-stern i x) • sp (outof i x)) := by
  have r : rod i x ≤ exp (-90) :=
    ((m.lt.trans j.tiny).trans (by linarith only [Box.speed_pos] : Box.speed / 4 < Box.speed)).le.trans
      (Real.exp_le_exp.mpr (by norm_num))
  have e := into_near_axis i (stern i x) r
  rw [stern, tx_sp, into_outof m.mem] at e
  cases i <;> simpa [Box.sign, stern] using e

lemma snow (θ) :
    (j.F θ).snow i x =
      tx (exp (-stern i x) * (j.F θ).A i) ((exp (-stern i x) * (j.F θ).B i) • sp (outof i x)) := by
  conv_lhs => rw [m.coords]
  rw [Oar.snow, tx_zero, sp_tx, smul_smul, mul_comm ((j.F θ).B i)]
  cases i <;> simp [Box.sign, mul_comm]

lemma garden_match (z : θ ∈ Icc (0 : ℝ) 1) (p : 0 < rod i x) :
    (j.F θ).snow i x = garden.point ((j.F θ).mark i x) (dir (sp x)) := by
  have g := Box.dir_into i (outof i x)
  rw [into_outof m.mem] at g
  obtain ⟨a, b⟩ := (j.tip _ ⟨p, m.lt⟩ i _ z).1
  have l : (j.F θ).y i (rod i x) ≠ 0 := ((m.iceberg z p).trans (by norm_num)).ne
  rw [m.snow, g]
  conv_lhs => rw [← rad_smul_dir (sp (outof i x)), smul_smul, ← rod]
  simp only [garden, Oar.mark, neg_add_rev, neg_neg, sub_eq_add_neg, Real.exp_add, b]
  congr 1
  · field_simp
    linear_combination -a
  · congr 1
    field_simp
    linear_combination a

end White
end Plan

/-! ## Actual EF maps -/

def lateAt (x : V 4) := -Real.log (rad x)

lemma late_cd (m : x ≠ 0) : ContDiffAt ℝ ∞ lateAt x :=
  ((contDiffAt_rad m).log (rad_pos_iff.mpr m).ne').neg

lemma late_scale (m : x ≠ 0) (k) : lateAt (exp (-k) • x) = lateAt x + k := by
  rw [lateAt, rad_smul, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (rad_pos_iff.mpr m).ne', Real.log_exp, lateAt]
  rarith

namespace Plan
variable (j : Plan)

def weight (i : Bool) (x : V 4) :=
  Real.smoothTransition ((rod i x - j.start) / (j.stop - j.start))

lemma weight_cd (m : On i x) : ContDiffAt ℝ ∞ (j.weight i) x :=
  link ((m.cd.sub contDiffAt_const).div_const _)
    Real.smoothTransition.contDiff.contDiffAt

end Plan

namespace Tape

variable (W : Tape) (j : Plan)

def θat (x : V 4) := W.phase (lateAt x)

/-- Minkowski map near axis. -/
def ice (i : Bool) (x : V 4) := (j.F (W.θat x)).snow i x

/-- Static EF prediction at the local phase. -/
def spot (i : Bool) (x : V 4) := (j.F (W.θat x)).mark i x

/-- DN coordinates predicted at the local phase. -/
def nulls (i : Bool) (x : V 4) := (j.F (W.θat x)).nulls i x

/-- EF map using these as **actual** DN coordinates, via the net
and gauge. -/
def dn (i : Bool) (x : V 4) := (W.dial i).tag (W.net j.S i (W.nulls j i x))

/-- Actual EF map. On overlap with opposite chamber's radial patch
we will have `loc = dn`. -/
def loc (i : Bool) (x : V 4) :=
  W.spot j i x + j.weight i x • (W.dn j i x - W.spot j i x)

variable {j}

lemma low (l : rod i x < j.start) : W.loc j i x = W.spot j i x := by
  rw [loc, Plan.weight, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l.le) (sub_pos.mpr j.gap).le)]
  simp

lemma low_around (m : On i x) (l : rod i x < j.start) :
    W.loc j i =ᶠ[𝓝 x] W.spot j i :=
  ((c_rod m.mem).eventually (gt_mem_nhds l)).mono fun _ => W.low

lemma high (l : j.stop < rod i x) : W.loc j i x = W.dn j i x := by
  rw [loc, Plan.weight, Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr j.gap)).mpr (by gcongr)), one_smul, add_sub_cancel]

lemma both (m : j.Clear i x) (m' : j.Clear (!i) x) :
    W.loc j i =ᶠ[𝓝 x] W.dn j i :=
  (m.around.and m'.around).mono fun _ h => W.high (h.1.overlap h.2)

lemma swap_nulls (i) : W.nulls j (!i) = fun x => (W.nulls j i x).swap := by
  funext x
  simp [nulls, Oar.nulls]

lemma scale_θat (m : x ≠ 0) (k) :
    W.θat (exp (-k) • x) = (W.window k).θat x := by rw [θat, late_scale m]; rfl

lemma scale_ice (j i) (m : x ≠ 0) (k) :
    W.ice j i (exp (-k) • x) = exp (-k) • (W.window k).ice j i x := by
  rw [ice, W.scale_θat m, Oar.scale_snow]; rfl

lemma scale_spot (j) (m : On i x) (k) :
    W.spot j i (exp (-k) • x) = tr k ((W.window k).spot j i x) := by
  rw [spot, W.scale_θat m.ne, Oar.scale_mark _ m.mem]; rfl

lemma scale_nulls (m : j.Cut i x) (k) :
    W.nulls j i (exp (-k) • x) = (W.window k).nulls j i x + (k, k) := by
  rw [nulls, W.scale_θat m.ne, Oar.nulls, Oar.scale_when _ m.mem, Oar.scale_when _ m.other.mem]
  rfl

variable {W} {n : ℕ}

variable (h : W.Ready j.S n)

-- Keep the plan implicit (dot notation infers it from the syntactic strip projection).

namespace Ready
include h

lemma phase_mem (x) : W.θat x ∈ Icc (0 : ℝ) 1 := h.range _

lemma band (m : j.Cut i x) : j.S.band (W.nulls j i x) := m.band (h.phase_mem x)

lemma scale_dn (m : j.Cut i x) (k) :
    W.dn j i (exp (-k) • x) = tr k ((W.window k).dn j i x) := by
  rw [dn, W.scale_nulls m, dn, window_tag, net, net, h.window_Y i k ((h.window k).band m)]
  rfl

lemma scale_loc (m : j.Field i x) (k) :
    W.loc j i (exp (-k) • x) = tr k ((W.window k).loc j i x) := by
  rcases m.split with l|c
  · rw [W.low (by rwa [scale_rod m.mem]), low _ l, W.scale_spot _ m.toOn]
  rw [loc, W.scale_spot _ m.toOn, h.scale_dn c, loc]
  simp only [Plan.weight, scale_rod m.mem]
  ext <;> simp [tr]
  ring

lemma tip (m : j.White i x) (c : j.Clear i x) :
    (W.loc j i x).2 < -4 ∧
    W.ice j i x = garden.point (W.loc j i x) (dir (sp x)) := by
  rw [W.low m.low]
  exact ⟨m.iceberg (h.phase_mem x) c.field.row.1, m.garden_match (h.phase_mem x) c.field.row.1⟩

end Ready

/-! ### Smoothness -/

namespace Joint

variable {A : ℝ → Tape} (a : Joint A j.S n)
include a

lemma θat_cd (t) (m : x ≠ 0) :
    ContDiffAt ℝ n (fun z => (A z.1).θat z.2) (t, x) :=
  link (contDiffAt_fst.prodMk (link (contDiffAt_snd (p := (t, x)))
    ((late_cd m).of_le (by exact_mod_cast le_top)))) a.phase.contDiffAt

lemma ice_cd (i t) (m : x ≠ 0) :
    ContDiffAt ℝ n (fun z => (A z.1).ice j i z.2) (t, x) :=
  link ((a.θat_cd t m).prodMk contDiffAt_snd)
    ((j.trip.stroke.snow_cd i).contDiffAt.of_le (by exact_mod_cast le_top))

lemma spot_cd (t) (m : On i x) :
    ContDiffAt ℝ n (fun z => (A z.1).spot j i z.2) (t, x) :=
  link ((a.θat_cd t m.ne).prodMk contDiffAt_snd)
    ((j.trip.stroke.cd_mark _ m).of_le (by exact_mod_cast le_top))

lemma nulls_cd (t) (m : j.Cut i x) :
    ContDiffAt ℝ n (fun z => (A z.1).nulls j i z.2) (t, x) :=
  link ((a.θat_cd t m.ne).prodMk contDiffAt_snd)
    ((j.trip.stroke.cd_nulls _ m.toOn m.other).of_le (by exact_mod_cast le_top))

lemma dn_cd (t) (m : j.Cut i x) :
    ContDiffAt ℝ n (fun z => (A z.1).dn j i z.2) (t, x) :=
  let d := a.nulls_cd t m
  let f := link (contDiffAt_fst.prodMk d) (a.Y i t ((a.ready t).band m))
  link (contDiffAt_fst.prodMk (d.fst.prodMk f)) (a.tag i).contDiffAt

lemma loc_cd (t) (m : j.Field i x) :
    ContDiffAt ℝ n (fun z => (A z.1).loc j i z.2) (t, x) := by
  have s := a.spot_cd t m.toOn
  rcases m.split with l|c
  · refine s.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((c_rod m.mem).eventually (gt_mem_nhds l))]
    exact fun _ => low _
  · have w := link (contDiffAt_snd (p := (t, x))) (j.weight_cd m.toOn)
    exact s.add ((w.of_le (by exact_mod_cast le_top)).smul ((a.dn_cd t c).sub s))

end Joint

namespace Ready
include h

lemma loc_cd (m : j.Field i x) : ContDiffAt ℝ n (W.loc j i) x :=
  link ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id) (h.joint_const.loc_cd 0 m)

lemma ice_cd (i) (m : x ≠ 0) : ContDiffAt ℝ n (W.ice j i) x :=
  link ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id) (h.joint_const.ice_cd i 0 m)

lemma nulls_cd (m : j.Cut i x) : ContDiffAt ℝ n (W.nulls j i) x :=
  link ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id) (h.joint_const.nulls_cd 0 m)

end Ready

/-! ### Exact freezing -/

/-- On a plateau after raw time `b`. -/
def FlatFrom (W : Tape) (j : Plan) (θ b : ℝ) : Prop :=
  ∀ t, b < t → W.Holds j.S (j.P θ) t ∧ W.phase t = θ

lemma still_flatFrom (j θ b) : (still (j.P θ) θ).FlatFrom j θ b :=
  fun _ _ => ⟨still_holds .., rfl⟩

lemma Late.flatFrom (k : W.Late j.S (j.P 1)) (b) :
    ∀ᶠ t in atTop, (W.window t).FlatFrom j 1 b := by
  obtain ⟨a, h⟩ := eventually_atTop.mp k
  filter_upwards [eventually_ge_atTop (a - b)] with t l s m
  obtain ⟨w, e⟩ := h (s + t) (by linarith only [m, l])
  exact ⟨w.window, e⟩

namespace FlatFrom
variable {b : ℝ} (f : W.FlatFrom j θ b) (z : θ ∈ Icc (0 : ℝ) 1)
include f

lemma θ_eq (l : b < lateAt x) : W.θat x = θ := (f _ l).2

lemma ice (i) (ne : x ≠ 0) (l : b < lateAt x) :
    W.ice j i =ᶠ[𝓝 x] (j.F θ).snow i := by
  filter_upwards [(late_cd ne).continuousAt.eventually (lt_mem_nhds l)] with y k
  rw [Tape.ice, f.θ_eq k]

include z h

omit z in
lemma old (r : b + 1 < (j.F θ).whenAt i x) :
    (W.dial i).old ((j.F θ).mark i x) =
      ((j.F θ).whenAt i x, ((j.F θ).mark i x).2 - (j.P θ).m i) :=
  (f _ (lt_trans (by linarith only) r)).1.old' h i _ (by rw [Oar.whenAt, (j.valid θ).lag]; rfl)

private lemma dn (m : j.Cut i x) (l : b < lateAt x) (r : b + 1 < (j.F θ).whenAt i x) :
    W.dn j i x = (j.F θ).mark i x := by
  rw [Tape.dn, nulls, f.θ_eq l, net, h.predict (j.pair θ) (m.band z) _ (m.collar z) (m.shift θ)]
  · change (W.dial i).tag ((j.F θ).whenAt i x, _) = _
    rw [← f.old h r, (h.good i).tag_old]
  intro t ht
  change b + 1 < ((j.F θ).nulls i x).1 at r
  have d := (abs_lt.mp (m.band z)).2
  exact (f t ((lt_min (by linarith only [r, d, j.strip.small]) (by linarith only [r])).trans_le
    ht.1)).1

lemma spot (m : j.Field i x) (l : b < lateAt x) (r : b + 1 < (j.F θ).whenAt i x) :
    W.loc j i x = (j.F θ).mark i x := by
  rcases m.split with a|c
  · rw [W.low a, Tape.spot, f.θ_eq l]
  · rw [loc, f.dn h z c l r, Tape.spot, f.θ_eq l, sub_self, smul_zero, add_zero]

/-- On the plateau (allowing leeway) the map is exactly static. -/
lemma loc (m : j.Field i x) (l : b < lateAt x) (r : b + 1 < (j.F θ).whenAt i x) :
    W.loc j i =ᶠ[𝓝 x] (j.F θ).mark i := by
  have c : ContinuousAt ((j.F θ).whenAt i) x :=
    (((j.valid θ).cd_mark m.toOn).fst.add contDiffAt_const).continuousAt
  filter_upwards [m.around, (late_cd m.ne).continuousAt.eventually (lt_mem_nhds l),
    c.eventually (lt_mem_nhds r)]
  exact fun _ => f.spot h z

lemma same (m : j.Field i x) (r : b + 1 < (j.F θ).whenAt i x) :
    (W.center i).Same ((j.P θ).rad i).pulse ((j.F θ).mark i x) ((j.F θ).mark i x) := by
  apply Holds.center h (j.pair θ)
  · rw [f.old h r]; exact (f _ ((lt_add_one b).trans r)).1
  · rw [zone, mem_ofPred, f.old h r]; exact m.shallow z

end FlatFrom
end Tape

namespace Plan
variable (j : Plan)

/-- Point can be installed using just plateau data after `b`. -/
def Safe (θ b : ℝ) (x : V 4) : Prop :=
  b < lateAt x ∧ ∃ i, j.White i x ∨ (j.Clear i x ∧ b + 1 < (j.F θ).whenAt i x)

lemma safe (θ) (a : x ≠ 0) : ∃ b, j.Safe θ b x := by
  obtain ⟨i, m⟩ := j.cover a
  obtain ⟨b, l⟩ := exists_lt (min (lateAt x) ((j.F θ).whenAt i x - 1))
  obtain ⟨k, r⟩ := lt_min_iff.mp l
  exact ⟨b, k, i, m.symm.imp_right fun h => ⟨h, lt_sub_iff_add_lt.mp r⟩⟩

variable {j} {b : ℝ}

lemma Safe.around (m : j.Safe θ b x) : ∀ᶠ y in 𝓝 x, j.Safe θ b y := by
  rcases m with ⟨l, i, w|⟨c, r⟩⟩
  · filter_upwards [w.around, (late_cd w.ne).continuousAt.eventually (lt_mem_nhds l)]
    exact fun _ a d => ⟨d, i, .inl a⟩
  · have g : ContinuousAt ((j.F θ).whenAt i) x :=
      ((((j.valid θ).cd_mark c.field.toOn).fst).add contDiffAt_const).continuousAt
    filter_upwards [c.around, (late_cd c.ne).continuousAt.eventually (lt_mem_nhds l),
      g.eventually (lt_mem_nhds r)]
    exact fun _ a d e => ⟨d, i, .inr ⟨a, e⟩⟩

lemma Safe.down (m : j.Safe θ b x) {a} (l : a ≤ b) : j.Safe θ a x := by
  obtain ⟨r, i, w⟩ := m
  exact ⟨l.trans_lt r, i, w.imp_right fun c => ⟨c.1, (add_le_add_left l 1).trans_lt c.2⟩⟩

lemma safe_compact (j : Plan) (θ) {K : Set (V 4)}
    (c : IsCompact K) (h : ∀ x ∈ K, x ≠ 0) :
    ∃ b, ∀ x ∈ K, j.Safe θ b x := by
  refine c.induction_on (p := fun S => ∃ b, ∀ x ∈ S, j.Safe θ b x)
    ⟨0, by simp⟩ (fun _ _ l ⟨b, v⟩ => ⟨b, fun _ m => v _ (l m)⟩) ?_ ?_
  · rintro _ _ ⟨a, u⟩ ⟨b, v⟩
    exact ⟨min a b, fun _ m => Or.elim m (fun k => (u _ k).down (min_le_left ..))
      (fun k => (v _ k).down (min_le_right ..))⟩
  · intro x m
    obtain ⟨b, l⟩ := j.safe θ (h _ m)
    exact ⟨{y | j.Safe θ b y}, nhdsWithin_le_nhds l.around, b, fun _ r => r⟩

end Plan

/-! ## First-order description through the seam -/

/-- EF tangent vector from DN components. -/
def pushDN (q H a : ℝ) (v : ℝ × ℝ) :=
  (a * v.1, q * (a * v.1) - (H / a) * v.2)

variable {j : Plan}

namespace Tape.Ready
variable {W : Tape} {n : ℕ} (h : W.Ready j.S n)
include h

private lemma d_tag (i : Bool) {s} (b : j.S.band s) (v : ℝ × ℝ) :
    let f := fun t => (W.dial i).tag (W.net j.S i t)
    Fwd f s v (f s)
      (pushDN ((W.center i).q (f s)) (W.H j.S i s) ((W.dial i).a s.1) v) := by
  have g := (h.net_speed i b).plane (h.net_dist i b) v.1 v.2
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero] at g
  refine (g.thenDo ((h.good i).fwd_tag ..)).gives ?_
  rw [(h.collar_paint _ (x := W.net j.S i s) (h.mem_Y i b).1.le).q_eq]
  simp only [pushDN, paint, Dial.repaint, net]
  congr 1
  have := (h.good i).a_ne s.1
  field_simp
  ring

lemma d_dn (m : j.Cut i x) (v : V 4) :
    Fwd (W.dn j i) x v (W.dn j i x)
      (pushDN ((W.center i).q (W.dn j i x)) (W.H j.S i (W.nulls j i x))
        ((W.dial i).a (W.nulls j i x).1) (fderiv ℝ (W.nulls j i) x v)) :=
  (Fwd.of_df ((h.nulls_cd m).differentiableAt h.cast_pos) rfl).thenDo
    (h.d_tag _ (h.band m) _)

end Tape.Ready

/-- Static analogue of `Ready.d_dn`; no need for an actual
stationary net — differentiate the shift relation. -/
lemma Plan.Cut.d_mark (m : j.Cut i x) (z : θ ∈ Icc (0 : ℝ) 1) (v : V 4) :
    let q := ((j.P θ).rad i).q ((j.F θ).mark i x).2
    fderiv ℝ ((j.F θ).mark i) x v = pushDN q q 1 (fderiv ℝ ((j.F θ).nulls i) x v) := by
  have n : ContDiffAt ℝ ∞ ((j.F θ).nulls i) x :=
    link ((contDiffAt_const (c := θ) (x := x)).prodMk contDiffAt_id)
      (j.trip.stroke.cd_nulls θ m.toOn m.other)
  have dn := Fwd.of_df (dx := v) (n.differentiableAt (by simp)) rfl
  have dy := Fwd.of_df (dx := v)
    (((j.valid θ).cd_mark m.toOn).differentiableAt (by simp)) rfl
  have a := Tape.model j.strip (j.pair θ) i (m.collar z)
  have e := dn.fst.unique (dy.fst.add (Fwd.const ((j.F θ).L i 0.125)))
  have d := (dy.snd.sub (Fwd.const ((j.P θ).m i))).chain a.dw
  have r := (dn.fst.sub dn.snd).unique
    (d.congr (m.around.mono fun _ h => (h.shift θ).symm))
  have p := a.pos
  simp only [Pair.shift, sub_add_cancel, sub_zero] at p r
  field_simp at r
  dsimp only [pushDN]
  rw [one_mul, div_one]
  exact Prod.ext (by simpa using e.symm) (by dsimp; rarith [r])

/-! ## Low limits -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Hy (V 4)}

/-- First order trace at one hyperpoint. -/
structure PrintD (p : Hy (V 4 → E)) (X : Hy (V 4)) (q : V 4 → E) (x : V 4) : Prop where
  df : DifferentiableAt ℝ q x
  hyper : Ev (DifferentiableAt ℝ p X)
  val : p X ⇒ₒ q x
  deriv (v : V 4) : fderiv ℝ p X v ⇒ₒ fderiv ℝ q x v

namespace PrintD

variable {p : Hy (V 4 → E)} {q : V 4 → E}

lemma ident (k : X ⇒ₒ x) : PrintD (fun t => t) X (fun t => t) x :=
  ⟨differentiableAt_id, .of_forall differentiableAt_id, k, fun v => by
    simp only [fderiv_fun_id]
    exact .const _⟩

private lemma mk' {d : Hy (V 4 → E)}
    (df : DifferentiableAt ℝ q x)
    (z : p X ⇒ₒ q x)
    (e : ∀ v : V 4, Ev (Fwd p X v (p X) (d v)))
    (c : ∀ v : V 4, d v ⇒ₒ fderiv ℝ q x v) : PrintD p X q x :=
  ⟨df, (e 0).mono fun h => h.df, z,
    fun v => (c v).congr ((e v).mono fun h => h.fd.symm)⟩

lemma pair {p' : Hy (V 4 → F)} {q' : V 4 → F}
    (a : PrintD p X q x) (b : PrintD p' X q' x) :
    PrintD (fun t => (p t, p' t)) X (fun t => (q t, q' t)) x := by
  refine mk' (d := fun v => (fderiv ℝ p X v, fderiv ℝ p' X v))
    (a.df.prodMk b.df) (a.val.prodMk b.val) (fun v => (a.hyper.and b.hyper).mono fun h =>
    (Fwd.of_df h.1 rfl).prod (Fwd.of_df h.2 rfl)) fun v => ?_
  exact also ((a.deriv v).prodMk (b.deriv v))
    ((Fwd.of_df a.df rfl).prod (Fwd.of_df b.df rfl)).fd.symm

@[elab_without_expected_type]
lemma map (a : PrintD p X q x) {g : E → F} (c : ContDiffAt ℝ ∞ g (q x)) :
    PrintD (fun t => g (p t)) X (fun t => g (q t)) x := by
  have df := c.differentiableAt (by simp)
  refine mk' (d := fun v => fderiv ℝ g (p X) (fderiv ℝ p X v)) (df.comp x a.df)
    (a.val.map_nhds c.continuousAt) ?_ fun v => ?_
  · intro v
    filter_upwards [a.hyper, a.val.ev ((c.of_le (show 1 ≤ (∞) by simp)).eventually (by simp))]
    exact fun _ h k => (Fwd.of_df h rfl).thenDo (Fwd.of_df k.differentiableAt_one rfl)
  exact also
    ((a.val.map_nhds (c.continuousAt_fderiv (by simp))).clm_apply (a.deriv v))
    ((Fwd.of_df a.df rfl).thenDo (Fwd.of_df df rfl)).fd.symm

lemma congr (a : PrintD p X q x) {p' : Hy (V 4 → E)} (e : Ev (p' =ᶠ[𝓝 X] p)) :
    PrintD p' X q x :=
  ⟨a.df, (a.hyper.and e).mono fun h => h.1.congr_of_eventuallyEq h.2,
    a.val.congr (e.mono fun h => h.self_of_nhds.symm),
    fun v => (a.deriv v).congr (e.mono fun h => by rw [h.fderiv_eq])⟩

lemma blend {p' : Hy (V 4 → E)} (a : PrintD p X q x) (b : PrintD p' X q x)
    {w : V 4 → ℝ} (u : PrintD w X w x) :
    PrintD (fun t => p t + w t • (p' t - p t)) X q x := by
  simpa using ((a.pair b).pair u).map
    (contDiffAt_fst.fst.add (contDiffAt_snd.smul (contDiffAt_fst.snd.sub contDiffAt_fst.fst)))

end PrintD
end

namespace Tape.Freeze
variable {W : Hy Tape} {n : ℕ} {X : Hy (V 4)} (h : Freeze W j.S n (j.P θ) θ) (k : X ⇒ₒ x)
include h k

private lemma θat (m : x ≠ 0) : PrintD W.θat X (fun _ => θ) x := by
  have c := (PrintD.ident k).map (late_cd m)
  refine PrintD.mk' (d := fun v => deriv W.phase (lateAt X) * fderiv ℝ lateAt X v)
    (differentiableAt_const _) (h.phase c.val) ?_ fun v =>
    also ((h.speed _).mul (c.deriv v)) (by simp)
  intro v
  exact (c.hyper.and h.ready).mono fun e =>
    (Fwd.of_df e.1 rfl).chain ((e.2.cd.differentiable e.2.cast_pos _).hasDerivAt)

lemma ice (i : Bool) (m : x ≠ 0) :
    PrintD (W.ice j i) X ((j.F θ).snow i) x :=
  ((h.θat k m).pair (PrintD.ident k)).map
    (j.trip.stroke.snow_cd i).contDiffAt

lemma spot (m : On i x) :
    PrintD (W.spot j i) X ((j.F θ).mark i) x :=
  ((h.θat k m.ne).pair (PrintD.ident k)).map (j.trip.stroke.cd_mark _ m)

/-- DN map tracks to order one by `predict` and the DN differential
formulas. -/
private lemma dn (m : j.Cut i x) :
    PrintD (W.dn j i) X ((j.F θ).mark i) x := by
  have g : PrintD (W.nulls j i) X ((j.F θ).nulls i) x :=
    ((h.θat k m.ne).pair (PrintD.ident k)).map
      (j.trip.stroke.cd_nulls _ m.toOn m.other)
  have c := h.ready.and (k.ev m.around)
  obtain ⟨y, _, H⟩ := h.predict (c.mono fun e => e.1.band e.2)
    g.val (m.collar h.range) (m.shift θ)
  have beat := h.beat g.val.fst
  have z : W.dn j i X ⇒ₒ (j.F θ).mark i x := by
    refine also ((beat.σ h.valid i g.val.fst).prodMk (beat.edge i y)) ?_
    simp [Oar.nulls, Oar.whenAt, (j.valid θ).lag]
  have q := (h.center z (m.shallow h.range)).q
  simp only [Pair.shift, sub_add_cancel] at H
  refine PrintD.mk' ((h.spot k m.toOn).df) z (fun v => c.mono fun e => e.1.d_dn e.2 v)
    fun v => ?_
  rw [m.d_mark h.range]
  have a := beat.a i
  have d := g.deriv v
  have b := a.mul d.fst
  exact b.prodMk ((q.mul b).sub ((H.div a one_ne_zero).mul d.snd))

/-- First-order tracking of the EF placement. -/
lemma loc (m : j.Field i x) :
    PrintD (W.loc j i) X ((j.F θ).mark i) x := by
  have g := h.spot k m.toOn
  rcases m.split with l|c
  · refine g.congr ?_
    filter_upwards [k.ev m.toOn.around, k.ev ((c_rod m.mem).eventually (gt_mem_nhds l))]
    exact fun _ => low_around _
  · exact g.blend (h.dn k c) ((PrintD.ident k).map (j.weight_cd m.toOn))

lemma loc_zone (m : j.Field i x) : Ev (W.loc j i X ∈ W.zone i j.S) :=
  h.zone (h.loc k m).val (m.shallow h.range)

lemma loc_values (m : j.Field i x) :
    Values (W.center i) (W.loc j i X) ((j.P θ).rad i) ((j.F θ).mark i x).2 :=
  h.center (h.loc k m).val (m.shallow h.range)

end Tape.Freeze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage
