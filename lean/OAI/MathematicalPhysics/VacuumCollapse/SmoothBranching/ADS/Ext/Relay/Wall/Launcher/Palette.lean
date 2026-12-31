module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher.Patina
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Drizzle.API

/-!
# Printing and rendering the wall

Here we continue the verification of the wall formulas for a family
of nominations (`Palette`). A few pointwise properties suffice for:

* printing, i.e., readiness and analytic width through launch;
* full compatibility with the raw formulas (rendering).

We also get joint lifts: for these we exploit the choice of raw
representatives rather than further analytic estimates. Thus the
width for printing (which is uniform) need not be sharp.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.ZRead
open Ultra ZoomCalc DSL Ops Geod
open scoped Grease
variable [Zoom]

/-! ## A pointwise criterion -/

structure LitAt (f : Mold K) (b : Param K) : Prop where
  lit : f.Lit (f.r.encode b).1 (f.label b)
  stamp : f.Passport b
  fits : Drizzle.fits (f.factor (f.label b))
  frame : ExactPrice 0 (f.guide.frame (f.r.encode b).1).det

structure Lamp (p : Palette) (σ w : ℝ) : Prop extends Brim p σ where
  price : 0 ≤ w
  air (x) : Hol p.nom (disc w x)
  symm (v x) : (p.g v x).IsSymm
  burn (v) {b} : b ∈ field p.r.p → LitAt (p.mix v) b

theorem LitAt.fresh [Drizzle.Theory] {f : Mold K} {b : Param K} (l : LitAt f b)
    {u} (pos : 0 ≤ u) :
    Drizzle.Fresh u f.g
      (f.guide.start (f.r.encode b).1 (f.guide.j (f.r.encode b).1)) (f.r.encode b).2 := by
  have j : (f.r.encode b).2 = f.elapsed b / f.factor (f.label b) := by
    rw [Mold.elapsed,f.step_tick]
    exact (mul_div_cancel_left₀ _ l.stamp.ground.factor_ne).symm
  obtain ⟨_,k⟩ := l.stamp.range
  rw [j,l.lit.initial]
  exact .of_fuel k l.fits (Low.mono (by zprice []) pos)

theorem time_cost {p} {z : Param K} (h : z ∈ field p) : Price 0 z.2 :=
  Price.of_abs_le (by zprice []) (h.2.le.trans (le_abs_self _))

theorem Taut.affine {r : Rig K} {σ} (l : Taut r σ) {z} (h : z ∈ field r.p) :
    Price 0 (r.encode z).2 := l.tick_price (time_cost h)

namespace Lamp
variable {p : Palette} {σ w u : ℝ} (l : Lamp p σ w) (pay : w + σ ≤ u)
include l pay

theorem le : w ≤ u := (le_add_of_nonneg_right l.cost).trans pay

theorem hol (v x) : Hol (p.g v) (disc u x) :=
  (l.air (v,x)).comp ((Hol.const v).pair .id)
    (fun _ h => high_prod_iff.mpr ⟨by simp,(mem_disc.mp h).mono (l.le pay)⟩)

variable [ArcTheory] [ElemTheory]

omit l pay [ArcTheory] [ElemTheory] in
private theorem slice {X Y : Type} [Arcs X] [Sub X] [Prices X] [Arcs Y] [Prices Y]
    {f : K × X → Y} {v x} (h : FairZ u (v,x) f) :
    FairZ u x (fun y => f (v,y)) :=
  let i : Set.MapsTo (Prod.mk v) (disc u x) (disc u (v,x)) :=
    fun _ k => high_prod_iff.mpr ⟨by simp,k⟩
  ⟨h.nonneg,h.hol.comp ((Hol.const v).pair .id) i, fun _ k => h.bound _ (i k)⟩

theorem fringe (v a) :
    (p.mix v).fringe.Ready u (p.mix v).guide a :=
  ⟨slice (l.wide l.price l.air pay v a).2.launch,
   fun _ _ => Mold.slope _ _ l.laser.low.ne_zero,
   (Mold.bias ..).1, (Mold.bias ..).2⟩

variable [Drizzle.Theory]

theorem ready (v) {b} (h : b ∈ field p.r.p) :
    (p.mix v).guide.Ready u Drizzle.units (p.r.encode b) := by
  have j := l.burn v h
  have a := l.price.trans (l.le pay)
  exact {
    wide := slice (l.wide l.price l.air pay v _).1
    margin := j.lit.pure.margin a (j.frame.low.mono a)
    safe := (j.fresh a).safe a (fun _ _ => l.hol pay v _)
    symm := fun _ _ x _ => l.symm v x
  }

theorem printed (v) : Printed (p.mix v) u where
  rig := l.toOK
  zoom := rfl
  launch _ := l.launch (raw l.p_pos _) l.price (l.air _)
  lit h := (l.burn v h).lit
  stamp h := (l.burn v h).stamp
  encode h := ⟨0,(l.encode (Sweep.id _ _ le_rfl) (time_cost h)).hol⟩
  safe h := ⟨_,l.ready pay v h⟩

theorem framed {v} (s : (p.mix v).course.Sound p.r.p p.r.s) :
    Framed (p.mix v) u where
  toPrinted := l.printed pay v
  sound := s
  fringe _ := l.fringe pay v _
  parse {z} h := by
    have i := Sweep.id (p.r.encode z) u (l.price.trans (l.le pay))
    exact ⟨u,(l.parse (i.mono (l.le pay) l.price) (l.affine h)
      ((i.fst.app 2).scaleLoss l.spin.low pay l.price)).hol⟩

end Lamp

/-! ## Rendering: read the rig and through to crank inputs -/

structure RigRead (r : Rig K) (s : Hy (Rig ℝ)) : Prop where
  ok : r.OK
  p : Reads r.p s.p
  spin : Reads r.s s.s
  copy [UIdx] : s.copy = r.copy
  south [UIdx] : s.south = r.south
  w : Reads r.w s.w
  ν : Reads r.ν s.ν
  pitch : Reads r.ℓ s.ℓ
  k : Reads r.k s.k

attribute [local zread] decimal_read sqrt_read rise_read sin_read cos_read sign_read

namespace RigRead
variable {r : Rig K} {s : Hy (Rig ℝ)} (h : RigRead r s)
include h

theorem start : Models r.start s.start := by
  intro x _ _ k
  simp only [Rig.start,@h.copy]
  exact hoist_read _ h.p h.ok.p_pos.ne' k

omit h in
private theorem clamp : Models (Rig.clamp (A:=K)) Rig.clamp := by
  intro x _ _ k
  dsimp only [Rig.clamp]
  zread [k]

theorem pace : Models r.pace s.pace := by
  unfold Rig.pace
  zread [h.pitch,h.p,clamp]
  · exact h.ok.p_pos.ne'
  · intro a _
    exact mul_ne_zero (by norm_num)
      ((show (0:K)<0.01 by norm_num).trans_le (Rig.clamp_range _).1).ne'

theorem encode : Models r.encode s.encode := by
  intro x _ _ k
  simp only [Rig.encode,Rig.tick,Rig.pack,Rig.form,@h.copy]
  zread [h.pitch,h.spin,h.start,h.pace,k]
  · exact Taut.root27.low.ne_zero
  · exact (r.pace_pos _).ne'

theorem parse : Models r.parse s.parse := by
  intro x _ _ k
  simp only [Rig.parse,Rig.time,Rig.unpack,@h.copy]
  zread [h.pitch,h.spin,h.start,h.pace,k]
  exact h.ok.s_pos.ne'

variable {d u : K} {d' u' : Hy ℝ}

theorem bar (a : Reads d d') : Models (r.bar d) (s.bar d') := by
  intro x _ _ k
  simp only [Rig.bar,Rig.lo,Rig.hi,@h.copy]
  zread [a,k,h.w,low_read r.copy h.p,high_read r.copy h.p] <;> exact h.ok.w_pos.ne'

theorem stencil (a : Reads d d') (b : Reads u u') :
    Models (r.stencil d u) (s.stencil d' u') := by
  intro x _ _ k
  unfold Rig.stencil Rig.clock
  zread [b,k,h.bar a,h.parse]

theorem tag (i) : Models (r.tag i) (fun a =>
    s.label a * Turn.raw (Rig.tagSide i) (a.1 0 / (2*Real.pi))) := by
  have m : Models r.label s.label :=
    h.stencil (.ofNat _) (decimal_read ..)
  unfold Rig.tag
  zread [m,Turn.models (b:=Rig.tagSide i)]
  exact mul_ne_zero two_ne_zero K.pi_pos.ne'

theorem hinge : Models r.hinge s.hinge := by
  unfold Rig.hinge; zread [h.ν]; exact h.ok.ν_pos.ne'

theorem plus : Models r.plus s.plus := by
  unfold Rig.plus; zread [h.ν]; exact h.ok.ν_pos.ne'

theorem minus : Models r.minus s.minus := by
  unfold Rig.minus; zread [h.ν]; exact h.ok.ν_pos.ne'

end RigRead

/-- Through raw differentiation at a fine scale. -/
structure Negative (f : Mold K) (g : Hy (Mold ℝ)) (τ : Hy ℝ) (u : ℝ) : Prop where
  rig : RigRead f.r g.r
  zoom : f.d = Dials.zoom
  meter : Models f.g g.g
  dial [UIdx] : g.d = Dials.raw τ
  fine : Fine u τ

namespace Negative
variable {f : Mold K} {g : Hy (Mold ℝ)} {τ : Hy ℝ} {u : ℝ} (h : Negative f g τ u)
include h

theorem sign : Reads (f.r.copy.sign:K) g.r.copy.sign := by
  simp only [@h.rig.copy]; exact sign_read _

theorem skew : Reads f.skew g.skew := h.sign.mul h.rig.pitch

theorem charge : Reads f.C g.C := h.sign.mul h.rig.p

theorem beta : Reads f.β g.β := by
  simp only [Mold.β,@h.rig.south]
  zread

theorem exp (x) : ExpOK (f.r.start x) ∧ ExpOK (-f.r.start x) := by
  have e : ExpOK 1 := by simpa using (ExpOK.real 1)
  have k := (h.rig.ok.start_abs x).trans (by norm_num : (0.5:K) ≤ 1)
  exact ⟨e.of_le ((le_abs_self _).trans k),e.of_le ((neg_le_abs _).trans k)⟩

theorem q : Models f.q g.q := by
  intro x _ _ k
  simp only [Mold.q,@h.rig.copy,@h.rig.south]
  refine flip_read _ (predict_read h.rig.p h.rig.ok.p_pos h.rig.spin _ ?_
    (h.exp _).1 (h.exp _).2)
  unfold Mold.hoisted Mold.aperture
  zread [k,h.skew,h.rig.start]

theorem radius : Models f.radius g.radius := by
  intro x _ _ k
  simp only [Mold.radius,@h.rig.copy]
  exact (Reads.ofNat 3).add (h.rig.spin.mul (radial_read h.rig.p h.rig.ok.p_pos _ (k.apply 1)
    (h.rig.start trivial (k.apply 1)) (h.exp _).1 (h.exp _).2))

attribute [local zread] flip_read unit_read unitDot_read

omit h in
@[local zread]
private theorem read_tetrad {a b c d : Pt K} {A B C D : Hy (Pt ℝ)}
    (i : Reads a A) (j : Reads b B) (k : Reads c C) (l : Reads d D) :
    Reads (tetrad a b c d) (tetrad A B C D) := by
  unfold tetrad; zread [i,j,k,l]

theorem axes : Models f.axes g.axes := by
  intro x _ _ k
  simp only [Mold.axes,@h.rig.copy,@h.rig.south,south]
  zread [k,h.rig.start,h.radius]

theorem v : Models f.v g.v := by
  intro x _ _ k
  simp only [Mold.v,@h.rig.copy]
  exact radialDot_read h.rig.p h.rig.ok.p_pos _ k (h.rig.start trivial k)
    (h.exp _).1 (h.exp _).2

theorem y : Models f.y g.y := by
  unfold Mold.y; zread [h.skew,h.sign,h.rig.start]

theorem atLabel : Models f.atLabel g.atLabel := by
  unfold Mold.atLabel Mold.clamp
  zread [h.rig.p,h.rig.spin]
  all_goals first | exact h.rig.ok.p_pos.ne' | exact h.rig.ok.s_pos.ne'

theorem panel : Models f.panel g.panel := by
  intro x _ _ k
  dsimp only [Mold.panel,Mold.clip,Mold.saddle,Mold.flap,Rig.clock]
  zread [k,h.rig.p,h.rig.parse]
  exact h.rig.ok.p_pos.ne'

theorem extract {x : Pt K} {X : Hy (Pt ℝ)} (k : Reads x X)
    (p : AxK.srad x ≠ 0) : Reads (f.observe x) (g.extract X) := by
  rw [←Mold.extract_eq]
  simp only [Mold.extract,@h.rig.south]
  zread [k,h.beta,h.rig.spin]
  all_goals first | exact fun _ => p | exact h.rig.ok.s_pos.ne'

end Negative

/-! ## Through focus and to the sheet -/

structure Developing (f : Mold K) (g : Hy (Mold ℝ)) (τ : Hy ℝ) (u : ℝ) : Prop
    extends Negative f g τ u where
  pos : 0 ≤ u
  cost : ExactPrice 0 f.r.p
  start_hol (x) : Hol f.r.start (disc u x)
  hol (x) : Hol f.g (disc u x)
  lead_hol {x} : RawBand f.r.p x → Hol f.lead (disc u x)
  χ_hol {x} : RawBand f.r.p x → Hol f.χ (disc u x)
  prime {x} : RawBand f.r.p x → Primed f x
  printed : Printed f u

namespace Developing
variable {f : Mold K} {g : Hy (Mold ℝ)} {τ : Hy ℝ} {u : ℝ} (h : Developing f g τ u)

private theorem read_bil {m : Mat4 K} {x y : Pt K}
    {M : Hy (Mat4 ℝ)} {X Y : Hy (Pt ℝ)}
    (i : Reads m M) (j : Reads x X) (k : Reads y Y) :
    Reads (Geod.bil m x y) (Geod.bil M X Y) := by
  unfold Geod.bil
  zread [i,j,k]

include h

variable [TransferTheory] [FilterTheory]

theorem start : Models f.h g.h := by
  intro x _ _ k
  obtain ⟨_,_,i,j,p,m⟩ := h.fine
  simp only [Mold.h,h.zoom,@h.dial]
  exact (h.rig.start.mono (Set.subset_univ _)).render_difZ (h.start_hol x) i j p m k Reads.one

attribute [local zread] sh_read ch_read

theorem z : Models f.z g.z := by
  intro x _ _ k
  obtain ⟨a,b⟩ := h.exp x
  unfold Mold.z Mold.radialSlope slope
  zread [k,h.sign,h.start,h.rig.start,h.rig.p,h.rig.spin,h.v]
  all_goals first | assumption | exact (K.sqrt_pos.mpr h.rig.ok.p_pos).ne'

structure Run (f : Mold K) (g : Hy (Mold ℝ)) (x : Vec K) (Y : Hy (Vec ℝ)) : Prop where
  lead : Reads (f.lead x) (g.lead Y)
  gain : Reads (f.crank x).gain (g.crank Y).gain
  χ : Reads (f.χ x) (g.χ Y)
  column : Reads (f.column x) (g.column Y)
  step : Reads (f.crank x).step (g.crank Y).step

theorem run {x Y} (hx : RawBand f.r.p x) (r : Reads x Y) : Run f g x Y := by
  let c := f.crank x
  let d : Hy (Crank ℝ) := g.crank Y
  have a := r.apply 1
  have ax := h.axes trivial r
  have m : Reads c.m d.m :=
    ((ZRead.Builtin.transpose ax).matMul (h.meter trivial (h.q trivial r))).matMul ax
  have y : Reads c.y d.y := h.y trivial a
  have z : Reads c.z d.z := h.z trivial a
  have s : Reads (Crank.S (A:=K)) Crank.S := by unfold Crank.S; zread
  have t : Reads (Crank.T (A:=K)) Crank.T := by unfold Crank.T; zread
  have p := h.prime hx
  have pv : Reads c.pivot d.pivot := read_bil m s z
  have clear {w} {W : Hy (Pt ℝ)} (k : Reads w W) : Reads (c.clear w) (d.clear W) :=
    k.sub (((read_bil m k z).div pv p.pivot.low.ne_zero).smul s)
  have v : Reads c.v d.v := h.rig.spin.mul (h.v trivial a)
  have i : Reads c.i d.i := clear (show Reads c.aim d.aim by unfold Crank.aim; zread [v])
  have j : Reads c.j d.j := clear (show Reads (Crank.F (A:=K)) Crank.F by unfold Crank.F; zread)
  have ii := read_bil m i i
  have ij := read_bil m i j
  have tp : Reads c.top d.top := ij.add (((ij.pow 2).sub (ii.mul (read_bil m j j))).sqrt)
  have n : Reads c.N d.N := i.sub ((ii.div tp p.top.low.ne_zero).smul j)
  have l : Reads c.gain d.gain := h.charge.div (read_bil m n y).neg p.bottom.low.ne_zero
  have w := l.smul n
  have e : Reads c.χ d.χ := (read_bil m w t).neg
  have hz : f.C ≠ 0 := by
    unfold Mold.C
    refine mul_ne_zero ?_ h.rig.ok.p_pos.ne'
    cases f.r.copy <;> simp [Copy.sign]
  have al : Reads c.al d.al := (e.div h.charge hz).neg
  have o : Reads c.offset d.offset :=
    ((read_bil m z ((al.smul y).add t)).div (read_bil m z z) p.square.low.ne_zero).neg
  have b : Reads c.step d.step := by unfold Crank.step; zread [al,o]
  exact ⟨ax.mulVec w,l,e,ax.mulVec ((((b.apply 0).smul y).add ((b.apply 1).smul z)).add
    ((b.apply 2).smul t)),b⟩

omit h [TransferTheory] [FilterTheory] in
theorem rate : (ch 1.25 : K) / sh 1.25 = K.real leadRate := by
  rw [leadRate,Real.cosh_eq,Real.sinh_eq]
  simp only [map_div₀,map_add,map_sub,←K.exp_real,map_neg,map_ofNat]
  rw [show K.real 1.25 = 1.25 by norm_num [map_ofNat]]
  rfl

omit [TransferTheory] [FilterTheory] in
theorem k_ne : f.r.k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) h.rig.ok.frequency.1)

theorem focus {x} {Y : Hy (Vec ℝ)} (hx : RawBand f.r.p x) (r : Reads x Y) :
    Reads (f.focus x) (g.focus Y) := by
  obtain ⟨_,_,a,b,c,d⟩ := h.fine
  have i := h.run hx r
  have q := h.q trivial r
  have m := h.meter trivial q
  have g' := (h.meter.mono (Set.subset_univ _)).render_difZ (h.hol _) a b c d q i.lead
  have n {y} (k : y ∈ disc u x) : RawBand f.r.p y :=
    hx.move h.cost.low ((mem_disc.mp k).mono h.pos)
  have ml : ModelsOn f.lead g.lead (disc u x) :=
    fun _ k _ j => (h.run (n k) j).lead
  have mf : ModelsOn f.χ g.χ (disc u x) :=
    fun _ k _ j => (h.run (n k) j).χ
  have v := ml.render_difZ (h.lead_hol hx) a b c d r i.step
  have w := mf.render_difZ (h.χ_hol hx) a b c d r i.step
  have s : Reads (f.desired x) (g.desired Y) := by
    unfold Mold.desired
    rw [rate]
    exact i.gain.mul (Reads.real leadRate)
  have t := i.column
  simp only [Mold.focus,Mold.excess,h.zoom,@h.dial]
  have e := (((read_bil g' t t).add (read_bil m v t)).add (read_bil m t v)).div
    (Reads.ofNat 2) two_ne_zero
  exact ((e.sub (s.mul (read_bil m t t))).sub w).div (h.rig.k.pow 2) (pow_ne_zero _ h.k_ne)

omit [TransferTheory] [FilterTheory] in
theorem position : Models f.guide.q g.guide.q :=
  fun _ _ _ j => h.q trivial (h.atLabel trivial j)

theorem lead : Models f.guide.lead g.guide.lead :=
  fun _ _ _ j => (h.run (raw h.rig.ok.p_pos _) (h.atLabel trivial j)).lead

theorem j : Models f.guide.j g.guide.j := by
  intro l _ L k
  change Reads (f.restricted _) (g.restricted _)
  unfold Mold.restricted
  zread [h.charge,h.rig.spin,(h.run (raw h.rig.ok.p_pos _) (h.atLabel trivial k)).χ]
  exact h.rig.ok.s_pos.ne'

omit [TransferTheory] [FilterTheory] in
theorem tile : Models f.fringe.tile g.fringe.tile :=
  fun _ _ _ j => h.rig.k.mul ((j.apply 2).div h.rig.spin h.rig.ok.s_pos.ne')

omit [TransferTheory] [FilterTheory] in
theorem base : Models f.fringe.base g.fringe.base :=
  fun _ _ _ j => h.charge.mul (j.apply 0)

theorem tilt : Models f.fringe.tilt g.fringe.tilt :=
  fun _ _ _ j => (h.run (raw h.rig.ok.p_pos _) (h.atLabel trivial j)).χ.div h.rig.k h.k_ne

theorem lens : Models f.fringe.focus g.fringe.focus :=
  fun _ _ _ j => h.focus (raw h.rig.ok.p_pos _) (h.atLabel trivial j)

theorem bias : Models f.fringe.bias g.fringe.bias := by
  intro l _ L k
  have o : Reads (f.crank (f.atLabel l)).offset (g.crank (g.atLabel L)).offset :=
    (h.run (raw h.rig.ok.p_pos _) (h.atLabel trivial k)).step.apply 1
  dsimp only [Mold.fringe]
  zread [o,h.rig.k]
  exact h.k_ne

variable [ShootAPI]

theorem ride {b} (hb : b ∈ field f.r.p) {B : Hy (Param ℝ)} (r : Reads b B) :
    Reads (f.guide.ride (f.r.encode b)) (Raw.ride τ g.guide (g.r.encode B)) := by
  obtain ⟨_,a⟩ := h.printed.safe hb
  have m : f.guide.Models u g.guide (f.r.encode b) := {
    q := h.position.mono (Set.subset_univ _)
    lead := h.lead.mono (Set.subset_univ _)
    j := h.j.mono (Set.subset_univ _)
    g := fun _ _ => h.meter.mono (Set.subset_univ _)
  }
  exact a.ride_reads m h.fine (h.rig.encode trivial r)

theorem window {b} (hb : b ∈ field f.r.p) {B : Hy (Param ℝ)} (r : Reads b B) :
    Reads (f.guide.Z (f.r.encode b)) (Raw.Z τ g.guide (g.r.encode B)) :=
  (h.ride hb r).fst

theorem course : ModelsOn f.course (g.raw τ) (field f.r.p) := by
  intro b i B j
  rw [h.printed.portrait i]
  refine h.extract (h.window i j) ?_
  rw [h.printed.match_place i,(h.printed.stamp i).at_place]
  exact (h.printed.stamp i).rad.ne'

theorem link : f.course.Link f.r.p (g.raw τ) :=
  h.course.mono (band_field h.rig.ok.p_pos)

end Developing

structure WickRead (w : Wick K) (r : Hy (Wick ℝ)) : Prop where
  tau : Reads w.tau r.tau
  net : w.net.Link r.net

private theorem mask_read : Reads (maskQ : Mat2 K) maskQ ∧ Reads (maskP : Mat2 K) maskP := by
  have d : Reads (splice : Mat2 K)⁻¹ splice⁻¹ := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',det_splice,Matrix.adjugate_fin_two,inv_one,
      one_smul]
    change Reads !![(1:K),-0;-1,1] (fun [_] => !![1,-0;-1,1])
    zread
  unfold maskQ maskP Chirp.q Chirp.p mix
  constructor
  · zread [d]
  · zread [d]
    exact two_ne_zero

theorem Developing.render [TransferTheory] [FilterTheory] [ShootAPI]
    {f : Mold K} {g : Hy (Mold ℝ)} {w} {r : Hy (Wick ℝ)} {u}
    (a : WickRead w r) (h : Developing f g r.tau u) :
    (f.half w).Render (g.halfRaw r) where
  bare := {
    hit := .of_forall rfl
    tau := a.tau
    port := h.rig.p.pow 8
    window := a.tau
    origin := Reads.zero
    metric := h.meter
    guide_q := h.position
    guide_lead := h.lead
    guide_j := h.j
    tile := h.tile
    base := h.base
    tilt := h.tilt
    focus := h.lens
    bias := h.bias
    pos := fun _ _ _ j =>
      h.window (Mold.panel_field h.rig.ok.p_pos _) (h.panel trivial j)
    q := fun _ _ _ _ => mask_read.1
    p := fun _ _ _ _ => mask_read.2
    knit := a.net.knit
    fine := a.net.fine
  }
  tag := h.rig.tag
  ink := h.rig.stencil (.ofNat _) (decimal_read ..)
  light := h.rig.stencil (.ofNat _) (decimal_read ..)
  flag := h.rig.stencil (.ofNat _) (decimal_read ..)
  canvas := h.rig.stencil (.ofNat _) (decimal_read ..)
  hinge := h.rig.hinge
  plus := h.rig.plus
  minus := h.rig.minus
  shine := fun _ _ _ j => h.rig.bar (.ofNat _) trivial (j.apply 1)

/-! ## Through the palette -/

def Mold.answer (f : Mold K) (b : Param K) :=
  (f.course b, f.factor (f.label b) • (f.arrive b).2)

def Mold.panelPlace (f : Mold K) (a : Coord K) :=
  f.guide.Z (f.r.encode (f.panel a))

theorem LitAt.response {f : Mold K} {b} (h : LitAt f b) :
    (f.guide.ride (f.r.encode b)).2 = (f.answer b).2 := by
  rw [h.stamp.ride h.lit]; rfl

theorem rig_model {r : Rig K} (ok : r.OK) : ∃ s : Hy (Rig ℝ), RigRead r s := by
  let s : Hy (Rig ℝ) := ⟨rep r.p,rep r.s,r.copy,r.south,rep r.w,rep r.ν,rep r.ℓ,rep r.k⟩
  exact ⟨s, ok,.rep _,.rep _,rfl,rfl,.rep _,.rep _,.rep _,.rep _⟩

namespace Lamp
variable [ArcTheory] [ElemTheory] [Drizzle.Theory]
variable {p : Palette} {σ w u : ℝ} (l : Lamp p σ w)

omit [ArcTheory] [ElemTheory] [Drizzle.Theory] in
private theorem sheet {Y : Type} [Arcs Y] {v x} (f : K → Vec K → Y)
    (h : Hol (fun y => f y.1 y.2) (disc w (v,x))) (k : w ≤ u) :
    Hol (f v) (disc u x) :=
  h.comp ((Hol.const v).pair .id) (fun _ m => high_prod_iff.mpr ⟨by simp,(mem_disc.mp m).mono k⟩)

include l

theorem develop (pay : w + σ ≤ u) {v} {g : Hy (Mold ℝ)} {τ : Hy ℝ}
    (h : Negative (p.mix v) g τ u) :
    Developing (p.mix v) g τ u where
  toNegative := h
  pos := l.price.trans (l.le pay)
  cost := l.grain
  start_hol x := (l.start (Sweep.id x u (l.price.trans (l.le pay)))).hol
  hol x := l.hol pay _ x
  lead_hol m :=
    sheet (fun v => (p.mix v).lead) (l.coats m l.price (l.air _)).lead (l.le pay)
  χ_hol m := sheet (fun v => (p.mix v).χ) (l.coats m l.price (l.air _)).χ (l.le pay)
  prime := l.prime _
  printed := l.printed pay _

variable (nom : Lifts p.nom)
include nom

private theorem film :
    ∃ (g : Hy (ℝ → Mold ℝ)) (τ : Hy ℝ), ∀ ⦃v : K⦄ ⦃V : Hy ℝ⦄,
      Reads v V → Developing (p.mix v) (g V) τ (w + σ) := by
  obtain ⟨G,m⟩ := nom
  obtain ⟨r,h⟩ := rig_model l.toOK
  let t := max 1 (w+σ)
  let τ : Hy ℝ := rep (mon t)
  refine ⟨fun V => ⟨r,fun x => G (V,x),.raw τ⟩, τ, fun _ _ i => l.develop le_rfl ?_⟩
  exact {
    rig := h
    zoom := rfl
    meter := fun _ _ _ k => m trivial (i.pair k)
    dial := rfl
    fine := ⟨t,_,.rep _,.mon _,one_pos.trans_le (le_max_left ..),le_max_right ..⟩
  }

variable [TransferTheory] [FilterTheory] [ShootAPI]

theorem answers :
    LiftsOn (fun z : K × Param K => (p.mix z.1).answer z.2) {y | y.2 ∈ field p.r.p} := by
  obtain ⟨g,τ,k⟩ := l.film nom
  refine ⟨fun z => ((g z.1).raw τ z.2, (Raw.ride τ (g z.1).guide ((g z.1).r.encode z.2)).2),
    fun z hz _ i => ?_⟩
  have r := ((k i.fst).ride hz i.snd).snd
  rw [(l.burn _ hz).response] at r
  exact ((k i.fst).course hz i.snd).pair r

theorem panels :
    Lifts (fun z : K × Coord K => (p.mix z.1).panelPlace z.2) := by
  obtain ⟨g,τ,k⟩ := l.film nom
  refine ⟨fun z => Raw.Z τ (g z.1).guide ((g z.1).r.encode ((g z.1).panel z.2)),
    fun _ _ _ i => ?_⟩
  exact (k i.fst).window (Mold.panel_field l.p_pos _) ((k i.fst).panel trivial i.snd)

end Lamp

/-! ## Collecting ordinary widths -/

def Palette.half (p : Palette) (wick : Wick K) (v : K) : Half K :=
  (p.mix v).half wick

namespace Lamp

private theorem lifts_joint {A B X Y : Type} [Reps A X] [Reps B Y] (f : K → A → B)
    (g : Hy (ℝ → X → Y))
    (h : ∀ ⦃v : K⦄ ⦃V : Hy ℝ⦄, Reads v V → Models (f v) (g V)) :
    Lifts (fun z : K × A => f z.1 z.2) :=
  ⟨fun z => g z.1 z.2, fun _ _ _ i => h i.fst trivial i.snd⟩

private theorem thin {A B X Y : Type} [Sub A] [Prices A] [Arcs A] [Arcs B]
    [Reps A X] [Reps B Y] {f : A → B} {g : Hy (X → Y)} {u}
    (m : Models f g) (k : ∀ x, Hol (fun z : K × A => f z.2) (disc u x)) :
    UniformZ u (fun z : K × A => f z.2) :=
  ⟨lifts_joint (fun _ => f) (fun _ => g) (fun _ _ _ => m),k⟩

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [ShootAPI] [Drizzle.Theory]
variable {p : Palette} {σ w : ℝ} (l : Lamp p σ w)
  (nom : Lifts p.nom) {g : Stave.Gear} (pay : w + σ ≤ bid g)
  (pos : ∀ x, Hol (fun y : K × Coord K => (p.mix y.1).panelPlace y.2) (disc (ask g) x))
include l nom pay pos

theorem platform (r) : Half.Platform g (fun v => (p.half r v).bare) := by
  obtain ⟨f,_,k⟩ := l.film nom
  have a := l.le pay
  have b := l.price.trans a
  have m (x : K × Launch K) :=
    let i := Sweep.id x (bid g) b
    l.wire (i.fst.mono a l.price) (i.snd.mono a l.price)
      ((i.snd.app 2).scaleLoss l.spin.low pay l.price) (l.air _)
  exact {
    tau := fun _ _ => Eq.refl r.tau
    guide_q := lifts_joint (fun v => (p.mix v).guide.q)
      (fun v => (f v).guide.q) (fun _ _ i => (k i).position)
    guide_lead := lifts_joint (fun v => (p.mix v).guide.lead)
      (fun v => (f v).guide.lead) (fun _ _ i => (k i).lead)
    guide_j := lifts_joint (fun v => (p.mix v).guide.j)
      (fun v => (f v).guide.j) (fun _ _ i => (k i).j)
    tile := ⟨lifts_joint (fun v => (p.mix v).fringe.tile)
      (fun v => (f v).fringe.tile) (fun _ _ i => (k i).tile),
      fun x => (m x).tile.hol⟩
    base := ⟨lifts_joint (fun v => (p.mix v).fringe.base)
      (fun v => (f v).fringe.base) (fun _ _ i => (k i).base),
      fun x => (m x).base.hol⟩
    tilt := ⟨lifts_joint (fun v => (p.mix v).fringe.tilt)
      (fun v => (f v).fringe.tilt) (fun _ _ i => (k i).tilt),
      fun x => (m x).tilt⟩
    focus := ⟨lifts_joint (fun v => (p.mix v).fringe.focus)
      (fun v => (f v).fringe.focus) (fun _ _ i => (k i).lens),
      fun x => (m x).focus⟩
    bias := ⟨lifts_joint (fun v => (p.mix v).fringe.bias)
      (fun v => (f v).fringe.bias) (fun _ _ i => (k i).bias),
      fun x => (m x).bias⟩
    pos := ⟨l.panels nom,pos⟩
    q := ⟨.const maskQ,fun _ => .const maskQ⟩
    p := ⟨.const maskP,fun _ => .const maskP⟩
    knit := r.net.uniform_knit
    fine := r.net.uniform_fine
  }

theorem broad (ask_pos : 0 ≤ ask g) (wide : Low (ask g) p.r.w) (ν : Low (ask g) p.r.ν)
    {r : Wick K} (paid : r.net.Paid g.stitch (ask g))
    (groom : ∀ v, (p.half r v).Groom g) :
    Half.Broad g (p.half r) := by
  obtain ⟨s,m⟩ := rig_model l.toOK
  have paint (x : K × Coord K) := Tint.ordinary (Sweep.id x (ask g) ask_pos).snd wide ν
  exact {
    groom := groom
    platform := l.platform nom pay pos r
    atSeat := fun {_ a} _ =>
      let i := l.wide l.price l.air pay _ a.1
      ⟨i.1,i.2⟩
    thread := fun _ => ⟨paid.knit_dif _,paid.fine_dif _⟩
    tag := fun i => thin (m.tag i) (fun x => ((paint x).tag l.toTaut i).hol)
    ink := thin (show Models p.r.ink s.ink from m.stencil (.ofNat _) (decimal_read ..))
      (fun x => ((paint x).ink l.toTaut).hol)
    light := thin (show Models p.r.light s.light from m.stencil (.ofNat _) (decimal_read ..))
      (fun x => ((paint x).light l.toTaut).hol)
    flag := thin (show Models p.r.flag s.flag from m.stencil (.ofNat _) (decimal_read ..))
      (fun x => ((paint x).flag l.toTaut).hol)
    mark _ := thin (show Models p.r.mark s.mark from m.stencil (.ofNat _) (decimal_read ..))
      (fun x => ((paint x).mark l.toTaut).hol)
    haze _ := thin (show Models p.r.haze s.haze from m.stencil (.ofNat _) (decimal_read ..))
      (fun x => ((paint x).haze l.toTaut).hol)
    canvas := thin (show Models p.r.canvas s.canvas from m.stencil (.ofNat _) (decimal_read ..))
      (fun x => ((paint x).canvas l.toTaut).hol)
    hinge := thin m.hinge (fun x => (paint x).hinge.hol)
    plus := thin m.plus (fun x => (paint x).plus.hol)
    minus := thin m.minus (fun x => (paint x).minus.hol)
    shine := thin (show Models p.r.shine s.shine from
      fun _ _ _ i => m.bar (.ofNat _) trivial (i.apply 1)) (fun x =>
        (Tint.ordinary ((Sweep.id x (ask g) ask_pos).snd.pair (.const 0)) wide ν).shine.hol)
  }

end Lamp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher
