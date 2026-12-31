module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Garden.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolSide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Green: returns and crossings

We finish the construction. We check motion on launch data; then
duplicates (same spacetime position). The same deck bookkeeping
serves again when rolling through another stave on a nearby metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Garden

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KSolve KArith RealArith
open Ultra ZoomCalc Set
open DSL Stave Geod Green
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast Matrix
open ZoomCalc.Cart (size)

variable [Request] [Design] [Block] [Zoom]
open Turnover (jump motion)

/-! ## Motion on return -/

section
omit [Request] [Design] [Block]

theorem loop_zero : Forge.loop 0 := by
  unfold Forge.loop
  rw [zero_div]
  exact IntK.zero

theorem loop_rot {z : K} (hz : Forge.loop z) : AxK.rotM z = 1 := by
  obtain ⟨n, h⟩ := hz
  have hr := h.mul reads_period
  rw [div_mul_cancel₀ _ period_pos.ne'] at hr
  have hc : K.cos z = 1 := hr.cos.eq .one (Ev.of_forall (Real.cos_int_mul_two_pi _))
  have rs (j : ℤ) : Real.sin (j * (2*Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 j
  have hs : K.sin z = 0 := hr.sin.eq .zero (Ev.of_forall (rs _))
  rw [AxK.rotM, hc, hs, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem motion_c (e : Bool) (z : K) : (motion e e 0 z).c = 0 := by
  change sided e ((0:K) • _) = 0
  rw [zero_smul]
  cases e
  · rfl
  · change vec4 (-0) 0 (-0) (-0) = (0 : K4)
    rw [neg_zero]
    ext i
    fin_cases i <;> rfl

theorem guide_launch (d : Guide K) (l : Launch K) : d.Z (l,0) = d.q l := by
  change (Geod.sail _ _ 0).1 = _
  rw [Geod.sail_zero]
  rfl

theorem jump_zero : (jump (0:K) 0) = 0 := by
  ext i
  fin_cases i <;> rfl

theorem jump_tail (l : Launch K) (t z : K) : (l + jump t z) 2 = l 2 :=
  add_zero _

end

section
omit [Request] [Design] [Block]
variable [AxK.Theory]

theorem motion_A {z : K} (e : Bool) (hz : Forge.loop z) : (motion e e 0 z).A = 1 := by
  change _ * AxK.rotM z * _ = _
  rw [loop_rot hz, mul_one, Turnover.turn_mul]

theorem loop_pos {z : K} (e : Bool) (hz : Forge.loop z) (x : K4) :
    (motion e e 0 z).pos x = x := by
  rw [Motion.pos, motion_A e hz, Matrix.one_mulVec, motion_c, add_zero]

theorem loop_echo {g g' : Background K} {z : K} (e : Bool) (hz : Forge.loop z)
    {x : K4} (hg : g =ᶠ[nhdsZ x] g') : Turnover.Echo (motion e e 0 z) g g' x := by
  filter_upwards [hg] with y hy
  rw [hy, loop_pos e hz, motion_A e hz, Matrix.transpose_one, one_mul, mul_one]

end

omit [Request] [Design] [Block] in
theorem on_disc {x : Launch K} {P : Launch K → Prop} (h : ∀ᶠ y in nhdsZ x, P y) :
    ∃ p, ∀ y ∈ disc p x, P y := by
  obtain ⟨p, hp⟩ := eventually_nhdsZ_iff.mp h
  exact ⟨p, fun y hy => hp y (High.price hy)⟩

namespace Bed

variable {o : Ground} {b : Bed o}

/-! ## Echo: data with either beam of this copy, and change of season -/

abbrev spool (b : Bed o) (e : Bool) (g : Background K) :=
  o.f.spool o.i e g b.brush.band

abbrev pennant (o : Ground) (e : Bool) := o.f.pennant o.i e

namespace Glued

variable {l : Launch K} (hl : b.Glued (l 2))
include hl

theorem moved (t z : K) : b.Glued ((l + Turnover.jump t z) 2) := by
  rw [jump_tail]
  exact hl

theorem narrow : b.brush.band.narrow l = l := b.narrow hl.cut

theorem point (e : Bool) (g : Background K) :
    (b.brush.half e g).guide.q l = (pennant o e).q l :=
  congrArg (pennant o e).q hl.narrow

theorem lead (e : Bool) (g : Background K) :
    (b.brush.half e g).guide.lead l = (pennant o e).lead l :=
  congrArg (pennant o e).lead hl.narrow

theorem safe : |l 2| ≤ o.f.breadth := hl.cut ▸ b.cut_ok _

theorem nearby : ∀ᶠ k in nhdsZ l,
    b.Glued (k 2) ∧ b.brush.β (k 2) = b.brush.β (l 2) := by
  filter_upwards [disc_mem_nhdsZ (o.fee 626.5)] with k hk
  exact ⟨hl.through (High.apply hk 2), hl.fixed (High.apply hk 2)⟩

theorem shift [GenericTheory] [AxK.Theory] (e e' : Bool) (g g' : Background K) (t z : K) :
    (b.brush.half e' g').guide.q (l + jump t z) =
      (motion e e' t z).pos ((b.brush.half e g).guide.q l) ∧
    (b.brush.half e' g').guide.lead (l + jump t z) =
      (motion e e' t z).A *ᵥ (b.brush.half e g).guide.lead l := by
  rw [hl.point, hl.lead, (hl.moved t z).point, (hl.moved t z).lead]
  exact o.strung.shift o.i _ _ _ _ hl.safe

end Glued

variable {e e' : Bool} {g g' : Background K} {l : Launch K} {v t z : K}

theorem knit_delta (l d : Launch K) : b.brush.knit (l+d) - b.brush.knit l = b.brush.knit d := by
  rw [b.knit_add, add_sub_cancel_left]

theorem same_j :
    (b.brush.half e' g').guide.j (l + jump t z) = (b.brush.half e g).guide.j l :=
  congrArg (fun y => (b.brush.band.χ (b.brush.cut y) * b.brush.α) •
    ![1,o.pnd.cost (b.brush.cut y),0]) (jump_tail ..)

theorem probe {k : Launch K} (hf :
    (b.brush.half e' g').fringe.focus (k + jump t z) = (b.brush.half e g).fringe.focus k)
    (hβ : b.brush.β (k 2) = b.brush.β (l 2)) :
    let f := (b.brush.half e g).fringe
    let f' := (b.brush.half e' g').fringe
    f.probe (f.tile l) (f.base l) k =
    f'.probe (f'.tile (l+jump t z)) (f'.base (l+jump t z)) (k+jump t z) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext hf.symm rfl)))
  · change b.brush.band.tile k - b.brush.band.tile l =
      b.brush.band.tile (k + _) - b.brush.band.tile (l + _)
    rw [b.tile_jump, b.tile_jump, hβ, add_sub_add_right_eq_sub]
  · change b.brush.band.base k - b.brush.band.base l =
      b.brush.band.base (k + _) - b.brush.band.base (l + _)
    rw [b.base_jump, b.base_jump, sub_sub_sub_cancel_right]
  · exact congrArg b.brush.band.χ (jump_tail ..).symm

section

variable [ArcTheory] [IntegrationTheory] [ElemTheory] [SpoolTheory]
variable (hl : b.Glued (l 2)) (hg : o.f.Season o.C o.E g')
include hl hg

theorem echo_spool (hm : Turnover.Echo (motion e e' t z) (b.G v) g' ((b.side e v).guide.q l)) :
    ∀ᶠ k in nhdsZ l,
      (b.spool e' g').dependent (k+jump t z) = (b.spool e (b.G v)).dependent k :=
  (o.strung.usable o.i e).localize (b.season v) hg b.clean hl.active (by
    rwa [← hl.point e (b.G v)])

variable [AxK.Theory]

theorem twin (h : b.G v =ᶠ[nhdsZ ((b.side e v).guide.Z (l,0))] g') :
    (b.side e v).Twin (b.brush.half e g') l := by
  rw [guide_launch] at h
  have heq := of_eventually_nhdsZ (echo_spool hl hg (loop_echo e loop_zero h))
  rw [jump_zero, add_zero] at heq
  obtain ⟨h1, h2, h3⟩ := Prod.mk.inj heq.symm |>.imp_right Prod.mk.inj
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,h1,rfl,h2,h3,rfl,rfl⟩

theorem replay [GenericTheory]
    (hm : Turnover.Echo (motion e e' t z) (b.G v) g' ((b.side e v).guide.q l)) :
    Replay (motion e e' t z) (b.side e v) (b.brush.half e' g') l (jump t z) := by
  have he := echo_spool hl hg hm
  have h := hl.nearby.mono (fun k hk => hk.1.shift e e' (b.G v) g' t z)
  have hdep := of_eventually_nhdsZ he
  obtain ⟨hq,hp⟩ := Prod.mk.inj (Prod.mk.inj hdep).2
  refine {
    pos := h.mono fun _ hk => hk.1
    lead := h.mono fun _ hk => hk.2
    j := Filter.Eventually.of_forall fun _ => same_j
    q := hq
    p := hp
    fringe := on_disc ?_
    knit := Filter.Eventually.of_forall fun d => ?_
    fine := Filter.Eventually.of_forall fun _ => rfl
  }
  · filter_upwards [he, hl.nearby] with k hk hb
    exact probe (Prod.mk.inj hk).1 hb.2
  · exact (knit_delta _ _).trans (knit_delta _ _).symm

end

section

variable {a a' : Coord K}

theorem wash_eq (hx : a.1 2 = a'.1 2) (ht : a.2 = a'.2) (k : K) :
    b.brush.wash k a = b.brush.wash k a' := by
  unfold Brush.wash
  rw [hx, ht]

theorem shine_eq (hx : a.1 2 = a'.1 2) : b.brush.shine a.1 = b.brush.shine a'.1 := by
  unfold Brush.shine
  rw [hx]

theorem dye (hx : a.1 2 = a'.1 2) (ht : a.2 = a'.2) :
    Dye (b.brush.half e g) (b.brush.half e' g') a a' where
  ink := wash_eq hx ht 0
  light := wash_eq hx ht 4
  shine := shine_eq hx
  canvas := wash_eq hx ht 5
  flag := wash_eq hx ht 2
  haze _ := wash_eq hx ht 2
  mark _ := wash_eq hx ht 3
  plus := congrArg b.brush.plus ht
  minus := congrArg b.brush.minus ht
  hinge := congrArg b.brush.hinge ht

theorem repeat_mask (hx : a.1 2 = a'.1 2) (ht : a.2 = a'.2) :
    (b.side e v).Echo a a' where
  snd := ht
  light s := wash_eq (a := (a.1,s)) (a' := (a'.1,s)) hx rfl 4
  flag := wash_eq hx ht 2
  haze _ := wash_eq hx ht 2
  mark _ := wash_eq hx ht 3
  ink s := wash_eq (a := (a.1,s)) (a' := (a'.1,s)) hx rfl 0
  shine := shine_eq hx
  canvas := wash_eq hx ht 5
  hinge := congrArg b.brush.hinge ht
  plus _ := rfl
  minus _ := rfl

end

theorem echo [GenericTheory] [AxK.Theory] [ArcTheory] [IntegrationTheory] [ElemTheory] [SpoolTheory]
    (hg : o.f.Season o.C o.E g') : Green.Echo b.p (b.G v) g' b.brush.paint where
  dye _ _ _ _ := dye
  shift {e _ _ _ _ _} ha hm :=
    have hl := (b.visible_lit (e := e) (v := v) ha).glue
    ⟨replay hl hg hm, b.return_period _ _ _ _ hl⟩
  twin {e _ _} ha := twin (b.visible_lit (e := e) (v := v) ha).glue hg

/-! ## Deck -/

omit [Request] [Design] [Block] in
theorem int_back {x y : K} (h : IntK (y - x)) : IntK (x - y) := neg_sub y x ▸ h.neg

theorem dub [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] [SpoolTheory] [AxK.Theory]
    (hl : b.Glued (l 2)) (hz : Forge.loop z) :
    (b.side e v).bare.Dub b.r l (l + jump 0 z) := by
  have rep := replay hl (b.season v) (v := v) (loop_echo e hz (Filter.EventuallyEq.refl ..))
  have ret := b.return_period e e (b.G v) (b.G v) hl loop_zero hz
  refine {
    launch := ?_
    fringe := ?_
    q := rep.q.symm
    p := rep.p.symm
    theta := int_back ret.theta
    knit i := int_back (ret.knit i)
    mask := ?_
    knit_shift _ := (knit_delta _ _).trans (knit_delta _ _).symm
    fine_shift _ := rfl
  }
  · rw [add_sub_cancel_left]
    apply on_disc
    filter_upwards [rep.pos, rep.lead, rep.j] with k hq hl hj
    rw [loop_pos _ hz] at hq
    rw [motion_A _ hz, Matrix.one_mulVec] at hl
    exact ⟨hq,hl,hj⟩
  · rw [add_sub_cancel_left]
    exact rep.fringe
  · rw [b.order.bids.ratio_eq]
    exact int_back ret.mask

end Bed

section
omit [Request] [Design] [Block]

theorem rot_fst (a : Coord K) (z : K) : (a + Forge.rot z).1 = a.1 + jump 0 z := rfl

theorem rot_lon (a : Coord K) (z : K) : (a + Forge.rot z).1 1 = a.1 1 + z := rfl

theorem rot_tail (a : Coord K) (z : K) : (a + Forge.rot z).1 2 = a.1 2 := add_zero _

theorem rot_time (a : Coord K) (z : K) : (a + Forge.rot z).2 = a.2 := add_zero _

theorem rot_zero (a : Coord K) : a + Forge.rot 0 = a :=
  Prod.ext (by rw [rot_fst, jump_zero, add_zero]) (rot_time ..)

end

namespace Bed

variable {o : Ground} {b : Bed o} {a a' : Coord K} {e e' : Bool} {v : K}

theorem align_rot (b : Bed o) (a : Coord K) (z : K) :
    b.brush.align (a + Forge.rot z) = b.brush.align a + Forge.rot z := by
  refine Prod.ext rfl ?_
  rw [rot_time]
  change b.brush.t _ _ = b.brush.t _ _
  rw [rot_tail, rot_time]

theorem Chart.rotate (h : b.Chart a) (z : K) : b.Chart (a + Forge.rot z) where
  glue := by rw [rot_tail]; exact h.glue
  time := by rw [b.align_rot, rot_time]; exact h.time

theorem visible_rotate (ha : (b.side e v).Visible a) (z : K) :
    (b.side e v).Visible (a + Forge.rot z) := by
  right
  change 0 < b.brush.wash 2 _
  rw [wash_eq (rot_tail a z) (rot_time a z)]
  exact b.visible_flag ha

variable [ArcTheory] [IntegrationTheory]

theorem align_inj (b : Bed o) : Function.Injective b.brush.align := by
  rintro ⟨l,t⟩ ⟨k,s⟩ h
  have h1 : l = k := congrArg Prod.fst h
  subst k
  have h2 : b.brush.t (l 2) t = b.brush.t (l 2) s := congrArg Prod.snd h
  rw [(b.t_strict _).injective h2]

variable [GenericTheory] [CanvasTheory]

theorem same_side {b' : Bed o} {v' : K} (h : b.Chart a) (h' : b'.Chart a')
    (hp : (b.side e v).win.pos a = (b'.side e' v').win.pos a') : e = e' :=
  (o.strung.tickets.compare (b.season v) (b'.season v')
    (h.reads e v) (hp.symm ▸ h'.reads e' v')).1

theorem wind (h : b.Chart a) (h' : b.Chart a')
    (hp : (b.side e v).win.pos a = (b.side e v).win.pos a') :
    ∃ z, Forge.loop z ∧ a' = a + Forge.rot z := by
  obtain ⟨z, hz, hz'⟩ :=
    (b.plain e v).unique (hp ▸ h.reads e v) (h'.reads e v)
  exact ⟨z, hz, b.align_inj (hz'.trans (b.align_rot ..).symm)⟩

theorem cover (h : (b.side e v).Visible a) :
    ∃ d j, (b.side e v).win.pos a = (b.side e v).win.pos d ∧
      9/10 ≤ (b.side e v).win.tag j d := by
  obtain ⟨z, hz, bound⟩ := (b.plain e v).reduce (x := a.1 1) (y := 0)
  rw [sub_zero, ← rot_lon] at bound
  obtain ⟨j,hj⟩ := b.tag_exists (visible_rotate h z) bound
  have ha := (b.visible_lit h).chart
  have hd := (b.plain e v).shift (ha.reads e v) hz
  rw [← b.align_rot] at hd
  exact ⟨_, j, hd.2.symm.trans ((ha.rotate z).reads e v).2, le_trans (by karith) hj.ge⟩

theorem unique {j : Branch} (h : 1/10 < (b.side e v).win.tag j a)
    (h' : 1/10 < (b.side e v).win.tag j a')
    (hp : (b.side e v).win.pos a = (b.side e v).win.pos a') :
    a = a' := by
  have hlon : |a'.1 1 - a.1 1| ≤ 4 := by ksolve [(b.tag_cut h).2, (b.tag_cut h').2]
  have ha := (b.check_lit (Or.inr ⟨j,h⟩)).chart
  have ha' := (b.check_lit (Or.inr ⟨j,h'⟩)).chart
  obtain ⟨z,hz,rfl⟩ := wind ha ha' hp
  rw [rot_lon, add_sub_cancel_left] at hlon
  have h0 : z = 0 := (b.plain e v).wind (by rwa [sub_zero]) (by rwa [sub_zero])
  rw [h0, rot_zero]

end Bed

section
omit [Request] [Design] [Block]

theorem coord_bound [GenericTheory] {a : Coord K} {c : K}
    (h₀ : |a.1 0| ≤ c) (h₁ : |a.1 1| ≤ c) (h₂ : |a.1 2| ≤ c) (h₃ : |a.2| ≤ c) :
    size a ≤ c := by
  refine Cart.size_le_iff.mpr ⟨(abs_nonneg _).trans h₀, ?_⟩
  rintro (⟨i,_⟩|_)
  · fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · exact h₃

theorem sign_int {x y : K} (h : IntK (x-y)) (e : Bool) :
    IntK (Wing.sign e * x - Wing.sign e * y) := by
  rw [← mul_sub]
  cases e
  · rwa [Wing.sign, one_mul]
  · rw [Wing.sign, neg_one_mul]
    exact h.neg

theorem sided_abs (e : Bool) (x : K4) : |sided e x 0| = |x 0| := by
  cases e
  · rfl
  · exact abs_neg (x 0)

end

namespace Bed

variable {o : Ground} (b : Bed o) {a : Coord K} {e : Bool} {v : K}

theorem tau_inv : 11 ≤ b.p.tau⁻¹ := by
  have h := b.order.bids.tau
  have ht := (le_abs_self _).trans (o.tiny (h.2.1.high b.top_pitch)).le
  rw [← one_div, le_div_iff₀ h.1]
  ksolve (dial := o.small) [ht]

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [CanvasTheory]

theorem growth (h : (b.side e v).win.Tagged a) :
    size a ≤ (1 + |(b.side e v).win.pos a 0| + (b.side e v).tau⁻¹)^2 := by
  let x := (b.side e v).win.pos a
  have hl := b.check_lit (Or.inr h)
  have read := hl.chart.reads e v
  have ht := (b.plain e v).time read.1
  rw [read.2] at ht
  change |sided e x 0 - a.1 0| ≤ 11 at ht
  have wt : |a.1 0| ≤ |x 0| + 11 :=
    by rw [← sided_abs e]; ksolve [ht]
  have big : |x 0| + 11 ≤ (1 + |x 0| + b.p.tau⁻¹)^2 :=
    le_trans (by karith [b.tau_inv])
      (le_self_pow₀ (by karith [b.tau_inv, abs_nonneg (x 0)]) (by decide))
  have west : |a.1 2| ≤ 11 :=
    hl.small.trans (by unfold Forge.w; ksolve (dial := o.small) [])
  have window := abs_le.mpr (b.timed_span (o.card_run hl.chart.time))
  exact (coord_bound wt
    ((b.tagged_lon h).trans (by karith [abs_nonneg (x 0)]))
    (west.trans (by karith [abs_nonneg (x 0)]))
    (window.trans (by karith [abs_nonneg (x 0)]))).trans big

theorem duo (v : K) : Half.Duo b.r (fun e => b.side e v) where
  disjoint h := (b.tiled h).elim
  agree := by
    intro e e' a a' hp h h'
    have ha := (b.visible_lit (Or.inr h)).chart
    have ha' := (b.check_lit (h'.imp_left Or.inr)).chart
    have he := same_side ha ha' hp
    subst e'
    obtain ⟨z, hz, rfl⟩ := wind ha ha' hp
    exact sign_int (int_back (ha.glue.period loop_zero hz)) _

variable [ElemTheory] [SpoolTheory] [AxK.Theory]

theorem groom (e : Bool) (v : K) : (b.side e v).Groom b.r where
  fit := b.base_fit e v
  seat h := (b.ink_lit h).seat e v
  grid _ := b.grid e v _
  aperture := b.aperture e v
  between l := b.between _ l
  light := b.wash_unit _
  flag := b.wash_unit _
  haze _ := b.wash_unit _
  mark _ := b.wash_unit _
  tag := b.tag_unit
  haze_light _ _ h := b.wash_in (by karith) h.ne'
  haze_mark h := b.wash_in (by karith) h.ne'
  flag_mark h := b.wash_in (by karith) h.ne'
  mark_light _ _ _ h := b.wash_in (by karith) h.ne'
  plain h := (b.tiled h).elim
  check h := b.check h
  echo h h' hp := by
    obtain ⟨z, _, rfl⟩ := wind (b.check_lit h).chart (b.check_lit h').chart hp
    exact repeat_mask (rot_tail _ z).symm (rot_time _ z).symm
  dub h h' hp := by
    have ha := b.light_lit h
    obtain ⟨z, hz, rfl⟩ := wind ha.chart (b.light_lit h').chart hp
    exact dub ha.glue hz
  cover h := cover h
  unique _ _ _ h h' hp := unique h h' hp
  growth h := b.growth h

theorem broad (e : Bool) : Half.Broad b.r (b.side e) where
  groom := b.groom e
  platform := b.platform_ok e
  atSeat h := (b.ink_lit h).atSeat e _
  thread _ := b.thread e _ _
  tag := b.tag_uniform
  ink := b.wash_uniform 0
  light := b.wash_uniform 4
  flag := b.wash_uniform 2
  mark _ := b.wash_uniform 3
  haze _ := b.wash_uniform 2
  canvas := b.wash_uniform 5
  hinge := b.hinge_uniform
  plus := b.plus_uniform
  minus := b.minus_uniform
  shine := b.shine_uniform

theorem fitted : Fitted b.r b.G b.brush.paint where
  broad := b.broad
  duo := b.duo
  sharp := b.sharp
  metric _ _ := rfl
  theta _ _ := rfl
  roll e := b.roll_uniform e (b.platform_ok e)

end Bed

/-! ## Crossings

For staves of this copy on nearby metrics, use the canvas coordinates
of each. Every point of the second chart in play has coordinates on
the first canvas close to its second coordinates. Note the accuracy
is set by the **first** pitch; the second deep, aperture widths and
pitch don't have to enter. The canvas velocity comparison also pays
for changes of coordinates only in the first geometry.

At a crossing of the illuminated charts this immediately gives
representatives of the first coordinates, adjusted by a deck
transformation with respect to any that were given. The transverse
coordinate therefore hardly changes, and the phase can be rolled
directly. Moreover a mark of the first chart there strung at height
near 1 stays so through the light of the second: the time aperture
alone takes care of ingress/outflow, and for the rest we use global
transverse continuity.
-/

section
omit [Request] [Design] [Block]

variable {X : Type} [Prices X] [AddCommGroup X] {p : ℝ} {x y z : X}

omit [Zoom] in
theorem high_sym [PriceGroup X] (h : High p (x-y)) : High p (y-x) := neg_sub x y ▸ h.neg

omit [Zoom] in
theorem high_trans [PriceGroup X] (h : High p (x-y)) (h' : High p (y-z)) :
    High p (x-z) := by simpa only [sub_add_sub_cancel] using h.add h'

theorem high_size [Arcs X] [Module K X] [Cart X] [GenericTheory]
    {a : K} (h : size x ≤ a) (ha : High p a) : High p x :=
  Cart.high_size.mp (ha.of_abs_le (by
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact h.trans (le_abs_self _)))

def normalized (v : K4) := (v 0)⁻¹ • v

theorem normalized_smul (v : K4) {k : K} (hk : k ≠ 0) :
    normalized (k • v) = normalized v := by
  rw [normalized, Pi.smul_apply, smul_eq_mul, mul_inv_rev,
    mul_smul, inv_smul_smul₀ hk]
  rfl

theorem normalized_high {v w : K4} (hv : Low 0 (v 0)) (hw : Low 0 (w 0))
    (pw : Price 0 w) (h : High p (v-w)) : High p (normalized v - normalized w) := by
  have pn : Price 0 (normalized w) :=
    (hw.inv.smul pw).mono (by rarith)
  have e : v 0 • (normalized v - normalized w) =
      v - w - (v 0 - w 0) • normalized w := by
    rw [smul_sub, sub_smul]
    unfold normalized
    rw [smul_inv_smul₀ hv.ne_zero, smul_inv_smul₀ hw.ne_zero, sub_sub_sub_cancel_right]
  have rhs : High p ((v 0 - w 0) • normalized w) :=
    ((h.apply 0).smul_price pn).mono (by rw [add_zero])
  have g := hv.inv.smul_high (h.sub rhs)
  rwa [← e, inv_smul_smul₀ hv.ne_zero, neg_zero, zero_add] at g

theorem near_pos {a : K} (ha : Spark.NearOne a) : 0 < a :=
  lt_of_lt_of_le (by
    rw [← map_zero K.real]
    exact K.real_strictMono (by rarith))
    (ha (1/2) (by rarith))

theorem near_high {a b : K} (ha : Spark.NearOne a) (h : High 0 (b-a)) :
    Spark.NearOne b := by
  intro t ht
  obtain ⟨u,hu,hu'⟩ := exists_between ht
  have d := abs_lt.mp (h.abs_lt (ExactPrice.real (sub_pos.mpr hu).ne').2)
  rw [map_sub, abs_of_pos (sub_pos.mpr (K.real_strictMono hu))] at d
  karith [ha u hu', d]

end

namespace Bed

variable {o : Ground} (b : Bed o)

abbrev coarse := 100 * b.r.pitch
abbrev fine := 1000 * b.r.pitch

theorem pitch_coarse : b.r.pitch ≤ b.coarse := by
  unfold coarse; rarith [b.pitch_pos]

theorem coarse_fine : b.coarse ≤ b.fine := by
  unfold coarse fine; rarith [b.pitch_pos]

theorem fine_margin : 2*(2*bid b.r) + b.coarse ≤ b.fine := by
  unfold coarse fine; rarith [b.bid_ask, b.ask_pitch, b.pitch_pos]

theorem fine_fee (q : ℚ) (h : o.fee q ≤ o.fee 650) : o.fee q ≤ b.fine :=
  (((h.trans b.top_pitch.le).trans b.pitch_coarse).trans b.coarse_fine)

section
variable [SpoolTheory]

theorem vel_time (e : Bool) (v : K) {A : Coord K} (hA : o.f.runs A) :
    Low 0 (b.vel e v A 0) :=
  ExactPrice.one.2.of_abs_le (by
    rw [abs_one]
    exact le_trans (by karith) (b.flight_ok e v hA).time_vel.1)

theorem vel_price [GenericTheory] (e : Bool) (v : K) {A : Coord K} (hA : o.f.runs A) :
    Price 0 (b.vel e v A) :=
  Cart.price_size.mp (price_range .zero (.ofNat 11) ⟨Cart.size_nonneg _,
    (b.flight_ok e v hA).speed⟩)

variable [ArcTheory]

theorem vel_high (e : Bool) (v : K) {A B : Coord K} (hA : o.f.runs A)
    (hB : o.f.runs B) (h : High b.fine (A-B)) :
    High b.coarse (b.vel e v A - b.vel e v B) := by
  let f := o.f.fly o.i e (b.G v)
  have r : Rooted (bid b.r) B f := by
    have g := ((Rooted.const v).pair Rooted.id).thenRoot (b.flight_width e v hB)
    exact g
  let dt : Coord K := (0,1)
  have rd := Rooted.of_fair (r.dif (show Price 0 dt from Price.zero.pair .one))
  have nn : 0 ≤ b.coarse := b.pitch_pos.le.trans b.pitch_coarse
  have h' : High b.coarse (difZ f A dt - difZ f B dt) :=
    rd.maps nn (h.mono b.fine_margin)
  have hv : High b.coarse ((difZ f A dt).1 - (difZ f B dt).1) := h'.fst
  have eq (x) (hx : o.f.runs x) : (difZ f x dt).1 = b.vel e v x :=
    (b.flight_ok e v hx).time
  rwa [eq A hA, eq B hB] at hv

theorem Lit.dir [IntegrationTheory] [ElemTheory] [GenericTheory] [LensTheory]
    {b : Bed o} {a : Coord K} (ha : b.Lit a) (e : Bool) (v : K) :
    (b.side e v).shot.dir a = normalized (b.vel e v (b.brush.align a)) := by
  change normalized ((b.side e v).shot.head 0 a) = _
  rw [(ha.glimpse e v).head, ha.chart.heading, normalized_smul _ (b.pace_pos _).ne']

end

def Near (v : K) (b' : Bed o) (v' : K) :=
  Touch b.r.pitch (b.G v) (b'.G v')

namespace Near

variable {b} {b' : Bed o} {v v' : K} (hn : b.Near v b' v')
variable {a a' : Coord K}
include hn

variable [SpoolTheory] [GenericTheory]

theorem move (e : Bool) {B : Coord K} (hB : o.f.runs B) :
    High (2*b.fine) (b.line e (v,B) - b'.line e (v',B)) ∧
      High (2*b.fine) (b.vel e v B - b'.vel e v' B) := by
  obtain ⟨δ,hδ,h⟩ := hn
  have bound := (o.strung.usable o.i e).move (b.season v) (b'.season v') hB
    (e := δ) (fun _ _ => h _)
  have fee : 2*b.fine ≤ 10^10*b.r.pitch - o.fee 612 := by
    unfold fine; rarith [o.step 612 650, b.top_pitch, b.pitch_pos]
  have m := high_size bound ((hδ.div (o.low 612)).mono fee)
  exact ⟨m.fst.fst, m.snd⟩

variable [CanvasTheory] [ArcTheory] [IntegrationTheory]

theorem onto (e : Bool) (ha' : b'.Lit a') :
    ∃ B, o.f.reads (o.beam e) (b.G v) ((b'.side e v').win.pos a') B ∧
      High b.fine (B - b'.brush.align a') := by
  let A := b'.brush.align a'
  have h : High (2*b.fine) ((b'.side e v').win.pos a' - b.line e (v,A)) := by
    rw [ha'.chart.pos]
    exact high_sym (hn.move e ha'.chart.run).1
  have fee : b.fine ≤ 2*b.fine := by
    rarith [b.pitch_pos, b.pitch_coarse, b.coarse_fine]
  have hx := Cart.high_size.mpr h
  have tiny := o.tiny (hx.mono ((b.fine_fee 618 (o.step ..)).trans fee))
  obtain ⟨B,hr,hb⟩ := (b.plain e v).onto ha'.chart.apron ((le_abs_self _).trans tiny.le)
  have m := high_size hb (hx.div (o.low 615.1))
  exact ⟨B, hr, (high_sym m).mono (by rarith [b.fine_fee 615.1 (o.step ..)])⟩

variable {e e' : Bool}
variable (ha : b.Lit a) (ha' : b'.Lit a')
variable (hp : (b.side e v).win.pos a = (b'.side e' v').win.pos a')
include ha ha' hp

theorem adjust :
    ∃ z, Forge.loop z ∧ High b.fine (b.brush.align a + Forge.rot z - b'.brush.align a') := by
  have he := same_side ha.chart ha'.chart hp
  subst e'
  obtain ⟨B,hr,hB⟩ := hn.onto e ha'
  rw [← hp] at hr
  obtain ⟨z,hz,rfl⟩ := (b.plain e v).unique (ha.chart.reads e v) hr
  exact ⟨z,hz,hB⟩

theorem tail : High b.fine (a'.1 2 - a.1 2) := by
  obtain ⟨z,_,h⟩ := hn.adjust ha ha' hp
  have g : High b.fine (a'.1 2 - (b.brush.align a + Forge.rot z).1 2) :=
    (high_sym h).fst.apply 2
  rw [rot_tail] at g
  exact g

theorem dir [ElemTheory] [LensTheory] :
    Price (4*b.r.pitch) ((b.side e v).shot.dir a - (b'.side e' v').shot.dir a') := by
  have he := same_side ha.chart ha'.chart hp
  subst e'
  obtain ⟨z,hz,h⟩ := hn.adjust ha ha' hp
  have run := ((b.plain e v).shift (ha.chart.reads e v) hz).1
  have h₁ := b.vel_high e v run ha'.chart.run h
  have eq : b.vel e v (b.brush.align a + Forge.rot z) = b.vel e v (b.brush.align a) :=
    (b.plain e v).cycle ha.chart.run hz
  rw [eq] at h₁
  have h₂ := (hn.move e ha'.chart.run).2
  have h₃ := high_trans h₁ (h₂.mono
    (by rarith [b.pitch_pos, b.pitch_coarse, b.coarse_fine]))
  rw [ha.dir, ha'.dir]
  exact (normalized_high (b.vel_time e v ha.chart.run) (b'.vel_time e v' ha'.chart.run)
    (b'.vel_price e v' ha'.chart.run) h₃).price.mono (by unfold coarse; rarith [b.pitch_pos])

theorem concord (t z : K) :
    b.theta (a.1 + jump t z) - b.theta a.1 =
      b.theta (a'.1 + jump t z) - b.theta a'.1 := by
  rw [b.theta_jump, b.theta_jump, ha.glue.fixed
    ((hn.tail ha ha' hp).mono (b.fine_fee 626.5 (o.step ..)))]

end Near

variable [ArcTheory] [IntegrationTheory]

theorem theta_high {l k : Launch K} (hl : b.Glued (l 2)) (h : High b.fine (l-k)) :
    High b.r.cap (b.theta l - b.theta k) := by
  have hb := hl.fixed (((high_sym h).apply 2).mono (b.fine_fee 626.5 (o.step ..)))
  rw [b.theta_eq, b.theta_eq, hb, ← sub_div, add_sub_add_comm, ← mul_sub, ← mul_sub]
  have n := (b.alpha_price.mul_high (h.apply 0)).add
    ((b.beta_price (l 2)).mul_high (h.apply 1))
  exact (n.div b.order.bids.tau.2.2).mono (by
    unfold fine; rarith [b.order.bids.cap, b.width_pitch, b.pitch_pos])

theorem align_surj : Function.Surjective b.brush.align := by
  rintro ⟨l,t⟩
  refine ⟨(l,(t-o.i.hinge) / b.brush.pace (l 2)), Prod.ext rfl ?_⟩
  change o.i.hinge + b.brush.pace (l 2) * ((t-o.i.hinge) / b.brush.pace (l 2)) = t
  rw [mul_div_cancel₀ _ (b.pace_pos _).ne', add_sub_cancel]

variable [ElemTheory] [GenericTheory]

omit [GenericTheory] [IntegrationTheory] in
/-- A mark transfers when the time component is open, up to changes in
the transverse and final time coordinates. -/
theorem mark_transfer {a c : Coord K} (ha : Spark.NearOne (b.brush.wash 3 a))
    (t : K) (ht : b.brush.grade 3 (b.brush.hours t) = 1)
    (hx : High b.fine (c.1 2 - a.1 2))
    (hd : High b.fine ((b.brush.align c).2 - t)) :
    Spark.NearOne (b.brush.wash 3 c) := by
  have h₁ : Spark.NearOne (b.brush.face 3 (a.1 2) t) := by
    rw [Brush.face, ht, mul_one]
    intro r hr
    exact (ha _ hr).trans (mul_le_of_le_one_right (b.grade_unit ..).1 (b.grade_unit ..).2)
  change Spark.NearOne
    (Function.uncurry (b.brush.face 3) (c.1 2, b.brush.t (c.1 2) c.2))
  apply near_high h₁
  have r := Rooted.of_fair (b.fair_face 3 (a.1 2,t))
  have fee : 2*(100*b.dues)+0 ≤ b.fine := by
    rarith [b.dues_pos, b.dues_bid_gap, b.bid_ask, b.ask_pitch, b.pitch_coarse, b.coarse_fine]
  have g : (c.1 2, b.brush.t (c.1 2) c.2) ∈ disc _ (a.1 2,t) := (hx.pair hd).mono fee
  exact r.maps le_rfl g

namespace Near

variable {b} {b' : Bed o} {v v' : K} (hn : b.Near v b' v')
variable {a a' : Coord K} {e e' : Bool}
include hn

variable [SpoolTheory] [CanvasTheory]

theorem holds (e' s : Bool) :
    Spark.Holds s (fun e => b.side e v) (b'.side e' v') := by
  rintro a' c' heq ha' hc' ⟨e,a,hp,hm⟩
  have ha := b.visible_lit (b.mark_visible (near_pos hm))
  have ha' := b'.light_lit (bright_pos ha')
  have hc := b'.light_lit (bright_pos hc')
  have he := same_side ha.chart ha'.chart hp
  subst e
  obtain ⟨C,hr,hC⟩ := hn.onto e' hc
  obtain ⟨c,rfl⟩ := b.align_surj C
  have ht := hC.snd
  have hx' := hn.tail ha ha' hp
  rw [heq] at hx'
  have hx : High b.fine (c.1 2 - a.1 2) := high_trans (hC.fst.apply 2) hx'
  have chart : b.Chart c :=
    ⟨ha.glue.through (hx.mono (b.fine_fee _ (o.step ..))),
      o.jitter hc.time (ht.mono (b.fine_fee _ (o.step ..)))⟩
  refine ⟨e', c, (chart.pos _ _).trans hr.2,
    b.mark_transfer hm _ ?_ hx ht⟩
  exact b'.grade_in (by karith) (mul_ne_zero_iff.mp (bright_pos hc').ne').2

theorem weak [LensTheory] (e e' : Bool) :
    Spark.Weak (cleared b.r) b.r.pitch (b.side e v) (b'.side e' v') where
  sep h _ _ :=
    have hl := b.light_lit (bright_pos h)
    (low_of_le (o.low 627) (o.positive _).le (hl.center e v).2).mono
      (b.optics_cost.trans b.ask_cleared)
  dir h h' hp :=
    hn.dir (b.light_lit (bright_pos h)) (b'.light_lit (bright_pos h')) hp

omit [ElemTheory] in
theorem phase (ha : b.Lit a) (ha' : b'.Lit a')
    (hp : (b.side e v).win.pos a = (b'.side e' v').win.pos a') :
    ∃ k, IntK k ∧
      High b.r.cap (Wing.sign e * b.theta a.1 - Wing.sign e' * b.theta a'.1 - k) := by
  have he := same_side ha.chart ha'.chart hp
  subst e'
  obtain ⟨z,hz,h⟩ := hn.adjust ha ha' hp
  have period := ha.glue.period loop_zero hz
  refine ⟨_, sign_int (int_back period) e, ?_⟩
  rw [sub_sub_sub_cancel_left, ← mul_sub]
  have g : High b.r.cap (b.theta (a.1 + jump 0 z) - b.theta a'.1) :=
    b.theta_high (ha.glue.moved _ _) h.fst
  have p : Price 0 (Wing.sign e : K) := by
    cases e
    · exact Price.one
    · exact Price.one.neg
  exact (p.mul_high g).mono (by rw [zero_add])

omit [ElemTheory] in
theorem rolled (e e' s t : Bool) :
    Spark.Rolled b.r.cap s t e (b.side e v) (b'.side e' v') (b.brush.paint.roll e') where
  phase h h' hp :=
    hn.phase (b.visible_lit (b.mark_visible (bright_pos h)))
      (b'.visible_lit (Or.inl ⟨_,bright_pos h'⟩)) hp
  agree := by
    intro a a' c' h h' hp hc hp'
    have ha := b.visible_lit (b.mark_visible (bright_pos h))
    have ha' := b'.visible_lit (Or.inl ⟨_,bright_pos h'⟩)
    have hc' := b'.visible_lit (Or.inl ⟨_,bright_pos hc⟩)
    obtain ⟨z,hz,rfl⟩ := wind ha'.chart hc'.chart hp'.symm
    have m := ha.glue.period loop_zero hz
    rw [hn.concord ha ha' hp] at m
    exact sign_int (int_back m) e'

theorem laced [LensTheory] :
    Laced b.r (b.G v) (b'.G v') b.brush.paint b'.brush.paint where
  weak := hn.weak
  rolled := hn.rolled
  holds := hn.holds
  concord h h' hp :=
    have ha := b.visible_lit h
    have ha' := b'.visible_lit h'
    ⟨same_side ha.chart ha'.chart hp, hn.concord ha ha' hp⟩

end Near

/-! ## Assembly -/

theorem completed [AxK.Theory] [SpoolTheory] [CanvasTheory] [LensTheory] :
    Completed plan o.f o.dw o.C o.E o.i b.c b.p b.stock b.G b.r b.brush.paint where
  tau _ _ := rfl
  display := b.display
  fit := b.fitted
  render h := b.render h
  echo h := echo h
  laced := by
    intro p s u G r order v v' touch c
    let b' : Bed o := ⟨c,p,s,G,u,r,order⟩
    have hn : b.Near v b' v' := touch
    exact hn.laced

end Bed

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
  [SpoolTheory] [CanvasTheory] [LensTheory]

theorem assured [AxK.Theory] {f : Forge K} {dw : ℝ} {C E : K} (h : f.Strung dw C E) :
    Assured plan f dw C E where
  bands := Ground.bands ⟨f, .a, dw, C, E, h⟩
  port _ _ _ _ _ _ := rfl
  deliver := by
    intro i p s u G r order c
    let b : Bed ⟨f, i, dw, C, E, h⟩ := ⟨c,p,s,G,u,r,order⟩
    exact b.completed

omit [Request] [Design] [Block] [Zoom] in
theorem theory [AxK.Theory] : GreenTheory where
  supply := by
    intro _ _ _
    exact ⟨plan, fun h => assured h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.Garden.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Garden
