module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Boiler

/-!
# Spraying one shot

From shot controls and launch label widths build analytic widths through
our shots. The controls include estimates in the spectator variable;
these are used at their quantitative scale, to pay for displacements
in normalized space (compare `Locator`).

The normalized width is handled as one parameter. Through invoices
at the shoulder we can thus use different widths in different regions,
calling the lemma on individual shots.

See `Boiler` for the credits. We haven't treated pulses here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VBrace ZoomCalc.Brace

open Ultra ZoomCalc Stage Silo ZoomCalc.Cart Set ZoomCalc.BigZ DSL
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast] [Block] [Grain] [Yard]

/-- Controls through the shots. -/
structure Spray (y : Brochure) (b : Bool) (β w : ℝ) : Prop where
  bay (v) : (kit y b v).fan.bay = cape y.hall b
  g (v) : (kit y b v).fan.g = y.nom v
  city : City y.hall b β
  fires (v) {c} : c ∈ cabin →
    Lode.Fires (kit y b v).fan β w c ((cape y.hall b).param gloss c)
  chamber (v) : Chamber (kit y b v).fan
  lip (v) : SizeLip (1/(cape y.hall b).p^105) (kit y b v).fan.track cabin
  coin : Price 0 (y.hall.d ^ s 610)
  drift (v v') {c} : c ∈ cabin →
    size ((kit y b v').fan.track c - (kit y b v).fan.track c)
      ≤ y.hall.d ^ s 610 * min 1 |v'-v|
  damp {v u c} : Wet y b v u c →
    Hol (fun x => (kit y b x.1).fan.table x.2) (disc u (v,fireLabel c))

/-! ## Prefixes -/

omit [Request] [Design] [Forecast] [Block] [Grain] [Yard] in
theorem Bay.param_along (B : Bay K) (c t) :
    B.param gloss (along c t) = ((B.param gloss c).1, (B.param gloss c).2 * t) :=
  Prod.ext rfl (mul_assoc ..).symm

omit [Request] [Design] [Forecast] [Block] [Grain] [Yard] in
theorem high_along {c c'} {u : ℝ} (h : High u (c'-c)) {t} (ht : t ∈ Icc 0 1) :
    High u (along c' t - along c t) := by
  rw [show along c' t - along c t = along (c'-c) t from ext4 rfl rfl rfl (sub_mul ..).symm]
  unfold along withLast fireLabel
  zprice [h,price_of_ten (show |t| ≤ 10 by brace [ht])]

namespace Spray
open Drizzle Geod

variable {y : Brochure} {b : Bool} {β w : ℝ} (h : Spray y b β w)
include h

local notation "B" => cape y.hall b
local notation "k" => kit y b

section point
variable {v v' : K} {c c' : V4 K} {u : ℝ}

/-! ## Positions -/

theorem param (v c) : (k v).coord c = (B).param gloss c := by rw [Kit.coord, h.bay]

theorem cap_jump (v c) : (B).cap gloss ((k v).jump c) = (k v).fan.Z c := by
  rw [← h.bay v]
  rfl

theorem jump (v) (hc : c ∈ cabin) :
    (k v).jump c = (B).cart gloss ((k v).fan.Z c) := by
  rw [← h.cap_jump]
  refine (h.city.cart_cap _ ?_).symm
  have x := (h.fires v hc).north
  rw [h.bay, ← h.param v] at x
  exact x

theorem cone (v) (hc : c ∈ cabin) :
    (k v).jump c ∈ (B).cone := by
  rw [h.jump v hc]; exact h.city.cart_in' ((h.chamber v).where_at hc)

theorem loc_jump [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    (v) (hc : c ∈ cabin) :
    (k v).loc ((k v).jump c) = c :=
  (h.chamber v).left hc

variable [GenericTheory]

theorem motion (hc : c ∈ cabin) (hc' : c' ∈ cabin)
    (hv : High u (v'-v)) (d : High u (c'-c)) :
    High u ((k v').fan.track c' - (k v).fan.track c) := by
  have dv := (h.drift v v' hc).trans (mul_le_mul (le_abs_self _) (min_le_right ..)
    (le_min (by brace) (abs_nonneg _)) (abs_nonneg _))
  refine High.sub_trans (high_by d ?_ (h.lip v' _ hc' _ hc)) (high_by (c := |y.hall.d ^ s 610|) hv ?_ ?_)
  · zprice [h.city.grain]
  · zprice [h.coin]
  · rw [Sizes.scalar]; exact dv

theorem jump_high [ArcTheory] [ElemTheory] [IntegrationTheory]
    (hc : c ∈ cabin) (hc' : c' ∈ cabin)
    (hv : High u (v'-v)) (d : High u (c'-c)) :
    High u ((k v').jump c' - (k v).jump c) := by
  rw [h.jump v hc,h.jump v' hc']
  exact h.city.cart_high ((h.chamber _).where_at hc') ((h.chamber _).where_at hc)
    (h.motion hc hc' hv d).fst

theorem radius_high (hc : c ∈ cabin) (hc' : c' ∈ cabin)
    (hv : High u (v'-v)) (d : High u (c'-c)) :
    High u (y.hall.R ((k v').jump c') - y.hall.R ((k v).jump c)) := by
  rw [h.jump v hc,h.jump v' hc', h.city.cart_sub
    ((h.chamber _).where_at hc') ((h.chamber _).where_at hc)]
  have e : High u ((k v').fan.Z c' - (k v).fan.Z c) := (h.motion hc hc' hv d).fst
  zprice [e,h.city.ep_coin]

end point

/-! ## Width proofs -/

variable {v : K} {c c' : V4 K}

local notation "G" => fun a => Fan.guide (Kit.fan (k a))
local notation "passG" => pass (ambient G) (Drizzle.start G) duration

theorem pose (x) : Drizzle.pose G ((B).step x) = (k x.1).jump x.2 := by
  rw [Kit.jump,h.param]; rfl

theorem pass (t x) : passG t ((B).step x) =
    ((k x.1).jump (along x.2 t), ((k x.1).fan.extras (along x.2 t)).1) := by
  unfold Kit.jump Fan.extras
  simp only [h.param, h.bay, Bay.param_along]
  rfl

theorem air : Drizzle.ambient G = y.nom := funext h.g

variable {u : ℝ} (wets : Wet y b v u c)
include wets

/-! ## Rain -/

theorem mist [Drizzle.Theory] (t : K) (ht : t ∈ Icc 0 1) :
    ((B).air u).Mist (ambient G) (v,(passG t ((B).step (v,c))).1) := by
  rw [h.pass,h.air]
  exact Theory.of_hol (wets.along ht)

omit [Block] h in
theorem cloud_cabin [GenericTheory] (x) (hx : x ∈ disc u (v,c)) : x.2 ∈ cabin :=
  berth_disc wets.mem ((High.mono (mem_disc.mp hx).snd wets.nonneg))

variable [GenericTheory]

theorem pass_high [ArcTheory] [ElemTheory] [IntegrationTheory]
    (x) (hx : x ∈ disc u (v,c)) (t : K) (ht : t ∈ Icc 0 1) :
    High u (passG t ((B).step x) - passG t ((B).step (v,c))) := by
  have dv := (mem_disc.mp hx).fst
  have d := high_along (mem_disc.mp hx).snd ht
  have s := berth_along wets.mem ht
  have hc := berth_cabin s
  have hc' := berth_disc s (d.mono wets.nonneg)
  rw [h.pass,h.pass]
  exact (h.jump_high hc hc' dv d).pair (h.motion hc hc' dv d).snd.snd.fst

theorem fresh [ArcTheory] [ElemTheory] [IntegrationTheory] [Drizzle.Theory]
    (x) (hx : x ∈ disc u (v,c)) :
    Fresh u (ambient G x.1) (Drizzle.start G ((B).step x)) (duration ((B).step x)) := by
  apply Drizzle.Theory.of_safe (v := 1) _ (by exact ⟨1,one_pos,by simp,by simp⟩)
  apply (h.fires x.1 (cloud_cabin wets x hx)).safe u wets.nonneg
  intro t ht
  change Hol (k x.1).fan.g (disc u (passG t ((B).step x)).1)
  rw [h.g]
  have g : Hol (Function.uncurry y.nom) (disc u (v,(passG t ((B).step (v,c))).1)) := by
    rw [h.pass]
    exact wets.along ht
  exact g.comp ((Hol.const x.1).pair Hol.id) (fun _ hz =>
    (mem_disc.mp hx).fst.pair ((mem_disc.mp hz).sub_trans (h.pass_high wets x hx t ht).fst))

local notation "windbox" => Profile.box ((Bay.air B u)) (Bay.ruler B) (Bay.step B (v,c))

omit [GenericTheory] wets in
theorem inside {e} (r : e ∈ windbox) :
    ∃ x ∈ disc u (v,c), e = (B).step x :=
  ⟨_,h.city.run_iff.mp r,(h.city.step_ofStep _).symm⟩

omit [Request] [Design] [Forecast] [Block] [Grain] [Yard] [GenericTheory] h wets in
theorem blow_zero (p : Phase K) : blow 0 0 p = p := by
  have r (x) : AxK.rot 0 x = x := by
    simp [AxK.rot]
  rw [blow,shift,r,r,AxK.shiftT, add_zero]
  exact Prod.ext (ext4 rfl rfl rfl rfl) rfl

theorem rain [Drizzle.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory] :
    ((B).air u).Rain (B).ruler (ambient G) (Drizzle.start G) duration ((B).step (v,c)) := by
  have valid := h.city.air_valid wets.nonneg
  refine ⟨valid,?_,h.mist wets,?_⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := h.inside he
    exact h.fresh wets x hx
  · intro e θ φ he t ht
    obtain ⟨x,hx,rfl⟩ := h.inside (he.run valid)
    rw [he.whiff.1,he.whiff.2,blow_zero]
    exact h.pass_high wets x hx t ht

/-! ## Launch widths -/

omit [GenericTheory] h wets [Block] [Request] [Design] [Forecast] [Grain] [Yard] in
theorem starts :
    Swirl (around u (v,c)) u (fun x => (x.1, fireLabel x.2)) := by
  have a := Swirl.id u (v,c)
  refine a.fst.pair (Swirl.array ?_)
  intro i; fin_cases i
  · exact a.snd.atIdx 0
  · exact a.snd.atIdx 1
  · exact a.snd.atIdx 2

omit [GenericTheory] in
theorem q [ArcTheory] [ElemTheory] :
    Hol (fun e => (G e.1).q e.2.1) windbox := by
  refine h.city.hol_step_iff.mpr ?_
  have hz := price_of_ten (show |c 1| ≤ 10 by brace [berth_mem wets.mem])
  have hj := price_of_ten (show |c 2| ≤ 10 by brace [berth_mem wets.mem])
  have s := Held.foot (starts (v := v) (c := c)).snd wets.nonneg hz hj
  refine (s.cart h.city.toTemper).swirl.hol.congr ?_
  intro x _
  change _ = (k x.1).fan.bay.start _ ((k x.1).fan.bay.normLabel ((B).label _))
  rw [h.bay,h.city.normLabel_label]
  rfl

omit [GenericTheory] in
theorem launch :
    Hol (fun e => let d := (k e.1).fan.charge
                  (d.lead e.2.1, d.tilt e.2.1, d.focus e.2.1)) windbox := by
  refine h.city.hol_step_iff.mpr ?_
  have s := starts (v := v) (c := c) (u := u)
  refine (s.thenHol (h.damp wets)).congr ?_
  intro x _
  change (k x.1).fan.table (fireLabel x.2) = _
  rw [Fan.table, h.bay]
  rfl

omit [GenericTheory] in
theorem silk : Silk (fun v => (k v).fan.fringe) windbox := by
  have a := (h.launch wets).snd
  refine ⟨?_, Hol.id.snd.fst.apply 0, a.fst,a.snd,Hol.const 0⟩
  change Hol (fun e => (k e.1).fan.bay.tile e.2.1) windbox
  simp only [h.bay]
  exact ((B).hol_tile Set.univ).comp Hol.id.snd.fst (fun _ _ => trivial)

omit [GenericTheory] in
theorem j : Hol (fun e => (G e.1).j e.2.1) windbox := by
  simp only [Fan.guide,Fan.guideAt,h.bay,div_eq_mul_inv]
  rw [hol_pi_iff]
  intro i
  fin_cases i
  · exact Hol.const 1
  · exact (h.launch wets).snd.fst.mul (Hol.const _)
  · exact Hol.const 0

theorem fires_step {e} (r : e ∈ windbox) :
    ∃ d ∈ cabin, Lode.Fires (k e.1).fan β w d e.2 := by
  obtain ⟨x,hx,rfl⟩ := h.inside r
  exact ⟨_,cloud_cabin wets x hx,h.fires x.1 (cloud_cabin wets x hx)⟩

variable [ShaftAPI]

omit [GenericTheory] wets in
theorem det (v) (hc : c' ∈ cabin) :
    ExactPrice 0 (socket G ((B).step (v,c'))).E.det := by
  let a := (B).param gloss c'
  let z := along c' 0
  have za : (B).param gloss z = (a.1,0) := by rw [Bay.param_along,mul_zero]
  have zc : z ∈ cabin := by
    refine ⟨hc.1,?_⟩
    change |c' 3 * 0| ≤ 2
    brace
  have f := h.fires v hc
  have p := (h.fires v zc).jac
  rw [za,ShaftAPI.det_launch f.guide] at p
  change ExactPrice 0 ((G v).frame a.1).det
  have d : 0 < ((G v).target a).delta := f.guide.margin.pos_delta
  have q : ExactPrice 0 ((G v).target a).delta := f.delta
  change ExactPrice 0 (((G v).frame a.1).det * K.sqrt ((G v).target a).delta) at p
  zprice +sign [p,d,q]

variable [Drizzle.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem flies : ((B).air u).Flies (B).ruler G ((B).step (v,c)) := by
  refine ⟨h.rain wets,h.q wets,(h.launch wets).fst,h.j wets,?_,?_,⟨0,?_⟩,⟨0,?_⟩,⟨0,?_⟩⟩
  · intro e r
    obtain ⟨_,_,f⟩ := h.fires_step wets r
    exact f.guide.margin.pos_b
  · intro e r
    obtain ⟨_,_,f⟩ := h.fires_step wets r
    exact f.guide.margin.pos_delta
  · intro e r
    obtain ⟨x,hx,rfl⟩ := h.inside r
    exact h.det x.1 (cloud_cabin wets x hx)
  · intro e r
    obtain ⟨_,_,f⟩ := h.fires_step wets r
    exact f.socket_b
  · intro e r
    obtain ⟨_,_,f⟩ := h.fires_step wets r
    exact f.delta

theorem trust : ((B).air u).Trust (B).ruler (Drizzle.pose G) ((B).step (v,c)) := by
  refine ⟨(h.flies wets).drift ⟨?_,?_⟩, ?_, False.elim⟩
  · rw [h.pose]
    change ExactPrice 0 (Hall.radius ((k v).jump c))
    rw [radius_hall]
    obtain ⟨lo,hi⟩ := Bay.cone_radius (h.cone v (berth_cabin wets.mem))
    zprice +sign [lo,hi]
  · intro e r
    obtain ⟨x,hx,rfl⟩ := h.inside r
    rw [h.pose,h.pose]
    have r := h.radius_high (berth_cabin wets.mem) (cloud_cabin wets x hx)
      (mem_disc.mp hx).fst (mem_disc.mp hx).snd
    rw [Hall.R,Hall.R,← sub_div,sub_sub_sub_cancel_right] at r
    exact r
  · unfold Profile.cortex
    rw [Profile.pose_jac]
    simpa only [Bay.step, sub_zero] using
      ((h.fires v (berth_cabin wets.mem)).jac.div (h.city.air_det (u := u))).low

/-- Solving the pose equations also yields analytic width of our
chosen locator, by uniqueness. -/
theorem loc :
    Hol (fun x => (k x.1).loc x.2) {x | ((B).air u).grid.near (v,(k v).jump c) x} := by
  intro a ha s
  have p : post (Drizzle.pose G) ((B).step (v,c)) = (v,(k v).jump c) :=
    Prod.ext rfl (h.pose _)
  obtain ⟨g,hg,r⟩ := (h.trust wets).pull ha (p.symm ▸ s)
  refine ((B).ofStep_hol Set.univ hg (fun _ _ => trivial)).snd.congr ?_
  intro t ht
  obtain ⟨i,e⟩ := r t ht
  obtain ⟨x,hx,ex⟩ := h.inside i
  beta_reduce
  rw [← e,ex,h.city.ofStep_step,post,h.pose]
  exact (h.loc_jump x.1 (cloud_cabin wets x hx)).symm

theorem shower : Shower y b v u c := by
  have j : Hol (fun x => (k x.1).jump x.2) (disc u (v,c)) :=
    (h.city.hol_step_iff.mp (h.flies wets).hol_pose).congr (fun x _ => h.pose x)
  refine ⟨h.damp wets, h.flies wets,h.trust wets,?_, j,h.loc wets,h.silk wets⟩
  refine (((Bay.hol_cap (h.cone v (berth_cabin wets.mem))).comp j ?_).congr
    (fun x _ => h.cap_jump _ _))
  exact fun x hx => (h.jump_high (berth_cabin wets.mem) (cloud_cabin wets x hx)
    (mem_disc.mp hx).fst (mem_disc.mp hx).snd).mono wets.nonneg

end Spray

/-! ## Calling in width credits

These calls can range into dark territory, including for data on a
launch label sufficiently far outside the impact cutoff. We check
the geometric accommodations explicitly.
-/

open Room.CapStage

section
omit [Request] [Design] [Forecast] [Block] [Yard]

omit [Grain] in
theorem trench_block {x} (hx : x ∈ trench) : x ∈ block := by
  rw [block,mem_ofPred]
  vbrace [hx.1,hx.2]

omit [Grain] in
theorem Bay.cone_facing {B : Bay K} {X} (hx : X ∈ B.cone) : 2 ≤ |X 3| := by
  have e := hx.2.2
  rw [Sizes.orient] at e
  change |bitSign B.south * X 3 - _| ≤ _ at e
  cases j : B.south <;> simp [j,bitSign] at e <;> brace [e]

namespace City

variable {h : Hall K} {b : Bool} {β : ℝ} (c : City h b β)
include c

theorem block_R {x} (hx : x ∈ block) :
    h.R ((cape h b).cart gloss x) ∈ Icc 0.115 0.117 := by
  rw [c.cart_R hx]
  brace [c.keys,hx.1] c.small_e

theorem belt {x} (hx : x ∈ block) : belt 0.385 ((cape h b).cart gloss x) := by
  intro s e
  refine le_trans ?_ (K.real_strictMono e).le
  change |Hall.radius ((cape h b).cart gloss x) - 3| ≤ _
  let X := (cape h b).cart gloss x
  rw [← div_mul_cancel₀ (Hall.radius X - 3) (show h.s ≠ 0 from c.s.ne')]
  change |h.R ((cape h b).cart gloss x)*h.s| ≤ _
  norm_num [map_ofNat]
  brace [c.block_R hx] c.small_e c.small_axis

theorem lat {X} (hx : X ∈ (cape h b).cone) :
    lat Zinc.p X = Zinc.u X ^ 2 := by
  change (1 - Room.Zones.ray X 3 ^ 2) / Zinc.p^2 = _
  rw [← c.u_sq X (by brace [Bay.cone_radius hx]), mul_pow,mul_div_cancel_left₀]
  exact (pow_pos c.p_pos _).ne'

theorem hood {x} (hx : x ∈ block) (ha : a x ≤ 0.621) :
    hood Zinc.p 0.625 ((cape h b).cart gloss x) := by
  intro s e
  refine le_trans ?_ (K.real_strictMono e).le
  rw [c.lat (c.cart_in' hx)]
  norm_num [map_ofNat]
  brace [c.cart_u hx,show 0 ≤ a x from norm_nn _,ha] c.p_small

end City
end

namespace Spray
variable {y : Brochure} {b : Bool} {β w : ℝ} (h : Spray y b β w)
include h

theorem soaked {u} (hu : 0 ≤ u)
    (wet : ∀ X : V4 K, 2 ≤ |X 3| → 0.075 ≤ y.hall.R X → ∀ v,
      Hol (Function.uncurry y.nom) (disc u (v,X))) :
    Soaked y b u := by
  intro v
  have atx {x} (hx : x ∈ block) :
      Hol (Function.uncurry y.nom) (disc u (v,(cape y.hall b).cart gloss x)) :=
    wet _ (Bay.cone_facing (h.city.cart_in' hx)) (by brace [h.city.block_R hx]) v
  intro c hc
  refine ⟨hc,hu,fun _ hx _ => atx (trench_block hx),?_⟩
  intro t ht
  have g := berth_cabin (berth_along hc ht)
  rw [h.jump _ g]
  exact atx ((h.chamber _).where_at g)

omit [Request] [Design] [Forecast] [Block] [Grain] [Yard] h in
theorem reach_le (c) {t} (ht : t ∈ Icc 0 1) :
    Kit.reach (along c t) ≤ Kit.reach c := by
  change c 2 ^ 2 + (c 3 * t)^2 ≤ c 2 ^ 2 + c 3 ^ 2
  rw [mul_pow]
  exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) (by brace [ht]))

theorem lower {u} (hu : 0 ≤ u)
    (wet : ∀ X : V4 K, belt 0.385 X → hood Zinc.p 0.625 X → ∀ v,
      Hol (Function.uncurry y.nom) (disc u (v,X)))
    (v) {c} (hc : c ∈ berth) (r : Kit.reach c ≤ 0.62^2) : Wet y b v u c := by
  have atx {x} (hx : x ∈ block) (ha : a x ≤ 0.621) :
      Hol (Function.uncurry y.nom) (disc u (v,(cape y.hall b).cart gloss x)) :=
    wet _ (h.city.belt hx) (h.city.hood hx ha) v
  refine ⟨hc,hu,fun _ hx ha => atx (trench_block hx) (by brace [ha]),?_⟩
  intro t ht
  have g := berth_cabin (berth_along hc ht)
  rw [h.jump _ g]
  exact atx ((h.chamber _).where_at g) (by brace [reach_le c ht,r,(h.chamber v).reach g])

/-- Venue credit by agreement with a stationary input (near both
polar caps). -/
theorem venue [GenericTheory] (g : Geod.Background K)
    (hn : ∀ v x, 1 ≤ |x 3| → y.nom v x = g x)
    (hg : ∀ X, 2 ≤ |X 3| → Hol g (disc 0 X)) : Soaked y b 0 := by
  refine h.soaked le_rfl fun X big _ v => ?_
  refine ((hg X big).comp Hol.id.snd (fun _ (hz : _ ∈ disc 0 (v,X)) => (mem_disc.mp hz).snd)).congr ?_
  intro z hz
  have d : size (z.2-X) ≤ 1 := small_by (mem_disc.mp hz).snd (by zprice []) (by brace)
  exact (hn z.1 z.2 (by vbrace [big,d,abs_sub_abs_le_abs_sub (z.2 3) (X 3)])).symm

end Spray

theorem reservoir {e : Coupon}
    (day : ∀ d b, ∃ β w, Spray (e.day d) b β w)
    (solo : e.pair = false → e.y = e.z)
    (same : ∀ d, (e.day d).hall = e.y.hall)
    (card : Room.Zones.Wage.Card e.dw e.y.slip) :
    Reservoir e where
  porch hf d b := by
    have ed : e.day d = e.y := by cases d; exact rfl; exact (solo hf.solo).symm
    rw [ed]
    obtain ⟨_,_,h⟩ := day false b
    exact h.soaked le_rfl fun X big _ => hf.hood X big
  upper hu d b := by
    obtain ⟨_,_,h⟩ := day d b
    obtain ⟨p,w,_⟩ := card.motion
    have le : feeSpace e.dw ≤ Wax.Seal.upper.T e := le_max_left ..
    refine h.soaked ((p.trans w).trans le) fun X _ hx v => ?_
    rw [same] at hx
    exact (hu.extra d X hx v).mono (fun _ hz => (mem_disc.mp hz).mono le)
  lower hl d b v c hc hr := by
    obtain ⟨_,_,h⟩ := day d b
    obtain ⟨p,w,f⟩ := card.motion
    exact h.lower (((p.trans w).trans f).trans Room.Zones.Wage.Card.lower_floor)
      (hl.warm d) v hc hr

/-! ## Consequences for velocity and inversion -/

omit [Block] in
theorem Shower.speed [ArcTheory] {y : Brochure} {b v u c} (g : Shower y b v u c) :
    Hol (fun x => (kit y b x.1).fan.V x.2) (disc u (v,c)) := by
  let e : V4 K := ![0,0,0,1]
  refine (g.pos.hol_difZ_const (.disc ..) (0,e)).congr ?_
  intro x hx
  exact (((Tip.const x.1).pair (Tip.id x.2 e)).through (g.pos.at_disc hx)).val.symm

namespace OnBoard
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable {y : Brochure} {b : Bool} {β w : ℝ} (h : OnBoard y b β w)
    (wa : Water y b)
include h wa

theorem physical {t} (credit : Soaked y b t) (v) {X} (s : Site y.hall b X) :
    Hol (fun x => (kit y b x.1).loc x.2) (disc (β+t) (v,X)) := by
  have ws := credit v _ ((h.pack v).loc_berth s)
  refine (wa.shower ws).loc.mono ?_
  rw [(h.pack v).jump_loc s]
  intro x hx
  have e := (mem_disc.mp hx).mono (le_add_of_nonneg_left h.city.beta)
  refine ⟨e,?_⟩
  have cone := s.nearby h.city (small_by (e.snd.mono ws.nonneg)
    (show Low 0 (0.1:K) by zprice []) (by brace))
  have d : High (t+β) (x.2-X) := by rw [add_comm]; exact (mem_disc.mp hx).snd
  have z := h.city.R_high cone (s.cone h.city) d
  rw [Hall.R,Hall.R,← sub_div, sub_sub_sub_cancel_right] at z
  exact z

end OnBoard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
